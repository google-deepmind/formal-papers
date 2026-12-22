module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import PaperLib.Topology.MetricSpace.LowerDimension

/-!
# Lower Spectrum

This module formalizes lower spectrum scaling (`Metric.HasLowerSpectrumScaling`) and the lower
spectrum (`Metric.lowerSpectrum`) at parameter $\theta \in (0, 1)$ for subsets of arbitrary
pseudometric spaces, together with scale-cutoff and diameter-cutoff invariances, equivalences with
internal covering numbers, diameter-based covers, and closed balls under finite Assouad dimension
(and hence in every doubling pseudometric space), closure and bi-Lipschitz invariance, the full
dimension comparison hierarchy
$\dim_{\mathrm{L}}(A) \le \dim_{\mathrm{L}}^{\theta}(A) \le \underline{\dim}_{\mathrm{B}}(A) \le
\overline{\dim}_{\mathrm{B}}(A)$ and $\dim_{\mathrm{L}}^{\theta}(A) \le \dim_{\mathrm{A}}(A)$,
small-scale bounded-covering vanishing criteria, and exact Euclidean evaluations.

Following Fraser and Yu, formulating the lower spectrum via uniform lower power-law external
covering bounds in $[0, \infty]$ at coupled scales $(R^{\theta^{-1}}, R)$ avoids logarithmic
division singularities while matching the classical diameter-cutoff definition
$\dim_{\mathrm{L}}^{\theta}(A)$ on all bounded sets of positive diameter.

## Main declarations

- `Metric.HasLowerSpectrumScaling`, `Metric.lowerSpectrum`: $(c, \theta, s)$-lower spectrum
  scaling and the lower spectrum $\dim_{\mathrm{L}}^{\theta}(A) \in [0, \infty]$ defined via
  `Metric.externalCoveringNumber`.
- `Metric.hasLowerSpectrumScaling_def`, `Metric.hasLowerSpectrumScaling_iff`,
  `Metric.lowerSpectrum_def`, `Metric.le_lowerSpectrum_of_hasLowerSpectrumScaling`,
  `Metric.exists_hasLowerSpectrumScaling_of_lt_lowerSpectrum`,
  `Metric.HasLowerSpectrumScaling.anti_const`, `Metric.HasLowerSpectrumScaling.anti_dim`,
  `Metric.HasLowerDimScaling.hasLowerSpectrumScaling`: foundational API and supremum
  characterizations.
- `Metric.lowerSpectrum_empty`, `Set.Finite.lowerSpectrum_eq_zero`,
  `Metric.lowerSpectrum_singleton`, `Metric.not_hasLowerSpectrumScaling_singleton_of_pos`:
  vanishing on empty and finite sets.
- `Metric.lowerSpectrum_eq_iSup_scaleCutoff`, `Metric.lowerSpectrum_eq_iSup_scaleCutoff_le`,
  `Metric.lowerSpectrum_eq_iSup_diamCutoff`: unconditional scale-cutoff and diameter-cutoff
  invariance on arbitrary pseudometric spaces.
- `Metric.lowerSpectrum_eq_iSup_coveringNumber_of_assouadDim_lt_top`,
  `Metric.lowerSpectrum_eq_iSup_coveringNumber`,
  `Metric.lowerSpectrum_eq_iSup_ediamCover_of_assouadDim_lt_top`,
  `Metric.lowerSpectrum_eq_iSup_ediamCover`,
  `Metric.lowerSpectrum_eq_iSup_closedBall_of_assouadDim_lt_top`,
  `Metric.lowerSpectrum_eq_iSup_closedBall`: equivalences with internal covering numbers,
  diameter-based covers, and closed balls under finite Assouad dimension and in doubling spaces.
- `Metric.lowerSpectrum_closure_le`, `Metric.lowerSpectrum_closure_of_assouadDim_lt_top`,
  `Metric.lowerSpectrum_closure`, `BiLipschitzOnWith.lowerSpectrum_image_of_assouadDim_lt_top`,
  `BiLipschitzOnWith.lowerSpectrum_image`, `BiLipschitzWith.lowerSpectrum_range`: closure and
  bi-Lipschitz invariance.
- `Metric.lowerDim_le_lowerSpectrum`, `Metric.lowerSpectrum_le_lowerBoxDim`,
  `Metric.lowerSpectrum_le_upperBoxDim`, `Metric.lowerSpectrum_le_assouadDim`: unconditional
  comparison hierarchy on arbitrary pseudometric spaces.
- `Metric.lowerSpectrum_eq_zero_of_frequently_externalCoveringNumber_le`,
  `Metric.lowerSpectrum_eq_zero_of_frequently_coveringNumber_le`,
  `Metric.lowerSpectrum_eq_zero_of_frequently_ediam_le`: small-scale bounded-covering vanishing
  criteria.
- `Metric.hasLowerSpectrumScaling_Icc_zero_one`, `Metric.lowerSpectrum_Icc_zero_one`,
  `Metric.lowerSpectrum_euclideanUnitCube`, `Metric.lowerSpectrum_univ_euclideanSpace`:
  nontrivial witnesses and exact Euclidean evaluations.

## References

* Amlan Banaji, Jonathan M. Fraser, *Assouad type dimensions of infinitely generated
  self-conformal sets*, arXiv:2207.11611 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Definitions and Foundational API -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ of a pseudometric space satisfies $(c, \theta, s)$-lower spectrum
scaling ($c, s \in \mathbb{R}_{\ge 0}$, $\theta \in \mathbb{R}$) if $A$ is nonempty, $c > 0$, and
for every $x \in A$ and every radius $R \in (0, 1)$, the external $R^{\theta^{-1}}$-covering number
of $A \cap B(x, R)$ satisfies
$c \cdot (R / R^{\theta^{-1}})^s \le N^{\mathrm{ext}}_{R^{\theta^{-1}}}(A \cap B(x, R))$ in
$[0, \infty]$. -/
def HasLowerSpectrumScaling (c : ℝ≥0) (θ : ℝ) (s : ℝ≥0) (A : Set X) : Prop :=
  A.Nonempty ∧ 0 < c ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
    ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤ (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)

/-- The lower spectrum $\dim_{\mathrm{L}}^{\theta}(A) \in [0, \infty]$ of a subset $A \subseteq X$
at parameter $\theta \in \mathbb{R}$ is the supremum of exponents $s \in \mathbb{R}_{\ge 0}$ for
which $A$ satisfies $(c, \theta, s)$-lower spectrum scaling for some $c \in \mathbb{R}_{\ge 0}$. -/
noncomputable def lowerSpectrum (θ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, HasLowerSpectrumScaling c θ s A), (s : ℝ≥0∞)

section BasicAPI

variable {c c' s s' : ℝ≥0} {θ : ℝ} {A : Set X}

/-- Definitional unfolding of `Metric.HasLowerSpectrumScaling`. -/
theorem hasLowerSpectrumScaling_def :
    HasLowerSpectrumScaling c θ s A =
      (A.Nonempty ∧ 0 < c ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
        ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
          (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)) :=
  rfl

/-- Logical characterization of `Metric.HasLowerSpectrumScaling`. -/
@[simp, grind =]
theorem hasLowerSpectrumScaling_iff :
    HasLowerSpectrumScaling c θ s A ↔
      A.Nonempty ∧ 0 < c ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
        ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
          (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.lowerSpectrum`. -/
theorem lowerSpectrum_def (θ : ℝ) (A : Set X) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, HasLowerSpectrumScaling c θ s A), (s : ℝ≥0∞) :=
  rfl

/-- If $A$ satisfies $(c, \theta, s)$-lower spectrum scaling, then
$s \le \dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem le_lowerSpectrum_of_hasLowerSpectrumScaling (h : HasLowerSpectrumScaling c θ s A) :
    (s : ℝ≥0∞) ≤ lowerSpectrum θ A :=
  le_iSup₂
    (f := fun (s : ℝ≥0) (_ : ∃ c : ℝ≥0, HasLowerSpectrumScaling c θ s A) ↦ (s : ℝ≥0∞)) s ⟨c, h⟩

/-- If $t < \dim_{\mathrm{L}}^{\theta}(A)$, there exist $s, c \in \mathbb{R}_{\ge 0}$ with
$t < (s : \mathbb{R}_{\ge 0\infty})$ such that $A$ satisfies $(c, \theta, s)$-lower spectrum
scaling. -/
theorem exists_hasLowerSpectrumScaling_of_lt_lowerSpectrum {t : ℝ≥0∞}
    (ht : t < lowerSpectrum θ A) :
    ∃ s : ℝ≥0, t < (s : ℝ≥0∞) ∧ ∃ c : ℝ≥0, HasLowerSpectrumScaling c θ s A := by
  simp only [lowerSpectrum, lt_iSup_iff, exists_prop] at ht
  rcases ht with ⟨s, hcs, hts⟩
  exact ⟨s, hts, hcs⟩

/-- Decreasing the positive prefactor $c$ preserves `Metric.HasLowerSpectrumScaling`. -/
theorem HasLowerSpectrumScaling.anti_const (h : HasLowerSpectrumScaling c θ s A)
    (hc' : 0 < c') (hle : c' ≤ c) : HasLowerSpectrumScaling c' θ s A :=
  ⟨h.1, hc', fun _ hx _ hR0 hR1 ↦
    (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hle zero_le)).trans
      (h.2.2 hx hR0 hR1)⟩

/-- Decreasing the exponent $s$ preserves `Metric.HasLowerSpectrumScaling` for
$\theta \in (0, 1]$. -/
theorem HasLowerSpectrumScaling.anti_dim (h : HasLowerSpectrumScaling c θ s A)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) (hs : s' ≤ s) : HasLowerSpectrumScaling c θ s' A := by
  refine ⟨h.1, h.2.1, fun x hx R hR0 hR1 ↦ ?_⟩
  have hR_pow_le : R ^ θ⁻¹ ≤ R := by
    simpa only [NNReal.rpow_one] using
      NNReal.rpow_le_rpow_of_exponent_ge hR0 hR1.le ((one_le_inv₀ hθ₀).mpr hθ₁)
  have h1_le : (1 : ℝ≥0) ≤ R / R ^ θ⁻¹ := (one_le_div (NNReal.rpow_pos hR0)).mpr hR_pow_le
  have hpow : (R / R ^ θ⁻¹) ^ (s' : ℝ) ≤ (R / R ^ θ⁻¹) ^ (s : ℝ) :=
    NNReal.rpow_le_rpow_of_exponent_le h1_le (NNReal.coe_le_coe.mpr hs)
  exact (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hpow zero_le)).trans
    (h.2.2 hx hR0 hR1)

/-- Uniform $(c, s)$-lower scaling implies $(c, \theta, s)$-lower spectrum scaling for every
$\theta \in (0, 1)$. -/
theorem HasLowerDimScaling.hasLowerSpectrumScaling (h : HasLowerDimScaling c s A)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) : HasLowerSpectrumScaling c θ s A := by
  refine ⟨h.1, h.2.1, fun x hx R hR0 hR1 ↦ ?_⟩
  have hR_pow_lt : R ^ θ⁻¹ < R := by
    simpa only [NNReal.rpow_one] using
      NNReal.rpow_lt_rpow_of_exponent_gt hR0 hR1 ((one_lt_inv₀ hθ₀).mpr hθ₁)
  let ε : ℝ≥0 := R ^ θ⁻¹ / R
  have hε0 : 0 < ε := div_pos (NNReal.rpow_pos hR0) hR0
  have hε1 : ε < 1 := (div_lt_one hR0).mpr hR_pow_lt
  have hεR : ε * R = R ^ θ⁻¹ := div_mul_cancel₀ _ hR0.ne'
  have hε_inv : ε⁻¹ = R / R ^ θ⁻¹ := inv_div _ _
  simpa only [hεR, hε_inv] using h.2.2 hx hε0 hε1 hR0 hR1

end BasicAPI

end Definitions

/-! ### Auxiliary Scale Algebra and Scale-Cutoff Invariance -/

section ScaleCutoff

variable {X : Type*} [PseudoMetricSpace X]

/-- For $R > 0$, $R / R^{\theta^{-1}} = R^{1 - \theta^{-1}}$ in $\mathbb{R}_{\ge 0}$. -/
private lemma div_rpow_inv_eq_rpow {R : ℝ≥0} (hR0 : 0 < R) (θ : ℝ) :
    R / R ^ θ⁻¹ = R ^ (1 - θ⁻¹) := by
  ext; push_cast; rw [Real.rpow_sub (NNReal.coe_pos.mpr hR0), Real.rpow_one]

/-- For $\theta \in (0, 1)$, the ratio $R \mapsto R / R^{\theta^{-1}}$ is antitone on
$(0, \infty)$. -/
private lemma div_rpow_inv_anti {R₁ R₂ : ℝ≥0} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂) :
    R₂ / R₂ ^ θ⁻¹ ≤ R₁ / R₁ ^ θ⁻¹ := by
  rw [div_rpow_inv_eq_rpow hR₁, div_rpow_inv_eq_rpow (hR₁.trans_le hle), ← NNReal.coe_le_coe]
  push_cast
  exact Real.rpow_le_rpow_of_nonpos (NNReal.coe_pos.mpr hR₁) (NNReal.coe_le_coe.mpr hle)
    (sub_nonpos.mpr ((one_lt_inv₀ hθ₀).mpr hθ₁).le)

/-- For $\theta \in (0, 1)$ and $R \in (0, 1)$, $R^{\theta^{-1}} < R$. -/
private lemma rpow_inv_lt_self {R : ℝ≥0} {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hR0 : 0 < R) (hR1 : R < 1) : R ^ θ⁻¹ < R := by
  simpa only [NNReal.rpow_one] using
    NNReal.rpow_lt_rpow_of_exponent_gt hR0 hR1 ((one_lt_inv₀ hθ₀).mpr hθ₁)

/-- For $\theta \in (0, 1)$ and $s > 0$, the quantity $c \cdot (R / R^{\theta^{-1}})^s$ exceeds
any prescribed bound for all sufficiently small $R > 0$. -/
private lemma exists_pos_lt_one_forall_lt_mul_div_rpow_inv {θ : ℝ} {c s : ℝ≥0} (M : ℝ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hc : 0 < c) (hs : 0 < s) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < 1 ∧ ∀ ⦃R : ℝ≥0⦄, 0 < R → R < δ →
      M < ((c * (R / R ^ θ⁻¹) ^ (s : ℝ) : ℝ≥0) : ℝ) := by
  have hexp_pos : 0 < (s : ℝ) * (θ⁻¹ - 1) :=
    mul_pos (NNReal.coe_pos.mpr hs) (sub_pos.mpr ((one_lt_inv₀ hθ₀).mpr hθ₁))
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((s : ℝ) * (θ⁻¹ - 1))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (M / (c : ℝ)))
  let n : ℕ := max N 2
  have hn_pos : 0 < n := by omega
  let δ : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  refine ⟨δ, hδ0, hδ1, fun R hR0 hRδ ↦ ?_⟩
  have hpow_le : (δ / δ ^ θ⁻¹) ^ (s : ℝ) ≤ (R / R ^ θ⁻¹) ^ (s : ℝ) :=
    NNReal.rpow_le_rpow (div_rpow_inv_anti hθ₀ hθ₁ hR0 hRδ.le) s.coe_nonneg
  have hδ_eval : (((δ / δ ^ θ⁻¹) ^ (s : ℝ) : ℝ≥0) : ℝ) = (n : ℝ) ^ ((s : ℝ) * (θ⁻¹ - 1)) := by
    rw [div_rpow_inv_eq_rpow hδ0]
    push_cast
    rw [← Real.rpow_mul (NNReal.coe_nonneg δ)]
    dsimp [δ]
    push_cast
    rw [Real.inv_rpow (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
    congr 1; ring
  have hgt : M < (c : ℝ) * (n : ℝ) ^ ((s : ℝ) * (θ⁻¹ - 1)) :=
    (div_lt_iff₀' (NNReal.coe_pos.mpr hc)).mp (hN n (le_max_left N 2))
  have hle_R : (c : ℝ) * (((δ / δ ^ θ⁻¹) ^ (s : ℝ) : ℝ≥0) : ℝ) ≤
      ((c * (R / R ^ θ⁻¹) ^ (s : ℝ) : ℝ≥0) : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hpow_le) c.coe_nonneg
  rw [hδ_eval] at hle_R
  linarith

/-- Upgrading a lower spectrum bound from a small-scale range $0 < R < \rho_0$ to all positive
radii $R > 0$ by rescaling the prefactor $c$. -/
private lemma hasLowerSpectrumScaling_forall_of_small_scale {A : Set X} {θ : ℝ}
    {c s ρ₀ : ℝ≥0} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hc : 0 < c) (hρ₀ : 0 < ρ₀)
    (h : ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < ρ₀ →
      ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤ (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)) :
    ∃ c' : ℝ≥0, 0 < c' ∧ ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R →
      ↑(c' * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
        (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞) := by
  let q : ℝ≥0 := ρ₀ / ρ₀ ^ θ⁻¹
  have hq0 : 0 < q := div_pos hρ₀ (NNReal.rpow_pos hρ₀)
  let c' : ℝ≥0 := min c (q⁻¹ ^ (s : ℝ))
  refine ⟨c', lt_min hc (NNReal.rpow_pos (inv_pos.mpr hq0)), fun x hx R hR0 ↦ ?_⟩
  by_cases hRρ : R < ρ₀
  · exact (ENNReal.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (min_le_left c _) zero_le)).trans (h hx hR0 hRρ)
  · push Not at hRρ
    have hne : (A ∩ ball x R).Nonempty := ⟨x, hx, mem_ball_self (NNReal.coe_pos.mpr hR0)⟩
    have h1_le : (1 : ℝ≥0∞) ≤ (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono
        (Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr hne))
    have hpow : (R / R ^ θ⁻¹) ^ (s : ℝ) ≤ q ^ (s : ℝ) :=
      NNReal.rpow_le_rpow (div_rpow_inv_anti hθ₀ hθ₁ hρ₀ hRρ) s.coe_nonneg
    have hle1 : c' * (R / R ^ θ⁻¹) ^ (s : ℝ) ≤ 1 := calc
      c' * (R / R ^ θ⁻¹) ^ (s : ℝ)
        ≤ q⁻¹ ^ (s : ℝ) * q ^ (s : ℝ) := mul_le_mul' (min_le_right c _) hpow
      _ = (q⁻¹ * q) ^ (s : ℝ) := NNReal.mul_rpow.symm
      _ = 1 := by rw [inv_mul_cancel₀ hq0.ne', NNReal.one_rpow]
    exact (ENNReal.coe_le_coe.mpr hle1).trans (by simpa using h1_le)

/-- Scale-cutoff invariance: for $\theta \in (0, 1)$, replacing the upper radius threshold $R < 1$
by $R < \rho_0$ for any fixed $\rho_0 > 0$ yields the exact same lower spectrum
$\dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_eq_iSup_scaleCutoff {θ : ℝ} {ρ₀ : ℝ≥0}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hρ₀ : 0 < ρ₀) (A : Set X) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < ρ₀ →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    obtain ⟨c', hc', h'⟩ := hasLowerSpectrumScaling_forall_of_small_scale hθ₀ hθ₁ hc zero_lt_one h
    exact le_iSup₂_of_le s ⟨c', hA, hc', fun x hx R hR0 _ ↦ h' hx hR0⟩ le_rfl
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    obtain ⟨c', hc', h'⟩ := hasLowerSpectrumScaling_forall_of_small_scale hθ₀ hθ₁ hc hρ₀ h
    exact le_lowerSpectrum_of_hasLowerSpectrumScaling ⟨hA, hc', fun x hx R hR0 _ ↦ h' hx hR0⟩

/-- Closed scale-cutoff invariance: for $\theta \in (0, 1)$, replacing $R < 1$ by $R \le \rho_0$
for any fixed $\rho_0 > 0$ yields the exact same lower spectrum
$\dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_eq_iSup_scaleCutoff_le {θ : ℝ} {ρ₀ : ℝ≥0}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hρ₀ : 0 < ρ₀) (A : Set X) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R ≤ ρ₀ →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦ ?_
    obtain ⟨c', hc', h'⟩ := hasLowerSpectrumScaling_forall_of_small_scale hθ₀ hθ₁ hc zero_lt_one h
    exact le_iSup₂_of_le s ⟨c', hA, hc', fun x hx R hR0 _ ↦ h' hx hR0⟩ le_rfl
  · rw [lowerSpectrum_eq_iSup_scaleCutoff hθ₀ hθ₁ hρ₀ A]
    refine iSup₂_le fun s ⟨c, hA, hc, h⟩ ↦
      le_iSup₂_of_le s ⟨c, hA, hc, fun x hx R hR0 hRρ ↦ h hx hR0 hRρ.le⟩ le_rfl

/-- Diameter-cutoff characterization: for any subset $A \subseteq X$ with positive diameter
$0 < \mathrm{diam}(A)$ and any $\theta \in (0, 1)$, restricting the scale range to
$0 < R \le \mathrm{diam}(A)$ yields the exact same lower spectrum
$\dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_eq_iSup_diamCutoff {θ : ℝ} {A : Set X}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hA : 0 < Metric.diam A) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → (R : ℝ) ≤ Metric.diam A →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  let ρ₀ : ℝ≥0 := Real.toNNReal (Metric.diam A)
  have hρ₀_coe : (ρ₀ : ℝ) = Metric.diam A := Real.coe_toNNReal _ hA.le
  rw [lowerSpectrum_eq_iSup_scaleCutoff_le hθ₀ hθ₁ (Real.toNNReal_pos.mpr hA) A]
  congr 1; ext s
  refine congrArg (fun p : Prop ↦ ⨆ (_ : p), (s : ℝ≥0∞)) ?_
  refine propext ⟨fun ⟨c, hne, hc, h⟩ ↦ ⟨c, hne, hc, fun x hx R hR0 hRd ↦ h hx hR0 ?_⟩,
    fun ⟨c, hne, hc, h⟩ ↦ ⟨c, hne, hc, fun x hx R hR0 hRρ ↦ h hx hR0 ?_⟩⟩
  · rw [← NNReal.coe_le_coe, hρ₀_coe]; exact hRd
  · rw [← hρ₀_coe]; exact NNReal.coe_le_coe.mpr hRρ

end ScaleCutoff

/-! ### Vanishing Criteria, Empty Sets, and Finite Sets -/

section Vanishing

variable {X : Type*} [PseudoMetricSpace X] {θ : ℝ} {A : Set X}

/-- The empty set has lower spectrum $0$. -/
@[simp]
theorem lowerSpectrum_empty : lowerSpectrum θ (∅ : Set X) = 0 := by
  simp only [lowerSpectrum, ENNReal.iSup_eq_zero]
  rintro s ⟨c, hne, -⟩
  exact False.elim (not_nonempty_empty hne)

/-- Small-scale bounded-covering vanishing criterion (external covering numbers): if
$\theta \in (0, 1)$ and there exists $M \in \mathbb{N}$ such that for every $\delta > 0$ there
exist $x \in A$ and $R \in (0, \delta)$ with
$N^{\mathrm{ext}}_{R^{\theta^{-1}}}(A \cap B(x, R)) \le M$, then
$\dim_{\mathrm{L}}^{\theta}(A) = 0$. -/
theorem lowerSpectrum_eq_zero_of_frequently_externalCoveringNumber_le
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {M : ℕ}
    (hfreq : ∀ δ : ℝ≥0, 0 < δ → ∃ x ∈ A, ∃ R : ℝ≥0, 0 < R ∧ R < δ ∧
      externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) ≤ M) :
    lowerSpectrum θ A = 0 := by
  refine le_antisymm ?_ zero_le
  refine iSup₂_le fun s ⟨c, _, hc, h⟩ ↦ ?_
  by_contra! hs_pos
  have hs : 0 < s := by exact_mod_cast hs_pos
  obtain ⟨δ, hδ0, hδ1, hbig⟩ :=
    exists_pos_lt_one_forall_lt_mul_div_rpow_inv (M : ℝ) hθ₀ hθ₁ hc hs
  obtain ⟨x, hxA, R, hR0, hRδ, hcov⟩ := hfreq δ hδ0
  have hcov_enn : (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_le_natCast] using hcov
  have hcomb := (h hxA hR0 (hRδ.trans hδ1)).trans hcov_enn
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_natCast] at hcomb
  linarith [hbig hR0 hRδ]

/-- Small-scale bounded-covering vanishing criterion (internal covering numbers): if
$\theta \in (0, 1)$ and there exists $M \in \mathbb{N}$ such that for every $\delta > 0$ there
exist $x \in A$ and $R \in (0, \delta)$ with
$N_{R^{\theta^{-1}}}(A \cap B(x, R)) \le M$, then $\dim_{\mathrm{L}}^{\theta}(A) = 0$. -/
theorem lowerSpectrum_eq_zero_of_frequently_coveringNumber_le
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {M : ℕ}
    (hfreq : ∀ δ : ℝ≥0, 0 < δ → ∃ x ∈ A, ∃ R : ℝ≥0, 0 < R ∧ R < δ ∧
      coveringNumber (R ^ θ⁻¹) (A ∩ ball x R) ≤ M) :
    lowerSpectrum θ A = 0 :=
  lowerSpectrum_eq_zero_of_frequently_externalCoveringNumber_le hθ₀ hθ₁ fun δ hδ ↦
    let ⟨x, hx, R, hR0, hRδ, hcov⟩ := hfreq δ hδ
    ⟨x, hx, R, hR0, hRδ, (externalCoveringNumber_le_coveringNumber _ _).trans hcov⟩

/-- Small-scale diameter collapse vanishing criterion: if $\theta \in (0, 1)$ and for every
$\delta > 0$ there exist $x \in A$ and $R \in (0, \delta)$ with
$\mathrm{ediam}(A \cap B(x, R)) \le R^{\theta^{-1}}$, then
$\dim_{\mathrm{L}}^{\theta}(A) = 0$. -/
theorem lowerSpectrum_eq_zero_of_frequently_ediam_le
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hfreq : ∀ δ : ℝ≥0, 0 < δ → ∃ x ∈ A, ∃ R : ℝ≥0, 0 < R ∧ R < δ ∧
      ediam (A ∩ ball x R) ≤ (R ^ θ⁻¹ : ℝ≥0)) :
    lowerSpectrum θ A = 0 :=
  lowerSpectrum_eq_zero_of_frequently_externalCoveringNumber_le (M := 1) hθ₀ hθ₁ fun δ hδ ↦
    let ⟨x, hx, R, hR0, hRδ, hed⟩ := hfreq δ hδ
    ⟨x, hx, R, hR0, hRδ, by simpa using externalCoveringNumber_le_one_of_ediam_le hed⟩

/-- Every finite subset $A \subseteq X$ has lower spectrum $0$ for $\theta \in (0, 1)$. -/
theorem _root_.Set.Finite.lowerSpectrum_eq_zero (hA : A.Finite) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    lowerSpectrum θ A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact lowerSpectrum_empty
  · refine lowerSpectrum_eq_zero_of_frequently_externalCoveringNumber_le
      (M := hA.toFinset.card) hθ₀ hθ₁ fun δ hδ ↦ ⟨x₀, hx₀, δ / 2, half_pos hδ,
        NNReal.half_lt_self hδ.ne', ?_⟩
    exact (externalCoveringNumber_le_encard_self _).trans
      ((encard_le_encard inter_subset_left).trans_eq hA.encard_eq_coe_toFinset_card)

/-- Every singleton has lower spectrum $0$ for $\theta \in (0, 1)$. -/
@[simp]
theorem lowerSpectrum_singleton (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (x : X) :
    lowerSpectrum θ ({x} : Set X) = 0 :=
  (finite_singleton x).lowerSpectrum_eq_zero hθ₀ hθ₁

/-- For $\theta \in (0, 1)$ and $s > 0$, no singleton satisfies $(c, \theta, s)$-lower spectrum
scaling. -/
theorem not_hasLowerSpectrumScaling_singleton_of_pos {c s : ℝ≥0}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (x : X) (hs : 0 < s) :
    ¬ HasLowerSpectrumScaling c θ s ({x} : Set X) := fun h ↦ by
  have hle : (s : ℝ≥0∞) ≤ 0 :=
    (le_lowerSpectrum_of_hasLowerSpectrumScaling h).trans_eq (lowerSpectrum_singleton hθ₀ hθ₁ x)
  exact hs.ne' (by simpa using le_antisymm hle zero_le)

/-- Zero-pseudodiameter collapse: if $\mathrm{dist}(x, y) = 0$ for all $x, y \in S$, then
$\dim_{\mathrm{L}}^{\theta}(S) = 0$ for every $\theta \in (0, 1)$. -/
private lemma lowerSpectrum_eq_zero_of_forall_dist_eq_zero {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) :
    lowerSpectrum θ S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact lowerSpectrum_empty
  · refine lowerSpectrum_eq_zero_of_frequently_ediam_le hθ₀ hθ₁ fun δ hδ ↦
      ⟨x₀, hx₀, δ / 2, half_pos hδ, NNReal.half_lt_self hδ.ne', ?_⟩
    refine ediam_le fun a ha b hb ↦ ?_
    rw [edist_dist, h0 a ha.1 b hb.1, ENNReal.ofReal_zero]
    exact bot_le

end Vanishing

/-! ### Radius Rescaling Under Finite Assouad Dimension and Covering Equivalences -/

section Equivalences

variable {X : Type*} [PseudoMetricSpace X]

/-- Extracting a minimal finite external $r$-cover whenever
`Metric.externalCoveringNumber r S ≠ ⊤`. -/
private lemma exists_finset_externalCover {r : ℝ≥0} {S : Set X}
    (htop : externalCoveringNumber r S ≠ ⊤) :
    ∃ E : Finset X, (E.card : ℝ≥0∞) ≤ (externalCoveringNumber r S : ℝ≥0∞) ∧
      IsCover r S (E : Set X) := by
  let m : ℕ := (externalCoveringNumber r S).toNat
  have hm_eq : (m : ℕ∞) = externalCoveringNumber r S := ENat.natCast_toNat htop
  have hlt : externalCoveringNumber r S < ((m + 1 : ℕ) : ℕ∞) := by
    rw [← hm_eq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
  simp only [externalCoveringNumber, iInf_lt_iff] at hlt
  rcases hlt with ⟨D, hD_cov, hD_lt⟩
  have hD_fin : D.Finite := encard_lt_top_iff.mp (hD_lt.trans (ENat.natCast_lt_top _))
  have hD_card : hD_fin.toFinset.card ≤ m := by
    have hle : (hD_fin.toFinset.card : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by
      simpa only [hD_fin.encard_eq_coe_toFinset_card] using hD_lt
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hle)
  refine ⟨hD_fin.toFinset, ?_, by simpa only [Set.Finite.coe_toFinset] using hD_cov⟩
  have hm_enn : (m : ℝ≥0∞) = (externalCoveringNumber r S : ℝ≥0∞) := by rw [← hm_eq]; simp
  exact ((Nat.cast_le (α := ℝ≥0∞)).mpr hD_card).trans_eq hm_enn

/-- Dividing a positive multiplicative constant $K$ across an inequality in $[0, \infty]$. -/
private lemma div_const_mul_le_of_le_mul {c K a : ℝ≥0} {b : ℝ≥0∞} (hK : 0 < K)
    (h : (↑(c * a) : ℝ≥0∞) ≤ (K : ℝ≥0∞) * b) : (↑((c / K) * a) : ℝ≥0∞) ≤ b := by
  have hdiv : (↑((c / K) * a) : ℝ≥0∞) = (↑(c * a) : ℝ≥0∞) / (K : ℝ≥0∞) := by
    rw [div_mul_eq_mul_div, ENNReal.coe_div hK.ne']
  rw [hdiv]
  exact ENNReal.div_le_of_le_mul' h

/-- Finite Assouad-dimension radius rescaling for external covering numbers: if $A$ is
$(C, t)$-Assouad homogeneous, $S \subseteq A$, and $\lambda \ge 1$, then for every $r > 0$,
$N^{\mathrm{ext}}_r(S) \le C (2 \lambda)^t N^{\mathrm{ext}}_{\lambda r}(S)$ in $[0, \infty]$. -/
private lemma externalCoveringNumber_le_mul_of_isAssouadHomogeneous {A S : Set X}
    {C t lam : ℝ≥0} (hAss : IsAssouadHomogeneous C t A) (hSA : S ⊆ A) (hlam : 1 ≤ lam)
    {r : ℝ≥0} (hr : 0 < r) :
    (externalCoveringNumber r S : ℝ≥0∞) ≤
      ↑(C * (2 * lam) ^ (t : ℝ)) * (externalCoveringNumber (lam * r) S : ℝ≥0∞) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · have hC_pos : 0 < C := by
      have hne : (A ∩ closedBall a₀ (r : ℝ)).Nonempty :=
        ⟨a₀, hSA ha₀, mem_closedBall_self r.coe_nonneg⟩
      have h1 : (1 : ℝ≥0∞) ≤ (externalCoveringNumber r (A ∩ closedBall a₀ (r : ℝ)) : ℝ≥0∞) := by
        simpa using ENat.toENNReal_mono
          (Order.one_le_iff_pos.mpr (externalCoveringNumber_pos_iff.mpr hne))
      have hle := h1.trans (hAss (hSA ha₀) hr le_rfl)
      rw [div_self hr.ne', NNReal.one_rpow, mul_one, ← ENNReal.coe_one, ENNReal.coe_le_coe] at hle
      exact zero_lt_one.trans_le hle
    have hK_pos : 0 < C * (2 * lam) ^ (t : ℝ) := by positivity
    by_cases htop : externalCoveringNumber (lam * r) S = ⊤
    · rw [htop, ENat.toENNReal_top, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hK_pos.ne')]
      exact le_top
    · classical
      obtain ⟨D, hD_card, hD_cov⟩ := exists_finset_externalCover htop
      let D' : Finset X :=
        D.filter (fun y ↦ (S ∩ closedBall y ((lam * r : ℝ≥0) : ℝ)).Nonempty)
      have hE_exists : ∀ y : D', ∃ E : Finset X,
          (E.card : ℝ≥0∞) ≤ ↑(C * (2 * lam) ^ (t : ℝ)) ∧
          S ∩ closedBall y.val ((lam * r : ℝ≥0) : ℝ) ⊆ ⋃ z ∈ E, closedBall z (r : ℝ) := by
        rintro ⟨y, hy⟩
        rcases (Finset.mem_filter.mp hy).2 with ⟨a, haS, hay⟩
        have hsub : S ∩ closedBall y ((lam * r : ℝ≥0) : ℝ) ⊆
            A ∩ closedBall a (((2 * lam) * r : ℝ≥0) : ℝ) := by
          rintro z ⟨hzS, hzy⟩
          refine ⟨hSA hzS, ?_⟩
          rw [mem_closedBall] at hay hzy ⊢
          have htri := dist_triangle z y a; rw [dist_comm y a] at htri
          push_cast at hay hzy ⊢; linarith
        have hr_le : r ≤ (2 * lam) * r := calc
          r = 1 * r := (one_mul r).symm
          _ ≤ (2 * lam) * r :=
            mul_le_mul_of_nonneg_right (one_le_two.trans (le_mul_of_one_le_right zero_le hlam))
              zero_le
        have hbound : (externalCoveringNumber r (A ∩ closedBall a (((2 * lam) * r : ℝ≥0) : ℝ)) :
            ℝ≥0∞) ≤ ↑(C * (2 * lam) ^ (t : ℝ)) := by
          simpa only [mul_div_cancel_right₀ _ hr.ne'] using hAss (hSA haS) hr hr_le
        have hne_top :
            externalCoveringNumber r (A ∩ closedBall a (((2 * lam) * r : ℝ≥0) : ℝ)) ≠ ⊤ := by
          intro hT; rw [hT, ENat.toENNReal_top] at hbound
          exact (lt_of_le_of_lt hbound ENNReal.coe_lt_top).false
        obtain ⟨E, hE_card, hE_cov⟩ := exists_finset_externalCover hne_top
        refine ⟨E, hE_card.trans hbound, ?_⟩
        rw [isCover_iff_subset_iUnion_closedBall] at hE_cov
        exact hsub.trans (by simpa only [Finset.mem_coe] using hE_cov)
      choose E hE_card hE_cov using hE_exists
      let U : Finset X := D'.attach.biUnion E
      have hU_cov : IsCover r S (U : Set X) := by
        rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
        intro z hzS
        rcases mem_iUnion₂.mp (hD_cov hzS) with ⟨y, hyD, hzy⟩
        have hy' : y ∈ D' := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hyD, ⟨z, hzS, hzy⟩⟩
        rcases mem_iUnion₂.mp (hE_cov ⟨y, hy'⟩ ⟨hzS, hzy⟩) with ⟨w, hwE, hzw⟩
        exact mem_iUnion₂.mpr ⟨w,
          Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨y, hy'⟩, Finset.mem_attach _ _, hwE⟩), hzw⟩
      have hU_le : (externalCoveringNumber r S : ℝ≥0∞) ≤ (U.card : ℝ≥0∞) := by
        simpa using ENat.toENNReal_mono
          (hU_cov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard U))
      have hcard_sum : (U.card : ℝ≥0∞) ≤ ∑ y ∈ D'.attach, ((E y).card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_biUnion_le
      have hsum_le : ∑ y ∈ D'.attach, ((E y).card : ℝ≥0∞) ≤
          (D'.card : ℝ≥0∞) * ↑(C * (2 * lam) ^ (t : ℝ)) := calc
        ∑ y ∈ D'.attach, ((E y).card : ℝ≥0∞)
          ≤ ∑ _y ∈ D'.attach, ↑(C * (2 * lam) ^ (t : ℝ)) := Finset.sum_le_sum fun y _ ↦ hE_card y
        _ = (D'.card : ℝ≥0∞) * ↑(C * (2 * lam) ^ (t : ℝ)) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      have hD'_le : (D'.card : ℝ≥0∞) ≤ (externalCoveringNumber (lam * r) S : ℝ≥0∞) :=
        ((Nat.cast_le (α := ℝ≥0∞)).mpr (Finset.card_filter_le _ _)).trans hD_card
      calc
        (externalCoveringNumber r S : ℝ≥0∞) ≤ (D'.card : ℝ≥0∞) * ↑(C * (2 * lam) ^ (t : ℝ)) :=
          hU_le.trans (hcard_sum.trans hsum_le)
        _ = ↑(C * (2 * lam) ^ (t : ℝ)) * (D'.card : ℝ≥0∞) := mul_comm _ _
        _ ≤ ↑(C * (2 * lam) ^ (t : ℝ)) * (externalCoveringNumber (lam * r) S : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hD'_le zero_le

/-- Pointwise transfer step for lower spectrum scaling across a rescaled radius $R' \le R$ under
$(C, t)$-Assouad homogeneity. -/
private lemma lowerSpectrum_step_of_isAssouadHomogeneous {Y : Type*} [PseudoMetricSpace Y]
    {A S : Set X} {T : Set Y} {θ : ℝ} {C t c s lam R R' : ℝ≥0}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hAss : IsAssouadHomogeneous C t A) (hSA : S ⊆ A)
    (hlam : 1 ≤ lam) (hR'_pos : 0 < R') (hR'_le : R' ≤ R)
    (hlow : (↑(c * (R' / R' ^ θ⁻¹) ^ (s : ℝ)) : ℝ≥0∞) ≤
      (externalCoveringNumber (R' ^ θ⁻¹) S : ℝ≥0∞))
    (hcov : externalCoveringNumber (lam * R' ^ θ⁻¹) S ≤ externalCoveringNumber (R ^ θ⁻¹) T) :
    (↑((c / max (C * (2 * lam) ^ (t : ℝ)) 1) * (R / R ^ θ⁻¹) ^ (s : ℝ)) : ℝ≥0∞) ≤
      (externalCoveringNumber (R ^ θ⁻¹) T : ℝ≥0∞) := by
  let K : ℝ≥0 := max (C * (2 * lam) ^ (t : ℝ)) 1
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hratio : R / R ^ θ⁻¹ ≤ R' / R' ^ θ⁻¹ := div_rpow_inv_anti hθ₀ hθ₁ hR'_pos hR'_le
  have hpow : (↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) : ℝ≥0∞) ≤ ↑(c * (R' / R' ^ θ⁻¹) ^ (s : ℝ)) :=
    ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hratio s.coe_nonneg)
      zero_le)
  have hresc := externalCoveringNumber_le_mul_of_isAssouadHomogeneous hAss hSA hlam
    (NNReal.rpow_pos (p := θ⁻¹) hR'_pos)
  exact div_const_mul_le_of_le_mul hK_pos <|
    hpow.trans (hlow.trans (hresc.trans
      (mul_le_mul' (ENNReal.coe_le_coe.mpr (le_max_left _ _)) (ENat.toENNReal_mono hcov))))

/-- Any cover of $S$ by subsets of extended diameter at most $r$ has extended cardinality
sandwiched between `Metric.coveringNumber r S` and `Metric.externalCoveringNumber (r / 2) S`. -/
private lemma coveringNumber_le_ediamCover_le_externalCoveringNumber {r : ℝ≥0} {S : Set X} :
    coveringNumber r S ≤
      (⨅ (U : Set (Set X)) (_ : S ⊆ ⋃ u ∈ U, u) (_ : ∀ u ∈ U, ediam u ≤ r), U.encard) ∧
    (⨅ (U : Set (Set X)) (_ : S ⊆ ⋃ u ∈ U, u) (_ : ∀ u ∈ U, ediam u ≤ r), U.encard) ≤
      externalCoveringNumber (r / 2) S := by
  constructor
  · refine le_iInf₂ fun U hU_cov ↦ le_iInf fun hU_diam ↦ ?_
    classical
    let U' : Set (Set X) := {u ∈ U | (S ∩ u).Nonempty}
    choose f hf using fun u : U' ↦ u.property.2
    let C : Set X := range f
    have hCS : C ⊆ S := range_subset_iff.mpr fun u ↦ (hf u).1
    have hC_cov : IsCover r S C := by
      rw [isCover_iff_subset_iUnion_closedBall]
      intro x hxS
      rcases mem_iUnion₂.mp (hU_cov hxS) with ⟨u, huU, hxu⟩
      let u' : U' := ⟨u, huU, ⟨x, hxS, hxu⟩⟩
      refine mem_iUnion₂.mpr ⟨f u', mem_range_self u', ?_⟩
      rw [mem_closedBall, ← coe_nnDist, NNReal.coe_le_coe, ← edist_le_coe]
      exact (edist_le_ediam_of_mem hxu (hf u').2).trans (hU_diam u huU)
    have hcard : C.encard ≤ U.encard := by
      have huniv : (univ : Set U').encard = U'.encard := by
        have heq : (Subtype.val : U' → Set X) '' (univ : Set U') = U' := by simp
        exact (Subtype.val_injective.injOn.encard_image).symm.trans (congrArg Set.encard heq)
      rw [show C = f '' (univ : Set U') from image_univ.symm]
      exact ((encard_image_le f univ).trans_eq huniv).trans (encard_le_encard fun _ hu ↦ hu.1)
    exact (hC_cov.coveringNumber_le_encard hCS).trans hcard
  · refine le_iInf₂ fun C hC ↦ ?_
    let U : Set (Set X) := (fun y : X ↦ closedBall y ((r / 2 : ℝ≥0) : ℝ)) '' C
    have hU_cov : S ⊆ ⋃ u ∈ U, u := by
      rw [isCover_iff_subset_iUnion_closedBall] at hC
      intro x hxS
      rcases mem_iUnion₂.mp (hC hxS) with ⟨y, hyC, hxy⟩
      exact mem_iUnion₂.mpr ⟨closedBall y ((r / 2 : ℝ≥0) : ℝ), mem_image_of_mem _ hyC, hxy⟩
    have hU_diam : ∀ u ∈ U, ediam u ≤ r := by
      rintro _ ⟨y, _, rfl⟩
      refine ediam_le fun a ha b hb ↦ ?_
      rw [mem_closedBall, ← coe_nnDist, NNReal.coe_le_coe, ← edist_le_coe] at ha hb
      calc
        edist a b ≤ edist a y + edist y b := edist_triangle a y b
        _ = edist a y + edist b y := by rw [edist_comm y b]
        _ ≤ ↑(r / 2) + ↑(r / 2) := add_le_add ha hb
        _ = ↑(r / 2 + r / 2) := (ENNReal.coe_add _ _).symm
        _ = (r : ℝ≥0∞) := by congr 1; exact add_halves r
    exact (iInf₂_le_of_le U hU_cov (iInf_le_of_le hU_diam le_rfl)).trans (encard_image_le _ C)

/-- Equivalence with internal covering numbers under finite Assouad dimension: if
$\dim_{\mathrm{A}}(A) < \infty$, then replacing `Metric.externalCoveringNumber` by
`Metric.coveringNumber` yields the exact same lower spectrum $\dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_eq_iSup_coveringNumber_of_assouadDim_lt_top {θ : ℝ} {A : Set X}
    (hA : assouadDim A < ⊤) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (coveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  obtain ⟨t, _, C, hAss⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hA
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ le_iSup₂_of_le s ⟨c, hne, hc,
      fun x hx R hR0 hR1 ↦ (h hx hR0 hR1).trans
        (ENat.toENNReal_mono (externalCoveringNumber_le_coveringNumber _ _))⟩ le_rfl
  · refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ ?_
    let K : ℝ≥0 := max (C * (4 : ℝ≥0) ^ (t : ℝ)) 1
    have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
    refine le_lowerSpectrum_of_hasLowerSpectrumScaling (c := c / K)
      ⟨hne, div_pos hc hK_pos, fun x hx R hR0 hR1 ↦ ?_⟩
    have h1 : coveringNumber (R ^ θ⁻¹) (A ∩ ball x R) ≤
        externalCoveringNumber (R ^ θ⁻¹ / 2) (A ∩ ball x R) := by
      have hmul : (2 : ℝ≥0) * (R ^ θ⁻¹ / 2) = R ^ θ⁻¹ := by ext; push_cast; ring
      simpa only [hmul] using
        coveringNumber_two_mul_le_externalCoveringNumber (R ^ θ⁻¹ / 2) (A ∩ ball x R)
    have h2 := externalCoveringNumber_le_mul_of_isAssouadHomogeneous hAss (S := A ∩ ball x R)
      inter_subset_left (lam := 2) one_le_two (half_pos (NNReal.rpow_pos (p := θ⁻¹) hR0))
    have hmul2 : (2 : ℝ≥0) * (R ^ θ⁻¹ / 2) = R ^ θ⁻¹ := by ext; push_cast; ring
    have h4 : (2 : ℝ≥0) * 2 = 4 := by norm_num
    rw [hmul2, h4] at h2
    exact div_const_mul_le_of_le_mul hK_pos <|
      (h hx hR0 hR1).trans ((ENat.toENNReal_mono h1).trans
        (h2.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le)))

/-- Equivalence with internal covering numbers in any doubling pseudometric space. -/
theorem lowerSpectrum_eq_iSup_coveringNumber [IsDoubling X] (θ : ℝ) (A : Set X) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (coveringNumber (R ^ θ⁻¹) (A ∩ ball x R) : ℝ≥0∞)), (s : ℝ≥0∞) :=
  lowerSpectrum_eq_iSup_coveringNumber_of_assouadDim_lt_top
    ((assouadDim_mono (subset_univ A)).trans_lt
      (isDoubling_iff_assouadDim_univ_lt_top.mp inferInstance))

/-- Equivalence with diameter-based covers under finite Assouad dimension: if
$\dim_{\mathrm{A}}(A) < \infty$, then replacing `Metric.externalCoveringNumber` by the least
cardinality of a cover by sets of extended diameter at most $R^{\theta^{-1}}$ yields the exact
same lower spectrum $\dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_eq_iSup_ediamCover_of_assouadDim_lt_top {θ : ℝ} {A : Set X}
    (hA : assouadDim A < ⊤) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            ((⨅ (U : Set (Set X)) (_ : A ∩ ball x R ⊆ ⋃ u ∈ U, u)
              (_ : ∀ u ∈ U, ediam u ≤ (R ^ θ⁻¹ : ℝ≥0)), U.encard : ℕ∞) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  obtain ⟨t, _, C, hAss⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hA
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ le_iSup₂_of_le s ⟨c, hne, hc,
      fun x hx R hR0 hR1 ↦ (h hx hR0 hR1).trans
        (ENat.toENNReal_mono <|
          (externalCoveringNumber_le_coveringNumber _ _).trans
            coveringNumber_le_ediamCover_le_externalCoveringNumber.1)⟩ le_rfl
  · refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ ?_
    let K : ℝ≥0 := max (C * (4 : ℝ≥0) ^ (t : ℝ)) 1
    have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
    refine le_lowerSpectrum_of_hasLowerSpectrumScaling (c := c / K)
      ⟨hne, div_pos hc hK_pos, fun x hx R hR0 hR1 ↦ ?_⟩
    have h1 : ((⨅ (U : Set (Set X)) (_ : A ∩ ball x R ⊆ ⋃ u ∈ U, u)
        (_ : ∀ u ∈ U, ediam u ≤ (R ^ θ⁻¹ : ℝ≥0)), U.encard : ℕ∞) : ℝ≥0∞) ≤
        (externalCoveringNumber (R ^ θ⁻¹ / 2) (A ∩ ball x R) : ℝ≥0∞) :=
      ENat.toENNReal_mono coveringNumber_le_ediamCover_le_externalCoveringNumber.2
    have h2 := externalCoveringNumber_le_mul_of_isAssouadHomogeneous hAss (S := A ∩ ball x R)
      inter_subset_left (lam := 2) one_le_two (half_pos (NNReal.rpow_pos (p := θ⁻¹) hR0))
    have hmul2 : (2 : ℝ≥0) * (R ^ θ⁻¹ / 2) = R ^ θ⁻¹ := by ext; push_cast; ring
    have h4 : (2 : ℝ≥0) * 2 = 4 := by norm_num
    rw [hmul2, h4] at h2
    exact div_const_mul_le_of_le_mul hK_pos <|
      (h hx hR0 hR1).trans (h1.trans
        (h2.trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le)))

/-- Equivalence with diameter-based covers in any doubling pseudometric space. -/
theorem lowerSpectrum_eq_iSup_ediamCover [IsDoubling X] (θ : ℝ) (A : Set X) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            ((⨅ (U : Set (Set X)) (_ : A ∩ ball x R ⊆ ⋃ u ∈ U, u)
              (_ : ∀ u ∈ U, ediam u ≤ (R ^ θ⁻¹ : ℝ≥0)), U.encard : ℕ∞) : ℝ≥0∞)), (s : ℝ≥0∞) :=
  lowerSpectrum_eq_iSup_ediamCover_of_assouadDim_lt_top
    ((assouadDim_mono (subset_univ A)).trans_lt
      (isDoubling_iff_assouadDim_univ_lt_top.mp inferInstance))

/-- Equivalence with closed balls under finite Assouad dimension: if $\theta \in (0, 1)$ and
$\dim_{\mathrm{A}}(A) < \infty$, then replacing `Metric.ball x R` by `Metric.closedBall x R`
yields the exact same lower spectrum $\dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_eq_iSup_closedBall_of_assouadDim_lt_top {θ : ℝ} {A : Set X}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hA : assouadDim A < ⊤) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞)), (s : ℝ≥0∞) := by
  obtain ⟨t, _, C, hAss⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hA
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ le_iSup₂_of_le s ⟨c, hne, hc,
      fun x hx R hR0 hR1 ↦ (h hx hR0 hR1).trans
        (ENat.toENNReal_mono (externalCoveringNumber_mono_set
          (inter_subset_inter_right A ball_subset_closedBall)))⟩ le_rfl
  · let lam : ℝ≥0 := (2 : ℝ≥0) ^ θ⁻¹
    have hlam : 1 ≤ lam := by
      simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow one_le_two (inv_pos.mpr hθ₀).le
    let K : ℝ≥0 := max (C * (2 * lam) ^ (t : ℝ)) 1
    refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ le_lowerSpectrum_of_hasLowerSpectrumScaling (c := c / K)
      ⟨hne, div_pos hc (zero_lt_one.trans_le (le_max_right _ _)), fun x hx R hR0 hR1 ↦ ?_⟩
    have hsub : A ∩ closedBall x ((R / 2 : ℝ≥0) : ℝ) ⊆ A ∩ ball x R :=
      inter_subset_inter_right A (closedBall_subset_ball (by
        rw [NNReal.coe_div, NNReal.coe_ofNat]; exact half_lt_self (NNReal.coe_pos.mpr hR0)))
    have hmul_rad : lam * (R / 2) ^ θ⁻¹ = R ^ θ⁻¹ := by
      dsimp [lam]; rw [← NNReal.mul_rpow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]
    exact lowerSpectrum_step_of_isAssouadHomogeneous hθ₀ hθ₁ hAss inter_subset_left hlam
      (half_pos hR0) (NNReal.half_le_self R)
      (h hx (half_pos hR0) ((NNReal.half_le_self R).trans_lt hR1))
      (hmul_rad ▸ externalCoveringNumber_mono_set hsub)

/-- Equivalence with closed balls in any doubling pseudometric space. -/
theorem lowerSpectrum_eq_iSup_closedBall [IsDoubling X] {θ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (A : Set X) :
    lowerSpectrum θ A =
      ⨆ (s : ℝ≥0) (_ : ∃ c : ℝ≥0, A.Nonempty ∧ 0 < c ∧
        ∀ ⦃x : X⦄, x ∈ A → ∀ ⦃R : ℝ≥0⦄, 0 < R → R < 1 →
          ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
            (externalCoveringNumber (R ^ θ⁻¹) (A ∩ closedBall x R) : ℝ≥0∞)), (s : ℝ≥0∞) :=
  lowerSpectrum_eq_iSup_closedBall_of_assouadDim_lt_top hθ₀ hθ₁
    ((assouadDim_mono (subset_univ A)).trans_lt
      (isDoubling_iff_assouadDim_univ_lt_top.mp inferInstance))

end Equivalences

/-! ### Closure Invariance and Bi-Lipschitz Invariance -/

section ClosureAndBiLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Exact closure identity for external covering numbers of intersections with open balls:
$N^{\mathrm{ext}}_r(\overline{A} \cap B(x, R)) = N^{\mathrm{ext}}_r(A \cap B(x, R))$. -/
private lemma externalCoveringNumber_closure_inter_ball (r : ℝ≥0) (A : Set X) (x : X) (R : ℝ) :
    externalCoveringNumber r (closure A ∩ ball x R) =
      externalCoveringNumber r (A ∩ ball x R) := by
  refine le_antisymm ?_
    (externalCoveringNumber_mono_set (inter_subset_inter_left _ subset_closure))
  refine le_iInf₂ fun C hC ↦ ?_
  by_cases hC_fin : C.Finite
  · have hC_cl : IsCover r (closure A ∩ ball x R) C := by
      rw [isCover_iff_subset_iUnion_closedBall] at hC ⊢
      have hK_closed : IsClosed (⋃ y ∈ C, closedBall y (r : ℝ)) :=
        hC_fin.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
      have hcl_sub : closure A ∩ ball x R ⊆ closure (A ∩ ball x R) := by
        rw [inter_comm, inter_comm A]; exact isOpen_ball.inter_closure
      exact hcl_sub.trans (closure_minimal hC hK_closed)
    exact hC_cl.externalCoveringNumber_le_encard
  · rw [Set.Infinite.encard_eq hC_fin]; exact le_top

/-- Unconditional upper bound for the lower spectrum of the closure:
$\dim_{\mathrm{L}}^{\theta}(\overline{A}) \le \dim_{\mathrm{L}}^{\theta}(A)$ in any pseudometric
space. -/
theorem lowerSpectrum_closure_le (θ : ℝ) (A : Set X) :
    lowerSpectrum θ (closure A) ≤ lowerSpectrum θ A := by
  refine iSup₂_le fun s ⟨c, hcl_ne, hc, h⟩ ↦ ?_
  have hA_ne : A.Nonempty := by
    rcases hcl_ne with ⟨x, hx⟩
    obtain ⟨a, haA, -⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
    exact ⟨a, haA⟩
  refine le_lowerSpectrum_of_hasLowerSpectrumScaling ⟨hA_ne, hc, fun x hx R hR0 hR1 ↦ ?_⟩
  rw [← externalCoveringNumber_closure_inter_ball]
  exact h (subset_closure hx) hR0 hR1

/-- Closure invariance of the lower spectrum under finite Assouad dimension: for
$\theta \in (0, 1)$ and $\dim_{\mathrm{A}}(A) < \infty$,
$\dim_{\mathrm{L}}^{\theta}(\overline{A}) = \dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerSpectrum_closure_of_assouadDim_lt_top {θ : ℝ} {A : Set X}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hA : assouadDim A < ⊤) :
    lowerSpectrum θ (closure A) = lowerSpectrum θ A := by
  refine le_antisymm (lowerSpectrum_closure_le θ A) ?_
  obtain ⟨t, _, C, hAss⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hA
  let lam : ℝ≥0 := (3 / 2 : ℝ≥0) ^ θ⁻¹
  have hlam : 1 ≤ lam := by
    have h32 : (1 : ℝ≥0) ≤ 3 / 2 := by rw [← NNReal.coe_le_coe]; norm_num
    simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow h32 (inv_pos.mpr hθ₀).le
  let K : ℝ≥0 := max (C * (2 * lam) ^ (t : ℝ)) 1
  refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ le_lowerSpectrum_of_hasLowerSpectrumScaling (c := c / K)
    ⟨hne.mono subset_closure, div_pos hc (zero_lt_one.trans_le (le_max_right _ _)),
      fun x hx R hR0 hR1 ↦ ?_⟩
  have hR_real : (0 : ℝ) < R := hR0
  obtain ⟨x₀, hx₀A, hdist_x₀⟩ := Metric.mem_closure_iff.mp hx ((R : ℝ) / 3) (by positivity)
  let R' : ℝ≥0 := (2 / 3 : ℝ≥0) * R
  have hR'_pos : 0 < R' := by positivity
  have hR'_le : R' ≤ R := by rw [← NNReal.coe_le_coe]; dsimp [R']; linarith
  have hsub : A ∩ ball x₀ (R' : ℝ) ⊆ closure A ∩ ball x (R : ℝ) := by
    rintro z ⟨hzA, hzball⟩
    refine ⟨subset_closure hzA, ?_⟩
    rw [mem_ball] at hzball ⊢
    have htri := dist_triangle z x₀ x; rw [dist_comm x₀ x] at htri
    dsimp [R'] at hzball; linarith
  have hmul_rad : lam * R' ^ θ⁻¹ = R ^ θ⁻¹ := by
    dsimp [lam, R']; rw [← NNReal.mul_rpow]; congr 1; ext; push_cast; ring
  exact lowerSpectrum_step_of_isAssouadHomogeneous hθ₀ hθ₁ hAss inter_subset_left hlam
    hR'_pos hR'_le (h hx₀A hR'_pos (hR'_le.trans_lt hR1))
    (hmul_rad ▸ externalCoveringNumber_mono_set hsub)

/-- Closure invariance of the lower spectrum in any doubling pseudometric space: for
$\theta \in (0, 1)$, $\dim_{\mathrm{L}}^{\theta}(\overline{A}) = \dim_{\mathrm{L}}^{\theta}(A)$. -/
@[simp]
theorem lowerSpectrum_closure [IsDoubling X] {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (A : Set X) :
    lowerSpectrum θ (closure A) = lowerSpectrum θ A :=
  lowerSpectrum_closure_of_assouadDim_lt_top hθ₀ hθ₁
    ((assouadDim_mono (subset_univ A)).trans_lt
      (isDoubling_iff_assouadDim_univ_lt_top.mp inferInstance))

/-- Forward lower-spectrum bound under a $(L_1, L_2)$-bi-Lipschitz map with $1 \le L_1, L_2$ and
finite Assouad dimension of $A$. -/
private lemma lowerSpectrum_le_image_of_biLipschitzOnWith_one_le {θ : ℝ} {L₁ L₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hf : BiLipschitzOnWith L₁ L₂ f A) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hA : assouadDim A < ⊤) :
    lowerSpectrum θ A ≤ lowerSpectrum θ (f '' A) := by
  obtain ⟨t, _, C, hAss⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hA
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂
  let lam : ℝ≥0 := 2 * L₁ * L₂ ^ θ⁻¹
  have hL₂_rpow : (1 : ℝ≥0) ≤ L₂ ^ θ⁻¹ := by
    simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow hL₂ (inv_pos.mpr hθ₀).le
  have hlam : 1 ≤ lam := calc
    (1 : ℝ≥0) = 1 * 1 * 1 := by ring
    _ ≤ 2 * L₁ * L₂ ^ θ⁻¹ := mul_le_mul' (mul_le_mul' one_le_two hL₁) hL₂_rpow
  let K : ℝ≥0 := max (C * (2 * lam) ^ (t : ℝ)) 1
  refine iSup₂_le fun s ⟨c, hne, hc, h⟩ ↦ le_lowerSpectrum_of_hasLowerSpectrumScaling (c := c / K)
    ⟨hne.image f, div_pos hc (zero_lt_one.trans_le (le_max_right _ _)), ?_⟩
  rintro _ ⟨x, hxA, rfl⟩ R hR0 hR1
  let R' : ℝ≥0 := R / L₂
  have hR'_pos : 0 < R' := div_pos hR0 hL₂_pos
  have hR'_le : R' ≤ R := div_le_self zero_le hL₂
  have himg_sub : f '' (A ∩ ball x (R' : ℝ)) ⊆ f '' A ∩ ball (f x) (R : ℝ) := by
    rintro _ ⟨a, ⟨haA, ha_ball⟩, rfl⟩
    refine ⟨mem_image_of_mem f haA, ?_⟩
    rw [mem_ball] at ha_ball ⊢
    have hmul : (L₂ : ℝ) * dist a x < (L₂ : ℝ) * (R' : ℝ) :=
      mul_lt_mul_of_pos_left ha_ball (NNReal.coe_pos.mpr hL₂_pos)
    exact (hf.lipschitzOnWith.dist_le_mul a haA x hxA).trans_lt
      (hmul.trans_eq (mul_div_cancel₀ (R : ℝ) (NNReal.coe_pos.mpr hL₂_pos).ne'))
  have hrad_eq : lam * R' ^ θ⁻¹ = L₁ * (2 * R ^ θ⁻¹) := by
    dsimp [lam, R']; rw [mul_assoc, ← NNReal.mul_rpow, mul_div_cancel₀ _ hL₂_pos.ne']; ring
  have hcov_chain : externalCoveringNumber (lam * R' ^ θ⁻¹) (A ∩ ball x (R' : ℝ)) ≤
      externalCoveringNumber (R ^ θ⁻¹) (f '' A ∩ ball (f x) (R : ℝ)) := calc
    externalCoveringNumber (lam * R' ^ θ⁻¹) (A ∩ ball x (R' : ℝ))
      ≤ coveringNumber (L₁ * (2 * R ^ θ⁻¹)) (A ∩ ball x (R' : ℝ)) :=
        hrad_eq ▸ externalCoveringNumber_le_coveringNumber _ _
    _ ≤ coveringNumber (2 * R ^ θ⁻¹) (f '' (A ∩ ball x (R' : ℝ))) :=
        coveringNumber_le_image_of_antilipschitzOnWith
          (hf.antilipschitzOnWith.mono inter_subset_left)
    _ ≤ externalCoveringNumber (R ^ θ⁻¹) (f '' (A ∩ ball x (R' : ℝ))) :=
        coveringNumber_two_mul_le_externalCoveringNumber (R ^ θ⁻¹) _
    _ ≤ externalCoveringNumber (R ^ θ⁻¹) (f '' A ∩ ball (f x) (R : ℝ)) :=
        externalCoveringNumber_mono_set himg_sub
  exact lowerSpectrum_step_of_isAssouadHomogeneous hθ₀ hθ₁ hAss inter_subset_left hlam
    hR'_pos hR'_le (h hxA hR'_pos (hR'_le.trans_lt hR1)) hcov_chain

/-- Pullback lower-spectrum bound under a $(L_1, L_2)$-bi-Lipschitz map with $1 \le L_1, L_2$ and
finite Assouad dimension of $f(A)$. -/
private lemma image_lowerSpectrum_le_of_biLipschitzOnWith_one_le {θ : ℝ} {L₁ L₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hf : BiLipschitzOnWith L₁ L₂ f A) (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    (hfA : assouadDim (f '' A) < ⊤) :
    lowerSpectrum θ (f '' A) ≤ lowerSpectrum θ A := by
  obtain ⟨t, _, C, hAss⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt hfA
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁
  let lam : ℝ≥0 := 2 * L₂ * L₁ ^ θ⁻¹
  have hL₁_rpow : (1 : ℝ≥0) ≤ L₁ ^ θ⁻¹ := by
    simpa only [NNReal.one_rpow] using NNReal.rpow_le_rpow hL₁ (inv_pos.mpr hθ₀).le
  have hlam : 1 ≤ lam := calc
    (1 : ℝ≥0) = 1 * 1 * 1 := by ring
    _ ≤ 2 * L₂ * L₁ ^ θ⁻¹ := mul_le_mul' (mul_le_mul' one_le_two hL₂) hL₁_rpow
  let K : ℝ≥0 := max (C * (2 * lam) ^ (t : ℝ)) 1
  refine iSup₂_le fun s ⟨c, hfA_ne, hc, h⟩ ↦
    le_lowerSpectrum_of_hasLowerSpectrumScaling (c := c / K)
      ⟨hfA_ne.of_image, div_pos hc (zero_lt_one.trans_le (le_max_right _ _)),
        fun x hxA R hR0 hR1 ↦ ?_⟩
  let R' : ℝ≥0 := R / L₁
  have hR'_pos : 0 < R' := div_pos hR0 hL₁_pos
  have hR'_le : R' ≤ R := div_le_self zero_le hL₁
  have hpre_sub : f '' A ∩ ball (f x) (R' : ℝ) ⊆ f '' (A ∩ ball x (R : ℝ)) := by
    rintro _ ⟨⟨a, haA, rfl⟩, hfa_ball⟩
    refine ⟨a, ⟨haA, ?_⟩, rfl⟩
    rw [mem_ball] at hfa_ball ⊢
    have hmul : (L₁ : ℝ) * dist (f a) (f x) < (L₁ : ℝ) * (R' : ℝ) :=
      mul_lt_mul_of_pos_left hfa_ball (NNReal.coe_pos.mpr hL₁_pos)
    exact (hf.antilipschitzOnWith.le_mul_dist haA hxA).trans_lt
      (hmul.trans_eq (mul_div_cancel₀ (R : ℝ) (NNReal.coe_pos.mpr hL₁_pos).ne'))
  have hrad_eq : lam * R' ^ θ⁻¹ = L₂ * (2 * R ^ θ⁻¹) := by
    dsimp [lam, R']; rw [mul_assoc, ← NNReal.mul_rpow, mul_div_cancel₀ _ hL₁_pos.ne']; ring
  have hcov_chain : externalCoveringNumber (lam * R' ^ θ⁻¹) (f '' A ∩ ball (f x) (R' : ℝ)) ≤
      externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x (R : ℝ)) := calc
    externalCoveringNumber (lam * R' ^ θ⁻¹) (f '' A ∩ ball (f x) (R' : ℝ))
      ≤ externalCoveringNumber (lam * R' ^ θ⁻¹) (f '' (A ∩ ball x (R : ℝ))) :=
        externalCoveringNumber_mono_set hpre_sub
    _ ≤ coveringNumber (L₂ * (2 * R ^ θ⁻¹)) (f '' (A ∩ ball x (R : ℝ))) :=
        hrad_eq ▸ externalCoveringNumber_le_coveringNumber _ _
    _ ≤ coveringNumber (2 * R ^ θ⁻¹) (A ∩ ball x (R : ℝ)) :=
        coveringNumber_image_le_of_lipschitzOnWith (hf.lipschitzOnWith.mono inter_subset_left)
    _ ≤ externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball x (R : ℝ)) :=
        coveringNumber_two_mul_le_externalCoveringNumber (R ^ θ⁻¹) _
  exact lowerSpectrum_step_of_isAssouadHomogeneous hθ₀ hθ₁ hAss inter_subset_left hlam
    hR'_pos hR'_le (h (mem_image_of_mem f hxA) hR'_pos (hR'_le.trans_lt hR1)) hcov_chain

/-- Bi-Lipschitz invariance of the lower spectrum on subsets of finite Assouad dimension: for any
$\theta \in (0, 1)$, $K_1, K_2 \in \mathbb{R}_{\ge 0}$, and map $f : X \to Y$ that is
$(K_1, K_2)$-bi-Lipschitz on $A$ with $\dim_{\mathrm{A}}(A) < \infty$,
$\dim_{\mathrm{L}}^{\theta}(f(A)) = \dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem _root_.BiLipschitzOnWith.lowerSpectrum_image_of_assouadDim_lt_top {θ : ℝ} {K₁ K₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hA : assouadDim A < ⊤) :
    lowerSpectrum θ (f '' A) = lowerSpectrum θ A := by
  by_cases hK0 : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hfA0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK0
    rw [lowerSpectrum_eq_zero_of_forall_dist_eq_zero hθ₀ hθ₁ hfA0,
      lowerSpectrum_eq_zero_of_forall_dist_eq_zero hθ₀ hθ₁ hA0]
  · have hfL : BiLipschitzOnWith (max K₁ 1) (max K₂ 1) f A :=
      hf.mono_consts (le_max_left K₁ 1) (le_max_left K₂ 1)
    have hfA : assouadDim (f '' A) < ⊤ := hf.assouadDim_image.symm ▸ hA
    exact le_antisymm
      (image_lowerSpectrum_le_of_biLipschitzOnWith_one_le hθ₀ hθ₁ hfL
        (le_max_right K₁ 1) (le_max_right K₂ 1) hfA)
      (lowerSpectrum_le_image_of_biLipschitzOnWith_one_le hθ₀ hθ₁ hfL
        (le_max_right K₁ 1) (le_max_right K₂ 1) hA)

/-- Bi-Lipschitz invariance of the lower spectrum on subsets of any doubling pseudometric space:
for any $\theta \in (0, 1)$ and $(K_1, K_2)$-bi-Lipschitz map $f : X \to Y$ on $A$,
$\dim_{\mathrm{L}}^{\theta}(f(A)) = \dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem _root_.BiLipschitzOnWith.lowerSpectrum_image [IsDoubling X] {θ : ℝ} {K₁ K₂ : ℝ≥0}
    {f : X → Y} {A : Set X} (hf : BiLipschitzOnWith K₁ K₂ f A)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    lowerSpectrum θ (f '' A) = lowerSpectrum θ A :=
  hf.lowerSpectrum_image_of_assouadDim_lt_top hθ₀ hθ₁
    ((assouadDim_mono (subset_univ A)).trans_lt
      (isDoubling_iff_assouadDim_univ_lt_top.mp inferInstance))

/-- For a globally $(K_1, K_2)$-bi-Lipschitz map $f : X \to Y$ out of a doubling pseudometric
space and $\theta \in (0, 1)$,
$\dim_{\mathrm{L}}^{\theta}(\mathrm{range}(f)) = \dim_{\mathrm{L}}^{\theta}(X)$. -/
theorem _root_.BiLipschitzWith.lowerSpectrum_range [IsDoubling X] {θ : ℝ} {K₁ K₂ : ℝ≥0}
    {f : X → Y} (hf : BiLipschitzWith K₁ K₂ f) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    lowerSpectrum θ (range f) = lowerSpectrum θ (univ : Set X) := by
  rw [← image_univ]; exact hf.biLipschitzOnWith.lowerSpectrum_image hθ₀ hθ₁

end ClosureAndBiLipschitz

/-! ### Dimension Comparison Hierarchy -/

section ComparisonHierarchy

variable {X : Type*} [PseudoMetricSpace X]

/-- Lower dimension is bounded above by the lower spectrum for every $\theta \in (0, 1)$:
$\dim_{\mathrm{L}}(A) \le \dim_{\mathrm{L}}^{\theta}(A)$. -/
theorem lowerDim_le_lowerSpectrum {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (A : Set X) :
    lowerDim A ≤ lowerSpectrum θ A :=
  iSup₂_le fun _ ⟨_, hc⟩ ↦
    le_lowerSpectrum_of_hasLowerSpectrumScaling (hc.hasLowerSpectrumScaling hθ₀ hθ₁)

/-- Single-step covering-number recursion from lower spectrum scaling: for $\theta \in (0, 1)$
and $R \in (0, 1)$, any $(c, \theta, s)$-lower-spectrum-scaling subset $A$ satisfies
$N_{4 R}(A) \cdot c (R / R^{\theta^{-1}})^s \le N_{R^{\theta^{-1}}}(A)$. -/
private lemma coveringNumber_four_mul_le_of_hasLowerSpectrumScaling {A : Set X} {θ : ℝ}
    {c s R : ℝ≥0} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (h : HasLowerSpectrumScaling c θ s A) (hR0 : 0 < R) (hR1 : R < 1) :
    (coveringNumber (4 * R) A : ℝ≥0∞) * ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) ≤
      (coveringNumber (R ^ θ⁻¹) A : ℝ≥0∞) := by
  by_cases htop : coveringNumber (R ^ θ⁻¹) A = ⊤
  · rw [htop, ENat.toENNReal_top]; exact le_top
  · classical
    have hRpow_lt : R ^ θ⁻¹ < R := rpow_inv_lt_self hθ₀ hθ₁ hR0 hR1
    have hpack_ne : packingNumber (4 * R) A ≠ ⊤ := by
      have h1 : packingNumber (4 * R) A ≤ externalCoveringNumber (2 * R) A := by
        rw [show (4 : ℝ≥0) * R = 2 * (2 * R) by ring]
        exact packingNumber_two_mul_le_externalCoveringNumber (2 * R) A
      have h2 : externalCoveringNumber (2 * R) A ≤ coveringNumber (R ^ θ⁻¹) A :=
        (externalCoveringNumber_anti (hRpow_lt.le.trans (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right one_le_two (zero_le : (0 : ℝ≥0) ≤ R)))).trans
          (externalCoveringNumber_le_coveringNumber _ _)
      exact (lt_of_le_of_lt (h1.trans h2) (lt_top_iff_ne_top.mpr htop)).ne
    obtain ⟨P, hPA, hP_fin, hP_sep, hP_card⟩ := exists_set_encard_eq_packingNumber hpack_ne
    obtain ⟨C, _, hC_fin, hC_cov, hC_card⟩ := exists_set_encard_eq_coveringNumber htop
    let F : Finset X := hP_fin.toFinset
    let FC : Finset X := hC_fin.toFinset
    let loc : X → Finset X := fun p ↦
      FC.filter (fun y ↦ ∃ a ∈ A ∩ ball p (R : ℝ), a ∈ closedBall y ((R ^ θ⁻¹ : ℝ≥0) : ℝ))
    have hloc_cov : ∀ p ∈ F,
        (↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) : ℝ≥0∞) ≤ ((loc p).card : ℝ≥0∞) := by
      intro p hp
      have hcov_p : IsCover (R ^ θ⁻¹) (A ∩ ball p (R : ℝ)) (loc p : Set X) := by
        rw [isCover_iff_subset_iUnion_closedBall] at hC_cov ⊢
        intro a ha
        rcases mem_iUnion₂.mp (hC_cov ha.1) with ⟨y, hyC, hay⟩
        exact mem_iUnion₂.mpr ⟨y,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hC_fin.mem_toFinset.mpr hyC, a, ha, hay⟩), hay⟩
      have hle_card : (externalCoveringNumber (R ^ θ⁻¹) (A ∩ ball p (R : ℝ)) : ℝ≥0∞) ≤
          ((loc p).card : ℝ≥0∞) := by
        simpa using ENat.toENNReal_mono
          (hcov_p.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard _))
      exact (h.2.2 (hPA (hP_fin.mem_toFinset.mp hp)) hR0 hR1).trans hle_card
    have hdisj : (F : Set X).PairwiseDisjoint loc := by
      intro p hp q hq hpq
      change Disjoint (loc p) (loc q)
      rw [Finset.disjoint_left]
      intro y hyp hyq
      rcases (Finset.mem_filter.mp hyp).2 with ⟨a, ⟨_, ha_ball⟩, hay⟩
      rcases (Finset.mem_filter.mp hyq).2 with ⟨b, ⟨_, hb_ball⟩, hby⟩
      rw [mem_ball] at ha_ball hb_ball; rw [mem_closedBall] at hay hby
      have hdist_lt : dist p q < ((4 * R : ℝ≥0) : ℝ) := by
        have h1 := dist_triangle4 p a y b; have h2 := dist_triangle p b q
        rw [dist_comm p a, dist_comm y b] at h1
        have hRpow_r : ((R ^ θ⁻¹ : ℝ≥0) : ℝ) < (R : ℝ) := hRpow_lt
        push_cast; linarith
      have hsep := hP_sep (hP_fin.mem_toFinset.mp hp) (hP_fin.mem_toFinset.mp hq) hpq
      dsimp only at hsep
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep
      exact hsep.not_ge (ENNReal.ofReal_le_ofReal hdist_lt.le)
    have hsum_le_FC : ∑ p ∈ F, (loc p).card ≤ FC.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ ↦ Finset.filter_subset _ FC)
    have hcov4_le_F : (coveringNumber (4 * R) A : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by
      have h1 : coveringNumber (4 * R) A ≤ (F.card : ℕ∞) := by
        rw [← hP_fin.encard_eq_coe_toFinset_card, hP_card]
        exact coveringNumber_le_packingNumber (4 * R) A
      simpa using ENat.toENNReal_mono h1
    have hFC_eq : (FC.card : ℝ≥0∞) = (coveringNumber (R ^ θ⁻¹) A : ℝ≥0∞) := by
      have h1 : (FC.card : ℕ∞) = coveringNumber (R ^ θ⁻¹) A := by
        rw [← hC_card, hC_fin.encard_eq_coe_toFinset_card]
      simpa using congrArg ENat.toENNReal h1
    calc
      (coveringNumber (4 * R) A : ℝ≥0∞) * ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ))
        ≤ (F.card : ℝ≥0∞) * ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hcov4_le_F zero_le
      _ = ∑ _p ∈ F, ↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ F, ((loc p).card : ℝ≥0∞) := Finset.sum_le_sum hloc_cov
      _ = ((∑ p ∈ F, (loc p).card : ℕ) : ℝ≥0∞) := by rw [Nat.cast_sum]
      _ ≤ (FC.card : ℝ≥0∞) := Nat.cast_le.mpr hsum_le_FC
      _ = (coveringNumber (R ^ θ⁻¹) A : ℝ≥0∞) := hFC_eq

/-- Iterated telescoping bound for `Metric.lowerSpectrum_le_lowerBoxDim`: given
$(c, \theta, s)$-lower spectrum scaling and a small scale $\varepsilon < 4^{-\theta^{-1}}$, there
exists $m \ge 1$ with $(c / 4^s)^m (4^{-\theta^{-1}} / \varepsilon)^s \le N_\varepsilon(A)$ and
$\varepsilon^{\theta^{m-1}} < 4^{-\theta^{-1}}$. -/
private lemma exists_iter_bound_of_hasLowerSpectrumScaling {A : Set X} {θ : ℝ}
    {c s ε : ℝ≥0} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hlow : HasLowerSpectrumScaling c θ s A) (hε0 : 0 < ε) (hε_lt : ε < (4 : ℝ≥0) ^ (-θ⁻¹)) :
    ∃ m : ℕ, 0 < m ∧
      (↑((c / (4 : ℝ≥0) ^ (s : ℝ)) ^ m * ((4 : ℝ≥0) ^ (-θ⁻¹) / ε) ^ (s : ℝ)) : ℝ≥0∞) ≤
        (coveringNumber ε A : ℝ≥0∞) ∧
      ((ε : ℝ) ^ (θ ^ (m - 1))) < (4 : ℝ) ^ (-θ⁻¹) := by
  let η : ℝ≥0 := (4 : ℝ≥0) ^ (-θ⁻¹)
  have hη_lt1 : η < 1 := by
    rw [← NNReal.coe_lt_coe]; push_cast
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (inv_pos.mpr hθ₀))
  let seq : ℕ → ℝ≥0 := fun k ↦ Nat.rec ε (fun _ x ↦ 4 * x ^ θ) k
  have hseq_pos : ∀ k, 0 < seq k := fun k ↦ by
    induction k with
    | zero => exact hε0
    | succ k ih => exact mul_pos (by norm_num) (NNReal.rpow_pos ih)
  have hseq_ge_pow : ∀ k, ε ^ (θ ^ k) ≤ seq k := fun k ↦ by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      calc
        ε ^ (θ ^ (k + 1)) = (ε ^ (θ ^ k)) ^ θ := by rw [pow_succ, NNReal.rpow_mul]
        _ ≤ (seq k) ^ θ := NNReal.rpow_le_rpow ih hθ₀.le
        _ = 1 * (seq k) ^ θ := (one_mul _).symm
        _ ≤ 4 * (seq k) ^ θ := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hex_ge : ∃ k : ℕ, η ≤ seq k := by
    have hpow0 : Tendsto (fun k : ℕ ↦ θ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀.le hθ₁
    have htend : Tendsto (fun k : ℕ ↦ ((ε : ℝ) ^ (θ ^ k))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (NNReal.coe_pos.mpr hε0).ne').tendsto.comp hpow0
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (htend.eventually (Ioi_mem_nhds (by exact_mod_cast hη_lt1)))
    exact ⟨k, (show η ≤ ε ^ (θ ^ k) by rw [← NNReal.coe_le_coe]; exact (hk k le_rfl).le).trans
      (hseq_ge_pow k)⟩
  obtain ⟨m, hm_ge, hm_min⟩ := wellFounded_lt.has_min {k : ℕ | η ≤ seq k} hex_ge
  have hm_pos : 0 < m := by
    by_contra! hm0
    rw [Nat.eq_zero_of_le_zero hm0] at hm_ge
    exact hε_lt.not_ge hm_ge
  have hm_lt : ∀ k < m, seq k < η := fun k hk ↦ not_le.mp fun hle ↦ hm_min k hle hk
  let q : ℝ≥0 := c / (4 : ℝ≥0) ^ (s : ℝ)
  have hind : ∀ k ≤ m,
      ↑(q ^ k * (seq k / ε) ^ (s : ℝ)) * (coveringNumber (seq k) A : ℝ≥0∞) ≤
        (coveringNumber ε A : ℝ≥0∞) := by
    intro k hk
    induction k with
    | zero =>
      have hseq0 : seq 0 = ε := rfl
      rw [hseq0, pow_zero, one_mul, div_self hε0.ne', NNReal.one_rpow, ENNReal.coe_one, one_mul]
    | succ k ih =>
      let Rk : ℝ≥0 := (seq k) ^ θ
      have hRk_pos : 0 < Rk := NNReal.rpow_pos (hseq_pos k)
      have hRk_lt1 : Rk < 1 := by
        have h1 : Rk < η ^ θ := NNReal.rpow_lt_rpow (hm_lt k (Nat.lt_of_succ_le hk)) hθ₀
        have h2 : η ^ θ = (4 : ℝ≥0)⁻¹ := by
          dsimp [η]; rw [← NNReal.rpow_mul, neg_mul, inv_mul_cancel₀ hθ₀.ne', NNReal.rpow_neg_one]
        exact (h2 ▸ h1).trans (by rw [← NNReal.coe_lt_coe]; norm_num)
      have hRk_inv : Rk ^ θ⁻¹ = seq k := by
        dsimp [Rk]; rw [← NNReal.rpow_mul, mul_inv_cancel₀ hθ₀.ne', NNReal.rpow_one]
      have hstep :=
        coveringNumber_four_mul_le_of_hasLowerSpectrumScaling hθ₀ hθ₁ hlow hRk_pos hRk_lt1
      rw [hRk_inv] at hstep
      have hcoeff_eq : q ^ (k + 1) * (seq (k + 1) / ε) ^ (s : ℝ) =
          (q ^ k * (seq k / ε) ^ (s : ℝ)) * (c * (Rk / seq k) ^ (s : ℝ)) := by
        rw [pow_succ, show seq (k + 1) = 4 * Rk from rfl, ← NNReal.coe_inj]
        push_cast
        have h4s_ne : ((4 : ℝ) ^ (s : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hε_ne : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε0).ne'
        have hsk_ne := (NNReal.coe_pos.mpr (hseq_pos k)).ne'
        rw [Real.div_rpow (mul_nonneg (by norm_num) Rk.coe_nonneg) (NNReal.coe_nonneg ε),
          Real.mul_rpow (by norm_num) Rk.coe_nonneg,
          Real.div_rpow (NNReal.coe_nonneg (seq k)) (NNReal.coe_nonneg ε),
          Real.div_rpow Rk.coe_nonneg (NNReal.coe_nonneg (seq k))]
        dsimp [q]; field_simp [h4s_ne, hε_ne, hsk_ne]
      calc
        ↑(q ^ (k + 1) * (seq (k + 1) / ε) ^ (s : ℝ)) * (coveringNumber (seq (k + 1)) A : ℝ≥0∞)
          = ↑(q ^ k * (seq k / ε) ^ (s : ℝ)) *
              ((coveringNumber (4 * Rk) A : ℝ≥0∞) * ↑(c * (Rk / seq k) ^ (s : ℝ))) := by
            rw [hcoeff_eq, ENNReal.coe_mul, mul_assoc,
              mul_comm (↑(c * (Rk / seq k) ^ (s : ℝ)) : ℝ≥0∞)]
        _ ≤ ↑(q ^ k * (seq k / ε) ^ (s : ℝ)) * (coveringNumber (seq k) A : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left hstep zero_le
        _ ≤ (coveringNumber ε A : ℝ≥0∞) := ih (Nat.le_of_succ_le hk)
  have hcov_m_ge1 : (1 : ℝ≥0∞) ≤ (coveringNumber (seq m) A : ℝ≥0∞) := by
    simpa using ENat.toENNReal_mono (Order.one_le_iff_pos.mpr (coveringNumber_pos_iff.mpr hlow.1))
  refine ⟨m, hm_pos, ?_, ?_⟩
  · calc
      (↑(q ^ m * (η / ε) ^ (s : ℝ)) : ℝ≥0∞)
        ≤ ↑(q ^ m * (seq m / ε) ^ (s : ℝ)) :=
          ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
            (NNReal.rpow_le_rpow (div_le_div_of_nonneg_right hm_ge zero_le) s.coe_nonneg) zero_le)
      _ = ↑(q ^ m * (seq m / ε) ^ (s : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ↑(q ^ m * (seq m / ε) ^ (s : ℝ)) * (coveringNumber (seq m) A : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hcov_m_ge1 zero_le
      _ ≤ (coveringNumber ε A : ℝ≥0∞) := hind m le_rfl
  · have hlt_nn : ε ^ (θ ^ (m - 1)) < η :=
      (hseq_ge_pow (m - 1)).trans_lt (hm_lt (m - 1) (Nat.sub_lt hm_pos one_pos))
    simpa [η] using NNReal.coe_lt_coe.mpr hlt_nn

/-- The lower spectrum is bounded above by the lower box-counting dimension for every
$\theta \in (0, 1)$: $\dim_{\mathrm{L}}^{\theta}(A) \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem lowerSpectrum_le_lowerBoxDim {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (A : Set X) :
    lowerSpectrum θ A ≤ lowerBoxDim A := by
  refine iSup₂_le fun s ⟨c, hlow⟩ ↦ le_iInf₂ fun t ⟨C, hbox⟩ ↦ ?_
  by_contra! hts
  have hdiff_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast hts)
  have hθinv_gt1 : (1 : ℝ) < θ⁻¹ := (one_lt_inv₀ hθ₀).mpr hθ₁
  let B : ℝ := max 1 ((4 : ℝ) ^ (s : ℝ) / (c : ℝ))
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  obtain ⟨p, hp⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hθinv_gt1).eventually_gt_atTop B).exists
  let a : ℝ := ((s : ℝ) - (t : ℝ)) / ((p : ℝ) + 1)
  have ha_pos : 0 < a := div_pos hdiff_pos (by positivity)
  obtain ⟨U₁, hU₁⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop ha_pos).bound zero_lt_one)
  let K : ℝ := (C : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) * B * (θ / Real.log 4) ^ p
  obtain ⟨U₂, hU₂⟩ := eventually_atTop.mp ((tendsto_rpow_atTop ha_pos).eventually_gt_atTop K)
  let η : ℝ≥0 := (4 : ℝ≥0) ^ (-θ⁻¹)
  have hη_pos : 0 < η := NNReal.rpow_pos (by norm_num)
  let U : ℝ := max (max U₁ U₂) 2
  have hU_pos : 0 < U := by positivity
  let δ : ℝ≥0 := min (η / 2) (Real.toNNReal U⁻¹)
  obtain ⟨ε, hε0, hεδ, hε_cov⟩ := hbox.2
    (lt_min (half_pos hη_pos) (Real.toNNReal_pos.mpr (inv_pos.mpr hU_pos)))
  have hε_lt_η : ε < η := hεδ.trans_lt ((min_le_left _ _).trans_lt (NNReal.half_lt_self hη_pos.ne'))
  obtain ⟨m, hm_pos, hiter, hpow_lt⟩ :=
    exists_iter_bound_of_hasLowerSpectrumScaling hθ₀ hθ₁ hlow hε0 hε_lt_η
  have hmain_enn := hiter.trans hε_cov
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hmain_enn
  push_cast at hmain_enn
  let u : ℝ := (ε : ℝ)⁻¹
  have hu_ge_U : U ≤ u := by
    have hle := NNReal.coe_le_coe.mpr (hεδ.trans (min_le_right _ _))
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hU_pos.le)] at hle
    exact (le_inv_comm₀ (NNReal.coe_pos.mpr hε0) hU_pos).mp hle
  have hu_ge2 : 2 ≤ u := (le_max_right _ _).trans hu_ge_U
  have hu_pos : 0 < u := by linarith
  have hmain_u : u ^ ((s : ℝ) - (t : ℝ)) ≤ (C : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) * B ^ m := by
    have hη_s : ((4 : ℝ) ^ (-θ⁻¹)) ^ (s : ℝ) = ((4 : ℝ) ^ (θ⁻¹ * (s : ℝ)))⁻¹ := by
      rw [← Real.rpow_mul (by norm_num), neg_mul, Real.rpow_neg (by norm_num)]
    have hdiv_u : ((4 : ℝ) ^ (-θ⁻¹) / (ε : ℝ)) ^ (s : ℝ) =
        ((4 : ℝ) ^ (θ⁻¹ * (s : ℝ)))⁻¹ * u ^ (s : ℝ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr (NNReal.coe_nonneg ε)),
        hη_s]
    rw [hdiv_u] at hmain_enn
    have hq_r_pos : 0 < ((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m :=
      pow_pos (div_pos (NNReal.coe_pos.mpr hlow.2.1) (Real.rpow_pos_of_pos (by norm_num) _)) m
    have h4_r_pos : 0 < (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : u ^ (s : ℝ) ≤ (C : ℝ) * u ^ (t : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) *
        (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hmain_enn
        (mul_nonneg (inv_nonneg.mpr hq_r_pos.le) h4_r_pos.le)
      have hlhs : (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m)⁻¹ * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) *
          (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m * (((4 : ℝ) ^ (θ⁻¹ * (s : ℝ)))⁻¹ * u ^ (s : ℝ))) =
          u ^ (s : ℝ) := by field_simp [hq_r_pos.ne', h4_r_pos.ne']
      rw [hlhs] at hmul
      linarith [show (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m)⁻¹ * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) *
        ((C : ℝ) * u ^ (t : ℝ)) = (C : ℝ) * u ^ (t : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) *
        (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m)⁻¹ by ring]
    have h2 : u ^ ((s : ℝ) - (t : ℝ)) ≤ (C : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) *
        (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m)⁻¹ := by
      rw [Real.rpow_sub hu_pos, div_le_iff₀ (Real.rpow_pos_of_pos hu_pos _)]; linarith
    have h3 : (((c : ℝ) / (4 : ℝ) ^ (s : ℝ)) ^ m)⁻¹ ≤ B ^ m := by
      rw [← inv_pow, inv_div]
      exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) m
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hm1_bound : (θ⁻¹) ^ (m - 1) ≤ (θ / Real.log 4) * Real.log u := by
    have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hε0) _) hpow_lt
    rw [Real.log_rpow (NNReal.coe_pos.mpr hε0), Real.log_rpow (by norm_num : (0 : ℝ) < 4),
      show Real.log (ε : ℝ) = -Real.log u by dsimp [u]; rw [Real.log_inv, neg_neg]] at hlog_lt
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hθpow_pos : 0 < θ ^ (m - 1) := pow_pos hθ₀ (m - 1)
    have hineq : Real.log 4 / θ < θ ^ (m - 1) * Real.log u := by
      have : -θ⁻¹ * Real.log 4 = -(Real.log 4 / θ) := by ring
      linarith
    rw [inv_pow]
    have hmul : (1 : ℝ) / θ ^ (m - 1) < (θ / Real.log 4) * Real.log u := by
      rw [div_lt_iff₀ hθpow_pos]
      have h1 : θ * (Real.log 4 / θ) / Real.log 4 = 1 := by field_simp [hθ₀.ne', hlog4_pos.ne']
      have hdiv4 := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hineq hθ₀) hlog4_pos
      linarith [show θ * (θ ^ (m - 1) * Real.log u) / Real.log 4 =
        (θ / Real.log 4) * Real.log u * θ ^ (m - 1) by ring]
    simpa [one_div] using hmul.le
  have hlog_u_le : Real.log u ≤ u ^ a := by
    have h1 := hU₁ u ((le_max_left U₁ U₂).trans ((le_max_left _ _).trans hu_ge_U))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)] at h1
    exact h1
  have hBm_le : B ^ m ≤ B * (θ / Real.log 4) ^ p * u ^ ((p : ℝ) * a) := by
    have hlog_pow : (Real.log u) ^ p ≤ u ^ ((p : ℝ) * a) := calc
      (Real.log u) ^ p ≤ (u ^ a) ^ p :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_u_le p
      _ = u ^ ((p : ℝ) * a) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, mul_comm]
    calc
      B ^ m = B * B ^ (m - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm_pos]
      _ ≤ B * ((θ⁻¹) ^ p) ^ (m - 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (zero_le_one.trans hB_ge1) hp.le (m - 1)) (zero_le_one.trans hB_ge1)
      _ = B * ((θ⁻¹) ^ (m - 1)) ^ p := by rw [← pow_mul, mul_comm p, pow_mul]
      _ ≤ B * ((θ / Real.log 4) * Real.log u) ^ p :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr hθ₀.le) _) hm1_bound p)
            (zero_le_one.trans hB_ge1)
      _ = B * (θ / Real.log 4) ^ p * (Real.log u) ^ p := by rw [mul_pow, mul_assoc]
      _ ≤ B * (θ / Real.log 4) ^ p * u ^ ((p : ℝ) * a) :=
          mul_le_mul_of_nonneg_left hlog_pow (mul_nonneg (zero_le_one.trans hB_ge1)
            (pow_nonneg (div_nonneg hθ₀.le (Real.log_nonneg (by norm_num))) p))
  have hK_bound : u ^ ((s : ℝ) - (t : ℝ)) ≤ K * u ^ ((p : ℝ) * a) := by
    calc
      u ^ ((s : ℝ) - (t : ℝ)) ≤ (C : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) * B ^ m := hmain_u
      _ ≤ (C : ℝ) * (4 : ℝ) ^ (θ⁻¹ * (s : ℝ)) * (B * (θ / Real.log 4) ^ p * u ^ ((p : ℝ) * a)) :=
          mul_le_mul_of_nonneg_left hBm_le (by positivity)
      _ = K * u ^ ((p : ℝ) * a) := by dsimp [K]; ring
  have hexp_split : u ^ ((s : ℝ) - (t : ℝ)) = u ^ a * u ^ ((p : ℝ) * a) := by
    rw [← Real.rpow_add hu_pos]; congr 1; dsimp [a]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]; ring
  rw [hexp_split] at hK_bound
  have hua_le : u ^ a ≤ K := le_of_mul_le_mul_right hK_bound (Real.rpow_pos_of_pos hu_pos _)
  have hua_gt : K < u ^ a := hU₂ u ((le_max_right U₁ U₂).trans ((le_max_left _ _).trans hu_ge_U))
  linarith

/-- The lower spectrum is bounded above by the upper box-counting dimension for every
$\theta \in (0, 1)$: $\dim_{\mathrm{L}}^{\theta}(A) \le \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem lowerSpectrum_le_upperBoxDim {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (A : Set X) :
    lowerSpectrum θ A ≤ upperBoxDim A :=
  (lowerSpectrum_le_lowerBoxDim hθ₀ hθ₁ A).trans (lowerBoxDim_le_upperBoxDim A)

/-- The lower spectrum is bounded above by the Assouad dimension for every $\theta \in (0, 1)$:
$\dim_{\mathrm{L}}^{\theta}(A) \le \dim_{\mathrm{A}}(A)$. -/
theorem lowerSpectrum_le_assouadDim {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (A : Set X) :
    lowerSpectrum θ A ≤ assouadDim A := by
  refine iSup₂_le fun s ⟨c, ⟨x₀, hx₀⟩, hc, hlow⟩ ↦ le_iInf₂ fun t ⟨C, hup⟩ ↦ ?_
  by_contra! hts
  have hdiff_nn : 0 < s - t := tsub_pos_of_lt (by exact_mod_cast hts)
  obtain ⟨δ, hδ0, hδ1, hbig⟩ :=
    exists_pos_lt_one_forall_lt_mul_div_rpow_inv (C : ℝ) hθ₀ hθ₁ hc hdiff_nn
  let R : ℝ≥0 := δ / 2
  have hR0 : 0 < R := half_pos hδ0
  have hRδ : R < δ := NNReal.half_lt_self hδ0.ne'
  have hR1 : R < 1 := hRδ.trans hδ1
  have hRpow_lt : R ^ θ⁻¹ < R := rpow_inv_lt_self hθ₀ hθ₁ hR0 hR1
  have hsub : A ∩ ball x₀ (R : ℝ) ⊆ A ∩ closedBall x₀ (R : ℝ) :=
    inter_subset_inter_right A ball_subset_closedBall
  have hcomb : (↑(c * (R / R ^ θ⁻¹) ^ (s : ℝ)) : ℝ≥0∞) ≤ ↑(C * (R / R ^ θ⁻¹) ^ (t : ℝ)) :=
    (hlow hx₀ hR0 hR1).trans
      ((ENat.toENNReal_mono (externalCoveringNumber_mono_set hsub)).trans
        (hup hx₀ (NNReal.rpow_pos hR0) hRpow_lt.le))
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  push_cast at hcomb
  have hratio_pos : (0 : ℝ) < (R : ℝ) / (R : ℝ) ^ θ⁻¹ :=
    div_pos (NNReal.coe_pos.mpr hR0) (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hR0) _)
  have hgt := hbig hR0 hRδ
  push_cast at hgt
  rw [NNReal.coe_sub (le_of_lt (by exact_mod_cast hts))] at hgt
  have hmul := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hratio_pos (t : ℝ))
  rw [mul_assoc, ← Real.rpow_add hratio_pos, sub_add_cancel] at hmul
  linarith

end ComparisonHierarchy

/-! ### Exact Euclidean Evaluations and Nontrivial Witnesses -/

section ExactEvaluations

/-- Positive lower-spectrum scaling witness on $[0, 1] \subseteq \mathbb{R}$: for every
$\theta \in (0, 1)$, $[0, 1]$ satisfies $(1 / 4, \theta, 1)$-lower spectrum scaling. -/
theorem hasLowerSpectrumScaling_Icc_zero_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    HasLowerSpectrumScaling (1 / 4) θ 1 (Icc (0 : ℝ) 1) :=
  hasLowerDimScaling_Icc_zero_one.hasLowerSpectrumScaling hθ₀ hθ₁

/-- The lower spectrum of $[0, 1] \subseteq \mathbb{R}$ is $1$ for every $\theta \in (0, 1)$. -/
theorem lowerSpectrum_Icc_zero_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    lowerSpectrum θ (Icc (0 : ℝ) 1) = 1 :=
  le_antisymm
    ((lowerSpectrum_le_lowerBoxDim hθ₀ hθ₁ _).trans_eq lowerBoxDim_Icc_zero_one)
    (lowerDim_Icc_zero_one.symm.trans_le (lowerDim_le_lowerSpectrum hθ₀ hθ₁ _))

/-- Exact lower spectrum $\dim_{\mathrm{L}}^{\theta}([0, 1]^d) = d$ of the Euclidean unit cube
$[0, 1]^d \subseteq \mathbb{R}^d$ for every $\theta \in (0, 1)$. -/
theorem lowerSpectrum_euclideanUnitCube {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (d : ℕ) :
    lowerSpectrum θ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = d :=
  le_antisymm
    ((lowerSpectrum_le_assouadDim hθ₀ hθ₁ _).trans_eq (assouadDim_euclideanUnitCube d))
    ((lowerDim_euclideanUnitCube d).symm.trans_le (lowerDim_le_lowerSpectrum hθ₀ hθ₁ _))

/-- Upper bound $\dim_{\mathrm{A}}(\mathbb{R}^d) \le d$ for Euclidean space $\mathbb{R}^d$. -/
private lemma assouadDim_univ_euclideanSpace_le (d : ℕ) :
    assouadDim (univ : Set (EuclideanSpace ℝ (Fin d))) ≤ d := by
  have hAhl := isAhlforsRegularUpTo_volume_euclideanSpace d
  let C : ℝ≥0 := Real.toNNReal (4 ^ (d : ℝ))
  have hAss : IsAssouadHomogeneous (max C 1) d (univ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x _ r R hr hrR
    have hb := (hAhl.externalCoveringNumber_inter_closedBall_le (mem_univ x)
      (NNReal.coe_pos.mpr (hr.trans_le hrR)) ENNReal.ofReal_lt_top (half_pos hr)
      (by exact_mod_cast (NNReal.half_le_self r).trans hrR)).2
    rw [(by ext; push_cast; ring : (2 : ℝ≥0) * (r / 2) = r)] at hb
    have hω_pos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := hAhl.c₁_pos
    have h4 : (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (d : ℝ) = (4 : ℝ) ^ (d : ℝ) := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    have heq : 2 ^ (d : ℝ) * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) /
          volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ((R : ℝ) / ((r / 2 : ℝ≥0) : ℝ)) ^ (d : ℝ) =
        (4 : ℝ) ^ (d : ℝ) * ((R : ℝ) / (r : ℝ)) ^ (d : ℝ) := by
      rw [mul_div_cancel_right₀ _ hω_pos.ne',
        (by rw [NNReal.coe_div, NNReal.coe_ofNat]; ring :
          (R : ℝ) / ((r / 2 : ℝ≥0) : ℝ) = 2 * ((R : ℝ) / (r : ℝ))),
        Real.mul_rpow zero_le_two (by positivity), ← mul_assoc, h4]
    have hC_le : (4 : ℝ) ^ (d : ℝ) ≤ ((max C 1 : ℝ≥0) : ℝ) :=
      (Real.coe_toNNReal _ (by positivity)).symm.trans_le (NNReal.coe_le_coe.mpr (le_max_left C 1))
    rw [heq] at hb
    refine hb.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_le (by positivity))
  simpa only [ENNReal.coe_natCast] using assouadDim_le_of_isAssouadHomogeneous hAss

/-- Exact lower spectrum $\dim_{\mathrm{L}}^{\theta}(\mathbb{R}^d) = d$ of Euclidean space
$\mathbb{R}^d$ for every $\theta \in (0, 1)$. -/
theorem lowerSpectrum_univ_euclideanSpace {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (d : ℕ) :
    lowerSpectrum θ (univ : Set (EuclideanSpace ℝ (Fin d))) = d :=
  le_antisymm
    ((lowerSpectrum_le_assouadDim hθ₀ hθ₁ _).trans (assouadDim_univ_euclideanSpace_le d))
    ((lowerDim_univ_euclideanSpace d).symm.trans_le (lowerDim_le_lowerSpectrum hθ₀ hθ₁ _))

end ExactEvaluations

end Metric
