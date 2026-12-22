/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SingularFirstOrder.Shooting
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Canonical Shooting Solutions and Critical Speed Thresholds for Singular First-Order ODEs

Canonical backward-shooting families, parameter continuity, and critical speed thresholds for the
singular first-order ordinary differential equation
$$z'(\varphi) = h(\varphi) - c - \frac{q(\varphi)}{z(\varphi)}, \qquad z(\varphi) < 0, \qquad
  \varphi \in (\sigma_1, \sigma_2),$$
on compact intervals $[\sigma_1, \sigma_2]$:

1. **Canonical right-zero and right-negative shooting solutions (`ODE.rightZeroSol`,
   `ODE.rightNegSol`)**: canonical choices $\zeta_c$ (`ζ_c σ₂ = 0`) and $z_{c, s}$
   (`z_{c, s} σ₂ = s` for `s < 0`), uniqueness characterizations, strict monotonicity in `c`,
   uniform decay
   $\zeta_c \to 0$ on $[\sigma_1, \sigma_2]$ as $c \to +\infty$, uniform continuous dependence
   $\zeta_{c'} \to \zeta_c$ as $c' \to c$, and uniform right-endpoint approximation
   $z_{c, s} \to \zeta_c$ as $s \to 0^-$.
2. **Critical speed threshold (`ODE.shootingThreshold`)**: extended-real threshold
   $c^*(q; h; \sigma_1, \sigma_2) = \sup \{ c \in \mathbb{R} : \zeta_c(\sigma_1) < 0 \} \in
   (-\infty, \infty]$, lower bound $h(\sigma_1) \le c^*$, sharp equivalences
   $\zeta_c(\sigma_1) < 0 \iff c < c^*$ and $\zeta_c(\sigma_1) = 0 \iff c^* \le c$, existence of
   left-zero solutions iff $c^* \le c$, monotonicity in $(q, h)$, and spatial/affine-forcing shift
   invariances.
3. **Admissible right-negative family and lower endpoint threshold (`ODE.admissibleRightNegSet`,
   `ODE.lowerRightNegThreshold`)**: for $c > c^*$, characterization of negative right-endpoint
   values $s < 0$ admitting a negative solution vanishing at $\sigma_1$ as the half-open interval
   $[\beta(c), 0)$ with $\beta(c) \in (-\infty, 0)$, together with properties of the extremal
   solution $z_{c, \beta(c)}$.
4. **Concrete threshold benchmarks and sharpness witnesses**: exact finite threshold $c^* = 0$ and
   explicit two-sided bounds on $\beta(5)$ for a cubic-quadratic polynomial system, alongside an
   exact infinite threshold $c^* = \top$ for $q(\varphi) = \sqrt{\varphi(1 - \varphi)}$ showing
   that the extended-real codomain $(-\infty, \infty]$ is essential.

## Main declarations

* `ODE.rightZeroSol`, `ODE.rightZeroSol_def`, `ODE.rightZeroSol_right`, `ODE.rightZeroSol_of_le`,
  `ODE.isSingularFirstOrderNegSol_rightZeroSol`, `ODE.eqOn_rightZeroSol_of_right_zero`,
  `ODE.rightZeroSol_nonpos_on_Icc`, `ODE.rightZeroSol_left_nonpos`, `ODE.rightZeroSol_mono_c`,
  `ODE.monotone_rightZeroSol_eval`, `ODE.rightZeroSol_lt_of_lt`, `ODE.rightZeroSol_left_lt_of_lt`,
  `ODE.rightZeroSol_lt_on_Ico_of_lt`, `ODE.tendstoUniformlyOn_rightZeroSol_atTop`,
  `ODE.tendsto_rightZeroSol_left_atTop`, `ODE.tendstoUniformlyOn_rightZeroSol_nhds`,
  `ODE.continuous_rightZeroSol_eval`, `ODE.continuous_rightZeroSol_left`.
* `ODE.rightNegSol`, `ODE.rightNegSol_def`, `ODE.rightNegSol_right`,
  `ODE.isSingularFirstOrderNegSol_rightNegSol`, `ODE.eqOn_rightNegSol_of_right_eq`,
  `ODE.rightNegSol_mono`, `ODE.rightNegSol_le_rightZeroSol`,
  `ODE.rightNegSol_lt_rightZeroSol_on_Ioc`, `ODE.tendstoUniformlyOn_rightNegSol_nhdsLT_zero`.
* `ODE.shootingThreshold`, `ODE.shootingThreshold_def`, `ODE.shootingThreshold_of_le`,
  `ODE.coe_apply_left_le_shootingThreshold`, `ODE.shootingThreshold_ne_bot`,
  `ODE.bot_lt_shootingThreshold`, `ODE.rightZeroSol_left_neg_iff_lt_shootingThreshold`,
  `ODE.rightZeroSol_left_eq_zero_iff_shootingThreshold_le`,
  `ODE.exists_negSol_left_zero_right_zero_iff`, `ODE.exists_negSol_left_zero_iff`,
  `ODE.rightZeroSol_antitone_qh`, `ODE.shootingThreshold_mono_qh`, `ODE.rightZeroSol_shift`,
  `ODE.shootingThreshold_shift`, `ODE.rightZeroSol_translate`, `ODE.shootingThreshold_translate`,
  `ODE.rightZeroSol_affine_shift`, `ODE.shootingThreshold_affine_shift`.
* `ODE.admissibleRightNegSet`, `ODE.admissibleRightNegSet_def`, `ODE.mem_admissibleRightNegSet_iff`,
  `ODE.mem_admissibleRightNegSet_iff_rightNegSol`, `ODE.neg_mul_sub_le_right_of_left_zero`,
  `ODE.bddBelow_admissibleRightNegSet`, `ODE.admissibleRightNegSet_upward_closed`,
  `ODE.admissibleRightNegSet_eq_empty_of_lt_shootingThreshold`,
  `ODE.nonempty_admissibleRightNegSet_of_shootingThreshold_lt`,
  `ODE.lowerRightNegThreshold`, `ODE.lowerRightNegThreshold_def`,
  `ODE.lowerRightNegThreshold_neg`, `ODE.lowerRightNegThreshold_mem_admissibleRightNegSet`,
  `ODE.admissibleRightNegSet_eq_Ico`, `ODE.exists_negSol_left_zero_right_eq_iff`,
  `ODE.existsUnique_negSol_left_zero_right_eq_iff`,
  `ODE.isSingularFirstOrderNegSol_rightNegSol_lowerRightNegThreshold`,
  `ODE.rightNegSol_lowerRightNegThreshold_left`,
  `ODE.rightNegSol_lowerRightNegThreshold_lt_rightZeroSol`.
* `ODE.shootingThreshold_cubic_witness`, `ODE.lowerRightNegThreshold_cubic_bounds`,
  `ODE.shootingThreshold_sqrt_eq_top`.

## References

* Diego Berti, Andrea Corli, Luisa Malaguti, *Diffusion-convection reaction equations with
  sign-changing diffusivity and bistable reaction term*, arXiv:2107.10530 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace ODE

/-! ## 1. Canonical Right-Zero and Right-Negative Shooting Solutions -/

section CanonicalShooting

private lemma exists_neg_lower_bound_of_continuousOn {w : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hw : ContinuousOn w (Icc σ₁ σ₂)) :
    ∃ M : ℝ, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ w φ := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ⟨K, fun φ hφ ↦ ?_⟩
  have habs : |w φ| ≤ K := by simpa only [Real.norm_eq_abs] using hK φ hφ
  exact (abs_le.mp habs).1

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The canonical right-zero shooting solution `ζ_c` of `z' = h - c - q / z`, `z < 0` on
`(σ₁, σ₂)` satisfying `ζ_c σ₂ = 0` when `σ₁ < σ₂`, `h` and `q` are continuous on `[σ₁, σ₂]`, and
`0 < q` on `(σ₁, σ₂)`, defaulting to `0` outside that domain. -/
def rightZeroSol (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) (φ : ℝ) : ℝ :=
  @dite ℝ (σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
    ∀ t ∈ Ioo σ₁ σ₂, 0 < q t) (Classical.propDecidable _)
    (fun hcond ↦ (exists_isSingularFirstOrderNegSol_right_zero (c := c)
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose φ)
    (fun _ ↦ 0)

/-- Defining equality for `ODE.rightZeroSol`. -/
theorem rightZeroSol_def (q h : ℝ → ℝ) (σ₁ σ₂ c φ : ℝ) :
    rightZeroSol q h σ₁ σ₂ c φ =
      @dite ℝ (σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
        ∀ t ∈ Ioo σ₁ σ₂, 0 < q t) (Classical.propDecidable _)
        (fun hcond ↦ (exists_isSingularFirstOrderNegSol_right_zero (c := c)
          hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose φ)
        (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem rightZeroSol_right (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) :
    rightZeroSol q h σ₁ σ₂ c σ₂ = 0 := by
  classical
  rw [rightZeroSol_def]
  split_ifs with hcond
  · exact (exists_isSingularFirstOrderNegSol_right_zero (c := c)
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.2
  · rfl

@[simp, grind =]
theorem rightZeroSol_of_le {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) (c φ : ℝ) :
    rightZeroSol q h σ₁ σ₂ c φ = 0 := by
  classical
  rw [rightZeroSol_def]
  split_ifs with hcond
  · exact absurd hcond.1 (not_lt.mpr hσ)
  · rfl

/-- Under the standing regularity and positivity hypotheses, `ODE.rightZeroSol` is a negative
solution of `z' = h - c - q / z` on `(σ₁, σ₂)`. -/
theorem isSingularFirstOrderNegSol_rightZeroSol {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (c : ℝ) :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c (rightZeroSol q h σ₁ σ₂ c) := by
  have hcond : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
      ∀ t ∈ Ioo σ₁ σ₂, 0 < q t := ⟨hσ, hh, hq, hq_pos⟩
  have heq : rightZeroSol q h σ₁ σ₂ c =
      (exists_isSingularFirstOrderNegSol_right_zero (c := c)
        hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose := by
    ext φ
    classical
    rw [rightZeroSol_def]
    split_ifs
    rfl
  rw [heq]
  exact (exists_isSingularFirstOrderNegSol_right_zero (c := c)
    hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.1

/-- Uniqueness characterization of `ODE.rightZeroSol`: every negative solution vanishing at `σ₂`
agrees with `rightZeroSol` on `[σ₁, σ₂]`. -/
theorem eqOn_rightZeroSol_of_right_zero {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ)
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hz_right : z σ₂ = 0) :
    EqOn z (rightZeroSol q h σ₁ σ₂ c) (Icc σ₁ σ₂) :=
  eqOn_Icc_of_right_zero hz (isSingularFirstOrderNegSol_rightZeroSol hz.lt hh hq hq_pos c)
    (fun φ hφ ↦ (hq_pos φ hφ).le) hz_right (rightZeroSol_right q h σ₁ σ₂ c)

/-- `ODE.rightZeroSol` is unconditionally nonpositive on `[σ₁, σ₂]`. -/
theorem rightZeroSol_nonpos_on_Icc (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) {φ : ℝ}
    (hφ : φ ∈ Icc σ₁ σ₂) : rightZeroSol q h σ₁ σ₂ c φ ≤ 0 := by
  classical
  rw [rightZeroSol_def]
  split_ifs with hcond
  · exact (exists_isSingularFirstOrderNegSol_right_zero (c := c)
      hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.1.nonpos_on_Icc hφ
  · rfl

/-- `ODE.rightZeroSol` is unconditionally nonpositive at the left endpoint `σ₁`. -/
theorem rightZeroSol_left_nonpos (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) :
    rightZeroSol q h σ₁ σ₂ c σ₁ ≤ 0 := by
  rcases le_or_gt σ₂ σ₁ with hle | hlt
  · simp [hle]
  · exact rightZeroSol_nonpos_on_Icc q h σ₁ σ₂ c (left_mem_Icc.mpr hlt.le)

/-- Weak monotonicity of `ODE.rightZeroSol` with respect to the speed `c` on `[σ₁, σ₂]`. -/
theorem rightZeroSol_mono_c (q h : ℝ → ℝ) (σ₁ σ₂ : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {φ : ℝ} (hφ : φ ∈ Icc σ₁ σ₂) :
    rightZeroSol q h σ₁ σ₂ c₁ φ ≤ rightZeroSol q h σ₁ σ₂ c₂ φ := by
  by_cases hcond : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
      ∀ t ∈ Ioo σ₁ σ₂, 0 < q t
  · exact le_on_Icc_of_right_le
      (isSingularFirstOrderNegSol_rightZeroSol hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 c₁)
      (isSingularFirstOrderNegSol_rightZeroSol hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2 c₂)
      hc (fun t ht ↦ (hcond.2.2.2 t ht).le) (by simp) φ hφ
  · classical
    rw [rightZeroSol_def, rightZeroSol_def]
    split_ifs
    rfl

/-- Pointwise monotonicity of `c ↦ rightZeroSol q h σ₁ σ₂ c φ` for every `φ ∈ [σ₁, σ₂]`. -/
theorem monotone_rightZeroSol_eval (q h : ℝ → ℝ) (σ₁ σ₂ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Icc σ₁ σ₂) : Monotone (fun c ↦ rightZeroSol q h σ₁ σ₂ c φ) :=
  fun _ _ hc ↦ rightZeroSol_mono_c q h σ₁ σ₂ hc hφ

/-- Strict interior comparison `ζ_{c₁} φ < ζ_{c₂} φ` on `(σ₁, σ₂)` whenever `c₁ < c₂`. -/
theorem rightZeroSol_lt_of_lt {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : c₁ < c₂) :
    ∀ φ ∈ Ioo σ₁ σ₂, rightZeroSol q h σ₁ σ₂ c₁ φ < rightZeroSol q h σ₁ σ₂ c₂ φ :=
  lt_on_Ioo_of_lt (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₁)
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₂)
    hc (fun φ hφ ↦ (hq_pos φ hφ).le) (by simp)

/-- Strict left-endpoint separation `ζ_{c₁} σ₁ < ζ_{c₂} σ₁` when `c₁ < c₂` and `ζ_{c₁} σ₁ < 0`. -/
theorem rightZeroSol_left_lt_of_lt {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : c₁ < c₂)
    (hneg : rightZeroSol q h σ₁ σ₂ c₁ σ₁ < 0) :
    rightZeroSol q h σ₁ σ₂ c₁ σ₁ < rightZeroSol q h σ₁ σ₂ c₂ σ₁ :=
  lt_at_left_of_lt_of_neg (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₁)
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₂)
    hc (fun φ hφ ↦ (hq_pos φ hφ).le) hq (by simp) hneg

/-- Strict comparison `ζ_{c₁} φ < ζ_{c₂} φ` on `[σ₁, σ₂)` when `c₁ < c₂` and `ζ_{c₁} σ₁ < 0`. -/
theorem rightZeroSol_lt_on_Ico_of_lt {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : c₁ < c₂)
    (hneg : rightZeroSol q h σ₁ σ₂ c₁ σ₁ < 0) :
    ∀ φ ∈ Ico σ₁ σ₂, rightZeroSol q h σ₁ σ₂ c₁ φ < rightZeroSol q h σ₁ σ₂ c₂ φ :=
  lt_on_Ico_of_lt_of_neg (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₁)
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₂)
    hc (fun φ hφ ↦ (hq_pos φ hφ).le) hq (by simp) hneg

/-- **Uniform decay of `ζ_c` to `0` as `c → +∞`**: `rightZeroSol q h σ₁ σ₂ c` converges uniformly
to `0` on `[σ₁, σ₂]` as `c → +∞`. -/
theorem tendstoUniformlyOn_rightZeroSol_atTop {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    TendstoUniformlyOn (fun c ↦ rightZeroSol q h σ₁ σ₂ c) 0 atTop (Icc σ₁ σ₂) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨Q₀, hQ₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  let H : ℝ := max H₀ 0
  let Q : ℝ := max Q₀ 0
  have hQ_nn : 0 ≤ Q := le_max_right _ _
  let C : ℝ := H + 2 * Q / ε + 1
  refine eventually_atTop.mpr ⟨C, fun c hc φ₀ hφ₀ ↦ ?_⟩
  have hζ_sol := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  have hnonpos : rightZeroSol q h σ₁ σ₂ c φ₀ ≤ 0 := hζ_sol.nonpos_on_Icc hφ₀
  have hgt : -ε < rightZeroSol q h σ₁ σ₂ c φ₀ := by
    by_contra hle
    push Not at hle
    have hφ₀_lt : φ₀ < σ₂ := lt_of_le_of_ne hφ₀.2 fun heq ↦ by
      rw [heq, rightZeroSol_right] at hle; linarith
    let S : Set ℝ := Icc φ₀ σ₂ ∩ (rightZeroSol q h σ₁ σ₂ c) ⁻¹' Ici (-ε / 2)
    have hS_closed : IsClosed S :=
      (hζ_sol.continuousOn.mono (Icc_subset_Icc_left hφ₀.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨σ₂, right_mem_Icc.mpr hφ₀_lt.le,
      by simp only [mem_preimage, mem_Ici, rightZeroSol_right]; linarith⟩
    have hS_bdd : BddBelow S := ⟨φ₀, fun _ ht ↦ ht.1.1⟩
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_gt : φ₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
      have : -ε / 2 ≤ rightZeroSol q h σ₁ σ₂ c φ₀ := heq ▸ htstar_mem.2
      linarith
    have hanti : AntitoneOn (rightZeroSol q h σ₁ σ₂ c) (Icc φ₀ tstar) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t ↦ h t - c - q t / rightZeroSol q h σ₁ σ₂ c t) (convex_Icc φ₀ tstar)
        (hζ_sol.continuousOn.mono (Icc_subset_Icc hφ₀.1 htstar_mem.1.2))
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Icc] at ht
        exact (hζ_sol.hasDerivAt ⟨hφ₀.1.trans_lt ht.1,
          ht.2.trans_le htstar_mem.1.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have ht_oo : t ∈ Ioo σ₁ σ₂ := ⟨hφ₀.1.trans_lt ht.1, ht.2.trans_le htstar_mem.1.2⟩
        have ht_cc : t ∈ Icc σ₁ σ₂ := Ioo_subset_Icc_self ht_oo
        have hζ_lt : rightZeroSol q h σ₁ σ₂ c t < -ε / 2 := by
          by_contra hge
          push Not at hge
          exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans htstar_mem.1.2⟩, hge⟩)
        have hh_le : h t ≤ H :=
          (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hH₀ t ht_cc : |h t| ≤ H₀).trans
            (le_max_left _ _))
        have hq_le : q t ≤ Q :=
          (le_abs_self _).trans ((by simpa [Real.norm_eq_abs] using hQ₀ t ht_cc : |q t| ≤ Q₀).trans
            (le_max_left _ _))
        have hdiv_le : -q t / rightZeroSol q h σ₁ σ₂ c t ≤ 2 * Q / ε := by
          have hpos_den : 0 < -rightZeroSol q h σ₁ σ₂ c t := by linarith
          have heq_div : -q t / rightZeroSol q h σ₁ σ₂ c t = q t / (-rightZeroSol q h σ₁ σ₂ c t) :=
            by ring
          rw [heq_div]
          calc q t / (-rightZeroSol q h σ₁ σ₂ c t)
            _ ≤ Q / (ε / 2) := div_le_div₀ hQ_nn hq_le (half_pos hε) (by linarith)
            _ = 2 * Q / ε := by ring
        have hderiv_le : h t - c - q t / rightZeroSol q h σ₁ σ₂ c t ≤ -1 := by
          have : h t - c - q t / rightZeroSol q h σ₁ σ₂ c t =
              h t - c + (-q t / rightZeroSol q h σ₁ σ₂ c t) := by ring
          rw [this]
          dsimp [C] at hc
          linarith
        exact hderiv_le.trans (by norm_num)
    have hstep := hanti (left_mem_Icc.mpr htstar_gt.le) (right_mem_Icc.mpr htstar_gt.le)
      htstar_gt.le
    have htstar_ge : -ε / 2 ≤ rightZeroSol q h σ₁ σ₂ c tstar := htstar_mem.2
    linarith
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hnonpos]
  linarith

/-- **Asymptotic vanishing at `σ₁`**: `lim_{c → +∞} ζ_c(σ₁) = 0`. -/
theorem tendsto_rightZeroSol_left_atTop {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    Tendsto (fun c ↦ rightZeroSol q h σ₁ σ₂ c σ₁) atTop (𝓝 0) :=
  (tendstoUniformlyOn_rightZeroSol_atTop hσ hh hq hq_pos).tendsto_at (left_mem_Icc.mpr hσ.le)

/-- **Uniform continuous dependence of `ζ_c` on `c`**: `rightZeroSol q h σ₁ σ₂ c'` converges
uniformly on `[σ₁, σ₂]` to `rightZeroSol q h σ₁ σ₂ c` as `c' → c`. -/
theorem tendstoUniformlyOn_rightZeroSol_nhds {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    TendstoUniformlyOn (fun c' ↦ rightZeroSol q h σ₁ σ₂ c')
      (rightZeroSol q h σ₁ σ₂ c) (𝓝 c) (Icc σ₁ σ₂) := by
  have hζc := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  -- 1. Left approximation `c - 1 / (n + 1) ↑ c`.
  let cL : ℕ → ℝ := fun n ↦ c - 1 / ((n : ℝ) + 1)
  have hcL_tend : Tendsto cL atTop (𝓝 c) := by
    simpa [cL] using tendsto_const_nhds.sub tendsto_inv_nat_add_one
  have hzL_mono : ∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ rightZeroSol q h σ₁ σ₂ (cL n) φ) :=
    fun φ hφ m n hmn ↦ rightZeroSol_mono_c q h σ₁ σ₂ (by dsimp [cL]; gcongr) hφ
  obtain ⟨ML, hML⟩ := exists_neg_lower_bound_of_continuousOn
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos (c - 1)).continuousOn
  have hzL_bdd : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -ML ≤ rightZeroSol q h σ₁ σ₂ (cL n) φ := fun n φ hφ ↦ by
    have hc_le : c - 1 ≤ cL n := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      dsimp [cL]; linarith
    exact (hML φ hφ).trans (rightZeroSol_mono_c q h σ₁ σ₂ hc_le hφ)
  let zL : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, rightZeroSol q h σ₁ σ₂ (cL n) φ
  have hzL_lim : ∀ φ ∈ Icc σ₁ σ₂,
      Tendsto (fun n ↦ rightZeroSol q h σ₁ σ₂ (cL n) φ) atTop (𝓝 (zL φ)) := fun φ hφ ↦
    tendsto_atTop_ciSup (hzL_mono φ hφ)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact rightZeroSol_nonpos_on_Icc q h σ₁ σ₂ (cL n) hφ⟩
  have hzL_neg : ∀ φ ∈ Ioo σ₁ σ₂, zL φ < 0 := fun φ hφ ↦ by
    have hle : zL φ ≤ rightZeroSol q h σ₁ σ₂ c φ :=
      ciSup_le fun n ↦ rightZeroSol_mono_c q h σ₁ σ₂
        (by dsimp [cL]; linarith [ show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity ])
        (Ioo_subset_Icc_self hφ)
    exact hle.trans_lt (hζc.neg_on_Ioo hφ)
  obtain ⟨hzL_sol, hzL_unif⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq hcL_tend
    (fun n ↦ isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos (cL n))
    (Or.inl hzL_mono) hzL_bdd hzL_lim hzL_neg
  have hzL_right : zL σ₂ = 0 := tendsto_nhds_unique
    ((hzL_lim σ₂ (right_mem_Icc.mpr hσ.le)).congr fun n ↦ rightZeroSol_right q h σ₁ σ₂ (cL n))
    tendsto_const_nhds
  have hzL_eq := eqOn_rightZeroSol_of_right_zero hh hq hq_pos hzL_sol hzL_right
  have hUnifL : TendstoUniformlyOn (fun n ↦ rightZeroSol q h σ₁ σ₂ (cL n))
      (rightZeroSol q h σ₁ σ₂ c) atTop (Icc σ₁ σ₂) := hzL_unif.congr_right hzL_eq
  -- 2. Right approximation `c + 1 / (n + 1) ↓ c`.
  let cR : ℕ → ℝ := fun n ↦ c + 1 / ((n : ℝ) + 1)
  have hcR_tend : Tendsto cR atTop (𝓝 c) := by
    simpa [cR] using tendsto_const_nhds.add tendsto_inv_nat_add_one
  have hzR_anti : ∀ φ ∈ Icc σ₁ σ₂, Antitone (fun n ↦ rightZeroSol q h σ₁ σ₂ (cR n) φ) :=
    fun φ hφ m n hmn ↦ rightZeroSol_mono_c q h σ₁ σ₂ (by dsimp [cR]; gcongr) hφ
  obtain ⟨MR, hMR⟩ := exists_neg_lower_bound_of_continuousOn hζc.continuousOn
  have hzR_bdd : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -MR ≤ rightZeroSol q h σ₁ σ₂ (cR n) φ := fun n φ hφ ↦
    (hMR φ hφ).trans (rightZeroSol_mono_c q h σ₁ σ₂
      (by dsimp [cR]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]) hφ)
  let zR : ℝ → ℝ := fun φ ↦ ⨅ n : ℕ, rightZeroSol q h σ₁ σ₂ (cR n) φ
  have hzR_lim : ∀ φ ∈ Icc σ₁ σ₂,
      Tendsto (fun n ↦ rightZeroSol q h σ₁ σ₂ (cR n) φ) atTop (𝓝 (zR φ)) := fun φ hφ ↦
    tendsto_atTop_ciInf (hzR_anti φ hφ) ⟨-MR, by rintro _ ⟨n, rfl⟩; exact hzR_bdd n φ hφ⟩
  obtain ⟨hzR_cont, _, hzR_nonpos, hzR_int⟩ :=
    continuousOn_and_sq_integral_of_monotone_negSol hh hq hcR_tend
      (fun n ↦ isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos (cR n))
      (Or.inr hzR_anti) hzR_bdd hzR_lim
  have hzR_neg : ∀ φ ∈ Ioo σ₁ σ₂, zR φ < 0 :=
    neg_on_Ioo_of_sq_div_two_integral_eq hh hq hq_pos hzR_cont
      (fun φ hφ ↦ hzR_nonpos φ (Ioo_subset_Icc_self hφ)) hzR_int
  obtain ⟨hzR_sol, hzR_unif⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq hcR_tend
    (fun n ↦ isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos (cR n))
    (Or.inr hzR_anti) hzR_bdd hzR_lim hzR_neg
  have hzR_right : zR σ₂ = 0 := tendsto_nhds_unique
    ((hzR_lim σ₂ (right_mem_Icc.mpr hσ.le)).congr fun n ↦ rightZeroSol_right q h σ₁ σ₂ (cR n))
    tendsto_const_nhds
  have hzR_eq := eqOn_rightZeroSol_of_right_zero hh hq hq_pos hzR_sol hzR_right
  have hUnifR : TendstoUniformlyOn (fun n ↦ rightZeroSol q h σ₁ σ₂ (cR n))
      (rightZeroSol q h σ₁ σ₂ c) atTop (Icc σ₁ σ₂) := hzR_unif.congr_right hzR_eq
  -- 3. Squeeze any `c' ∈ (c - δ, c + δ)` between `cL N` and `cR N`.
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnifL ε hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnifR ε hε)
  let N : ℕ := max N₁ N₂
  have hcL_lt : cL N < c := by
    dsimp [cL]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hcR_gt : c < cR N := by
    dsimp [cR]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  refine Filter.mem_of_superset (Ioo_mem_nhds hcL_lt hcR_gt) fun c' hc' φ hφ ↦ ?_
  have hdL : |rightZeroSol q h σ₁ σ₂ c φ - rightZeroSol q h σ₁ σ₂ (cL N) φ| < ε := by
    simpa only [Real.dist_eq] using hN₁ N (le_max_left _ _) φ hφ
  have hdR : |rightZeroSol q h σ₁ σ₂ c φ - rightZeroSol q h σ₁ σ₂ (cR N) φ| < ε := by
    simpa only [Real.dist_eq] using hN₂ N (le_max_right _ _) φ hφ
  have hleL : rightZeroSol q h σ₁ σ₂ (cL N) φ ≤ rightZeroSol q h σ₁ σ₂ c' φ :=
    rightZeroSol_mono_c q h σ₁ σ₂ hc'.1.le hφ
  have hleR : rightZeroSol q h σ₁ σ₂ c' φ ≤ rightZeroSol q h σ₁ σ₂ (cR N) φ :=
    rightZeroSol_mono_c q h σ₁ σ₂ hc'.2.le hφ
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hdR).1], by linarith [(abs_lt.mp hdL).2]⟩

/-- Continuity of `c ↦ rightZeroSol q h σ₁ σ₂ c φ` on `ℝ` for every `φ ∈ [σ₁, σ₂]`. -/
theorem continuous_rightZeroSol_eval {q h : ℝ → ℝ} {σ₁ σ₂ φ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ t ∈ Ioo σ₁ σ₂, 0 < q t) (hφ : φ ∈ Icc σ₁ σ₂) :
    Continuous (fun c ↦ rightZeroSol q h σ₁ σ₂ c φ) :=
  continuous_iff_continuousAt.mpr fun c ↦
    (tendstoUniformlyOn_rightZeroSol_nhds (c := c) hσ hh hq hq_pos).tendsto_at hφ

/-- Continuity of the left-endpoint shooting map `c ↦ ζ_c(σ₁)` on `ℝ`. -/
theorem continuous_rightZeroSol_left {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ t ∈ Ioo σ₁ σ₂, 0 < q t) :
    Continuous (fun c ↦ rightZeroSol q h σ₁ σ₂ c σ₁) :=
  continuous_rightZeroSol_eval hσ hh hq hq_pos (left_mem_Icc.mpr hσ.le)

/-- The canonical backward-continued negative solution `z_{c, s}` on `(σ₁, σ₂)` satisfying
`z_{c, s} σ₂ = s` when `s < 0` and the standing regularity and positivity hypotheses hold,
defaulting to the constant `s` outside that domain. -/
def rightNegSol (q h : ℝ → ℝ) (σ₁ σ₂ c s : ℝ) (φ : ℝ) : ℝ :=
  @dite ℝ (σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
    (∀ t ∈ Ioo σ₁ σ₂, 0 < q t) ∧ s < 0) (Classical.propDecidable _)
    (fun hcond ↦ (exists_negSol_right_neg (c := c) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      (neg_pos.mpr hcond.2.2.2.2)).choose φ)
    (fun _ ↦ s)

/-- Defining equality for `ODE.rightNegSol`. -/
theorem rightNegSol_def (q h : ℝ → ℝ) (σ₁ σ₂ c s φ : ℝ) :
    rightNegSol q h σ₁ σ₂ c s φ =
      @dite ℝ (σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
        (∀ t ∈ Ioo σ₁ σ₂, 0 < q t) ∧ s < 0) (Classical.propDecidable _)
        (fun hcond ↦ (exists_negSol_right_neg (c := c) hcond.1 hcond.2.1 hcond.2.2.1
          hcond.2.2.2.1 (neg_pos.mpr hcond.2.2.2.2)).choose φ)
        (fun _ ↦ s) := rfl

@[simp, grind =]
theorem rightNegSol_right (q h : ℝ → ℝ) (σ₁ σ₂ c s : ℝ) :
    rightNegSol q h σ₁ σ₂ c s σ₂ = s := by
  classical
  rw [rightNegSol_def]
  split_ifs with hcond
  · have hr := (exists_negSol_right_neg (c := c) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      (neg_pos.mpr hcond.2.2.2.2)).choose_spec.2
    linarith
  · rfl

/-- Under the standing hypotheses and `s < 0`, `ODE.rightNegSol` is a negative solution of
`z' = h - c - q / z` on `(σ₁, σ₂)`. -/
theorem isSingularFirstOrderNegSol_rightNegSol {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hs : s < 0) :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c (rightNegSol q h σ₁ σ₂ c s) := by
  have hcond : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn q (Icc σ₁ σ₂) ∧
      (∀ t ∈ Ioo σ₁ σ₂, 0 < q t) ∧ s < 0 := ⟨hσ, hh, hq, hq_pos, hs⟩
  have heq : rightNegSol q h σ₁ σ₂ c s =
      (exists_negSol_right_neg (c := c) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        (neg_pos.mpr hcond.2.2.2.2)).choose := by
    ext φ
    classical
    rw [rightNegSol_def]
    split_ifs
    rfl
  rw [heq]
  exact (exists_negSol_right_neg (c := c) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
    (neg_pos.mpr hcond.2.2.2.2)).choose_spec.1

/-- Uniqueness characterization of `ODE.rightNegSol`: every negative solution satisfying `z σ₂ = s`
(`s < 0`) coincides with `rightNegSol q h σ₁ σ₂ c s` on `[σ₁, σ₂]`. -/
theorem eqOn_rightNegSol_of_right_eq {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ} {z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hs : s < 0)
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z) (hz_right : z σ₂ = s) :
    EqOn z (rightNegSol q h σ₁ σ₂ c s) (Icc σ₁ σ₂) :=
  eqOn_Icc_of_right_eq hz (isSingularFirstOrderNegSol_rightNegSol hz.lt hh hq hq_pos hs)
    (fun φ hφ ↦ (hq_pos φ hφ).le) (hz_right.trans (rightNegSol_right q h σ₁ σ₂ c s).symm)

/-- Joint monotonicity of `ODE.rightNegSol` in `(c, s)` for `s₁ ≤ s₂ < 0` and `c₁ ≤ c₂`. -/
theorem rightNegSol_mono {q h : ℝ → ℝ} {σ₁ σ₂ c₁ c₂ s₁ s₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : c₁ ≤ c₂) (hs : s₁ ≤ s₂) (hs₂ : s₂ < 0) :
    ∀ φ ∈ Icc σ₁ σ₂, rightNegSol q h σ₁ σ₂ c₁ s₁ φ ≤ rightNegSol q h σ₁ σ₂ c₂ s₂ φ :=
  le_on_Icc_of_right_le
    (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hs.trans_lt hs₂))
    (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos hs₂)
    hc (fun φ hφ ↦ (hq_pos φ hφ).le) (by simp [hs])

/-- Every right-negative solution `z_{c, s}` (`s < 0`) lies weakly below `ζ_c` on `[σ₁, σ₂]`. -/
theorem rightNegSol_le_rightZeroSol {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hs : s < 0) :
    ∀ φ ∈ Icc σ₁ σ₂, rightNegSol q h σ₁ σ₂ c s φ ≤ rightZeroSol q h σ₁ σ₂ c φ :=
  le_on_Icc_of_right_le (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos hs)
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c)
    le_rfl (fun φ hφ ↦ (hq_pos φ hφ).le) (by simp [hs.le])

/-- Strict separation `z_{c, s} φ < ζ_c φ` on `(σ₁, σ₂]` for every `s < 0`. -/
theorem rightNegSol_lt_rightZeroSol_on_Ioc {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hs : s < 0) :
    ∀ φ ∈ Ioc σ₁ σ₂, rightNegSol q h σ₁ σ₂ c s φ < rightZeroSol q h σ₁ σ₂ c φ :=
  lt_on_Ioc_of_right_lt (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos hs)
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c)
    le_rfl (fun φ hφ ↦ (hq_pos φ hφ).le) (hq.mono Ioo_subset_Icc_self) (by simp [hs])

/-- **Uniform convergence `z_{c, s} → ζ_c` as `s → 0⁻`**: `rightNegSol q h σ₁ σ₂ c s` converges
uniformly on `[σ₁, σ₂]` to `rightZeroSol q h σ₁ σ₂ c` along `𝓝[<] 0`. -/
theorem tendstoUniformlyOn_rightNegSol_nhdsLT_zero {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    TendstoUniformlyOn (fun s ↦ rightNegSol q h σ₁ σ₂ c s)
      (rightZeroSol q h σ₁ σ₂ c) (𝓝[<] 0) (Icc σ₁ σ₂) := by
  let sSeq : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hs_neg : ∀ n, sSeq n < 0 := fun n ↦ neg_neg_of_pos (by positivity)
  have hs_mono : Monotone sSeq := fun m n hmn ↦ by dsimp [sSeq]; gcongr
  have hz_mono : ∀ φ ∈ Icc σ₁ σ₂, Monotone (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n) φ) :=
    fun φ hφ _ _ hmn ↦ rightNegSol_mono hσ hh hq hq_pos le_rfl (hs_mono hmn) (hs_neg _) φ hφ
  obtain ⟨M, hM⟩ := exists_neg_lower_bound_of_continuousOn
    (isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos
      (by norm_num : (-1 : ℝ) < 0)).continuousOn
  have hz_bdd : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ rightNegSol q h σ₁ σ₂ c (sSeq n) φ := fun n φ hφ ↦ by
    have hs_ge : -1 ≤ sSeq n := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      dsimp [sSeq]; linarith
    exact (hM φ hφ).trans (rightNegSol_mono hσ hh hq hq_pos le_rfl hs_ge (hs_neg n) φ hφ)
  let zLim : ℝ → ℝ := fun φ ↦ ⨆ n : ℕ, rightNegSol q h σ₁ σ₂ c (sSeq n) φ
  have hz_lim : ∀ φ ∈ Icc σ₁ σ₂,
      Tendsto (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n) φ) atTop (𝓝 (zLim φ)) := fun φ hφ ↦
    tendsto_atTop_ciSup (hz_mono φ hφ) ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hs_neg n)).nonpos_on_Icc hφ⟩
  have hζc := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  have hz_neg : ∀ φ ∈ Ioo σ₁ σ₂, zLim φ < 0 := fun φ hφ ↦
    (ciSup_le fun n ↦ rightNegSol_le_rightZeroSol hσ hh hq hq_pos (hs_neg n) φ
      (Ioo_subset_Icc_self hφ)).trans_lt (hζc.neg_on_Ioo hφ)
  obtain ⟨hz_sol, hz_unif⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq tendsto_const_nhds
    (fun n ↦ isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hs_neg n))
    (Or.inl hz_mono) hz_bdd hz_lim hz_neg
  have hz_right : zLim σ₂ = 0 := by
    have hs_tend : Tendsto sSeq atTop (𝓝 0) := by simpa [sSeq] using tendsto_inv_nat_add_one.neg
    exact tendsto_nhds_unique
      ((hz_lim σ₂ (right_mem_Icc.mpr hσ.le)).congr fun n ↦
        rightNegSol_right q h σ₁ σ₂ c (sSeq n)) hs_tend
  have hUnifSeq : TendstoUniformlyOn (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n))
      (rightZeroSol q h σ₁ σ₂ c) atTop (Icc σ₁ σ₂) :=
    hz_unif.congr_right (eqOn_rightZeroSol_of_right_zero hh hq hq_pos hz_sol hz_right)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hUnifSeq ε hε)
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT (hs_neg N)) fun s hs φ hφ ↦ ?_
  have hdN : |rightZeroSol q h σ₁ σ₂ c φ - rightNegSol q h σ₁ σ₂ c (sSeq N) φ| < ε := by
    simpa only [Real.dist_eq] using hN N le_rfl φ hφ
  have hle₁ := rightNegSol_mono (c₁ := c) (c₂ := c) hσ hh hq hq_pos le_rfl hs.1.le hs.2 φ hφ
  have hle₂ := rightNegSol_le_rightZeroSol (c := c) hσ hh hq hq_pos hs.2 φ hφ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle₂)]
  linarith [(abs_lt.mp hdN).2]

end CanonicalShooting

/-! ## 2. Critical Speed Threshold `shootingThreshold` -/

section ShootingThreshold

private lemma ereal_eq_of_forall_le_coe_iff {x y : EReal}
    (h : ∀ r : ℝ, x ≤ (r : EReal) ↔ y ≤ (r : EReal)) : x = y := by
  induction x <;> induction y
  · rfl
  · exfalso
    rename_i b
    have hb := (h (b - 1)).mp bot_le
    norm_cast at hb
    linarith
  · exfalso
    have h0 := (h 0).mp bot_le
    simp at h0
  · exfalso
    rename_i a
    have ha := (h (a - 1)).mpr bot_le
    norm_cast at ha
    linarith
  · rename_i a b
    have hab : a ≤ b := by exact_mod_cast (h b).mpr le_rfl
    have hba : b ≤ a := by exact_mod_cast (h a).mp le_rfl
    exact congrArg Real.toEReal (le_antisymm hab hba)
  · exfalso
    rename_i a
    have ha := (h a).mp le_rfl
    simp at ha
  · exfalso
    have h0 := (h 0).mpr bot_le
    simp at h0
  · exfalso
    rename_i b
    have hb := (h b).mpr le_rfl
    simp at hb
  · rfl

/-- The critical shooting speed threshold
`c^*(q; h; σ₁, σ₂) = sup { c ∈ ℝ : ζ_c(σ₁) < 0 } : EReal`. -/
def shootingThreshold (q h : ℝ → ℝ) (σ₁ σ₂ : ℝ) : EReal :=
  sSup (Real.toEReal '' {c : ℝ | rightZeroSol q h σ₁ σ₂ c σ₁ < 0})

/-- Defining equality for `ODE.shootingThreshold`. -/
theorem shootingThreshold_def (q h : ℝ → ℝ) (σ₁ σ₂ : ℝ) :
    shootingThreshold q h σ₁ σ₂ =
      sSup (Real.toEReal '' {c : ℝ | rightZeroSol q h σ₁ σ₂ c σ₁ < 0}) := rfl

@[simp, grind =]
theorem shootingThreshold_of_le {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ} (hσ : σ₂ ≤ σ₁) :
    shootingThreshold q h σ₁ σ₂ = ⊥ := by
  rw [shootingThreshold_def]
  have hempty : {c : ℝ | rightZeroSol q h σ₁ σ₂ c σ₁ < 0} = ∅ := by
    ext c; simp [hσ]
  simp [hempty]

/-- For every `c < h σ₁`, the canonical right-zero solution satisfies `ζ_c σ₁ < 0`. -/
private lemma rightZeroSol_left_neg_of_lt_apply_left {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : c < h σ₁) :
    rightZeroSol q h σ₁ σ₂ c σ₁ < 0 := by
  have hζ := isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c
  have hcont_left : ContinuousWithinAt (fun t ↦ h t - c) (Icc σ₁ σ₂) σ₁ :=
    (hh σ₁ (left_mem_Icc.mpr hσ.le)).sub continuousWithinAt_const
  have hev : ∀ᶠ t in 𝓝[Icc σ₁ σ₂] σ₁, 0 < h t - c :=
    hcont_left.eventually (Ioi_mem_nhds (sub_pos.mpr hc))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let b : ℝ := min (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)
  have hb_gt : σ₁ < b := lt_min (by linarith) (by linarith)
  have hb_lt : b < σ₂ := (min_le_right _ _).trans_lt (by linarith)
  have hmono : MonotoneOn (rightZeroSol q h σ₁ σ₂ c) (Icc σ₁ b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ h t - c - q t / rightZeroSol q h σ₁ σ₂ c t) (convex_Icc σ₁ b)
      (hζ.continuousOn.mono (Icc_subset_Icc_right hb_lt.le)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht
      exact (hζ.hasDerivAt ⟨ht.1, ht.2.trans hb_lt⟩).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have ht_oo : t ∈ Ioo σ₁ σ₂ := ⟨ht.1, ht.2.trans hb_lt⟩
      have hhc_pos : 0 < h t - c := hδ_sub ⟨by
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [ht.2, min_le_left (σ₁ + δ / 2) ((σ₁ + σ₂) / 2)], Ioo_subset_Icc_self ht_oo⟩
      have hq_div_neg : q t / rightZeroSol q h σ₁ σ₂ c t < 0 :=
        div_neg_of_pos_of_neg (hq_pos t ht_oo) (hζ.neg_on_Ioo ht_oo)
      linarith
  have hle : rightZeroSol q h σ₁ σ₂ c σ₁ ≤ rightZeroSol q h σ₁ σ₂ c b :=
    hmono (left_mem_Icc.mpr hb_gt.le) (right_mem_Icc.mpr hb_gt.le) hb_gt.le
  exact hle.trans_lt (hζ.neg_on_Ioo ⟨hb_gt, hb_lt⟩)

/-- **Left-endpoint lower bound on `c^*`**: `(h σ₁ : EReal) ≤ shootingThreshold q h σ₁ σ₂`. -/
theorem coe_apply_left_le_shootingThreshold {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    (h σ₁ : EReal) ≤ shootingThreshold q h σ₁ σ₂ := by
  by_contra hnot
  push Not at hnot
  lift shootingThreshold q h σ₁ σ₂ to ℝ using ⟨(hnot.trans_le le_top).ne, by
    intro hbot
    have hmem : ((h σ₁ - 1 : ℝ) : EReal) ≤ shootingThreshold q h σ₁ σ₂ :=
      le_sSup ⟨h σ₁ - 1, rightZeroSol_left_neg_of_lt_apply_left hσ hh hq hq_pos (by linarith), rfl⟩
    rw [hbot] at hmem
    exact EReal.coe_ne_bot (h σ₁ - 1) (le_bot_iff.mp hmem)⟩ with c₀ hc₀
  norm_cast at hnot
  let c₁ : ℝ := (c₀ + h σ₁) / 2
  have hc₁_lt : c₁ < h σ₁ := by dsimp [c₁]; linarith
  have hc₀_lt : c₀ < c₁ := by dsimp [c₁]; linarith
  have hle : (c₁ : EReal) ≤ (c₀ : EReal) := by
    rw [hc₀]
    exact le_sSup ⟨c₁, rightZeroSol_left_neg_of_lt_apply_left hσ hh hq hq_pos hc₁_lt, rfl⟩
  norm_cast at hle
  linarith

/-- Under the standing hypotheses, `shootingThreshold q h σ₁ σ₂ ≠ ⊥` (`c^* > -∞`). -/
theorem shootingThreshold_ne_bot {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    shootingThreshold q h σ₁ σ₂ ≠ ⊥ := by
  intro hbot
  have hle := coe_apply_left_le_shootingThreshold hσ hh hq hq_pos
  rw [hbot] at hle
  simp at hle

/-- Strict positivity above `⊥`: `⊥ < shootingThreshold q h σ₁ σ₂`. -/
theorem bot_lt_shootingThreshold {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    ⊥ < shootingThreshold q h σ₁ σ₂ :=
  bot_lt_iff_ne_bot.mpr (shootingThreshold_ne_bot hσ hh hq hq_pos)

/-- **Sharp sub-threshold characterization**: `ζ_c(σ₁) < 0` if and only if `(c : EReal) < c^*`. -/
theorem rightZeroSol_left_neg_iff_lt_shootingThreshold {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    rightZeroSol q h σ₁ σ₂ c σ₁ < 0 ↔ (c : EReal) < shootingThreshold q h σ₁ σ₂ := by
  constructor
  · intro hneg
    have hcont := (continuous_rightZeroSol_left hσ hh hq hq_pos).continuousAt (x := c)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (Iio_mem_nhds hneg))
    let c' : ℝ := c + δ / 2
    have hc'_neg : rightZeroSol q h σ₁ σ₂ c' σ₁ < 0 := hδ_sub (by
      rw [mem_ball, Real.dist_eq]; dsimp [c']
      rw [show c + δ / 2 - c = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith)
    calc (c : EReal) < (c' : EReal) := by norm_cast; dsimp [c']; linarith
      _ ≤ shootingThreshold q h σ₁ σ₂ := le_sSup ⟨c', hc'_neg, rfl⟩
  · intro hlt
    rw [shootingThreshold_def, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨c', hc'_neg, rfl⟩, hcc'⟩ := hlt
    norm_cast at hcc'
    exact (rightZeroSol_mono_c q h σ₁ σ₂ hcc'.le (left_mem_Icc.mpr hσ.le)).trans_lt hc'_neg

/-- **Sharp super-threshold characterization**: `ζ_c(σ₁) = 0` if and only if `c^* ≤ (c : EReal)`. -/
theorem rightZeroSol_left_eq_zero_iff_shootingThreshold_le {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    rightZeroSol q h σ₁ σ₂ c σ₁ = 0 ↔ shootingThreshold q h σ₁ σ₂ ≤ (c : EReal) := by
  have hle : rightZeroSol q h σ₁ σ₂ c σ₁ ≤ 0 := rightZeroSol_left_nonpos q h σ₁ σ₂ c
  rw [← not_lt, ← (rightZeroSol_left_neg_iff_lt_shootingThreshold hσ hh hq hq_pos).not]
  exact ⟨fun h0 ↦ by rw [h0]; exact lt_irrefl 0, fun hge ↦ le_antisymm hle (not_lt.mp hge)⟩

/-- **Existence of a doubly-zero negative solution**: a negative solution vanishing at both `σ₁`
and `σ₂` exists for parameter `c` if and only if `shootingThreshold q h σ₁ σ₂ ≤ (c : EReal)`. -/
theorem exists_negSol_left_zero_right_zero_iff {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    (∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = 0) ↔
      shootingThreshold q h σ₁ σ₂ ≤ (c : EReal) := by
  rw [← rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos]
  refine ⟨?_, fun h0 ↦ ⟨rightZeroSol q h σ₁ σ₂ c,
    isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c, h0,
    rightZeroSol_right q h σ₁ σ₂ c⟩⟩
  rintro ⟨z, hz, hz_left, hz_right⟩
  rw [← eqOn_rightZeroSol_of_right_zero hh hq hq_pos hz hz_right (left_mem_Icc.mpr hσ.le)]
  exact hz_left

/-- **Existence of any left-zero negative solution**: a negative solution on `(σ₁, σ₂)` vanishing
at `σ₁` (with arbitrary nonpositive right-endpoint value) exists for parameter `c` if and only if
`shootingThreshold q h σ₁ σ₂ ≤ (c : EReal)`. -/
theorem exists_negSol_left_zero_iff {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    (∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0) ↔
      shootingThreshold q h σ₁ σ₂ ≤ (c : EReal) := by
  rw [← rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos]
  refine ⟨?_, fun h0 ↦ ⟨rightZeroSol q h σ₁ σ₂ c,
    isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c, h0⟩⟩
  rintro ⟨z, hz, hz_left⟩
  have hle := le_on_Icc_of_right_le hz
    (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c)
    le_rfl (fun φ hφ ↦ (hq_pos φ hφ).le)
    (by rw [rightZeroSol_right]; exact hz.right_nonpos) σ₁ (left_mem_Icc.mpr hσ.le)
  exact le_antisymm (rightZeroSol_left_nonpos q h σ₁ σ₂ c) (hz_left ▸ hle)

/-- Antitonicity of `rightZeroSol` with respect to `(q, h)`: increasing `h` and `q` on `(σ₁, σ₂)`
pushes `ζ_c` downward on `[σ₁, σ₂]`. -/
theorem rightZeroSol_antitone_qh {q₁ q₂ h₁ h₂ : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh₁ : ContinuousOn h₁ (Icc σ₁ σ₂)) (hh₂ : ContinuousOn h₂ (Icc σ₁ σ₂))
    (hq₁ : ContinuousOn q₁ (Icc σ₁ σ₂)) (hq₂ : ContinuousOn q₂ (Icc σ₁ σ₂))
    (hq₁_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q₁ φ) (hq₂_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q₂ φ)
    (hq_le : ∀ φ ∈ Ioo σ₁ σ₂, q₁ φ ≤ q₂ φ) (hh_le : ∀ φ ∈ Ioo σ₁ σ₂, h₁ φ ≤ h₂ φ) :
    ∀ φ ∈ Icc σ₁ σ₂, rightZeroSol q₂ h₂ σ₁ σ₂ c φ ≤ rightZeroSol q₁ h₁ σ₁ σ₂ c φ := by
  have hz₁ := isSingularFirstOrderNegSol_rightZeroSol hσ hh₁ hq₁ hq₁_pos c
  have hz₂ := isSingularFirstOrderNegSol_rightZeroSol hσ hh₂ hq₂ hq₂_pos c
  refine hz₁.le_on_Icc_of_barrier_right hz₂.continuousOn (fun φ hφ ↦ hz₂.neg_on_Ioo hφ)
    (fun φ hφ ↦ hz₂.hasDerivAt hφ) (fun φ hφ ↦ (hq₁_pos φ hφ).le) (fun φ hφ ↦ ?_) (by simp)
  have hz₂_neg := hz₂.neg_on_Ioo hφ
  have hdiv_le : q₂ φ / rightZeroSol q₂ h₂ σ₁ σ₂ c φ ≤ q₁ φ / rightZeroSol q₂ h₂ σ₁ σ₂ c φ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (hq_le φ hφ) (inv_nonpos.mpr hz₂_neg.le)
  linarith [hh_le φ hφ]

/-- Monotonicity of `ODE.shootingThreshold` in `(q, h)`: if `q₁ ≤ q₂` and `h₁ ≤ h₂` on `(σ₁, σ₂)`,
then `c^*(q₁; h₁; σ₁, σ₂) ≤ c^*(q₂; h₂; σ₁, σ₂)`. -/
theorem shootingThreshold_mono_qh {q₁ q₂ h₁ h₂ : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh₁ : ContinuousOn h₁ (Icc σ₁ σ₂)) (hh₂ : ContinuousOn h₂ (Icc σ₁ σ₂))
    (hq₁ : ContinuousOn q₁ (Icc σ₁ σ₂)) (hq₂ : ContinuousOn q₂ (Icc σ₁ σ₂))
    (hq₁_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q₁ φ) (hq₂_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q₂ φ)
    (hq_le : ∀ φ ∈ Ioo σ₁ σ₂, q₁ φ ≤ q₂ φ) (hh_le : ∀ φ ∈ Ioo σ₁ σ₂, h₁ φ ≤ h₂ φ) :
    shootingThreshold q₁ h₁ σ₁ σ₂ ≤ shootingThreshold q₂ h₂ σ₁ σ₂ := by
  refine sSup_le_sSup ?_
  rintro _ ⟨c, hc_neg, rfl⟩
  refine ⟨c, ?_, rfl⟩
  exact (rightZeroSol_antitone_qh hσ hh₁ hh₂ hq₁ hq₂ hq₁_pos hq₂_pos hq_le hh_le σ₁
    (left_mem_Icc.mpr hσ.le)).trans_lt hc_neg

/-- Spatial shift invariance of `ODE.rightZeroSol` on `[σ₁ - τ, σ₂ - τ]`. -/
theorem rightZeroSol_shift {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (τ : ℝ) :
    EqOn (rightZeroSol (fun φ ↦ q (φ + τ)) (fun φ ↦ h (φ + τ)) (σ₁ - τ) (σ₂ - τ) c)
      (fun φ ↦ rightZeroSol q h σ₁ σ₂ c (φ + τ)) (Icc (σ₁ - τ) (σ₂ - τ)) := by
  have hmaps_cc : MapsTo (fun φ : ℝ ↦ φ + τ) (Icc (σ₁ - τ) (σ₂ - τ)) (Icc σ₁ σ₂) :=
    fun _ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hshift := (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c).shift τ
  exact (eqOn_rightZeroSol_of_right_zero
    (hh.comp (continuous_id.add continuous_const).continuousOn hmaps_cc)
    (hq.comp (continuous_id.add continuous_const).continuousOn hmaps_cc)
    (fun φ hφ ↦ hq_pos (φ + τ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
    hshift (by simp)).symm

/-- Spatial shift invariance of `ODE.shootingThreshold`. -/
theorem shootingThreshold_shift {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (τ : ℝ) :
    shootingThreshold (fun φ ↦ q (φ + τ)) (fun φ ↦ h (φ + τ)) (σ₁ - τ) (σ₂ - τ) =
      shootingThreshold q h σ₁ σ₂ := by
  have hmaps_cc : MapsTo (fun φ : ℝ ↦ φ + τ) (Icc (σ₁ - τ) (σ₂ - τ)) (Icc σ₁ σ₂) :=
    fun _ hφ ↦ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  refine ereal_eq_of_forall_le_coe_iff fun r ↦ ?_
  rw [← rightZeroSol_left_eq_zero_iff_shootingThreshold_le
      (q := fun φ ↦ q (φ + τ)) (h := fun φ ↦ h (φ + τ)) (by linarith)
      (hh.comp (continuous_id.add continuous_const).continuousOn hmaps_cc)
      (hq.comp (continuous_id.add continuous_const).continuousOn hmaps_cc)
      (fun φ hφ ↦ hq_pos (φ + τ) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩),
    ← rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos,
    rightZeroSol_shift hσ hh hq hq_pos τ (left_mem_Icc.mpr (by linarith))]
  dsimp only
  rw [sub_add_cancel]

/-- Spatial translation invariance of `ODE.rightZeroSol` on `[σ₁ + τ, σ₂ + τ]`. -/
theorem rightZeroSol_translate {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (τ : ℝ) :
    EqOn (rightZeroSol (fun φ ↦ q (φ - τ)) (fun φ ↦ h (φ - τ)) (σ₁ + τ) (σ₂ + τ) c)
      (fun φ ↦ rightZeroSol q h σ₁ σ₂ c (φ - τ)) (Icc (σ₁ + τ) (σ₂ + τ)) := by
  have h1 := rightZeroSol_shift (c := c) hσ hh hq hq_pos (-τ)
  rw [show σ₁ - -τ = σ₁ + τ by ring, show σ₂ - -τ = σ₂ + τ by ring] at h1
  simpa only [sub_eq_add_neg] using h1

/-- Spatial translation invariance of `ODE.shootingThreshold`. -/
theorem shootingThreshold_translate {q h : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (τ : ℝ) :
    shootingThreshold (fun φ ↦ q (φ - τ)) (fun φ ↦ h (φ - τ)) (σ₁ + τ) (σ₂ + τ) =
      shootingThreshold q h σ₁ σ₂ := by
  have h1 := shootingThreshold_shift hσ hh hq hq_pos (-τ)
  rw [show σ₁ - -τ = σ₁ + τ by ring, show σ₂ - -τ = σ₂ + τ by ring] at h1
  simpa only [sub_eq_add_neg] using h1

/-- Constant forcing/parameter shift invariance `(h + k, c + k)` for `ODE.rightZeroSol`. -/
theorem rightZeroSol_affine_shift {q h : ℝ → ℝ} {σ₁ σ₂ c k : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    EqOn (rightZeroSol q (fun φ ↦ h φ + k) σ₁ σ₂ (c + k))
      (rightZeroSol q h σ₁ σ₂ c) (Icc σ₁ σ₂) :=
  (eqOn_rightZeroSol_of_right_zero (hh.add continuousOn_const) hq hq_pos
    ((isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c).affine_shift k)
    (rightZeroSol_right q h σ₁ σ₂ c)).symm

/-- Constant forcing shift equivariance `c^*(q; h + k; σ₁, σ₂) = c^*(q; h; σ₁, σ₂) + k`. -/
theorem shootingThreshold_affine_shift {q h : ℝ → ℝ} {σ₁ σ₂ k : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    shootingThreshold q (fun φ ↦ h φ + k) σ₁ σ₂ =
      shootingThreshold q h σ₁ σ₂ + (k : EReal) := by
  refine ereal_eq_of_forall_le_coe_iff fun r ↦ ?_
  rw [← rightZeroSol_left_eq_zero_iff_shootingThreshold_le
    (q := q) (h := fun φ ↦ h φ + k) hσ (hh.add continuousOn_const) hq hq_pos]
  have heq : rightZeroSol q (fun φ ↦ h φ + k) σ₁ σ₂ r σ₁ =
      rightZeroSol q h σ₁ σ₂ (r - k) σ₁ := by
    have h1 := rightZeroSol_affine_shift (c := r - k) (k := k) hσ hh hq hq_pos
      (left_mem_Icc.mpr hσ.le)
    rwa [sub_add_cancel] at h1
  rw [heq, rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos]
  have hne_bot := shootingThreshold_ne_bot hσ hh hq hq_pos
  generalize shootingThreshold q h σ₁ σ₂ = x at hne_bot ⊢
  induction x
  · exact (hne_bot rfl).elim
  · rename_i a
    norm_cast
    exact ⟨fun ha ↦ by linarith, fun ha ↦ by linarith⟩
  · exact ⟨fun htop ↦ (EReal.coe_ne_top (r - k) (top_le_iff.mp htop)).elim,
      fun htop ↦ by
        rw [EReal.top_add_coe] at htop
        exact (EReal.coe_ne_top r (top_le_iff.mp htop)).elim⟩

end ShootingThreshold

/-! ## 3. Admissible Right-Negative Family and Lower Threshold `β(c)` -/

section AdmissibleRightNeg

/-- The set of negative right-endpoint values `s < 0` admitting a negative solution `z` on
`(σ₁, σ₂)` for parameter `c` with `z σ₁ = 0` and `z σ₂ = s`. -/
def admissibleRightNegSet (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) : Set ℝ :=
  {s : ℝ | s < 0 ∧ ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = s}

/-- Defining equality for `ODE.admissibleRightNegSet`. -/
theorem admissibleRightNegSet_def (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) :
    admissibleRightNegSet q h σ₁ σ₂ c =
      {s : ℝ | s < 0 ∧
        ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = s} := rfl

@[simp, grind =]
theorem mem_admissibleRightNegSet_iff {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ} :
    s ∈ admissibleRightNegSet q h σ₁ σ₂ c ↔
      s < 0 ∧ ∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = s :=
  Iff.rfl

/-- Characterization of `ODE.admissibleRightNegSet` via `ODE.rightNegSol`: `s` belongs to the
admissible right-negative set iff `s < 0` and `rightNegSol q h σ₁ σ₂ c s σ₁ = 0`. -/
theorem mem_admissibleRightNegSet_iff_rightNegSol {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    s ∈ admissibleRightNegSet q h σ₁ σ₂ c ↔ s < 0 ∧ rightNegSol q h σ₁ σ₂ c s σ₁ = 0 := by
  rw [mem_admissibleRightNegSet_iff]
  refine ⟨?_, fun ⟨hs, hleft⟩ ↦ ⟨hs, rightNegSol q h σ₁ σ₂ c s,
    isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos hs, hleft,
    rightNegSol_right q h σ₁ σ₂ c s⟩⟩
  rintro ⟨hs, z, hz, hz_left, hz_right⟩
  refine ⟨hs, ?_⟩
  rw [← eqOn_rightNegSol_of_right_eq hh hq hq_pos hs hz hz_right (left_mem_Icc.mpr hσ.le)]
  exact hz_left

/-- Explicit lower bound `-H * (σ₂ - σ₁) ≤ z σ₂` for any negative solution vanishing at `σ₁` when
`|h - c| ≤ H` on `[σ₁, σ₂]`. -/
theorem neg_mul_sub_le_right_of_left_zero {q h : ℝ → ℝ} {σ₁ σ₂ c H : ℝ} {z : ℝ → ℝ}
    (hz : IsSingularFirstOrderNegSol q h σ₁ σ₂ c z)
    (hq_nonneg : ∀ φ ∈ Ioo σ₁ σ₂, 0 ≤ q φ)
    (hH : ∀ φ ∈ Icc σ₁ σ₂, |h φ - c| ≤ H) (hz_left : z σ₁ = 0) :
    -H * (σ₂ - σ₁) ≤ z σ₂ := by
  let g : ℝ → ℝ := fun φ ↦ z φ + H * φ
  have hg_cont : ContinuousOn g (Icc σ₁ σ₂) :=
    hz.continuousOn.add (continuous_const.mul continuous_id).continuousOn
  have hg_mono : MonotoneOn g (Icc σ₁ σ₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun φ ↦ h φ - c - q φ / z φ + H)
      (convex_Icc σ₁ σ₂) hg_cont
      (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
    · rw [interior_Icc] at hφ
      exact ((hz.hasDerivAt hφ).add ((hasDerivAt_id' φ).const_mul H)).congr_deriv
        (by ring) |>.hasDerivWithinAt
    · rw [interior_Icc] at hφ
      have hhc : -H ≤ h φ - c := (abs_le.mp (hH φ (Ioo_subset_Icc_self hφ))).1
      have hq_div : q φ / z φ ≤ 0 := div_nonpos_of_nonneg_of_nonpos (hq_nonneg φ hφ)
        (hz.neg_on_Ioo hφ).le
      linarith
  have hle := hg_mono (left_mem_Icc.mpr hz.lt.le) (right_mem_Icc.mpr hz.lt.le) hz.lt.le
  dsimp only [g] at hle
  linarith

/-- `ODE.admissibleRightNegSet` is bounded below for every parameter `c : ℝ`. -/
theorem bddBelow_admissibleRightNegSet {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) :
    BddBelow (admissibleRightNegSet q h σ₁ σ₂ c) := by
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let H : ℝ := max H₀ 0 + |c|
  refine ⟨-H * (σ₂ - σ₁), ?_⟩
  rintro s ⟨_, z, hz, hz_left, rfl⟩
  refine neg_mul_sub_le_right_of_left_zero hz (fun φ hφ ↦ (hq_pos φ hφ).le) (fun φ hφ ↦ ?_) hz_left
  have hh_bd : |h φ| ≤ max H₀ 0 :=
    (by simpa [Real.norm_eq_abs] using hH₀ φ hφ : |h φ| ≤ H₀).trans (le_max_left _ _)
  exact (abs_sub _ _).trans (add_le_add hh_bd le_rfl)

/-- Upward closure of `ODE.admissibleRightNegSet` inside `(-∞, 0)`. -/
theorem admissibleRightNegSet_upward_closed {q h : ℝ → ℝ} {σ₁ σ₂ c s₁ s₂ : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ)
    (hs₁ : s₁ ∈ admissibleRightNegSet q h σ₁ σ₂ c) (hle : s₁ ≤ s₂) (hs₂ : s₂ < 0) :
    s₂ ∈ admissibleRightNegSet q h σ₁ σ₂ c := by
  rw [mem_admissibleRightNegSet_iff_rightNegSol hσ hh hq hq_pos] at hs₁ ⊢
  refine ⟨hs₂, le_antisymm ?_ ?_⟩
  · exact (isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos hs₂).left_nonpos
  · rw [← hs₁.2]
    exact rightNegSol_mono hσ hh hq hq_pos le_rfl hle hs₂ σ₁ (left_mem_Icc.mpr hσ.le)

/-- Below `c^*`, `ODE.admissibleRightNegSet` is empty. -/
theorem admissibleRightNegSet_eq_empty_of_lt_shootingThreshold {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : (c : EReal) < shootingThreshold q h σ₁ σ₂) :
    admissibleRightNegSet q h σ₁ σ₂ c = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro s ⟨_, z, hz, hz_left, _⟩
  have hle := (exists_negSol_left_zero_iff hσ hh hq hq_pos).mp ⟨z, hz, hz_left⟩
  exact not_le_of_gt hc hle

/-- Above `c^*`, `ODE.admissibleRightNegSet` is nonempty. -/
theorem nonempty_admissibleRightNegSet_of_shootingThreshold_lt {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    (admissibleRightNegSet q h σ₁ σ₂ c).Nonempty := by
  lift shootingThreshold q h σ₁ σ₂ to ℝ using
    ⟨(hc.trans_le le_top).ne, shootingThreshold_ne_bot hσ hh hq hq_pos⟩ with c₀ hc₀
  norm_cast at hc
  let c₁ : ℝ := (c₀ + c) / 2
  have hc₀_lt : c₀ < c₁ := by dsimp [c₁]; linarith
  have hc₁_lt : c₁ < c := by dsimp [c₁]; linarith
  have hζ₁_left : rightZeroSol q h σ₁ σ₂ c₁ σ₁ = 0 := by
    rw [rightZeroSol_left_eq_zero_iff_shootingThreshold_le hσ hh hq hq_pos, ← hc₀]
    exact EReal.coe_le_coe hc₀_lt.le
  let φ₀ : ℝ := (σ₁ + σ₂) / 2
  have hφ₀_oo : φ₀ ∈ Ioo σ₁ σ₂ := ⟨by dsimp [φ₀]; linarith, by dsimp [φ₀]; linarith⟩
  have htend := (tendstoUniformlyOn_rightNegSol_nhdsLT_zero (c := c) hσ hh hq hq_pos).tendsto_at
    (Ioo_subset_Icc_self hφ₀_oo)
  have hev := (htend.eventually (Ioi_mem_nhds
    (rightZeroSol_lt_of_lt hσ hh hq hq_pos hc₁_lt φ₀ hφ₀_oo))).and self_mem_nhdsWithin
  obtain ⟨s₀, ⟨hs₀_gt, hs₀_neg⟩⟩ := hev.exists
  refine ⟨s₀, (mem_admissibleRightNegSet_iff_rightNegSol hσ hh hq hq_pos).mpr ⟨hs₀_neg, ?_⟩⟩
  have hz₁_sub := (isSingularFirstOrderNegSol_rightZeroSol hσ hh hq hq_pos c₁).restrict_Icc
    le_rfl hφ₀_oo.1 hφ₀_oo.2.le
  have hzs_sub := (isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos
    hs₀_neg).restrict_Icc le_rfl hφ₀_oo.1 hφ₀_oo.2.le
  have hle_left := le_on_Icc_of_right_le hz₁_sub hzs_sub hc₁_lt.le
    (fun φ hφ ↦ (hq_pos φ ⟨hφ.1, hφ.2.trans hφ₀_oo.2⟩).le) hs₀_gt.le σ₁
    (left_mem_Icc.mpr hφ₀_oo.1.le)
  exact le_antisymm
    (isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos hs₀_neg).left_nonpos
    (hζ₁_left ▸ hle_left)

/-- The lower right-endpoint threshold `β(c) := sInf (admissibleRightNegSet q h σ₁ σ₂ c)` for the
admissible family of negative solutions vanishing at `σ₁`. -/
def lowerRightNegThreshold (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) : ℝ :=
  sInf (admissibleRightNegSet q h σ₁ σ₂ c)

/-- Defining equality for `ODE.lowerRightNegThreshold`. -/
theorem lowerRightNegThreshold_def (q h : ℝ → ℝ) (σ₁ σ₂ c : ℝ) :
    lowerRightNegThreshold q h σ₁ σ₂ c = sInf (admissibleRightNegSet q h σ₁ σ₂ c) := rfl

/-- For `c > c^*`, `lowerRightNegThreshold q h σ₁ σ₂ c < 0` (`β(c) ∈ (-∞, 0)`). -/
theorem lowerRightNegThreshold_neg {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    lowerRightNegThreshold q h σ₁ σ₂ c < 0 := by
  obtain ⟨s₀, hs₀⟩ := nonempty_admissibleRightNegSet_of_shootingThreshold_lt hσ hh hq hq_pos hc
  exact (csInf_le (bddBelow_admissibleRightNegSet hh hq_pos) hs₀).trans_lt hs₀.1

/-- For `c > c^*`, the infimum `β(c) = lowerRightNegThreshold q h σ₁ σ₂ c` itself belongs to
`ODE.admissibleRightNegSet`. -/
theorem lowerRightNegThreshold_mem_admissibleRightNegSet {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    lowerRightNegThreshold q h σ₁ σ₂ c ∈ admissibleRightNegSet q h σ₁ σ₂ c := by
  have hS_ne := nonempty_admissibleRightNegSet_of_shootingThreshold_lt hσ hh hq hq_pos hc
  have hS_bdd := bddBelow_admissibleRightNegSet (c := c) hh hq_pos
  obtain ⟨s₀, hs₀⟩ := hS_ne
  let β : ℝ := lowerRightNegThreshold q h σ₁ σ₂ c
  have hβ_le : β ≤ s₀ := csInf_le hS_bdd hs₀
  rcases eq_or_lt_of_le hβ_le with heq | hβ_lt
  · dsimp only [β] at heq; rw [heq]; exact hs₀
  have hβ_neg : β < 0 := hβ_lt.trans hs₀.1
  let sSeq : ℕ → ℝ := fun n ↦ min s₀ (β + 1 / ((n : ℝ) + 1))
  have hsSeq_gt : ∀ n, β < sSeq n := fun n ↦
    lt_min hβ_lt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hsSeq_neg : ∀ n, sSeq n < 0 := fun n ↦ (min_le_left _ _).trans_lt hs₀.1
  have hsSeq_mem : ∀ n, sSeq n ∈ admissibleRightNegSet q h σ₁ σ₂ c := fun n ↦ by
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt ⟨s₀, hs₀⟩ (hsSeq_gt n)
    exact admissibleRightNegSet_upward_closed hσ hh hq hq_pos ht_mem ht_lt.le (hsSeq_neg n)
  have hsSeq_anti : Antitone sSeq := fun m n hmn ↦ min_le_min_left s₀ (by gcongr)
  have hsSeq_tend : Tendsto sSeq atTop (𝓝 β) := by
    have hadd : Tendsto (fun n : ℕ ↦ β + 1 / ((n : ℝ) + 1)) atTop (𝓝 (β + 0)) :=
      tendsto_const_nhds.add tendsto_inv_nat_add_one
    rw [add_zero] at hadd
    have hmin : Tendsto sSeq atTop (𝓝 (min s₀ β)) :=
      (tendsto_const_nhds (x := s₀)).min hadd
    rwa [min_eq_right hβ_le] at hmin
  have hz_anti : ∀ φ ∈ Icc σ₁ σ₂, Antitone (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n) φ) :=
    fun φ hφ m n hmn ↦
      rightNegSol_mono hσ hh hq hq_pos le_rfl (hsSeq_anti hmn) (hsSeq_neg m) φ hφ
  obtain ⟨M, hM⟩ := exists_neg_lower_bound_of_continuousOn
    (isSingularFirstOrderNegSol_rightNegSol (c := c) hσ hh hq hq_pos
      (by linarith : β - 1 < 0)).continuousOn
  have hz_bdd : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, -M ≤ rightNegSol q h σ₁ σ₂ c (sSeq n) φ := fun n φ hφ ↦
    (hM φ hφ).trans (rightNegSol_mono hσ hh hq hq_pos le_rfl
      (by linarith [hsSeq_gt n]) (hsSeq_neg n) φ hφ)
  let zβ : ℝ → ℝ := fun φ ↦ ⨅ n : ℕ, rightNegSol q h σ₁ σ₂ c (sSeq n) φ
  have hz_lim : ∀ φ ∈ Icc σ₁ σ₂,
      Tendsto (fun n ↦ rightNegSol q h σ₁ σ₂ c (sSeq n) φ) atTop (𝓝 (zβ φ)) := fun φ hφ ↦
    tendsto_atTop_ciInf (hz_anti φ hφ) ⟨-M, by rintro _ ⟨n, rfl⟩; exact hz_bdd n φ hφ⟩
  have hz_neg : ∀ φ ∈ Ioo σ₁ σ₂, zβ φ < 0 := fun φ hφ ↦ by
    have hle : zβ φ ≤ rightNegSol q h σ₁ σ₂ c (sSeq 0) φ :=
      ciInf_le ⟨-M, by rintro _ ⟨n, rfl⟩; exact hz_bdd n φ (Ioo_subset_Icc_self hφ)⟩ 0
    exact hle.trans_lt
      ((isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hsSeq_neg 0)).neg_on_Ioo hφ)
  obtain ⟨hzβ_sol, _⟩ := tendstoUniformlyOn_Icc_of_monotone_negSol hσ hh hq tendsto_const_nhds
    (fun n ↦ isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos (hsSeq_neg n))
    (Or.inr hz_anti) hz_bdd hz_lim hz_neg
  have hzβ_left : zβ σ₁ = 0 := tendsto_nhds_unique
    ((hz_lim σ₁ (left_mem_Icc.mpr hσ.le)).congr fun n ↦
      ((mem_admissibleRightNegSet_iff_rightNegSol hσ hh hq hq_pos).mp (hsSeq_mem n)).2)
    tendsto_const_nhds
  have hzβ_right : zβ σ₂ = β := tendsto_nhds_unique
    ((hz_lim σ₂ (right_mem_Icc.mpr hσ.le)).congr fun n ↦
      rightNegSol_right q h σ₁ σ₂ c (sSeq n)) hsSeq_tend
  exact ⟨hβ_neg, zβ, hzβ_sol, hzβ_left, hzβ_right⟩

/-- **Interval characterization of `ODE.admissibleRightNegSet` above `c^*`**: for `c > c^*`,
`admissibleRightNegSet q h σ₁ σ₂ c = [β(c), 0)`. -/
theorem admissibleRightNegSet_eq_Ico {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    admissibleRightNegSet q h σ₁ σ₂ c = Ico (lowerRightNegThreshold q h σ₁ σ₂ c) 0 := by
  ext s
  refine ⟨fun hs ↦ ⟨csInf_le (bddBelow_admissibleRightNegSet hh hq_pos) hs, hs.1⟩, fun hs ↦ ?_⟩
  exact admissibleRightNegSet_upward_closed hσ hh hq hq_pos
    (lowerRightNegThreshold_mem_admissibleRightNegSet hσ hh hq hq_pos hc) hs.1 hs.2

/-- **Existence characterization for `z σ₁ = 0, z σ₂ = s < 0` when `c > c^*`**: a negative
solution vanishing at `σ₁` with right-endpoint value `s < 0` exists iff `β(c) ≤ s`. -/
theorem exists_negSol_left_zero_right_eq_iff {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal))
    (hs : s < 0) :
    (∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = s) ↔
      lowerRightNegThreshold q h σ₁ σ₂ c ≤ s := by
  have hmem : s ∈ admissibleRightNegSet q h σ₁ σ₂ c ↔
      s ∈ Ico (lowerRightNegThreshold q h σ₁ σ₂ c) 0 := by
    rw [admissibleRightNegSet_eq_Ico hσ hh hq hq_pos hc]
  simpa [mem_admissibleRightNegSet_iff, mem_Ico, hs] using hmem

/-- **Existence and uniqueness characterization for `z σ₁ = 0, z σ₂ = s < 0` when `c > c^*`**. -/
theorem existsUnique_negSol_left_zero_right_eq_iff {q h : ℝ → ℝ} {σ₁ σ₂ c s : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal))
    (hs : s < 0) :
    (∃ z : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c z ∧ z σ₁ = 0 ∧ z σ₂ = s ∧
      ∀ w : ℝ → ℝ, IsSingularFirstOrderNegSol q h σ₁ σ₂ c w → w σ₂ = s →
        EqOn w z (Icc σ₁ σ₂)) ↔ lowerRightNegThreshold q h σ₁ σ₂ c ≤ s := by
  rw [← exists_negSol_left_zero_right_eq_iff hσ hh hq hq_pos hc hs]
  exact ⟨fun ⟨z, hz, h1, h2, _⟩ ↦ ⟨z, hz, h1, h2⟩, fun ⟨z, hz, h1, h2⟩ ↦
    ⟨z, hz, h1, h2, fun w hw hw_s ↦
      eqOn_Icc_of_right_eq hw hz (fun φ hφ ↦ (hq_pos φ hφ).le) (hw_s.trans h2.symm)⟩⟩

/-- For `c > c^*`, `z_{c, β(c)}` is a negative solution on `(σ₁, σ₂)`. -/
theorem isSingularFirstOrderNegSol_rightNegSol_lowerRightNegThreshold {q h : ℝ → ℝ}
    {σ₁ σ₂ c : ℝ} (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂))
    (hq : ContinuousOn q (Icc σ₁ σ₂)) (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ)
    (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    IsSingularFirstOrderNegSol q h σ₁ σ₂ c
      (rightNegSol q h σ₁ σ₂ c (lowerRightNegThreshold q h σ₁ σ₂ c)) :=
  isSingularFirstOrderNegSol_rightNegSol hσ hh hq hq_pos
    (lowerRightNegThreshold_neg hσ hh hq hq_pos hc)

/-- For `c > c^*`, the extremal right-negative solution `z_{c, β(c)}` vanishes at `σ₁`. -/
theorem rightNegSol_lowerRightNegThreshold_left {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    rightNegSol q h σ₁ σ₂ c (lowerRightNegThreshold q h σ₁ σ₂ c) σ₁ = 0 :=
  ((mem_admissibleRightNegSet_iff_rightNegSol hσ hh hq hq_pos).mp
    (lowerRightNegThreshold_mem_admissibleRightNegSet hσ hh hq hq_pos hc)).2

/-- For `c > c^*`, `z_{c, β(c)} φ < ζ_c φ` for every `φ ∈ (σ₁, σ₂]`. -/
theorem rightNegSol_lowerRightNegThreshold_lt_rightZeroSol {q h : ℝ → ℝ} {σ₁ σ₂ c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hc : shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    ∀ φ ∈ Ioc σ₁ σ₂,
      rightNegSol q h σ₁ σ₂ c (lowerRightNegThreshold q h σ₁ σ₂ c) φ <
        rightZeroSol q h σ₁ σ₂ c φ :=
  rightNegSol_lt_rightZeroSol_on_Ioc hσ hh hq hq_pos
    (lowerRightNegThreshold_neg hσ hh hq hq_pos hc)

end AdmissibleRightNeg

/-! ## 4. Concrete Threshold Benchmarks and Sharpness Witnesses -/

section Witnesses

private lemma cubic_witness_sol :
    IsSingularFirstOrderNegSol (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 0
      (fun φ ↦ -(φ ^ 2 * (1 - φ))) := by
  refine ⟨zero_lt_one,
    ((continuous_id.pow 2).mul (continuous_const.sub continuous_id)).neg.continuousOn,
    fun φ hφ ↦ neg_neg_of_pos (mul_pos (pow_pos hφ.1 2) (sub_pos.mpr hφ.2)), fun φ hφ ↦ ?_⟩
  have hφ_ne : φ ≠ 0 := hφ.1.ne'
  have h1φ_ne : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 * (1 - t))) (3 * φ ^ 2 - 2 * φ) φ := by
    have h1 := (((hasDerivAt_id' φ).pow 2).mul
      ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id' φ))).neg
    exact h1.congr_deriv (by simp only [Pi.pow_apply, Pi.sub_apply]; ring)
  refine hd.congr_deriv ?_
  field_simp [hφ_ne, h1φ_ne]
  ring

/-- **Exact finite threshold benchmark**: for `q(φ) = φ³(1 - φ)` and `h(φ) = 3φ² - 3φ` on `[0, 1]`,
the critical shooting threshold equals `0` (`c^* = 0 ∈ ℝ`). -/
theorem shootingThreshold_cubic_witness :
    shootingThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 = 0 := by
  have hh : ContinuousOn (fun φ : ℝ ↦ 3 * φ ^ 2 - 3 * φ) (Icc 0 1) :=
    ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hq : ContinuousOn (fun φ : ℝ ↦ φ ^ 3 * (1 - φ)) (Icc 0 1) :=
    ((continuous_id.pow 3).mul (continuous_const.sub continuous_id)).continuousOn
  have hq_pos : ∀ φ ∈ Ioo (0 : ℝ) 1, 0 < φ ^ 3 * (1 - φ) :=
    fun φ hφ ↦ mul_pos (pow_pos hφ.1 3) (sub_pos.mpr hφ.2)
  have hge : (0 : EReal) ≤
      shootingThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 := by
    simpa using coe_apply_left_le_shootingThreshold zero_lt_one hh hq hq_pos
  have hle : shootingThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 ≤ 0 :=
    (exists_negSol_left_zero_right_zero_iff (c := 0) zero_lt_one hh hq hq_pos).mp
      ⟨fun φ ↦ -(φ ^ 2 * (1 - φ)), cubic_witness_sol, by norm_num, by norm_num⟩
  exact le_antisymm hle hge

/-- **Explicit two-sided bounds on `β(5)`**: for `q(φ) = φ³(1 - φ)`, `h(φ) = 3φ² - 3φ` on `[0, 1]`
at supercritical speed `c = 5 > 0 = c^*`, the lower right-endpoint threshold satisfies
`-6 ≤ β(5) ≤ -1`. -/
theorem lowerRightNegThreshold_cubic_bounds :
    -6 ≤ lowerRightNegThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 5 ∧
      lowerRightNegThreshold (fun φ ↦ φ ^ 3 * (1 - φ)) (fun φ ↦ 3 * φ ^ 2 - 3 * φ) 0 1 5 ≤ -1 := by
  let q : ℝ → ℝ := fun φ ↦ φ ^ 3 * (1 - φ)
  let h : ℝ → ℝ := fun φ ↦ 3 * φ ^ 2 - 3 * φ
  have hh : ContinuousOn h (Icc 0 1) :=
    ((continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_const.mul continuous_id)).continuousOn
  have hq : ContinuousOn q (Icc 0 1) :=
    ((continuous_id.pow 3).mul (continuous_const.sub continuous_id)).continuousOn
  have hq_pos : ∀ φ ∈ Ioo (0 : ℝ) 1, 0 < q φ :=
    fun φ hφ ↦ mul_pos (pow_pos hφ.1 3) (sub_pos.mpr hφ.2)
  have hc_gt : shootingThreshold q h 0 1 < ((5 : ℝ) : EReal) := by
    rw [show shootingThreshold q h 0 1 = 0 from shootingThreshold_cubic_witness]
    norm_num
  constructor
  · obtain ⟨_, z, hz, hz_left, hz_right⟩ :=
      lowerRightNegThreshold_mem_admissibleRightNegSet (c := 5) zero_lt_one hh hq hq_pos hc_gt
    change -6 ≤ lowerRightNegThreshold q h 0 1 5
    rw [← hz_right]
    have hbd := neg_mul_sub_le_right_of_left_zero (H := 6) hz (fun φ hφ ↦ (hq_pos φ hφ).le)
      (fun φ hφ ↦ by
        dsimp [h]
        rw [abs_le]
        exact ⟨by nlinarith [hφ.1, hφ.2, sq_nonneg φ], by nlinarith [hφ.1, hφ.2]⟩)
      hz_left
    linarith
  · refine csInf_le (bddBelow_admissibleRightNegSet hh hq_pos) ?_
    rw [mem_admissibleRightNegSet_iff_rightNegSol zero_lt_one hh hq hq_pos]
    refine ⟨by norm_num, ?_⟩
    have hsol := isSingularFirstOrderNegSol_rightNegSol (c := 5) zero_lt_one hh hq hq_pos
      (by norm_num : (-1 : ℝ) < 0)
    have hbar := hsol.le_on_Icc_of_barrier_right (y := fun φ ↦ -φ) (y' := fun _ ↦ -1)
      continuous_id.neg.continuousOn (fun φ hφ ↦ neg_neg_of_pos hφ.1)
      (fun φ _ ↦ (hasDerivAt_id' φ).neg) (fun φ hφ ↦ (hq_pos φ hφ).le)
      (fun φ hφ ↦ by
        dsimp [q, h]
        have hne : φ ≠ 0 := hφ.1.ne'
        have heq : 3 * φ ^ 2 - 3 * φ - 5 - φ ^ 3 * (1 - φ) / -φ =
            4 * φ ^ 2 - φ ^ 3 - 3 * φ - 5 := by field_simp [hne]; ring
        rw [heq]
        nlinarith [hφ.1, hφ.2, pow_pos hφ.1 3])
      (by simp) 0 (left_mem_Icc.mpr zero_le_one)
    linarith [hsol.left_nonpos]

/-- **Infinite threshold benchmark (`c^* = ⊤`)**: for `q(φ) = √(φ(1 - φ))` and `h ≡ 0` on `[0, 1]`
(where `D_+ q(0) = +∞`), `shootingThreshold q h 0 1 = ⊤`, demonstrating that the extended-real
codomain `(-∞, ∞]` of `ODE.shootingThreshold` cannot be narrowed to `ℝ`. -/
theorem shootingThreshold_sqrt_eq_top :
    shootingThreshold (fun φ ↦ √(φ * (1 - φ))) (fun _ ↦ 0) 0 1 = ⊤ := by
  let q : ℝ → ℝ := fun φ ↦ √(φ * (1 - φ))
  let h : ℝ → ℝ := fun _ ↦ 0
  have hh : ContinuousOn h (Icc 0 1) := continuousOn_const
  have hq : ContinuousOn q (Icc 0 1) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).sqrt.continuousOn
  have hq_pos : ∀ φ ∈ Ioo (0 : ℝ) 1, 0 < q φ :=
    fun φ hφ ↦ Real.sqrt_pos.mpr (mul_pos hφ.1 (sub_pos.mpr hφ.2))
  by_contra hne_top
  lift shootingThreshold q h 0 1 to ℝ using
    ⟨hne_top, shootingThreshold_ne_bot zero_lt_one hh hq hq_pos⟩ with c₀ hc₀
  let c : ℝ := max c₀ 0 + 1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ge : shootingThreshold q h 0 1 ≤ (c : EReal) := by
    rw [← hc₀]; exact EReal.coe_le_coe (by dsimp [c]; linarith [le_max_left c₀ 0])
  have hz0 : rightZeroSol q h 0 1 c 0 = 0 :=
    (rightZeroSol_left_eq_zero_iff_shootingThreshold_le zero_lt_one hh hq hq_pos).mpr hc_ge
  have hz := isSingularFirstOrderNegSol_rightZeroSol zero_lt_one hh hq hq_pos c
  let φ : ℝ := min (1 / 2) (1 / (100 * (c ^ 2 + 1) ^ 2))
  have hφ_pos : 0 < φ := lt_min (by norm_num) (by positivity)
  have hφ_half : φ ≤ 1 / 2 := min_le_left _ _
  have hsub_cc : Icc 0 φ ⊆ Icc 0 1 := Icc_subset_Icc_right (hφ_half.trans (by norm_num))
  obtain ⟨tstar, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hφ_pos.le⟩ (hz.continuousOn.neg.mono hsub_cc)
  let M : ℝ := -rightZeroSol q h 0 1 c tstar
  have hM_ge : ∀ t ∈ Icc 0 φ, -rightZeroSol q h 0 1 c t ≤ M := fun t ht ↦ ht_max ht
  have hM_pos : 0 < M := lt_of_lt_of_le
    (neg_pos.mpr (hz.neg_on_Ioo ⟨hφ_pos, hφ_half.trans_lt (by norm_num)⟩))
    (hM_ge φ (right_mem_Icc.mpr hφ_pos.le))
  have ht_pos : 0 < tstar := lt_of_le_of_ne ht_mem.1 fun heq ↦ by
    dsimp [M] at hM_pos; rw [← heq, hz0, neg_zero] at hM_pos; exact lt_irrefl 0 hM_pos
  have ht_le_one : tstar ≤ 1 := (ht_mem.2.trans hφ_half).trans (by norm_num)
  have hint_eq := hz.sq_div_two_sub_eq_integral hh hq le_rfl ht_pos.le ht_le_one
  rw [hz0] at hint_eq
  have hM_sq : rightZeroSol q h 0 1 c tstar ^ 2 / 2 - 0 ^ 2 / 2 = M ^ 2 / 2 := by
    dsimp [M]; ring
  rw [hM_sq] at hint_eq
  let g : ℝ → ℝ := fun t ↦ (h t - c) * rightZeroSol q h 0 1 c t - q t
  have hg_cont : ContinuousOn g (Icc 0 tstar) :=
    (((hh.mono (Icc_subset_Icc_right ht_le_one)).sub continuousOn_const).mul
      (hz.continuousOn.mono (Icc_subset_Icc_right ht_le_one))).sub
      (hq.mono (Icc_subset_Icc_right ht_le_one))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := tstar / 2)
    (c := tstar) (μ := volume)
    ((hg_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
    ((hg_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
      (by linarith))).symm
  have hint₁ : ∫ t in (0 : ℝ)..(tstar / 2), g t ≤ ∫ _ in (0 : ℝ)..(tstar / 2), (c * M) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hg_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
      intervalIntegrable_const fun t ht ↦ ?_
    have hzt_le : -rightZeroSol q h 0 1 c t ≤ M :=
      hM_ge t ⟨ht.1, ht.2.trans (by linarith [ht_mem.2])⟩
    have hqt_nn : 0 ≤ q t := Real.sqrt_nonneg _
    dsimp [g, h]
    nlinarith
  have hint₂ : ∫ t in (tstar / 2)..tstar, g t ≤
      ∫ _ in (tstar / 2)..tstar, (c * M - √tstar / 2) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((hg_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith))
      intervalIntegrable_const fun t ht ↦ ?_
    have hzt_le : -rightZeroSol q h 0 1 c t ≤ M :=
      hM_ge t ⟨(by linarith [ht.1] : 0 ≤ t), ht.2.trans ht_mem.2⟩
    have h1t : 1 / 2 ≤ 1 - t := by linarith [ht.2, ht_mem.2, hφ_half]
    have hprod : tstar / 4 ≤ t * (1 - t) := by nlinarith [ht.1]
    have hqt_ge : √tstar / 2 ≤ q t := by
      have hsq4 : √(tstar / 4) = √tstar / 2 := by
        rw [Real.sqrt_div ht_pos.le,
          show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [← hsq4]
      exact Real.sqrt_le_sqrt hprod
    dsimp [g, h]
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint₁ hint₂
  have htot : M ^ 2 / 2 ≤ c * M * tstar - tstar * √tstar / 4 := by
    change M ^ 2 / 2 = ∫ t in (0 : ℝ)..tstar, g t at hint_eq
    linarith
  have hsqrt_pos : 0 < √tstar := Real.sqrt_pos.mpr ht_pos
  have hprod_pos : 0 < tstar * √tstar / 4 := by positivity
  have hM_lt : M < 2 * c * tstar := by nlinarith
  have hstep1 : tstar * √tstar / 4 ≤ 2 * c ^ 2 * tstar ^ 2 := by
    have : c * M * tstar ≤ c * (2 * c * tstar) * tstar :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_lt.le hc_pos.le) ht_pos.le
    nlinarith [sq_nonneg M]
  have hstep2 : √tstar / 4 ≤ 2 * c ^ 2 * tstar := by
    have h1 : tstar * (√tstar / 4) ≤ tstar * (2 * c ^ 2 * tstar) := by linarith
    exact le_of_mul_le_mul_left h1 ht_pos
  have hstep3 : 1 / 4 ≤ 2 * c ^ 2 * √tstar := by
    have ht_eq : tstar = √tstar * √tstar := (Real.mul_self_sqrt ht_pos.le).symm
    have h1 : √tstar * (1 / 4) ≤ √tstar * (2 * c ^ 2 * √tstar) := by
      calc √tstar * (1 / 4) = √tstar / 4 := by ring
        _ ≤ 2 * c ^ 2 * tstar := hstep2
        _ = 2 * c ^ 2 * (√tstar * √tstar) := by rw [← ht_eq]
        _ = √tstar * (2 * c ^ 2 * √tstar) := by ring
    exact le_of_mul_le_mul_left h1 hsqrt_pos
  have hstep4 : 1 / 4 ≤ 2 * c ^ 2 * √φ :=
    hstep3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_mem.2) (by positivity))
  have hsq_ineq : (1 / 4 : ℝ) ^ 2 ≤ (2 * c ^ 2 * √φ) ^ 2 := by
    nlinarith [Real.sqrt_nonneg φ]
  have hφ_sq : (2 * c ^ 2 * √φ) ^ 2 = 4 * c ^ 4 * φ := by
    calc (2 * c ^ 2 * √φ) ^ 2 = 4 * c ^ 4 * (√φ * √φ) := by ring
      _ = 4 * c ^ 4 * φ := by rw [Real.mul_self_sqrt hφ_pos.le]
  rw [hφ_sq] at hsq_ineq
  have hφ_bd : φ ≤ 1 / (100 * (c ^ 2 + 1) ^ 2) := min_le_right _ _
  have hc4_le : c ^ 4 ≤ (c ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg c]
  have hprod_le : 4 * c ^ 4 * φ ≤ 4 / 100 := by
    have hpos_den : 0 < (c ^ 2 + 1) ^ 2 := by positivity
    calc 4 * c ^ 4 * φ ≤ 4 * (c ^ 2 + 1) ^ 2 * (1 / (100 * (c ^ 2 + 1) ^ 2)) :=
          mul_le_mul (by linarith) hφ_bd hφ_pos.le (by positivity)
      _ = 4 / 100 := by field_simp [hpos_den.ne']
  linarith

end Witnesses

end ODE

end
