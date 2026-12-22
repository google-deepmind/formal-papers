module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import Mathlib.Order.Filter.ENNReal

/-!
# Hajłasz Upper Gradients and Hajłasz–Sobolev Spaces

Let `(X, d, μ)` be an extended pseudometric (or pseudometric) measure space. Following Hajłasz
(1996), `g : X → ℝ≥0∞` is a **Hajłasz upper gradient** (`MeasureTheory.IsHajlaszGradient`) of
`u : X → Y` if outside a `μ`-null set `N ⊆ X` every pair of points satisfies
`edist (u x) (u y) ≤ edist x y * (g x + g y)`. For an extended pseudometric target `Y` and
`p ∈ [0, ∞]`, `MeasureTheory.hajlaszSeminorm` is the infimum of `eLpNorm g p μ` over `μ`-almost
everywhere measurable Hajłasz gradients of `u`; for a seminormed target `E`,
`MeasureTheory.MemHajlaszSobolev` defines membership in $M^{1,p}(X, \mu; E)$ with inhomogeneous
norm `MeasureTheory.hajlaszNorm`. Unlike curve-based Newtonian spaces, this formulation needs
neither curves nor doubling, is stable under sequential almost everywhere limits, enjoys
vector-space, Lipschitz, lattice, and bounded Leibniz closure, and yields a universal
$(1, p)$-Poincaré inequality on balls.

## Main declarations

- `MeasureTheory.IsHajlaszGradient`, `MeasureTheory.isHajlaszGradient_ofReal_iff`: two-point
  Hajłasz upper gradient predicate on extended pseudometric targets and real-normed version.
- `MeasureTheory.hajlaszSeminorm`, `MeasureTheory.hajlaszNorm`, `MeasureTheory.MemHajlaszSobolev`,
  `MeasureTheory.memHajlaszSobolev_iff_hajlaszSeminorm_lt_top`,
  `MeasureTheory.memHajlaszSobolev_iff_hajlaszNorm_lt_top`: homogeneous seminorm on extended
  pseudometric targets and inhomogeneous $M^{1,p}(X, \mu; E)$ space.
- `LipschitzWith.isHajlaszGradient`, `LipschitzWith.hajlaszSeminorm_le`,
  `LipschitzWith.comp_isHajlaszGradient`, `LipschitzWith.comp_hajlaszSeminorm_le`: Lipschitz bounds.
- `MeasureTheory.IsHajlaszGradient.congr_ae`, `MeasureTheory.hajlaszSeminorm_congr_ae`,
  `MeasureTheory.hajlaszNorm_congr_ae`, `MeasureTheory.MemHajlaszSobolev.congr_ae`,
  `MeasureTheory.isHajlaszGradient_limsup_of_ae_tendsto`,
  `MeasureTheory.isHajlaszGradient_of_ae_tendsto`: a.e. congruence and sequential limit stability.
- `MeasureTheory.IsHajlaszGradient.neg`, `MeasureTheory.IsHajlaszGradient.add`,
  `MeasureTheory.IsHajlaszGradient.const_smul`, `MeasureTheory.hajlaszSeminorm_add_le`,
  `MeasureTheory.hajlaszNorm_add_le`, `MeasureTheory.hajlaszNorm_const_smul`,
  `MeasureTheory.MemHajlaszSobolev.add`, `MeasureTheory.MemHajlaszSobolev.const_smul`,
  `MeasureTheory.IsHajlaszGradient.sup`, `MeasureTheory.IsHajlaszGradient.inf`,
  `MeasureTheory.IsHajlaszGradient.abs`, `MeasureTheory.MemHajlaszSobolev.sup`,
  `MeasureTheory.MemHajlaszSobolev.inf`, `MeasureTheory.MemHajlaszSobolev.abs`,
  `MeasureTheory.IsHajlaszGradient.mul`, `MeasureTheory.MemHajlaszSobolev.mul_of_memLp_top`:
  vector-space, lattice, and bounded Leibniz calculus.
- `MeasureTheory.IsHajlaszGradient.setLAverage_enorm_sub_setAverage_ball_le`,
  `MeasureTheory.IsHajlaszGradient.setLAverage_enorm_sub_setAverage_ball_le_rpow`: universal
  $(1, 1)$ and $(1, p)$ Hajłasz–Poincaré inequalities on balls.
- `MeasureTheory.not_isHajlaszGradient_id_zero_real`, `MeasureTheory.tentReal`,
  `MeasureTheory.memHajlaszSobolev_tentReal`,
  `MeasureTheory.not_memHajlaszSobolev_indicator_Icc_zero_one`: witnesses on `(ℝ, volume)`.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section PseudoEMetric

variable {X Y Z : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
  [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- A function `g : X → ℝ≥0∞` is a **Hajłasz upper gradient** of `u : X → Y` with respect to `μ`
if outside a `μ`-null set `N ⊆ X` every pair `x, y ∉ N` satisfies
`edist (u x) (u y) ≤ edist x y * (g x + g y)`. -/
def IsHajlaszGradient (μ : Measure X) (u : X → Y) (g : X → ℝ≥0∞) : Prop :=
  ∃ N : Set X, μ N = 0 ∧
    ∀ ⦃x : X⦄, x ∉ N → ∀ ⦃y : X⦄, y ∉ N → edist (u x) (u y) ≤ edist x y * (g x + g y)

/-- Explicit unfolding formula for `IsHajlaszGradient`. -/
theorem isHajlaszGradient_def (μ : Measure X) (u : X → Y) (g : X → ℝ≥0∞) :
    IsHajlaszGradient μ u g = (∃ N : Set X, μ N = 0 ∧
      ∀ ⦃x : X⦄, x ∉ N → ∀ ⦃y : X⦄, y ∉ N → edist (u x) (u y) ≤ edist x y * (g x + g y)) := by rfl

/-- Logical characterization of `IsHajlaszGradient`. -/
@[grind =]
theorem isHajlaszGradient_iff {μ : Measure X} {u : X → Y} {g : X → ℝ≥0∞} :
    IsHajlaszGradient μ u g ↔ ∃ N : Set X, μ N = 0 ∧
      ∀ ⦃x : X⦄, x ∉ N → ∀ ⦃y : X⦄, y ∉ N → edist (u x) (u y) ≤ edist x y * (g x + g y) := by rfl

/-- Pointwise Hajłasz bounds at all pairs imply `IsHajlaszGradient` with empty null set. -/
theorem isHajlaszGradient_of_forall {μ : Measure X} {u : X → Y} {g : X → ℝ≥0∞}
    (h : ∀ x y : X, edist (u x) (u y) ≤ edist x y * (g x + g y)) : IsHajlaszGradient μ u g :=
  ⟨∅, measure_empty, fun x _ y _ ↦ h x y⟩

/-- Every Hajłasz gradient admits a measurable `μ`-null exceptional set. -/
theorem IsHajlaszGradient.exists_measurableSet {μ : Measure X} {u : X → Y} {g : X → ℝ≥0∞}
    (hg : IsHajlaszGradient μ u g) :
    ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧
      ∀ ⦃x : X⦄, x ∉ N → ∀ ⦃y : X⦄, y ∉ N → edist (u x) (u y) ≤ edist x y * (g x + g y) := by
  rcases hg with ⟨N, hN, hpt⟩
  exact ⟨toMeasurable μ N, measurableSet_toMeasurable μ N, by rw [measure_toMeasurable, hN],
    fun _ hx _ hy ↦ hpt (fun h ↦ hx (subset_toMeasurable μ N h))
      (fun h ↦ hy (subset_toMeasurable μ N h))⟩

/-- The zero function is a Hajłasz gradient of any constant map. -/
theorem isHajlaszGradient_const (μ : Measure X) (c : Y) :
    IsHajlaszGradient μ (fun _ ↦ c) 0 := isHajlaszGradient_of_forall fun _ _ ↦ by simp

/-- Upward almost everywhere monotonicity of Hajłasz gradients in `g`. -/
theorem IsHajlaszGradient.mono_ae {μ : Measure X} {u : X → Y} {g₁ g₂ : X → ℝ≥0∞}
    (hg : IsHajlaszGradient μ u g₁) (h : g₁ ≤ᵐ[μ] g₂) : IsHajlaszGradient μ u g₂ := by
  rcases hg with ⟨N, hN, hpt⟩
  refine ⟨N ∪ {x | ¬ g₁ x ≤ g₂ x}, measure_union_null hN (ae_iff.1 h), fun x hx y hy ↦ ?_⟩
  exact (hpt (hx ∘ Or.inl) (hy ∘ Or.inl)).trans (mul_le_mul' le_rfl
    (add_le_add (not_not.1 (hx ∘ Or.inr)) (not_not.1 (hy ∘ Or.inr))))

/-- Almost everywhere congruence of `IsHajlaszGradient` in both `u` and `g`. -/
theorem IsHajlaszGradient.congr_ae {μ : Measure X} {u₁ u₂ : X → Y} {g₁ g₂ : X → ℝ≥0∞}
    (hg : IsHajlaszGradient μ u₁ g₁) (hu : u₁ =ᵐ[μ] u₂) (hg_eq : g₁ =ᵐ[μ] g₂) :
    IsHajlaszGradient μ u₂ g₂ := by
  rcases hg with ⟨N, hN, hpt⟩
  refine ⟨N ∪ {x | u₁ x ≠ u₂ x} ∪ {x | g₁ x ≠ g₂ x},
    measure_union_null (measure_union_null hN (ae_iff.1 hu)) (ae_iff.1 hg_eq), fun x hx y hy ↦ ?_⟩
  rw [← not_not.1 fun h ↦ hx (Or.inl (Or.inr h)), ← not_not.1 fun h ↦ hy (Or.inl (Or.inr h)),
    ← not_not.1 (hx ∘ Or.inr), ← not_not.1 (hy ∘ Or.inr)]
  exact hpt (fun h ↦ hx (Or.inl (Or.inl h))) (fun h ↦ hy (Or.inl (Or.inl h)))

/-- Equivalence form of almost everywhere congruence for `IsHajlaszGradient`. -/
theorem isHajlaszGradient_congr_ae {μ : Measure X} {u₁ u₂ : X → Y} {g₁ g₂ : X → ℝ≥0∞}
    (hu : u₁ =ᵐ[μ] u₂) (hg : g₁ =ᵐ[μ] g₂) : IsHajlaszGradient μ u₁ g₁ ↔ IsHajlaszGradient μ u₂ g₂ :=
  ⟨fun h ↦ h.congr_ae hu hg, fun h ↦ h.congr_ae hu.symm hg.symm⟩

/-- Every `K`-Lipschitz map admits the constant Hajłasz gradient `(K : ℝ≥0∞) / 2`. -/
theorem _root_.LipschitzWith.isHajlaszGradient {K : ℝ≥0} {u : X → Y} (hu : LipschitzWith K u)
    (μ : Measure X) : IsHajlaszGradient μ u (fun _ ↦ (K : ℝ≥0∞) / 2) :=
  isHajlaszGradient_of_forall fun x y ↦ (hu x y).trans_eq (by rw [ENNReal.add_halves, mul_comm])

/-- Postcomposition with an `L`-Lipschitz map `φ : Y → Z` scales Hajłasz gradients by `L`. -/
theorem _root_.LipschitzWith.comp_isHajlaszGradient {L : ℝ≥0} {φ : Y → Z} (hφ : LipschitzWith L φ)
    {μ : Measure X} {u : X → Y} {g : X → ℝ≥0∞} (hg : IsHajlaszGradient μ u g) :
    IsHajlaszGradient μ (φ ∘ u) ((L : ℝ≥0∞) • g) := by
  rcases hg with ⟨N, hN, hpt⟩; refine ⟨N, hN, fun x hx y hy ↦
    ((hφ (u x) (u y)).trans (mul_le_mul' le_rfl (hpt hx hy))).trans_eq ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, mul_left_comm]

end PseudoEMetric

section PseudoMetricLimit

variable {X Y E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoEMetricSpace Y] [SeminormedAddCommGroup E]

/-- **Sequential almost everywhere `limsup` stability of Hajłasz gradients.** On a pseudometric
measure space `X`, if `g n` is a Hajłasz gradient of `u n` for all `n : ℕ` and `u n x → u₀ x` a.e.,
then `fun x ↦ limsup (fun n ↦ g n x) atTop` is a Hajłasz gradient of `u₀`. -/
theorem isHajlaszGradient_limsup_of_ae_tendsto {μ : Measure X} {u : ℕ → X → Y}
    {g : ℕ → X → ℝ≥0∞} {u₀ : X → Y} (h : ∀ n : ℕ, IsHajlaszGradient μ (u n) (g n))
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))) :
    IsHajlaszGradient μ u₀ (fun x ↦ limsup (fun n ↦ g n x) atTop) := by
  classical
  let N : ℕ → Set X := fun n ↦ (h n).choose
  have hN : ∀ n, μ (N n) = 0 := fun n ↦ (h n).choose_spec.1
  have hpt : ∀ n, ∀ ⦃x : X⦄, x ∉ N n → ∀ ⦃y : X⦄, y ∉ N n →
      edist (u n x) (u n y) ≤ edist x y * (g n x + g n y) := fun n ↦ (h n).choose_spec.2
  refine ⟨(⋃ n, N n) ∪ {x | ¬ Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x))},
    measure_union_null (measure_iUnion_null hN) (ae_iff.1 hu), fun x hx y hy ↦ ?_⟩
  have hlim : Tendsto (fun n ↦ edist (u n x) (u n y)) atTop (𝓝 (edist (u₀ x) (u₀ y))) :=
    (not_not.1 (hx ∘ Or.inr)).edist (not_not.1 (hy ∘ Or.inr))
  calc edist (u₀ x) (u₀ y)
      = limsup (fun n ↦ edist (u n x) (u n y)) atTop := hlim.limsup_eq.symm
    _ ≤ limsup (fun n ↦ edist x y * (g n x + g n y)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦
          hpt n (fun hxN ↦ hx (Or.inl (mem_iUnion.2 ⟨n, hxN⟩)))
            (fun hyN ↦ hy (Or.inl (mem_iUnion.2 ⟨n, hyN⟩))))
    _ = edist x y * limsup (fun n ↦ g n x + g n y) atTop :=
        ENNReal.limsup_const_mul_of_ne_top (edist_ne_top x y)
    _ ≤ edist x y * (limsup (fun n ↦ g n x) atTop + limsup (fun n ↦ g n y) atTop) :=
        mul_le_mul' le_rfl (ENNReal.limsup_add_le (fun n ↦ g n x) (fun n ↦ g n y))

/-- **Sequential almost everywhere limit stability of Hajłasz gradients.** On a pseudometric
measure space `X`, if `g n` is a Hajłasz gradient of `u n` for all `n : ℕ`, `u n x → u₀ x` a.e.,
and `g n x → g₀ x` a.e., then `g₀` is a Hajłasz gradient of `u₀`. -/
theorem isHajlaszGradient_of_ae_tendsto {μ : Measure X} {u : ℕ → X → Y} {g : ℕ → X → ℝ≥0∞}
    {u₀ : X → Y} {g₀ : X → ℝ≥0∞} (h : ∀ n : ℕ, IsHajlaszGradient μ (u n) (g n))
    (hu : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (u₀ x)))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) : IsHajlaszGradient μ u₀ g₀ :=
  (isHajlaszGradient_limsup_of_ae_tendsto h hu).mono_ae (hg.mono fun _ hx ↦ hx.limsup_eq.le)

/-- **Real-normed characterization of Hajłasz gradients.** For `0 ≤ᵐ[μ] g`, `ENNReal.ofReal ∘ g`
is a Hajłasz gradient of `u : X → E` iff outside a `μ`-null set
`‖u x - u y‖ ≤ dist x y * (g x + g y)`. -/
theorem isHajlaszGradient_ofReal_iff {μ : Measure X} {u : X → E} {g : X → ℝ} (hg : 0 ≤ᵐ[μ] g) :
    IsHajlaszGradient μ u (fun x ↦ ENNReal.ofReal (g x)) ↔ ∃ N : Set X, μ N = 0 ∧
      ∀ ⦃x : X⦄, x ∉ N → ∀ ⦃y : X⦄, y ∉ N → ‖u x - u y‖ ≤ dist x y * (g x + g y) := by
  constructor <;> rintro ⟨N, hN, hpt⟩ <;>
    refine ⟨N ∪ {x | ¬ 0 ≤ g x}, measure_union_null hN (ae_iff.1 hg), fun x hx y hy ↦ ?_⟩
  · have hgx : 0 ≤ g x := not_not.1 (hx ∘ Or.inr); have hgy : 0 ≤ g y := not_not.1 (hy ∘ Or.inr)
    have hineq := hpt (hx ∘ Or.inl) (hy ∘ Or.inl)
    rw [edist_dist, dist_eq_norm, edist_dist, ← ENNReal.ofReal_add hgx hgy,
      ← ENNReal.ofReal_mul dist_nonneg] at hineq
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg dist_nonneg (add_nonneg hgx hgy))).1 hineq
  · rw [edist_dist, dist_eq_norm, edist_dist,
      ← ENNReal.ofReal_add (not_not.1 (hx ∘ Or.inr)) (not_not.1 (hy ∘ Or.inr)),
      ← ENNReal.ofReal_mul dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (hpt (hx ∘ Or.inl) (hy ∘ Or.inl))

end PseudoMetricLimit

section Seminorm

variable {X Y Z : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
  [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

/-- The homogeneous **Hajłasz $L^p$ seminorm** of `u : X → Y`: the infimum of `eLpNorm g p μ`
over all `μ`-almost everywhere measurable Hajłasz gradients `g : X → ℝ≥0∞` of `u`. -/
noncomputable def hajlaszSeminorm (p : ℝ≥0∞) (μ : Measure X) (u : X → Y) : ℝ≥0∞ :=
  ⨅ (g : X → ℝ≥0∞) (_ : AEMeasurable g μ ∧ IsHajlaszGradient μ u g), eLpNorm g p μ

/-- Explicit unfolding formula for `hajlaszSeminorm`. -/
theorem hajlaszSeminorm_def (p : ℝ≥0∞) (μ : Measure X) (u : X → Y) :
    hajlaszSeminorm p μ u =
      ⨅ (g : X → ℝ≥0∞) (_ : AEMeasurable g μ ∧ IsHajlaszGradient μ u g), eLpNorm g p μ := by rfl

/-- Any `μ`-almost everywhere measurable Hajłasz gradient bounds `hajlaszSeminorm`. -/
theorem hajlaszSeminorm_le {p : ℝ≥0∞} {μ : Measure X} {u : X → Y} {g : X → ℝ≥0∞}
    (hg_meas : AEMeasurable g μ) (hg : IsHajlaszGradient μ u g) :
    hajlaszSeminorm p μ u ≤ eLpNorm g p μ := by exact iInf₂_le g ⟨hg_meas, hg⟩

/-- Strict upper-bound characterization of `hajlaszSeminorm`. -/
theorem hajlaszSeminorm_lt_iff {p a : ℝ≥0∞} {μ : Measure X} {u : X → Y} :
    hajlaszSeminorm p μ u < a ↔
      ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ IsHajlaszGradient μ u g ∧ eLpNorm g p μ < a := by
  simp only [hajlaszSeminorm_def, iInf_lt_iff, exists_prop, and_assoc]

/-- The Hajłasz seminorm of a constant map vanishes. -/
@[simp]
theorem hajlaszSeminorm_const (p : ℝ≥0∞) (μ : Measure X) (c : Y) :
    hajlaszSeminorm p μ (fun _ : X ↦ c) = 0 :=
  le_antisymm ((hajlaszSeminorm_le aemeasurable_const (isHajlaszGradient_const μ c)).trans_eq
    eLpNorm_zero) zero_le

/-- The Hajłasz seminorm depends only on the `μ`-almost everywhere equivalence class of `u`. -/
theorem hajlaszSeminorm_congr_ae {p : ℝ≥0∞} {μ : Measure X} {u₁ u₂ : X → Y} (hu : u₁ =ᵐ[μ] u₂) :
    hajlaszSeminorm p μ u₁ = hajlaszSeminorm p μ u₂ := by
  simp only [hajlaszSeminorm_def, isHajlaszGradient_congr_ae hu EventuallyEq.rfl]

/-- Upper bound on the Hajłasz $L^p$ seminorm of a `K`-Lipschitz map. -/
theorem _root_.LipschitzWith.hajlaszSeminorm_le {K : ℝ≥0} {u : X → Y} (hu : LipschitzWith K u)
    (p : ℝ≥0∞) (μ : Measure X) :
    hajlaszSeminorm p μ u ≤ ((K : ℝ≥0∞) / 2) * μ univ ^ (1 / p.toReal) := by
  refine (MeasureTheory.hajlaszSeminorm_le aemeasurable_const (hu.isHajlaszGradient μ)).trans ?_
  rcases eq_or_ne p 0 with rfl | hp0; · simp [aestronglyMeasurable_const]
  rcases eq_or_ne μ 0 with rfl | hμ0; · simp
  rw [eLpNorm_const _ hp0 hμ0, eNorm_eq_self]

/-- Postcomposition with an `L`-Lipschitz map scales `hajlaszSeminorm` by at most `L`. -/
theorem _root_.LipschitzWith.comp_hajlaszSeminorm_le {L : ℝ≥0} {φ : Y → Z} (hφ : LipschitzWith L φ)
    (p : ℝ≥0∞) (μ : Measure X) (u : X → Y) :
    hajlaszSeminorm p μ (φ ∘ u) ≤ (L : ℝ≥0∞) * hajlaszSeminorm p μ u := by
  rcases eq_or_ne L 0 with rfl | hL
  · have hzero : IsHajlaszGradient μ (φ ∘ u) 0 :=
      isHajlaszGradient_of_forall fun x y ↦ by simpa using hφ (u x) (u y)
    exact ((MeasureTheory.hajlaszSeminorm_le aemeasurable_const hzero).trans_eq
      eLpNorm_zero).trans_eq (by rw [ENNReal.coe_zero, zero_mul])
  rw [hajlaszSeminorm_def (p := p) (μ := μ) (u := u)]
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 hL) ENNReal.coe_ne_top]
  exact le_iInf₂ fun g hg ↦ (MeasureTheory.hajlaszSeminorm_le (hg.1.const_mul (L : ℝ≥0∞))
    (hφ.comp_isHajlaszGradient hg.2)).trans_eq (eLpNorm_const_mul_ennreal hg.1.aestronglyMeasurable)

end Seminorm

section SobolevSpace

variable {X E : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]

/-- The Hajłasz seminorm of the zero map vanishes. -/
@[simp]
theorem hajlaszSeminorm_zero (p : ℝ≥0∞) (μ : Measure X) :
    hajlaszSeminorm p μ (0 : X → E) = 0 := hajlaszSeminorm_const p μ 0

/-- Membership in the **Hajłasz–Sobolev space** $M^{1,p}(X, \mu; E)$: `MemLp u p μ` together with
a `μ`-almost everywhere measurable Hajłasz gradient in $L^p(\mu)$. -/
def MemHajlaszSobolev (p : ℝ≥0∞) (μ : Measure X) (u : X → E) : Prop :=
  MemLp u p μ ∧ ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ IsHajlaszGradient μ u g ∧ eLpNorm g p μ < ⊤

/-- Explicit unfolding formula for `MemHajlaszSobolev`. -/
theorem memHajlaszSobolev_def (p : ℝ≥0∞) (μ : Measure X) (u : X → E) :
    MemHajlaszSobolev p μ u = (MemLp u p μ ∧
      ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ IsHajlaszGradient μ u g ∧ eLpNorm g p μ < ⊤) := by rfl

/-- Logical characterization of `MemHajlaszSobolev`. -/
@[grind =]
theorem memHajlaszSobolev_iff {p : ℝ≥0∞} {μ : Measure X} {u : X → E} :
    MemHajlaszSobolev p μ u ↔ MemLp u p μ ∧
      ∃ g : X → ℝ≥0∞, AEMeasurable g μ ∧ IsHajlaszGradient μ u g ∧ eLpNorm g p μ < ⊤ := by rfl

/-- Every member of $M^{1,p}(X, \mu; E)$ belongs to $L^p(\mu; E)$. -/
theorem MemHajlaszSobolev.memLp {p : ℝ≥0∞} {μ : Measure X} {u : X → E}
    (hu : MemHajlaszSobolev p μ u) : MemLp u p μ := by exact hu.1

/-- The inhomogeneous **Hajłasz–Sobolev $L^p$ extended seminorm** of `u : X → E`. -/
noncomputable def hajlaszNorm (p : ℝ≥0∞) (μ : Measure X) (u : X → E) : ℝ≥0∞ :=
  eLpNorm u p μ + hajlaszSeminorm p μ u

/-- Explicit unfolding formula for `hajlaszNorm`. -/
theorem hajlaszNorm_def (p : ℝ≥0∞) (μ : Measure X) (u : X → E) :
    hajlaszNorm p μ u = eLpNorm u p μ + hajlaszSeminorm p μ u := by rfl

/-- The inhomogeneous Hajłasz norm of the zero map vanishes. -/
@[simp]
theorem hajlaszNorm_zero (p : ℝ≥0∞) (μ : Measure X) : hajlaszNorm p μ (0 : X → E) = 0 := by
  simp [hajlaszNorm_def]

/-- **Seminorm characterization of $M^{1,p}(X, \mu; E)$.** -/
theorem memHajlaszSobolev_iff_hajlaszSeminorm_lt_top {p : ℝ≥0∞} {μ : Measure X} {u : X → E} :
    MemHajlaszSobolev p μ u ↔ MemLp u p μ ∧ hajlaszSeminorm p μ u < ⊤ := by
  rw [memHajlaszSobolev_iff, hajlaszSeminorm_lt_iff]

/-- **Inhomogeneous norm characterization of $M^{1,p}(X, \mu; E)$** for `p ≠ 0`. -/
theorem memHajlaszSobolev_iff_hajlaszNorm_lt_top {p : ℝ≥0∞} (hp : p ≠ 0) {μ : Measure X}
    {u : X → E} :
    MemHajlaszSobolev p μ u ↔ AEStronglyMeasurable u μ ∧ hajlaszNorm p μ u < ⊤ := by
  rw [memHajlaszSobolev_iff_hajlaszSeminorm_lt_top, hajlaszNorm_def, ENNReal.add_lt_top,
    memLp_iff_eLpNorm_of_ne_zero hp]
  exact ⟨fun ⟨hLp, hsem⟩ ↦ ⟨((memLp_iff_eLpNorm_of_ne_zero hp).2 hLp).aestronglyMeasurable, hLp,
    hsem⟩, fun ⟨_, hLp, hsem⟩ ↦ ⟨hLp, hsem⟩⟩

/-- The inhomogeneous Hajłasz norm depends only on the `μ`-almost everywhere class of `u`. -/
theorem hajlaszNorm_congr_ae {p : ℝ≥0∞} {μ : Measure X} {u₁ u₂ : X → E} (hu : u₁ =ᵐ[μ] u₂) :
    hajlaszNorm p μ u₁ = hajlaszNorm p μ u₂ := by
  rw [hajlaszNorm_def, hajlaszNorm_def, eLpNorm_congr_ae hu, hajlaszSeminorm_congr_ae hu]

/-- Membership in $M^{1,p}(X, \mu; E)$ is invariant under `μ`-almost everywhere equality. -/
theorem MemHajlaszSobolev.congr_ae {p : ℝ≥0∞} {μ : Measure X} {u₁ u₂ : X → E}
    (h : MemHajlaszSobolev p μ u₁) (hu : u₁ =ᵐ[μ] u₂) : MemHajlaszSobolev p μ u₂ := by
  rw [memHajlaszSobolev_iff_hajlaszSeminorm_lt_top] at h ⊢
  exact ⟨h.1.ae_eq hu, by simpa [← hajlaszSeminorm_congr_ae hu] using h.2⟩

end SobolevSpace

private lemma eq_mul_of_smul_le {α 𝕜 : Type*} [NormedDivisionRing 𝕜] [AddCommGroup α] [Module 𝕜 α]
    {F : α → ℝ≥0∞} (h0 : F 0 = 0) (hle : ∀ (c : 𝕜) (u : α), F (c • u) ≤ ‖c‖ₑ * F u)
    (c : 𝕜) (u : α) : F (c • u) = ‖c‖ₑ * F u := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, h0, eNorm_zero, zero_mul]
  refine le_antisymm (hle c u) ?_
  calc ‖c‖ₑ * F u = ‖c‖ₑ * F (c⁻¹ • (c • u)) := by rw [inv_smul_smul₀ hc]
    _ ≤ (‖c‖ₑ * ‖c⁻¹‖ₑ) * F (c • u) := by rw [mul_assoc]; exact mul_le_mul' le_rfl (hle _ _)
    _ = F (c • u) := by
        rw [eNorm_inv hc, ENNReal.mul_inv_cancel (eNorm_ne_zero.2 hc) eNorm_ne_top, one_mul]

section VectorCalculus

variable {X E 𝕜 : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]

/-- Negation preserves Hajłasz gradients. -/
theorem IsHajlaszGradient.neg {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞}
    (hg : IsHajlaszGradient μ u g) : IsHajlaszGradient μ (-u) g := by
  rcases hg with ⟨N, hN, hpt⟩
  exact ⟨N, hN, fun _ hx _ hy ↦ by simpa [edist_neg_neg] using hpt hx hy⟩

/-- Negating `u` preserves `IsHajlaszGradient` in both directions. -/
theorem isHajlaszGradient_neg_iff {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞} :
    IsHajlaszGradient μ (-u) g ↔ IsHajlaszGradient μ u g :=
  ⟨fun h ↦ by simpa using h.neg, IsHajlaszGradient.neg⟩

/-- Negating `u` leaves `hajlaszSeminorm` unchanged. -/
@[simp]
theorem hajlaszSeminorm_neg (p : ℝ≥0∞) (μ : Measure X) (u : X → E) :
    hajlaszSeminorm p μ (-u) = hajlaszSeminorm p μ u := by
  simp only [hajlaszSeminorm_def, isHajlaszGradient_neg_iff]

/-- Negation preserves membership in $M^{1,p}(X, \mu; E)$. -/
theorem MemHajlaszSobolev.neg {p : ℝ≥0∞} {μ : Measure X} {u : X → E}
    (hu : MemHajlaszSobolev p μ u) : MemHajlaszSobolev p μ (-u) := by
  rw [memHajlaszSobolev_iff_hajlaszSeminorm_lt_top] at hu ⊢
  exact ⟨(inhmgELpNorm_mono_eNorm hu.1.aestronglyMeasurable.neg fun _ ↦ by simp).trans_lt hu.1,
    by simpa using hu.2⟩

/-- Pointwise sum of Hajłasz gradients is a Hajłasz gradient of the sum. -/
theorem IsHajlaszGradient.add {μ : Measure X} {u₁ u₂ : X → E} {g₁ g₂ : X → ℝ≥0∞}
    (hg₁ : IsHajlaszGradient μ u₁ g₁) (hg₂ : IsHajlaszGradient μ u₂ g₂) :
    IsHajlaszGradient μ (u₁ + u₂) (g₁ + g₂) := by
  rcases hg₁, hg₂ with ⟨⟨N₁, hN₁, hpt₁⟩, ⟨N₂, hN₂, hpt₂⟩⟩
  refine ⟨N₁ ∪ N₂, measure_union_null hN₁ hN₂, fun x hx y hy ↦ ?_⟩
  calc edist (u₁ x + u₂ x) (u₁ y + u₂ y)
      ≤ edist (u₁ x) (u₁ y) + edist (u₂ x) (u₂ y) := edist_add_add_le (u₁ x) (u₂ x) (u₁ y) (u₂ y)
    _ ≤ edist x y * (g₁ x + g₁ y) + edist x y * (g₂ x + g₂ y) :=
        add_le_add (hpt₁ (hx ∘ Or.inl) (hy ∘ Or.inl)) (hpt₂ (hx ∘ Or.inr) (hy ∘ Or.inr))
    _ = edist x y * ((g₁ + g₂) x + (g₁ + g₂) y) := by
        simp only [Pi.add_apply, ← mul_add, add_add_add_comm]

/-- **Subadditivity of the Hajłasz seminorm** for `1 ≤ p`. -/
theorem hajlaszSeminorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure X) (u₁ u₂ : X → E) :
    hajlaszSeminorm p μ (u₁ + u₂) ≤ hajlaszSeminorm p μ u₁ + hajlaszSeminorm p μ u₂ := by
  rcases eq_or_ne (hajlaszSeminorm p μ u₁) ⊤ with h₁ | h₁; · simp [h₁]
  rcases eq_or_ne (hajlaszSeminorm p μ u₂) ⊤ with h₂ | h₂; · simp [h₂]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
  obtain ⟨g₁, hg₁m, hg₁, hlt₁⟩ := hajlaszSeminorm_lt_iff.1 (ENNReal.lt_add_right h₁ hε2.ne')
  obtain ⟨g₂, hg₂m, hg₂, hlt₂⟩ := hajlaszSeminorm_lt_iff.1 (ENNReal.lt_add_right h₂ hε2.ne')
  calc hajlaszSeminorm p μ (u₁ + u₂)
      ≤ eLpNorm g₁ p μ + eLpNorm g₂ p μ :=
        (hajlaszSeminorm_le (hg₁m.add hg₂m) (hg₁.add hg₂)).trans (eLpNorm_add_le hp)
    _ ≤ (hajlaszSeminorm p μ u₁ + (ε : ℝ≥0∞) / 2) +
          (hajlaszSeminorm p μ u₂ + (ε : ℝ≥0∞) / 2) := add_le_add hlt₁.le hlt₂.le
    _ = hajlaszSeminorm p μ u₁ + hajlaszSeminorm p μ u₂ + ε := by
        rw [add_add_add_comm, ENNReal.add_halves]

/-- **Subadditivity of the inhomogeneous Hajłasz norm** for `1 ≤ p`. -/
theorem hajlaszNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure X) (u₁ u₂ : X → E) :
    hajlaszNorm p μ (u₁ + u₂) ≤ hajlaszNorm p μ u₁ + hajlaszNorm p μ u₂ := by
  rw [hajlaszNorm_def, hajlaszNorm_def, hajlaszNorm_def, add_add_add_comm]
  exact add_le_add (eLpNorm_add_le hp) (hajlaszSeminorm_add_le hp μ u₁ u₂)

/-- Closure of $M^{1,p}(X, \mu; E)$ under addition (for all `p : ℝ≥0∞`, in particular `1 ≤ p`). -/
theorem MemHajlaszSobolev.add {p : ℝ≥0∞} {μ : Measure X} {u₁ u₂ : X → E}
    (hu₁ : MemHajlaszSobolev p μ u₁) (hu₂ : MemHajlaszSobolev p μ u₂) :
    MemHajlaszSobolev p μ (u₁ + u₂) := by
  rcases hu₁, hu₂ with ⟨⟨hLp₁, g₁, hg₁m, hg₁, hlt₁⟩, ⟨hLp₂, g₂, hg₂m, hg₂, hlt₂⟩⟩
  exact ⟨hLp₁.add hLp₂, g₁ + g₂, hg₁m.add hg₂m, hg₁.add hg₂, eLpNorm_add_lt_top hlt₁ hlt₂⟩

/-- Scalar multiplication scales Hajłasz gradients by `‖c‖ₑ`. -/
theorem IsHajlaszGradient.const_smul [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞} (hg : IsHajlaszGradient μ u g) (c : 𝕜) :
    IsHajlaszGradient μ (c • u) (‖c‖ₑ • g) := by
  rcases hg with ⟨N, hN, hpt⟩
  refine ⟨N, hN, fun x hx y hy ↦ ?_⟩
  calc edist ((c • u) x) ((c • u) y)
      = ‖c • (u x - u y)‖ₑ := by dsimp only [Pi.smul_apply]; rw [eDist_eq_eNorm_sub, ← smul_sub]
    _ ≤ ‖c‖ₑ * (edist x y * (g x + g y)) :=
        eNorm_smul_le.trans (by rw [← eDist_eq_eNorm_sub]; exact mul_le_mul' le_rfl (hpt hx hy))
    _ = edist x y * ((‖c‖ₑ • g) x + (‖c‖ₑ • g) y) := by
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, mul_left_comm]

/-- Sub-homogeneity of `hajlaszSeminorm` under bounded scalar action by a normed ring. -/
theorem hajlaszSeminorm_const_smul_le [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (p : ℝ≥0∞) (μ : Measure X) (c : 𝕜) (u : X → E) :
    hajlaszSeminorm p μ (c • u) ≤ ‖c‖ₑ * hajlaszSeminorm p μ u := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, hajlaszSeminorm_zero, eNorm_zero, zero_mul]
  rw [hajlaszSeminorm_def (p := p) (μ := μ) (u := u)]
  simp_rw [ENNReal.mul_iInf_of_ne (eNorm_ne_zero.2 hc) eNorm_ne_top]
  exact le_iInf₂ fun g hg ↦ (hajlaszSeminorm_le (hg.1.const_mul ‖c‖ₑ)
    (hg.2.const_smul c)).trans_eq (eLpNorm_const_mul_ennreal hg.1.aestronglyMeasurable)

/-- Exact homogeneity of `hajlaszSeminorm` over a normed division ring. -/
@[simp]
theorem hajlaszSeminorm_const_smul [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (p : ℝ≥0∞) (μ : Measure X) (c : 𝕜) (u : X → E) :
    hajlaszSeminorm p μ (c • u) = ‖c‖ₑ * hajlaszSeminorm p μ u :=
  eq_mul_of_smul_le (hajlaszSeminorm_zero p μ) (hajlaszSeminorm_const_smul_le p μ) c u

/-- Sub-homogeneity of `hajlaszNorm` under bounded scalar action by a normed ring. -/
theorem hajlaszNorm_const_smul_le [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (p : ℝ≥0∞) (μ : Measure X) (c : 𝕜) (u : X → E) :
    hajlaszNorm p μ (c • u) ≤ ‖c‖ₑ * hajlaszNorm p μ u := by
  rw [hajlaszNorm_def, hajlaszNorm_def, mul_add]
  refine add_le_add ?_ (hajlaszSeminorm_const_smul_le p μ c u)
  by_cases hu : AEStronglyMeasurable u μ
  · simpa [ENNReal.smul_def, eNorm_eq_nnNorm] using
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (hu.const_smul c)
        (.of_forall fun x ↦ by simpa [eNorm_eq_nnNorm] using eNorm_smul_le (r := c) (x := u x)) p
  · rcases eq_or_ne c 0 with rfl | hc; · simp
    rw [eLpNorm_of_not_aestronglyMeasurable hu, ENNReal.mul_top (eNorm_ne_zero.2 hc)]; exact le_top

/-- Exact homogeneity of `hajlaszNorm` over a normed division ring. -/
@[simp]
theorem hajlaszNorm_const_smul [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (p : ℝ≥0∞) (μ : Measure X) (c : 𝕜) (u : X → E) :
    hajlaszNorm p μ (c • u) = ‖c‖ₑ * hajlaszNorm p μ u :=
  eq_mul_of_smul_le (hajlaszNorm_zero p μ) (hajlaszNorm_const_smul_le p μ) c u

/-- Closure of $M^{1,p}(X, \mu; E)$ under scalar multiplication. -/
theorem MemHajlaszSobolev.const_smul [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {p : ℝ≥0∞} {μ : Measure X} {u : X → E} (hu : MemHajlaszSobolev p μ u) (c : 𝕜) :
    MemHajlaszSobolev p μ (c • u) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [memHajlaszSobolev_iff_hajlaszSeminorm_lt_top] at hu ⊢
    refine ⟨?_, (hajlaszSeminorm_const_smul_le 0 μ c u).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top hu.2)⟩
    rw [memLp_iff, inhmgELpNorm_exponent_zero (hu.1.aestronglyMeasurable.const_smul c)]
    refine (measure_mono fun x hx ↦ ?_).trans_lt
      (by rw [← inhmgELpNorm_exponent_zero hu.1.aestronglyMeasurable]; exact hu.1)
    simp only [Function.mem_support, Pi.smul_apply, ne_eq] at hx ⊢
    intro h0
    exact hx (le_antisymm ((eNorm_smul_le (r := c) (x := u x)).trans (by simp [h0])) zero_le)
  · rw [memHajlaszSobolev_iff_hajlaszNorm_lt_top hp] at hu ⊢
    exact ⟨hu.1.const_smul c, (hajlaszNorm_const_smul_le p μ c u).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top hu.2)⟩

end VectorCalculus

section LatticeAndLeibniz

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- **Binary supremum rule for Hajłasz gradients.** If `g_u` and `g_v` are Hajłasz gradients of
`u, v : X → ℝ`, then `g_u ⊔ g_v` is a Hajłasz gradient of `u ⊔ v`. -/
theorem IsHajlaszGradient.sup {μ : Measure X} {u v : X → ℝ} {g_u g_v : X → ℝ≥0∞}
    (hu : IsHajlaszGradient μ u g_u) (hv : IsHajlaszGradient μ v g_v) :
    IsHajlaszGradient μ (u ⊔ v) (g_u ⊔ g_v) := by
  rcases hu, hv with ⟨⟨N₁, hN₁, hpt₁⟩, ⟨N₂, hN₂, hpt₂⟩⟩
  refine ⟨N₁ ∪ N₂, measure_union_null hN₁ hN₂, fun x hx y hy ↦ ?_⟩
  have hmax : edist (u x ⊔ v x) (u y ⊔ v y) ≤ edist (u x) (u y) ⊔ edist (v x) (v y) := by
    simp only [edist_dist, Real.dist_eq, ← ENNReal.ofReal_max]
    exact ENNReal.ofReal_le_ofReal (abs_max_sub_max_le_max _ _ _ _)
  refine hmax.trans (sup_le ?_ ?_)
  · exact (hpt₁ (hx ∘ Or.inl) (hy ∘ Or.inl)).trans
      (mul_le_mul' le_rfl (add_le_add (le_sup_left (a := g_u x)) (le_sup_left (a := g_u y))))
  · exact (hpt₂ (hx ∘ Or.inr) (hy ∘ Or.inr)).trans
      (mul_le_mul' le_rfl (add_le_add (le_sup_right (b := g_v x)) (le_sup_right (b := g_v y))))

/-- **Binary infimum rule for Hajłasz gradients.** If `g_u` and `g_v` are Hajłasz gradients of
`u, v : X → ℝ`, then `g_u ⊔ g_v` is a Hajłasz gradient of `u ⊓ v`. -/
theorem IsHajlaszGradient.inf {μ : Measure X} {u v : X → ℝ} {g_u g_v : X → ℝ≥0∞}
    (hu : IsHajlaszGradient μ u g_u) (hv : IsHajlaszGradient μ v g_v) :
    IsHajlaszGradient μ (u ⊓ v) (g_u ⊔ g_v) := by
  convert (hu.neg.sup hv.neg).neg; ext x; simp [max_neg_neg]

/-- **Absolute-value rule for Hajłasz gradients.** If `g` is a Hajłasz gradient of `u : X → ℝ`,
then `g` is also a Hajłasz gradient of `|u|`. -/
theorem IsHajlaszGradient.abs {μ : Measure X} {u : X → ℝ} {g : X → ℝ≥0∞}
    (hu : IsHajlaszGradient μ u g) : IsHajlaszGradient μ |u| g := by
  simpa [isHajlaszGradient_iff] using lipschitzWith_one_norm.comp_isHajlaszGradient hu

/-- Closure of $M^{1,p}(X, \mu; \mathbb{R})$ under pointwise absolute value. -/
theorem MemHajlaszSobolev.abs {p : ℝ≥0∞} {μ : Measure X} {u : X → ℝ}
    (hu : MemHajlaszSobolev p μ u) : MemHajlaszSobolev p μ |u| := by
  rcases hu with ⟨hLpu, g, hgm, hg, hlt⟩; exact ⟨hLpu.abs, g, hgm, hg.abs, hlt⟩

/-- Closure of $M^{1,p}(X, \mu; \mathbb{R})$ under binary pointwise supremum `u ⊔ v`. -/
theorem MemHajlaszSobolev.sup {p : ℝ≥0∞} {μ : Measure X} {u v : X → ℝ}
    (hu : MemHajlaszSobolev p μ u) (hv : MemHajlaszSobolev p μ v) :
    MemHajlaszSobolev p μ (u ⊔ v) := by
  rcases hu, hv with ⟨⟨hLpu, g_u, hgum, hgu, hlt_u⟩, ⟨hLpv, g_v, hgvm, hgv, hlt_v⟩⟩
  have hmeas : AEStronglyMeasurable (u ⊔ v) μ :=
    (continuous_fst.max continuous_snd).comp_aestronglyMeasurable
      (hLpu.aestronglyMeasurable.prodMk hLpv.aestronglyMeasurable)
  have hLp_sup : MemLp (u ⊔ v) p μ := by
    refine (inhmgELpNorm_mono_eNorm hmeas (g := |u| + |v|) fun x ↦ ?_).trans_lt
      (hLpu.abs.add hLpv.abs)
    have hle : |max (u x) (v x)| ≤ |(|u x| + |v x|)| :=
      (abs_le.2 ⟨by linarith [neg_abs_le (u x), abs_nonneg (v x), le_max_left (u x) (v x)],
        max_le (by linarith [le_abs_self (u x), abs_nonneg (v x)])
          (by linarith [le_abs_self (v x), abs_nonneg (u x)])⟩).trans (le_abs_self _)
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hle
  have hg_lt : eLpNorm (g_u ⊔ g_v) p μ < ⊤ :=
    (eLpNorm_mono_eNorm (hgum.sup hgvm).aestronglyMeasurable fun _ ↦
      sup_le le_self_add le_add_self).trans_lt (eLpNorm_add_lt_top hlt_u hlt_v)
  exact ⟨hLp_sup, g_u ⊔ g_v, hgum.sup hgvm, hgu.sup hgv, hg_lt⟩

/-- Closure of $M^{1,p}(X, \mu; \mathbb{R})$ under binary pointwise infimum `u ⊓ v`. -/
theorem MemHajlaszSobolev.inf {p : ℝ≥0∞} {μ : Measure X} {u v : X → ℝ}
    (hu : MemHajlaszSobolev p μ u) (hv : MemHajlaszSobolev p μ v) :
    MemHajlaszSobolev p μ (u ⊓ v) := by
  convert (hu.neg.sup hv.neg).neg; ext x; simp [max_neg_neg]

/-- **Bounded Leibniz product rule for Hajłasz gradients.** If `u, v : X → ℝ` satisfy
`‖u x‖ₑ ≤ M_u` and `‖v x‖ₑ ≤ M_v` `μ`-almost everywhere, then `M_u • g_v + M_v • g_u` is a Hajłasz
gradient of `u * v`. -/
theorem IsHajlaszGradient.mul {μ : Measure X} {u v : X → ℝ} {g_u g_v : X → ℝ≥0∞}
    {M_u M_v : ℝ≥0∞} (hu : IsHajlaszGradient μ u g_u) (hv : IsHajlaszGradient μ v g_v)
    (hMu : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ M_u) (hMv : ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ M_v) :
    IsHajlaszGradient μ (u * v) (M_u • g_v + M_v • g_u) := by
  rcases hu, hv with ⟨⟨N₁, hN₁, hpt₁⟩, ⟨N₂, hN₂, hpt₂⟩⟩
  refine ⟨N₁ ∪ N₂ ∪ {x | ¬ ‖u x‖ₑ ≤ M_u} ∪ {x | ¬ ‖v x‖ₑ ≤ M_v},
    measure_union_null (measure_union_null (measure_union_null hN₁ hN₂) (ae_iff.1 hMu))
      (ae_iff.1 hMv), fun x hx y hy ↦ ?_⟩
  have h1 := hpt₁ (fun h ↦ hx (Or.inl (Or.inl (Or.inl h))))
    (fun h ↦ hy (Or.inl (Or.inl (Or.inl h))))
  have h2 := hpt₂ (fun h ↦ hx (Or.inl (Or.inl (Or.inr h))))
    (fun h ↦ hy (Or.inl (Or.inl (Or.inr h))))
  calc edist ((u * v) x) ((u * v) y)
      = ‖u x * (v x - v y) + (u x - u y) * v y‖ₑ := by
        dsimp only [Pi.mul_apply]; rw [eDist_eq_eNorm_sub, mul_sub, sub_mul, sub_add_sub_cancel]
    _ ≤ ‖u x‖ₑ * edist (v x) (v y) + edist (u x) (u y) * ‖v y‖ₑ := by
        simpa [eNorm_mul, eDist_eq_eNorm_sub] using eNorm_add_le (u x * (v x - v y))
          ((u x - u y) * v y)
    _ ≤ M_u * (edist x y * (g_v x + g_v y)) + (edist x y * (g_u x + g_u y)) * M_v :=
        add_le_add (mul_le_mul' (not_not.1 fun h ↦ hx (Or.inl (Or.inr h))) h2)
          (mul_le_mul' h1 (not_not.1 (hy ∘ Or.inr)))
    _ = edist x y * ((M_u • g_v + M_v • g_u) x + (M_u • g_v + M_v • g_u) y) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Bounded Leibniz closure in $M^{1,p}(X, \mu; \mathbb{R})$.** If `u, v ∈ M^{1,p}` are also in
`MemLp · ⊤ μ`, then `u * v ∈ M^{1,p}`. -/
theorem MemHajlaszSobolev.mul_of_memLp_top {p : ℝ≥0∞} {μ : Measure X} {u v : X → ℝ}
    (hu : MemHajlaszSobolev p μ u) (hv : MemHajlaszSobolev p μ v)
    (hu_top : MemLp u ⊤ μ) (hv_top : MemLp v ⊤ μ) : MemHajlaszSobolev p μ (u * v) := by
  rcases hu, hv with ⟨⟨hLpu, g_u, hgum, hgu, hlt_u⟩, ⟨_, g_v, hgvm, hgv, hlt_v⟩⟩
  have hMu : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ eLpNorm u ⊤ μ :=
    (ae_le_eLpNormEssSup (f := u)).mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top
  have hMv : ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ eLpNorm v ⊤ μ :=
    (ae_le_eLpNormEssSup (f := v)).mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top
  have hLp_mul : MemLp (u * v) p μ := by
    rcases eq_or_ne p 0 with rfl | hp
    · rw [memLp_iff, inhmgELpNorm_exponent_zero
        (hLpu.aestronglyMeasurable.mul hv_top.aestronglyMeasurable)]
      refine (measure_mono fun x hx ↦ ?_).trans_lt
        (by rwa [← inhmgELpNorm_exponent_zero hLpu.aestronglyMeasurable])
      simp only [Function.mem_support, Pi.mul_apply, eNorm_mul, mul_eq_zero, not_or, ne_eq] at hx ⊢
      exact hx.1
    · rw [memLp_iff_eLpNorm_of_ne_zero hp]
      have hle : eLpNorm (u * v) p μ ≤ (1 : ℝ≥0) * eLpNorm u p μ * eLpNorm v ⊤ μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_top p (· * ·) 1 continuous_mul
          hv_top.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by simp)
      rw [ENNReal.coe_one, one_mul] at hle
      exact hle.trans_lt (ENNReal.mul_lt_top hLpu.eLpNorm_lt_top hv_top.eLpNorm_lt_top)
  have hg_lt₁ : eLpNorm (eLpNorm u ⊤ μ • g_v) p μ < ⊤ := by
    simpa [Pi.smul_def, eLpNorm_const_mul_ennreal hgvm.aestronglyMeasurable] using
      ENNReal.mul_lt_top hu_top.eLpNorm_lt_top hlt_v
  have hg_lt₂ : eLpNorm (eLpNorm v ⊤ μ • g_u) p μ < ⊤ := by
    simpa [Pi.smul_def, eLpNorm_const_mul_ennreal hgum.aestronglyMeasurable] using
      ENNReal.mul_lt_top hv_top.eLpNorm_lt_top hlt_u
  exact ⟨hLp_mul, eLpNorm u ⊤ μ • g_v + eLpNorm v ⊤ μ • g_u,
    (hgvm.const_mul _).add (hgum.const_mul _), hgu.mul hgv hMu hMv,
    eLpNorm_add_lt_top hg_lt₁ hg_lt₂⟩

end LatticeAndLeibniz

private lemma ae_restrict_of_measurableSet_of_forall_mem_diff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s M : Set X} {P : X → Prop} (hP : MeasurableSet {x | P x}) (hM : μ M = 0)
    (h : ∀ x ∈ s, x ∉ M → P x) : ∀ᵐ x ∂μ.restrict s, P x := by
  rw [ae_iff]; change (μ.restrict s) {x | P x}ᶜ = 0; rw [Measure.restrict_apply hP.compl]
  exact measure_mono_null (fun x hx ↦ by_contra fun hxM ↦ hx.1 (h x hx.2 hxM)) hM

section Poincare

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Universal $(1, 1)$ Hajłasz–Poincaré inequality on balls.** On any pseudometric measure space
`(X, d, μ)` (with no doubling or curve hypothesis), for any `u : X → E` a.e. strongly measurable on
`Metric.ball x₀ r` and any Hajłasz gradient `g` of `u` a.e. measurable on the ball,
`⨍⁻_{B(x₀, r)} ‖u - u_{B(x₀, r)}‖ₑ ≤ 4 * ENNReal.ofReal r * ⨍⁻_{B(x₀, r)} g`. -/
theorem IsHajlaszGradient.setLAverage_enorm_sub_setAverage_ball_le
    {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞} (hg : IsHajlaszGradient μ u g) (x₀ : X) (r : ℝ)
    (hu : AEStronglyMeasurable u (μ.restrict (ball x₀ r)))
    (hg_meas : AEMeasurable g (μ.restrict (ball x₀ r))) :
    ⨍⁻ x in ball x₀ r, ‖u x - ⨍ y in ball x₀ r, u y ∂μ‖ₑ ∂μ ≤
      4 * ENNReal.ofReal r * ⨍⁻ x in ball x₀ r, g x ∂μ := by
  set B := ball x₀ r
  rcases le_or_gt r 0 with hr | hr; · simp [B, ball_eq_empty.2 hr]
  rcases eq_or_ne (μ B) 0 with hB0 | hB0; · simp [Measure.restrict_eq_zero.2 hB0]
  rcases eq_or_ne (μ B) ⊤ with hBtop | hBtop; · simp [setLAverage_eq, hBtop]
  rcases hg with ⟨N₀, hN₀, hpt⟩
  let u' : X → E := hu.mk u; have hu'_meas := hu.stronglyMeasurable_mk; have hu_ae := hu.ae_eq_mk
  let g' : X → ℝ≥0∞ := hg_meas.mk g; have hg'_meas := hg_meas.measurable_mk
  have hg_ae : g =ᵐ[μ.restrict B] g' := hg_meas.ae_eq_mk
  let M : Set X := N₀ ∪ ({x | u x ≠ u' x} ∩ B) ∪ ({x | g x ≠ g' x} ∩ B)
  have hM : μ M = 0 := measure_union_null
    (measure_union_null hN₀ (Measure.measure_inter_eq_zero_of_restrict (ae_iff.1 hu_ae)))
    (Measure.measure_inter_eq_zero_of_restrict (ae_iff.1 hg_ae))
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * r); set A : ℝ≥0∞ := ⨍⁻ y in B, g' y ∂μ
  have hc_div : (c * ∫⁻ y in B, g' y ∂μ) / μ B = c * A := by
    rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← ENNReal.div_eq_inv_mul, ← setLAverage_eq]
  have hstep1 : ∀ x ∈ B, x ∉ M → ⨍⁻ y in B, ‖u' x - u' y‖ₑ ∂μ ≤ c * g' x + c * A := by
    intro x hxB hxM
    have hux : u x = u' x := not_not.1 fun hne ↦ hxM (Or.inl (Or.inr ⟨hne, hxB⟩))
    have hgx : g x = g' x := not_not.1 fun hne ↦ hxM (Or.inr ⟨hne, hxB⟩)
    have hae_y : ∀ᵐ y ∂μ.restrict B, ‖u' x - u' y‖ₑ ≤ c * g' x + c * g' y := by
      refine ae_restrict_of_measurableSet_of_forall_mem_diff
        (measurableSet_le (stronglyMeasurable_const.sub hu'_meas).eNorm
          (measurable_const.add (hg'_meas.const_mul c))) hM fun y hyB hyM ↦ ?_
      have hdist : edist x y ≤ c := edist_dist x y ▸ ENNReal.ofReal_le_ofReal
        (by linarith [mem_ball.1 hxB, mem_ball.1 hyB, dist_triangle_right x y x₀])
      rw [← hux, ← not_not.1 fun hne ↦ hyM (Or.inl (Or.inr ⟨hne, hyB⟩)), ← eDist_eq_eNorm_sub,
        ← hgx, ← not_not.1 fun hne ↦ hyM (Or.inr ⟨hne, hyB⟩), ← mul_add]
      exact (hpt (fun h ↦ hxM (Or.inl (Or.inl h))) (fun h ↦ hyM (Or.inl (Or.inl h)))).trans
        (mul_le_mul' hdist le_rfl)
    refine (laverage_mono_ae hae_y).trans_eq ?_
    rw [setLAverage_eq, lintegral_add_left' measurable_const.aemeasurable, setLIntegral_const,
      lintegral_const_mul _ hg'_meas, ENNReal.add_div, ENNReal.mul_div_cancel_right hB0 hBtop,
      hc_div]
  let ν : Measure X := (μ B)⁻¹ • μ.restrict B
  have : IsFiniteMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hB0 hBtop]⟩
  have hmeas_int : Measurable (fun x ↦ ⨍⁻ y in B, ‖u' x - u' y‖ₑ ∂μ) := by
    have hjoint : Measurable (fun p : X × X ↦ ‖u' p.1 - u' p.2‖ₑ) :=
      ((hu'_meas.comp_measurable measurable_fst).sub
        (hu'_meas.comp_measurable measurable_snd)).eNorm
    simpa only [setLAverage_eq'] using hjoint.lintegral_prod_right' (ν := ν)
  have hae_x : ∀ᵐ x ∂μ.restrict B, ⨍⁻ y in B, ‖u' x - u' y‖ₑ ∂μ ≤ c * g' x + c * A :=
    ae_restrict_of_measurableSet_of_forall_mem_diff
      (measurableSet_le hmeas_int ((hg'_meas.const_mul c).add measurable_const)) hM hstep1
  calc ⨍⁻ x in B, ‖u x - ⨍ y in B, u y ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ x in B, ⨍⁻ y in B, ‖u' x - u' y‖ₑ ∂μ ∂μ :=
        (TauCeti.setLAverage_enorm_sub_setAverage_le_setLAverage_setLAverage hu).trans_eq
          (laverage_congr (hu_ae.mono fun _ hx ↦
            laverage_congr (hu_ae.mono fun _ hy ↦ by dsimp only; rw [hx, hy])))
    _ ≤ 2 * c * A := by
        refine (laverage_mono_ae hae_x).trans_eq ?_
        rw [setLAverage_eq, lintegral_add_right _ measurable_const, setLIntegral_const,
          lintegral_const_mul _ hg'_meas, ENNReal.add_div,
          ENNReal.mul_div_cancel_right hB0 hBtop, hc_div, ← two_mul, mul_assoc]
    _ = 4 * ENNReal.ofReal r * ⨍⁻ x in B, g x ∂μ := by
        dsimp only [c, A]; rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          laverage_congr hg_ae.symm]; ring

/-- **Universal $(1, p)$ Hajłasz–Poincaré inequality on balls** (`1 ≤ p`, `p : ℝ`): on any
pseudometric measure space `(X, d, μ)`, `⨍⁻_{B(x₀, r)} ‖u - u_{B(x₀, r)}‖ₑ ≤
4 * ENNReal.ofReal r * (⨍⁻_{B(x₀, r)} g ^ p) ^ (1 / p)`. -/
theorem IsHajlaszGradient.setLAverage_enorm_sub_setAverage_ball_le_rpow
    {μ : Measure X} {u : X → E} {g : X → ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p)
    (hg : IsHajlaszGradient μ u g) (x₀ : X) (r : ℝ)
    (hu : AEStronglyMeasurable u (μ.restrict (ball x₀ r)))
    (hg_meas : AEMeasurable g (μ.restrict (ball x₀ r))) :
    ⨍⁻ x in ball x₀ r, ‖u x - ⨍ y in ball x₀ r, u y ∂μ‖ₑ ∂μ ≤
      4 * ENNReal.ofReal r * (⨍⁻ x in ball x₀ r, g x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (hg.setLAverage_enorm_sub_setAverage_ball_le x₀ r hu hg_meas).trans
    (mul_le_mul' le_rfl ?_)
  have hroot := ENNReal.rpow_le_rpow
    (TauCeti.rpow_laverage_le_laverage_rpow (μ := μ.restrict (ball x₀ r)) (u := g) hp)
    (one_div_nonneg.2 hp0.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hroot

end Poincare

section RealWitnesses

/-- Negative witness on `(ℝ, volume)`: the zero function is *not* a Hajłasz gradient of `id`. -/
theorem not_isHajlaszGradient_id_zero_real :
    ¬ IsHajlaszGradient (volume : Measure ℝ) (id : ℝ → ℝ) 0 := by
  rintro ⟨N, hN, hpt⟩
  have hne (a b : ℝ) (hab : a < b) : (Ioo a b \ N).Nonempty := nonempty_of_measure_ne_zero <| by
    rw [measure_sdiff_null hN, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨x, hx, hxN⟩ := hne 0 1 zero_lt_one; obtain ⟨y, hy, hyN⟩ := hne 2 3 (by norm_num)
  have h0 : edist x y ≤ 0 := by simpa using hpt hxN hyN
  linarith [edist_eq_zero.1 (nonpos_iff_eq_zero.1 h0), hx.2, hy.1]

/-- Combined `[Nontrivial]` positive and negative witnesses for `IsHajlaszGradient` on `ℝ`. -/
theorem exists_isHajlaszGradient_and_not_real :
    (∃ g, IsHajlaszGradient (volume : Measure ℝ) (id : ℝ → ℝ) g) ∧
      ∃ g, ¬ IsHajlaszGradient (volume : Measure ℝ) (id : ℝ → ℝ) g :=
  ⟨⟨_, LipschitzWith.id.isHajlaszGradient volume⟩, 0, not_isHajlaszGradient_id_zero_real⟩

/-- The piecewise-linear **tent function** `max 0 (1 - |x|)` supported on `[-1, 1] ⊆ ℝ`. -/
def tentReal (x : ℝ) : ℝ := max 0 (1 - |x|)

/-- Function-level unfolding formula for `tentReal`. -/
theorem tentReal_def : tentReal = fun x : ℝ ↦ max 0 (1 - |x|) := by rfl

/-- Pointwise evaluation formula for `tentReal`. -/
@[simp, grind =]
theorem tentReal_apply (x : ℝ) : tentReal x = max 0 (1 - |x|) := by rfl

/-- `tentReal` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tentReal : LipschitzWith 1 tentReal := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [tentReal_apply, NNReal.coe_one, one_mul, Real.dist_eq, max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs (1 - |x|) (1 - |y|) 0).trans ?_
  rw [show (1 - |x|) - (1 - |y|) = |y| - |x| by ring, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub x y

/-- The localized indicator `(Set.Icc (-2 : ℝ) 2).indicator 1` is a Hajłasz gradient of `tentReal`
with respect to Lebesgue measure on `ℝ`. -/
theorem isHajlaszGradient_tentReal :
    IsHajlaszGradient (volume : Measure ℝ) tentReal ((Icc (-2 : ℝ) 2).indicator 1) := by
  refine isHajlaszGradient_of_forall fun x y ↦ ?_
  by_cases hxy : x ∈ Icc (-2 : ℝ) 2 ∨ y ∈ Icc (-2 : ℝ) 2
  · have hsum : (1 : ℝ≥0∞) ≤ (Icc (-2 : ℝ) 2).indicator 1 x + (Icc (-2 : ℝ) 2).indicator 1 y := by
      rcases hxy with hx | hy <;> simp [indicator_of_mem, *]
    exact (lipschitzWith_tentReal x y).trans
      ((by simp : (1 : ℝ≥0) * edist x y ≤ edist x y * 1).trans (mul_le_mul' le_rfl hsum))
  · push Not at hxy
    have h0 {z : ℝ} (hz : z ∉ Icc (-2 : ℝ) 2) : tentReal z = 0 := by
      rw [tentReal_apply, max_eq_left_iff]; linarith [lt_of_not_ge fun h ↦ hz (abs_le.1 h)]
    rw [h0 hxy.1, h0 hxy.2, edist_self]; exact zero_le

/-- **Positive witness on `(ℝ, volume)`.** `tentReal` belongs to `MemHajlaszSobolev p volume` for
every exponent `p : ℝ≥0∞`. -/
theorem memHajlaszSobolev_tentReal (p : ℝ≥0∞) :
    MemHajlaszSobolev p (volume : Measure ℝ) tentReal := by
  have : IsFiniteMeasure (volume.restrict (Icc (-2 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hu_ind : tentReal = (Icc (-2 : ℝ) 2).indicator tentReal := by
    ext x; by_cases hx : x ∈ Icc (-2 : ℝ) 2; · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx, tentReal_apply, max_eq_left_iff]
    linarith [lt_of_not_ge fun hle ↦ hx (abs_le.1 hle)]
  have hu_Lp : MemLp tentReal p (volume : Measure ℝ) := by
    rw [hu_ind, memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    have hcont : Continuous tentReal := by
      rw [tentReal_def]; exact continuous_const.max (continuous_const.sub continuous_abs)
    refine (inhmgELpNorm_mono_eNorm hcont.aestronglyMeasurable (g := fun _ : ℝ ↦ (1 : ℝ)) fun x ↦
      ?_).trans_lt (memLp_const_eNorm (c := (1 : ℝ)) eNorm_ne_top)
    have h0 : 0 ≤ tentReal x := by rw [tentReal_apply]; exact le_max_left _ _
    have h1 : tentReal x ≤ 1 := by
      rw [tentReal_apply]; exact max_le zero_le_one (sub_le_self 1 (abs_nonneg x))
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_one, abs_of_nonneg h0]
    exact ENNReal.ofReal_le_ofReal h1
  let g : ℝ → ℝ≥0∞ := (Icc (-2 : ℝ) 2).indicator 1
  have hg_lt : eLpNorm g p (volume : Measure ℝ) < ⊤ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet]
    exact (memLp_const_eNorm (c := (1 : ℝ≥0∞)) (by simp)).eLpNorm_lt_top
  exact ⟨hu_Lp, g, (measurable_const.indicator measurableSet_Icc).aemeasurable,
    isHajlaszGradient_tentReal, hg_lt⟩

private lemma one_le_two_mul_setLIntegral_of_isHajlaszGradient_indicator_Icc
    {g : ℝ → ℝ≥0∞} (hg_meas : Measurable g)
    (hg : IsHajlaszGradient (volume : Measure ℝ) ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) g)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 ≤ 2 * ∫⁻ z in Ioo (-r) r, g z ∂volume := by
  obtain ⟨N, _, hN0, hpt⟩ := hg.exists_measurableSet; set c : ℝ≥0∞ := ENNReal.ofReal (2 * r)
  set A : Set ℝ := Ioo (0 : ℝ) r; set B : Set ℝ := Ioo (-r) (0 : ℝ)
  have hvolA : volume A = ENNReal.ofReal r := by simp [A, Real.volume_Ioo]
  have hvolB : volume B = ENNReal.ofReal r := by simp [B, Real.volume_Ioo]
  have hN_ae : ∀ᵐ z : ℝ ∂volume, z ∉ N := by
    rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hN0
  have haeA := (ae_restrict_mem (μ := volume) (s := A) measurableSet_Ioo).and
    (ae_restrict_of_ae hN_ae)
  have haeB := (ae_restrict_mem (μ := volume) (s := B) measurableSet_Ioo).and
    (ae_restrict_of_ae hN_ae)
  have hinner : ∀ x ∈ A, x ∉ N →
      ENNReal.ofReal r ≤ c * g x * ENNReal.ofReal r + c * ∫⁻ y in B, g y ∂volume := by
    intro x hxA hxN
    have hux : (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x = 1 :=
      indicator_of_mem (s := Icc (0 : ℝ) 1) ⟨hxA.1.le, (hxA.2.trans hr1).le⟩ _
    have hle_y : ∀ᵐ y ∂volume.restrict B, (1 : ℝ≥0∞) ≤ c * g x + c * g y := by
      filter_upwards [haeB] with y ⟨hyB, hyN⟩
      have huy : (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) y = 0 :=
        indicator_of_notMem (s := Icc (0 : ℝ) 1) (fun hy ↦ hyB.2.not_ge hy.1) _
      have hdist : edist x y ≤ c := by
        rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal
          (by rw [abs_of_pos (by linarith [hxA.1, hyB.2])]; linarith [hxA.2, hyB.1])
      have h1 := hpt hxN hyN
      rw [hux, huy, edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one] at h1
      exact (h1.trans (mul_le_mul' hdist le_rfl)).trans_eq (mul_add c (g x) (g y))
    calc ENNReal.ofReal r = ∫⁻ _ in B, (1 : ℝ≥0∞) ∂volume := by rw [setLIntegral_one, hvolB]
      _ ≤ c * g x * ENNReal.ofReal r + c * ∫⁻ y in B, g y ∂volume := by
          exact (lintegral_mono_ae hle_y).trans_eq (by
            rw [lintegral_add_left measurable_const, setLIntegral_const, hvolB,
              lintegral_const_mul c hg_meas])
  have houter : (ENNReal.ofReal r * ENNReal.ofReal r) * 1 ≤
      (ENNReal.ofReal r * ENNReal.ofReal r) * (2 * ∫⁻ z in Ioo (-r) r, g z ∂volume) := by
    have hsum : (∫⁻ x in A, g x ∂volume) + (∫⁻ y in B, g y ∂volume) ≤
        ∫⁻ z in Ioo (-r) r, g z ∂volume := by
      have hdisj : Disjoint A B := Set.disjoint_left.2 fun _ hzA hzB ↦ (hzB.2.trans hzA.1).false
      have hsub : A ∪ B ⊆ Ioo (-r) r := union_subset (fun _ hz ↦ ⟨by linarith [hz.1], hz.2⟩)
        (fun _ hz ↦ ⟨hz.1, by linarith [hz.2]⟩)
      rw [← lintegral_union measurableSet_Ioo hdisj]; exact lintegral_mono_set hsub
    calc (ENNReal.ofReal r * ENNReal.ofReal r) * 1
        = ∫⁻ _ in A, ENNReal.ofReal r ∂volume := by rw [mul_one, setLIntegral_const, hvolA]
      _ ≤ c * ENNReal.ofReal r * ((∫⁻ x in A, g x ∂volume) + (∫⁻ y in B, g y ∂volume)) := by
          refine (lintegral_mono_ae (haeA.mono fun x ⟨hxA, hxN⟩ ↦ hinner x hxA hxN)).trans_eq ?_
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvolA,
            show (fun x ↦ c * g x * ENNReal.ofReal r) = fun x ↦ (c * ENNReal.ofReal r) * g x
              by ext; ring, lintegral_const_mul _ hg_meas]
          ring
      _ ≤ (ENNReal.ofReal r * ENNReal.ofReal r) * (2 * ∫⁻ z in Ioo (-r) r, g z ∂volume) := by
          refine (mul_le_mul' le_rfl hsum).trans_eq ?_; dsimp only [c]
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero hr_ne0 hr_ne0)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 houter

/-- **Negative witness on `(ℝ, volume)`.** For every `1 ≤ p` (including `p = ⊤`), the jump
indicator `(Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)` does not belong to
`MemHajlaszSobolev p volume`. -/
theorem not_memHajlaszSobolev_indicator_Icc_zero_one {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ MemHajlaszSobolev p (volume : Measure ℝ) ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) := by
  rintro ⟨_, g₀, hg₀_meas, hg₀_grad, hg₀_lt⟩
  let g : ℝ → ℝ≥0∞ := hg₀_meas.mk g₀; set S : Set ℝ := Ioo (-1 : ℝ) 1
  have hg_meas : Measurable g := hg₀_meas.measurable_mk; have hg_ae := hg₀_meas.ae_eq_mk
  have hg_grad := hg₀_grad.congr_ae EventuallyEq.rfl hg_ae
  have hg_lt : eLpNorm g p (volume : Measure ℝ) < ⊤ := by rwa [← eLpNorm_congr_ae hg_ae]
  have hS_vol : volume S = ENNReal.ofReal 2 := by
    simpa [S, Real.volume_Ioo] using congrArg ENNReal.ofReal (by norm_num : (1 : ℝ) - (-1) = 2)
  have hL1_lt : ∫⁻ z in S, g z ∂volume < ⊤ := by
    have hg_S := (eLpNorm_restrict_le (f := g) (p := p) (μ := volume) S).trans_lt hg_lt
    have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
      rw [ENNReal.toReal_one, div_one, sub_nonneg]
      rcases eq_or_ne p ⊤ with rfl | hptop; · simp
      exact div_le_one_of_le₀ (by simpa using ENNReal.toReal_mono hptop hp) ENNReal.toReal_nonneg
    have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S) hp
      hg_meas.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable, Measure.restrict_apply_univ,
      hS_vol] at hcomp
    simpa only [eNorm_eq_self] using hcomp.trans_lt
      (ENNReal.mul_lt_top hg_S (ENNReal.rpow_lt_top_of_nonneg hexp ENNReal.ofReal_ne_top))
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2); have hr0 : ∀ n, 0 < r n := fun _ ↦ by positivity
  have hr1 : ∀ n, r n < 1 := fun n ↦ by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioo (-r n) (r n)).indicator g
  have hf_meas : ∀ n, AEMeasurable (f n) volume :=
    fun _ ↦ (hg_meas.indicator measurableSet_Ioo).aemeasurable
  have hf_anti : ∀ᵐ z ∂volume, Antitone (fun n ↦ f n z) := Eventually.of_forall fun z m n hmn ↦ by
    have hr_le : r n ≤ r m := by dsimp [r]; gcongr
    exact indicator_le_indicator_of_subset (s := Ioo (-r n) (r n)) (t := Ioo (-r m) (r m))
      (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩) (fun _ ↦ zero_le) z
  have hf0_fin : ∫⁻ z, f 0 z ∂volume ≠ ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    have hsub : Ioo (-r 0) (r 0) ⊆ S :=
      fun _ hz ↦ ⟨by linarith [hz.1, hr1 0], by linarith [hz.2, hr1 0]⟩
    exact ((lintegral_mono_set hsub).trans_lt hL1_lt).ne
  have hf_tendsto : ∀ᵐ z ∂volume, Tendsto (fun n ↦ f n z) atTop (𝓝 0) := by
    filter_upwards [show ∀ᵐ z : ℝ ∂volume, z ≠ 0 by rw [ae_iff]; simp] with z hz
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / |z|)
    refine tendsto_const_nhds.congr' <| (eventually_ge_atTop N).mono fun n hn ↦ ?_
    symm; apply indicator_of_notMem; intro hmem
    have hcontra : (n : ℝ) + 2 < 1 / |z| := (lt_div_iff₀ (abs_pos.2 hz)).2
      (by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).1 (abs_lt.2 hmem)])
    linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
  have hint := lintegral_tendsto_of_tendsto_of_antitone (F := 0) hf_meas hf_anti hf0_fin hf_tendsto
  simp only [Pi.zero_apply, lintegral_zero] at hint
  have hmul : Tendsto (fun n ↦ 2 * ∫⁻ z, f n z ∂volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hint (Or.inr ENNReal.ofNat_ne_top)
  have hlow : ∀ n, (1 : ℝ≥0∞) ≤ 2 * ∫⁻ z, f n z ∂volume := fun n ↦
    lintegral_indicator measurableSet_Ioo g ▸
      one_le_two_mul_setLIntegral_of_isHajlaszGradient_indicator_Icc hg_meas hg_grad (hr0 n) (hr1 n)
  exact one_ne_zero (le_bot_iff.1
    (le_of_tendsto_of_tendsto tendsto_const_nhds hmul (Eventually.of_forall hlow)))

/-- Non-vacuity witness: for every `p : ℝ≥0∞`, `(ℝ, volume)` admits a nonzero function in
`MemHajlaszSobolev p volume`. -/
theorem exists_memHajlaszSobolev_real (p : ℝ≥0∞) :
    ∃ u : ℝ → ℝ, u ≠ 0 ∧ MemHajlaszSobolev p (volume : Measure ℝ) u :=
  ⟨tentReal, fun h0 ↦ by simpa using congrFun h0 0, memHajlaszSobolev_tentReal p⟩

/-- Non-tautology witness inside $L^p(\mathbb{R})$: for every `1 ≤ p`, `(ℝ, volume)` admits a
function in `MemLp · p volume` that fails to lie in `MemHajlaszSobolev p volume`. -/
theorem exists_memLp_not_memHajlaszSobolev_real {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ u : ℝ → ℝ,
      MemLp u p (volume : Measure ℝ) ∧ ¬ MemHajlaszSobolev p (volume : Measure ℝ) u := by
  refine ⟨(Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ), ?_,
    not_memHajlaszSobolev_indicator_Icc_zero_one hp⟩
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  exact memLp_const_eNorm (c := (1 : ℝ)) eNorm_ne_top

end RealWitnesses

end MeasureTheory
