module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Unique Continuation Principle for the Fractional Laplacian on `L_s(E)`

For a nontrivial finite-dimensional real inner product space `E` of dimension
`n = Module.finrank ℝ E` and fractional order `0 < s < 1`, this module proves the Unique
Continuation Principle (UCP) for the distributional fractional Laplacian `(-Δ)^s` on the weighted
tail space `L_s(E)` via an elementary (under standard Lean axioms) analytic-continuation argument,
together with its
corollaries on `L^p(E)` (`1 ≤ p ≤ ∞`), bounded measurable functions, 1D half-order bounded data
(`s = 1 / 2`), and the real fractional Sobolev space `RealFracSobolev E s`:

1. **Exterior moment vanishing**: if `g ∈ L_s(E)` vanishes a.e. on a nonempty open set `V` and
   `IsFracLaplacianZeroOn s g V`, then `∫ z in Vᶜ, g z * (‖x - z‖²)^{-(β + m)} dz = 0` for all
   `m : ℕ` and all `x` in a ball `ball x₀ r` well inside `V`, where `β = (n + 2s) / 2`. This is
   proved by induction on `m`, applying the Euclidean Laplacian under the integral sign along
   `stdOrthonormalBasis ℝ E`.
2. **Holomorphic continuation in the extension variable `ζ = y²`**: for fixed `x ∈ ball x₀ r`, the
   exterior integral `ζ ↦ ∫ z in Vᶜ, g(z) (‖x - z‖² + ζ)^{-β} dz` is holomorphic on the half-plane
   `{ζ : ℂ | -(r² / 2) < ζ.re}` and has all derivatives vanishing at `ζ = 0`, whence
   `csPoissonExtension s g x y = 0` for all `x ∈ ball x₀ r` and `y > 0`.
3. **Spatial holomorphic continuation and trace recovery**: for fixed `y > 0` and any `x₁ ∈ E`,
   complexifying the line `x₀ + τ (x₁ - x₀)` on a horizontal strip `{τ : ℂ | |τ.im| < δ}` extends
   `csPoissonExtension s g · y = 0` to all of `E`, and `ae_eq_zero_of_csPoissonExtension_eq_zero`
   concludes `g =ᵐ[volume] 0`.
4. **Corollaries and sharpness witnesses**: UCP on `volume.restrict V`, `L^p(E)` (`1 ≤ p ≤ ∞`),
   bounded measurable functions, 1D half-Laplacian (`s = 1 / 2`), and `RealFracSobolev E s` (both
   in distributional and Dirichlet-form formulations), plus sharpness witnesses showing neither
   local vanishing of `g` nor local vanishing of `(-Δ)^s g` may be omitted.

## Main declarations

* `TauCeti.RealFracSobolev.ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn`:
  unique continuation principle for `(-Δ)^s` on `L_s(E)` (`0 < s < 1`).
* `TauCeti.RealFracSobolev.ae_eq_zero_of_memWeightedLs_of_ae_restrict_of_isFracLaplacianZeroOn`:
  restriction-measure variant of UCP on `L_s(E)`.
* `TauCeti.RealFracSobolev.ae_eq_zero_of_memLp_of_isFracLaplacianZeroOn`:
  UCP on `L^p(E)` for all `1 ≤ p ≤ ∞`.
* `TauCeti.RealFracSobolev.ae_eq_zero_of_bounded_of_isFracLaplacianZeroOn`:
  UCP for essentially bounded a.e. strongly measurable functions on `E`.
* `TauCeti.RealFracSobolev.ae_eq_zero_of_bounded_of_isFracLaplacianZeroOn_real_half`:
  one-dimensional half-Laplacian (`s = 1 / 2`) UCP for `L^∞(ℝ)`.
* `TauCeti.RealFracSobolev.eq_zero_of_isFracLaplacianZeroOn`,
  `TauCeti.RealFracSobolev.eq_zero_of_ucp`:
  UCP in `RealFracSobolev E s` (distributional and fractional Dirichlet-form versions).
* `TauCeti.RealFracSobolev.exists_nonzero_const_isFracLaplacianZeroOn`,
  `TauCeti.RealFracSobolev.exists_nonzero_memWeightedLs_ae_zero_on_ball`:
  hypothesis-sharpness witnesses showing both UCP hypotheses are essential.

## References

* Gunther Uhlmann, Philipp Zimmermann, *Fractional Calderón problem with
  $L^{\infty}$-conductivities*, arXiv:2610.17524 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

section UCPHelpers

private theorem norm_cpow_ofReal_of_re_pos {w : ℂ} (hw : 0 < w.re) (q : ℝ) :
    ‖w ^ (q : ℂ)‖ = ‖w‖ ^ q := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  rw [Complex.norm_cpow_of_ne_zero hw0, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    Real.exp_zero, div_one]

private theorem rpow_sq_eq_inv_rpow {a p : ℝ} (ha : 0 < a) :
    (a ^ 2) ^ (-p) = (a ^ (2 * p))⁻¹ := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le, Nat.cast_ofNat, mul_neg, Real.rpow_neg ha.le]

variable {E : Type*} [NormedAddCommGroup E]

private theorem rpow_sq_norm_sub_neg_le_tail {w z : E} {R δ α γ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (hα : 0 < α) (hαγ : α ≤ γ) (hwR : ‖w‖ ≤ R) (hdz : δ ≤ ‖w - z‖) :
    (‖w - z‖ ^ 2) ^ (-(γ / 2)) ≤
      (δ ^ (-(γ - α)) * (δ ^ (-α) + (1 + R / δ) ^ α)) / (1 + ‖z‖ ^ α) := by
  have hpos : 0 < ‖w - z‖ := lt_of_lt_of_le hδ hdz
  have h1 : (1 : ℝ) ≤ δ ^ (-α) * ‖w - z‖ ^ α := by
    rw [Real.rpow_neg hδ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hδ α)]
    exact Real.rpow_le_rpow hδ.le hdz hα.le
  have h2 : ‖z‖ ≤ (1 + R / δ) * ‖w - z‖ := by
    have hzn : ‖z‖ ≤ ‖w - z‖ + ‖w‖ := by
      calc ‖z‖ = ‖(z - w) + w‖ := by abel_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ = ‖w - z‖ + ‖w‖ := by rw [norm_sub_rev]
    have h3 : R ≤ (R / δ) * ‖w - z‖ := by
      calc R = (R / δ) * δ := by field_simp
        _ ≤ (R / δ) * ‖w - z‖ := by gcongr
    linarith
  have h2p : ‖z‖ ^ α ≤ (1 + R / δ) ^ α * ‖w - z‖ ^ α := by
    rw [← Real.mul_rpow (by positivity) hpos.le]
    exact Real.rpow_le_rpow (norm_nonneg z) h2 hα.le
  have hα_bd : (‖w - z‖ ^ α)⁻¹ ≤ (δ ^ (-α) + (1 + R / δ) ^ α) / (1 + ‖z‖ ^ α) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ α),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos α)]
    linarith
  have hdiff_bd : (‖w - z‖ ^ (γ - α))⁻¹ ≤ δ ^ (-(γ - α)) := by
    rw [Real.rpow_neg hδ.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hδ _) (Real.rpow_le_rpow hδ.le hdz (sub_nonneg.mpr hαγ))
  have hsplit : (‖w - z‖ ^ 2) ^ (-(γ / 2)) = (‖w - z‖ ^ (γ - α))⁻¹ * (‖w - z‖ ^ α)⁻¹ := by
    rw [rpow_sq_eq_inv_rpow hpos, mul_div_cancel₀ _ two_ne_zero, ← mul_inv,
      ← Real.rpow_add hpos, sub_add_cancel]
  rw [hsplit, mul_div_assoc]
  exact mul_le_mul hdiff_bd hα_bd (by positivity) (by positivity)

private theorem rpow_sq_norm_sub_add_sq_neg_le_tail {w z : E} {R y' α : ℝ}
    (hy' : 0 < y') (hα : 0 < α) (hwR : ‖w‖ ≤ R) :
    (‖w - z‖ ^ 2 + y' ^ 2) ^ (-(α / 2)) ≤
      max ((y' ^ 2) ^ (-(α / 2)) * (1 + max 1 (2 * R) ^ α)) (2 * 2 ^ α) / (1 + ‖z‖ ^ α) := by
  set K : ℝ := max 1 (2 * R)
  have hden_pos : 0 < 1 + ‖z‖ ^ α := by positivity
  by_cases hz : ‖z‖ ≤ K
  · have h1 : (‖w - z‖ ^ 2 + y' ^ 2) ^ (-(α / 2)) ≤ (y' ^ 2) ^ (-(α / 2)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy') (by linarith [sq_nonneg ‖w - z‖])
        (by linarith)
    have h2 : 1 + ‖z‖ ^ α ≤ 1 + K ^ α := by gcongr
    rw [le_div_iff₀ hden_pos]
    calc (‖w - z‖ ^ 2 + y' ^ 2) ^ (-(α / 2)) * (1 + ‖z‖ ^ α)
        ≤ (y' ^ 2) ^ (-(α / 2)) * (1 + K ^ α) :=
          mul_le_mul h1 h2 hden_pos.le (by positivity)
      _ ≤ max ((y' ^ 2) ^ (-(α / 2)) * (1 + K ^ α)) (2 * 2 ^ α) := le_max_left _ _
  · push Not at hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 (2 * R)).trans hz.le
    have hzR : 2 * R ≤ ‖z‖ := (le_max_right 1 (2 * R)).trans hz.le
    have hdiff : ‖z‖ / 2 ≤ ‖w - z‖ := by
      have htri : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
        have := norm_sub_norm_le z w
        rwa [norm_sub_rev] at this
      linarith
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
    have hsq : (‖z‖ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 + y' ^ 2 := by
      have h1 : (‖z‖ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (w - z)]) hdiff
      linarith [sq_nonneg y']
    have hpow : (‖w - z‖ ^ 2 + y' ^ 2) ^ (-(α / 2)) ≤ ((‖z‖ / 2) ^ 2) ^ (-(α / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
    have hsimp : ((‖z‖ / 2) ^ 2) ^ (-(α / 2)) = 2 ^ α / ‖z‖ ^ α := by
      rw [rpow_sq_eq_inv_rpow (by positivity), mul_div_cancel₀ _ two_ne_zero,
        Real.div_rpow hz_pos.le zero_le_two, inv_div]
    have h1add : 1 + ‖z‖ ^ α ≤ 2 * ‖z‖ ^ α := by
      have hge1 : 1 ≤ ‖z‖ ^ α := Real.one_le_rpow hz1 hα.le
      linarith
    calc (‖w - z‖ ^ 2 + y' ^ 2) ^ (-(α / 2))
        ≤ 2 ^ α / ‖z‖ ^ α := hsimp ▸ hpow
      _ ≤ (2 * 2 ^ α) / (1 + ‖z‖ ^ α) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hz_pos α) hden_pos]
          nlinarith [Real.rpow_pos_of_pos two_pos α]
      _ ≤ max ((y' ^ 2) ^ (-(α / 2)) * (1 + K ^ α)) (2 * 2 ^ α) / (1 + ‖z‖ ^ α) := by
          gcongr; exact le_max_right _ _

private theorem dist_ge_of_mem_ball_compl {V : Set E} {x₀ x z : E} {r : ℝ}
    (hcb : closedBall x₀ (2 * r) ⊆ V) (hx : x ∈ ball x₀ r) (hz : z ∈ Vᶜ) : r ≤ ‖x - z‖ := by
  by_contra hlt
  have hx' : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
  have hzx₀ : ‖z - x₀‖ ≤ 2 * r := by
    calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ = ‖x - z‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
      _ ≤ 2 * r := by linarith [lt_of_not_ge hlt]
  exact hz (hcb (by simpa [mem_closedBall, dist_eq_norm] using hzx₀))

end UCPHelpers

section DirectionalDerivHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasDerivAt_sq_norm_add_smul {w e : E} (he : ‖e‖ = 1) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ‖w + u • e‖ ^ 2) (2 * (⟪w, e⟫_ℝ + t)) t := by
  have heq : (fun u : ℝ ↦ ‖w + u • e‖ ^ 2) = fun u : ℝ ↦ ‖w‖ ^ 2 + 2 * ⟪w, e⟫_ℝ * u + u ^ 2 := by
    ext u
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ ↦ ‖w‖ ^ 2 + 2 * ⟪w, e⟫_ℝ * u) (2 * ⟪w, e⟫_ℝ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * ⟪w, e⟫_ℝ)).const_add (‖w‖ ^ 2)
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  convert h1.add h2 using 1; ring

private theorem hasDerivAt_rpow_neg_sq_norm {w e : E} (he : ‖e‖ = 1) {p t : ℝ}
    (hpos : 0 < ‖w + t • e‖) :
    HasDerivAt (fun u : ℝ ↦ (‖w + u • e‖ ^ 2) ^ (-p))
      (-2 * p * (⟪w, e⟫_ℝ + t) * (‖w + t • e‖ ^ 2) ^ (-(p + 1))) t := by
  have hq := (hasDerivAt_sq_norm_add_smul he t).rpow_const (p := -p)
    (Or.inl (sq_pos_of_pos hpos).ne')
  convert hq using 1
  rw [show -p - 1 = -(p + 1) by ring]
  ring

private theorem hasDerivAt_first_deriv_rpow_neg_sq_norm {w e : E} (he : ‖e‖ = 1) {p t : ℝ}
    (hpos : 0 < ‖w + t • e‖) :
    HasDerivAt
      (fun u : ℝ ↦ -2 * p * (⟪w, e⟫_ℝ + u) * (‖w + u • e‖ ^ 2) ^ (-(p + 1)))
      (-2 * p * (‖w + t • e‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * (⟪w, e⟫_ℝ + t) ^ 2 * (‖w + t • e‖ ^ 2) ^ (-(p + 2))) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -2 * p * (⟪w, e⟫_ℝ + u)) (-2 * p) t := by
    simpa using ((hasDerivAt_id t).const_add ⟪w, e⟫_ℝ).const_mul (-2 * p)
  have hrp : HasDerivAt (fun u : ℝ ↦ (‖w + u • e‖ ^ 2) ^ (-(p + 1)))
      (-2 * (p + 1) * (⟪w, e⟫_ℝ + t) * (‖w + t • e‖ ^ 2) ^ (-(p + 2))) t := by
    simpa [show p + 1 + 1 = p + 2 by ring] using
      hasDerivAt_rpow_neg_sq_norm he (p := p + 1) hpos
  convert hlin.mul hrp using 1; ring

end DirectionalDerivHelpers

section ExteriorMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem exterior_moment_second_deriv_dir_eq_zero {s r p : ℝ} (hs₀ : 0 < s) (hr : 0 < r)
    (hpα : (Module.finrank ℝ E : ℝ) + 2 * s ≤ 2 * p)
    {V : Set E} (hV : IsOpen V) {x₀ x e : E} (hcb : closedBall x₀ (2 * r) ⊆ V)
    (hx : x ∈ ball x₀ r) (he : ‖e‖ = 1) {g : E → ℝ} (hg : MemWeightedLs s g)
    (hm : ∀ y ∈ ball x₀ r, ∫ z in Vᶜ, g z * (‖y - z‖ ^ 2) ^ (-p) = 0) :
    IntegrableOn (fun z : E ↦ g z * (-2 * p * (‖x - z‖ ^ 2) ^ (-(p + 1)) +
      4 * p * (p + 1) * ⟪x - z, e⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)))) Vᶜ volume ∧
    (∫ z in Vᶜ, g z * (-2 * p * (‖x - z‖ ^ 2) ^ (-(p + 1)) +
      4 * p * (p + 1) * ⟪x - z, e⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)))) = 0 := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  have hp : 0 < p := by linarith
  set R : ℝ := ‖x₀‖ + r
  have hR : 0 ≤ R := by positivity
  set C₀ : ℝ := r ^ (-(2 * p - α)) * (r ^ (-α) + (1 + R / r) ^ α)
  set C₁ : ℝ := 2 * p * (r ^ (-(2 * p + 1 - α)) * (r ^ (-α) + (1 + R / r) ^ α))
  set C₂ : ℝ := (2 * p + 4 * p * (p + 1)) * (r ^ (-(2 * p + 2 - α)) * (r ^ (-α) + (1 + R / r) ^ α))
  set ρ : ℝ := r - ‖x - x₀‖
  have hρ : 0 < ρ := sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hx)
  have hnorm_le : ∀ y ∈ ball x₀ r, ‖y‖ ≤ R := fun y hy ↦ by
    have hy' : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    linarith [norm_sub_norm_le y x₀]
  have hmem_ball : ∀ u ∈ ball (0 : ℝ) ρ, x + u • e ∈ ball x₀ r := fun u hu ↦ by
    have hu' : |u| < ρ := by simpa [mem_ball, Real.dist_eq] using hu
    rw [mem_ball, dist_eq_norm]
    calc ‖(x + u • e) - x₀‖ = ‖(x - x₀) + u • e‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖u • e‖ := norm_add_le _ _
      _ = ‖x - x₀‖ + |u| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ < r := by linarith
  have hpos_u : ∀ u ∈ ball (0 : ℝ) ρ, ∀ z ∈ Vᶜ, 0 < ‖(x - z) + u • e‖ := fun u hu z hz ↦ by
    have heq : (x - z) + u • e = (x + u • e) - z := by abel
    rw [heq]
    exact lt_of_lt_of_le hr (dist_ge_of_mem_ball_compl hcb (hmem_ball u hu) hz)
  have hint_dom : ∀ c : ℝ, IntegrableOn (fun z : E ↦ c * (|g z| / (1 + ‖z‖ ^ α))) Vᶜ volume :=
    fun c ↦ (hg.abs.integrable_weighted.const_mul c).integrableOn
  have hbd1 : ∀ u ∈ ball (0 : ℝ) ρ, ∀ z ∈ Vᶜ,
      ‖g z * (-2 * p * (⟪x - z, e⟫_ℝ + u) * (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 1)))‖ ≤
        C₁ * (|g z| / (1 + ‖z‖ ^ α)) := fun u hu z hz ↦ by
    set y : E := x + u • e
    have hy : y ∈ ball x₀ r := hmem_ball u hu
    have hdz := dist_ge_of_mem_ball_compl hcb hy hz
    have hpy : 0 < ‖y - z‖ := lt_of_lt_of_le hr hdz
    have hyz : (x - z) + u • e = y - z := by dsimp only [y]; abel
    have hinner : ⟪x - z, e⟫_ℝ + u = ⟪y - z, e⟫_ℝ := by
      rw [← hyz, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one, conj_trivial]
    have hcs : |⟪y - z, e⟫_ℝ| ≤ ‖y - z‖ := by
      simpa [he] using abs_real_inner_le_norm (y - z) e
    have htail := rpow_sq_norm_sub_neg_le_tail hR hr hα (γ := 2 * p + 1)
      (by linarith) (hnorm_le y hy) hdz
    have hcomb : ‖y - z‖ * (‖y - z‖ ^ 2) ^ (-(p + 1)) = (‖y - z‖ ^ 2) ^ (-((2 * p + 1) / 2)) := by
      have hsq_half : (‖y - z‖ ^ 2) ^ (1 / 2 : ℝ) = ‖y - z‖ := by
        rw [← Real.rpow_natCast ‖y - z‖ 2, ← Real.rpow_mul hpy.le]; norm_num
      calc ‖y - z‖ * (‖y - z‖ ^ 2) ^ (-(p + 1))
          = (‖y - z‖ ^ 2) ^ (1 / 2 : ℝ) * (‖y - z‖ ^ 2) ^ (-(p + 1)) := by rw [hsq_half]
        _ = (‖y - z‖ ^ 2) ^ (1 / 2 + -(p + 1)) := (Real.rpow_add (sq_pos_of_pos hpy) _ _).symm
        _ = (‖y - z‖ ^ 2) ^ (-((2 * p + 1) / 2)) := by congr 1; ring
    have habs2p : |-2 * p| = 2 * p := by
      rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
    rw [hyz, hinner, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, habs2p,
      abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    calc |g z| * (2 * p * |⟪y - z, e⟫_ℝ| * (‖y - z‖ ^ 2) ^ (-(p + 1)))
        ≤ |g z| * (2 * p * ‖y - z‖ * (‖y - z‖ ^ 2) ^ (-(p + 1))) := by gcongr
      _ = |g z| * (2 * p * (‖y - z‖ * (‖y - z‖ ^ 2) ^ (-(p + 1)))) := by ring
      _ = |g z| * (2 * p * (‖y - z‖ ^ 2) ^ (-((2 * p + 1) / 2))) := by rw [hcomb]
      _ ≤ |g z| * (2 * p * ((r ^ (-(2 * p + 1 - α)) * (r ^ (-α) + (1 + R / r) ^ α)) /
            (1 + ‖z‖ ^ α))) := by gcongr
      _ = C₁ * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [C₁]; ring
  have hbd2 : ∀ u ∈ ball (0 : ℝ) ρ, ∀ z ∈ Vᶜ,
      ‖g z * (-2 * p * (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * (⟪x - z, e⟫_ℝ + u) ^ 2 * (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 2)))‖ ≤
        C₂ * (|g z| / (1 + ‖z‖ ^ α)) := fun u hu z hz ↦ by
    set y : E := x + u • e
    have hy : y ∈ ball x₀ r := hmem_ball u hu
    have hdz := dist_ge_of_mem_ball_compl hcb hy hz
    have hpy : 0 < ‖y - z‖ := lt_of_lt_of_le hr hdz
    have hyz : (x - z) + u • e = y - z := by dsimp only [y]; abel
    have hinner : ⟪x - z, e⟫_ℝ + u = ⟪y - z, e⟫_ℝ := by
      rw [← hyz, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one, conj_trivial]
    have hcs : ⟪y - z, e⟫_ℝ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      have h1 : |⟪y - z, e⟫_ℝ| ≤ ‖y - z‖ := by
        simpa [he] using abs_real_inner_le_norm (y - z) e
      nlinarith [sq_abs ⟪y - z, e⟫_ℝ, abs_nonneg ⟪y - z, e⟫_ℝ]
    have htail := rpow_sq_norm_sub_neg_le_tail hR hr hα (γ := 2 * p + 2)
      (by linarith) (hnorm_le y hy) hdz
    rw [show (2 * p + 2) / 2 = p + 1 by ring] at htail
    have hcomb : ‖y - z‖ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2)) = (‖y - z‖ ^ 2) ^ (-(p + 1)) := by
      calc ‖y - z‖ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2))
          = (‖y - z‖ ^ 2) ^ (1 : ℝ) * (‖y - z‖ ^ 2) ^ (-(p + 2)) := by rw [Real.rpow_one]
        _ = (‖y - z‖ ^ 2) ^ (1 + -(p + 2)) := (Real.rpow_add (sq_pos_of_pos hpy) _ _).symm
        _ = (‖y - z‖ ^ 2) ^ (-(p + 1)) := by congr 1; ring
    have hinner_bd : |-2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * ⟪y - z, e⟫_ℝ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2))| ≤
        (2 * p + 4 * p * (p + 1)) * (‖y - z‖ ^ 2) ^ (-(p + 1)) := by
      calc |-2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1)) +
            4 * p * (p + 1) * ⟪y - z, e⟫_ℝ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2))|
          ≤ |-2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1))| +
            |4 * p * (p + 1) * ⟪y - z, e⟫_ℝ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2))| := abs_add_le _ _
        _ = 2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1)) +
            4 * p * (p + 1) * ⟪y - z, e⟫_ℝ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2)) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos hp,
                abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _),
                abs_of_nonneg (by positivity)]
        _ ≤ 2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1)) +
            4 * p * (p + 1) * ‖y - z‖ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2)) := by gcongr
        _ = 2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1)) +
            4 * p * (p + 1) * (‖y - z‖ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2))) := by ring
        _ = (2 * p + 4 * p * (p + 1)) * (‖y - z‖ ^ 2) ^ (-(p + 1)) := by rw [hcomb]; ring
    rw [hyz, hinner, Real.norm_eq_abs, abs_mul]
    calc |g z| * |-2 * p * (‖y - z‖ ^ 2) ^ (-(p + 1)) +
          4 * p * (p + 1) * ⟪y - z, e⟫_ℝ ^ 2 * (‖y - z‖ ^ 2) ^ (-(p + 2))|
        ≤ |g z| * ((2 * p + 4 * p * (p + 1)) * (‖y - z‖ ^ 2) ^ (-(p + 1))) :=
          mul_le_mul_of_nonneg_left hinner_bd (abs_nonneg _)
      _ ≤ |g z| * ((2 * p + 4 * p * (p + 1)) *
          ((r ^ (-(2 * p + 2 - α)) * (r ^ (-α) + (1 + R / r) ^ α)) / (1 + ‖z‖ ^ α))) := by gcongr
      _ = C₂ * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [C₂]; ring
  have hmeas0 : ∀ u : ℝ, AEStronglyMeasurable
      (fun z : E ↦ g z * (‖(x - z) + u • e‖ ^ 2) ^ (-p)) (volume.restrict Vᶜ) := fun u ↦
    hg.aestronglyMeasurable.restrict.mul
      (((((continuous_const.sub continuous_id).add continuous_const).measurable.norm.pow_const
        2).pow_const (-p)).aestronglyMeasurable)
  have hmeas1 : ∀ u : ℝ, AEStronglyMeasurable
      (fun z : E ↦ g z * (-2 * p * (⟪x - z, e⟫_ℝ + u) *
        (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 1)))) (volume.restrict Vᶜ) := fun u ↦ by
    have hm1 : Continuous (fun z : E ↦ -2 * p * (⟪x - z, e⟫_ℝ + u)) := by fun_prop
    have hm2 : Measurable (fun z : E ↦ (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 1))) :=
      (((continuous_const.sub continuous_id).add continuous_const).measurable.norm.pow_const
        2).pow_const _
    exact hg.aestronglyMeasurable.restrict.mul
      (hm1.aestronglyMeasurable.restrict.mul hm2.aestronglyMeasurable)
  have hmeas2 : AEStronglyMeasurable
      (fun z : E ↦ g z * (-2 * p * (‖(x - z) + (0 : ℝ) • e‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * (⟪x - z, e⟫_ℝ + 0) ^ 2 *
          (‖(x - z) + (0 : ℝ) • e‖ ^ 2) ^ (-(p + 2)))) (volume.restrict Vᶜ) := by
    have hm1 : Measurable (fun z : E ↦ -2 * p * (‖(x - z) + (0 : ℝ) • e‖ ^ 2) ^ (-(p + 1))) :=
      measurable_const.mul
        ((((continuous_const.sub continuous_id).add continuous_const).measurable.norm.pow_const
          2).pow_const _)
    have hm2 : Continuous (fun z : E ↦ 4 * p * (p + 1) * (⟪x - z, e⟫_ℝ + 0) ^ 2) := by fun_prop
    have hm3 : Measurable (fun z : E ↦ (‖(x - z) + (0 : ℝ) • e‖ ^ 2) ^ (-(p + 2))) :=
      (((continuous_const.sub continuous_id).add continuous_const).measurable.norm.pow_const
        2).pow_const _
    exact hg.aestronglyMeasurable.restrict.mul
      (hm1.aestronglyMeasurable.add
        (hm2.aestronglyMeasurable.restrict.mul hm3.aestronglyMeasurable))
  have hJ_zero : ∀ u ∈ ball (0 : ℝ) ρ,
      IntegrableOn (fun z : E ↦ g z * (-2 * p * (⟪x - z, e⟫_ℝ + u) *
        (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 1)))) Vᶜ volume ∧
      (∫ z in Vᶜ, g z * (-2 * p * (⟪x - z, e⟫_ℝ + u) *
        (‖(x - z) + u • e‖ ^ 2) ^ (-(p + 1)))) = 0 := fun u hu ↦ by
    have hint0 : IntegrableOn (fun z : E ↦ g z * (‖(x - z) + u • e‖ ^ 2) ^ (-p)) Vᶜ volume :=
      (hint_dom C₀).mono' (hmeas0 u) ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr
        (.of_forall fun z hz ↦ by
          have hy := hmem_ball u hu
          have hdz := dist_ge_of_mem_ball_compl hcb hy hz
          have htail := rpow_sq_norm_sub_neg_le_tail hR hr hα (γ := 2 * p)
            hpα (hnorm_le (x + u • e) hy) hdz
          rw [show 2 * p / 2 = p by ring] at htail
          rw [show (x - z) + u • e = (x + u • e) - z by abel, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
          calc |g z| * (‖(x + u • e) - z‖ ^ 2) ^ (-p)
              ≤ |g z| * (C₀ / (1 + ‖z‖ ^ α)) := mul_le_mul_of_nonneg_left htail (abs_nonneg _)
            _ = C₀ * (|g z| / (1 + ‖z‖ ^ α)) := by ring))
    have hd1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball (0 : ℝ) ρ)
      (F' := fun t z ↦ g z * (-2 * p * (⟪x - z, e⟫_ℝ + t) *
        (‖(x - z) + t • e‖ ^ 2) ^ (-(p + 1))))
      (isOpen_ball.mem_nhds hu) (.of_forall hmeas0) hint0 (hmeas1 u)
      ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr
        (.of_forall fun z hz t ht ↦ hbd1 t ht z hz))
      (hint_dom C₁)
      ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr
        (.of_forall fun z hz t ht ↦
          (hasDerivAt_rpow_neg_sq_norm he (p := p) (hpos_u t ht z hz)).const_mul (g z)))
    have hev0 : (fun t : ℝ ↦ ∫ z in Vᶜ, g z * (‖(x - z) + t • e‖ ^ 2) ^ (-p)) =ᶠ[𝓝 u] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hu] with t ht
      simpa [show ∀ z : E, (x - z) + t • e = (x + t • e) - z from fun _ ↦ by abel] using
        hm (x + t • e) (hmem_ball t ht)
    have hd0 : HasDerivAt (fun t : ℝ ↦ ∫ z in Vᶜ, g z * (‖(x - z) + t • e‖ ^ 2) ^ (-p)) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev0
    exact ⟨hd1.1, hd1.2.unique hd0⟩
  have hd2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball (0 : ℝ) ρ)
    (F' := fun t z ↦ g z * (-2 * p * (‖(x - z) + t • e‖ ^ 2) ^ (-(p + 1)) +
      4 * p * (p + 1) * (⟪x - z, e⟫_ℝ + t) ^ 2 * (‖(x - z) + t • e‖ ^ 2) ^ (-(p + 2))))
    (ball_mem_nhds (0 : ℝ) hρ) (.of_forall hmeas1) (hJ_zero 0 (mem_ball_self hρ)).1 hmeas2
    ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr
      (.of_forall fun z hz t ht ↦ hbd2 t ht z hz))
    (hint_dom C₂)
    ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr
      (.of_forall fun z hz t ht ↦
        (hasDerivAt_first_deriv_rpow_neg_sq_norm he (p := p) (hpos_u t ht z hz)).const_mul (g z)))
  have hev1 : (fun t : ℝ ↦ ∫ z in Vᶜ, g z * (-2 * p * (⟪x - z, e⟫_ℝ + t) *
      (‖(x - z) + t • e‖ ^ 2) ^ (-(p + 1)))) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hρ] with t ht
    exact (hJ_zero t ht).2
  have hd0' : HasDerivAt (fun t : ℝ ↦ ∫ z in Vᶜ, g z * (-2 * p * (⟪x - z, e⟫_ℝ + t) *
      (‖(x - z) + t • e‖ ^ 2) ^ (-(p + 1)))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev1
  have hK0 := hd2.2.unique hd0'
  refine ⟨?_, ?_⟩
  · change Integrable _ (volume.restrict Vᶜ)
    simpa only [zero_smul, add_zero] using hd2.1
  · simpa only [zero_smul, add_zero] using hK0

private theorem exterior_moment_succ_eq_zero {s r : ℝ} (hs₀ : 0 < s) (hr : 0 < r)
    {V : Set E} (hV : IsOpen V) {x₀ : E} (hcb : closedBall x₀ (2 * r) ⊆ V)
    {g : E → ℝ} (hg : MemWeightedLs s g) (m : ℕ)
    (hm : ∀ x ∈ ball x₀ r,
      ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + m)) = 0) :
    ∀ x ∈ ball x₀ r,
      ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + (m + 1 : ℕ))) =
        0 := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set p : ℝ := β + (m : ℝ)
  have hp : 0 < p := by positivity
  intro x hx
  set b := stdOrthonormalBasis ℝ E
  have hK_zero : ∀ i : Fin n,
      IntegrableOn (fun z : E ↦ g z * (-2 * p * (‖x - z‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * ⟪x - z, b i⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)))) Vᶜ volume ∧
      (∫ z in Vᶜ, g z * (-2 * p * (‖x - z‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * ⟪x - z, b i⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)))) = 0 := fun i ↦
    exterior_moment_second_deriv_dir_eq_zero hs₀ hr
      (by dsimp only [p, β, α, n]; linarith [Nat.cast_nonneg (α := ℝ) m])
      hV hcb hx (b.orthonormal.1 i) hg hm
  have hsum_zero : ∑ i : Fin n, ∫ z in Vᶜ, g z * (-2 * p * (‖x - z‖ ^ 2) ^ (-(p + 1)) +
      4 * p * (p + 1) * ⟪x - z, b i⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ (hK_zero i).2
  rw [← integral_finsetSum Finset.univ fun i _ ↦ (hK_zero i).1] at hsum_zero
  have hpt_sum : ∀ z ∈ Vᶜ,
      (∑ i : Fin n, g z * (-2 * p * (‖x - z‖ ^ 2) ^ (-(p + 1)) +
        4 * p * (p + 1) * ⟪x - z, b i⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)))) =
      (2 * p * (2 * s + 2 * (m : ℝ) + 2)) *
        (g z * (‖x - z‖ ^ 2) ^ (-(β + (m + 1 : ℕ)))) := fun z hz ↦ by
    have hpos : 0 < ‖x - z‖ := lt_of_lt_of_le hr (dist_ge_of_mem_ball_compl hcb hx hz)
    have hpars : ∑ i : Fin n, ⟪x - z, b i⟫_ℝ ^ 2 = ‖x - z‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_inner_right (x - z)
    have hcomb : ‖x - z‖ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)) = (‖x - z‖ ^ 2) ^ (-(p + 1)) := by
      calc ‖x - z‖ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2))
          = (‖x - z‖ ^ 2) ^ (1 : ℝ) * (‖x - z‖ ^ 2) ^ (-(p + 2)) := by rw [Real.rpow_one]
        _ = (‖x - z‖ ^ 2) ^ (1 + -(p + 2)) := (Real.rpow_add (sq_pos_of_pos hpos) _ _).symm
        _ = (‖x - z‖ ^ 2) ^ (-(p + 1)) := by congr 1; ring
    have hexp : -(p + 1) = -(β + (m + 1 : ℕ)) := by dsimp only [p]; push_cast; ring
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum2 : (∑ i : Fin n, 4 * p * (p + 1) * ⟪x - z, b i⟫_ℝ ^ 2 *
        (‖x - z‖ ^ 2) ^ (-(p + 2))) =
        4 * p * (p + 1) * (‖x - z‖ ^ 2) ^ (-(p + 1)) := by
      have hfactor : ∀ i : Fin n,
          4 * p * (p + 1) * ⟪x - z, b i⟫_ℝ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2)) =
            (4 * p * (p + 1) * (‖x - z‖ ^ 2) ^ (-(p + 2))) * ⟪x - z, b i⟫_ℝ ^ 2 := fun _ ↦ by ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, hpars]
      calc 4 * p * (p + 1) * (‖x - z‖ ^ 2) ^ (-(p + 2)) * ‖x - z‖ ^ 2
          = 4 * p * (p + 1) * (‖x - z‖ ^ 2 * (‖x - z‖ ^ 2) ^ (-(p + 2))) := by ring
        _ = 4 * p * (p + 1) * (‖x - z‖ ^ 2) ^ (-(p + 1)) := by rw [hcomb]
    rw [hsum2, hexp]
    have hcoeff : (n : ℝ) * (-2 * p) + 4 * p * (p + 1) = 2 * p * (2 * s + 2 * (m : ℝ) + 2) := by
      dsimp only [p, β, α]; ring
    calc g z * ((n : ℝ) * (-2 * p * (‖x - z‖ ^ 2) ^ (-(β + (m + 1 : ℕ)))) +
          4 * p * (p + 1) * (‖x - z‖ ^ 2) ^ (-(β + (m + 1 : ℕ))))
        = g z * (((n : ℝ) * (-2 * p) + 4 * p * (p + 1)) *
            (‖x - z‖ ^ 2) ^ (-(β + (m + 1 : ℕ)))) := by ring
      _ = (2 * p * (2 * s + 2 * (m : ℝ) + 2)) *
            (g z * (‖x - z‖ ^ 2) ^ (-(β + (m + 1 : ℕ)))) := by rw [hcoeff]; ring
  rw [setIntegral_congr_fun hV.isClosed_compl.measurableSet hpt_sum,
    integral_const_mul] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (by positivity)

private theorem exterior_moment_eq_zero {s r : ℝ} (hs₀ : 0 < s) (hr : 0 < r)
    {V : Set E} (hV : IsOpen V) {x₀ : E} (hcb : closedBall x₀ (2 * r) ⊆ V)
    {g : E → ℝ} (hg : MemWeightedLs s g)
    (h0 : ∀ x ∈ ball x₀ r,
      ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) = 0) :
    ∀ (m : ℕ), ∀ x ∈ ball x₀ r,
      ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + m)) = 0 := by
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih => exact exterior_moment_succ_eq_zero hs₀ hr hV hcb hg m ih

end ExteriorMoments

section AnalyticContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem hasDerivAt_exteriorComplexMoment {s r : ℝ} (hs₀ : 0 < s) (hr : 0 < r)
    {V : Set E} (hV : IsOpen V) {x₀ x : E} (hcb : closedBall x₀ (2 * r) ⊆ V)
    (hx : x ∈ ball x₀ r) {g : E → ℝ} (hg : MemWeightedLs s g) (m : ℕ) {ζ : ℂ}
    (hζ : -(r ^ 2 / 2) < ζ.re) :
    HasDerivAt
      (fun w : ℂ ↦ ∫ z in Vᶜ, (g z : ℂ) *
        (((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + m : ℝ) : ℂ)))
      ((-((((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + m : ℝ) : ℂ)) *
        ∫ z in Vᶜ, (g z : ℂ) *
          (((‖x - z‖ ^ 2 : ℝ) : ℂ) + ζ) ^
            (-((((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + (m + 1 : ℕ) : ℝ) : ℂ)))
      ζ := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set β : ℝ := α / 2
  have hα : 0 < α := by positivity
  set U : Set ℂ := {w : ℂ | -(r ^ 2 / 2) < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hre_ge : ∀ w ∈ U, ∀ z ∈ Vᶜ,
      ‖x - z‖ ^ 2 / 2 ≤ ((((‖x - z‖ ^ 2 : ℝ) : ℂ) + w)).re := fun w hw z hz ↦ by
    have hdz : r ≤ ‖x - z‖ := dist_ge_of_mem_ball_compl hcb hx hz
    have hsq : r ^ 2 ≤ ‖x - z‖ ^ 2 := sq_le_sq' (by linarith) hdz
    have hw' : -(r ^ 2 / 2) < w.re := hw
    rw [Complex.add_re, Complex.ofReal_re]; linarith
  have hre_pos : ∀ w ∈ U, ∀ z ∈ Vᶜ, 0 < ((((‖x - z‖ ^ 2 : ℝ) : ℂ) + w)).re := fun w hw z hz ↦ by
    have hdz : r ≤ ‖x - z‖ := dist_ge_of_mem_ball_compl hcb hx hz
    linarith [hre_ge w hw z hz, sq_pos_of_pos (lt_of_lt_of_le hr hdz)]
  have hbd : ∀ (k : ℕ), ∃ C : ℝ, ∀ w ∈ U, ∀ z ∈ Vᶜ,
      ‖(g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((β + (k : ℝ) : ℝ) : ℂ))‖ ≤
        C * (|g z| / (1 + ‖z‖ ^ α)) := fun k ↦ by
    set p : ℝ := β + (k : ℝ)
    have hp : 0 < p := by positivity
    set C : ℝ := 2 ^ p * (r ^ (-(2 * p - α)) * (r ^ (-α) + (1 + ‖x‖ / r) ^ α))
    refine ⟨C, fun w hw z hz ↦ ?_⟩
    have hdz : r ≤ ‖x - z‖ := dist_ge_of_mem_ball_compl hcb hx hz
    have hpos : 0 < ‖x - z‖ := lt_of_lt_of_le hr hdz
    have hw_re := hre_pos w hw z hz
    have hw_norm : ‖x - z‖ ^ 2 / 2 ≤ ‖((‖x - z‖ ^ 2 : ℝ) : ℂ) + w‖ :=
      (hre_ge w hw z hz).trans (Complex.re_le_norm _)
    have hcp : ‖(((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((p : ℝ) : ℂ))‖ ≤
        2 ^ p * (‖x - z‖ ^ 2) ^ (-p) := by
      rw [← Complex.ofReal_neg, norm_cpow_ofReal_of_re_pos hw_re (-p)]
      have h1 : ‖((‖x - z‖ ^ 2 : ℝ) : ℂ) + w‖ ^ (-p) ≤ (‖x - z‖ ^ 2 / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (half_pos (sq_pos_of_pos hpos)) hw_norm (by linarith)
      have h2 : (‖x - z‖ ^ 2 / 2) ^ (-p) = 2 ^ p * (‖x - z‖ ^ 2) ^ (-p) := by
        rw [Real.div_rpow (sq_nonneg _) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
          mul_comm]
      exact h2 ▸ h1
    have htail := rpow_sq_norm_sub_neg_le_tail (norm_nonneg x) hr hα (γ := 2 * p)
      (by dsimp only [p, β]; linarith [Nat.cast_nonneg (α := ℝ) k]) le_rfl hdz
    rw [show 2 * p / 2 = p by ring] at htail
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |g z| * ‖(((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((p : ℝ) : ℂ))‖
        ≤ |g z| * (2 ^ p * (‖x - z‖ ^ 2) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
      _ ≤ |g z| * (2 ^ p * ((r ^ (-(2 * p - α)) * (r ^ (-α) + (1 + ‖x‖ / r) ^ α)) /
            (1 + ‖z‖ ^ α))) := by gcongr
      _ = C * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [C]; ring
  have hmeas : ∀ (k : ℕ) (w : ℂ),
      AEStronglyMeasurable
        (fun z : E ↦ (g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((β + (k : ℝ) : ℝ) : ℂ)))
        (volume.restrict Vᶜ) := fun k w ↦
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).restrict.mul
      (((Complex.continuous_ofReal.measurable.comp
        ((continuous_const.sub continuous_id).measurable.norm.pow_const 2)).add
          measurable_const).pow_const _).aestronglyMeasurable
  obtain ⟨Cm, hCm⟩ := hbd m
  obtain ⟨Cm1, hCm1⟩ := hbd (m + 1)
  have hint_m : IntegrableOn
      (fun z : E ↦ (g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + ζ) ^ (-((β + (m : ℝ) : ℝ) : ℂ)))
      Vᶜ volume :=
    ((hg.abs.integrable_weighted.const_mul Cm).integrableOn).mono' (hmeas m ζ)
      ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr
        (.of_forall fun z hz ↦ hCm ζ hζ z hz))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := U)
    (F' := fun w z ↦ (-((β + (m : ℝ) : ℝ) : ℂ)) *
      ((g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((β + ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ))))
    (hU_open.mem_nhds hζ) (.of_forall (hmeas m)) hint_m
    ((hmeas (m + 1) ζ).const_mul (-((β + (m : ℝ) : ℝ) : ℂ)))
    ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr (.of_forall fun z hz w hw ↦ by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (β + (m : ℝ)) *
            ‖(g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ^ (-((β + ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖
          ≤ (β + (m : ℝ)) * (Cm1 * (|g z| / (1 + ‖z‖ ^ α))) :=
            mul_le_mul_of_nonneg_left (hCm1 w hw z hz) (by positivity)
        _ = ((β + (m : ℝ)) * Cm1) * (|g z| / (1 + ‖z‖ ^ α)) := by ring))
    ((hg.abs.integrable_weighted.const_mul ((β + (m : ℝ)) * Cm1)).integrableOn)
    ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr (.of_forall fun z hz w hw ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ ((‖x - z‖ ^ 2 : ℝ) : ℂ) + u) 1 w :=
        (hasDerivAt_id w).const_add _
      have hslit : (((‖x - z‖ ^ 2 : ℝ) : ℂ) + w) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos w hw z hz))
      have h2 := (h1.cpow_const (c := -((β + (m : ℝ) : ℝ) : ℂ)) hslit).const_mul (g z : ℂ)
      convert h2 using 1
      have hexp : -((β + (m : ℝ) : ℝ) : ℂ) - 1 = -((β + ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hexp]; ring))
  simpa only [integral_const_mul] using hd.2

private theorem csPoissonExtension_eq_zero_on_ball {s r : ℝ} (hs₀ : 0 < s) (hr : 0 < r)
    {V : Set E} (hV : IsOpen V) {x₀ : E} (hcb : closedBall x₀ (2 * r) ⊆ V)
    {g : E → ℝ} (hg : MemWeightedLs s g)
    (hg_V : ∀ᵐ x ∂volume, x ∈ V → g x = 0)
    (hmom : ∀ (m : ℕ), ∀ x ∈ ball x₀ r,
      ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + m)) = 0) :
    ∀ x ∈ ball x₀ r, ∀ y : ℝ, 0 < y → csPoissonExtension s g x y = 0 := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  have hα : 0 < α := by positivity
  intro x hx
  set U : Set ℂ := {ζ : ℂ | -(r ^ 2 / 2) < ζ.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_gt (-(r ^ 2 / 2))).isPreconnected
  have h0U : (0 : ℂ) ∈ U := by
    change -(r ^ 2 / 2) < (0 : ℂ).re
    rw [Complex.zero_re]; nlinarith [sq_pos_of_pos hr]
  set F : ℕ → ℂ → ℂ := fun m ζ ↦
    ∫ z in Vᶜ, (g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + ζ) ^ (-((β + (m : ℝ) : ℝ) : ℂ))
  set c : ℕ → ℂ := fun m ↦ Nat.rec (1 : ℂ) (fun k prev ↦ (-((β + (k : ℝ) : ℝ) : ℂ)) * prev) m
  have hderiv_F : ∀ (m : ℕ), ∀ ζ ∈ U,
      HasDerivAt (F m) ((-((β + (m : ℝ) : ℝ) : ℂ)) * F (m + 1) ζ) ζ := fun m ζ hζ ↦
    hasDerivAt_exteriorComplexMoment hs₀ hr hV hcb hx hg m hζ
  have hF0_ana : AnalyticOnNhd ℂ (F 0) U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr fun ζ hζ ↦
      (hderiv_F 0 ζ hζ).differentiableAt.differentiableWithinAt
  have hiter_eq : ∀ m : ℕ, EqOn (iteratedDeriv m (F 0)) (fun ζ ↦ c m * F m ζ) U := fun m ↦ by
    induction m with
    | zero => intro ζ _; simp [c]
    | succ m ih =>
      intro ζ hζ
      have hev : iteratedDeriv m (F 0) =ᶠ[𝓝 ζ] fun w ↦ c m * F m w :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds hζ) ih
      have hd : HasDerivAt (iteratedDeriv m (F 0)) (c (m + 1) * F (m + 1) ζ) ζ := by
        have h1 := ((hderiv_F m ζ hζ).const_mul (c m)).congr_of_eventuallyEq hev
        convert h1 using 1
        dsimp only [c]; ring
      rw [iteratedDeriv_succ, hd.deriv]
  have hiter_zero : ∀ m : ℕ, iteratedDeriv m (F 0) 0 = 0 := fun m ↦ by
    rw [hiter_eq m h0U]
    dsimp only
    have hFm0 : F m 0 = 0 := by
      have heq : ∀ z ∈ Vᶜ,
          (g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + 0) ^ (-((β + (m : ℝ) : ℝ) : ℂ)) =
            Complex.ofRealCLM (g z * (‖x - z‖ ^ 2) ^ (-(β + (m : ℝ)))) := fun z _ ↦ by
        rw [add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (sq_nonneg _),
          Complex.ofRealCLM_apply, Complex.ofReal_mul]
      have hint_real : IntegrableOn (fun z : E ↦ g z * (‖x - z‖ ^ 2) ^ (-(β + (m : ℝ))))
          Vᶜ volume := by
        set p : ℝ := β + (m : ℝ)
        set Cm : ℝ := r ^ (-(2 * p - α)) * (r ^ (-α) + (1 + ‖x‖ / r) ^ α)
        have hmeas_r : AEStronglyMeasurable
            (fun z : E ↦ g z * (‖x - z‖ ^ 2) ^ (-p)) (volume.restrict Vᶜ) :=
          hg.aestronglyMeasurable.restrict.mul
            (((continuous_const.sub continuous_id).measurable.norm.pow_const
              2).pow_const _).aestronglyMeasurable
        refine ((hg.abs.integrable_weighted.const_mul Cm).integrableOn).mono' hmeas_r
          ((ae_restrict_iff' hV.isClosed_compl.measurableSet).mpr (.of_forall fun z hz ↦ ?_))
        have htail := rpow_sq_norm_sub_neg_le_tail (norm_nonneg x) hr hα (γ := 2 * p)
          (by dsimp only [p, β]; linarith [Nat.cast_nonneg (α := ℝ) m]) le_rfl
          (dist_ge_of_mem_ball_compl hcb hx hz)
        rw [show 2 * p / 2 = p by ring] at htail
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
        calc |g z| * (‖x - z‖ ^ 2) ^ (-p) ≤ |g z| * (Cm / (1 + ‖z‖ ^ α)) :=
              mul_le_mul_of_nonneg_left htail (abs_nonneg _)
          _ = Cm * (|g z| / (1 + ‖z‖ ^ α)) := by ring
      rw [show F m 0 = ∫ z in Vᶜ, (g z : ℂ) *
            (((‖x - z‖ ^ 2 : ℝ) : ℂ) + 0) ^ (-((β + (m : ℝ) : ℝ) : ℂ)) from rfl,
        setIntegral_congr_fun hV.isClosed_compl.measurableSet heq,
        Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply, hmom m x hx,
        Complex.ofReal_zero]
    rw [hFm0, mul_zero]
  have horder : analyticOrderAt (F 0) 0 = ⊤ := by
    by_contra hne
    set k : ℕ := (analyticOrderAt (F 0) 0).toNat
    have hk : analyticOrderAt (F 0) 0 = (k : ℕ∞) := (ENat.natCast_toNat hne).symm
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hF0_ana 0 h0U)).mp hk).2
      (hiter_zero k)
  have hF0_zero : EqOn (F 0) 0 U :=
    hF0_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_preconn h0U
      (analyticOrderAt_eq_top.mp horder)
  intro y hy
  have hyU : ((y ^ 2 : ℝ) : ℂ) ∈ U := by
    change -(r ^ 2 / 2) < ((y ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    nlinarith [sq_pos_of_pos hr, sq_pos_of_pos hy]
  have hFy : F 0 ((y ^ 2 : ℝ) : ℂ) = 0 := hF0_zero hyU
  have heq_y : ∀ z ∈ Vᶜ,
      (g z : ℂ) * (((‖x - z‖ ^ 2 : ℝ) : ℂ) + ((y ^ 2 : ℝ) : ℂ)) ^
        (-((β + ((0 : ℕ) : ℝ) : ℝ) : ℂ)) =
        Complex.ofRealCLM (g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β)) := fun z _ ↦ by
    rw [Nat.cast_zero, add_zero, ← Complex.ofReal_add, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (by positivity), Complex.ofRealCLM_apply, Complex.ofReal_mul]
  have hint_full : Integrable (fun z : E ↦ g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β)) volume := by
    have hc1 : fracPoissonConst (Module.finrank ℝ E) s ≠ 0 := (fracPoissonConst_pos _ hs₀).ne'
    have hc2 : y ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
    refine ((integrable_fracPoissonKernel_mul hs₀ hy hg x).const_mul
      (fracPoissonConst n s * y ^ (2 * s))⁻¹).congr (.of_forall fun z ↦ ?_)
    dsimp only [n, β, α]
    rw [fracPoissonKernel_def, div_eq_mul_inv, Real.rpow_neg (by positivity)]
    field_simp [hc1, hc2]
  have hreal_Vc : ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β) = 0 := by
    have h1 : Complex.ofRealCLM (∫ z in Vᶜ, g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β)) = 0 := by
      rw [← Complex.ofRealCLM.integral_comp_comm hint_full.integrableOn,
        ← setIntegral_congr_fun hV.isClosed_compl.measurableSet heq_y]
      exact hFy
    exact Complex.ofReal_eq_zero.mp h1
  have hreal_V : ∫ z in V, g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β) = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_iff' hV.measurableSet).mpr
      (hg_V.mono fun z hz hzV ↦ by dsimp only [Pi.zero_apply]; rw [hz hzV, zero_mul]))
  have hreal_all : ∫ z : E, g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β) = 0 := by
    rw [← integral_add_compl hV.measurableSet hint_full, hreal_V, hreal_Vc, add_zero]
  rw [csPoissonExtension_def]
  have hrewrite : (fun z : E ↦ fracPoissonKernel s y (x - z) * g z) =
      fun z : E ↦ (fracPoissonConst n s * y ^ (2 * s)) *
        (g z * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β)) := by
    ext z
    rw [fracPoissonKernel_def, div_eq_mul_inv, Real.rpow_neg (by positivity)]
    dsimp only [n, β, α]; ring
  rw [hrewrite, integral_const_mul, hreal_all, mul_zero]

private theorem differentiableOn_csPoissonComplexLine {s y : ℝ} (hs₀ : 0 < s) (hy : 0 < y)
    (x₀ v : E) {g : E → ℝ} (hg : MemWeightedLs s g) :
    DifferentiableOn ℂ
      (fun τ : ℂ ↦ ∫ z : E, (g z : ℂ) *
        ((∑ i : Fin (Module.finrank ℝ E),
          (((⟪x₀ - z, stdOrthonormalBasis ℝ E i⟫_ℝ : ℝ) : ℂ) +
            τ * ((⟪v, stdOrthonormalBasis ℝ E i⟫_ℝ : ℝ) : ℂ)) ^ 2) +
          ((y ^ 2 : ℝ) : ℂ)) ^ (-((((Module.finrank ℝ E : ℝ) + 2 * s) / 2 : ℝ) : ℂ)))
      {τ : ℂ | |τ.im| < (y / 2) / (‖v‖ + 1)} := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  set b := stdOrthonormalBasis ℝ E
  set δ : ℝ := (y / 2) / (‖v‖ + 1)
  have hδ : 0 < δ := by positivity
  have hδv : δ * ‖v‖ ≤ y / 2 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)]
    nlinarith [norm_nonneg v]
  set S : Set ℂ := {τ : ℂ | |τ.im| < δ}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  set Q : ℂ → E → ℂ := fun τ z ↦
    (∑ i : Fin n, (((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) ^ 2) +
      ((y ^ 2 : ℝ) : ℂ)
  set Q' : ℂ → E → ℂ := fun τ z ↦
    2 * ∑ i : Fin n, ((((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) *
      ((⟪v, b i⟫_ℝ : ℝ) : ℂ))
  have hQ_re : ∀ τ : ℂ, ∀ z : E,
      (Q τ z).re = ‖(x₀ + τ.re • v) - z‖ ^ 2 - τ.im ^ 2 * ‖v‖ ^ 2 + y ^ 2 := fun τ z ↦ by
    have hterm : ∀ i : Fin n,
        ((((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) ^ 2).re =
          ⟪(x₀ + τ.re • v) - z, b i⟫_ℝ ^ 2 - τ.im ^ 2 * ⟪v, b i⟫_ℝ ^ 2 := fun i ↦ by
      have hlin : ⟪x₀ - z, b i⟫_ℝ + τ.re * ⟪v, b i⟫_ℝ = ⟪(x₀ + τ.re • v) - z, b i⟫_ℝ := by
        rw [show (x₀ + τ.re • v) - z = (x₀ - z) + τ.re • v by abel, inner_add_left,
          inner_smul_left, conj_trivial]
      rw [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, mul_zero, zero_add, hlin]
      ring
    dsimp only [Q]
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hp1 : ∑ i : Fin n, ⟪(x₀ + τ.re • v) - z, b i⟫_ℝ ^ 2 = ‖(x₀ + τ.re • v) - z‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_inner_right ((x₀ + τ.re • v) - z)
    have hp2 : ∑ i : Fin n, ⟪v, b i⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
      simpa [real_inner_comm] using b.sum_sq_inner_right v
    rw [hp1, hp2]
  set y' : ℝ := Real.sqrt 3 / 2 * y
  have hy' : 0 < y' := by positivity
  have hy'_sq : y' ^ 2 = 3 / 4 * y ^ 2 := by
    dsimp only [y']; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hQ_re_ge : ∀ τ ∈ S, ∀ z : E,
      ‖(x₀ + τ.re • v) - z‖ ^ 2 + y' ^ 2 ≤ (Q τ z).re := fun τ hτ z ↦ by
    rw [hQ_re, hy'_sq]
    have him : |τ.im| < δ := hτ
    have himv : |τ.im| * ‖v‖ ≤ y / 2 :=
      (mul_le_mul_of_nonneg_right him.le (norm_nonneg v)).trans hδv
    have hsq : τ.im ^ 2 * ‖v‖ ^ 2 ≤ (y / 2) ^ 2 := by
      have h1 : (|τ.im| * ‖v‖) ^ 2 ≤ (y / 2) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (abs_nonneg τ.im) (norm_nonneg v)]) himv
      simpa [mul_pow, sq_abs] using h1
    nlinarith
  have hQ_re_pos : ∀ τ ∈ S, ∀ z : E, 0 < (Q τ z).re := fun τ hτ z ↦ by
    linarith [hQ_re_ge τ hτ z, sq_nonneg ‖(x₀ + τ.re • v) - z‖, sq_pos_of_pos hy']
  have hQ_deriv : ∀ τ : ℂ, ∀ z : E, HasDerivAt (fun u : ℂ ↦ Q u z) (Q' τ z) τ := fun τ z ↦ by
    have hsum : HasDerivAt
        (fun u : ℂ ↦ ∑ i : Fin n, (((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + u * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) ^ 2)
        (∑ i : Fin n, 2 * ((((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) *
          ((⟪v, b i⟫_ℝ : ℝ) : ℂ))) τ := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hmul : HasDerivAt (fun u : ℂ ↦ u * ((⟪v, b i⟫_ℝ : ℝ) : ℂ))
          ((⟪v, b i⟫_ℝ : ℝ) : ℂ) τ := by
        have hid : HasDerivAt (fun u : ℂ ↦ u) 1 τ := hasDerivAt_id' τ
        convert hid.mul_const ((⟪v, b i⟫_ℝ : ℝ) : ℂ) using 1
        exact (one_mul ((⟪v, b i⟫_ℝ : ℝ) : ℂ)).symm
      have h1 := hmul.const_add ((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ)
      convert h1.pow 2 using 1; ring
    convert hsum.add_const ((y ^ 2 : ℝ) : ℂ) using 1
    dsimp only [Q']; rw [Finset.mul_sum]
  have hQ'_bd : ∀ τ ∈ S, ∀ z : E,
      ‖Q' τ z‖ ≤ 4 * (n : ℝ) * ‖v‖ * ‖Q τ z‖ ^ (1 / 2 : ℝ) := fun τ hτ z ↦ by
    have hQn : ‖(x₀ + τ.re • v) - z‖ ^ 2 + y' ^ 2 ≤ ‖Q τ z‖ :=
      (hQ_re_ge τ hτ z).trans (Complex.re_le_norm _)
    have hM : ‖(x₀ + τ.re • v) - z‖ ≤ ‖Q τ z‖ ^ (1 / 2 : ℝ) := by
      have h1 : ‖(x₀ + τ.re • v) - z‖ ^ 2 ≤ ‖Q τ z‖ := by linarith [sq_nonneg y']
      have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast ‖(x₀ + τ.re • v) - z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hy2 : y / 2 ≤ ‖Q τ z‖ ^ (1 / 2 : ℝ) := by
      have h1 : (y / 2) ^ 2 ≤ ‖Q τ z‖ := by
        rw [hy'_sq] at hQn; nlinarith [sq_nonneg ‖(x₀ + τ.re • v) - z‖]
      have h2 := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast (y / 2) 2, ← Real.rpow_mul (by positivity : 0 ≤ y / 2),
        show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hterm : ∀ i : Fin n,
        ‖(((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) *
          ((⟪v, b i⟫_ℝ : ℝ) : ℂ)‖ ≤ 2 * ‖v‖ * ‖Q τ z‖ ^ (1 / 2 : ℝ) := fun i ↦ by
      have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
      have hcv : |⟪v, b i⟫_ℝ| ≤ ‖v‖ := by simpa [hbi] using abs_real_inner_le_norm v (b i)
      have hlin : ⟪x₀ - z, b i⟫_ℝ + τ.re * ⟪v, b i⟫_ℝ = ⟪(x₀ + τ.re • v) - z, b i⟫_ℝ := by
        rw [show (x₀ + τ.re • v) - z = (x₀ - z) + τ.re • v by abel, inner_add_left,
          inner_smul_left, conj_trivial]
      have hre_a : |((((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ))).re| ≤
          ‖(x₀ + τ.re • v) - z‖ := by
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, hlin]
        simpa [hbi] using abs_real_inner_le_norm ((x₀ + τ.re • v) - z) (b i)
      have him_a : |((((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ))).im| ≤
          y / 2 := by
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, abs_mul]
        have him : |τ.im| < δ := hτ
        exact (mul_le_mul him.le hcv (abs_nonneg _) hδ.le).trans hδv
      have hna : ‖((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)‖ ≤
          2 * ‖Q τ z‖ ^ (1 / 2 : ℝ) :=
        (Complex.norm_le_abs_re_add_abs_im _).trans
          ((add_le_add hre_a him_a).trans (by linarith))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)‖ * |⟪v, b i⟫_ℝ|
          ≤ (2 * ‖Q τ z‖ ^ (1 / 2 : ℝ)) * ‖v‖ := mul_le_mul hna hcv (abs_nonneg _) (by positivity)
        _ = 2 * ‖v‖ * ‖Q τ z‖ ^ (1 / 2 : ℝ) := by ring
    dsimp only [Q']
    rw [norm_mul, Complex.norm_ofNat]
    calc 2 * ‖∑ i : Fin n, ((((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) *
          ((⟪v, b i⟫_ℝ : ℝ) : ℂ))‖
        ≤ 2 * ∑ i : Fin n, ‖(((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) *
          ((⟪v, b i⟫_ℝ : ℝ) : ℂ)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two
      _ ≤ 2 * ∑ _i : Fin n, (2 * ‖v‖ * ‖Q τ z‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) zero_le_two
      _ = 4 * (n : ℝ) * ‖v‖ * ‖Q τ z‖ ^ (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hQ_cont : ∀ τ : ℂ, Continuous (fun z : E ↦ Q τ z) := fun τ ↦ by dsimp only [Q]; fun_prop
  have hQ'_cont : ∀ τ : ℂ, Continuous (fun z : E ↦ Q' τ z) := fun τ ↦ by dsimp only [Q']; fun_prop
  intro τ₀ hτ₀
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hS_open τ₀ hτ₀
  set ε : ℝ := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ zero_lt_one
  have hsubS : ball τ₀ ε ⊆ S := (ball_subset_ball (min_le_left _ _)).trans hball₀
  set R : ℝ := ‖x₀‖ + (|τ₀.re| + 1) * ‖v‖
  set C₀ : ℝ := max ((y' ^ 2) ^ (-(α / 2)) * (1 + max 1 (2 * R) ^ α)) (2 * 2 ^ α)
  set C₁ : ℝ := 4 * β * (n : ℝ) * ‖v‖ * (y' ^ 2) ^ (-(1 / 2 : ℝ)) * C₀
  have hw_norm_le : ∀ τ ∈ ball τ₀ ε, ‖x₀ + τ.re • v‖ ≤ R := fun τ hτ ↦ by
    have hdist0 : ‖τ - τ₀‖ < ε := by simpa [mem_ball, dist_eq_norm] using hτ
    have hdist : ‖τ - τ₀‖ < 1 := lt_of_lt_of_le hdist0 (min_le_right _ _)
    have hre : |τ.re| ≤ |τ₀.re| + 1 := by
      have h1 : |τ.re - τ₀.re| ≤ ‖τ - τ₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (τ - τ₀)
      have h2 : |τ.re| - |τ₀.re| ≤ |τ.re - τ₀.re| := abs_sub_abs_le_abs_sub _ _
      linarith
    calc ‖x₀ + τ.re • v‖ ≤ ‖x₀‖ + ‖τ.re • v‖ := norm_add_le _ _
      _ = ‖x₀‖ + |τ.re| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R := by dsimp only [R]; gcongr
  have hQ_rpow_le : ∀ τ ∈ ball τ₀ ε, ∀ z : E,
      ‖Q τ z‖ ^ (-β) ≤ C₀ / (1 + ‖z‖ ^ α) := fun τ hτ z ↦ by
    have hQn : ‖(x₀ + τ.re • v) - z‖ ^ 2 + y' ^ 2 ≤ ‖Q τ z‖ :=
      (hQ_re_ge τ (hsubS hτ) z).trans (Complex.re_le_norm _)
    have h1 : ‖Q τ z‖ ^ (-β) ≤ (‖(x₀ + τ.re • v) - z‖ ^ 2 + y' ^ 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQn (by linarith)
    exact h1.trans (rpow_sq_norm_sub_add_sq_neg_le_tail hy' hα (hw_norm_le τ hτ))
  have hmeas0 : ∀ τ : ℂ, AEStronglyMeasurable (fun z : E ↦ (g z : ℂ) * (Q τ z) ^ (-(β : ℂ)))
      volume := fun τ ↦
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (((hQ_cont τ).measurable.pow_const _).aestronglyMeasurable)
  have hint0 : Integrable (fun z : E ↦ (g z : ℂ) * (Q τ₀ z) ^ (-(β : ℂ))) volume := by
    refine (hg.abs.integrable_weighted.const_mul C₀).mono' (hmeas0 τ₀) (.of_forall fun z ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_neg,
      norm_cpow_ofReal_of_re_pos (hQ_re_pos τ₀ hτ₀ z) (-β)]
    calc |g z| * ‖Q τ₀ z‖ ^ (-β) ≤ |g z| * (C₀ / (1 + ‖z‖ ^ α)) :=
          mul_le_mul_of_nonneg_left (hQ_rpow_le τ₀ (mem_ball_self hε) z) (abs_nonneg _)
      _ = C₀ * (|g z| / (1 + ‖z‖ ^ α)) := by ring
  have hmeas1 : AEStronglyMeasurable
      (fun z : E ↦ (g z : ℂ) * (-(β : ℂ) * (Q τ₀ z) ^ (-(β : ℂ) - 1) * Q' τ₀ z)) volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
      (((measurable_const.mul ((hQ_cont τ₀).measurable.pow_const _)).mul
        (hQ'_cont τ₀).measurable).aestronglyMeasurable)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball τ₀ ε)
    (F' := fun τ z ↦ (g z : ℂ) * (-(β : ℂ) * (Q τ z) ^ (-(β : ℂ) - 1) * Q' τ z))
    (ball_mem_nhds τ₀ hε) (.of_forall hmeas0) hint0 hmeas1
    (.of_forall fun z τ hτ ↦ by
      have hτS : τ ∈ S := hsubS hτ
      have hre_pos := hQ_re_pos τ hτS z
      have hQn_pos : 0 < ‖Q τ z‖ := lt_of_lt_of_le hre_pos (Complex.re_le_norm _)
      have hQn_y : y' ^ 2 ≤ ‖Q τ z‖ := by
        have := (hQ_re_ge τ hτS z).trans (Complex.re_le_norm _)
        linarith [sq_nonneg ‖(x₀ + τ.re • v) - z‖]
      have hnorm_cp : ‖(Q τ z) ^ (-(β : ℂ) - 1)‖ = ‖Q τ z‖ ^ (-(β + 1)) := by
        rw [show -(β : ℂ) - 1 = ((-(β + 1) : ℝ) : ℂ) by push_cast; ring,
          norm_cpow_ofReal_of_re_pos hre_pos]
      have hpow_comb : ‖Q τ z‖ ^ (-(β + 1)) * ‖Q τ z‖ ^ (1 / 2 : ℝ) =
          ‖Q τ z‖ ^ (-(1 / 2 : ℝ)) * ‖Q τ z‖ ^ (-β) := by
        rw [← Real.rpow_add hQn_pos, ← Real.rpow_add hQn_pos]; congr 1; ring
      have hhalf : ‖Q τ z‖ ^ (-(1 / 2 : ℝ)) ≤ (y' ^ 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy') hQn_y (by norm_num)
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hβ.le, hnorm_cp]
      calc |g z| * (β * ‖Q τ z‖ ^ (-(β + 1)) * ‖Q' τ z‖)
          ≤ |g z| * (β * ‖Q τ z‖ ^ (-(β + 1)) * (4 * (n : ℝ) * ‖v‖ * ‖Q τ z‖ ^ (1 / 2 : ℝ))) := by
            gcongr; exact hQ'_bd τ hτS z
        _ = |g z| * (4 * β * (n : ℝ) * ‖v‖ *
              (‖Q τ z‖ ^ (-(β + 1)) * ‖Q τ z‖ ^ (1 / 2 : ℝ))) := by ring
        _ = |g z| * (4 * β * (n : ℝ) * ‖v‖ *
              (‖Q τ z‖ ^ (-(1 / 2 : ℝ)) * ‖Q τ z‖ ^ (-β))) := by rw [hpow_comb]
        _ ≤ |g z| * (4 * β * (n : ℝ) * ‖v‖ *
              ((y' ^ 2) ^ (-(1 / 2 : ℝ)) * (C₀ / (1 + ‖z‖ ^ α)))) := by
            gcongr; exact hQ_rpow_le τ hτ z
        _ = C₁ * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [C₁]; ring)
    (hg.abs.integrable_weighted.const_mul C₁)
    (.of_forall fun z τ hτ ↦
      (((hQ_deriv τ z).cpow_const (c := -(β : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (hQ_re_pos τ (hsubS hτ) z)))).const_mul (g z : ℂ)))
  exact hd.2.differentiableAt.differentiableWithinAt

private theorem csPoissonExtension_eq_zero_of_ball {s r : ℝ} (hs₀ : 0 < s) (hr : 0 < r)
    {x₀ : E} {g : E → ℝ} (hg : MemWeightedLs s g)
    (hball : ∀ x ∈ ball x₀ r, ∀ y : ℝ, 0 < y → csPoissonExtension s g x y = 0) :
    ∀ x : E, ∀ y : ℝ, 0 < y → csPoissonExtension s g x y = 0 := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set b := stdOrthonormalBasis ℝ E
  intro x₁ y hy
  set v : E := x₁ - x₀
  set δ : ℝ := (y / 2) / (‖v‖ + 1)
  have hδ : 0 < δ := by positivity
  set S : Set ℂ := {τ : ℂ | |τ.im| < δ}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_preconn : IsPreconnected S := by
    refine Convex.isPreconnected fun τ₁ hτ₁ τ₂ hτ₂ a b' ha hb' hab ↦ ?_
    change |(a • τ₁ + b' • τ₂).im| < δ
    rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      zero_mul, add_zero, add_zero]
    have h1 : |τ₁.im| < δ := hτ₁
    have h2 : |τ₂.im| < δ := hτ₂
    calc |a * τ₁.im + b' * τ₂.im|
        ≤ |a * τ₁.im| + |b' * τ₂.im| := abs_add_le _ _
      _ = a * |τ₁.im| + b' * |τ₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']
      _ < a * δ + b' * δ := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_mul, zero_add] at hab ⊢
              rw [hab, one_mul, one_mul]; exact h2
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha')
                (mul_le_mul_of_nonneg_left h2.le hb')
      _ = δ := by rw [← add_mul, hab, one_mul]
  have hreal_mem : ∀ t : ℝ, (t : ℂ) ∈ S := fun t ↦ by
    change |((t : ℂ)).im| < δ; simpa using hδ
  set Q : ℂ → E → ℂ := fun τ z ↦
    (∑ i : Fin n, (((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + τ * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) ^ 2) +
      ((y ^ 2 : ℝ) : ℂ)
  set G : ℂ → ℂ := fun τ ↦ ∫ z : E, (g z : ℂ) * (Q τ z) ^ (-(β : ℂ))
  have hG_ana : AnalyticOnNhd ℂ G S :=
    (Complex.analyticOnNhd_iff_differentiableOn hS_open).mpr
      (differentiableOn_csPoissonComplexLine hs₀ hy x₀ v hg)
  have hG_real : ∀ t : ℝ,
      G (t : ℂ) = ((∫ z : E, g z * (‖(x₀ + t • v) - z‖ ^ 2 + y ^ 2) ^ (-β) : ℝ) : ℂ) := fun t ↦ by
    have hQt : ∀ z : E, Q (t : ℂ) z = ((‖(x₀ + t • v) - z‖ ^ 2 + y ^ 2 : ℝ) : ℂ) := fun z ↦ by
      dsimp only [Q]
      have hterm : ∀ i : Fin n,
          (((⟪x₀ - z, b i⟫_ℝ : ℝ) : ℂ) + (t : ℂ) * ((⟪v, b i⟫_ℝ : ℝ) : ℂ)) ^ 2 =
            ((⟪(x₀ + t • v) - z, b i⟫_ℝ ^ 2 : ℝ) : ℂ) := fun i ↦ by
        have hlin : ⟪x₀ - z, b i⟫_ℝ + t * ⟪v, b i⟫_ℝ = ⟪(x₀ + t • v) - z, b i⟫_ℝ := by
          rw [show (x₀ + t • v) - z = (x₀ - z) + t • v by abel, inner_add_left,
            inner_smul_left, conj_trivial]
        push_cast [← hlin]; rfl
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_add]
      congr 2
      simpa [real_inner_comm] using b.sum_sq_inner_right ((x₀ + t • v) - z)
    have hint_t :
        Integrable (fun z : E ↦ g z * (‖(x₀ + t • v) - z‖ ^ 2 + y ^ 2) ^ (-β)) volume := by
      have hc1 : fracPoissonConst (Module.finrank ℝ E) s ≠ 0 := (fracPoissonConst_pos _ hs₀).ne'
      have hc2 : y ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      refine ((integrable_fracPoissonKernel_mul hs₀ hy hg (x₀ + t • v)).const_mul
        (fracPoissonConst n s * y ^ (2 * s))⁻¹).congr (.of_forall fun z ↦ ?_)
      dsimp only [n, β, α]
      rw [fracPoissonKernel_def, div_eq_mul_inv, Real.rpow_neg (by positivity)]
      field_simp [hc1, hc2]
    dsimp only [G]
    have hfun : (fun z : E ↦ (g z : ℂ) * (Q (t : ℂ) z) ^ (-(β : ℂ))) =
        fun z : E ↦ Complex.ofRealCLM (g z * (‖(x₀ + t • v) - z‖ ^ 2 + y ^ 2) ^ (-β)) := by
      ext z
      rw [hQt z, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        Complex.ofRealCLM_apply, Complex.ofReal_mul]
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_t, Complex.ofRealCLM_apply]
  have hG_small : ∀ t : ℝ, |t| < r / (‖v‖ + 1) → G (t : ℂ) = 0 := fun t ht ↦ by
    have hmem : x₀ + t • v ∈ ball x₀ r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| * (‖v‖ + 1) < r := (lt_div_iff₀ (by positivity)).mp ht
      nlinarith [abs_nonneg t]
    have hcs0 := hball (x₀ + t • v) hmem y hy
    rw [csPoissonExtension_def] at hcs0
    have hrewrite : (fun z : E ↦ fracPoissonKernel s y ((x₀ + t • v) - z) * g z) =
        fun z : E ↦ (fracPoissonConst n s * y ^ (2 * s)) *
          (g z * (‖(x₀ + t • v) - z‖ ^ 2 + y ^ 2) ^ (-β)) := by
      ext z
      rw [fracPoissonKernel_def, div_eq_mul_inv, Real.rpow_neg (by positivity)]
      dsimp only [n, β, α]; ring
    rw [hrewrite, integral_const_mul] at hcs0
    have hc_ne : fracPoissonConst n s * y ^ (2 * s) ≠ 0 :=
      mul_ne_zero (fracPoissonConst_pos n hs₀).ne' (Real.rpow_pos_of_pos hy _).ne'
    rw [hG_real t, (mul_eq_zero.mp hcs0).resolve_left hc_ne, Complex.ofReal_zero]
  have hfreq : ∃ᶠ τ in 𝓝[≠] (0 : ℂ), G τ = 0 := by
    rw [frequently_iff]
    intro U' hU'
    rw [mem_nhdsWithin] at hU'
    obtain ⟨W, hW_open, h0W, hWU'⟩ := hU'
    obtain ⟨η, hη, hballW⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    set t₀ : ℝ := min (η / 2) (r / (2 * (‖v‖ + 1)))
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hη) (by positivity)
    refine ⟨(t₀ : ℂ), hWU' ⟨hballW ?_, Complex.ofReal_ne_zero.mpr ht₀_pos.ne'⟩, hG_small t₀ ?_⟩
    · rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)
    · rw [abs_of_pos ht₀_pos]
      exact (min_le_right _ _).trans_lt (by
        have hpos : 0 < r / (‖v‖ + 1) := by positivity
        rw [show r / (2 * (‖v‖ + 1)) = (r / (‖v‖ + 1)) / 2 by field_simp]
        exact half_lt_self hpos)
  have hG1 : G (1 : ℂ) = 0 :=
    hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hS_preconn (by simpa using hreal_mem 0)
      hfreq (by simpa using hreal_mem 1)
  have hreal1 := hG_real 1
  rw [Complex.ofReal_one, one_smul, show x₀ + v = x₁ by dsimp only [v]; abel, hG1] at hreal1
  have hint0 : ∫ z : E, g z * (‖x₁ - z‖ ^ 2 + y ^ 2) ^ (-β) = 0 :=
    Complex.ofReal_eq_zero.mp hreal1.symm
  rw [csPoissonExtension_def]
  have hrewrite : (fun z : E ↦ fracPoissonKernel s y (x₁ - z) * g z) =
      fun z : E ↦ (fracPoissonConst n s * y ^ (2 * s)) *
        (g z * (‖x₁ - z‖ ^ 2 + y ^ 2) ^ (-β)) := by
    ext z
    rw [fracPoissonKernel_def, div_eq_mul_inv, Real.rpow_neg (by positivity)]
    dsimp only [n, β, α]; ring
  rw [hrewrite, integral_const_mul, hint0, mul_zero]

end AnalyticContinuation

section UniqueContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Unique Continuation Principle for the fractional Laplacian on `L_s(E)`**:
if `0 < s < 1`, `V ⊆ E` is a nonempty open set, `g ∈ L_s(E)` vanishes almost everywhere on `V`,
and `(-Δ)^s g = 0` in `𝒟'(V)`, then `g = 0` almost everywhere on `E`. -/
theorem ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {g : E → ℝ} (hg : MemWeightedLs s g)
    (hg_V : ∀ᵐ x ∂volume, x ∈ V → g x = 0)
    (hΔg : IsFracLaplacianZeroOn s g V) :
    g =ᵐ[volume] 0 := by
  obtain ⟨x₀, hx₀⟩ := hV_ne
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV_open x₀ hx₀
  set r : ℝ := r₂ / 3
  have hr : 0 < r := by positivity
  have hcb : closedBall x₀ (2 * r) ⊆ V :=
    (closedBall_subset_ball (by dsimp only [r]; linarith)).trans hball₂
  have hext := (isFracLaplacianZeroOn_iff_exterior_eq_zero hs₀ hs₁ hV_open hg hg_V).mp hΔg
  have h0 : ∀ x ∈ ball x₀ r,
      ∫ z in Vᶜ, g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) = 0 := by
    intro x hx
    have hxV : x ∈ V := hcb (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    have hcongr : ∀ z ∈ Vᶜ,
        g z * (‖x - z‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) =
          g z / ‖x - z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := fun z hz ↦ by
      have hpos : 0 < ‖x - z‖ := lt_of_lt_of_le hr (dist_ge_of_mem_ball_compl hcb hx hz)
      rw [rpow_sq_eq_inv_rpow hpos, mul_div_cancel₀ _ two_ne_zero, div_eq_mul_inv]
    rw [setIntegral_congr_fun hV_open.isClosed_compl.measurableSet hcongr]
    exact hext x hxV
  have hmom := exterior_moment_eq_zero hs₀ hr hV_open hcb hg h0
  have hcs_ball := csPoissonExtension_eq_zero_on_ball hs₀ hr hV_open hcb hg hg_V hmom
  have hcs_all := csPoissonExtension_eq_zero_of_ball hs₀ hr hg hcs_ball
  exact ae_eq_zero_of_csPoissonExtension_eq_zero hs₀ hg hcs_all

/-- Restriction-measure formulation of the Unique Continuation Principle on `L_s(E)`:
if `g = 0` a.e. for `volume.restrict V` and `IsFracLaplacianZeroOn s g V`, then
`g =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_memWeightedLs_of_ae_restrict_of_isFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {g : E → ℝ} (hg : MemWeightedLs s g)
    (hg_V : ∀ᵐ x ∂volume.restrict V, g x = 0)
    (hΔg : IsFracLaplacianZeroOn s g V) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn hs₀ hs₁ hV_open hV_ne hg
    ((ae_restrict_iff' hV_open.measurableSet).mp hg_V) hΔg

/-- Unique Continuation Principle for the fractional Laplacian on `L^p(E)` for every `1 ≤ p ≤ ∞`. -/
theorem ae_eq_zero_of_memLp_of_isFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {g : E → ℝ} (hg : MemLp g p volume)
    (hg_V : ∀ᵐ x ∂volume, x ∈ V → g x = 0)
    (hΔg : IsFracLaplacianZeroOn s g V) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn hs₀ hs₁ hV_open hV_ne
    (memWeightedLs_of_memLp hs₀ hp hg) hg_V hΔg

/-- Unique Continuation Principle for the fractional Laplacian on essentially bounded a.e. strongly
measurable functions on `E`. -/
theorem ae_eq_zero_of_bounded_of_isFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {C : ℝ} (hg_bdd : ∀ᵐ x ∂volume, |g x| ≤ C)
    (hg_V : ∀ᵐ x ∂volume, x ∈ V → g x = 0)
    (hΔg : IsFracLaplacianZeroOn s g V) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn hs₀ hs₁ hV_open hV_ne
    (MemWeightedLs.of_bounded hs₀ hg_meas hg_bdd) hg_V hΔg

/-- Unique Continuation Principle in `RealFracSobolev E s`: if `u ∈ H^s(E)` (`0 < s < 1`) vanishes
a.e. on a nonempty open set `V` and satisfies `IsFracLaplacianZeroOn s u.toLp V`, then `u = 0`. -/
theorem eq_zero_of_isFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {u : RealFracSobolev E s}
    (hu_V : ∀ᵐ x ∂volume, x ∈ V → u.toLp x = 0)
    (hΔu : IsFracLaplacianZeroOn s u.toLp V) :
    u = 0 := by
  have hae : (u.toLp : E → ℝ) =ᵐ[volume] 0 :=
    ae_eq_zero_of_memLp_of_isFracLaplacianZeroOn hs₀ hs₁ one_le_two hV_open hV_ne
      (Lp.memLp u.toLp) hu_V hΔu
  refine toLp_injective (Lp.ext ?_)
  filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx1 hx2
  rw [toLp_zero, hx1, hx2]

/-- Variational Unique Continuation Principle in `RealFracSobolev E s`: if `u ∈ H^s(E)`
(`0 < s < 1`) vanishes a.e. on a nonempty open set `V` and its fractional Dirichlet form vanishes
against all smooth compactly supported test functions supported in `V`, then `u = 0`. -/
theorem eq_zero_of_ucp [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {V : Set E} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    {u : RealFracSobolev E s}
    (hu_V : ∀ᵐ x ∂volume, x ∈ V → u.toLp x = 0)
    (hΔu : ∀ (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ V → u.fracDirichletForm (ofCompactSupport hφ hc) = 0) :
    u = 0 :=
  eq_zero_of_isFracLaplacianZeroOn hs₀ hs₁ hV_open hV_ne hu_V <|
    (isFracLaplacianZeroOn_iff s u.toLp V).mpr fun φ hφ hc hsupp ↦ by
      rw [fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u hφ hc]
      exact hΔu φ hφ hc hsupp

/-- Sharpness witness (dropping local vanishing of `g`): the constant function `1` belongs to
`L_s(E)` and satisfies `IsFracLaplacianZeroOn s 1 V` on every set `V`, yet is not a.e. zero. -/
theorem exists_nonzero_const_isFracLaplacianZeroOn [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (V : Set E) :
    ∃ g : E → ℝ, MemWeightedLs s g ∧ IsFracLaplacianZeroOn s g V ∧ ¬ g =ᵐ[volume] 0 := by
  refine ⟨fun _ ↦ 1, memWeightedLs_const hs₀ 1, isFracLaplacianZeroOn_const hs₀ hs₁ 1 V, fun h ↦ ?_⟩
  have hnull : volume (univ : Set E) = 0 := by
    have hae := ae_iff.mp h
    simp [one_ne_zero] at hae
  exact (measure_ball_pos volume (0 : E) zero_lt_one).ne'
    (measure_mono_null (subset_univ _) hnull)

/-- Sharpness witness (dropping `IsFracLaplacianZeroOn`): there exists a smooth bump function
`g ∈ L_s(E)` vanishing on `ball 0 1` that is not a.e. zero (and hence fails
`IsFracLaplacianZeroOn s g (ball 0 1)`). -/
theorem exists_nonzero_memWeightedLs_ae_zero_on_ball [Nontrivial E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ g : E → ℝ, MemWeightedLs s g ∧ (∀ᵐ x ∂volume, x ∈ ball (0 : E) 1 → g x = 0) ∧
      ¬ g =ᵐ[volume] 0 ∧ ¬ IsFracLaplacianZeroOn s g (ball (0 : E) 1) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e : E := ‖v₀‖⁻¹ • v₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set c : E := (3 : ℝ) • e
  have hc_norm : ‖c‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), he, mul_one]
  let b : ContDiffBump c :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hg_Ls : MemWeightedLs s (b : E → ℝ) :=
    memWeightedLs_of_memLp hs₀ one_le_two
      (b.continuous.memLp_of_hasCompactSupport b.hasCompactSupport)
  have hg_V : ∀ᵐ x ∂volume, x ∈ ball (0 : E) 1 → (b : E → ℝ) x = 0 := .of_forall fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hdist : 1 ≤ dist x c := by
      rw [dist_eq_norm]
      have htri : ‖c‖ - ‖x‖ ≤ ‖x - c‖ := by
        have := norm_sub_norm_le c x
        rwa [norm_sub_rev] at this
      linarith
    exact b.zero_of_le_dist hdist
  have hg_nz : ¬ (b : E → ℝ) =ᵐ[volume] 0 := fun h ↦ by
    have hsub : ball c (1 / 2) ⊆ {x : E | (b : E → ℝ) x ≠ 0} := fun x hx ↦ by
      rw [mem_ofPred_eq, b.one_of_mem_closedBall (ball_subset_closedBall hx)]
      exact one_ne_zero
    exact (measure_ball_pos volume c (by norm_num : (0 : ℝ) < 1 / 2)).ne'
      (measure_mono_null hsub (ae_iff.mp h))
  refine ⟨b, hg_Ls, hg_V, hg_nz, fun hΔ ↦ hg_nz ?_⟩
  exact ae_eq_zero_of_memWeightedLs_of_isFracLaplacianZeroOn hs₀ hs₁ isOpen_ball
    ⟨0, mem_ball_self zero_lt_one⟩ hg_Ls hg_V hΔ

end UniqueContinuation

section RealHalfUCP

/-- One-dimensional half-Laplacian (`s = 1 / 2`) Unique Continuation Principle for bounded
functions in `L^∞(ℝ)`: if `I ⊆ ℝ` is a nonempty open set, `g ∈ L^∞(ℝ)` vanishes a.e. on `I`,
and `(-Δ)^{1/2} g = 0` in `𝒟'(I)`, then `g = 0` a.e. on `ℝ`. -/
theorem ae_eq_zero_of_bounded_of_isFracLaplacianZeroOn_real_half
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    {g : ℝ → ℝ} (hg_lp : MemLp g ⊤ volume)
    (hg_I : ∀ᵐ x ∂volume, x ∈ I → g x = 0)
    (hΔg : IsFracLaplacianZeroOn (1 / 2) g I) :
    g =ᵐ[volume] 0 :=
  ae_eq_zero_of_memLp_of_isFracLaplacianZeroOn (E := ℝ) (by norm_num) (by norm_num) le_top
    hI_open hI_ne hg_lp hg_I hΔg

end RealHalfUCP

end TauCeti.RealFracSobolev
