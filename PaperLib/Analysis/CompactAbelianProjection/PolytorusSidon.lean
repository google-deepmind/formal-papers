module

public import PaperLib.Analysis.BanachLocalTheory.BleiMixedNorm
public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
public import PaperLib.Analysis.CompactAbelianProjection.SidonMonomial

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities

/-!
# Hypercontractive Bohnenblust–Hille Polytorus Sidon Upper Bound

This module gives a self-contained proof under standard Lean axioms of the homogeneous
hypercontractive $\ell_{2m/(m+1)}$ Bohnenblust–Hille inequality and the upper bound on
`sidonConstant (torusSpectrum (torusAnalyticL1Ball m n))` for polytori `Fin n → Circle`:

$$\mathrm{Sid}\bigl(\Lambda_1(\le m, n)\bigr) \le
(32 e)^m \Bigl(\frac{n + m}{m}\Bigr)^{\frac{m - 1}{2}}.$$

## Main declarations

- `PontryaginDual.evalTorusPoly`, `PontryaginDual.evalTorusPoly_def`,
  `PontryaginDual.evalTorusPoly_circle`: evaluation on `Fin n → ℂ` and specialization to
  `Fin n → Circle` of a finite analytic polynomial with frequencies in `S : Finset (Fin n → ℤ)`.
- `PontryaginDual.norm_evalTorusPoly_le_of_ball`: polydisc maximum principle on `‖u j‖ ≤ 1` via the
  univariate Poisson kernel on `Circle`.
- `PontryaginDual.homogeneous_polytorus_bohnenblust_hille`: hypercontractive homogeneous
  $\ell_{2m/(m+1)}$ Bohnenblust–Hille inequality with constant `16 ^ m`.
- `PontryaginDual.sidonConstant_torusAnalyticL1Ball_le`: hypercontractive Sidon upper bound on
  `torusAnalyticL1Ball m n` with explicit constant `(32 * Real.exp 1) ^ m`.

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace PontryaginDual

open PaperLib.PontryaginDual

/-! ### 1. Poisson Kernel and Polydisc Maximum Principle on `Fin n → ℂ` -/

private lemma integrable_of_cont_circle {E : Type*} [NormedAddCommGroup E] {f : Circle → E}
    (hf : Continuous f) : Integrable f (TauCeti.haarProb Circle) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe_circle : Continuous fun z : Circle ↦ (z : ℂ) :=
  continuous_subtypeVal.comp (continuous_id (X := Circle))

private lemma continuous_coe_zpow_circle (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k :=
    funext fun z ↦ (Circle.coe_zpow z k).symm
  rw [h]; exact continuous_coe_circle.comp (continuous_zpow k)

private def poissonKernel (u : ℂ) (z : Circle) : ℝ :=
  (1 - ‖u‖ ^ 2) / ‖(z : ℂ) - u‖ ^ 2

private lemma poissonKernel_nonneg {u : ℂ} (hu : ‖u‖ < 1) (z : Circle) :
    0 ≤ poissonKernel u z :=
  div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)

private lemma norm_sub_pos_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) (z : Circle) :
    0 < ‖(z : ℂ) - u‖ := by
  have h : 1 - ‖u‖ ≤ ‖(z : ℂ) - u‖ := by
    calc 1 - ‖u‖ = ‖(z : ℂ)‖ - ‖u‖ := by rw [Circle.norm_coe]
      _ ≤ ‖(z : ℂ) - u‖ := norm_sub_norm_le (z : ℂ) u
  linarith

private lemma continuous_poissonKernel {u : ℂ} (hu : ‖u‖ < 1) :
    Continuous (poissonKernel u) :=
  Continuous.div continuous_const ((continuous_coe_circle.sub continuous_const).norm.pow 2)
    fun z ↦ pow_ne_zero 2 (norm_sub_pos_of_norm_lt_one hu z).ne'

private lemma poissonKernel_hasSum {u : ℂ} (hu : ‖u‖ < 1) (z : Circle) :
    HasSum (fun n : ℕ ↦
      if n = 0 then (1 : ℂ)
      else u ^ n * (z : ℂ) ^ (-(n : ℤ)) + (star u) ^ n * (z : ℂ) ^ (n : ℤ))
      ((poissonKernel u z : ℝ) : ℂ) := by
  set w₁ : ℂ := u * (z : ℂ)⁻¹
  set w₂ : ℂ := star u * (z : ℂ)
  have hw₁_norm : ‖w₁‖ = ‖u‖ := by simp [w₁]
  have hw₂_norm : ‖w₂‖ = ‖u‖ := by simp [w₂]
  have hs_all := ((hasSum_geometric_of_norm_lt_one (hw₁_norm.symm ▸ hu)).add
    (hasSum_geometric_of_norm_lt_one (hw₂_norm.symm ▸ hu))).add (hasSum_ite_eq 0 (-1 : ℂ))
  have hval : (1 - w₁)⁻¹ + (1 - w₂)⁻¹ + (-1 : ℂ) = ((poissonKernel u z : ℝ) : ℂ) := by
    have hz_star_mul : star (z : ℂ) * (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
    have hz_mul_inv : (z : ℂ) * (z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero z)
    have h1w₁_ne : 1 - w₁ ≠ 0 := fun h0 ↦ by
      have hw1 : w₁ = 1 := (sub_eq_zero.mp h0).symm
      rw [hw1, norm_one] at hw₁_norm; linarith
    have h1w₂_ne : 1 - w₂ ≠ 0 := fun h0 ↦ by
      have hw2 : w₂ = 1 := (sub_eq_zero.mp h0).symm
      rw [hw2, norm_one] at hw₂_norm; linarith
    have hprod_den : (1 - w₁) * (1 - w₂) = ((‖(z : ℂ) - u‖ ^ 2 : ℝ) : ℂ) := by
      have hsub_star : 1 - w₂ = star ((z : ℂ) - u) * (z : ℂ) := by
        rw [star_sub, sub_mul, hz_star_mul]
      have hsub_z : 1 - w₁ = ((z : ℂ) - u) * (z : ℂ)⁻¹ := by
        rw [sub_mul, hz_mul_inv]
      rw [hsub_z, hsub_star]
      calc ((z : ℂ) - u) * (z : ℂ)⁻¹ * (star ((z : ℂ) - u) * (z : ℂ))
          = (star ((z : ℂ) - u) * ((z : ℂ) - u)) * ((z : ℂ)⁻¹ * (z : ℂ)) := by ring
        _ = ((‖(z : ℂ) - u‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow,
              inv_mul_cancel₀ (Circle.coe_ne_zero z), mul_one]
    have hnum_id : (1 - w₂) + (1 - w₁) - (1 - w₁) * (1 - w₂) = 1 - ((‖u‖ : ℂ) ^ 2) := by
      have hu_mul : star u * u = ((‖u‖ : ℂ) ^ 2) := by rw [Complex.star_def, Complex.conj_mul']
      calc (1 - w₂) + (1 - w₁) - (1 - w₁) * (1 - w₂) = 1 - w₁ * w₂ := by ring
        _ = 1 - (star u * u) * ((z : ℂ)⁻¹ * (z : ℂ)) := by dsimp [w₁, w₂]; ring
        _ = 1 - ((‖u‖ : ℂ) ^ 2) := by
            rw [hu_mul, inv_mul_cancel₀ (Circle.coe_ne_zero z), mul_one]
    rw [poissonKernel, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, ← hprod_den, ← hnum_id]
    field_simp [h1w₁_ne, h1w₂_ne]; ring
  rw [hval] at hs_all
  refine hs_all.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, w₁, w₂, mul_pow]
    rw [inv_pow, ← zpow_natCast (z : ℂ) (k + 1), ← zpow_neg]

private lemma integral_zpow_mul_poissonKernel {u : ℂ} (hu : ‖u‖ < 1) (d : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ d * ((poissonKernel u z : ℝ) : ℂ) ∂TauCeti.haarProb Circle =
      u ^ d := by
  let f : ℕ → Circle → ℂ := fun n z ↦ (z : ℂ) ^ d * if n = 0 then (1 : ℂ)
    else u ^ n * (z : ℂ) ^ (-(n : ℤ)) + (star u) ^ n * (z : ℂ) ^ (n : ℤ)
  have hsum_z : ∀ z : Circle,
      (z : ℂ) ^ d * ((poissonKernel u z : ℝ) : ℂ) = ∑' n : ℕ, f n z := fun z ↦
    ((poissonKernel_hasSum hu z).mul_left ((z : ℂ) ^ d)).tsum_eq.symm
  have hf_int : ∀ n : ℕ, Integrable (f n) (TauCeti.haarProb Circle) := fun n ↦
    integrable_of_cont_circle <| by
      by_cases hn : n = 0
      · subst hn; simp only [f, ↓reduceIte, mul_one]; exact continuous_coe_circle.pow d
      · simp only [f, hn, ↓reduceIte]
        exact (continuous_coe_circle.pow d).mul
          ((continuous_const.mul (continuous_coe_zpow_circle (-(n : ℤ)))).add
            (continuous_const.mul (continuous_coe_zpow_circle (n : ℤ))))
  have hf_norm : ∀ n : ℕ, ∫ z : Circle, ‖f n z‖ ∂TauCeti.haarProb Circle ≤ 2 * ‖u‖ ^ n :=
    fun n ↦ (integral_mono (hf_int n).norm (integrable_const (2 * ‖u‖ ^ n)) fun z ↦ by
      dsimp [f]; rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
      split_ifs with hn
      · subst hn; norm_num
      · calc ‖u ^ n * (z : ℂ) ^ (-(n : ℤ)) + (star u) ^ n * (z : ℂ) ^ (n : ℤ)‖
            ≤ ‖u ^ n * (z : ℂ) ^ (-(n : ℤ))‖ + ‖(star u) ^ n * (z : ℂ) ^ (n : ℤ)‖ :=
              norm_add_le _ _
          _ = 2 * ‖u‖ ^ n := by
              rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one, norm_pow,
                norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one, norm_pow, norm_star]
              ring).trans_eq (by simp)
  have htsum_eq : ∫ z : Circle, (z : ℂ) ^ d * ((poissonKernel u z : ℝ) : ℂ)
      ∂TauCeti.haarProb Circle = ∑' n : ℕ, ∫ z : Circle, f n z ∂TauCeti.haarProb Circle := by
    simp_rw [hsum_z]
    exact (integral_tsum_of_summable_integral_norm hf_int (Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hf_norm
      ((summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left 2))).symm
  have hterm : ∀ n : ℕ, ∫ z : Circle, f n z ∂TauCeti.haarProb Circle =
      if n = d then u ^ d else 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp only [f, ↓reduceIte, mul_one]
      have hz0 : (fun z : Circle ↦ (z : ℂ) ^ d) = fun z : Circle ↦ (z : ℂ) ^ (d : ℤ) :=
        funext fun z ↦ (zpow_natCast (z : ℂ) d).symm
      rw [hz0, Circle.integral_zpow_haarProb]
      by_cases hd0 : d = 0 <;> simp [eq_comm, hd0]
    · simp only [f, hn, ↓reduceIte]
      have hsplit : ∀ z : Circle,
          (z : ℂ) ^ d * (u ^ n * (z : ℂ) ^ (-(n : ℤ)) + (star u) ^ n * (z : ℂ) ^ (n : ℤ)) =
            u ^ n * (z : ℂ) ^ ((d : ℤ) - (n : ℤ)) +
              (star u) ^ n * (z : ℂ) ^ ((d : ℤ) + (n : ℤ)) := fun z ↦ by
        have h1 : (z : ℂ) ^ d * (z : ℂ) ^ (-(n : ℤ)) = (z : ℂ) ^ ((d : ℤ) - (n : ℤ)) := by
          rw [← zpow_natCast (z : ℂ) d, ← zpow_add₀ (Circle.coe_ne_zero z), sub_eq_add_neg]
        have h2 : (z : ℂ) ^ d * (z : ℂ) ^ (n : ℤ) = (z : ℂ) ^ ((d : ℤ) + (n : ℤ)) := by
          rw [← zpow_natCast (z : ℂ) d, ← zpow_add₀ (Circle.coe_ne_zero z)]
        calc (z : ℂ) ^ d * (u ^ n * (z : ℂ) ^ (-(n : ℤ)) + (star u) ^ n * (z : ℂ) ^ (n : ℤ))
            = u ^ n * ((z : ℂ) ^ d * (z : ℂ) ^ (-(n : ℤ))) +
                (star u) ^ n * ((z : ℂ) ^ d * (z : ℂ) ^ (n : ℤ)) := by ring
          _ = _ := by rw [h1, h2]
      simp_rw [hsplit]
      have hi1 : Integrable (fun z : Circle ↦ u ^ n * (z : ℂ) ^ ((d : ℤ) - (n : ℤ)))
          (TauCeti.haarProb Circle) := integrable_of_cont_circle
        (continuous_const.mul (continuous_coe_zpow_circle ((d : ℤ) - (n : ℤ))))
      have hi2 : Integrable (fun z : Circle ↦ (star u) ^ n * (z : ℂ) ^ ((d : ℤ) + (n : ℤ)))
          (TauCeti.haarProb Circle) := integrable_of_cont_circle
        (continuous_const.mul (continuous_coe_zpow_circle ((d : ℤ) + (n : ℤ))))
      have hdn_pos : (d : ℤ) + (n : ℤ) ≠ 0 := by omega
      have hsub0 : (d : ℤ) - (n : ℤ) = 0 ↔ n = d := by omega
      simp_rw [integral_add hi1 hi2, integral_const_mul, Circle.integral_zpow_haarProb, hdn_pos,
        hsub0]
      simp only [↓reduceIte, mul_zero, add_zero]
      split_ifs with h <;> simp [h]
  rw [htsum_eq, tsum_eq_single d (fun n hn ↦ by rw [hterm n, ite_eq_right hn]), hterm d,
    ite_eq_left rfl]

private lemma norm_sum_range_pow_le_of_norm_le_one (D : ℕ) (a : ℕ → ℂ) {M : ℝ}
    (hcircle : ∀ z : Circle, ‖∑ d ∈ Finset.range (D + 1), a d * (z : ℂ) ^ d‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖∑ d ∈ Finset.range (D + 1), a d * u ^ d‖ ≤ M := by
  rcases eq_or_lt_of_le hu with hu1 | hu_lt
  · exact hcircle ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
  · have hsum_int :
        (∑ d ∈ Finset.range (D + 1), a d * u ^ d) =
          ∫ z : Circle, (∑ d ∈ Finset.range (D + 1), a d * (z : ℂ) ^ d) *
            ((poissonKernel u z : ℝ) : ℂ) ∂TauCeti.haarProb Circle := by
      have hint : ∀ d ∈ Finset.range (D + 1),
          Integrable (fun z : Circle ↦ (a d * (z : ℂ) ^ d) * ((poissonKernel u z : ℝ) : ℂ))
            (TauCeti.haarProb Circle) := fun d _ ↦ integrable_of_cont_circle
        ((continuous_const.mul (continuous_coe_circle.pow d)).mul
          (Complex.continuous_ofReal.comp (continuous_poissonKernel hu_lt)))
      simp_rw [Finset.sum_mul]; rw [integral_finsetSum _ hint]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp_rw [mul_assoc, integral_const_mul, integral_zpow_mul_poissonKernel hu_lt d]
    have hint1 : ∫ z : Circle, poissonKernel u z ∂TauCeti.haarProb Circle = 1 := by
      have h0 := integral_zpow_mul_poissonKernel hu_lt 0
      simp only [pow_zero, one_mul] at h0
      have hcomm : Complex.ofRealCLM (∫ z : Circle, poissonKernel u z ∂TauCeti.haarProb Circle) =
          ∫ z : Circle, Complex.ofRealCLM (poissonKernel u z) ∂TauCeti.haarProb Circle :=
        (Complex.ofRealCLM.integral_comp_comm
          (integrable_of_cont_circle (continuous_poissonKernel hu_lt))).symm
      exact Complex.ofReal_inj.mp (hcomm.trans h0)
    rw [hsum_int]
    calc ‖∫ z : Circle, (∑ d ∈ Finset.range (D + 1), a d * (z : ℂ) ^ d) *
            ((poissonKernel u z : ℝ) : ℂ) ∂TauCeti.haarProb Circle‖
        ≤ ∫ z : Circle, ‖(∑ d ∈ Finset.range (D + 1), a d * (z : ℂ) ^ d) *
            ((poissonKernel u z : ℝ) : ℂ)‖ ∂TauCeti.haarProb Circle :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Circle, M * poissonKernel u z ∂TauCeti.haarProb Circle := by
          refine integral_mono (integrable_of_cont_circle (((continuous_finsetSum _ fun d _ ↦
            continuous_const.mul (continuous_coe_circle.pow d)).mul
            (Complex.continuous_ofReal.comp (continuous_poissonKernel hu_lt))).norm))
            ((integrable_of_cont_circle (continuous_poissonKernel hu_lt)).const_mul M) fun z ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernel_nonneg hu_lt z)]
          exact mul_le_mul_of_nonneg_right (hcircle z) (poissonKernel_nonneg hu_lt z)
      _ = M := by rw [integral_const_mul, hint1, mul_one]

/-- Evaluation on `Fin n → ℂ` of an analytic trigonometric polynomial with frequency support
`S : Finset (Fin n → ℤ)` (using `(α j).toNat` powers). -/
def evalTorusPoly {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (u : Fin n → ℂ) : ℂ :=
  ∑ α ∈ S, c α * ∏ j : Fin n, u j ^ (α j).toNat

/-- Definitional formula for `PontryaginDual.evalTorusPoly`. -/
theorem evalTorusPoly_def {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (u : Fin n → ℂ) :
    evalTorusPoly S c u = ∑ α ∈ S, c α * ∏ j : Fin n, u j ^ (α j).toNat :=
  rfl

/-- Specialization of `PontryaginDual.evalTorusPoly` on `Fin n → Circle` when all frequencies
in `S` have nonnegative coordinates. -/
theorem evalTorusPoly_circle {n : ℕ} (S : Finset (Fin n → ℤ))
    (hS : ∀ α ∈ S, ∀ j : Fin n, 0 ≤ α j) (c : (Fin n → ℤ) → ℂ) (z : Fin n → Circle) :
    evalTorusPoly S c (fun j ↦ (z j : ℂ)) =
      ∑ α ∈ S, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j) := by
  rw [evalTorusPoly_def]
  refine Finset.sum_congr rfl fun α hα ↦ congrArg (c α * ·)
    (Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_natCast, Int.toNat_of_nonneg (hS α hα j)])

/-- **Polydisc maximum principle** for analytic trigonometric polynomials on `Fin n → ℂ`:
if `evalTorusPoly S c` is bounded by `M` on the polytorus `Fin n → Circle`, it is bounded by `M`
on the entire closed polydisc `{u | ∀ j, ‖u j‖ ≤ 1}`. -/
theorem norm_evalTorusPoly_le_of_ball {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    {M : ℝ}
    (htorus : ∀ z : Fin n → Circle, ‖evalTorusPoly S c (fun j ↦ (z j : ℂ))‖ ≤ M)
    {u : Fin n → ℂ} (hu : ∀ j : Fin n, ‖u j‖ ≤ 1) :
    ‖evalTorusPoly S c u‖ ≤ M := by
  have hind : ∀ r : ℕ, r ≤ n → ∀ v : Fin n → ℂ,
      (∀ j : Fin n, r ≤ (j : ℕ) → ‖v j‖ = 1) → (∀ j : Fin n, ‖v j‖ ≤ 1) →
      ‖evalTorusPoly S c v‖ ≤ M := by
    intro r
    induction r with
    | zero =>
      intro _ v hv_eq _
      let z : Fin n → Circle :=
        fun j ↦ ⟨v j, mem_sphere_zero_iff_norm.mpr (hv_eq j (Nat.zero_le _))⟩
      simpa [z] using htorus z
    | succ r ihr =>
      intro hrn v hv_eq hv_le
      let i₀ : Fin n := ⟨r, hrn⟩
      let D : ℕ := S.sup fun α ↦ (α i₀).toNat
      let a : ℕ → ℂ := fun d ↦
        ∑ α ∈ S with (α i₀).toNat = d, c α * ∏ j ∈ Finset.univ.erase i₀, v j ^ (α j).toNat
      have heval_eq : ∀ w : ℂ, evalTorusPoly S c (Function.update v i₀ w) =
          ∑ d ∈ Finset.range (D + 1), a d * w ^ d := fun w ↦ by
        rw [evalTorusPoly_def, ← Finset.sum_fiberwise_of_maps_to
          (g := fun α ↦ (α i₀).toNat) (t := Finset.range (D + 1))
          (fun α hα ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_sup (f := fun α ↦ (α i₀).toNat) hα)))]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp [a]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hprod : ∏ j : Fin n, Function.update v i₀ w j ^ (α j).toNat =
            w ^ d * ∏ j ∈ Finset.univ.erase i₀, v j ^ (α j).toNat := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
            (Finset.mem_filter.mp hα).2]
          congr 1
          exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hprod]; ring
      have hcircle : ∀ z : Circle, ‖∑ d ∈ Finset.range (D + 1), a d * (z : ℂ) ^ d‖ ≤ M := fun z ↦ by
        rw [← heval_eq (z : ℂ)]
        refine ihr (Nat.le_of_lt hrn) (Function.update v i₀ (z : ℂ)) (fun j hj ↦ ?_) (fun j ↦ ?_)
        · by_cases hji : j = i₀
          · subst hji; simp [Circle.norm_coe]
          · rw [Function.update_of_ne hji]
            exact hv_eq j (by have : (j : ℕ) ≠ r := fun heq ↦ hji (Fin.ext heq); omega)
        · by_cases hji : j = i₀
          · subst hji; simp [Circle.norm_coe]
          · rw [Function.update_of_ne hji]; exact hv_le j
      have hbd := norm_sum_range_pow_le_of_norm_le_one D a hcircle (hv_le i₀)
      rw [← heval_eq (v i₀)] at hbd
      rwa [Function.update_eq_self] at hbd
  exact hind n le_rfl u (fun j hj ↦ absurd hj (Nat.not_le_of_gt j.isLt)) hu

private lemma sum_toNat_eq_of_mem_sphere {m n : ℕ} {α : Fin n → ℤ}
    (hα : α ∈ torusAnalyticL1Sphere m n) : ∑ j : Fin n, (α j).toNat = m := by
  have hαS := mem_torusAnalyticL1Sphere.mp hα
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← hαS.2]
  exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hαS.1 j)

private lemma torusAnalyticL1Ball_eq_biUnion (m n : ℕ) :
    torusAnalyticL1Ball m n =
      (Finset.range (m + 1)).biUnion fun r ↦ torusAnalyticL1Sphere r n := by
  ext α
  simp only [mem_torusAnalyticL1Ball_iff_natAbs, Finset.mem_biUnion, Finset.mem_range,
    mem_torusAnalyticL1Sphere_iff_natAbs]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨_, Nat.lt_succ_of_le hs, hp, rfl⟩,
    fun ⟨_, hr, hp, hs⟩ ↦ ⟨hp, hs.trans_le (Nat.lt_succ_iff.mp hr)⟩⟩

private lemma disjoint_torusAnalyticL1Sphere (m n : ℕ) :
    ∀ r₁ ∈ Finset.range (m + 1), ∀ r₂ ∈ Finset.range (m + 1), r₁ ≠ r₂ →
      Disjoint (torusAnalyticL1Sphere r₁ n) (torusAnalyticL1Sphere r₂ n) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_torusAnalyticL1Sphere_iff_natAbs.mp h₁).2.symm.trans
      (mem_torusAnalyticL1Sphere_iff_natAbs.mp h₂).2)

private lemma evalTorusPoly_smul_circle {m n : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : S ⊆ torusAnalyticL1Sphere m n) (c : (Fin n → ℤ) → ℂ) (w : Circle)
    (u : Fin n → ℂ) :
    evalTorusPoly S c (fun j ↦ (w : ℂ) * u j) = (w : ℂ) ^ m * evalTorusPoly S c u := by
  rw [evalTorusPoly_def, evalTorusPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hprod : ∏ j : Fin n, ((w : ℂ) * u j) ^ (α j).toNat =
      (w : ℂ) ^ m * ∏ j : Fin n, u j ^ (α j).toNat := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      sum_toNat_eq_of_mem_sphere (hS hα)]
  rw [hprod]; ring

private lemma homogeneous_proj_bound {m n k : ℕ} (hk : k ≤ m) (c : (Fin n → ℤ) → ℂ) {M : ℝ}
    (hM : ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (z j : ℂ))‖ ≤ M) :
    ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (z j : ℂ))‖ ≤ M := by
  intro z
  have hexp : ∀ w : Circle,
      evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ)) =
        ∑ r ∈ Finset.range (m + 1), (w : ℂ) ^ r *
          evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) := fun w ↦ by
    rw [evalTorusPoly_def, torusAnalyticL1Ball_eq_biUnion,
      Finset.sum_biUnion (disjoint_torusAnalyticL1Sphere m n)]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← evalTorusPoly_def, ← evalTorusPoly_smul_circle (Finset.Subset.refl _)]
  have hint_id :
      evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (z j : ℂ)) =
        ∫ w : Circle, (w : ℂ) ^ (-(k : ℤ)) *
          evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ))
            ∂TauCeti.haarProb Circle := by
    have hrew : (∫ w : Circle, (w : ℂ) ^ (-(k : ℤ)) *
          evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ))
            ∂TauCeti.haarProb Circle) =
        ∫ w : Circle, ∑ r ∈ Finset.range (m + 1), (w : ℂ) ^ (-(k : ℤ)) * ((w : ℂ) ^ r *
          evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)))
            ∂TauCeti.haarProb Circle :=
      integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only; rw [hexp w, Finset.mul_sum])
    have hint_sum :
        (∫ w : Circle, ∑ r ∈ Finset.range (m + 1), (w : ℂ) ^ (-(k : ℤ)) * ((w : ℂ) ^ r *
            evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)))
              ∂TauCeti.haarProb Circle) =
          ∑ r ∈ Finset.range (m + 1), ∫ w : Circle, (w : ℂ) ^ (-(k : ℤ)) * ((w : ℂ) ^ r *
            evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)))
              ∂TauCeti.haarProb Circle :=
      integral_finsetSum _ fun r _ ↦ integrable_of_cont_circle
        ((continuous_coe_zpow_circle (-(k : ℤ))).mul
          ((continuous_coe_circle.pow r).mul continuous_const))
    rw [hrew, hint_sum]
    have hterm : ∀ r ∈ Finset.range (m + 1),
        (∫ w : Circle, (w : ℂ) ^ (-(k : ℤ)) * ((w : ℂ) ^ r *
            evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)))
            ∂TauCeti.haarProb Circle) =
          if r = k then evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (z j : ℂ))
          else 0 := fun r _ ↦ by
      have hre : ∀ w : Circle,
          (w : ℂ) ^ (-(k : ℤ)) * ((w : ℂ) ^ r *
            evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ))) =
          evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) *
            (w : ℂ) ^ ((r : ℤ) - (k : ℤ)) := fun w ↦ by
        rw [← zpow_natCast (w : ℂ) r]
        have hmul : (w : ℂ) ^ (-(k : ℤ)) * (w : ℂ) ^ (r : ℤ) = (w : ℂ) ^ ((r : ℤ) - (k : ℤ)) := by
          rw [← zpow_add₀ (Circle.coe_ne_zero w), add_comm, sub_eq_add_neg]
        calc _ = evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) *
                ((w : ℂ) ^ (-(k : ℤ)) * (w : ℂ) ^ (r : ℤ)) := by ring
          _ = _ := by rw [hmul]
      simp_rw [hre, integral_const_mul, Circle.integral_zpow_haarProb,
        show (r : ℤ) - (k : ℤ) = 0 ↔ r = k by omega]
      split_ifs with hrk
      · subst hrk; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) k]
    simp [Nat.lt_succ_of_le hk]
  rw [hint_id]
  have hint_norm :
      Integrable (fun w : Circle ↦ ‖(w : ℂ) ^ (-(k : ℤ)) *
        evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ))‖)
        (TauCeti.haarProb Circle) := by
    refine integrable_of_cont_circle ?_
    have hcont : Continuous fun w : Circle ↦
        evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ ((w * z j : Circle) : ℂ)) :=
      continuous_finsetSum _ fun _ _ ↦ continuous_const.mul
        (continuous_finsetProd _ fun _ _ ↦
          (continuous_coe_circle.comp (continuous_id.mul continuous_const)).pow _)
    have hcont' : Continuous fun w : Circle ↦
        evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ)) := by
      simpa only [Circle.coe_mul] using hcont
    exact ((continuous_coe_zpow_circle (-(k : ℤ))).mul hcont').norm
  calc ‖∫ w : Circle, (w : ℂ) ^ (-(k : ℤ)) *
          evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ))
            ∂TauCeti.haarProb Circle‖
      ≤ ∫ w : Circle, ‖(w : ℂ) ^ (-(k : ℤ)) *
          evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (w : ℂ) * (z j : ℂ))‖
            ∂TauCeti.haarProb Circle := norm_integral_le_integral_norm _
    _ ≤ ∫ _w : Circle, M ∂TauCeti.haarProb Circle :=
        integral_mono hint_norm (integrable_const M) fun w ↦ by
          rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
          simpa only [← Circle.coe_mul] using hM (fun j ↦ w * z j)
    _ = M := by simp

/-! ### 2. Blei Mixed-Norm Interpolation, Cauchy Slice, and Hypercontractive Upper Bound -/

private lemma geom3_le_arith3 {wa wb we z₀ z₁ z₂ : ℝ}
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwe : 0 ≤ we) (hw : wa + wb + we = 1)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    z₀ ^ wa * z₁ ^ wb * z₂ ^ we ≤ wa * z₀ + wb * z₁ + we * z₂ := by
  let w : Fin 3 → ℝ := ![wa, wb, we]
  let z : Fin 3 → ℝ := ![z₀, z₁, z₂]
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ w z
    (fun i _ ↦ by fin_cases i <;> simp [w, hwa, hwb, hwe])
    (by rw [Fin.sum_univ_three]; exact hw)
    (fun i _ ↦ by fin_cases i <;> simp [z, hz₀, hz₁, hz₂])
  rwa [Fin.prod_univ_three, Fin.sum_univ_three] at h

private lemma blei_two_group_sum_core {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x : ι₁ → ι₂ → ℝ) (hx : ∀ a b, 0 ≤ x a b)
    (R : ι₁ → ℝ) (C : ι₂ → ℝ) (hR_nn : ∀ a, 0 ≤ R a) (hC_nn : ∀ b, 0 ≤ C b)
    (hR_sq : ∀ a, R a ^ 2 = ∑ b : ι₂, x a b ^ 2)
    (hC_sq : ∀ b, C b ^ 2 = ∑ a : ι₁, x a b ^ 2)
    {p₁ p₂ p wa wb we A_sum B_sum : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : 0 < p)
    (hwa : 0 < wa) (hwb : 0 < wb) (hwe : 0 < we) (hw_sum : wa + wb + we = 1)
    (hx_exp : 2 * wa + 2 * wb = p)
    (hR_exp : (2 - p₁) * wa = p₁ * we) (hC_exp : (2 - p₂) * wb = p₂ * we)
    (hA_def : A_sum = ∑ a : ι₁, R a ^ p₁) (hB_def : B_sum = ∑ b : ι₂, C b ^ p₂)
    (hA_pos : 0 < A_sum) (hB_pos : 0 < B_sum) :
    ∑ a : ι₁, ∑ b : ι₂, x a b ^ p ≤
      A_sum ^ wa * B_sum ^ wb * (A_sum * B_sum) ^ we := by
  let f : ι₁ → ι₂ → ℝ := fun a b ↦ if R a = 0 then 0 else x a b ^ 2 / R a ^ (2 - p₁)
  let g : ι₁ → ι₂ → ℝ := fun a b ↦ if C b = 0 then 0 else x a b ^ 2 / C b ^ (2 - p₂)
  let h : ι₁ → ι₂ → ℝ := fun a b ↦ R a ^ p₁ * C b ^ p₂
  have hf_sum : ∑ a : ι₁, ∑ b : ι₂, f a b = A_sum := by
    rw [hA_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hRa : R a = 0
    · simp [f, hRa, hp₁.ne']
    · simp only [f, hRa, ↓reduceIte, ← Finset.sum_div, ← hR_sq a]
      rw [← Real.rpow_natCast (R a) 2, ← Real.rpow_sub (lt_of_le_of_ne (hR_nn a) (Ne.symm hRa))]
      congr 1; ring
  have hg_sum : ∑ a : ι₁, ∑ b : ι₂, g a b = B_sum := by
    rw [Finset.sum_comm, hB_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hCb : C b = 0
    · simp [g, hCb, hp₂.ne']
    · simp only [g, hCb, ↓reduceIte, ← Finset.sum_div, ← hC_sq b]
      rw [← Real.rpow_natCast (C b) 2, ← Real.rpow_sub (lt_of_le_of_ne (hC_nn b) (Ne.symm hCb))]
      congr 1; ring
  have hh_sum : ∑ a : ι₁, ∑ b : ι₂, h a b = A_sum * B_sum := by
    rw [hA_def, hB_def, Finset.sum_mul_sum]
  have hpt : ∀ a b, x a b ^ p ≤
      (A_sum ^ wa * B_sum ^ wb * (A_sum * B_sum) ^ we) *
        (wa * (f a b / A_sum) + wb * (g a b / B_sum) + we * (h a b / (A_sum * B_sum))) := by
    intro a b
    have hf_nn : 0 ≤ f a b := by
      dsimp [f]; split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hR_nn a) _)
    have hg_nn : 0 ≤ g a b := by
      dsimp [g]; split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hC_nn b) _)
    have hh_nn : 0 ≤ h a b :=
      mul_nonneg (Real.rpow_nonneg (hR_nn a) _) (Real.rpow_nonneg (hC_nn b) _)
    by_cases hxab : x a b = 0
    · rw [hxab, Real.zero_rpow hp.ne']; positivity
    · have hx_pos : 0 < x a b := lt_of_le_of_ne (hx a b) (Ne.symm hxab)
      have hRa_pos : 0 < R a := by
        have hpos2 : 0 < R a ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hx_pos) (by
          rw [hR_sq]
          exact Finset.single_le_sum (fun b' _ ↦ sq_nonneg (x a b')) (Finset.mem_univ b))
        exact lt_of_le_of_ne (hR_nn a) fun h0 ↦ by rw [← h0] at hpos2; norm_num at hpos2
      have hCb_pos : 0 < C b := by
        have hpos2 : 0 < C b ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hx_pos) (by
          rw [hC_sq]
          exact Finset.single_le_sum (fun a' _ ↦ sq_nonneg (x a' b)) (Finset.mem_univ a))
        exact lt_of_le_of_ne (hC_nn b) fun h0 ↦ by rw [← h0] at hpos2; norm_num at hpos2
      have ham := geom3_le_arith3 hwa.le hwb.le hwe.le hw_sum
        (div_nonneg hf_nn hA_pos.le) (div_nonneg hg_nn hB_pos.le)
        (div_nonneg hh_nn (mul_pos hA_pos hB_pos).le)
      have hprod_id : f a b ^ wa * g a b ^ wb * h a b ^ we = x a b ^ p := by
        have hf_eq : f a b = x a b ^ 2 / R a ^ (2 - p₁) := by
          dsimp [f]; split_ifs with h0
          · exact absurd h0 hRa_pos.ne'
          · rfl
        have hg_eq : g a b = x a b ^ 2 / C b ^ (2 - p₂) := by
          dsimp [g]; split_ifs with h0
          · exact absurd h0 hCb_pos.ne'
          · rfl
        rw [hf_eq, hg_eq]; dsimp [h]
        rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hRa_pos.le _),
          Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hCb_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hRa_pos.le _) (Real.rpow_nonneg hCb_pos.le _),
          ← Real.rpow_natCast (x a b) 2, Nat.cast_ofNat, ← Real.rpow_mul hx_pos.le,
          ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hRa_pos.le, ← Real.rpow_mul hCb_pos.le,
          ← Real.rpow_mul hRa_pos.le, ← Real.rpow_mul hCb_pos.le, hR_exp, hC_exp]
        have hR_ne : R a ^ (p₁ * we) ≠ 0 := by positivity
        have hC_ne : C b ^ (p₂ * we) ≠ 0 := by positivity
        calc x a b ^ (2 * wa) / R a ^ (p₁ * we) * (x a b ^ (2 * wb) / C b ^ (p₂ * we)) *
              (R a ^ (p₁ * we) * C b ^ (p₂ * we))
            = x a b ^ (2 * wa) * x a b ^ (2 * wb) := by field_simp [hR_ne, hC_ne]
          _ = x a b ^ (2 * wa + 2 * wb) := (Real.rpow_add hx_pos _ _).symm
          _ = x a b ^ p := by rw [hx_exp]
      have hlhs : (f a b / A_sum) ^ wa * (g a b / B_sum) ^ wb * (h a b / (A_sum * B_sum)) ^ we =
          x a b ^ p / (A_sum ^ wa * B_sum ^ wb * (A_sum * B_sum) ^ we) := by
        rw [Real.div_rpow hf_nn hA_pos.le, Real.div_rpow hg_nn hB_pos.le,
          Real.div_rpow hh_nn (mul_pos hA_pos hB_pos).le, ← hprod_id]; ring
      rwa [hlhs, div_le_iff₀ (by positivity), mul_comm] at ham
  have hsum_rhs : (∑ a : ι₁, ∑ b : ι₂,
      (wa * (f a b / A_sum) + wb * (g a b / B_sum) + we * (h a b / (A_sum * B_sum)))) = 1 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hf_sum, hg_sum, hh_sum, div_self hA_pos.ne', div_self hB_pos.ne',
      div_self (mul_pos hA_pos hB_pos).ne']
    linarith
  calc ∑ a : ι₁, ∑ b : ι₂, x a b ^ p
      ≤ ∑ a : ι₁, ∑ b : ι₂, (A_sum ^ wa * B_sum ^ wb * (A_sum * B_sum) ^ we) *
          (wa * (f a b / A_sum) + wb * (g a b / B_sum) + we * (h a b / (A_sum * B_sum))) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
    _ = A_sum ^ wa * B_sum ^ wb * (A_sum * B_sum) ^ we := by
        simp_rw [← Finset.mul_sum, hsum_rhs, mul_one]

private lemma blei_two_group_rpow_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x : ι₁ → ι₂ → ℝ) (hx : ∀ a b, 0 ≤ x a b) :
    (∑ a : ι₁, ∑ b : ι₂, x a b ^ TauCeti.bhExponent (k + l)) ^
        (1 / TauCeti.bhExponent (k + l)) ≤
      ((∑ a : ι₁, (∑ b : ι₂, x a b ^ 2) ^ (TauCeti.bhExponent k / 2)) ^
          (1 / TauCeti.bhExponent k)) ^ ((k : ℝ) / ((k + l : ℕ) : ℝ)) *
        ((∑ b : ι₂, (∑ a : ι₁, x a b ^ 2) ^ (TauCeti.bhExponent l / 2)) ^
          (1 / TauCeti.bhExponent l)) ^ ((l : ℝ) / ((k + l : ℕ) : ℝ)) := by
  set m : ℕ := k + l
  have hm : 1 ≤ m := by omega
  set p₁ : ℝ := TauCeti.bhExponent k
  set p₂ : ℝ := TauCeti.bhExponent l
  set p : ℝ := TauCeti.bhExponent m
  have hp₁_pos : 0 < p₁ := TauCeti.bhExponent_pos hk
  have hp₂_pos : 0 < p₂ := TauCeti.bhExponent_pos hl
  have hp_pos : 0 < p := TauCeti.bhExponent_pos hm
  let R : ι₁ → ℝ := fun a ↦ Real.sqrt (∑ b : ι₂, x a b ^ 2)
  let C : ι₂ → ℝ := fun b ↦ Real.sqrt (∑ a : ι₁, x a b ^ 2)
  have hR_nn : ∀ a, 0 ≤ R a := fun a ↦ Real.sqrt_nonneg _
  have hC_nn : ∀ b, 0 ≤ C b := fun b ↦ Real.sqrt_nonneg _
  have hR_sq : ∀ a, R a ^ 2 = ∑ b : ι₂, x a b ^ 2 := fun a ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hC_sq : ∀ b, C b ^ 2 = ∑ a : ι₁, x a b ^ 2 := fun b ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  set A_sum : ℝ := ∑ a : ι₁, R a ^ p₁
  set B_sum : ℝ := ∑ b : ι₂, C b ^ p₂
  have hA_sum_nn : 0 ≤ A_sum := Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hR_nn a) p₁
  have hB_sum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun b _ ↦ Real.rpow_nonneg (hC_nn b) p₂
  have hrow_eq : (∑ a : ι₁, (∑ b : ι₂, x a b ^ 2) ^ (p₁ / 2)) = A_sum :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [← hR_sq a, ← Real.rpow_natCast (R a) 2, ← Real.rpow_mul (hR_nn a)]
      congr 1; ring
  have hcol_eq : (∑ b : ι₂, (∑ a : ι₁, x a b ^ 2) ^ (p₂ / 2)) = B_sum :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [← hC_sq b, ← Real.rpow_natCast (C b) 2, ← Real.rpow_mul (hC_nn b)]
      congr 1; ring
  change (∑ a : ι₁, ∑ b : ι₂, x a b ^ p) ^ (1 / p) ≤
    ((∑ a : ι₁, (∑ b : ι₂, x a b ^ 2) ^ (p₁ / 2)) ^ (1 / p₁)) ^ ((k : ℝ) / (m : ℝ)) *
      ((∑ b : ι₂, (∑ a : ι₁, x a b ^ 2) ^ (p₂ / 2)) ^ (1 / p₂)) ^ ((l : ℝ) / (m : ℝ))
  rw [hrow_eq, hcol_eq]
  have hzero_case : (∀ a b, x a b = 0) →
      (∑ a : ι₁, ∑ b : ι₂, x a b ^ p) ^ (1 / p) ≤
        (A_sum ^ (1 / p₁)) ^ ((k : ℝ) / (m : ℝ)) * (B_sum ^ (1 / p₂)) ^ ((l : ℝ) / (m : ℝ)) := by
    intro hx0
    have hlhs0 : (∑ a : ι₁, ∑ b : ι₂, x a b ^ p) ^ (1 / p) = 0 := by
      simp only [hx0, Real.zero_rpow hp_pos.ne', Finset.sum_const_zero,
        Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    rw [hlhs0]
    exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hA_sum_nn _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg hB_sum_nn _) _)
  rcases eq_or_lt_of_le hA_sum_nn with hA0 | hA_pos
  · exact hzero_case fun a b ↦ by
      have hRa0 : R a ^ p₁ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ Real.rpow_nonneg (hR_nn a') p₁).mp
          hA0.symm a (Finset.mem_univ a)
      have hsq : x a b ^ 2 ≤ R a ^ 2 := by
        rw [hR_sq]
        exact Finset.single_le_sum (fun b' _ ↦ sq_nonneg (x a b')) (Finset.mem_univ b)
      rw [(Real.rpow_eq_zero (hR_nn a) hp₁_pos.ne').mp hRa0, zero_pow two_ne_zero] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  rcases eq_or_lt_of_le hB_sum_nn with hB0 | hB_pos
  · exact hzero_case fun a b ↦ by
      have hCb0 : C b ^ p₂ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ Real.rpow_nonneg (hC_nn b') p₂).mp
          hB0.symm b (Finset.mem_univ b)
      have hsq : x a b ^ 2 ≤ C b ^ 2 := by
        rw [hC_sq]
        exact Finset.single_le_sum (fun a' _ ↦ sq_nonneg (x a' b)) (Finset.mem_univ a)
      rw [(Real.rpow_eq_zero (hC_nn b) hp₂_pos.ne').mp hCb0, zero_pow two_ne_zero] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  set wa : ℝ := (k : ℝ) / ((m : ℝ) + 1)
  set wb : ℝ := (l : ℝ) / ((m : ℝ) + 1)
  set we : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
  have hm_cast : (m : ℝ) = (k : ℝ) + (l : ℝ) := by dsimp [m]; push_cast; ring
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsum_le := blei_two_group_sum_core x hx R C hR_nn hC_nn hR_sq hC_sq
    hp₁_pos hp₂_pos hp_pos (div_pos hk0 hm0) (div_pos hl0 hm0) (one_div_pos.mpr hm0)
    (by field_simp [hm0.ne']; linarith)
    (by dsimp [p]; rw [TauCeti.bhExponent_def, hm_cast]; ring)
    (by dsimp [p₁]; rw [TauCeti.bhExponent_def]; field_simp; ring)
    (by dsimp [p₂]; rw [TauCeti.bhExponent_def]; field_simp; ring)
    rfl rfl hA_pos hB_pos
  have hpow_le := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hx _ _) p)
    hsum_le (one_div_nonneg.2 hp_pos.le)
  refine hpow_le.trans_eq ?_
  rw [Real.mul_rpow hA_sum_nn hB_sum_nn,
    show A_sum ^ wa * B_sum ^ wb * (A_sum ^ we * B_sum ^ we) =
      A_sum ^ (wa + we) * B_sum ^ (wb + we) by
        rw [Real.rpow_add hA_pos, Real.rpow_add hB_pos]; ring,
    Real.mul_rpow (Real.rpow_nonneg hA_sum_nn _) (Real.rpow_nonneg hB_sum_nn _),
    ← Real.rpow_mul hA_sum_nn, ← Real.rpow_mul hB_sum_nn,
    ← Real.rpow_mul hA_sum_nn, ← Real.rpow_mul hB_sum_nn]
  congr 1
  · congr 1; dsimp [wa, we, p, p₁]; rw [TauCeti.bhExponent_def, TauCeti.bhExponent_def]
    field_simp
  · congr 1; dsimp [wb, we, p, p₂]; rw [TauCeti.bhExponent_def, TauCeti.bhExponent_def]
    field_simp

private lemma exists_add_eq_of_mem_torusAnalyticL1Sphere {n k l : ℕ}
    {α : Fin n → ℤ} (hα : α ∈ torusAnalyticL1Sphere (k + l) n) :
    ∃ β ∈ torusAnalyticL1Sphere k n, ∃ γ ∈ torusAnalyticL1Sphere l n, β + γ = α := by
  induction n generalizing k l with
  | zero =>
    rw [mem_torusAnalyticL1Sphere, Fin.sum_univ_zero] at hα
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk; subst hl
    exact ⟨0, by simp, 0, by simp, funext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    rw [mem_torusAnalyticL1Sphere, Fin.sum_univ_succ] at hα
    set a₀ : ℕ := (α 0).toNat
    have ha₀ : (a₀ : ℤ) = α 0 := Int.toNat_of_nonneg (hα.1 0)
    let k₀ : ℕ := min k a₀
    let l₀ : ℕ := a₀ - k₀
    have hk₀_le : k₀ ≤ k := min_le_left k a₀
    have ha₀_eq : k₀ + l₀ = a₀ := Nat.add_sub_cancel' (min_le_right k a₀)
    have htail_nn : 0 ≤ ∑ i : Fin n, α i.succ := Finset.sum_nonneg fun i _ ↦ hα.1 i.succ
    have hl₀_le : l₀ ≤ l := by dsimp [l₀, k₀]; omega
    have htail : Fin.tail α ∈ torusAnalyticL1Sphere ((k - k₀) + (l - l₀)) n := by
      rw [mem_torusAnalyticL1Sphere]
      refine ⟨fun i ↦ hα.1 i.succ, ?_⟩
      change ∑ i : Fin n, α i.succ = _; omega
    obtain ⟨β', hβ', γ', hγ', hsum'⟩ := ih htail
    refine ⟨Fin.cons (k₀ : ℤ) β', ?_, Fin.cons (l₀ : ℤ) γ', ?_, ?_⟩
    · rw [mem_torusAnalyticL1Sphere, Fin.sum_univ_succ]
      rw [mem_torusAnalyticL1Sphere] at hβ'
      refine ⟨fun j ↦ by cases j using Fin.cases with | zero => simp | succ i => exact hβ'.1 i, ?_⟩
      simp only [Fin.cons_zero, Fin.cons_succ, hβ'.2]
      exact_mod_cast Nat.add_sub_cancel' hk₀_le
    · rw [mem_torusAnalyticL1Sphere, Fin.sum_univ_succ]
      rw [mem_torusAnalyticL1Sphere] at hγ'
      refine ⟨fun j ↦ by cases j using Fin.cases with | zero => simp | succ i => exact hγ'.1 i, ?_⟩
      simp only [Fin.cons_zero, Fin.cons_succ, hγ'.2]
      exact_mod_cast Nat.add_sub_cancel' hl₀_le
    · ext j
      cases j using Fin.cases with
      | zero => simp only [Pi.add_apply, Fin.cons_zero, ← ha₀]; exact_mod_cast ha₀_eq
      | succ i => simpa only [Pi.add_apply, Fin.cons_succ, Fin.tail] using congrFun hsum' i

private lemma cauchy_slice_identity {k l n : ℕ} (c : (Fin n → ℤ) → ℂ) (z w : Fin n → ℂ) :
    (∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) *
        evalTorusPoly (torusAnalyticL1Sphere (k + l) n) c (fun j ↦ (t : ℂ) * z j + w j)
          ∂TauCeti.haarProb Circle) =
      ∑ β ∈ torusAnalyticL1Sphere k n, ∑ γ ∈ torusAnalyticL1Sphere l n,
        ((∏ j : Fin n, Nat.choose ((β j + γ j).toNat) (β j).toNat : ℕ) : ℂ) * c (β + γ) *
          (∏ j : Fin n, z j ^ (β j).toNat) * (∏ j : Fin n, w j ^ (γ j).toNat) := by
  let Sα := torusAnalyticL1Sphere (k + l) n
  let piR := fun α : Fin n → ℤ ↦ Fintype.piFinset fun j : Fin n ↦ Finset.range ((α j).toNat + 1)
  have hexpand : ∀ t : Circle,
      (t : ℂ) ^ (-(k : ℤ)) * evalTorusPoly Sα c (fun j ↦ (t : ℂ) * z j + w j) =
        ∑ α ∈ Sα, ∑ b ∈ piR α,
          (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
            (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
            (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) := fun t ↦ by
    simp only [evalTorusPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hterm_prod : ∏ j : Fin n, ((t : ℂ) * z j + w j) ^ (α j).toNat =
        ∏ j : Fin n, ∑ r ∈ Finset.range ((α j).toNat + 1),
          ((Nat.choose (α j).toNat r : ℕ) : ℂ) * (((t : ℂ) * z j) ^ r * w j ^ ((α j).toNat - r)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [add_pow]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hterm_prod, Finset.prod_univ_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hprod_b : (∏ j : Fin n, ((Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (((t : ℂ) * z j) ^ b j * w j ^ ((α j).toNat - b j))) =
        ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (t : ℂ) ^ (∑ j : Fin n, b j) *
          (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j)) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Nat.cast_prod]; ring
    have htz : (t : ℂ) ^ (-(k : ℤ)) * (t : ℂ) ^ (∑ j : Fin n, b j) =
        (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) := by
      rw [← zpow_natCast (t : ℂ), ← zpow_add₀ (Circle.coe_ne_zero t), Nat.cast_sum, add_comm,
        sub_eq_add_neg]
    rw [hprod_b]
    calc _ = (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
            (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
            ((t : ℂ) ^ (-(k : ℤ)) * (t : ℂ) ^ (∑ j : Fin n, b j)) := by ring
      _ = _ := by rw [htz]
  have hrew : (∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) *
        evalTorusPoly Sα c (fun j ↦ (t : ℂ) * z j + w j) ∂TauCeti.haarProb Circle) =
      ∫ t : Circle, ∑ α ∈ Sα, ∑ b ∈ piR α,
        (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
          (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) ∂TauCeti.haarProb Circle :=
    integral_congr_ae (Eventually.of_forall hexpand)
  have hint_sum :
      (∫ t : Circle, ∑ α ∈ Sα, ∑ b ∈ piR α,
        (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
          (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) ∂TauCeti.haarProb Circle) =
      ∑ α ∈ Sα, ∫ t : Circle, ∑ b ∈ piR α,
        (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
          (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) ∂TauCeti.haarProb Circle :=
    integral_finsetSum _ fun α _ ↦ integrable_of_cont_circle
      (continuous_finsetSum _ fun b _ ↦ continuous_const.mul (continuous_coe_zpow_circle _))
  rw [hrew, hint_sum]
  have hinner_int : ∀ α ∈ Sα, (∫ t : Circle, ∑ b ∈ piR α,
        (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
          (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) ∂TauCeti.haarProb Circle) =
      ∑ b ∈ piR α, if ∑ j : Fin n, b j = k then
        c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
          (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j)) else 0 :=
    fun α _ ↦ by
      have hint_b : (∫ t : Circle, ∑ b ∈ piR α,
            (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
              (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
              (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) ∂TauCeti.haarProb Circle) =
          ∑ b ∈ piR α, ∫ t : Circle,
            (c α * ((∏ j : Fin n, Nat.choose (α j).toNat (b j) : ℕ) : ℂ) *
              (∏ j : Fin n, z j ^ b j) * (∏ j : Fin n, w j ^ ((α j).toNat - b j))) *
              (t : ℂ) ^ ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ)) ∂TauCeti.haarProb Circle :=
        integral_finsetSum (piR α) fun b _ ↦ integrable_of_cont_circle
          (continuous_const.mul (continuous_coe_zpow_circle _))
      rw [hint_b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hiff : ((∑ j : Fin n, (b j : ℤ)) - (k : ℤ) = 0) ↔ ∑ j : Fin n, b j = k := by
        rw [sub_eq_zero, ← Nat.cast_sum]; exact ⟨Int.ofNat.inj, congrArg Nat.cast⟩
      simp only [integral_const_mul, Circle.integral_zpow_haarProb, hiff]
      split_ifs <;> simp
  let SB : (Fin n → ℤ) → Finset (Fin n → ℕ) := fun α ↦ (piR α).filter fun b ↦ ∑ j : Fin n, b j = k
  rw [Finset.sum_congr rfl hinner_int,
    Finset.sum_congr rfl (fun α _ ↦
      (Finset.sum_filter (fun b : Fin n → ℕ ↦ ∑ j : Fin n, b j = k) _).symm),
    Finset.sum_sigma', ← Finset.sum_product']
  refine (Finset.sum_nbij'
    (i := fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      (⟨p.1 + p.2, fun j ↦ (p.1 j).toNat⟩ : Σ _ : Fin n → ℤ, Fin n → ℕ))
    (j := fun q : Σ _ : Fin n → ℤ, Fin n → ℕ ↦
      (fun j ↦ (q.2 j : ℤ), fun j ↦ q.1 j - (q.2 j : ℤ)))
    (s := torusAnalyticL1Sphere k n ×ˢ torusAnalyticL1Sphere l n) (t := Sα.sigma SB)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_)).symm
  · rw [Finset.mem_product, mem_torusAnalyticL1Sphere, mem_torusAnalyticL1Sphere] at hp
    refine Finset.mem_sigma.mpr ⟨mem_torusAnalyticL1Sphere.mpr
      ⟨fun j ↦ add_nonneg (hp.1.1 j) (hp.2.1 j), by
        rw [Pi.add_def, Finset.sum_add_distrib, hp.1.2, hp.2.2]; push_cast; rfl⟩,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by
          dsimp only; simp only [Pi.add_apply]; have h1 := hp.1.1 j; have h2 := hp.2.1 j; omega)),
        by rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
           simpa [Int.toNat_of_nonneg (hp.1.1 _)] using hp.1.2⟩⟩
  · rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hq
    have hα := mem_torusAnalyticL1Sphere.mp hq.1
    have hle : ∀ j, q.2 j ≤ (q.1 j).toNat := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hq.2.1 j))
    rw [Finset.mem_product, mem_torusAnalyticL1Sphere, mem_torusAnalyticL1Sphere]
    refine ⟨⟨fun _ ↦ Int.natCast_nonneg _, by dsimp only; rw [← Nat.cast_sum, hq.2.2]⟩,
      ⟨fun j ↦ by dsimp only; have h1 := hα.1 j; have h2 := hle j; omega,
       by dsimp only; rw [Finset.sum_sub_distrib, hα.2, ← Nat.cast_sum, hq.2.2]; push_cast; ring⟩⟩
  · rw [Finset.mem_product, mem_torusAnalyticL1Sphere] at hp
    ext j
    · dsimp only; exact Int.toNat_of_nonneg (hp.1.1 j)
    · dsimp only; rw [Pi.add_apply, Int.toNat_of_nonneg (hp.1.1 j)]; ring
  · rcases q with ⟨q1, q2⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hq
    have hα := mem_torusAnalyticL1Sphere.mp hq.1
    have hle : ∀ j, q2 j ≤ (q1 j).toNat := fun j ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hq.2.1 j))
    exact Sigma.ext
      (funext fun j ↦ by dsimp only [Pi.add_apply]; have h1 := hα.1 j; have h2 := hle j; omega)
      (heq_of_eq (funext fun j ↦ Int.toNat_natCast (q2 j)))
  · rw [Finset.mem_product, mem_torusAnalyticL1Sphere, mem_torusAnalyticL1Sphere] at hp
    dsimp only; simp only [Pi.add_apply]
    have hw : (∏ j : Fin n, w j ^ ((p.1 j + p.2 j).toNat - (p.1 j).toNat)) =
        ∏ j : Fin n, w j ^ (p.2 j).toNat := Finset.prod_congr rfl fun j _ ↦ by
      have h1 := hp.1.1 j; have h2 := hp.2.1 j
      rw [show (p.1 j + p.2 j).toNat - (p.1 j).toNat = (p.2 j).toNat by omega]
    rw [hw]; ring

private lemma cauchy_slice_bound {k l n : ℕ} (c : (Fin n → ℤ) → ℂ) {M : ℝ}
    (htorus : ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere (k + l) n) c (fun j ↦ (z j : ℂ))‖ ≤ M) :
    ∀ z w : Fin n → Circle,
      ‖∑ β ∈ torusAnalyticL1Sphere k n, ∑ γ ∈ torusAnalyticL1Sphere l n,
        ((∏ j : Fin n, Nat.choose ((β j + γ j).toNat) (β j).toNat : ℕ) : ℂ) * c (β + γ) *
          (∏ j : Fin n, (z j : ℂ) ^ (β j)) * (∏ j : Fin n, (w j : ℂ) ^ (γ j))‖ ≤
        (2 : ℝ) ^ (k + l) * M := fun z w ↦ by
  let zC : Fin n → ℂ := fun j ↦ (z j : ℂ)
  let wC : Fin n → ℂ := fun j ↦ (w j : ℂ)
  have hsum_eq :
      (∑ β ∈ torusAnalyticL1Sphere k n, ∑ γ ∈ torusAnalyticL1Sphere l n,
        ((∏ j : Fin n, Nat.choose ((β j + γ j).toNat) (β j).toNat : ℕ) : ℂ) * c (β + γ) *
          (∏ j : Fin n, (z j : ℂ) ^ (β j)) * (∏ j : Fin n, (w j : ℂ) ^ (γ j))) =
      ∑ β ∈ torusAnalyticL1Sphere k n, ∑ γ ∈ torusAnalyticL1Sphere l n,
        ((∏ j : Fin n, Nat.choose ((β j + γ j).toNat) (β j).toNat : ℕ) : ℂ) * c (β + γ) *
          (∏ j : Fin n, zC j ^ (β j).toNat) * (∏ j : Fin n, wC j ^ (γ j).toNat) :=
    Finset.sum_congr rfl fun β hβ ↦ Finset.sum_congr rfl fun γ hγ ↦ by
      have hprod1 : (∏ j : Fin n, (z j : ℂ) ^ (β j)) = ∏ j : Fin n, zC j ^ (β j).toNat :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [← zpow_natCast, Int.toNat_of_nonneg ((mem_torusAnalyticL1Sphere.mp hβ).1 j)]
      have hprod2 : (∏ j : Fin n, (w j : ℂ) ^ (γ j)) = ∏ j : Fin n, wC j ^ (γ j).toNat :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [← zpow_natCast, Int.toNat_of_nonneg ((mem_torusAnalyticL1Sphere.mp hγ).1 j)]
      rw [hprod1, hprod2]
  rw [hsum_eq, ← cauchy_slice_identity c zC wC]
  set P := evalTorusPoly (torusAnalyticL1Sphere (k + l) n) c
  have hP_bd : ∀ t : Circle,
      ‖(t : ℂ) ^ (-(k : ℤ)) * P (fun j ↦ (t : ℂ) * zC j + wC j)‖ ≤ (2 : ℝ) ^ (k + l) * M :=
    fun t ↦ by
      rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
      let u : Fin n → ℂ := fun j ↦ ((t : ℂ) * zC j + wC j) / 2
      have hu : ∀ j : Fin n, ‖u j‖ ≤ 1 := fun j ↦ by
        dsimp [u, zC, wC]; rw [norm_div, Complex.norm_ofNat]
        calc ‖(t : ℂ) * (z j : ℂ) + (w j : ℂ)‖ / 2
            ≤ (‖(t : ℂ) * (z j : ℂ)‖ + ‖(w j : ℂ)‖) / 2 :=
              div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
          _ = 1 := by rw [norm_mul, Circle.norm_coe, Circle.norm_coe, Circle.norm_coe]; norm_num
      have hPu : P (fun j ↦ (t : ℂ) * zC j + wC j) = (2 : ℂ) ^ (k + l) * P u := by
        simp only [P, evalTorusPoly_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hprod : ∏ j : Fin n, ((t : ℂ) * zC j + wC j) ^ (α j).toNat =
            (2 : ℂ) ^ (k + l) * ∏ j : Fin n, u j ^ (α j).toNat := by
          have h2u : ∀ j, (t : ℂ) * zC j + wC j = 2 * u j := fun j ↦ by dsimp [u]; ring
          simp_rw [h2u, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            sum_toNat_eq_of_mem_sphere hα]
        rw [hprod]; ring
      rw [hPu, norm_mul, norm_pow, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_evalTorusPoly_le_of_ball _ c htorus hu) (by positivity)
  have hint_norm : Integrable (fun t : Circle ↦
      ‖(t : ℂ) ^ (-(k : ℤ)) * P (fun j ↦ (t : ℂ) * zC j + wC j)‖)
      (TauCeti.haarProb Circle) :=
    integrable_of_cont_circle (((continuous_coe_zpow_circle (-(k : ℤ))).mul
      (continuous_finsetSum _ fun α _ ↦ continuous_const.mul (continuous_finsetProd _ fun j _ ↦
        ((continuous_coe_circle.mul continuous_const).add continuous_const).pow _))).norm)
  calc ‖∫ t : Circle, (t : ℂ) ^ (-(k : ℤ)) * P (fun j ↦ (t : ℂ) * zC j + wC j)
          ∂TauCeti.haarProb Circle‖
      ≤ ∫ t : Circle, ‖(t : ℂ) ^ (-(k : ℤ)) * P (fun j ↦ (t : ℂ) * zC j + wC j)‖
          ∂TauCeti.haarProb Circle := norm_integral_le_integral_norm _
    _ ≤ ∫ _t : Circle, (2 : ℝ) ^ (k + l) * M ∂TauCeti.haarProb Circle :=
        integral_mono hint_norm (integrable_const _) hP_bd
    _ = (2 : ℝ) ^ (k + l) * M := by simp

private lemma integral_rpow_le_integral_norm_rpow {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (f : (Fin n → Circle) → ℂ) (hf : Continuous f) :
    (∫ z : Fin n → Circle, ‖f z‖ ∂TauCeti.haarProb (Fin n → Circle)) ^ p ≤
      ∫ z : Fin n → Circle, ‖f z‖ ^ p ∂TauCeti.haarProb (Fin n → Circle) :=
  (convexOn_rpow hp).map_integral_le
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by linarith)) isClosed_Ici
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (hf.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hf.norm.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private lemma slice_row_l2_bound {k l m n : ℕ} (hk : 1 ≤ k)
    (d : (Fin n → ℤ) → (Fin n → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hslice : ∀ z w : Fin n → Circle,
      ‖∑ β ∈ torusAnalyticL1Sphere k n, ∑ γ ∈ torusAnalyticL1Sphere l n,
        d β γ * (∏ j : Fin n, (z j : ℂ) ^ (β j)) * (∏ j : Fin n, (w j : ℂ) ^ (γ j))‖ ≤
        (2 : ℝ) ^ m * M)
    (ih : ∀ c' : (Fin n → ℤ) → ℂ, ∀ {M' : ℝ}, 0 ≤ M' →
      (∀ z : Fin n → Circle,
        ‖evalTorusPoly (torusAnalyticL1Sphere k n) c' (fun j ↦ (z j : ℂ))‖ ≤ M') →
      (∑ β ∈ torusAnalyticL1Sphere k n, ‖c' β‖ ^ TauCeti.bhExponent k) ^
          (1 / TauCeti.bhExponent k) ≤
        (16 : ℝ) ^ k * M') :
    (∑ β : ↥(torusAnalyticL1Sphere k n),
      (∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ 2) ^
        (TauCeti.bhExponent k / 2)) ^ (1 / TauCeti.bhExponent k) ≤
      (2 : ℝ) ^ ((l : ℝ) / 2) * ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M)) := by
  set pk : ℝ := TauCeti.bhExponent k
  have hpk_pos : 0 < pk := TauCeti.bhExponent_pos hk
  let cSlice : (Fin n → Circle) → (Fin n → ℤ) → ℂ := fun w β ↦
    ∑ γ ∈ torusAnalyticL1Sphere l n, d β γ * ∏ j : Fin n, (w j : ℂ) ^ (γ j)
  have hcSlice_cont : ∀ β : Fin n → ℤ, Continuous fun w : Fin n → Circle ↦ cSlice w β :=
    fun β ↦ continuous_finsetSum _ fun γ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦
        (continuous_coe_zpow_circle (γ j)).comp (continuous_apply j))
  have hih_w : ∀ w : Fin n → Circle,
      ∑ β ∈ torusAnalyticL1Sphere k n, ‖cSlice w β‖ ^ pk ≤
        ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M)) ^ pk := fun w ↦ by
    have hw_bd : ∀ z : Fin n → Circle,
        ‖evalTorusPoly (torusAnalyticL1Sphere k n) (cSlice w) (fun j ↦ (z j : ℂ))‖ ≤
          (2 : ℝ) ^ m * M := fun z ↦ by
      rw [evalTorusPoly_circle _ (fun β hβ ↦ (mem_torusAnalyticL1Sphere.mp hβ).1)]
      have heq : (∑ β ∈ torusAnalyticL1Sphere k n, cSlice w β * ∏ j : Fin n, (z j : ℂ) ^ (β j)) =
          ∑ β ∈ torusAnalyticL1Sphere k n, ∑ γ ∈ torusAnalyticL1Sphere l n,
            d β γ * (∏ j : Fin n, (z j : ℂ) ^ (β j)) * (∏ j : Fin n, (w j : ℂ) ^ (γ j)) :=
        Finset.sum_congr rfl fun β _ ↦ by
          dsimp [cSlice]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [heq]; exact hslice z w
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) pk) _)
      (ih (cSlice w) (by positivity) hw_bd) hpk_pos.le
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) pk),
      one_div_mul_cancel hpk_pos.ne', Real.rpow_one] at hpow
  have hweissler_β : ∀ β : Fin n → ℤ,
      (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2) ^ (pk / 2) ≤
        ((2 : ℝ) ^ ((l : ℝ) / 2)) ^ pk *
          ∫ w : Fin n → Circle, ‖cSlice w β‖ ^ pk ∂TauCeti.haarProb (Fin n → Circle) := fun β ↦ by
    have hw_ineq := Circle.weissler_pi (torusAnalyticL1Sphere l n)
      (fun γ hγ ↦ (mem_torusAnalyticL1Sphere.mp hγ).1) (d β)
    have hsum_eq : ∑ γ ∈ torusAnalyticL1Sphere l n,
        (2 : ℝ)⁻¹ ^ (∑ j : Fin n, (γ j).natAbs) * ‖d β γ‖ ^ 2 =
        (2 : ℝ)⁻¹ ^ l * ∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ hγ ↦ by
        rw [(mem_torusAnalyticL1Sphere_iff_natAbs.mp hγ).2]
    have hsqrt_le : Real.sqrt (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2) ≤
        (2 : ℝ) ^ ((l : ℝ) / 2) *
          ∫ w : Fin n → Circle, ‖cSlice w β‖ ∂TauCeti.haarProb (Fin n → Circle) := by
      have hfac : ∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2 = (2 : ℝ) ^ l *
          ∑ γ ∈ torusAnalyticL1Sphere l n,
            (2 : ℝ)⁻¹ ^ (∑ j : Fin n, (γ j).natAbs) * ‖d β γ‖ ^ 2 := by
        rw [hsum_eq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      rw [hfac, Real.sqrt_mul (by positivity),
        show Real.sqrt ((2 : ℝ) ^ l) = (2 : ℝ) ^ ((l : ℝ) / 2) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) l, ← Real.rpow_mul zero_le_two]
          congr 1; ring]
      exact mul_le_mul_of_nonneg_left hw_ineq (by positivity)
    have hrpow_eq : (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2) ^ (pk / 2) =
        (Real.sqrt (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2)) ^ pk := by
      conv_lhs => rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast _ 2, Nat.cast_ofNat]
      rw [← Real.rpow_mul (Real.sqrt_nonneg _)]; congr 1; ring
    calc (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2) ^ (pk / 2)
        = (Real.sqrt (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2)) ^ pk := hrpow_eq
      _ ≤ ((2 : ℝ) ^ ((l : ℝ) / 2) *
            ∫ w : Fin n → Circle, ‖cSlice w β‖ ∂TauCeti.haarProb (Fin n → Circle)) ^ pk :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt_le hpk_pos.le
      _ = ((2 : ℝ) ^ ((l : ℝ) / 2)) ^ pk *
            (∫ w : Fin n → Circle, ‖cSlice w β‖ ∂TauCeti.haarProb (Fin n → Circle)) ^ pk :=
          Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
      _ ≤ ((2 : ℝ) ^ ((l : ℝ) / 2)) ^ pk *
            ∫ w : Fin n → Circle, ‖cSlice w β‖ ^ pk ∂TauCeti.haarProb (Fin n → Circle) :=
          mul_le_mul_of_nonneg_left (integral_rpow_le_integral_norm_rpow
            (TauCeti.one_le_bhExponent hk) (fun w ↦ cSlice w β) (hcSlice_cont β)) (by positivity)
  have hint_β : ∀ β ∈ torusAnalyticL1Sphere k n,
      Integrable (fun w : Fin n → Circle ↦ ‖cSlice w β‖ ^ pk)
        (TauCeti.haarProb (Fin n → Circle)) := fun β _ ↦
    ((hcSlice_cont β).norm.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int_le :
      (∑ β : ↥(torusAnalyticL1Sphere k n),
          (∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ 2) ^ (pk / 2)) ≤
        ((2 : ℝ) ^ ((l : ℝ) / 2) * ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M))) ^ pk := by
    have hcoe : (∑ β : ↥(torusAnalyticL1Sphere k n),
          (∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ 2) ^ (pk / 2)) =
        ∑ β ∈ torusAnalyticL1Sphere k n,
          (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2) ^ (pk / 2) := by
      rw [Finset.sum_coe_sort (torusAnalyticL1Sphere k n)
        (fun β ↦ (∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β γ.val‖ ^ 2) ^ (pk / 2))]
      exact Finset.sum_congr rfl fun β _ ↦ by
        rw [Finset.sum_coe_sort (torusAnalyticL1Sphere l n) (fun γ ↦ ‖d β γ‖ ^ 2)]
    rw [hcoe]
    calc ∑ β ∈ torusAnalyticL1Sphere k n, (∑ γ ∈ torusAnalyticL1Sphere l n, ‖d β γ‖ ^ 2) ^ (pk / 2)
        ≤ ∑ β ∈ torusAnalyticL1Sphere k n, ((2 : ℝ) ^ ((l : ℝ) / 2)) ^ pk *
            ∫ w : Fin n → Circle, ‖cSlice w β‖ ^ pk ∂TauCeti.haarProb (Fin n → Circle) :=
          Finset.sum_le_sum fun β _ ↦ hweissler_β β
      _ = ((2 : ℝ) ^ ((l : ℝ) / 2)) ^ pk *
            ∫ w : Fin n → Circle, ∑ β ∈ torusAnalyticL1Sphere k n, ‖cSlice w β‖ ^ pk
              ∂TauCeti.haarProb (Fin n → Circle) := by
          rw [← Finset.mul_sum, integral_finsetSum _ hint_β]
      _ ≤ ((2 : ℝ) ^ ((l : ℝ) / 2)) ^ pk *
            ∫ _w : Fin n → Circle, ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M)) ^ pk
              ∂TauCeti.haarProb (Fin n → Circle) :=
          mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum _ hint_β) (integrable_const _) hih_w)
            (by positivity)
      _ = ((2 : ℝ) ^ ((l : ℝ) / 2) * ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M))) ^ pk := by
          simp [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) / 2))
            (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ k * ((2 : ℝ) ^ m * M))]
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) hsum_int_le
    (one_div_nonneg.2 hpk_pos.le)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hpk_pos.ne', Real.rpow_one]

private def phaseCircle (w : ℂ) : Circle :=
  if hw : w = 0 then 1
  else ⟨w / ‖w‖, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
      div_self (norm_pos_iff.mpr hw).ne']⟩

private lemma mul_coe_phaseCircle_inv (w : ℂ) :
    w * ((phaseCircle w)⁻¹ : Circle) = (‖w‖ : ℂ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [phaseCircle]
  · rw [Circle.coe_inv_eq_conj]
    have hphase : (phaseCircle w : ℂ) = w / ‖w‖ := by simp [phaseCircle, hw]
    have hnorm : ((‖w‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
    rw [hphase, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, mul_comm w,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ hnorm]

private lemma homogeneous_bh_aux (m : ℕ) :
    1 ≤ m → ∀ (n : ℕ) (c : (Fin n → ℤ) → ℂ) {M : ℝ}, 0 ≤ M →
      (∀ z : Fin n → Circle,
        ‖evalTorusPoly (torusAnalyticL1Sphere m n) c (fun j ↦ (z j : ℂ))‖ ≤ M) →
      (∑ α ∈ torusAnalyticL1Sphere m n, ‖c α‖ ^ TauCeti.bhExponent m) ^
          (1 / TauCeti.bhExponent m) ≤
        (16 : ℝ) ^ m * M := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm n c M hM htorus
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [TauCeti.bhExponent_one, div_one, Real.rpow_one, pow_one]; simp_rw [Real.rpow_one]
      let eVec : Fin n → (Fin n → ℤ) := fun j i ↦ if i = j then 1 else 0
      have heVec_inj : Function.Injective eVec := fun j₁ j₂ h ↦ by
        have hj := congrFun h j₁; simp only [eVec, ↓reduceIte] at hj
        by_contra hne; simp [hne] at hj
      have hsph1 : torusAnalyticL1Sphere 1 n = Finset.univ.image eVec := by
        ext α; rw [mem_torusAnalyticL1Sphere, Finset.mem_image]
        refine ⟨fun ⟨hnn, hsum⟩ ↦ ?_, ?_⟩
        · obtain ⟨j, _⟩ : ∃ j : Fin n, α j ≠ 0 := by
            by_contra hall; push Not at hall
            have hs0 : ∑ j : Fin n, α j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j; omega
          have hj1 : α j = 1 := by
            have := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j); have := hnn j; omega
          refine ⟨j, Finset.mem_univ j, funext fun i ↦ ?_⟩
          dsimp [eVec]; split_ifs with hij
          · exact hij ▸ hj1.symm
          · have hpair : α i + α j ≤ ∑ k : Fin n, α k := by
              have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i, j} : Finset (Fin n)))
                (Finset.subset_univ _) fun k _ _ ↦ hnn k
              rwa [Finset.sum_pair hij] at hs
            have := hnn i; omega
        · rintro ⟨j, _, rfl⟩
          exact ⟨fun i ↦ by dsimp [eVec]; split_ifs <;> omega, by simp [eVec]⟩
      let z₀ : Fin n → Circle := fun j ↦ (phaseCircle (c (eVec j)))⁻¹
      have heval_z0 : evalTorusPoly (torusAnalyticL1Sphere 1 n) c (fun j ↦ (z₀ j : ℂ)) =
          ((∑ j : Fin n, ‖c (eVec j)‖ : ℝ) : ℂ) := by
        rw [evalTorusPoly_def, hsph1, Finset.sum_image (fun a _ b _ hab ↦ heVec_inj hab),
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hprod : ∏ i : Fin n, (z₀ i : ℂ) ^ (eVec j i).toNat = (z₀ j : ℂ) := by
          rw [Finset.prod_eq_single j (fun i _ hij ↦ by simp [eVec, hij])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp [eVec]
        rw [hprod]; exact mul_coe_phaseCircle_inv (c (eVec j))
      rw [hsph1, Finset.sum_image (fun a _ b _ hab ↦ heVec_inj hab)]
      calc ∑ j : Fin n, ‖c (eVec j)‖
          = ‖evalTorusPoly (torusAnalyticL1Sphere 1 n) c (fun j ↦ (z₀ j : ℂ))‖ := by
            rw [heval_z0, Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ ≤ M := htorus z₀
        _ ≤ 16 * M := by linarith
    · set k : ℕ := m / 2
      set l : ℕ := m - k
      have hk : 1 ≤ k := by omega
      have hl : 1 ≤ l := by omega
      have hkl : k + l = m := by omega
      set p : ℝ := TauCeti.bhExponent m
      have hp_pos : 0 < p := TauCeti.bhExponent_pos hm
      let d : (Fin n → ℤ) → (Fin n → ℤ) → ℂ := fun β γ ↦
        ((∏ j : Fin n, Nat.choose ((β j + γ j).toNat) (β j).toNat : ℕ) : ℂ) * c (β + γ)
      have hc_le_d : ∀ β ∈ torusAnalyticL1Sphere k n, ∀ γ ∈ torusAnalyticL1Sphere l n,
          ‖c (β + γ)‖ ≤ ‖d β γ‖ := fun β hβ γ hγ ↦ by
        dsimp [d]; rw [norm_mul, Complex.norm_natCast]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ Nat.choose_pos (by
          have h1 := (mem_torusAnalyticL1Sphere.mp hβ).1 j
          have h2 := (mem_torusAnalyticL1Sphere.mp hγ).1 j; omega))
      have hsplit_sum : ∑ α ∈ torusAnalyticL1Sphere m n, ‖c α‖ ^ p ≤
          ∑ β : ↥(torusAnalyticL1Sphere k n),
            ∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ p := by
        let fPick : ↥(torusAnalyticL1Sphere m n) →
            ↥(torusAnalyticL1Sphere k n) × ↥(torusAnalyticL1Sphere l n) := fun α ↦
          let hex := exists_add_eq_of_mem_torusAnalyticL1Sphere
            (by simpa only [hkl] using α.property : α.val ∈ torusAnalyticL1Sphere (k + l) n)
          (⟨hex.choose, hex.choose_spec.1⟩,
            ⟨hex.choose_spec.2.choose, hex.choose_spec.2.choose_spec.1⟩)
        have hfPick_sum : ∀ α : ↥(torusAnalyticL1Sphere m n), (fPick α).1.val +
            (fPick α).2.val = α.val :=
          fun α ↦ (exists_add_eq_of_mem_torusAnalyticL1Sphere
            (by simpa only [hkl] using α.property :
              α.val ∈ torusAnalyticL1Sphere (k + l) n)).choose_spec.2.choose_spec.2
        have hfPick_inj : Function.Injective fPick := fun α₁ α₂ heq ↦
          Subtype.ext (by rw [← hfPick_sum α₁, ← hfPick_sum α₂, heq])
        rw [← Finset.sum_coe_sort (torusAnalyticL1Sphere m n) (fun α ↦ ‖c α‖ ^ p)]
        calc ∑ α : ↥(torusAnalyticL1Sphere m n), ‖c α.val‖ ^ p
            ≤ ∑ α : ↥(torusAnalyticL1Sphere m n), ‖d (fPick α).1.val (fPick α).2.val‖ ^ p :=
              Finset.sum_le_sum fun α _ ↦ Real.rpow_le_rpow (norm_nonneg _)
                (by
                  rw [← hfPick_sum α]
                  exact hc_le_d _ (fPick α).1.property _ (fPick α).2.property) hp_pos.le
          _ = ∑ q ∈ Finset.univ.image fPick, ‖d q.1.val q.2.val‖ ^ p := by
              rw [Finset.sum_image fun _ _ _ _ h ↦ hfPick_inj h]
          _ ≤ ∑ q : ↥(torusAnalyticL1Sphere k n) × ↥(torusAnalyticL1Sphere l n),
                ‖d q.1.val q.2.val‖ ^ p :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
          _ = ∑ β : ↥(torusAnalyticL1Sphere k n),
                ∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ p := Fintype.sum_prod_type _
      have hlhs_rpow : (∑ α ∈ torusAnalyticL1Sphere m n, ‖c α‖ ^ p) ^ (1 / p) ≤
          (∑ β : ↥(torusAnalyticL1Sphere k n),
            ∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          hsplit_sum (one_div_nonneg.2 hp_pos.le)
      have hblei := blei_two_group_rpow_le hk hl
        (fun (β : ↥(torusAnalyticL1Sphere k n))
            (γ : ↥(torusAnalyticL1Sphere l n)) ↦ ‖d β.val γ.val‖)
        (fun _ _ ↦ norm_nonneg _)
      rw [hkl] at hblei
      have hrow_bd :
          (∑ β : ↥(torusAnalyticL1Sphere k n),
              (∑ γ : ↥(torusAnalyticL1Sphere l n), ‖d β.val γ.val‖ ^ 2) ^
                (TauCeti.bhExponent k / 2)) ^ (1 / TauCeti.bhExponent k) ≤
            (2 : ℝ) ^ ((l : ℝ) / 2) * ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M)) :=
        slice_row_l2_bound hk d hM
          (fun z w ↦ by
            simpa only [hkl] using
              cauchy_slice_bound (k := k) (l := l) c (by rwa [hkl]) z w)
          (fun c' {M'} hM' hz ↦ ih k (by omega) hk n c' hM' hz)
      have hcol_bd :
          (∑ γ : ↥(torusAnalyticL1Sphere l n),
              (∑ β : ↥(torusAnalyticL1Sphere k n), ‖d β.val γ.val‖ ^ 2) ^
                (TauCeti.bhExponent l / 2)) ^ (1 / TauCeti.bhExponent l) ≤
            (2 : ℝ) ^ ((k : ℝ) / 2) * ((16 : ℝ) ^ l * ((2 : ℝ) ^ m * M)) := by
        let d' : (Fin n → ℤ) → (Fin n → ℤ) → ℂ := fun γ β ↦
          ((∏ j : Fin n, Nat.choose ((γ j + β j).toNat) (γ j).toNat : ℕ) : ℂ) * c (γ + β)
        have hd_symm : ∀ (β : ↥(torusAnalyticL1Sphere k n)) (γ : ↥(torusAnalyticL1Sphere l n)),
            d' γ.val β.val = d β.val γ.val := fun β γ ↦ by
          dsimp [d', d]
          have hprod :
              (∏ j : Fin n, Nat.choose ((γ.val j + β.val j).toNat) (γ.val j).toNat) =
                ∏ j : Fin n, Nat.choose ((β.val j + γ.val j).toNat) (β.val j).toNat :=
            Finset.prod_congr rfl fun j _ ↦ by
              have h1 := (mem_torusAnalyticL1Sphere.mp β.property).1 j
              have h2 := (mem_torusAnalyticL1Sphere.mp γ.property).1 j
              rw [show (γ.val j + β.val j).toNat = (β.val j).toNat + (γ.val j).toNat by omega,
                show (β.val j + γ.val j).toNat = (β.val j).toNat + (γ.val j).toNat by omega,
                ← Nat.choose_symm_add]
          rw [hprod, add_comm γ.val β.val]
        have hsum_eq :
            (∑ γ : ↥(torusAnalyticL1Sphere l n),
              (∑ β : ↥(torusAnalyticL1Sphere k n), ‖d β.val γ.val‖ ^ 2) ^
                  (TauCeti.bhExponent l / 2)) ^
                (1 / TauCeti.bhExponent l) =
            (∑ γ : ↥(torusAnalyticL1Sphere l n),
              (∑ β : ↥(torusAnalyticL1Sphere k n), ‖d' γ.val β.val‖ ^ 2) ^
                  (TauCeti.bhExponent l / 2)) ^
                (1 / TauCeti.bhExponent l) :=
          congrArg (· ^ (1 / TauCeti.bhExponent l)) (Finset.sum_congr rfl fun γ _ ↦
            congrArg (· ^ (TauCeti.bhExponent l / 2))
              (Finset.sum_congr rfl fun β _ ↦ by rw [hd_symm]))
        rw [hsum_eq]
        have hlk : l + k = m := by omega
        exact slice_row_l2_bound hl d' hM
          (fun z w ↦ by
            simpa only [hlk] using
              cauchy_slice_bound (k := l) (l := k) c (by rwa [hlk]) z w)
          (fun c' {M'} hM' hz ↦ ih l (by omega) hl n c' hM' hz)
      have h16_pow : ∀ r : ℕ, (16 : ℝ) ^ r = (2 : ℝ) ^ (4 * (r : ℝ)) := fun r ↦ by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      have h2_nat : ∀ r : ℕ, (2 : ℝ) ^ r = (2 : ℝ) ^ (r : ℝ) := fun r ↦
        (Real.rpow_natCast (2 : ℝ) r).symm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hdiff_sq : ((k : ℝ) - (l : ℝ)) ^ 2 ≤ 1 := by
        exact_mod_cast (by have : 2 * k = m ∨ 2 * k + 1 = m := by omega
                           rcases this with h | h <;> nlinarith : ((k : ℤ) - (l : ℤ)) ^ 2 ≤ 1)
      have hkl_ge : (1 : ℝ) ≤ (k : ℝ) * (l : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        nlinarith
      have hkl_real : (k : ℝ) + (l : ℝ) = (m : ℝ) := by exact_mod_cast hkl
      have hexp_le : ((l : ℝ) / 2 + 4 * (k : ℝ) + (m : ℝ)) * ((k : ℝ) / (m : ℝ)) +
          ((k : ℝ) / 2 + 4 * (l : ℝ) + (m : ℝ)) * ((l : ℝ) / (m : ℝ)) ≤ 4 * (m : ℝ) := by
        rw [← mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
        have hrew : 2 * (m : ℝ) * (((l : ℝ) / 2 + 4 * (k : ℝ) + (m : ℝ)) * ((k : ℝ) / (m : ℝ)) +
            ((k : ℝ) / 2 + 4 * (l : ℝ) + (m : ℝ)) * ((l : ℝ) / (m : ℝ))) =
            2 * (k : ℝ) * (l : ℝ) + 8 * (k : ℝ) ^ 2 + 8 * (l : ℝ) ^ 2 +
              2 * (m : ℝ) * ((k : ℝ) + (l : ℝ)) := by field_simp [hm_pos.ne']; ring
        rw [hrew, hkl_real]; nlinarith [hdiff_sq, hkl_ge]
      have hM_mul : M ^ ((k : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ)) = M := by
        rcases eq_or_lt_of_le hM with rfl | hM_pos
        · simp [show ((k : ℝ) / (m : ℝ)) ≠ 0 by positivity]
        · rw [← Real.rpow_add hM_pos, ← add_div, hkl_real, div_self hm_pos.ne', Real.rpow_one]
      have hrhs_simpl :
          ((2 : ℝ) ^ ((l : ℝ) / 2) * ((16 : ℝ) ^ k * ((2 : ℝ) ^ m * M))) ^ ((k : ℝ) / (m : ℝ)) *
            ((2 : ℝ) ^ ((k : ℝ) / 2) * ((16 : ℝ) ^ l * ((2 : ℝ) ^ m * M))) ^
              ((l : ℝ) / (m : ℝ)) =
            (2 : ℝ) ^ (((l : ℝ) / 2 + 4 * (k : ℝ) + (m : ℝ)) * ((k : ℝ) / (m : ℝ)) +
              ((k : ℝ) / 2 + 4 * (l : ℝ) + (m : ℝ)) * ((l : ℝ) / (m : ℝ))) * M := by
        rw [h16_pow k, h16_pow l, h2_nat m, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos, Real.mul_rpow (by positivity) hM,
          Real.mul_rpow (by positivity) hM,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        calc _ = ((2 : ℝ) ^ (((l : ℝ) / 2 + 4 * (k : ℝ) + (m : ℝ)) * ((k : ℝ) / (m : ℝ))) *
                (2 : ℝ) ^ (((k : ℝ) / 2 + 4 * (l : ℝ) + (m : ℝ)) * ((l : ℝ) / (m : ℝ)))) *
                (M ^ ((k : ℝ) / (m : ℝ)) * M ^ ((l : ℝ) / (m : ℝ))) := by ring
          _ = _ := by rw [← Real.rpow_add two_pos, hM_mul]
      calc (∑ α ∈ torusAnalyticL1Sphere m n, ‖c α‖ ^ p) ^ (1 / p)
          ≤ _ := hlhs_rpow
        _ ≤ _ := hblei
        _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) hrow_bd (by positivity))
            (Real.rpow_le_rpow (by positivity) hcol_bd (by positivity))
            (by positivity) (by positivity)
        _ = _ := hrhs_simpl
        _ ≤ (2 : ℝ) ^ (4 * (m : ℝ)) * M :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le) hM
        _ = (16 : ℝ) ^ m * M := by rw [← h16_pow m]

/-- **Hypercontractive homogeneous polytorus Bohnenblust–Hille inequality**: for every $m \ge 1$,
every $n \in \mathbb{N}$, and every $m$-homogeneous analytic trigonometric polynomial on
`Fin n → Circle`, its $\ell_{2m/(m+1)}$-coefficient norm is bounded by `16 ^ m * M`. -/
theorem homogeneous_polytorus_bohnenblust_hille {m n : ℕ} (hm : 1 ≤ m) (c : (Fin n → ℤ) → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (htorus : ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere m n) c (fun j ↦ (z j : ℂ))‖ ≤ M) :
    (∑ α ∈ torusAnalyticL1Sphere m n, ‖c α‖ ^ TauCeti.bhExponent m) ^
        (1 / TauCeti.bhExponent m) ≤
      (16 : ℝ) ^ m * M :=
  homogeneous_bh_aux m hm n c hM htorus

/-! ### 3. Hypercontractive Bohnenblust–Hille Polytorus Sidon Upper Bound -/

private lemma torusAnalyticL1Sphere_zero (n : ℕ) : torusAnalyticL1Sphere 0 n = {0} := by
  ext α; rw [mem_torusAnalyticL1Sphere, Finset.mem_singleton]
  refine ⟨fun ⟨hnn, hsum⟩ ↦ funext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
  have hj_le : α j ≤ ∑ i : Fin n, α i := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
  have hj_nn := hnn j
  rw [hsum] at hj_le
  simp only [Pi.zero_apply]
  omega

private lemma rpow_one_sub_inv_bhExponent {k : ℕ} (hk : 1 ≤ k) :
    (TauCeti.bhExponent k - 1) / TauCeti.bhExponent k = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [TauCeti.bhExponent_def]
  field_simp [hk0, hk1]
  ring

private lemma card_torusAnalyticL1Sphere_rpow_le {k m n : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hn : 1 ≤ n) :
    ((torusAnalyticL1Sphere k n).card : ℝ) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) ≤
      (Real.exp 1) ^ m * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
  set R : ℝ := ((n : ℝ) + (m : ℝ)) / (m : ℝ)
  have hm1 : 1 ≤ m := hk1.trans hkm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hR_ge1 : 1 ≤ R := by
    rw [one_le_div hm_pos]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have h1n_le : 1 + (n : ℝ) / (k : ℝ) ≤ ((m : ℝ) / (k : ℝ)) * R := by
    rw [one_add_div hk_pos.ne', show ((m : ℝ) / (k : ℝ)) * R = ((n : ℝ) + (m : ℝ)) / (k : ℝ) by
        dsimp [R]; field_simp [hk_pos.ne', hm_pos.ne'],
      div_le_div_iff_of_pos_right hk_pos]
    have hkn : (k : ℝ) ≤ m := by exact_mod_cast hkm
    linarith
  have hmk_exp : (m : ℝ) / (k : ℝ) ≤ Real.exp (((m : ℝ) - (k : ℝ)) / (k : ℝ)) := by
    rw [show (m : ℝ) / (k : ℝ) = ((m : ℝ) - (k : ℝ)) / (k : ℝ) + 1 by field_simp [hk_pos.ne']; ring]
    exact Real.add_one_le_exp _
  have hpow_k : (1 + (n : ℝ) / (k : ℝ)) ^ k ≤ Real.exp ((m : ℝ) - (k : ℝ)) * R ^ k :=
    calc (1 + (n : ℝ) / (k : ℝ)) ^ k
        ≤ (Real.exp (((m : ℝ) - (k : ℝ)) / (k : ℝ)) * R) ^ k :=
          pow_le_pow_left₀ (by positivity) (h1n_le.trans (mul_le_mul_of_nonneg_right hmk_exp
            (by positivity))) k
      _ = Real.exp ((k : ℝ) * (((m : ℝ) - (k : ℝ)) / (k : ℝ))) * R ^ k := by
          rw [mul_pow, ← Real.exp_natCast_mul]
      _ = Real.exp ((m : ℝ) - (k : ℝ)) * R ^ k := by congr 2; exact mul_div_cancel₀ _ hk_pos.ne'
  have hcard_exp : ((torusAnalyticL1Sphere k n).card : ℝ) ≤ Real.exp m * R ^ k := by
    rw [card_torusAnalyticL1Sphere k hn]
    calc (Nat.choose (n + k - 1) k : ℝ)
        ≤ Real.exp k * (1 + (n : ℝ) / (k : ℝ)) ^ k :=
          choose_torusAnalyticL1Sphere_le_exp_mul_pow hk1 hn
      _ ≤ Real.exp k * (Real.exp ((m : ℝ) - (k : ℝ)) * R ^ k) :=
          mul_le_mul_of_nonneg_left hpow_k (Real.exp_pos _).le
      _ = Real.exp m * R ^ k := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  set e : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ))
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have he_nn : 0 ≤ e := div_nonneg (by linarith) (by positivity)
  have he_le_one : e ≤ 1 :=
    (show e ≤ 1 / 2 by rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith).trans
      (by norm_num)
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_exp he_nn
  rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg (by positivity) k), ← Real.rpow_natCast R k,
    ← Real.rpow_mul (by positivity)] at h1
  have hexp1 : (Real.exp m) ^ e ≤ (Real.exp 1) ^ m := by
    calc (Real.exp m) ^ e ≤ (Real.exp m) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (Nat.cast_nonneg m)) he_le_one
      _ = Real.exp m := Real.rpow_one _
      _ = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
  have hR_pow : R ^ ((k : ℝ) * e) ≤ R ^ (((m : ℝ) - 1) / 2) := by
    rw [show (k : ℝ) * e = ((k : ℝ) - 1) / 2 by dsimp [e]; field_simp [hk_pos.ne']]
    have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
    exact Real.rpow_le_rpow_of_exponent_le hR_ge1
      (div_le_div_of_nonneg_right (by linarith) zero_le_two)
  exact h1.trans (mul_le_mul hexp1 hR_pow (Real.rpow_nonneg (by positivity) _) (by positivity))

/-- **Hypercontractive Bohnenblust–Hille polytorus Sidon upper bound**: for all integers
$m \ge 1$ and $n \ge 1$,
$\mathrm{Sid}(\Lambda_1(\le m, n)) \le (32 e)^m \bigl(\frac{n + m}{m}\bigr)^{(m - 1)/2}$. -/
theorem sidonConstant_torusAnalyticL1Ball_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sidonConstant (torusSpectrum (torusAnalyticL1Ball m n)) ≤
      (32 * Real.exp 1) ^ m * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
  set R : ℝ := ((n : ℝ) + (m : ℝ)) / (m : ℝ)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hR_ge1 : 1 ≤ R := by
    rw [one_le_div hm_pos]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR_pow_ge1 : 1 ≤ R ^ (((m : ℝ) - 1) / 2) := Real.one_le_rpow hR_ge1 (by linarith)
  rw [sidonConstant_le_iff (by positivity)]
  intro p
  set q : C(Fin n → Circle, ℂ) := p.val
  set M : ℝ := ‖p‖
  have hM : 0 ≤ M := norm_nonneg p
  let χOf : (Fin n → ℤ) → PontryaginDual (Fin n → Circle) :=
    fun α ↦ piChar fun j ↦ zpowHom (α j)
  let c : (Fin n → ℤ) → ℂ := fun α ↦ fourierCoeff q (χOf α)
  have hq_eq : q = ∑ γ ∈ torusSpectrum (torusAnalyticL1Ball m n),
      fourierCoeff q γ • toContinuousMap γ :=
    eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
  have hq_sum : q = ∑ α ∈ torusAnalyticL1Ball m n, c α • toContinuousMap (χOf α) := by
    rw [hq_eq, torusSpectrum_def, Finset.sum_map]; rfl
  have htorus : ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (z j : ℂ))‖ ≤ M := fun z ↦ by
    rw [evalTorusPoly_circle _ (fun α hα ↦ (mem_torusAnalyticL1Ball.mp hα).1)]
    have hqz : q z = ∑ α ∈ torusAnalyticL1Ball m n, c α * ∏ j : Fin n, (z j : ℂ) ^ (α j) := by
      conv_lhs => rw [hq_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        toContinuousMap_apply, smul_eq_mul, χOf, piChar_apply, zpowHom_apply]
      refine Finset.sum_congr rfl fun α _ ↦ congrArg (c α * ·) ?_
      change Circle.coeHom (∏ j : Fin n, z j ^ α j) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ Circle.coe_zpow (z j) (α j)
    rw [← hqz]
    exact q.norm_coe_le_norm z
  have hcoeff_split : ∑ γ ∈ torusSpectrum (torusAnalyticL1Ball m n), ‖fourierCoeff q γ‖ =
      ∑ k ∈ Finset.range (m + 1), ∑ α ∈ torusAnalyticL1Sphere k n, ‖c α‖ := by
    have h1 : ∑ γ ∈ torusSpectrum (torusAnalyticL1Ball m n), ‖fourierCoeff q γ‖ =
        ∑ α ∈ torusAnalyticL1Ball m n, ‖c α‖ := by rw [torusSpectrum_def, Finset.sum_map]; rfl
    rw [h1, torusAnalyticL1Ball_eq_biUnion, Finset.sum_biUnion (disjoint_torusAnalyticL1Sphere m n)]
  have hsphere_le : ∀ k ∈ Finset.range (m + 1), ∑ α ∈ torusAnalyticL1Sphere k n, ‖c α‖ ≤
      (16 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M := fun k hk ↦ by
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      rw [torusAnalyticL1Sphere_zero, Finset.sum_singleton]
      have h0_bd := homogeneous_proj_bound (Nat.zero_le m) c htorus (fun _ ↦ 1)
      have hc0 : ‖c 0‖ ≤ M := by
        simpa [evalTorusPoly_def, torusAnalyticL1Sphere_zero] using h0_bd
      have h16e : (1 : ℝ) ≤ (16 * Real.exp 1) ^ m :=
        one_le_pow₀ (by linarith [Real.one_le_exp zero_le_one])
      calc ‖c 0‖ ≤ M := hc0
        _ = 1 * 1 * M := by ring
        _ ≤ (16 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul h16e hR_pow_ge1 zero_le_one (by positivity)) hM
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set pk : ℝ := TauCeti.bhExponent k
      have hpk_pos : 0 < pk := TauCeti.bhExponent_pos hk1
      have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := torusAnalyticL1Sphere k n) (f := fun α ↦ ‖c α‖) (TauCeti.one_le_bhExponent hk1)
        (fun _ _ ↦ norm_nonneg _)
      have hsum_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        norm_nonneg _) pk) hholder (one_div_nonneg.2 hpk_pos.le)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), mul_one_div_cancel
        hpk_pos.ne', Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div,
        rpow_one_sub_inv_bhExponent hk1] at hsum_rpow
      have hbh := homogeneous_polytorus_bohnenblust_hille hk1 c hM
        (homogeneous_proj_bound hk_le c htorus)
      have h16_le : (16 : ℝ) ^ k ≤ (16 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk_le
      calc ∑ α ∈ torusAnalyticL1Sphere k n, ‖c α‖
          ≤ ((torusAnalyticL1Sphere k n).card : ℝ) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) *
              (∑ α ∈ torusAnalyticL1Sphere k n, ‖c α‖ ^ pk) ^ (1 / pk) := hsum_rpow
        _ ≤ ((Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2)) * ((16 : ℝ) ^ m * M) :=
            mul_le_mul (card_torusAnalyticL1Sphere_rpow_le hk1 hk_le hn)
              (hbh.trans (mul_le_mul_of_nonneg_right h16_le hM))
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
              (by positivity)
        _ = (16 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M := by rw [mul_pow]; ring
  have h2m : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  rw [hcoeff_split]
  calc ∑ k ∈ Finset.range (m + 1), ∑ α ∈ torusAnalyticL1Sphere k n, ‖c α‖
      ≤ ∑ _k ∈ Finset.range (m + 1), (16 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M :=
        Finset.sum_le_sum hsphere_le
    _ = ((m + 1 : ℕ) : ℝ) * ((16 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ((16 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M) :=
        mul_le_mul_of_nonneg_right h2m (by positivity)
    _ = (32 * Real.exp 1) ^ m * R ^ (((m : ℝ) - 1) / 2) * M := by
        rw [← mul_assoc _ _ M, ← mul_assoc ((2 : ℝ) ^ m), ← mul_pow,
          show (2 : ℝ) * (16 * Real.exp 1) = 32 * Real.exp 1 by ring]

end PontryaginDual

end
