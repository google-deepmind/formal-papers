module

public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Domain
public import PaperLib.Analysis.SemilinearEllipticSplitting.Defs.Symmetry

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding

/-!
# Global Sobolev Embeddings and Lions's Vanishing Lemma on `ℝ^N`

Lattice ball-covering estimates on `ℝ^N`, global subcritical, critical (`N ≥ 3`), and Morrey
(`N = 1`) Sobolev embeddings for `H¹(ℝ^N) = W_0^{1,2}(ℝ^N)`, and Lions's concentration-compactness
vanishing lemma for energy-subcritical exponents `2 < p < 2*(N)`.

## Main declarations

* `TauCeti.exists_global_subcritical_eLpNorm_le`,
  `TauCeti.memLp_value_of_subcritical_gain`,
  `TauCeti.exists_global_sobolev_rpow_le`: unified global subcritical Sobolev embeddings in every
  dimension `N ≥ 1`.
* `TauCeti.exists_global_critical_eLpNorm_le`,
  `TauCeti.exists_global_morrey_eLpNorm_top_le`: endpoint global Sobolev embeddings at `r = 2*(N)`
  (`N ≥ 3`) and `r = ∞` (`N = 1`).
* `TauCeti.exists_lions_vanishing_bound`,
  `TauCeti.tendsto_integral_abs_rpow_zero_of_vanishing`: Lions's vanishing lemma on `ℝ^N`.
-/

public section
noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Scalar `ℝ≥0∞` algebra helpers -/

section ScalarHelpers

private lemma ennreal_rpow_div_mul (t : ℝ≥0∞) {a b : ℝ} (hb : b ≠ 0) :
    (t ^ (a / b)) ^ b = t ^ a := by
  rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hb]

private lemma ennreal_rpow_one_div_mul (t : ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    (t ^ (1 / r)) ^ r = t := by
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr, ENNReal.rpow_one]

private lemma ennreal_rpow_mul_one_div (t : ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    (t ^ r) ^ (1 / r) = t := by
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hr, ENNReal.rpow_one]

private lemma ennreal_ofReal_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : c ^ 2 = a ^ 2 + b ^ 2) :
    ENNReal.ofReal a ^ (2 : ℝ) + ENNReal.ofReal b ^ (2 : ℝ) = ENNReal.ofReal c ^ (2 : ℝ) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_rpow_of_nonneg hb (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_rpow_of_nonneg hc (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_two, Real.rpow_two, Real.rpow_two,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h]

private lemma ennreal_subcrit_ball_alg {I J C N : ℝ≥0∞} {r : ℝ} (hr2 : 2 ≤ r)
    (hI : I ^ (1 / r) ≤ C * J ^ (1 / 2 : ℝ)) (hJN : J ≤ N ^ (2 : ℝ)) :
    I ≤ C ^ r * N ^ (r - 2) * J := by
  have hr0 : 0 < r := by linarith
  have h1 := ENNReal.rpow_le_rpow hI hr0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul] at h1
  have hexp : (1 / 2 : ℝ) * r = (r - 2) / 2 + 1 := by ring
  rw [hexp, ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one] at h1
  have hpow : J ^ ((r - 2) / 2) ≤ N ^ (r - 2) := by
    calc J ^ ((r - 2) / 2) ≤ (N ^ (2 : ℝ)) ^ ((r - 2) / 2) :=
          ENNReal.rpow_le_rpow hJN (by linarith)
      _ = N ^ (r - 2) := by rw [← ENNReal.rpow_mul]; congr 1; ring
  have h2 : C ^ r * (J ^ ((r - 2) / 2) * J) ≤ C ^ r * (N ^ (r - 2) * J) :=
    mul_le_mul' le_rfl (mul_le_mul' hpow le_rfl)
  exact (h1.trans h2).trans_eq (mul_assoc _ _ _).symm

private lemma ennreal_subcrit_tot_alg {I C M N : ℝ≥0∞} {r : ℝ} (hr2 : 2 ≤ r)
    (hMfin : M ^ (1 / r) ≠ ∞) (h1 : I ≤ C ^ r * N ^ (r - 2) * (M * N ^ (2 : ℝ))) :
    I ^ (1 / r) ≤ C * ((M ^ (1 / r)).toNNReal : ℝ≥0∞) * N := by
  have hr0 : 0 < r := by linarith
  have hinv : 0 ≤ 1 / r := by positivity
  have h2 : C ^ r * N ^ (r - 2) * (M * N ^ (2 : ℝ)) = C ^ r * M * N ^ r := by
    rw [mul_assoc, mul_left_comm (N ^ (r - 2)) M, ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
    congr 2; ring
  rw [h2] at h1
  calc I ^ (1 / r) ≤ (C ^ r * M * N ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow h1 hinv
    _ = (C ^ r) ^ (1 / r) * M ^ (1 / r) * (N ^ r) ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ENNReal.mul_rpow_of_nonneg _ _ hinv]
    _ = C * M ^ (1 / r) * N := by
        rw [ennreal_rpow_mul_one_div _ hr0.ne', ennreal_rpow_mul_one_div _ hr0.ne']
    _ = C * ((M ^ (1 / r)).toNNReal : ℝ≥0∞) * N := by rw [ENNReal.coe_toNNReal hMfin]

private lemma ennreal_lions_ball_alg {I A B C m J : ℝ≥0∞} {s a b θ₀ : ℝ}
    (hs0 : 0 < s) (hθ₀ : 0 ≤ θ₀) (hinv : 1 / a = θ₀) (hb2 : (1 / s) * 2 = 1 / b)
    (hI : I ≤ A ^ (1 / a) * B ^ (1 / b)) (hA : A ≤ m) (hB : B ^ (1 / s) ≤ C * J ^ (1 / 2 : ℝ)) :
    I ≤ m ^ θ₀ * C ^ (2 : ℝ) * J := by
  have hstep1 : A ^ (1 / a) ≤ m ^ θ₀ := by
    rw [hinv]; exact ENNReal.rpow_le_rpow hA hθ₀
  have hstep2 : B ^ (1 / b) ≤ C ^ (2 : ℝ) * J := by
    have h := ENNReal.rpow_le_rpow hB (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, hb2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at h
    exact h
  have _ := hs0
  exact (hI.trans (mul_le_mul' hstep1 hstep2)).trans_eq (mul_assoc _ _ _).symm

private lemma ennreal_lions_tot_alg {I m C M N : ℝ≥0∞} {θ₀ : ℝ}
    (h : I ≤ m ^ θ₀ * C ^ (2 : ℝ) * (M * N ^ (2 : ℝ))) :
    I ≤ C ^ (2 : ℝ) * M * m ^ θ₀ * N ^ (2 : ℝ) := by
  refine h.trans_eq ?_
  rw [mul_comm (m ^ θ₀) (C ^ (2 : ℝ)), mul_assoc (C ^ (2 : ℝ)),
    mul_left_comm (m ^ θ₀) M, ← mul_assoc (C ^ (2 : ℝ)), ← mul_assoc]

private lemma ennreal_lions_r0_step {I C m u M : ℝ≥0∞} {θ₀ : ℝ}
    (hI : I ≤ C * m ^ θ₀ * u ^ (2 : ℝ)) (hu : u ≤ M) :
    I ≤ C * M ^ (2 : ℝ) * m ^ θ₀ := by
  have h1 : C * m ^ θ₀ * u ^ (2 : ℝ) ≤ C * m ^ θ₀ * M ^ (2 : ℝ) :=
    mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hu (by norm_num))
  refine (hI.trans h1).trans_eq ?_
  rw [mul_assoc, mul_comm (m ^ θ₀), ← mul_assoc]

private lemma ennreal_ofReal_le_of_interp_gt {I C M m : ℝ} {s₁ α β θ₀ : ℝ}
    {J₁ J₂ C₀ C₁ : ℝ≥0∞} (hC₀fin : C₀ ≠ ∞) (hC₁fin : C₁ ≠ ∞) (hm : 0 ≤ m)
    (hs₁ : 0 < s₁) (hα : 0 < α) (hβ : 0 < β) (hθ₀ : 0 < θ₀)
    (hK : C = ((C₀ * ENNReal.ofReal M ^ (2 : ℝ)) ^ α * (C₁ * ENNReal.ofReal M) ^ (s₁ * β)).toReal)
    (hintp : ENNReal.ofReal I ≤ J₁ ^ α * J₂ ^ β)
    (h1 : J₁ ≤ C₀ * ENNReal.ofReal M ^ (2 : ℝ) * ENNReal.ofReal m ^ θ₀)
    (h2 : J₂ ≤ (C₁ * ENNReal.ofReal M) ^ s₁) :
    I ≤ C * m ^ (θ₀ * α) := by
  let K : ℝ≥0∞ := (C₀ * ENNReal.ofReal M ^ (2 : ℝ)) ^ α * (C₁ * ENNReal.ofReal M) ^ (s₁ * β)
  have hKfin : K ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα.le
      (ENNReal.mul_ne_top hC₀fin
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
    (ENNReal.rpow_ne_top_of_nonneg (mul_pos hs₁ hβ).le
      (ENNReal.mul_ne_top hC₁fin ENNReal.ofReal_ne_top))
  have hCnn : 0 ≤ C := by rw [hK]; exact ENNReal.toReal_nonneg
  have hbound : ENNReal.ofReal I ≤ ENNReal.ofReal (C * m ^ (θ₀ * α)) := by
    rw [ENNReal.ofReal_mul hCnn, hK, ENNReal.ofReal_toReal hKfin,
      ← ENNReal.ofReal_rpow_of_nonneg hm (mul_pos hθ₀ hα).le]
    have hmul := mul_le_mul' (ENNReal.rpow_le_rpow h1 hα.le) (ENNReal.rpow_le_rpow h2 hβ.le)
    refine (hintp.trans hmul).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_right_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCnn (Real.rpow_nonneg hm _))).mp hbound

end ScalarHelpers

/-! ### Lattice ball covering of `ℝ^N` -/

section LatticeCovering

/-- Rescaled integer lattice center `z(k) = (k_i / √N)_{i : Fin N}` in `ℝ^N`. -/
private def latticeCenter (N : ℕ) (k : Fin N → ℤ) : ℝ^[N] :=
  WithLp.toLp 2 (fun i : Fin N ↦ (k i : ℝ) / Real.sqrt N)

/-- Uniform overlap multiplicity bound for balls of radius `2` centered at `latticeCenter N k`. -/
private def latticeOverlapBound (N : ℕ) : ℕ :=
  (2 * (Nat.ceil (2 * Real.sqrt N) + 1) + 1) ^ N

private lemma exists_mem_ball_latticeCenter {N : ℕ} (hN : 1 ≤ N) (x : ℝ^[N]) :
    ∃ k : Fin N → ℤ, x ∈ ball (latticeCenter N k) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  refine ⟨fun i ↦ ⌊Real.sqrt N * x i⌋, ?_⟩
  rw [mem_ball, EuclideanSpace.dist_eq]
  have hlt : ∑ i : Fin N, dist (x i) ((⌊Real.sqrt N * x i⌋ : ℝ) / Real.sqrt N) ^ 2 < 1 := by
    have hterm : ∀ i : Fin N,
        dist (x i) ((⌊Real.sqrt N * x i⌋ : ℝ) / Real.sqrt N) ^ 2 < (1 / Real.sqrt N) ^ 2 := by
      intro i
      rw [Real.dist_eq]
      have h0 : 0 ≤ Real.sqrt N * x i - (⌊Real.sqrt N * x i⌋ : ℝ) :=
        sub_nonneg.mpr (Int.floor_le _)
      have h1 : Real.sqrt N * x i - (⌊Real.sqrt N * x i⌋ : ℝ) < 1 := by
        linarith [Int.lt_floor_add_one (Real.sqrt N * x i)]
      have hdiff : x i - (⌊Real.sqrt N * x i⌋ : ℝ) / Real.sqrt N =
          (Real.sqrt N * x i - (⌊Real.sqrt N * x i⌋ : ℝ)) / Real.sqrt N := by
        field_simp [hsq.ne']
      rw [hdiff, abs_of_nonneg (div_nonneg h0 hsq.le)]
      exact sq_lt_sq' (by linarith [div_nonneg h0 hsq.le, div_pos one_pos hsq])
        (div_lt_div_of_pos_right h1 hsq)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin N, dist (x i) ((⌊Real.sqrt N * x i⌋ : ℝ) / Real.sqrt N) ^ 2
        < ∑ _ : Fin N, (1 / Real.sqrt N) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm i
      _ = (N : ℝ) * (1 / Real.sqrt N) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 := by
          rw [div_pow, one_pow, Real.sq_sqrt hNpos.le, mul_one_div_cancel hNpos.ne']
  simpa [latticeCenter] using (Real.sqrt_lt' one_pos).mpr (by simpa using hlt)

private lemma tsum_indicator_ball_two_le {N : ℕ} (hN : 1 ≤ N) (f : ℝ^[N] → ℝ≥0∞) (x : ℝ^[N]) :
    (∑' k : Fin N → ℤ, (ball (latticeCenter N k) 2).indicator f x) ≤
      (latticeOverlapBound N : ℝ≥0∞) * f x := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  let M : ℕ := Nat.ceil (2 * Real.sqrt N) + 1
  let S : Finset (Fin N → ℤ) :=
    Fintype.piFinset fun i : Fin N ↦
      Finset.Icc (⌊Real.sqrt N * x i⌋ - (M : ℤ)) (⌊Real.sqrt N * x i⌋ + (M : ℤ))
  have hsupp : ∀ k : Fin N → ℤ, k ∉ S → (ball (latticeCenter N k) 2).indicator f x = 0 := by
    intro k hk
    refine indicator_of_notMem (fun hx ↦ hk ?_) _
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hdist : |x i - (k i : ℝ) / Real.sqrt N| < 2 := by
      calc |x i - (k i : ℝ) / Real.sqrt N|
          = ‖(x - latticeCenter N k) i‖ := by simp [latticeCenter]
        _ ≤ ‖x - latticeCenter N k‖ := PiLp.norm_apply_le _ i
        _ = dist x (latticeCenter N k) := (dist_eq_norm _ _).symm
        _ < 2 := mem_ball.mp hx
    have hmul : |Real.sqrt N * x i - (k i : ℝ)| < 2 * Real.sqrt N := by
      have heq : Real.sqrt N * x i - (k i : ℝ) =
          Real.sqrt N * (x i - (k i : ℝ) / Real.sqrt N) := by
        field_simp [hsq.ne']
      rw [heq, abs_mul, abs_of_pos hsq]
      nlinarith
    have hM : 2 * Real.sqrt N ≤ (M : ℝ) - 1 := by
      have hc : 2 * Real.sqrt N ≤ (Nat.ceil (2 * Real.sqrt N) : ℝ) := Nat.le_ceil _
      have : (M : ℝ) = (Nat.ceil (2 * Real.sqrt N) : ℝ) + 1 := by simp [M]
      linarith
    have hfl1 : (⌊Real.sqrt N * x i⌋ : ℝ) ≤ Real.sqrt N * x i := Int.floor_le _
    have hfl2 : Real.sqrt N * x i < (⌊Real.sqrt N * x i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have habs := abs_lt.mp hmul
    constructor
    · exact_mod_cast (show ((⌊Real.sqrt N * x i⌋ - (M : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ) by
        push_cast; linarith)
    · exact_mod_cast (show (k i : ℝ) ≤ ((⌊Real.sqrt N * x i⌋ + (M : ℤ) : ℤ) : ℝ) by
        push_cast; linarith)
  rw [tsum_eq_sum hsupp]
  have hcard : S.card = latticeOverlapBound N := by
    rw [Fintype.card_piFinset]
    have hprod : (∏ i : Fin N, (Finset.Icc (⌊Real.sqrt N * x i⌋ - (M : ℤ))
        (⌊Real.sqrt N * x i⌋ + (M : ℤ))).card) = ∏ _ : Fin N, (2 * M + 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Int.card_Icc]
      omega
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  calc ∑ k ∈ S, (ball (latticeCenter N k) 2).indicator f x
      ≤ ∑ _ ∈ S, f x := Finset.sum_le_sum fun k _ ↦ indicator_le_self _ _ _
    _ = (S.card : ℝ≥0∞) * f x := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (latticeOverlapBound N : ℝ≥0∞) * f x := by rw [hcard]

private lemma lintegral_le_tsum_ball_one {N : ℕ} (hN : 1 ≤ N) {f : ℝ^[N] → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    (∫⁻ x, f x) ≤ ∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 1, f x := by
  have hle : ∀ x : ℝ^[N], f x ≤ ∑' k : Fin N → ℤ, (ball (latticeCenter N k) 1).indicator f x := by
    intro x
    obtain ⟨k₀, hk₀⟩ := exists_mem_ball_latticeCenter hN x
    calc f x = (ball (latticeCenter N k₀) 1).indicator f x := (indicator_of_mem hk₀ f).symm
      _ ≤ ∑' k : Fin N → ℤ, (ball (latticeCenter N k) 1).indicator f x :=
          le_tsum (fun k ↦ (ball (latticeCenter N k) 1).indicator f x) k₀
  calc (∫⁻ x, f x)
      ≤ ∫⁻ x, ∑' k : Fin N → ℤ, (ball (latticeCenter N k) 1).indicator f x := lintegral_mono hle
    _ = ∑' k : Fin N → ℤ, ∫⁻ x, (ball (latticeCenter N k) 1).indicator f x :=
        lintegral_tsum fun k ↦ hf.indicator isOpen_ball.measurableSet
    _ = ∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 1, f x := by
        simp_rw [lintegral_indicator isOpen_ball.measurableSet]

private lemma tsum_lintegral_ball_two_le {N : ℕ} (hN : 1 ≤ N) {f : ℝ^[N] → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    (∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 2, f x) ≤
      (latticeOverlapBound N : ℝ≥0∞) * ∫⁻ x, f x := by
  calc (∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 2, f x)
      = ∑' k : Fin N → ℤ, ∫⁻ x, (ball (latticeCenter N k) 2).indicator f x := by
        simp_rw [lintegral_indicator isOpen_ball.measurableSet]
    _ = ∫⁻ x, ∑' k : Fin N → ℤ, (ball (latticeCenter N k) 2).indicator f x :=
        (lintegral_tsum fun k ↦ hf.indicator isOpen_ball.measurableSet).symm
    _ ≤ ∫⁻ x, (latticeOverlapBound N : ℝ≥0∞) * f x :=
        lintegral_mono (tsum_indicator_ball_two_le hN f)
    _ = (latticeOverlapBound N : ℝ≥0∞) * ∫⁻ x, f x := lintegral_const_mul' _ _ (by simp)

end LatticeCovering

/-! ### Global Sobolev embeddings on `H¹(ℝ^N)` -/

section GlobalSobolev

/-- Pointwise `H¹` energy density `|u(x)|² + ‖∇u(x)‖²` as an `ℝ≥0∞`-valued function. -/
private def jetDensity {N : ℕ} (u : H₀¹(⊤Ω[N])) (x : ℝ^[N]) : ℝ≥0∞ :=
  ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ) + ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)

private lemma aestronglyMeasurable_value_univ {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) volume :=
  (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))).mono_measure
    (by simp only [Opens.coe_top, Measure.restrict_univ]; exact le_rfl)

private lemma aestronglyMeasurable_gradient_univ {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    AEStronglyMeasurable (W1p.gradient (u : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) volume :=
  (Lp.aestronglyMeasurable (W1p.gradient (u : H¹(⊤Ω[N])))).mono_measure
    (by simp only [Opens.coe_top, Measure.restrict_univ]; exact le_rfl)

private lemma aemeasurable_jetDensity {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    AEMeasurable (jetDensity u) volume :=
  ((aestronglyMeasurable_value_univ u).eNorm.pow_const 2).add
    ((aestronglyMeasurable_gradient_univ u).eNorm.pow_const 2)

private lemma lintegral_enorm_sq_eq_ofReal {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Omega : Opens ℝ^[N]} (f : Lp F 2 (volume.restrict (Omega : Set ℝ^[N]))) :
    (∫⁻ x in (Omega : Set ℝ^[N]), ‖f x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal ‖f‖ ^ (2 : ℝ) := by
  have hnorm : ENNReal.ofReal ‖f‖ = eLpNorm f 2 (volume.restrict (Omega : Set ℝ^[N])) := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [hnorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat]
  exact (ennreal_rpow_one_div_mul _ two_ne_zero).symm

private lemma lintegral_jetDensity_eq {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    (∫⁻ x, jetDensity u x) = ENNReal.ofReal ‖u‖ ^ (2 : ℝ) := by
  have hadd : (∫⁻ x, jetDensity u x) =
      (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) +
        (∫⁻ x, ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) :=
    lintegral_add_left' ((aestronglyMeasurable_value_univ u).eNorm.pow_const 2) _
  have hv2 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ (2 : ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      lintegral_enorm_sq_eq_ofReal (W1p.value (u : H¹(⊤Ω[N])))
  have hg2 : (∫⁻ x, ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ (2 : ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      lintegral_enorm_sq_eq_ofReal (W1p.gradient (u : H¹(⊤Ω[N])))
  exact hadd.trans ((congrArg₂ (· + ·) hv2 hg2).trans
    (ennreal_ofReal_sq_add_sq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (W1p0.norm_sq_eq u)))

private lemma lintegral_ball_translate {N : ℕ} (g : ℝ^[N] → ℝ≥0∞) (y : ℝ^[N]) (R : ℝ) :
    (∫⁻ x in ball (0 : ℝ^[N]) R, g (x + y)) = ∫⁻ x in ball y R, g x := by
  rw [← lintegral_indicator isOpen_ball.measurableSet,
    ← lintegral_indicator isOpen_ball.measurableSet]
  have hcomp := (measurePreserving_add_right volume y).lintegral_comp_emb
    (Homeomorph.addRight y).measurableEmbedding ((ball y R).indicator g)
  rw [← hcomp]
  congr 1
  funext x
  by_cases hx : x ∈ ball (0 : ℝ^[N]) R
  · have hxy : x + y ∈ ball y R := by simpa [mem_ball, dist_eq_norm] using hx
    rw [indicator_of_mem hx, indicator_of_mem hxy]
  · have hxy : x + y ∉ ball y R := by simpa [mem_ball, dist_eq_norm] using hx
    rw [indicator_of_notMem hx, indicator_of_notMem hxy]

private lemma lintegral_ball_two_jetDensity_eq {N : ℕ} (u : H₀¹(⊤Ω[N])) (y : ℝ^[N]) :
    let B2 : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) 2, isOpen_ball⟩
    (∫⁻ x in ball y 2, jetDensity u x) =
      ENNReal.ofReal ‖W1p.restrictL (le_top : B2 ≤ ⊤Ω[N])
        ((W1p0.translateUniv (-y) u : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N]))‖ ^ (2 : ℝ) := by
  intro B2
  let v : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-y) u
  let vB : W1p volume B2 2 := W1p.restrictL (le_top : B2 ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N]))
  have hv_ae : W1p.value vB =ᵐ[volume.restrict (ball (0 : ℝ^[N]) 2)]
      fun x ↦ W1p.value (u : H¹(⊤Ω[N])) (x + y) := by
    filter_upwards [W1p.value_restrictL_ae (le_top : B2 ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N])),
      ae_restrict_of_ae (W1p0.value_translateUniv_ae (-y) u)] with x h1 h2
    exact h1.trans (h2.trans (congrArg _ (sub_neg_eq_add x y)))
  have hg_ae : W1p.gradient vB =ᵐ[volume.restrict (ball (0 : ℝ^[N]) 2)]
      fun x ↦ W1p.gradient (u : H¹(⊤Ω[N])) (x + y) := by
    filter_upwards [W1p.gradient_restrictL_ae (le_top : B2 ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N])),
      ae_restrict_of_ae (W1p0.gradient_translateUniv_ae (-y) u)] with x h1 h2
    exact h1.trans (h2.trans (congrArg _ (sub_neg_eq_add x y)))
  have hv_int : (∫⁻ x in ball y 2, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal ‖W1p.value vB‖ ^ (2 : ℝ) :=
    ((lintegral_congr_ae (hv_ae.mono fun _ hx ↦ congrArg (fun t ↦ ‖t‖ₑ ^ (2 : ℝ)) hx)).trans
      (lintegral_ball_translate (fun x ↦ ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) y 2)).symm.trans
      (lintegral_enorm_sq_eq_ofReal (W1p.value vB))
  have hg_int : (∫⁻ x in ball y 2, ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal ‖W1p.gradient vB‖ ^ (2 : ℝ) :=
    ((lintegral_congr_ae (hg_ae.mono fun _ hx ↦ congrArg (fun t ↦ ‖t‖ₑ ^ (2 : ℝ)) hx)).trans
      (lintegral_ball_translate
        (fun x ↦ ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) y 2)).symm.trans
      (lintegral_enorm_sq_eq_ofReal (W1p.gradient vB))
  have hadd : (∫⁻ x in ball y 2, jetDensity u x) =
      (∫⁻ x in ball y 2, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) +
        (∫⁻ x in ball y 2, ‖W1p.gradient (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) :=
    lintegral_add_left'
      (((aestronglyMeasurable_value_univ u).eNorm.mono_measure Measure.restrict_le_self).pow_const
        2)
      _
  exact hadd.trans ((congrArg₂ (· + ·) hv_int hg_int).trans
    (ennreal_ofReal_sq_add_sq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq vB)))

private lemma exists_ball_subcritical_eLpNorm_le {N : ℕ} {r : ℝ}
    (hr2 : 2 ≤ r) (hgap : (2 : ℝ)⁻¹ - r⁻¹ < (N : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ (y : ℝ^[N]) (u : H₀¹(⊤Ω[N])),
      (∫⁻ x in ball y 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) ^ (1 / r) ≤
        C * (∫⁻ x in ball y 2, jetDensity u x) ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  let B2 : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) 2, isOpen_ball⟩
  have hcl : closure (ball (0 : ℝ^[N]) 1) ⊆ (B2 : Set ℝ^[N]) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hcmp : IsCompact (closure (ball (0 : ℝ^[N]) 1)) :=
    (isCompact_closedBall (0 : ℝ^[N]) 1).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hgap' : ((2 : ℝ≥0) : ℝ)⁻¹ - ((r.toNNReal : ℝ≥0) : ℝ)⁻¹ <
      (Module.finrank ℝ ℝ^[N] : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin, Real.coe_toNNReal r hr0.le]
    simpa using hgap
  have hqs : (2 : ℝ≥0) ≤ r.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0.le]; exact hr2
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_subcritical_gain (μ := volume) (Ω := B2)
    (q := 2) (s := r.toNNReal) hqs hgap' hcmp hcl
  refine ⟨C, fun y u ↦ ?_⟩
  let v : H₀¹(⊤Ω[N]) := W1p0.translateUniv (-y) u
  let vB : W1p volume B2 2 := W1p.restrictL (le_top : B2 ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N]))
  have hsub : ball (0 : ℝ^[N]) 1 ⊆ (B2 : Set ℝ^[N]) := ball_subset_ball (by norm_num)
  have hv_ae : W1p.value vB =ᵐ[volume.restrict (ball (0 : ℝ^[N]) 1)]
      fun x ↦ W1p.value (u : H¹(⊤Ω[N])) (x + y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (W1p.value_restrictL_ae (le_top : B2 ≤ ⊤Ω[N]) (v : H¹(⊤Ω[N]))),
      ae_restrict_of_ae (W1p0.value_translateUniv_ae (-y) u)] with x h1 h2
    exact h1.trans (h2.trans (congrArg _ (sub_neg_eq_add x y)))
  have hvB_m : AEStronglyMeasurable (W1p.value vB : ℝ^[N] → ℝ)
      (volume.restrict (ball (0 : ℝ^[N]) 1)) :=
    (Lp.aestronglyMeasurable (W1p.value vB)).mono_measure (Measure.restrict_mono_set volume hsub)
  have hlhs : (∫⁻ x in ball y 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) ^ (1 / r) =
      eLpNorm (W1p.value vB) (r.toNNReal : ℝ≥0∞) (volume.restrict (ball (0 : ℝ^[N]) 1)) := by
    have hne0 : (r.toNNReal : ℝ≥0∞) ≠ 0 := by simp [(Real.toNNReal_pos.mpr hr0).ne']
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.coe_ne_top hvB_m
    have hcoe : ((r.toNNReal : ℝ≥0∞)).toReal = r := by
      rw [ENNReal.coe_toReal, Real.coe_toNNReal r hr0.le]
    rw [hcoe] at heq
    have hint := (lintegral_congr_ae (hv_ae.mono fun _ hx ↦ congrArg (fun t ↦ ‖t‖ₑ ^ r) hx)).trans
      (lintegral_ball_translate (fun x ↦ ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) y 1)
    exact (congrArg (· ^ (1 / r)) hint.symm).trans heq.symm
  have hrhs : (∫⁻ x in ball y 2, jetDensity u x) ^ (1 / 2 : ℝ) = ‖vB‖ₑ := by
    have hjet : (∫⁻ x in ball y 2, jetDensity u x) = ENNReal.ofReal ‖vB‖ ^ (2 : ℝ) :=
      lintegral_ball_two_jetDensity_eq u y
    exact (congrArg (· ^ (1 / 2 : ℝ)) hjet).trans
      ((ennreal_rpow_mul_one_div _ two_ne_zero).trans (ofReal_norm vB))
  exact hlhs.trans_le ((hC vB).trans_eq (congrArg ((C : ℝ≥0∞) * ·) hrhs.symm))

/-- **Unified global subcritical Sobolev embedding on `H¹(ℝ^N)`**: for every `N ≥ 1` and every
exponent `2 ≤ r < ∞` with `1 / 2 - 1 / r < 1 / N`, there is a constant `C` such that
`eLpNorm (W1p.value u) (ofReal r) volume ≤ C * ofReal ‖u‖` for all `u ∈ H¹(ℝ^N)`. -/
theorem exists_global_subcritical_eLpNorm_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr2 : 2 ≤ r) (hgap : (2 : ℝ)⁻¹ - r⁻¹ < (N : ℝ)⁻¹) :
    ∃ C : ℝ≥0, ∀ u : H₀¹(⊤Ω[N]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal r) volume ≤
        C * ENNReal.ofReal ‖u‖ := by
  have hr0 : 0 < r := by linarith
  obtain ⟨C₀, hC₀⟩ := exists_ball_subcritical_eLpNorm_le hr2 hgap
  let M : ℝ≥0∞ := latticeOverlapBound N
  let K : ℝ≥0 := C₀ * (M ^ (1 / r)).toNNReal
  refine ⟨K, fun u ↦ ?_⟩
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have heLp : eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal r) volume =
      (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) ^ (1 / r) := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 ENNReal.ofReal_ne_top
      (aestronglyMeasurable_value_univ u)
    rwa [ENNReal.toReal_ofReal hr0.le] at h
  have hval_m : AEMeasurable (fun x ↦ ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) volume :=
    (aestronglyMeasurable_value_univ u).eNorm.pow_const r
  have hball : ∀ k : Fin N → ℤ,
      (∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) ≤
        (C₀ : ℝ≥0∞) ^ r * ENNReal.ofReal ‖u‖ ^ (r - 2) *
          ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x := fun k ↦
    ennreal_subcrit_ball_alg hr2 (hC₀ (latticeCenter N k) u)
      ((setLIntegral_le_lintegral _ _).trans_eq (lintegral_jetDensity_eq u))
  have htot : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r) ≤
      (C₀ : ℝ≥0∞) ^ r * ENNReal.ofReal ‖u‖ ^ (r - 2) * (M * ENNReal.ofReal ‖u‖ ^ (2 : ℝ)) := by
    have h1 := (lintegral_le_tsum_ball_one hN hval_m).trans (tsum_le_tsum hball)
    have h2 : (∑' k : Fin N → ℤ, (C₀ : ℝ≥0∞) ^ r * ENNReal.ofReal ‖u‖ ^ (r - 2) *
          ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x) =
        (C₀ : ℝ≥0∞) ^ r * ENNReal.ofReal ‖u‖ ^ (r - 2) *
          ∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x :=
      ENNReal.tsum_mul_left
    have h3 : (∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x) ≤
        M * ENNReal.ofReal ‖u‖ ^ (2 : ℝ) :=
      (tsum_lintegral_ball_two_le hN (aemeasurable_jetDensity u)).trans_eq
        (congrArg (M * ·) (lintegral_jetDensity_eq u))
    exact (h1.trans_eq h2).trans (mul_le_mul' le_rfl h3)
  have hMfin : M ^ (1 / r) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp [M])
  have hKeq : (C₀ : ℝ≥0∞) * ((M ^ (1 / r)).toNNReal : ℝ≥0∞) = (K : ℝ≥0∞) := by simp [K]
  exact heLp.trans_le ((ennreal_subcrit_tot_alg hr2 hMfin htot).trans_eq
    (congrArg (· * ENNReal.ofReal ‖u‖) hKeq))

/-- Global `L^r(ℝ^N)` membership for `H¹(ℝ^N)` at every finite subcritical exponent. -/
theorem memLp_value_of_subcritical_gain {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr2 : 2 ≤ r) (hgap : (2 : ℝ)⁻¹ - r⁻¹ < (N : ℝ)⁻¹) (u : H₀¹(⊤Ω[N])) :
    MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal r) volume := by
  obtain ⟨C, hC⟩ := exists_global_subcritical_eLpNorm_le hN hr2 hgap
  exact (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (by linarith))).mpr
    ((hC u).trans_lt (by finiteness))

/-- An energy-subcritical pair `(N, p)` satisfies the subcritical Sobolev gain `1/2 - 1/p < 1/N`. -/
theorem IsEnergySubcritical.subcritical_gain {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) :
    (2 : ℝ)⁻¹ - p⁻¹ < (N : ℝ)⁻¹ := by
  rcases isEnergySubcritical_iff.mp hp with ⟨hN, hp2, hcrit⟩
  have hp0 : 0 < p := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hN3 : 3 ≤ N
  · have hlt := hcrit hN3
    rw [sobolevCriticalExp_def] at hlt
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
      have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3
      linarith
    have hmul : p * ((N : ℝ) - 2) < 2 * (N : ℝ) := (lt_div_iff₀ hN2).mp hlt
    have h1 : (2 : ℝ)⁻¹ - p⁻¹ = (p - 2) / (2 * p) := by field_simp [hp0.ne']
    rw [h1, div_lt_iff₀ (by positivity)]
    have h2 : (N : ℝ)⁻¹ * (2 * p) = 2 * p / N := by ring
    rw [h2, lt_div_iff₀ hNpos]
    linarith
  · have hNle2 : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
    have hhalf : (2 : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hNpos hNle2
    linarith [inv_pos.mpr hp0]

private lemma lintegral_enorm_rpow_eq_ofReal_integral {N : ℕ} {p : ℝ} (hp0 : 0 < p)
    {u : H₀¹(⊤Ω[N])} (hint : Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume) :
    (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ p) =
      ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]

private lemma ennreal_sobolev_rpow_alg {I C u : ℝ} {p : ℝ} (hp0 : 0 < p) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (h : ENNReal.ofReal I ^ (1 / p) ≤ ENNReal.ofReal C * ENNReal.ofReal u) :
    I ≤ C ^ p * u ^ p := by
  have h1 := ENNReal.rpow_le_rpow h hp0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.ofReal_rpow_of_nonneg hC hp0.le, ENNReal.ofReal_rpow_of_nonneg hu hp0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC p)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- Global `L^p(ℝ^N)` integrability and Sobolev norm bound for every energy-subcritical `(N, p)`. -/
theorem exists_global_sobolev_rpow_le {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H₀¹(⊤Ω[N]),
      MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal p) volume ∧
      Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume ∧
      (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤ C * ‖u‖ ^ p := by
  have hN : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := by linarith
  obtain ⟨C₀, hC₀⟩ := exists_global_subcritical_eLpNorm_le hN hp2.le hp.subcritical_gain
  refine ⟨(C₀ : ℝ) ^ p, Real.rpow_nonneg C₀.coe_nonneg p, fun u ↦ ?_⟩
  have hmem : MemLp (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal p) volume :=
    (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp0)).mpr
      ((hC₀ u).trans_lt (by finiteness))
  have hint : Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  refine ⟨hmem, hint, ?_⟩
  have heLp : eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ^ (1 / p) := by
    have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_value_univ u)
    rw [ENNReal.toReal_ofReal hp0.le] at h
    exact h.trans (congrArg (· ^ (1 / p)) (lintegral_enorm_rpow_eq_ofReal_integral hp0 hint))
  have hle : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (C₀ : ℝ) * ENNReal.ofReal ‖u‖ :=
    heLp.symm.trans_le ((hC₀ u).trans_eq (congrArg (· * ENNReal.ofReal ‖u‖)
      ENNReal.ofReal_coe_nnreal.symm))
  exact ennreal_sobolev_rpow_alg hp0 C₀.coe_nonneg (norm_nonneg u) hle

private lemma critical_exp_inv_add_eq {N : ℕ} (hN : 3 ≤ N) :
    (ENNReal.ofReal (sobolevCriticalExp N))⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hcrit_pos : 0 < sobolevCriticalExp N := by
    rw [sobolevCriticalExp_def]; positivity
  rw [finrank_euclideanSpace_fin]
  have h1 : (ENNReal.ofReal (sobolevCriticalExp N))⁻¹ =
      ENNReal.ofReal ((sobolevCriticalExp N)⁻¹) :=
    (ENNReal.ofReal_inv_of_pos hcrit_pos).symm
  have h2 : ((N : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast]; exact (ENNReal.ofReal_inv_of_pos hNpos).symm
  have h3 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_ofNat]; exact (ENNReal.ofReal_inv_of_pos zero_lt_two).symm
  rw [h1, h2, h3, ← ENNReal.ofReal_add (inv_nonneg.mpr hcrit_pos.le) (inv_nonneg.mpr hNpos.le)]
  congr 1
  rw [sobolevCriticalExp_def]
  field_simp [hNpos.ne', hN2.ne']
  ring

/-- Global critical Sobolev embedding `H¹(ℝ^N) ↪ L^{2*(N)}(ℝ^N)` for `N ≥ 3`. -/
theorem exists_global_critical_eLpNorm_le {N : ℕ} (hN : 3 ≤ N) :
    ∃ C : ℝ≥0, ∀ u : H₀¹(⊤Ω[N]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal (sobolevCriticalExp N)) volume ≤
        C * ENNReal.ofReal ‖u‖ := by
  let pstar : ℝ≥0∞ := ENNReal.ofReal (sobolevCriticalExp N)
  have hexp : pstar⁻¹ + (Module.finrank ℝ ℝ^[N] : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    critical_exp_inv_add_eq hN
  have : Fact (1 ≤ pstar) := ⟨one_le_of_inv_add_eq_inv hexp⟩
  let S : W1p volume ⊤Ω[N] 2 →L[ℝ] Lp ℝ pstar (volume.restrict (⊤Ω[N] : Set ℝ^[N])) :=
    W1p.sobolevEmbeddingTopL (E := ℝ^[N]) (mu := volume) (p := 2) (pstar := pstar)
      ENNReal.ofReal_ne_top hexp
  refine ⟨‖S‖₊, fun u ↦ ?_⟩
  have hcoe := W1p.coeFn_sobolevEmbeddingTopL (E := ℝ^[N]) (mu := volume) (p := 2)
    (pstar := pstar) ENNReal.ofReal_ne_top hexp (u : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at hcoe
  have h1 : eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) pstar volume =
      eLpNorm (S (u : H¹(⊤Ω[N]))) pstar volume := (eLpNorm_congr_ae hcoe).symm
  have h2 : eLpNorm (S (u : H¹(⊤Ω[N]))) pstar volume = ENNReal.ofReal ‖S (u : H¹(⊤Ω[N]))‖ := by
    have hdef : ‖S (u : H¹(⊤Ω[N]))‖ = (eLpNorm (S (u : H¹(⊤Ω[N]))) pstar volume).toReal := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.norm_def (S (u : H¹(⊤Ω[N])))
    have hfin : eLpNorm (S (u : H¹(⊤Ω[N]))) pstar volume ≠ ∞ := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.eLpNorm_ne_top (S (u : H¹(⊤Ω[N])))
    exact (ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal hdef.symm)
  have h3 : ENNReal.ofReal ‖S (u : H¹(⊤Ω[N]))‖ ≤ (‖S‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖u‖ := by
    have hle : ‖S (u : H¹(⊤Ω[N]))‖ ≤ ‖S‖ * ‖u‖ := by
      simpa only [Submodule.norm_coe] using S.le_opNorm (u : H¹(⊤Ω[N]))
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq
      ((ENNReal.ofReal_mul (norm_nonneg S)).trans
        (congrArg (· * ENNReal.ofReal ‖u‖) (by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal])))
  exact (h1.trans h2).trans_le h3

/-- Global Morrey `L^∞` embedding `H¹(ℝ^1) ↪ L^∞(ℝ^1)` in dimension `N = 1`. -/
theorem exists_global_morrey_eLpNorm_top_le :
    ∃ C : ℝ≥0, ∀ u : H₀¹(⊤Ω[1]),
      eLpNorm (W1p.value (u : H¹(⊤Ω[1]))) ∞ volume ≤ C * ENNReal.ofReal ‖u‖ := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h12 : (Module.finrank ℝ ℝ^[1] : ℝ≥0) < (2 : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  let H := W1p.morreyEmbedding (E := ℝ^[1]) (mu := volume) (p := (2 : ℝ≥0)) h12
  refine ⟨‖H‖₊, fun u ↦ ?_⟩
  have h1 : eLpNorm (W1p.value (u : H¹(⊤Ω[1]))) ∞ volume =
      eLpNorm (H (u : H¹(⊤Ω[1]))) ∞ volume :=
    eLpNorm_congr_ae (W1p.value_ae_eq_morreyEmbedding h12 (u : H¹(⊤Ω[1])))
  have h2 : eLpNorm (H (u : H¹(⊤Ω[1]))) ∞ volume ≤
      ENNReal.ofReal ‖(H (u : H¹(⊤Ω[1]))).toBoundedContinuousFunction‖ := by
    have hb := eLpNorm_le_of_ae_bound (p := ∞) (μ := volume)
      (H (u : H¹(⊤Ω[1]))).toBoundedContinuousFunction.continuous.aestronglyMeasurable
      (.of_forall fun x ↦
        (H (u : H¹(⊤Ω[1]))).toBoundedContinuousFunction.norm_coe_le_norm x)
    have he : ((H (u : H¹(⊤Ω[1]))).toBoundedContinuousFunction : ℝ^[1] → ℝ) =
        H (u : H¹(⊤Ω[1])) := by
      funext x; exact HolderSpace.toBoundedContinuousFunction_apply _ _
    rw [he] at hb
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hb
  have h3 : ‖(H (u : H¹(⊤Ω[1]))).toBoundedContinuousFunction‖ ≤ ‖H‖ * ‖u‖ :=
    (HolderSpace.norm_toBoundedContinuousFunction_le _).trans
      ((H.le_opNorm (u : H¹(⊤Ω[1]))).trans_eq (congrArg (‖H‖ * ·) (Submodule.norm_coe u)))
  have h4 : ENNReal.ofReal ‖(H (u : H¹(⊤Ω[1]))).toBoundedContinuousFunction‖ ≤
      (‖H‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖u‖ :=
    (ENNReal.ofReal_le_ofReal h3).trans_eq
      ((ENNReal.ofReal_mul (norm_nonneg H)).trans
        (congrArg (· * ENNReal.ofReal ‖u‖) (by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal])))
  exact h1.trans_le (h2.trans h4)

end GlobalSobolev

/-! ### Lions's vanishing lemma on `ℝ^N` -/

section LionsVanishing

private lemma lintegral_rpow_interpolation {N : ℕ} {μ : Measure ℝ^[N]} {f : ℝ^[N] → ℝ≥0∞}
    (hf : AEMeasurable f μ) {r₁ p r₂ : ℝ} (hr₁ : 0 < r₁) (h1 : r₁ < p) (h2 : p < r₂) :
    (∫⁻ x, f x ^ p ∂μ) ≤
      (∫⁻ x, f x ^ r₁ ∂μ) ^ ((r₂ - p) / (r₂ - r₁)) *
        (∫⁻ x, f x ^ r₂ ∂μ) ^ ((p - r₁) / (r₂ - r₁)) := by
  have hd : 0 < r₂ - r₁ := by linarith
  let a : ℝ := (r₂ - r₁) / (r₂ - p)
  let b : ℝ := (r₂ - r₁) / (p - r₁)
  have ha : 1 < a := (one_lt_div (by linarith)).mpr (by linarith)
  have hb : 1 < b := (one_lt_div (by linarith)).mpr (by linarith)
  have hconj : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha, ?_⟩
    simp only [a, b, inv_div]
    field_simp [hd.ne']
    ring
  have hsplit : ∀ x, f x ^ p = (f x ^ (r₁ / a)) * (f x ^ (r₂ / b)) := by
    intro x
    rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg hr₁.le (by linarith))
      (div_nonneg (by linarith) (by linarith))]
    congr 1
    simp only [a, b, div_div_eq_mul_div]
    field_simp [hd.ne']
    ring
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hf.pow_const (r₁ / a))
    (hf.pow_const (r₂ / b))
  have ha_ne : a ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := by linarith
  have hlhs : (∫⁻ x, f x ^ p ∂μ) =
      ∫⁻ x, ((fun y ↦ f y ^ (r₁ / a)) * (fun y ↦ f y ^ (r₂ / b))) x ∂μ :=
    lintegral_congr hsplit
  rw [hlhs]
  refine hle.trans_eq ?_
  have hfa : (fun x ↦ (f x ^ (r₁ / a)) ^ a) = fun x ↦ f x ^ r₁ :=
    funext fun x ↦ ennreal_rpow_div_mul (f x) ha_ne
  have hfb : (fun x ↦ (f x ^ (r₂ / b)) ^ b) = fun x ↦ f x ^ r₂ :=
    funext fun x ↦ ennreal_rpow_div_mul (f x) hb_ne
  rw [hfa, hfb]
  have ha_inv : 1 / a = (r₂ - p) / (r₂ - r₁) := by simp [a]
  have hb_inv : 1 / b = (p - r₁) / (r₂ - r₁) := by simp [b]
  rw [ha_inv, hb_inv]

/-- Core Lions estimate at the canonical intermediate exponent `r₀ = 2 + 2 / (N + 1)`:
`∫ |u|^{r₀} ≤ C * m^{1 / (N + 1)} * ‖u‖²` whenever `∫_{B_1(y)} u² ≤ m` for all `y`. -/
private lemma exists_lions_base_bound {N : ℕ} (hN : 1 ≤ N) :
    let r₀ : ℝ := 2 + 2 / ((N : ℝ) + 1)
    let θ₀ : ℝ := 1 / ((N : ℝ) + 1)
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (u : H₀¹(⊤Ω[N])) (m : ℝ≥0∞),
      (∀ y : ℝ^[N], ∫⁻ x in ball y 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ) ≤ m) →
      (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ≤
        C * m ^ θ₀ * ENNReal.ofReal ‖u‖ ^ (2 : ℝ) := by
  intro r₀ θ₀
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let s : ℝ := 2 + 2 / (N : ℝ)
  have hs2 : 2 < s := by dsimp [s]; linarith [div_pos two_pos hNpos]
  have hs0 : 0 < s := by linarith
  have hs_gap : (2 : ℝ)⁻¹ - s⁻¹ < (N : ℝ)⁻¹ :=
    (isEnergySubcritical_two_add_two_div hN).subcritical_gain
  obtain ⟨C₀, hC₀⟩ := exists_ball_subcritical_eLpNorm_le hs2.le hs_gap
  let a : ℝ := s / (s - 2)
  let b : ℝ := s / 2
  have ha : 1 < a := (one_lt_div (by linarith)).mpr (by linarith)
  have hb : 1 < b := (one_lt_div zero_lt_two).mpr hs2
  have ha_ne : a ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := by linarith
  have hconj : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨ha, ?_⟩
    simp only [a, b, inv_div]
    field_simp [hs0.ne']
    ring
  have hinv_a : 1 / a = θ₀ := by
    dsimp [a, s, θ₀]; field_simp [hNpos.ne']; ring
  have hb2 : (1 / s) * 2 = 1 / b := by simp [b]; ring
  have hr₀_eq : 2 / a + s / b = r₀ := by
    dsimp [a, b, s, r₀]; field_simp [hNpos.ne']; ring
  refine ⟨(C₀ : ℝ≥0∞) ^ (2 : ℝ) * (latticeOverlapBound N : ℝ≥0∞), by finiteness, fun u m hm ↦ ?_⟩
  have hval_m : AEMeasurable (fun x ↦ ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ) volume :=
    (aestronglyMeasurable_value_univ u).eNorm
  have hball : ∀ k : Fin N → ℤ,
      (∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ≤
        m ^ θ₀ * (C₀ : ℝ≥0∞) ^ (2 : ℝ) *
          ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x := by
    intro k
    have hsplit : ∀ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀ =
        ((fun y ↦ ‖W1p.value (u : H¹(⊤Ω[N])) y‖ₑ ^ (2 / a)) *
          (fun y ↦ ‖W1p.value (u : H¹(⊤Ω[N])) y‖ₑ ^ (s / b))) x := fun x ↦
      (congrArg (‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ ·) hr₀_eq.symm).trans
        (ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity))
    have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (ball (latticeCenter N k) 1)) hconj
      ((hval_m.mono_measure Measure.restrict_le_self).pow_const (2 / a))
      ((hval_m.mono_measure Measure.restrict_le_self).pow_const (s / b))
    have hfa : (∫⁻ x in ball (latticeCenter N k) 1,
          (‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 / a)) ^ a) =
        ∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun x ↦ ennreal_rpow_div_mul _ ha_ne
    have hfb : (∫⁻ x in ball (latticeCenter N k) 1,
          (‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (s / b)) ^ b) =
        ∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ s :=
      lintegral_congr fun x ↦ ennreal_rpow_div_mul _ hb_ne
    have hhold : (∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ≤
        (∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ (1 / a) *
          (∫⁻ x in ball (latticeCenter N k) 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ s) ^ (1 / b) :=
      (lintegral_congr hsplit).trans_le (hle.trans_eq
        (congrArg₂ (fun x y : ℝ≥0∞ ↦ x ^ (1 / a) * y ^ (1 / b)) hfa hfb))
    exact ennreal_lions_ball_alg hs0 (by dsimp [θ₀]; positivity) hinv_a hb2 hhold
      (hm (latticeCenter N k)) (hC₀ (latticeCenter N k) u)
  have h1 := (lintegral_le_tsum_ball_one hN (hval_m.pow_const r₀)).trans (tsum_le_tsum hball)
  have h2 : (∑' k : Fin N → ℤ, m ^ θ₀ * (C₀ : ℝ≥0∞) ^ (2 : ℝ) *
        ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x) =
      m ^ θ₀ * (C₀ : ℝ≥0∞) ^ (2 : ℝ) *
        ∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x :=
    ENNReal.tsum_mul_left
  have h3 : (∑' k : Fin N → ℤ, ∫⁻ x in ball (latticeCenter N k) 2, jetDensity u x) ≤
      (latticeOverlapBound N : ℝ≥0∞) * ENNReal.ofReal ‖u‖ ^ (2 : ℝ) :=
    (tsum_lintegral_ball_two_le hN (aemeasurable_jetDensity u)).trans_eq
      (congrArg ((latticeOverlapBound N : ℝ≥0∞) * ·) (lintegral_jetDensity_eq u))
  exact ennreal_lions_tot_alg ((h1.trans_eq h2).trans (mul_le_mul' le_rfl h3))

private lemma lintegral_ball_sq_le_of_setIntegral {N : ℕ} (u : H₀¹(⊤Ω[N])) {m : ℝ}
    (hball : ∀ y : ℝ^[N], ∫ x in ball y 1, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 ≤ m)
    (y : ℝ^[N]) :
    (∫⁻ x in ball y 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal m := by
  have hsq_int : IntegrableOn (fun x ↦ (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) (ball y 1) volume := by
    have hmem := Lp.memLp (W1p.value (u : H¹(⊤Ω[N])))
    simp only [Opens.coe_top, Measure.restrict_univ] at hmem
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq.integrableOn
  have hl : (∫⁻ x in ball y 1, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
      ENNReal.ofReal (∫ x in ball y 1, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_two, sq_abs]
  exact hl.trans_le (ENNReal.ofReal_le_ofReal (hball y))

private lemma exists_lions_vanishing_bound_lt {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {M : ℝ} (hM : 0 ≤ M) (hlt : p < 2 + 2 / ((N : ℝ) + 1)) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ ∀ (u : H₀¹(⊤Ω[N])) (m : ℝ),
      ‖u‖ ≤ M → 0 ≤ m →
      (∀ y : ℝ^[N], ∫ x in ball y 1, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 ≤ m) →
      (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤ C * m ^ θ := by
  have hN : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := by linarith
  let r₀ : ℝ := 2 + 2 / ((N : ℝ) + 1)
  let θ₀ : ℝ := 1 / ((N : ℝ) + 1)
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  obtain ⟨C₀, hC₀fin, hbase⟩ := exists_lions_base_bound hN
  obtain ⟨_, _, hglob⟩ := exists_global_sobolev_rpow_le hp
  let α : ℝ := (r₀ - p) / (r₀ - 2)
  let β : ℝ := (p - 2) / (r₀ - 2)
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hβ : 0 < β := div_pos (by linarith) (by linarith)
  let K : ℝ≥0∞ := (ENNReal.ofReal M ^ (2 : ℝ)) ^ α * (C₀ * ENNReal.ofReal M ^ (2 : ℝ)) ^ β
  refine ⟨K.toReal, θ₀ * β, ENNReal.toReal_nonneg, mul_pos hθ₀_pos hβ, fun u m huM hm hball ↦ ?_⟩
  have hL2 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal M ^ (2 : ℝ) := by
    have hv : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal ‖W1p.value (u : H¹(⊤Ω[N]))‖ ^ (2 : ℝ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        lintegral_enorm_sq_eq_ofReal (W1p.value (u : H¹(⊤Ω[N])))
    have hvle : ‖W1p.value (u : H¹(⊤Ω[N]))‖ ≤ M :=
      (W1p.norm_value_le (u : H¹(⊤Ω[N]))).trans (by simpa only [Submodule.norm_coe] using huM)
    exact hv.trans_le (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hvle) (by norm_num))
  have hLr0 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ≤
      C₀ * ENNReal.ofReal M ^ (2 : ℝ) * ENNReal.ofReal m ^ θ₀ :=
    ennreal_lions_r0_step (hbase u (ENNReal.ofReal m) (lintegral_ball_sq_le_of_setIntegral u hball))
      (ENNReal.ofReal_le_ofReal huM)
  have hintp : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
      (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ (2 : ℝ)) ^ α *
        (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ^ β :=
    (lintegral_enorm_rpow_eq_ofReal_integral hp0 (hglob u).2.1).symm.trans_le
      (lintegral_rpow_interpolation (aestronglyMeasurable_value_univ u).eNorm zero_lt_two hp2 hlt)
  have hKfin : K ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα.le
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    (ENNReal.rpow_ne_top_of_nonneg hβ.le
      (ENNReal.mul_ne_top hC₀fin
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)))
  have hbound : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
      ENNReal.ofReal (K.toReal * m ^ (θ₀ * β)) := by
    have hmul := mul_le_mul' (ENNReal.rpow_le_rpow hL2 hα.le) (ENNReal.rpow_le_rpow hLr0 hβ.le)
    refine (hintp.trans hmul).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKfin,
      ← ENNReal.ofReal_rpow_of_nonneg hm (mul_pos hθ₀_pos hβ).le,
      ENNReal.mul_rpow_of_nonneg _ _ hβ.le, ← ENNReal.rpow_mul (ENNReal.ofReal m), ← mul_assoc]
  have _ := hM
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg hm _))).mp hbound

private lemma exists_lions_vanishing_bound_gt {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {M : ℝ} (hM : 0 ≤ M) (hgt : 2 + 2 / ((N : ℝ) + 1) < p) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ ∀ (u : H₀¹(⊤Ω[N])) (m : ℝ),
      ‖u‖ ≤ M → 0 ≤ m →
      (∀ y : ℝ^[N], ∫ x in ball y 1, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 ≤ m) →
      (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤ C * m ^ θ := by
  have hN : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := by linarith
  let r₀ : ℝ := 2 + 2 / ((N : ℝ) + 1)
  let θ₀ : ℝ := 1 / ((N : ℝ) + 1)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  obtain ⟨C₀, hC₀fin, hbase⟩ := exists_lions_base_bound hN
  obtain ⟨_, _, hglob⟩ := exists_global_sobolev_rpow_le hp
  let s₁ : ℝ := if 3 ≤ N then (p + sobolevCriticalExp N) / 2 else p + 1
  have hs₁_gt : p < s₁ := by
    dsimp [s₁]
    split_ifs with h3
    · linarith [(isEnergySubcritical_iff.mp hp).2.2 h3]
    · linarith
  have hs₁_sub : IsEnergySubcritical N s₁ := by
    rw [isEnergySubcritical_iff]
    refine ⟨hN, hp2.trans hs₁_gt, fun h3 ↦ ?_⟩
    simp only [s₁, h3, ↓reduceIte]
    linarith [(isEnergySubcritical_iff.mp hp).2.2 h3]
  have hs₁_pos : 0 < s₁ := by linarith
  obtain ⟨C₁, hC₁⟩ := exists_global_subcritical_eLpNorm_le hN
    (hp2.trans hs₁_gt).le hs₁_sub.subcritical_gain
  let α : ℝ := (s₁ - p) / (s₁ - r₀)
  let β : ℝ := (p - r₀) / (s₁ - r₀)
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hβ : 0 < β := div_pos (by linarith) (by linarith)
  let K : ℝ≥0∞ :=
    (C₀ * ENNReal.ofReal M ^ (2 : ℝ)) ^ α * ((C₁ : ℝ≥0∞) * ENNReal.ofReal M) ^ (s₁ * β)
  refine ⟨K.toReal, θ₀ * α, ENNReal.toReal_nonneg, mul_pos hθ₀_pos hα, fun u m huM hm hball ↦ ?_⟩
  have hLr0 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ≤
      C₀ * ENNReal.ofReal M ^ (2 : ℝ) * ENNReal.ofReal m ^ θ₀ :=
    ennreal_lions_r0_step (hbase u (ENNReal.ofReal m) (lintegral_ball_sq_le_of_setIntegral u hball))
      (ENNReal.ofReal_le_ofReal huM)
  have hLs1 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ s₁) ≤
      ((C₁ : ℝ≥0∞) * ENNReal.ofReal M) ^ s₁ := by
    have heLp : eLpNorm (W1p.value (u : H¹(⊤Ω[N]))) (ENNReal.ofReal s₁) volume =
        (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ s₁) ^ (1 / s₁) := by
      have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs₁_pos).ne'
        ENNReal.ofReal_ne_top (aestronglyMeasurable_value_univ u)
      rwa [ENNReal.toReal_ofReal hs₁_pos.le] at h
    have h1 : (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ s₁) ^ (1 / s₁) ≤
        (C₁ : ℝ≥0∞) * ENNReal.ofReal M :=
      heLp.symm.trans_le ((hC₁ u).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal huM)))
    exact (ennreal_rpow_one_div_mul _ hs₁_pos.ne').symm.trans_le
      (ENNReal.rpow_le_rpow h1 hs₁_pos.le)
  have hintp : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤
      (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ r₀) ^ α *
        (∫⁻ x, ‖W1p.value (u : H¹(⊤Ω[N])) x‖ₑ ^ s₁) ^ β :=
    (lintegral_enorm_rpow_eq_ofReal_integral hp0 (hglob u).2.1).symm.trans_le
      (lintegral_rpow_interpolation (aestronglyMeasurable_value_univ u).eNorm hr₀_pos hgt hs₁_gt)
  have _ := hM
  exact ennreal_ofReal_le_of_interp_gt hC₀fin ENNReal.coe_ne_top hm hs₁_pos hα hβ hθ₀_pos rfl
    hintp hLr0 hLs1

/-- Quantitative Lions vanishing inequality on `H¹(ℝ^N)`: on any bounded ball `‖u‖ ≤ M`,
`∫ |u|^p ≤ C * m ^ θ` for some `θ > 0` whenever `∫_{B_1(y)} u² ≤ m` for every `y ∈ ℝ^N`. -/
theorem exists_lions_vanishing_bound {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ ∀ (u : H₀¹(⊤Ω[N])) (m : ℝ),
      ‖u‖ ≤ M → 0 ≤ m →
      (∀ y : ℝ^[N], ∫ x in ball y 1, (W1p.value (u : H¹(⊤Ω[N])) x) ^ 2 ≤ m) →
      (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ p) ≤ C * m ^ θ := by
  rcases lt_trichotomy p (2 + 2 / ((N : ℝ) + 1)) with hlt | rfl | hgt
  · exact exists_lions_vanishing_bound_lt hp hM hlt
  · have hN : 1 ≤ N := (isEnergySubcritical_iff.mp hp).1
    have hp0 : 0 < 2 + 2 / ((N : ℝ) + 1) := by positivity
    let θ₀ : ℝ := 1 / ((N : ℝ) + 1)
    have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
    obtain ⟨C₀, hC₀fin, hbase⟩ := exists_lions_base_bound hN
    obtain ⟨_, _, hglob⟩ := exists_global_sobolev_rpow_le hp
    let K : ℝ≥0∞ := C₀ * ENNReal.ofReal M ^ (2 : ℝ)
    have hKfin : K ≠ ∞ := ENNReal.mul_ne_top hC₀fin
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    refine ⟨K.toReal, θ₀, ENNReal.toReal_nonneg, hθ₀_pos, fun u m huM hm hball ↦ ?_⟩
    have hLr0 : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 2 / ((N : ℝ) + 1))) ≤
        K * ENNReal.ofReal m ^ θ₀ :=
      (lintegral_enorm_rpow_eq_ofReal_integral hp0 (hglob u).2.1).symm.trans_le
        (ennreal_lions_r0_step (hbase u (ENNReal.ofReal m)
          (lintegral_ball_sq_le_of_setIntegral u hball)) (ENNReal.ofReal_le_ofReal huM))
    have hbound : ENNReal.ofReal (∫ x, |W1p.value (u : H¹(⊤Ω[N])) x| ^ (2 + 2 / ((N : ℝ) + 1))) ≤
        ENNReal.ofReal (K.toReal * m ^ θ₀) :=
      hLr0.trans_eq (by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKfin,
          ← ENNReal.ofReal_rpow_of_nonneg hm hθ₀_pos.le])
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg hm _))).mp hbound
  · exact exists_lions_vanishing_bound_gt hp hM hgt

/-- **Lions's vanishing lemma on `H¹(ℝ^N)`**: if `(v_n)` is bounded in `H¹(ℝ^N)` and
`sup_{y ∈ ℝ^N} ∫_{B_1(y)} |v_n|² → 0`, then `∫_{ℝ^N} |v_n|^p → 0` for every energy-subcritical
exponent `p`. -/
theorem tendsto_integral_abs_rpow_zero_of_vanishing {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {v : ℕ → H₀¹(⊤Ω[N])} (hbdd : ∃ M : ℝ, ∀ n, ‖v n‖ ≤ M)
    (hvan : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : ℝ^[N],
      ∫ x in ball y 1, (W1p.value (v n : H¹(⊤Ω[N])) x) ^ 2 ≤ ε) :
    Tendsto (fun n ↦ ∫ x, |W1p.value (v n : H¹(⊤Ω[N])) x| ^ p) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0)
  obtain ⟨C, θ, hC, hθ, hbound⟩ := exists_lions_vanishing_bound hp hM0
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (ε / (2 * (C + 1))) ^ (1 / θ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hvan δ hδ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ ∫ x, |W1p.value (v n : H¹(⊤Ω[N])) x| ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hle := hbound (v n) δ (hM n) hδ.le (hN₀ n hn)
  have hδθ : δ ^ θ = ε / (2 * (C + 1)) := by
    dsimp [δ]
    rw [← Real.rpow_mul (div_pos hε (by linarith)).le, one_div_mul_cancel hθ.ne', Real.rpow_one]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  rw [hδθ] at hle
  have hlt : C * (ε / (2 * (C + 1))) < ε := by
    have hC1 : 0 < C + 1 := by linarith
    have : C * (ε / (2 * (C + 1))) = (C / (2 * (C + 1))) * ε := by ring
    rw [this]
    have hfrac : C / (2 * (C + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  exact hle.trans_lt hlt

end LionsVanishing

end TauCeti
