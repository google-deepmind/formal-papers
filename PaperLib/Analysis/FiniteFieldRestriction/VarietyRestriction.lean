module

public import PaperLib.Analysis.FiniteFieldRestriction.VarietyDuality

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Positivity

/-!
# General Stein--Tomas Estimate, Necessary Conditions, and `ZMod 3` Witnesses

General Stein--Tomas $L^2$ variety restriction theorem, Mockenhaupt--Tao single-field volume and
affine-subspace lower bounds and uniform-in-$q$ exponent necessary conditions, and nontrivial
paraboloid witnesses over $\mathbb{F}_3$. Publicly re-exports
`PaperLib.Analysis.FiniteFieldRestriction.VarietyDuality`.

## Main declarations

* `FiniteFieldRestriction.varietyKernel`,
  `FiniteFieldRestriction.extensionBestConst_two_le_stein_tomas`: off-origin surface kernel
  $K_V$ and general Stein--Tomas $L^2$ variety restriction estimate.
* `FiniteFieldRestriction.extensionBestConst_ge_volume_of_two_le`,
  `FiniteFieldRestriction.extensionBestConst_ge_volume`,
  `FiniteFieldRestriction.extensionBestConst_ge_affineSubspace`,
  `FiniteFieldRestriction.necessary_exponents_of_uniform_extensionBestConst`,
  `FiniteFieldRestriction.necessary_r_ge_of_uniform_extensionBestConst`,
  `FiniteFieldRestriction.necessary_r_eq_top_of_uniform_extensionBestConst`: Mockenhaupt--Tao
  volume, affine-subspace, and uniform-in-$q$ exponent necessary conditions.
* `FiniteFieldRestriction.card_paraboloidFinset_zmod3`,
  `FiniteFieldRestriction.extensionBestConst_paraboloidFinset_zmod3_two_four_le`,
  `FiniteFieldRestriction.extensionBestConst_paraboloidFinset_zmod3_two_four_ge`,
  `FiniteFieldRestriction.paraboloidExt_zmod3_two_four_le`: concrete witnesses on the
  3-dimensional paraboloid over $\mathbb{F}_3$.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace FiniteFieldRestriction

private lemma ofReal_norm_sq' (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-! ### 5. General Stein--Tomas `L^2` Variety Restriction Estimate -/

section SteinTomas

/-- Off-origin surface kernel $K_V(m) = (d\sigma_V)^\vee(m) - \delta_0(m)$ on $F^n$. -/
noncomputable def varietyKernel {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (e : AddChar F ℂ) (V : Finset (Fin n → F)) (m : Fin n → F) : ℂ :=
  if m = 0 then 0 else varietyExt e V 1 m

theorem varietyKernel_def {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (e : AddChar F ℂ) (V : Finset (Fin n → F)) (m : Fin n → F) :
    varietyKernel e V m = if m = 0 then 0 else varietyExt e V 1 m := rfl

@[simp] theorem varietyKernel_zero {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (e : AddChar F ℂ) (V : Finset (Fin n → F)) : varietyKernel e V 0 = 0 := by
  simp [varietyKernel]

theorem varietyKernel_of_ne_zero {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (e : AddChar F ℂ) (V : Finset (Fin n → F)) {m : Fin n → F} (hm : m ≠ 0) :
    varietyKernel e V m = varietyExt e V 1 m := by simp [varietyKernel, hm]

theorem varietyExt_one_eq_add_varietyKernel {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty) (m : Fin n → F) :
    varietyExt e V 1 m = (if m = 0 then (1 : ℂ) else 0) + varietyKernel e V m := by
  by_cases hm : m = 0
  · subst hm; simp [varietyExt_one_zero e hV]
  · simp [varietyKernel_of_ne_zero e V hm, hm]

theorem norm_varietyFourier_varietyKernel_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    (x : Fin n → F) :
    ‖varietyFourier e (varietyKernel e V) x‖ ≤ (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := by
  have hsub : varietyKernel e V = varietyExt e V 1 - fun m ↦ if m = 0 then (1 : ℂ) else 0 := by
    ext m; rw [Pi.sub_apply, varietyExt_one_eq_add_varietyKernel e hV m]; ring
  have hdelta : varietyFourier e (fun m : Fin n → F ↦ if m = 0 then (1 : ℂ) else 0) x = 1 := by
    simp [varietyFourier_def]
  rw [hsub, varietyFourier_sub, varietyFourier_varietyExt_one he V x, hdelta]
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hV_le : (V.card : ℝ) ≤ (Fintype.card F : ℝ) ^ n := by
    have := V.card_le_univ
    rw [Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this
  have h1_le : 1 ≤ (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := (one_le_div hV_pos).mpr hV_le
  by_cases hx : x ∈ V
  · simp only [hx, ↓reduceIte]
    have hsub_real : ((Fintype.card F : ℂ) ^ n / (V.card : ℂ) - 1) =
        (((Fintype.card F : ℝ) ^ n / (V.card : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1_le)]
    linarith
  · simp [hx, h1_le]

theorem ambientLpNorm_two_varietyConv_varietyKernel_le {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    {V : Finset (Fin n → F)} (hV : V.Nonempty) (g : (Fin n → F) → ℂ) :
    ambientLpNorm 2 (varietyConv g (varietyKernel e V)) ≤
      ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) * ambientLpNorm 2 g := by
  have hM : 0 ≤ (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := by positivity
  refine (sq_le_sq₀ (ambientLpNorm_nonneg _ _)
    (mul_nonneg hM (ambientLpNorm_nonneg _ _))).mp ?_
  have hq : 0 < (Fintype.card F : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) n
  rw [mul_pow, ambientLpNorm_two_sq, ambientLpNorm_two_sq]
  refine le_of_mul_le_mul_left ?_ hq
  calc
    (Fintype.card F : ℝ) ^ n * ∑ m : Fin n → F, ‖varietyConv g (varietyKernel e V) m‖ ^ 2
      = ∑ x : Fin n → F, ‖varietyFourier e (varietyConv g (varietyKernel e V)) x‖ ^ 2 :=
        (sum_norm_varietyFourier_sq he _).symm
    _ = ∑ x : Fin n → F, ‖varietyFourier e g x‖ ^ 2 *
          ‖varietyFourier e (varietyKernel e V) x‖ ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [varietyFourier_varietyConv, norm_mul, mul_pow]
    _ ≤ ∑ x : Fin n → F, ‖varietyFourier e g x‖ ^ 2 *
          ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (varietyFourier e (varietyKernel e V) x)])
            (norm_varietyFourier_varietyKernel_le he hV x)) (sq_nonneg _)
    _ = ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) ^ 2 *
          ∑ x : Fin n → F, ‖varietyFourier e g x‖ ^ 2 := by rw [← Finset.sum_mul]; ring
    _ = (Fintype.card F : ℝ) ^ n *
          (((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) ^ 2 * ∑ m : Fin n → F, ‖g m‖ ^ 2) := by
        rw [sum_norm_varietyFourier_sq he]; ring

theorem ambientLpNorm_top_varietyConv_varietyKernel_le {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n : ℕ} (e : AddChar F ℂ) (V : Finset (Fin n → F)) {B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ m : Fin n → F, m ≠ 0 → ‖varietyExt e V 1 m‖ ≤ B) (g : (Fin n → F) → ℂ) :
    ambientLpNorm ⊤ (varietyConv g (varietyKernel e V)) ≤ B * ambientLpNorm 1 g := by
  rw [ambientLpNorm_top_le_iff _ (mul_nonneg hB (ambientLpNorm_nonneg _ _)), ambientLpNorm_one]
  intro m
  calc
    ‖varietyConv g (varietyKernel e V) m‖
      ≤ ∑ k : Fin n → F, ‖g k‖ * ‖varietyKernel e V (m - k)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ norm_mul _ _)
    _ ≤ ∑ k : Fin n → F, ‖g k‖ * B := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (by by_cases hmk : m - k = 0 <;> simp [varietyKernel, hmk, hB, hK]) (norm_nonneg _)
    _ = B * ∑ k : Fin n → F, ‖g k‖ := by rw [← Finset.sum_mul]; ring

theorem varietyLpNorm_two_sq_varietyFourier_add_conv_varietyKernel {F : Type*} [CommRing F]
    [Fintype F] [DecidableEq F] {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)}
    (hV : V.Nonempty) (g : (Fin n → F) → ℂ) :
    varietyLpNorm V 2 (varietyFourier e g) ^ 2 ≤
      ambientLpNorm 2 g ^ 2 +
        ‖∑ m : Fin n → F, g m * star (varietyConv g (varietyKernel e V) m)‖ := by
  have hsplit : ∀ m, varietyConv g (varietyExt e V 1) m =
      g m + varietyConv g (varietyKernel e V) m := fun m ↦ by
    simp only [varietyConv_def, varietyExt_one_eq_add_varietyKernel e hV, mul_add,
      Finset.sum_add_distrib]
    congr 1
    have hite : ∀ k : Fin n → F, g k * (if m - k = 0 then (1 : ℂ) else 0) =
        if k = m then g m else 0 := fun k ↦ by
      by_cases hk : k = m
      · subst hk; simp
      · have hmk : m - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
        simp [hk, hmk]
    rw [Finset.sum_congr rfl fun k _ ↦ hite k, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ m) h]
  rw [varietyLpNorm_two_sq_varietyFourier_re_eq]
  have hsum : ∑ m : Fin n → F, g m * star (varietyConv g (varietyExt e V 1) m) =
      ((ambientLpNorm 2 g ^ 2 : ℝ) : ℂ) +
        ∑ m : Fin n → F, g m * star (varietyConv g (varietyKernel e V) m) := by
    simp_rw [hsplit, star_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [ambientLpNorm_two_sq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (ofReal_norm_sq' _).symm
  rw [hsum, Complex.add_re, Complex.ofReal_re]
  gcongr; exact Complex.re_le_norm _

/-- **General Stein--Tomas $L^2$ variety restriction estimate**: if $|V| \ge c_V |F|^s$ and
$|(d\sigma_V)^\vee(m)| \le C_K |F|^{-k/2}$ for all $m \ne 0$, then for every
$r \ge 2 + 4(n - s)/k$ (including $r = \infty$),
$R^*_V(2 \to r) \le (1 + \max(c_V^{-1}, C_K))^{1/2}$. -/
theorem extensionBestConst_two_le_stein_tomas {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {s k cV CK : ℝ} (hs_le : s ≤ n) (hk : 0 < k) (hcV : 0 < cV) (hCK : 0 < CK)
    (hV_card : cV * (Fintype.card F : ℝ) ^ s ≤ V.card)
    (hK_bound : ∀ m : Fin n → F, m ≠ 0 →
      ‖varietyExt e V 1 m‖ ≤ CK * (Fintype.card F : ℝ) ^ (-k / 2))
    {r : ℝ≥0∞} (hr : ENNReal.ofReal (2 + 4 * (n - s) / k) ≤ r) :
    extensionBestConst e V 2 r ≤ Real.sqrt (1 + max cV⁻¹ CK) := by
  classical
  have hns : 0 ≤ (n : ℝ) - s := sub_nonneg.mpr hs_le
  have hr0_ge2 : 2 ≤ 2 + 4 * ((n : ℝ) - s) / k := le_add_of_nonneg_right (by positivity)
  have hr0_pos : 0 < 2 + 4 * ((n : ℝ) - s) / k := by linarith
  let r₀ : ℝ≥0∞ := ENNReal.ofReal (2 + 4 * ((n : ℝ) - s) / k)
  let r₀' : ℝ≥0∞ := r₀.conjExponent
  have hr0_ge1 : 1 ≤ r₀ := ENNReal.one_le_ofReal.mpr (by linarith)
  have hconj : r₀.HolderConjugate r₀' := ENNReal.HolderConjugate.conjExponent hr0_ge1
  have hr0_ge2E : 2 ≤ r₀ := by simpa [r₀] using ENNReal.ofReal_le_ofReal hr0_ge2
  have hr0'_le2 : r₀' ≤ 2 := by
    rw [← ENNReal.inv_le_inv, ← hconj.one_sub_inv,
      ← ENNReal.HolderConjugate.instTwoTwo.one_sub_inv]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hr0_ge2E) 1
  have hr0'_ge1 : 1 ≤ r₀' := hconj.symm.one_le
  let θ : ℝ := k / (k + 2 * ((n : ℝ) - s))
  have hden_pos : 0 < k + 2 * ((n : ℝ) - s) := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg hk.le hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have hθ_rel : θ * (1 / 2) = 1 / (2 + 4 * ((n : ℝ) - s) / k) := by
    dsimp only [θ]; field_simp [hk.ne', hden_pos.ne']; ring
  have hr0_inv :
      r₀⁻¹ = ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [r₀]
    rw [ENNReal.inv_top, mul_zero, zero_add, ← ENNReal.ofReal_inv_of_pos hr0_pos,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_mul hθ0]
    congr 1; dsimp only [θ]; field_simp [hk.ne', hden_pos.ne', hr0_pos.ne']; ring
  have hr0'_inv :
      r₀'⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← hconj.one_sub_inv]
    dsimp only [r₀]
    rw [inv_one, mul_one, ← ENNReal.ofReal_inv_of_pos hr0_pos, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul hθ0, ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (by positivity)]
    congr 1; dsimp only [θ]; field_simp [hk.ne', hden_pos.ne', hr0_pos.ne']; ring
  let q : ℝ := Fintype.card F
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let M₀ : ℝ := CK * q ^ (-k / 2)
  let M₁ : ℝ := cV⁻¹ * q ^ ((n : ℝ) - s)
  have hM₀ : 0 ≤ M₀ := mul_nonneg hCK.le (Real.rpow_nonneg hq_pos.le _)
  have hM₁ : 0 ≤ M₁ := mul_nonneg (inv_nonneg.mpr hcV.le) (Real.rpow_nonneg hq_pos.le _)
  have hV_l2 : q ^ n / (V.card : ℝ) ≤ M₁ := by
    have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
    rw [div_le_iff₀ hV_pos, ← Real.rpow_natCast q n]
    calc
      q ^ (n : ℝ) = q ^ ((n : ℝ) - s + s) := by congr 1; ring
      _ = q ^ ((n : ℝ) - s) * q ^ s := Real.rpow_add hq_pos _ _
      _ = (cV⁻¹ * q ^ ((n : ℝ) - s)) * (cV * q ^ s) := by field_simp [hcV.ne']
      _ ≤ M₁ * V.card := mul_le_mul_of_nonneg_left hV_card hM₁
  let _ : MeasurableSpace (Fin n → F) := ⊤
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count :
      MeasureTheory.Measure (Fin n → F)) := ⟨by simp⟩
  have hconv_bound : ∀ g : (Fin n → F) → ℂ,
      ambientLpNorm r₀ (varietyConv g (varietyKernel e V)) ≤
        max cV⁻¹ CK * ambientLpNorm r₀' g := fun g ↦ by
    have h0 : ∀ u : (Fin n → F) → ℂ,
        (MeasureTheory.eLpNorm (varietyConvRightLinearMap (varietyKernel e V) u) ⊤
          MeasureTheory.Measure.count).toReal ≤
          M₀ * (MeasureTheory.eLpNorm u 1 MeasureTheory.Measure.count).toReal := fun u ↦ by
      rw [varietyConvRightLinearMap_apply, ← ambientLpNorm_eq_toReal_eLpNorm,
        ← ambientLpNorm_eq_toReal_eLpNorm]
      exact ambientLpNorm_top_varietyConv_varietyKernel_le e V hM₀ hK_bound u
    have h1 : ∀ u : (Fin n → F) → ℂ,
        (MeasureTheory.eLpNorm (varietyConvRightLinearMap (varietyKernel e V) u) 2
          MeasureTheory.Measure.count).toReal ≤
          M₁ * (MeasureTheory.eLpNorm u 2 MeasureTheory.Measure.count).toReal := fun u ↦ by
      rw [varietyConvRightLinearMap_apply, ← ambientLpNorm_eq_toReal_eLpNorm,
        ← ambientLpNorm_eq_toReal_eLpNorm]
      exact (ambientLpNorm_two_varietyConv_varietyKernel_le he hV u).trans
        (mul_le_mul_of_nonneg_right hV_l2 (ambientLpNorm_nonneg _ _))
    have hrt := finite_riesz_thorin (varietyConvRightLinearMap (varietyKernel e V)) le_top
      (by norm_num) ⟨hθ0, hθ1⟩ hr0'_inv hr0_inv hM₀ hM₁ h0 h1 g
    rw [varietyConvRightLinearMap_apply, ← ambientLpNorm_eq_toReal_eLpNorm,
      ← ambientLpNorm_eq_toReal_eLpNorm] at hrt
    have hM_le : M₀ ^ (1 - θ) * M₁ ^ θ ≤ max cV⁻¹ CK := by
      have hmax_pos : 0 < max cV⁻¹ CK := lt_of_lt_of_le hCK (le_max_right _ _)
      have hq_exp : q ^ ((-k / 2) * (1 - θ) + ((n : ℝ) - s) * θ) = 1 := by
        have hzero : (-k / 2) * (1 - θ) + ((n : ℝ) - s) * θ = 0 := by
          dsimp only [θ]; field_simp [hden_pos.ne']; ring
        rw [hzero, Real.rpow_zero]
      calc
        M₀ ^ (1 - θ) * M₁ ^ θ
          = (CK ^ (1 - θ) * q ^ ((-k / 2) * (1 - θ))) *
              ((cV⁻¹) ^ θ * q ^ (((n : ℝ) - s) * θ)) := by
            rw [Real.mul_rpow hCK.le (Real.rpow_nonneg hq_pos.le _),
              Real.mul_rpow (inv_nonneg.mpr hcV.le) (Real.rpow_nonneg hq_pos.le _),
              ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
        _ = (CK ^ (1 - θ) * (cV⁻¹) ^ θ) * (q ^ ((-k / 2) * (1 - θ) + ((n : ℝ) - s) * θ)) := by
            rw [Real.rpow_add hq_pos]; ring
        _ = CK ^ (1 - θ) * (cV⁻¹) ^ θ := by rw [hq_exp, mul_one]
        _ ≤ (max cV⁻¹ CK) ^ (1 - θ) * (max cV⁻¹ CK) ^ θ := mul_le_mul
            (Real.rpow_le_rpow hCK.le (le_max_right _ _) (sub_nonneg.mpr hθ1))
            (Real.rpow_le_rpow (inv_nonneg.mpr hcV.le) (le_max_left _ _) hθ0)
            (Real.rpow_nonneg (inv_nonneg.mpr hcV.le) _) (Real.rpow_nonneg hmax_pos.le _)
        _ = max cV⁻¹ CK := by rw [← Real.rpow_add hmax_pos, sub_add_cancel, Real.rpow_one]
    exact hrt.trans (mul_le_mul_of_nonneg_right hM_le (ambientLpNorm_nonneg _ _))
  have hres : restrictionBestConst e V r₀' 2 ≤ Real.sqrt (1 + max cV⁻¹ CK) := by
    rw [restrictionBestConst_le_iff e V hr0'_ge1 (by norm_num) (Real.sqrt_nonneg _)]
    intro g
    have hl2 : ambientLpNorm 2 g ≤ ambientLpNorm r₀' g := ambientLpNorm_anti_exp hr0'_ge1 hr0'_le2 g
    have hsq : varietyLpNorm V 2 (varietyFourier e g) ^ 2 ≤
        (1 + max cV⁻¹ CK) * ambientLpNorm r₀' g ^ 2 := by
      calc
        varietyLpNorm V 2 (varietyFourier e g) ^ 2
          ≤ ambientLpNorm 2 g ^ 2 +
              ‖∑ m : Fin n → F, g m * star (varietyConv g (varietyKernel e V) m)‖ :=
            varietyLpNorm_two_sq_varietyFourier_add_conv_varietyKernel e hV g
        _ ≤ ambientLpNorm r₀' g ^ 2 +
              ambientLpNorm r₀' g * ambientLpNorm r₀ (varietyConv g (varietyKernel e V)) :=
            add_le_add
              ((sq_le_sq₀ (ambientLpNorm_nonneg _ _) (ambientLpNorm_nonneg _ _)).mpr hl2)
              (norm_sum_mul_star_le_ambientLpNorm hconj.symm _ _)
        _ ≤ ambientLpNorm r₀' g ^ 2 +
              ambientLpNorm r₀' g * (max cV⁻¹ CK * ambientLpNorm r₀' g) := by
            gcongr
            · exact ambientLpNorm_nonneg _ _
            · exact hconv_bound g
        _ = (1 + max cV⁻¹ CK) * ambientLpNorm r₀' g ^ 2 := by ring
    calc
      varietyLpNorm V 2 (varietyFourier e g)
        = Real.sqrt (varietyLpNorm V 2 (varietyFourier e g) ^ 2) :=
          (Real.sqrt_sq (varietyLpNorm_nonneg _ _ _)).symm
      _ ≤ Real.sqrt ((1 + max cV⁻¹ CK) * ambientLpNorm r₀' g ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 + max cV⁻¹ CK) * ambientLpNorm r₀' g := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (ambientLpNorm_nonneg _ _)]
  have hdual : extensionBestConst e V 2 r₀ = restrictionBestConst e V r₀' 2 :=
    extensionBestConst_eq_restrictionBestConst e hV ENNReal.HolderConjugate.instTwoTwo hconj
  exact (extensionBestConst_anti_right e hV (by norm_num) hr0_ge1 hr).trans
    (hdual.symm ▸ hres)

end SteinTomas

/-! ### 6. Mockenhaupt--Tao Necessary Conditions -/

section NecessaryConditions

private lemma planc_varietyExt_sq {F : Type*} [CommRing F] [Fintype F] {n : ℕ}
    {e : AddChar F ℂ} (he : e.IsPrimitive) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {f : (Fin n → F) → ℂ} (hf : ∀ x ∈ V, ‖f x‖ = 1) :
    ∑ m : Fin n → F, ‖varietyExt e V f m‖ ^ 2 = (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := by
  classical
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) n
  have hfourier : ∀ x : Fin n → F,
      varietyFourier e (varietyExt e V f) x =
        if x ∈ V then ((Fintype.card F : ℂ) ^ n / (V.card : ℂ)) * f x else 0 := fun x ↦ by
    simp only [varietyFourier_def, varietyExt_def]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum : ∀ y ∈ V,
        ∑ m : Fin n → F, (V.card : ℂ)⁻¹ * (f y * e (dotProd m y)) * e (-dotProd m x) =
          ((V.card : ℂ)⁻¹ * f y) * ∑ m : Fin n → F, e (dotProd m (y - x)) := fun y _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hdot : dotProd m (y - x) = dotProd m y + -(dotProd m x) := by
        rw [dotProd_sub_right]; ring
      rw [hdot, e.map_add_eq_mul]; ring
    rw [Finset.sum_congr rfl hsum]
    have hchar : ∀ y ∈ V, ((V.card : ℂ)⁻¹ * f y) * ∑ m : Fin n → F, e (dotProd m (y - x)) =
        if y = x then ((Fintype.card F : ℂ) ^ n / (V.card : ℂ)) * f x else 0 := fun y _ ↦ by
      rw [sum_addChar_dotProd_eq_ite he (y - x)]
      by_cases hyx : y = x
      · subst hyx; simp [div_eq_inv_mul]; ring
      · simp [hyx, sub_ne_zero.mpr hyx]
    rw [Finset.sum_congr rfl hchar, Finset.sum_ite_eq']
  have hpl := sum_norm_varietyFourier_sq he (varietyExt e V f)
  have hLHS : ∑ x : Fin n → F, ‖varietyFourier e (varietyExt e V f) x‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ n) ^ 2 / (V.card : ℝ) := by
    have hite : ∀ x : Fin n → F, ‖varietyFourier e (varietyExt e V f) x‖ ^ 2 =
        if x ∈ V then ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) ^ 2 else 0 := fun x ↦ by
      rw [hfourier x]
      split_ifs with hx
      · rw [norm_mul, hf x hx, mul_one, norm_div, norm_pow, Complex.norm_natCast,
          Complex.norm_natCast]
      · simp
    rw [Finset.sum_congr rfl fun x _ ↦ hite x, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, div_pow, mul_div_assoc', sq]
    field_simp [hV_pos.ne']
  rw [hLHS] at hpl
  refine mul_left_cancel₀ hq_pos.ne' ?_
  calc
    (Fintype.card F : ℝ) ^ n * ∑ m : Fin n → F, ‖varietyExt e V f m‖ ^ 2
      = ((Fintype.card F : ℝ) ^ n) ^ 2 / (V.card : ℝ) := hpl.symm
    _ = (Fintype.card F : ℝ) ^ n * ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) := by ring

/-- **Single-field volume lower bound for $2 \le r < \infty$**:
$R^*_V(p \to r) \ge |F|^{n/r}\,|V|^{-1/2}$. -/
theorem extensionBestConst_ge_volume_of_two_le {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    {V : Finset (Fin n → F)} (hV : V.Nonempty) {p r : ℝ≥0∞} (hp : 1 ≤ p)
    (hr2 : 2 ≤ r) (hrtop : r ≠ ⊤) :
    (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) * (V.card : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      extensionBestConst e V p r := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr0 : r ≠ 0 := ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hr2).ne'
  have hr_ge2 : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr2
  have hr_pos : 0 < r.toReal := by linarith
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hqn_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ n := pow_pos hq_pos n
  have h2_eq : ∑ m : Fin n → F, ‖varietyExt e V 1 m‖ ^ 2 =
      (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := planc_varietyExt_sq he hV fun _ _ ↦ by simp
  have hholder : (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ≤
      ambientLpNorm r (varietyExt e V 1) ^ 2 *
        ((Fintype.card F : ℝ) ^ n) ^ (1 - 2 / r.toReal) := by
    rcases eq_or_lt_of_le hr_ge2 with hr_eq2 | hr_gt2
    · rw [← h2_eq, ← hr_eq2, div_self (by norm_num), sub_self, Real.rpow_zero, mul_one]
      have hsq : ∑ m : Fin n → F, ‖varietyExt e V 1 m‖ ^ 2 =
          ∑ m : Fin n → F, ‖varietyExt e V 1 m‖ ^ r.toReal := by simp [← hr_eq2]
      rw [hsq, ← ambientLpNorm_rpow hr0 hrtop, ← hr_eq2, Real.rpow_two]
    · let P : ℝ := r.toReal / 2
      let Q : ℝ := r.toReal / (r.toReal - 2)
      have hPQ : P.HolderConjugate Q := Real.holderConjugate_iff.mpr
        ⟨by dsimp only [P]; linarith, by dsimp only [P, Q]; field_simp [hr_pos.ne']; ring⟩
      have hmain := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin n → F)) hPQ
        (fun m _ ↦ sq_nonneg ‖varietyExt e V 1 m‖) (fun _ _ ↦ zero_le_one)
      have hL : ∑ m : Fin n → F, ‖varietyExt e V 1 m‖ ^ 2 * 1 =
          (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := by simp [h2_eq]
      have hA : (∑ m : Fin n → F, (‖varietyExt e V 1 m‖ ^ 2) ^ P) ^ (1 / P) =
          ambientLpNorm r (varietyExt e V 1) ^ 2 := by
        have hsum : ∑ m : Fin n → F, (‖varietyExt e V 1 m‖ ^ 2) ^ P =
            ∑ m : Fin n → F, ‖varietyExt e V 1 m‖ ^ r.toReal :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1
            dsimp only [P]; simp; ring
        rw [hsum, ← ambientLpNorm_rpow hr0 hrtop, ← Real.rpow_mul (ambientLpNorm_nonneg _ _)]
        have hexp : r.toReal * (1 / P) = 2 := by dsimp only [P]; field_simp [hr_pos.ne']
        rw [hexp, Real.rpow_two]
      have hB : (∑ _m : Fin n → F, (1 : ℝ) ^ Q) ^ (1 / Q) =
          ((Fintype.card F : ℝ) ^ n) ^ (1 - 2 / r.toReal) := by
        simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
        congr 1; dsimp only [Q]; field_simp [hr_pos.ne']
      rwa [hL, hA, hB] at hmain
  have htarget_sq : ((Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
      (V.card : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ ambientLpNorm r (varietyExt e V 1) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hholder
      (Real.rpow_nonneg hqn_pos.le (1 - 2 / r.toReal))
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hqn_pos _).ne'] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    have hL1 : ((Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal)) ^ 2 =
        (Fintype.card F : ℝ) ^ (2 * (n : ℝ) / r.toReal) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
    have hL2 : ((V.card : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (V.card : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV_pos.le]; norm_num
      exact Real.rpow_neg_one _
    rw [mul_pow, hL1, hL2, ← Real.rpow_natCast (Fintype.card F : ℝ) n, ← Real.rpow_mul hq_pos.le,
      div_eq_mul_inv (_ / _), ← Real.rpow_neg hq_pos.le, div_mul_eq_mul_div,
      ← Real.rpow_add hq_pos, div_eq_mul_inv]
    congr 2; ring
  have hnorm_ge : (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) * (V.card : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ambientLpNorm r (varietyExt e V 1) :=
    (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hV_pos.le _))
      (ambientLpNorm_nonneg _ _)).mp htarget_sq
  have hconst : varietyLpNorm V p 1 = 1 := varietyLpNorm_const_one hV hp0
  exact le_extensionBestConst_of_witness e hV hp (hr2.trans' (by norm_num)) 1
    (by simpa [hconst] using hnorm_ge) (by simp [hconst])

private noncomputable def mu4 (j : Fin 4) : ℂ := Complex.I ^ (j : ℕ)

private lemma norm_mu4 (j : Fin 4) : ‖mu4 j‖ = 1 := by
  fin_cases j <;> simp [mu4]

private lemma mu4_add_one (j : Fin 4) : mu4 (j + 1) = Complex.I * mu4 j := by
  fin_cases j <;> simp [mu4]

private lemma sum_mu4_quad_vanish {α : Type*} [Fintype α] [DecidableEq α]
    {x₁ x₂ y₁ y₂ : α} (hne : ¬((x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁))) :
    ∑ ω : α → Fin 4, mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂)) = 0 := by
  let d : α → ℤ := fun z ↦
    (if z = x₁ then 1 else 0) + (if z = x₂ then 1 else 0) -
      (if z = y₁ then 1 else 0) - (if z = y₂ then 1 else 0)
  have hd_exists : ∃ z : α, d z ≠ 0 := by
    by_contra! hall
    apply hne
    by_cases hx₁y₁ : x₁ = y₁
    · left; refine ⟨hx₁y₁, ?_⟩
      by_contra hx₂y₂
      have := hall x₂
      simp [d, hx₁y₁, hx₂y₂] at this
    · right
      have hx₁y₂ : x₁ = y₂ := by
        by_contra h
        have := hall x₁
        simp [d, hx₁y₁, h] at this
        split_ifs at this <;> omega
      refine ⟨hx₁y₂, ?_⟩
      by_contra hx₂y₁
      have := hall x₂
      simp [d, hx₂y₁, hx₁y₂] at this
  rcases hd_exists with ⟨z₀, hz₀⟩
  have hd_bound : d z₀ ∈ ({-2, -1, 1, 2} : Set ℤ) := by
    dsimp only [d] at hz₀ ⊢
    split_ifs at hz₀ ⊢ <;> simp_all
  let eΩ : (α → Fin 4) ≃ (α → Fin 4) :=
    Equiv.piCongrRight fun z ↦ if z = z₀ then Equiv.addRight (1 : Fin 4) else Equiv.refl _
  let ζ : ℂ := Complex.I ^ (d z₀)
  have hζ_ne : ζ ≠ 1 := by
    rcases hd_bound with h | h | h | h <;> rw [show ζ = Complex.I ^ (d z₀) from rfl, h] <;>
      norm_num [Complex.ext_iff]
  have hterm : ∀ ω : α → Fin 4,
      mu4 (eΩ ω x₁) * mu4 (eΩ ω x₂) * star (mu4 (eΩ ω y₁)) * star (mu4 (eΩ ω y₂)) =
        ζ * (mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) := fun ω ↦ by
    have hstep : ∀ z, (mu4 (eΩ ω z) : ℂ) =
        (if z = z₀ then Complex.I else 1) * mu4 (ω z) := fun z ↦ by
      by_cases hz : z = z₀
      · subst hz; simp [eΩ, mu4_add_one]
      · simp [eΩ, hz]
    have hstar : ∀ z, star (mu4 (eΩ ω z)) =
        (if z = z₀ then (-Complex.I) else 1) * star (mu4 (ω z)) := fun z ↦ by
      rw [hstep z, star_mul']
      split_ifs <;> simp
    rw [hstep x₁, hstep x₂, hstar y₁, hstar y₂]
    have hz_eq : (if x₁ = z₀ then Complex.I else 1) * (if x₂ = z₀ then Complex.I else 1) *
        ((if y₁ = z₀ then -Complex.I else 1) * (if y₂ = z₀ then -Complex.I else 1)) = ζ := by
      dsimp only [ζ, d]
      simp only [eq_comm (a := z₀)]
      split_ifs <;> norm_num [Complex.ext_iff]
    calc
      (if x₁ = z₀ then Complex.I else 1) * mu4 (ω x₁) *
          ((if x₂ = z₀ then Complex.I else 1) * mu4 (ω x₂)) *
          ((if y₁ = z₀ then -Complex.I else 1) * star (mu4 (ω y₁))) *
          ((if y₂ = z₀ then -Complex.I else 1) * star (mu4 (ω y₂)))
        = ((if x₁ = z₀ then Complex.I else 1) * (if x₂ = z₀ then Complex.I else 1) *
            ((if y₁ = z₀ then -Complex.I else 1) * (if y₂ = z₀ then -Complex.I else 1))) *
            (mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) := by ring
      _ = ζ * (mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) := by rw [hz_eq]
  let S := ∑ ω : α → Fin 4, mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))
  have hS : S = ζ * S := by
    calc
      S = ∑ ω : α → Fin 4,
            mu4 (eΩ ω x₁) * mu4 (eΩ ω x₂) * star (mu4 (eΩ ω y₁)) * star (mu4 (eΩ ω y₂)) :=
          (Fintype.sum_equiv eΩ _ _ fun _ ↦ rfl).symm
      _ = ∑ ω : α → Fin 4,
            ζ * (mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) :=
          Finset.sum_congr rfl fun ω _ ↦ hterm ω
      _ = ζ * S := (Finset.mul_sum _ _ _).symm
  have hmul : (1 - ζ) * S = 0 := by linear_combination hS
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ_ne.symm)

private lemma sum_ite_pair_left_eq {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    ∑ x₁ : α, ∑ x₂ : α, ∑ y₁ : α, ∑ y₂ : α, (if x₁ = y₁ ∧ x₂ = y₂ then c else 0) =
      (Fintype.card α : ℝ) ^ 2 * c := by
  have hinner : ∀ x₁ x₂ : α,
      ∑ y₁ : α, ∑ y₂ : α, (if x₁ = y₁ ∧ x₂ = y₂ then c else 0) = c := fun x₁ x₂ ↦ by
    have : ∀ y₁ : α, ∑ y₂ : α, (if x₁ = y₁ ∧ x₂ = y₂ then c else 0) =
        if x₁ = y₁ then c else 0 := fun y₁ ↦ by
      by_cases hy : x₁ = y₁
      · subst hy; simp
      · simp [hy]
    simp [this]
  simp [hinner]; ring

private lemma sum_ite_pair_swap_eq {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    ∑ x₁ : α, ∑ x₂ : α, ∑ y₁ : α, ∑ y₂ : α, (if x₁ = y₂ ∧ x₂ = y₁ then c else 0) =
      (Fintype.card α : ℝ) ^ 2 * c := by
  have hinner : ∀ x₁ x₂ : α,
      ∑ y₁ : α, ∑ y₂ : α, (if x₁ = y₂ ∧ x₂ = y₁ then c else 0) = c := fun x₁ x₂ ↦ by
    have : ∀ y₁ : α, ∑ y₂ : α, (if x₁ = y₂ ∧ x₂ = y₁ then c else 0) =
        if x₂ = y₁ then c else 0 := fun y₁ ↦ by
      by_cases hy : x₂ = y₁
      · subst hy; simp
      · simp [hy]
    simp [this]
  simp [hinner]; ring

private lemma complex_sum_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction <;> simp [*]

private noncomputable def mu4Witness {n : ℕ} {F : Type*} [DecidableEq F]
    (V : Finset (Fin n → F)) (ω : {x : Fin n → F // x ∈ V} → Fin 4)
    (x : Fin n → F) : ℂ :=
  if hx : x ∈ V then mu4 (ω ⟨x, hx⟩) else 0

private lemma fourth_moment_mu4_avg_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty) :
    ∑ ω : {x : Fin n → F // x ∈ V} → Fin 4,
        ∑ m : Fin n → F, ‖varietyExt e V (mu4Witness V ω) m‖ ^ 4 ≤
      (Fintype.card ({x : Fin n → F // x ∈ V} → Fin 4) : ℝ) *
        (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) := by
  let Ω := {x : Fin n → F // x ∈ V} → Fin 4
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hVsum : ∀ g : (Fin n → F) → ℂ, ∑ x ∈ V, g x = ∑ x : {x // x ∈ V}, g x.val :=
    fun g ↦ Finset.sum_subtype V (fun _ ↦ Iff.rfl) g
  have hsum_eq : ∀ ω : Ω, ∑ m : Fin n → F, ((‖varietyExt e V (mu4Witness V ω) m‖ ^ 4 : ℝ) : ℂ) =
      (V.card : ℂ)⁻¹ ^ 4 * ∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V},
        ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
          (mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) *
            ∑ m : Fin n → F, e (dotProd m (x₁.val + x₂.val - y₁.val - y₂.val)) := fun ω ↦ by
    have h4m : ∀ m : Fin n → F, ((‖varietyExt e V (mu4Witness V ω) m‖ ^ 4 : ℝ) : ℂ) =
        (V.card : ℂ)⁻¹ ^ 4 * ∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V},
          ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
            (mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) *
              e (dotProd m (x₁.val + x₂.val - y₁.val - y₂.val)) := fun m ↦ by
      have hpow : ((‖varietyExt e V (mu4Witness V ω) m‖ ^ 4 : ℝ) : ℂ) =
          (varietyExt e V (mu4Witness V ω) m * varietyExt e V (mu4Witness V ω) m) *
            (star (varietyExt e V (mu4Witness V ω) m) *
              star (varietyExt e V (mu4Witness V ω) m)) := by
        have := ofReal_norm_sq' (varietyExt e V (mu4Witness V ω) m)
        calc
          ((‖varietyExt e V (mu4Witness V ω) m‖ ^ 4 : ℝ) : ℂ)
            = ((‖varietyExt e V (mu4Witness V ω) m‖ ^ 2 : ℝ) : ℂ) *
                ((‖varietyExt e V (mu4Witness V ω) m‖ ^ 2 : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]; congr 1; ring
          _ = (varietyExt e V (mu4Witness V ω) m * star (varietyExt e V (mu4Witness V ω) m)) *
                (varietyExt e V (mu4Witness V ω) m * star (varietyExt e V (mu4Witness V ω) m)) := by
              rw [this]
          _ = _ := by ring
      have hμ : ∑ x ∈ V, mu4Witness V ω x * e (dotProd m x) =
          ∑ x : {x // x ∈ V}, mu4 (ω x) * e (dotProd m x.val) := by
        rw [hVsum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [mu4Witness, x.property, ↓reduceDIte]
      have hμs : ∑ x ∈ V, star (mu4Witness V ω x) * e (-dotProd m x) =
          ∑ x : {x // x ∈ V}, star (mu4 (ω x)) * e (-dotProd m x.val) := by
        rw [hVsum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [mu4Witness, x.property, ↓reduceDIte]
      have hVext_s : star (varietyExt e V (mu4Witness V ω) m) =
          (V.card : ℂ)⁻¹ * ∑ x : {x // x ∈ V}, star (mu4 (ω x)) * e (-dotProd m x.val) := by
        rw [varietyExt_def, star_mul', star_sum]
        have hinv : star (V.card : ℂ)⁻¹ = (V.card : ℂ)⁻¹ := by simp
        rw [hinv, ← hμs]
        refine congrArg ((V.card : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
        rw [star_mul', star_addChar_eq_neg, mul_comm]
      have hVext : varietyExt e V (mu4Witness V ω) m =
          (V.card : ℂ)⁻¹ * ∑ x : {x // x ∈ V}, mu4 (ω x) * e (dotProd m x.val) := by
        rw [varietyExt_def, hμ]
      rw [hpow, hVext_s, hVext]
      have hpull :
          ((V.card : ℂ)⁻¹ * ∑ x₁ : {x // x ∈ V}, mu4 (ω x₁) * e (dotProd m x₁.val)) *
              ((V.card : ℂ)⁻¹ * ∑ x₂ : {x // x ∈ V}, mu4 (ω x₂) * e (dotProd m x₂.val)) *
            (((V.card : ℂ)⁻¹ * ∑ y₁ : {x // x ∈ V}, star (mu4 (ω y₁)) * e (-dotProd m y₁.val)) *
              ((V.card : ℂ)⁻¹ * ∑ y₂ : {x // x ∈ V}, star (mu4 (ω y₂)) * e (-dotProd m y₂.val))) =
            (V.card : ℂ)⁻¹ ^ 4 *
              ((∑ x₁ : {x // x ∈ V}, mu4 (ω x₁) * e (dotProd m x₁.val)) *
                (∑ x₂ : {x // x ∈ V}, mu4 (ω x₂) * e (dotProd m x₂.val)) *
                ((∑ y₁ : {x // x ∈ V}, star (mu4 (ω y₁)) * e (-dotProd m y₁.val)) *
                  (∑ y₂ : {x // x ∈ V}, star (mu4 (ω y₂)) * e (-dotProd m y₂.val)))) := by ring
      rw [hpull]
      refine congrArg ((V.card : ℂ)⁻¹ ^ 4 * ·) ?_
      have h12 : (∑ x₁ : {x // x ∈ V}, mu4 (ω x₁) * e (dotProd m x₁.val)) *
            (∑ x₂ : {x // x ∈ V}, mu4 (ω x₂) * e (dotProd m x₂.val)) =
          ∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V},
            (mu4 (ω x₁) * e (dotProd m x₁.val)) * (mu4 (ω x₂) * e (dotProd m x₂.val)) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      have h34 : (∑ y₁ : {x // x ∈ V}, star (mu4 (ω y₁)) * e (-dotProd m y₁.val)) *
            (∑ y₂ : {x // x ∈ V}, star (mu4 (ω y₂)) * e (-dotProd m y₂.val)) =
          ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
            (star (mu4 (ω y₁)) * e (-dotProd m y₁.val)) *
              (star (mu4 (ω y₂)) * e (-dotProd m y₂.val)) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [h12, h34, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      have hdot : dotProd m (x₁.val + x₂.val - y₁.val - y₂.val) =
          dotProd m x₁.val + dotProd m x₂.val + -dotProd m y₁.val + -dotProd m y₂.val := by
        simp only [dotProd_add_right, dotProd_sub_right]; ring
      rw [hdot, e.map_add_eq_mul, e.map_add_eq_mul, e.map_add_eq_mul]; ring
    rw [Finset.sum_congr rfl fun m _ ↦ h4m m, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [← Finset.mul_sum]
  have hC : ((∑ ω : Ω, ∑ m : Fin n → F, ‖varietyExt e V (mu4Witness V ω) m‖ ^ 4 : ℝ) : ℂ) =
      (V.card : ℂ)⁻¹ ^ 4 * ∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V},
        ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
          (∑ ω : Ω, mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) *
            ∑ m : Fin n → F, e (dotProd m (x₁.val + x₂.val - y₁.val - y₂.val)) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum, hsum_eq, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    rw [← Finset.sum_mul]
  let cΩ : ℝ := (Fintype.card Ω : ℝ) * (Fintype.card F : ℝ) ^ n
  have hcΩ : 0 ≤ cΩ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hterm_re : ∀ x₁ x₂ y₁ y₂ : {x // x ∈ V},
      ((∑ ω : Ω, mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) *
          ∑ m : Fin n → F, e (dotProd m (x₁.val + x₂.val - y₁.val - y₂.val))).re ≤
        (if x₁ = y₁ ∧ x₂ = y₂ then cΩ else 0) + (if x₁ = y₂ ∧ x₂ = y₁ then cΩ else 0) := by
    intro x₁ x₂ y₁ y₂
    by_cases hmatch : (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁)
    · have hzero : x₁.val + x₂.val - y₁.val - y₂.val = 0 := by
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> abel
      have h1 : ∀ ω : Ω,
          mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂)) = 1 := fun ω ↦ by
        have hm : ∀ j : Fin 4, mu4 j * star (mu4 j) = 1 := fun j ↦ by
          rw [← ofReal_norm_sq', norm_mu4]; norm_num
        rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc
            mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω x₁)) * star (mu4 (ω x₂))
              = (mu4 (ω x₁) * star (mu4 (ω x₁))) * (mu4 (ω x₂) * star (mu4 (ω x₂))) := by ring
            _ = 1 := by rw [hm, hm, mul_one]
        · calc
            mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω x₂)) * star (mu4 (ω x₁))
              = (mu4 (ω x₁) * star (mu4 (ω x₁))) * (mu4 (ω x₂) * star (mu4 (ω x₂))) := by ring
            _ = 1 := by rw [hm, hm, mul_one]
      have hval : ((∑ ω : Ω, mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) *
          ∑ m : Fin n → F, e (dotProd m (x₁.val + x₂.val - y₁.val - y₂.val))).re = cΩ := by
        simp only [hzero, dotProd_zero_right, AddChar.map_zero_eq_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_pow, Finset.sum_congr rfl fun ω _ ↦ h1 ω]
        have hc : (Fintype.card Ω : ℂ) * (Fintype.card F : ℂ) ^ n = (cΩ : ℂ) := by
          dsimp only [cΩ]; push_cast; rfl
        rw [hc, Complex.ofReal_re]
      rw [hval]
      rcases hmatch with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · simp [h11, h22]; split_ifs <;> linarith
      · simp [h12, h21]; split_ifs <;> linarith
    · rw [sum_mu4_quad_vanish hmatch, zero_mul, Complex.zero_re]
      positivity
  have hre := congrArg Complex.re hC
  have hreal_c : (V.card : ℂ)⁻¹ ^ 4 = (((V.card : ℝ)⁻¹ ^ 4 : ℝ) : ℂ) := by push_cast; rfl
  simp only [Complex.ofReal_re, hreal_c, Complex.re_ofReal_mul, complex_sum_re] at hre
  rw [hre]
  have hsum_re :
      ∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V}, ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
        ((∑ ω : Ω, mu4 (ω x₁) * mu4 (ω x₂) * star (mu4 (ω y₁)) * star (mu4 (ω y₂))) *
            ∑ m : Fin n → F, e (dotProd m (x₁.val + x₂.val - y₁.val - y₂.val))).re ≤
      2 * (V.card : ℝ) ^ 2 * cΩ := by
    calc
      _ ≤ ∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V}, ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
            ((if x₁ = y₁ ∧ x₂ = y₂ then cΩ else 0) + (if x₁ = y₂ ∧ x₂ = y₁ then cΩ else 0)) :=
          Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦
            Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum fun y₂ _ ↦ hterm_re x₁ x₂ y₁ y₂
      _ = (∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V}, ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
              if x₁ = y₁ ∧ x₂ = y₂ then cΩ else 0) +
            (∑ x₁ : {x // x ∈ V}, ∑ x₂ : {x // x ∈ V}, ∑ y₁ : {x // x ∈ V}, ∑ y₂ : {x // x ∈ V},
              if x₁ = y₂ ∧ x₂ = y₁ then cΩ else 0) := by simp only [Finset.sum_add_distrib]
      _ = 2 * (V.card : ℝ) ^ 2 * cΩ := by
          rw [sum_ite_pair_left_eq, sum_ite_pair_swap_eq, Fintype.card_coe]; ring
  calc
    (V.card : ℝ)⁻¹ ^ 4 * _
      ≤ (V.card : ℝ)⁻¹ ^ 4 * (2 * (V.card : ℝ) ^ 2 * cΩ) :=
        mul_le_mul_of_nonneg_left hsum_re (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) 4)
    _ = (Fintype.card Ω : ℝ) * (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) := by
        dsimp only [cΩ]; field_simp [hV_pos.ne']

/-- **Single-field volume lower bound (all $1 \le r < \infty$)**:
$R^*_V(p \to r) \ge 2^{-1/2}\,|F|^{n/r}\,|V|^{-1/2}$. -/
theorem extensionBestConst_ge_volume {F : Type*} [CommRing F] [Fintype F]
    {n : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤) :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
        (V.card : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      extensionBestConst e V p r := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_ge1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr1
  have hr_pos : 0 < r.toReal := by linarith
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hr2 : 2 ≤ r
  · have hge := extensionBestConst_ge_volume_of_two_le he hV hp hr2 hrtop
    have htwo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    calc
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
          (V.card : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ 1 * ((Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) * (V.card : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right htwo
            (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hV_pos.le _))
      _ ≤ extensionBestConst e V p r := by simpa using hge
  · have hr_lt2 : r.toReal < 2 := by
      have hlt : r < 2 := lt_of_not_ge hr2
      simpa using ENNReal.toReal_strict_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlt
    let Ω := {x : Fin n → F // x ∈ V} → Fin 4
    let fω : Ω → (Fin n → F) → ℂ := mu4Witness V
    have hfω_norm : ∀ (ω : Ω) {x : Fin n → F}, x ∈ V → ‖fω ω x‖ = 1 := fun ω x hx ↦ by
      simp [fω, mu4Witness, hx, norm_mu4]
    have h4_avg := fourth_moment_mu4_avg_le e hV
    have hΩ_ne : (Finset.univ : Finset Ω).Nonempty := Finset.univ_nonempty
    have hex : ∃ ω ∈ (Finset.univ : Finset Ω),
        ∑ m : Fin n → F, ‖varietyExt e V (fω ω) m‖ ^ 4 ≤
          2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2 := by
      by_contra! hgt
      have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
      have hsum_gt : (Fintype.card Ω : ℝ) * (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) <
          ∑ ω : Ω, ∑ m : Fin n → F, ‖varietyExt e V (fω ω) m‖ ^ 4 := by
        calc
          (Fintype.card Ω : ℝ) * (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2)
            = ∑ _ω : Ω, (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ ω : Ω, ∑ m : Fin n → F, ‖varietyExt e V (fω ω) m‖ ^ 4 :=
              Finset.sum_lt_sum_of_nonempty hΩ_ne fun ω hω ↦ hgt ω hω
      linarith
    rcases hex with ⟨ω, _, h4_le⟩
    have h2_eq := planc_varietyExt_sq he hV (fun x hx ↦ hfω_norm ω hx)
    have h4mr_pos : 0 < 4 - r.toReal := by linarith
    have h2mr_pos : 0 < 2 - r.toReal := by linarith
    let P : ℝ := (4 - r.toReal) / 2
    let Q : ℝ := (4 - r.toReal) / (2 - r.toReal)
    have hPQ : P.HolderConjugate Q := Real.holderConjugate_iff.mpr
      ⟨by dsimp only [P]; linarith, by dsimp only [P, Q]; field_simp [h4mr_pos.ne']; ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin n → F)) hPQ
      (fun m _ ↦ Real.rpow_nonneg (norm_nonneg (varietyExt e V (fω ω) m)) (r.toReal / P))
      (fun m _ ↦ Real.rpow_nonneg (norm_nonneg (varietyExt e V (fω ω) m)) (4 / Q))
    have hLHS : ∑ m : Fin n → F,
          ‖varietyExt e V (fω ω) m‖ ^ (r.toReal / P) *
            ‖varietyExt e V (fω ω) m‖ ^ (4 / Q) =
        (Fintype.card F : ℝ) ^ n / (V.card : ℝ) := by
      rw [← h2_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : varietyExt e V (fω ω) m = 0
      · have hexp1 : r.toReal / P ≠ 0 := (div_pos hr_pos hPQ.pos).ne'
        have hexp2 : 4 / Q ≠ 0 := (div_pos (by norm_num) hPQ.symm.pos).ne'
        simp [hm, Real.zero_rpow hexp1, Real.zero_rpow hexp2]
      · rw [← Real.rpow_add (norm_pos_iff.mpr hm)]
        have hexp : r.toReal / P + 4 / Q = 2 := by
          dsimp only [P, Q]; field_simp [h4mr_pos.ne']; ring
        rw [hexp, Real.rpow_two]
    have hA : (∑ m : Fin n → F, (‖varietyExt e V (fω ω) m‖ ^ (r.toReal / P)) ^ P) ^ (1 / P) =
        ambientLpNorm r (varietyExt e V (fω ω)) ^ (2 * r.toReal / (4 - r.toReal)) := by
      have hsum : ∑ m : Fin n → F, (‖varietyExt e V (fω ω) m‖ ^ (r.toReal / P)) ^ P =
          ambientLpNorm r (varietyExt e V (fω ω)) ^ r.toReal := by
        rw [ambientLpNorm_rpow hr0 hrtop]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hPQ.pos.ne']
      rw [hsum, ← Real.rpow_mul (ambientLpNorm_nonneg _ _)]
      congr 1; dsimp only [P]; field_simp [h4mr_pos.ne']
    have hB : (∑ m : Fin n → F, (‖varietyExt e V (fω ω) m‖ ^ (4 / Q)) ^ Q) ^ (1 / Q) ≤
        (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) ^ ((2 - r.toReal) / (4 - r.toReal)) := by
      have hsum : ∑ m : Fin n → F, (‖varietyExt e V (fω ω) m‖ ^ (4 / Q)) ^ Q =
          ∑ m : Fin n → F, ‖varietyExt e V (fω ω) m‖ ^ 4 := Finset.sum_congr rfl fun m _ ↦ by
        rw [← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hPQ.symm.pos.ne',
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hsum]
      have h1Q : 1 / Q = (2 - r.toReal) / (4 - r.toReal) := by
        dsimp only [Q]; field_simp [h4mr_pos.ne']
      rw [h1Q]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) h4_le
        (div_nonneg h2mr_pos.le h4mr_pos.le)
    rw [hLHS, hA] at hholder
    have hpow_le : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
          (V.card : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * r.toReal / (4 - r.toReal)) ≤
        ambientLpNorm r (varietyExt e V (fω ω)) ^ (2 * r.toReal / (4 - r.toReal)) := by
      have hBpos : 0 < (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) ^
          ((2 - r.toReal) / (4 - r.toReal)) := Real.rpow_pos_of_pos (by positivity) _
      have hdiv := (div_le_iff₀ hBpos).mpr (hholder.trans (mul_le_mul_of_nonneg_left hB
        (Real.rpow_nonneg (ambientLpNorm_nonneg _ _) _)))
      refine le_trans ?_ hdiv
      have h2le : (2 : ℝ) ^ (-(r.toReal / (4 - r.toReal))) ≤
          (2 : ℝ) ^ (-((2 - r.toReal) / (4 - r.toReal))) := Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by
          rw [neg_le_neg_iff, div_le_div_iff_of_pos_right h4mr_pos]; linarith)
      have hsplit_pow : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
            (V.card : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * r.toReal / (4 - r.toReal)) =
          (2 : ℝ) ^ (-(r.toReal / (4 - r.toReal))) *
            ((Fintype.card F : ℝ) ^ (2 * (n : ℝ) / (4 - r.toReal)) *
              (V.card : ℝ) ^ (-(r.toReal / (4 - r.toReal)))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hV_pos.le]
        have he1 : -(1 / 2 : ℝ) * (2 * r.toReal / (4 - r.toReal)) =
            -(r.toReal / (4 - r.toReal)) := by ring
        have he2 : (n : ℝ) / r.toReal * (2 * r.toReal / (4 - r.toReal)) =
            2 * (n : ℝ) / (4 - r.toReal) := by field_simp [hr_pos.ne']
        rw [he1, he2]; ring
      calc
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
            (V.card : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * r.toReal / (4 - r.toReal))
          = (2 : ℝ) ^ (-(r.toReal / (4 - r.toReal))) *
              ((Fintype.card F : ℝ) ^ (2 * (n : ℝ) / (4 - r.toReal)) *
                (V.card : ℝ) ^ (-(r.toReal / (4 - r.toReal)))) := hsplit_pow
        _ ≤ (2 : ℝ) ^ (-((2 - r.toReal) / (4 - r.toReal))) *
              ((Fintype.card F : ℝ) ^ (2 * (n : ℝ) / (4 - r.toReal)) *
                (V.card : ℝ) ^ (-(r.toReal / (4 - r.toReal)))) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = ((Fintype.card F : ℝ) ^ n / (V.card : ℝ)) /
              (2 * (Fintype.card F : ℝ) ^ n / (V.card : ℝ) ^ 2) ^
                ((2 - r.toReal) / (4 - r.toReal)) := by
            rw [Real.div_rpow (by positivity) (sq_nonneg _),
              Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_natCast (Fintype.card F : ℝ) n, ← Real.rpow_natCast (V.card : ℝ) 2,
              ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hV_pos.le, div_div_eq_mul_div,
              eq_div_iff (by positivity)]
            have h2_mul : (2 : ℝ) ^ (-((2 - r.toReal) / (4 - r.toReal))) *
                  (2 : ℝ) ^ ((2 - r.toReal) / (4 - r.toReal)) = 1 := by
              rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
            have hq_mul : (Fintype.card F : ℝ) ^ (2 * (n : ℝ) / (4 - r.toReal)) *
                  (Fintype.card F : ℝ) ^ ((n : ℝ) * ((2 - r.toReal) / (4 - r.toReal))) =
                (Fintype.card F : ℝ) ^ (n : ℝ) := by
              rw [← Real.rpow_add hq_pos]; congr 1; field_simp [h4mr_pos.ne']; ring
            have hV_mul : (V.card : ℝ) ^ (-(r.toReal / (4 - r.toReal))) =
                (V.card : ℝ)⁻¹ *
                  (V.card : ℝ) ^ ((2 : ℝ) * ((2 - r.toReal) / (4 - r.toReal))) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add hV_pos]; congr 1
              field_simp [h4mr_pos.ne']; ring
            calc
              2 ^ (-((2 - r.toReal) / (4 - r.toReal))) *
                    ((Fintype.card F : ℝ) ^ (2 * (n : ℝ) / (4 - r.toReal)) *
                      (V.card : ℝ) ^ (-(r.toReal / (4 - r.toReal)))) *
                  (2 ^ ((2 - r.toReal) / (4 - r.toReal)) *
                    (Fintype.card F : ℝ) ^ ((n : ℝ) * ((2 - r.toReal) / (4 - r.toReal))))
                = (2 ^ (-((2 - r.toReal) / (4 - r.toReal))) *
                      2 ^ ((2 - r.toReal) / (4 - r.toReal))) *
                    ((Fintype.card F : ℝ) ^ (2 * (n : ℝ) / (4 - r.toReal)) *
                      (Fintype.card F : ℝ) ^ ((n : ℝ) * ((2 - r.toReal) / (4 - r.toReal)))) *
                    (V.card : ℝ) ^ (-(r.toReal / (4 - r.toReal))) := by ring
              _ = 1 * (Fintype.card F : ℝ) ^ (n : ℝ) *
                    ((V.card : ℝ)⁻¹ *
                      (V.card : ℝ) ^ ((2 : ℝ) * ((2 - r.toReal) / (4 - r.toReal)))) := by
                  rw [h2_mul, hq_mul, hV_mul]
              _ = (Fintype.card F : ℝ) ^ (n : ℝ) / (V.card : ℝ) *
                    (V.card : ℝ) ^ ((2 : ℕ) * ((2 - r.toReal) / (4 - r.toReal))) := by
                  simp [div_eq_mul_inv, mul_assoc]
    have hexp_cancel : (2 * r.toReal / (4 - r.toReal)) * ((4 - r.toReal) / (2 * r.toReal)) = 1 := by
      field_simp [h4mr_pos.ne', hr_pos.ne']
    have hnorm_ge : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
          (V.card : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ambientLpNorm r (varietyExt e V (fω ω)) := by
      calc
        _ = (((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) *
              (V.card : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * r.toReal / (4 - r.toReal))) ^
              ((4 - r.toReal) / (2 * r.toReal)) := by
            rw [← Real.rpow_mul (by positivity), hexp_cancel, Real.rpow_one]
        _ ≤ (ambientLpNorm r (varietyExt e V (fω ω)) ^ (2 * r.toReal / (4 - r.toReal))) ^
              ((4 - r.toReal) / (2 * r.toReal)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le (by positivity)
        _ = ambientLpNorm r (varietyExt e V (fω ω)) := by
            rw [← Real.rpow_mul (ambientLpNorm_nonneg _ _), hexp_cancel, Real.rpow_one]
    have hconst : varietyLpNorm V p (fω ω) = 1 :=
      varietyLpNorm_of_norm_eq_one_on hV hp0 (fun x hx ↦ hfω_norm ω hx)
    exact le_extensionBestConst_of_witness e hV hp hr1 (fω ω)
      (by simpa [hconst] using hnorm_ge) (by simp [hconst])

/-- **Single-field affine-subspace lower bound**: if $H = v_0 + W \subseteq V$ is an affine
subspace over a finite field $F$, then for all $1 \le p \le \infty$ and finite $1 \le r < \infty$,
$R^*_V(p \to r) \ge (|F|^n / |H|)^{1 / r}\,(|H| / |V|)^{1 - 1 / p}$. -/
theorem extensionBestConst_ge_affineSubspace {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (e : AddChar F ℂ) {V : Finset (Fin n → F)} (hV : V.Nonempty)
    (W : Submodule F (Fin n → F)) (v₀ : Fin n → F) (H : Finset (Fin n → F))
    (hH_eq : ∀ x, x ∈ H ↔ x - v₀ ∈ W) (hHV : H ⊆ V)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤) :
    ((Fintype.card F : ℝ) ^ n / (H.card : ℝ)) ^ (1 / r.toReal) *
        ((H.card : ℝ) / (V.card : ℝ)) ^ (1 - (p⁻¹).toReal) ≤
      extensionBestConst e V p r := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hH_ne : H.Nonempty := ⟨v₀, (hH_eq v₀).mpr (by simp)⟩
  have hH_pos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH_ne.card_pos
  have hV_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  let Φ : (Fin n → F) →ₗ[F] Module.Dual F W :=
    { toFun := fun m ↦ { toFun := fun w ↦ dotProd m w.val
                         map_add' := fun a b ↦ dotProd_add_right m a.val b.val
                         map_smul' := fun c a ↦ by simp [dotProd_smul_right] }
      map_add' := fun m₁ m₂ ↦ by ext ⟨w, _⟩; exact dotProd_add_left m₁ m₂ w
      map_smul' := fun c m ↦ by ext ⟨w, _⟩; simp [dotProd_smul_left] }
  have hΦ_surj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr W.subtype_injective)
    let ψ' : Module.Dual F (Fin n → F) := ψ.comp π
    refine ⟨fun i ↦ ψ' (Pi.single i 1), ?_⟩
    ext ⟨w, hw⟩
    have hw_sum : w = ∑ i : Fin n, w i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hπ_w : π w = ⟨w, hw⟩ := by
      have := LinearMap.congr_fun hπ ⟨w, hw⟩
      simpa using this
    calc
      Φ (fun i ↦ ψ' (Pi.single i 1)) ⟨w, hw⟩
        = ∑ i : Fin n, ψ' (Pi.single i 1) * w i := rfl
      _ = ψ' (∑ i : Fin n, w i • Pi.single i 1) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ψ ⟨w, hw⟩ := by rw [← hw_sum]; simp [ψ', hπ_w]
  let Wperp : Finset (Fin n → F) := Finset.univ.filter fun m ↦ m ∈ LinearMap.ker Φ
  have hW_card : Fintype.card W = H.card := by
    rw [← Fintype.card_coe H]
    refine Fintype.card_congr ?_
    exact { toFun := fun w ↦ ⟨v₀ + w.val, (hH_eq _).mpr (by simp [w.property])⟩
            invFun := fun x ↦ ⟨x.val - v₀, (hH_eq x.val).mp x.property⟩
            left_inv := fun w ↦ by ext; simp
            right_inv := fun x ↦ by ext; simp }
  have hWperp_card : (Wperp.card : ℝ) = (Fintype.card F : ℝ) ^ n / (H.card : ℝ) := by
    have hker_card : Wperp.card = Fintype.card (LinearMap.ker Φ) := by
      simpa [Wperp] using (Fintype.card_subtype (fun m : Fin n → F ↦ m ∈ LinearMap.ker Φ)).symm
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hrange : Module.finrank F (LinearMap.range Φ) = Module.finrank F W := by
      rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Subspace.dual_finrank_eq]
    have hfin : Module.finrank F W + Module.finrank F (LinearMap.ker Φ) = n := by
      rw [← hrange, hrk, Module.finrank_fin_fun]
    have hcard_nat : Wperp.card * H.card = Fintype.card F ^ n := by
      rw [hker_card, ← hW_card, Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker Φ),
        Module.card_eq_pow_finrank (K := F) (V := W), ← pow_add, add_comm, hfin]
    exact (eq_div_iff hH_pos.ne').mpr (by exact_mod_cast hcard_nat)
  let fH : (Fin n → F) → ℂ := fun x ↦ if x ∈ H then 1 else 0
  have hfH_norm : varietyLpNorm V p fH = ((H.card : ℝ) / (V.card : ℝ)) ^ (p⁻¹).toReal :=
    varietyLpNorm_indicator hH_ne hHV hp0
  have hext_on : ∀ m ∈ Wperp, ‖varietyExt e V fH m‖ = (H.card : ℝ) / (V.card : ℝ) := fun m hm ↦ by
    have hker : ∀ w ∈ W, dotProd m w = 0 := fun w hw ↦ by
      have hm' : Φ m = 0 := (Finset.mem_filter.mp hm).2
      exact LinearMap.congr_fun hm' ⟨w, hw⟩
    have hdot_eq : ∀ x ∈ H, dotProd m x = dotProd m v₀ := fun x hx ↦ by
      have h1 : x = v₀ + (x - v₀) := by abel
      rw [h1, dotProd_add_right, hker (x - v₀) ((hH_eq x).mp hx), add_zero]
    rw [varietyExt_def]
    have hsum : ∑ x ∈ V, fH x * e (dotProd m x) = (H.card : ℂ) * e (dotProd m v₀) := by
      have hite : ∀ x ∈ V, fH x * e (dotProd m x) =
          if x ∈ H then e (dotProd m v₀) else 0 := fun x _ ↦ by
        by_cases hx : x ∈ H <;> simp [fH, hx, hdot_eq]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hHV,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      norm_addChar_eq_one, mul_one, inv_mul_eq_div]
  have hlower : ((Fintype.card F : ℝ) ^ n / (H.card : ℝ)) ^ (1 / r.toReal) *
        ((H.card : ℝ) / (V.card : ℝ)) ≤ ambientLpNorm r (varietyExt e V fH) := by
    rw [ambientLpNorm_eq_ffLpNorm hr0 hrtop, ffLpNorm_def]
    have hsum_ge : (Wperp.card : ℝ) * ((H.card : ℝ) / (V.card : ℝ)) ^ r.toReal ≤
        ∑ m : Fin n → F, ‖varietyExt e V fH m‖ ^ r.toReal := by
      calc
        (Wperp.card : ℝ) * ((H.card : ℝ) / (V.card : ℝ)) ^ r.toReal
          = ∑ _m ∈ Wperp, ((H.card : ℝ) / (V.card : ℝ)) ^ r.toReal := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ m ∈ Wperp, ‖varietyExt e V fH m‖ ^ r.toReal :=
            Finset.sum_congr rfl fun m hm ↦ by rw [hext_on m hm]
        _ ≤ ∑ m : Fin n → F, ‖varietyExt e V fH m‖ ^ r.toReal := Finset.sum_le_univ_sum_of_nonneg
            fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (by positivity) _)) hsum_ge (div_nonneg zero_le_one hr_pos.le)
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one,
      hWperp_card] at hpow
    exact hpow
  have hconst_pos : 0 < varietyLpNorm V p fH := by
    rw [hfH_norm]; exact Real.rpow_pos_of_pos (div_pos hH_pos hV_pos) _
  have hsplit : ((Fintype.card F : ℝ) ^ n / (H.card : ℝ)) ^ (1 / r.toReal) *
        ((H.card : ℝ) / (V.card : ℝ)) ^ (1 - (p⁻¹).toReal) * varietyLpNorm V p fH =
      ((Fintype.card F : ℝ) ^ n / (H.card : ℝ)) ^ (1 / r.toReal) *
        ((H.card : ℝ) / (V.card : ℝ)) := by
    rw [hfH_norm, mul_assoc, ← Real.rpow_add (div_pos hH_pos hV_pos), sub_add_cancel, Real.rpow_one]
  exact le_extensionBestConst_of_witness e hV hp hr1 fH (hsplit.symm ▸ hlower) hconst_pos

private lemma rpow_le_const_of_large_cards {α C : ℝ} (hC : 0 < C)
    (h : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ (q : ℝ) ^ α ≤ C) : α ≤ 0 := by
  by_contra! hpos
  obtain ⟨M, hM⟩ := exists_nat_gt (C ^ (1 / α))
  obtain ⟨q, hMq, hqC⟩ := h (max M 1)
  have hMqR : (M : ℝ) ≤ q := by exact_mod_cast (le_max_left M 1).trans hMq
  have hpow : C < (q : ℝ) ^ α := by
    have hlt : C ^ (1 / α) < (q : ℝ) := hM.trans_le hMqR
    calc
      C = (C ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hpos.ne', Real.rpow_one]
      _ < (q : ℝ) ^ α := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hlt hpos
  linarith

universe u in
/-- **Mockenhaupt--Tao uniform-in-$q$ exponent necessary conditions**: if $R^*_V(p \to r) \le C$
holds for arbitrarily large finite fields $F$ with $|V| = |F|^s$ and an affine subspace
$H \subseteq V$ of size $|H| = |F|^k$, then $n / r \le s / 2$ and
$(n - k) / r \le (1 - 1 / p)(s - k)$. -/
theorem necessary_exponents_of_uniform_extensionBestConst {n : ℕ} {s k C : ℝ}
    (hk_pos : 0 < k) (hk_le : k ≤ s) (hC : 0 < C) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr1 : 1 ≤ r)
    (h : ∀ N : ℕ, ∃ (F : Type u) (_ : Field F) (_ : Fintype F)
      (e : AddChar F ℂ) (V : Finset (Fin n → F)) (W : Submodule F (Fin n → F))
      (v₀ : Fin n → F) (H : Finset (Fin n → F)),
      e.IsPrimitive ∧ N ≤ Fintype.card F ∧
      (V.card : ℝ) = (Fintype.card F : ℝ) ^ s ∧
      (∀ x, x ∈ H ↔ x - v₀ ∈ W) ∧ H ⊆ V ∧ (H.card : ℝ) = (Fintype.card F : ℝ) ^ k ∧
      extensionBestConst e V p r ≤ C) :
    (r⁻¹).toReal * (n : ℝ) ≤ s / 2 ∧
      (r⁻¹).toReal * ((n : ℝ) - k) ≤ (1 - (p⁻¹).toReal) * (s - k) := by
  by_cases hrtop : r = ⊤
  · subst hrtop
    have hp1 : (p⁻¹).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp)
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, zero_mul]
    exact ⟨by linarith, mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hk_le)⟩
  · have hvol : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧
        (q : ℝ) ^ ((n : ℝ) / r.toReal - s / 2) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * C := fun N ↦ by
      obtain ⟨F, _, _, e, V, _, _, _, he, hN, hV_card, _, _, _, hbest⟩ := h (max N 1)
      have hq1 : 1 ≤ Fintype.card F := (le_max_right N 1).trans hN
      have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr hq1
      have hV_ne : V.Nonempty := by
        rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ), hV_card]
        exact Real.rpow_pos_of_pos hq_pos _
      have hlb := (extensionBestConst_ge_volume he hV_ne hp hr1 hrtop).trans hbest
      refine ⟨Fintype.card F, (le_max_left N 1).trans hN, ?_⟩
      have hpow : (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal - s / 2) =
          (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) * (V.card : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hV_card, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]; congr 1; ring
      rw [hpow]
      have htwo_eq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      calc
        (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) * (V.card : ℝ) ^ (-(1 / 2 : ℝ))
          = (2 : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Fintype.card F : ℝ) ^ ((n : ℝ) / r.toReal) * (V.card : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm ((2 : ℝ) ^ (1 / 2 : ℝ)), htwo_eq, one_mul]
        _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * C := mul_le_mul_of_nonneg_left hlb (by positivity)
    have hsub : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧
        (q : ℝ) ^ (((n : ℝ) - k) / r.toReal - (1 - (p⁻¹).toReal) * (s - k)) ≤ C := fun N ↦ by
      obtain ⟨F, _, _, e, V, W, v₀, H, _, hN, hV_card, hH_eq, hHV, hH_card, hbest⟩ :=
        h (max N 1)
      have hq1 : 1 ≤ Fintype.card F := (le_max_right N 1).trans hN
      have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr hq1
      have hV_ne : V.Nonempty := by
        rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ), hV_card]
        exact Real.rpow_pos_of_pos hq_pos _
      have hlb :=
        (extensionBestConst_ge_affineSubspace e hV_ne W v₀ H hH_eq hHV hp hr1 hrtop).trans hbest
      refine ⟨Fintype.card F, (le_max_left N 1).trans hN, ?_⟩
      have hpow :
          (Fintype.card F : ℝ) ^ (((n : ℝ) - k) / r.toReal - (1 - (p⁻¹).toReal) * (s - k)) =
            ((Fintype.card F : ℝ) ^ n / (H.card : ℝ)) ^ (1 / r.toReal) *
              ((H.card : ℝ) / (V.card : ℝ)) ^ (1 - (p⁻¹).toReal) := by
        rw [hH_card, hV_card, ← Real.rpow_natCast (Fintype.card F : ℝ), ← Real.rpow_sub hq_pos,
          ← Real.rpow_sub hq_pos, ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le,
          ← Real.rpow_add hq_pos]
        congr 1; ring
      rwa [hpow]
    have h1 := rpow_le_const_of_large_cards (mul_pos (by positivity) hC) hvol
    have h2 := rpow_le_const_of_large_cards hC hsub
    rw [ENNReal.toReal_inv, inv_mul_eq_div, inv_mul_eq_div]
    exact ⟨sub_nonpos.mp h1, sub_nonpos.mp h2⟩

universe u in
/-- Explicit lower bounds on $r$ from uniform-in-$q$ boundedness of $R^*_V(p \to r)$ when
$1 < p \le \infty$ and $0 < k < s$. -/
theorem necessary_r_ge_of_uniform_extensionBestConst {n : ℕ} {s k C : ℝ}
    (hk_pos : 0 < k) (hk_lt : k < s) (hC : 0 < C) {p r : ℝ≥0∞}
    (hp : 1 < p) (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤)
    (h : ∀ N : ℕ, ∃ (F : Type u) (_ : Field F) (_ : Fintype F)
      (e : AddChar F ℂ) (V : Finset (Fin n → F)) (W : Submodule F (Fin n → F))
      (v₀ : Fin n → F) (H : Finset (Fin n → F)),
      e.IsPrimitive ∧ N ≤ Fintype.card F ∧
      (V.card : ℝ) = (Fintype.card F : ℝ) ^ s ∧
      (∀ x, x ∈ H ↔ x - v₀ ∈ W) ∧ H ⊆ V ∧ (H.card : ℝ) = (Fintype.card F : ℝ) ^ k ∧
      extensionBestConst e V p r ≤ C) :
    2 * (n : ℝ) / s ≤ r.toReal ∧
      (1 - (p⁻¹).toReal)⁻¹ * (((n : ℝ) - k) / (s - k)) ≤ r.toReal := by
  obtain ⟨h1, h2⟩ := necessary_exponents_of_uniform_extensionBestConst hk_pos hk_lt.le hC
    hp.le hr1 h
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hrtop
  have hs_pos : 0 < s := hk_pos.trans hk_lt
  have hsk_pos : 0 < s - k := sub_pos.mpr hk_lt
  have hp_inv_lt : (p⁻¹).toReal < 1 := by
    have hinv_lt : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hinv_lt
  have h1p_pos : 0 < 1 - (p⁻¹).toReal := sub_pos.mpr hp_inv_lt
  rw [ENNReal.toReal_inv, inv_mul_eq_div] at h1 h2
  refine ⟨(div_le_iff₀ hs_pos).mpr ?_, ?_⟩
  · have := (div_le_iff₀ hr_pos).mp h1; linarith
  · have h2' : ((n : ℝ) - k) / (s - k) ≤ (1 - (p⁻¹).toReal) * r.toReal :=
      (div_le_iff₀ hsk_pos).mpr (by
        calc
          (n : ℝ) - k ≤ (1 - (p⁻¹).toReal) * (s - k) * r.toReal := (div_le_iff₀ hr_pos).mp h2
          _ = (1 - (p⁻¹).toReal) * r.toReal * (s - k) := by ring)
    calc
      (1 - (p⁻¹).toReal)⁻¹ * (((n : ℝ) - k) / (s - k))
        ≤ (1 - (p⁻¹).toReal)⁻¹ * ((1 - (p⁻¹).toReal) * r.toReal) :=
          mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr h1p_pos.le)
      _ = r.toReal := inv_mul_cancel_left₀ h1p_pos.ne' _

universe u in
/-- Degenerate endpoint necessary condition: if $p = 1$ or $s = k$ with $s < n$, uniform-in-$q$
boundedness of $R^*_V(p \to r)$ forces $r = \infty$. -/
theorem necessary_r_eq_top_of_uniform_extensionBestConst {n : ℕ} {s k C : ℝ}
    (hs_lt : s < n) (hk_pos : 0 < k) (hk_le : k ≤ s) (hC : 0 < C) {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr1 : 1 ≤ r) (hdeg : p = 1 ∨ s = k)
    (h : ∀ N : ℕ, ∃ (F : Type u) (_ : Field F) (_ : Fintype F)
      (e : AddChar F ℂ) (V : Finset (Fin n → F)) (W : Submodule F (Fin n → F))
      (v₀ : Fin n → F) (H : Finset (Fin n → F)),
      e.IsPrimitive ∧ N ≤ Fintype.card F ∧
      (V.card : ℝ) = (Fintype.card F : ℝ) ^ s ∧
      (∀ x, x ∈ H ↔ x - v₀ ∈ W) ∧ H ⊆ V ∧ (H.card : ℝ) = (Fintype.card F : ℝ) ^ k ∧
      extensionBestConst e V p r ≤ C) : r = ⊤ := by
  by_contra hrtop
  have h2 := (necessary_exponents_of_uniform_extensionBestConst hk_pos hk_le hC hp hr1 h).2
  have hr_pos : 0 < (r⁻¹).toReal := by
    rw [ENNReal.toReal_inv, inv_pos]
    exact ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hrtop
  have hnk_pos : 0 < (n : ℝ) - k := by linarith
  have hRHS : (1 - (p⁻¹).toReal) * (s - k) = 0 := by rcases hdeg with rfl | rfl <;> simp
  linarith [mul_pos hr_pos hnk_pos]

end NecessaryConditions

/-! ### 7. Concrete Witnesses over `ZMod 3` -/

section ConcreteWitnesses

theorem card_paraboloidFinset_zmod3 : (paraboloidFinset (ZMod 3) 2).card = 9 := by
  simp [ZMod.card]

theorem norm_varietyExt_one_paraboloidFinset_zmod3_le (m : Fin 3 → ZMod 3) (hm : m ≠ 0) :
    ‖varietyExt (ZMod.stdAddChar (N := 3)) (paraboloidFinset (ZMod 3) 2) 1 m‖ ≤
      (3 : ℝ) ^ (-(2 : ℝ) / 2) := by
  let x := (coordSplitEquiv (ZMod 3) 2).symm m
  have hx : x ≠ 0 := by
    intro h
    apply hm
    rw [← (coordSplitEquiv (ZMod 3) 2).apply_symm_apply m]
    change coordSplitEquiv (ZMod 3) 2 x = 0
    rw [h]
    ext i; fin_cases i <;> rfl
  have heq : varietyExt (ZMod.stdAddChar (N := 3)) (paraboloidFinset (ZMod 3) 2) 1 m =
      paraboloidKernel (ZMod.stdAddChar (N := 3)) x := by
    rw [paraboloidKernel_of_ne_zero _ hx]
    have h1 := varietyExt_paraboloidFinset_eq (ZMod.stdAddChar (N := 3))
      (1 : (Fin 2 → ZMod 3) × ZMod 3 → ℂ) x
    change varietyExt (ZMod.stdAddChar (N := 3)) (paraboloidFinset (ZMod 3) 2) 1
        (coordSplitEquiv (ZMod 3) 2 x) = paraboloidExt (ZMod.stdAddChar (N := 3)) 1 x at h1
    simpa only [x, Equiv.apply_symm_apply] using h1
  rw [heq]
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  simpa [ZMod.card] using norm_paraboloidKernel_le hchar (ZMod.isPrimitive_stdAddChar 3) x

theorem extensionBestConst_paraboloidFinset_zmod3_two_four_le :
    extensionBestConst (ZMod.stdAddChar (N := 3)) (paraboloidFinset (ZMod 3) 2) 2 4 ≤
      Real.sqrt 2 := by
  have hcard : (1 : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (2 : ℝ) ≤
      ((paraboloidFinset (ZMod 3) 2).card : ℝ) := by
    rw [card_paraboloidFinset_zmod3, ZMod.card]; norm_num
  have hst := extensionBestConst_two_le_stein_tomas (n := 3) (ZMod.isPrimitive_stdAddChar 3)
    (paraboloidFinset_nonempty (ZMod 3) 2) (s := 2) (k := 2) (cV := 1) (CK := 1)
    (by norm_num) (by norm_num) one_pos one_pos hcard
    (fun m hm ↦ by simpa [ZMod.card] using norm_varietyExt_one_paraboloidFinset_zmod3_le m hm)
    (r := 4) (by norm_num)
  norm_num at hst
  exact hst

theorem extensionBestConst_paraboloidFinset_zmod3_two_four_ge :
    (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      extensionBestConst (ZMod.stdAddChar (N := 3)) (paraboloidFinset (ZMod 3) 2) 2 4 := by
  have hge := extensionBestConst_ge_volume_of_two_le (n := 3) (ZMod.isPrimitive_stdAddChar 3)
    (paraboloidFinset_nonempty (ZMod 3) 2) (p := 2) (r := 4) (by norm_num) (by norm_num) (by simp)
  have hpow : (Fintype.card (ZMod 3) : ℝ) ^ ((3 : ℝ) / (4 : ℝ≥0∞).toReal) *
      ((paraboloidFinset (ZMod 3) 2).card : ℝ) ^ (-(1 / 2 : ℝ)) = (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [ZMod.card, card_paraboloidFinset_zmod3, ENNReal.toReal_ofNat]
    norm_num
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
    norm_num
  exact hpow ▸ hge

theorem paraboloidExt_zmod3_two_four_le (f : (Fin 2 → ZMod 3) × ZMod 3 → ℂ) :
    ffLpNorm 4 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
      Real.sqrt 2 * paraboloidLpNorm 2 f := by
  have h := (extensionBestConst_paraboloidFinset_le_iff (m := 2) (ZMod.stdAddChar (N := 3))
    (p := 2) (r := 4) (C := Real.sqrt 2) (by norm_num) (by norm_num) (Real.sqrt_nonneg _)).mp
  simp only [ENNReal.ofReal_ofNat] at h
  exact h extensionBestConst_paraboloidFinset_zmod3_two_four_le f

end ConcreteWitnesses

end FiniteFieldRestriction
