module

public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Polynomial Weights, Almost-Orthogonality, Bernstein, and Affine Rescaling

Supporting harmonic-analysis infrastructure for Bourgain–Demeter $\ell^2(L^p)$ decoupling:
axis-aligned polynomial weights, lattice sums, weighted $L^2$ almost-orthogonality, isotropic and
anisotropic weighted Bernstein inequalities, and universal affine frequency rescaling.

## Main declarations

* `MeasureTheory.prodWeight`, `MeasureTheory.intPoint`, `MeasureTheory.prodWeightMeasure`:
  product polynomial weights, scaled lattice points, and weighted Lebesgue measures.
* `MeasureTheory.prodWeight_peetre`, `MeasureTheory.prodWeight_le_comp_linear`,
  `MeasureTheory.tsum_prodWeight_intPoint_le`, `MeasureTheory.lintegral_prodWeight_le`:
  Peetre, linear-map comparison, lattice-sum, and total-mass weight bounds.
* `MeasureTheory.weighted_l2_almost_orthogonality`: weighted $L^2$ almost-orthogonality.
* `MeasureTheory.weighted_bernstein_lq_pointwise`, `MeasureTheory.weighted_bernstein_l2_to_lp`,
  `MeasureTheory.anisotropic_bernstein_lq_pointwise`: isotropic and anisotropic Bernstein bounds.
* `MeasureTheory.freqAffineSchwartz`, `MeasureTheory.eLpNorm_freqAffineSchwartz`,
  `MeasureTheory.decoupling_iff_freqAffineSchwartz`: affine frequency rescaling and invariance.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform ContinuousLinearMap
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Product Polynomial Weight and Weighted Measure -/

section ProdWeight

/-- Axis-aligned product polynomial weight `x ↦ ∏ i, (1 + |x i - c i| / L) ^ (-E)` on `ℝ^n`. -/
noncomputable def prodWeight {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, (1 + |x i - c i| / L) ^ (-E)

/-- Scaled integer lattice point `i ↦ L * k i` in `EuclideanSpace ℝ (Fin n)`. -/
def intPoint {n : ℕ} (L : ℝ) (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ L * (k i : ℝ))

/-- Weighted Lebesgue measure `volume.withDensity (ofReal ∘ prodWeight E c L)`. -/
noncomputable def prodWeightMeasure {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (prodWeight E c L x))

/-- Coordinate evaluation of a scaled lattice point `intPoint L k`. -/
@[simp] lemma intPoint_apply {n : ℕ} (L : ℝ) (k : Fin n → ℤ) (i : Fin n) :
    intPoint L k i = L * (k i : ℝ) := rfl

/-- Definitional unfolding of `prodWeight`. -/
lemma prodWeight_def {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    prodWeight E c L x = ∏ i : Fin n, (1 + |x i - c i| / L) ^ (-E) := rfl

/-- Strict positivity of `prodWeight E c L x` for `L > 0`. -/
lemma prodWeight_pos {n : ℕ} {E L : ℝ} (hL : 0 < L)
    (c x : EuclideanSpace ℝ (Fin n)) : 0 < prodWeight E c L x :=
  Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of `prodWeight E c L x` for `L > 0`. -/
lemma prodWeight_nonneg {n : ℕ} {E L : ℝ} (hL : 0 < L)
    (c x : EuclideanSpace ℝ (Fin n)) : 0 ≤ prodWeight E c L x :=
  (prodWeight_pos hL c x).le

/-- Upper bound `prodWeight E c L x ≤ 1` for `E ≥ 0` and `L > 0`. -/
lemma prodWeight_le_one {n : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 0 < L)
    (c x : EuclideanSpace ℝ (Fin n)) : prodWeight E c L x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun _ _ ↦
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (neg_nonpos.mpr hE)

/-- Evaluation `prodWeight E c L c = 1` at the center `c`. -/
@[simp] lemma prodWeight_self {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    prodWeight E c L c = 1 := by simp [prodWeight]

/-- Translation invariance `prodWeight E c L x = prodWeight E 0 L (x - c)`. -/
lemma prodWeight_sub {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    prodWeight E c L x = prodWeight E 0 L (x - c) := by simp [prodWeight]

/-- Rescaling `prodWeight E c L x = prodWeight E 0 1 (L⁻¹ • (x - c))` for `L > 0`. -/
lemma prodWeight_scale_one {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin n)) :
    prodWeight E c L x = prodWeight E 0 1 (L⁻¹ • (x - c)) :=
  Finset.prod_congr rfl fun _ _ ↦ by
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      PiLp.zero_apply, sub_zero, div_one, abs_mul, abs_inv, abs_of_pos hL]; rw [div_eq_inv_mul]

private lemma prodWeight_zero_sub_eq {n : ℕ} (E L : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    prodWeight E 0 L (x - y) = prodWeight E x L y :=
  Finset.prod_congr rfl fun i _ ↦ by
    have h1 : (x - y) i - (0 : EuclideanSpace ℝ (Fin n)) i = x i - y i := by simp
    rw [h1, abs_sub_comm]

/-- Multiplicativity of `prodWeight` in its decay exponent. -/
lemma prodWeight_add_exp {n : ℕ} (E₁ E₂ : ℝ) (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin n)) :
    prodWeight (E₁ + E₂) c L x = prodWeight E₁ c L x * prodWeight E₂ c L x := by
  simp only [prodWeight, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [neg_add, Real.rpow_add (by positivity)]

/-- Power law `prodWeight E c L x ^ r = prodWeight (E * r) c L x` for `L > 0`. -/
lemma prodWeight_rpow {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    prodWeight E c L x ^ r = prodWeight (E * r) c L x := by
  rw [prodWeight, prodWeight,
    ← Real.finsetProd_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [← Real.rpow_mul (by positivity), neg_mul]

/-- Antitonicity of `prodWeight` in the decay exponent `E`. -/
lemma prodWeight_mono_exp {n : ℕ} {E₁ E₂ L : ℝ} (hE : E₁ ≤ E₂) (hL : 0 < L)
    (c x : EuclideanSpace ℝ (Fin n)) :
    prodWeight E₂ c L x ≤ prodWeight E₁ c L x :=
  Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun _ _ ↦
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (neg_le_neg hE)

/-- Monotonicity of `prodWeight` in the spatial scale `L` for `E ≥ 0`. -/
lemma prodWeight_mono_scale {n : ℕ} {E L₁ L₂ : ℝ} (hE : 0 ≤ E) (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂)
    (c x : EuclideanSpace ℝ (Fin n)) :
    prodWeight E c L₁ x ≤ prodWeight E c L₂ x := by
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hL
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
  have hdiv : |x i - c i| / L₂ ≤ |x i - c i| / L₁ :=
    div_le_div_of_nonneg_left (abs_nonneg _) hL₁ hL
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity) (by linarith) hE)

/-- Lower bound `2 ^ (-E * n) ≤ prodWeight E c L x` on the `ℓ^∞` cube of radius `L` around `c`. -/
lemma prodWeight_ge_on_cube {n : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 0 < L)
    {c x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i : Fin n, |x i - c i| ≤ L) :
    (2 : ℝ) ^ (-E * (n : ℝ)) ≤ prodWeight E c L x := by
  calc (2 : ℝ) ^ (-E * (n : ℝ))
      = ∏ _ : Fin n, (2 : ℝ) ^ (-E) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
    _ ≤ prodWeight E c L x := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by norm_num) _) fun i _ ↦ ?_
        have hle : 1 + |x i - c i| / L ≤ 2 := by linarith [(div_le_one hL).mpr (hx i)]
        rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hle hE)

/-- Peetre's inequality: `prodWeight E c L x * prodWeight E 0 L (x - y) ≤ prodWeight E c L y`. -/
lemma prodWeight_peetre {n : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 0 < L)
    (c x y : EuclideanSpace ℝ (Fin n)) :
    prodWeight E c L x * prodWeight E 0 L (x - y) ≤ prodWeight E c L y := by
  simp only [prodWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)) fun i _ ↦ ?_
  have h1 : 0 < 1 + |x i - c i| / L := by positivity
  have h2 : 0 < 1 + |x i - y i| / L := by positivity
  have htri : |y i - c i| ≤ |x i - c i| + |x i - y i| := by
    calc |y i - c i| = |(x i - c i) - (x i - y i)| := by ring_nf
      _ ≤ |x i - c i| + |x i - y i| := abs_sub _ _
  have hmul : 1 + |y i - c i| / L ≤ (1 + |x i - c i| / L) * (1 + |x i - y i| / L) := by
    have hdiv : |y i - c i| / L ≤ |x i - c i| / L + |x i - y i| / L := by
      rw [← add_div]; exact div_le_div_of_nonneg_right htri hL.le
    have hprod : 0 ≤ (|x i - c i| / L) * (|x i - y i| / L) := by positivity
    nlinarith
  have hsub : |(x - y) i - (0 : EuclideanSpace ℝ (Fin n)) i| = |x i - y i| := by simp
  rw [hsub, ← Real.mul_rpow h1.le h2.le, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_le_rpow (by positivity) hmul hE)

/-- Comparison of `prodWeight` under a linear map `T` satisfying coordinatewise `ℓ¹` bound
`|(T v) i| ≤ B * ∑ j, |v j|`. Applies in both directions (to `T` and to `T⁻¹`). -/
lemma prodWeight_le_comp_linear {n : ℕ} {E L B : ℝ} (hE : 0 ≤ E) (hL : 0 < L) (_hB : 0 ≤ B)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : ∀ v i, |(T v) i| ≤ B * ∑ j : Fin n, |v j|) (v : EuclideanSpace ℝ (Fin n)) :
    prodWeight ((n : ℝ) * E) 0 L v ≤
      (max 1 (B * L)) ^ ((n : ℝ) * E) * prodWeight E 0 1 (T v) := by
  set M : ℝ := max 1 (B * L)
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsum_le_prod : ∀ u : Fin n → ℝ, (∀ j, 0 ≤ u j) →
      1 + ∑ j : Fin n, u j ≤ ∏ j : Fin n, (1 + u j) := fun u hu ↦ by
    suffices ∀ s : Finset (Fin n), 1 + ∑ j ∈ s, u j ≤ ∏ j ∈ s, (1 + u j) from this Finset.univ
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.prod_cons]
      have ha : 0 ≤ u a := hu a
      have hs : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j _ ↦ hu j
      nlinarith
  have hcoord : ∀ i : Fin n,
      (M * ∏ j : Fin n, (1 + |v j| / L)) ^ (-E) ≤ (1 + |(T v) i|) ^ (-E) := fun i ↦ by
    have hle : 1 + |(T v) i| ≤ M * ∏ j : Fin n, (1 + |v j| / L) := by
      have h1 : |(T v) i| ≤ (B * L) * ∑ j : Fin n, |v j| / L := by
        have heq : (B * L) * ∑ j : Fin n, |v j| / L = B * ∑ j : Fin n, |v j| := by
          rw [← Finset.sum_div]; field_simp [hL.ne']
        rw [heq]; exact hT v i
      have h2 : 1 + |(T v) i| ≤ M * (1 + ∑ j : Fin n, |v j| / L) := by
        have hBL : B * L ≤ M := le_max_right _ _; have hM1 : 1 ≤ M := le_max_left _ _
        have hsn : 0 ≤ ∑ j : Fin n, |v j| / L := Finset.sum_nonneg fun _ _ ↦ by positivity
        nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_left
        (hsum_le_prod (fun j ↦ |v j| / L) (fun _ ↦ by positivity)) hM0.le)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hle hE)
  have hprod : ∏ _i : Fin n, (M * ∏ j : Fin n, (1 + |v j| / L)) ^ (-E) ≤
      prodWeight E 0 1 (T v) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ by
      simpa [prodWeight] using hcoord i
  have hLHS : ∏ _i : Fin n, (M * ∏ j : Fin n, (1 + |v j| / L)) ^ (-E) =
      M ^ (-((n : ℝ) * E)) * prodWeight ((n : ℝ) * E) 0 L v := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.mul_rpow hM0.le
        (Finset.prod_nonneg fun _ _ ↦ by positivity),
      ← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)]
    congr 1
    · congr 1; ring
    · simp only [prodWeight, PiLp.zero_apply, sub_zero]
      exact Finset.prod_congr rfl fun _ _ ↦ by congr 1; ring
  rw [hLHS] at hprod
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hM0.le ((n : ℝ) * E))
  rwa [← mul_assoc, ← Real.rpow_add hM0, add_neg_cancel, Real.rpow_zero, one_mul] at hmul

/-- Continuity of `prodWeight E c L` for `L > 0`. -/
lemma continuous_prodWeight {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L) :
    Continuous (prodWeight E c L) :=
  continuous_finsetProd Finset.univ fun i _ ↦ Continuous.rpow (continuous_const.add
    (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).sub continuous_const).abs.div_const L))
    continuous_const fun _ ↦ Or.inl (by positivity)

/-- Measurability of `prodWeight E c L` for `L > 0`. -/
lemma measurable_prodWeight {n : ℕ} (E : ℝ) (c : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 < L) :
    Measurable (prodWeight E c L) :=
  (continuous_prodWeight E c hL).measurable

private lemma tsum_one_add_nat_inv_sq_le :
    ∑' m : ℕ, ENNReal.ofReal ((1 + (m : ℝ)) ^ (-2 : ℝ)) ≤ ENNReal.ofReal 2 := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases N with _ | N
  · norm_num
  · suffices ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), (1 + (m : ℝ)) ^ (-2 : ℝ) ≤
        2 - 1 / ((k : ℝ) + 1) by
      linarith [this N, show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
    intro k; induction k with
    | zero => norm_num
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hterm : (1 + ((k + 1 : ℕ) : ℝ)) ^ (-2 : ℝ) ≤
          1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, show 1 + ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring,
          inv_eq_one_div, div_sub_div _ _ hpos1.ne' hpos2.ne',
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]; linarith

/-- One-dimensional lattice sum bound `∑' k : ℤ, (1 + |t - k|)^(-E) ≤ 4` for `E ≥ 2`. -/
lemma tsum_one_add_abs_sub_int_rpow_le {E : ℝ} (hE : 2 ≤ E) (t : ℝ) :
    ∑' k : ℤ, ENNReal.ofReal ((1 + |t - (k : ℝ)|) ^ (-E)) ≤ ENNReal.ofReal 4 := by
  let k₀ : ℤ := ⌊t⌋
  let f : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 + |t - (k : ℝ)|) ^ (-E))
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then k₀ + 1 + (p.2 : ℤ) else k₀ - (p.2 : ℤ)
      invFun := fun k ↦ if k₀ < k then (true, (k - (k₀ + 1)).toNat) else (false, (k₀ - k).toNat)
      left_inv := fun ⟨b, m⟩ ↦ by
        cases b
        · simp [show ¬ k₀ < k₀ - (m : ℤ) by omega]
        · simp [show k₀ < k₀ + 1 + (m : ℤ) by omega]
      right_inv := fun k ↦ by
        by_cases hk : k₀ < k
        · simp only [hk, ↓reduceIte]; rw [Int.toNat_of_nonneg (by omega)]; omega
        · simp only [hk, ↓reduceIte, Bool.false_eq_true]
          rw [Int.toNat_of_nonneg (by omega)]; omega }
  have htsum : ∑' k : ℤ, f k =
      (∑' m : ℕ, f (k₀ + 1 + (m : ℤ))) + ∑' m : ℕ, f (k₀ - (m : ℤ)) := by
    rw [← e.tsum_eq, tsum_prod', tsum_fintype, Fintype.sum_bool]; simp [e]
  have hbound : ∀ (g : ℕ → ℤ), (∀ m : ℕ, (m : ℝ) ≤ |t - (g m : ℝ)|) →
      ∑' m : ℕ, f (g m) ≤ ENNReal.ofReal 2 := fun g hg ↦ by
    refine (tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal ?_).trans tsum_one_add_nat_inv_sq_le
    refine (Real.rpow_le_rpow_of_exponent_le (y := -E) (z := -2)
      (le_add_of_nonneg_right (abs_nonneg _)) (by linarith)).trans ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by linarith [hg m]) (by norm_num))
  have h1 := hbound (fun m ↦ k₀ + 1 + (m : ℤ)) fun m ↦ by
    have hlt : t < (k₀ : ℝ) + 1 := Int.lt_floor_add_one t
    rw [abs_of_neg (by push_cast; linarith)]; push_cast; linarith
  have h2 := hbound (fun m ↦ k₀ - (m : ℤ)) fun m ↦ by
    have hle : (k₀ : ℝ) ≤ t := Int.floor_le t
    rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; linarith
  change ∑' k : ℤ, f k ≤ _; rw [htsum]
  calc (∑' m : ℕ, f (k₀ + 1 + (m : ℤ))) + ∑' m : ℕ, f (k₀ - (m : ℤ))
      ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := add_le_add h1 h2
    _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- Multi-dimensional lattice sum upper bound for `prodWeight` (`E ≥ 2`). -/
lemma tsum_prodWeight_intPoint_le {n : ℕ} {E L : ℝ} (hE : 2 ≤ E) (hL : 0 < L)
    (c x : EuclideanSpace ℝ (Fin n)) :
    ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) ≤
      ENNReal.ofReal (4 ^ n) := by
  induction n with
  | zero => simp [prodWeight]
  | succ n ih =>
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun k ↦ Fin.cons_self_tail k }
    let c' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ c i.succ)
    let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ x i.succ)
    rw [← e.tsum_eq, tsum_prod']
    have hsplit : ∀ (a : ℤ) (b : Fin n → ℤ),
        ENNReal.ofReal (prodWeight E (c + intPoint L (Fin.cons a b)) L x) =
          ENNReal.ofReal ((1 + |(x 0 - c 0) / L - (a : ℝ)|) ^ (-E)) *
            ENNReal.ofReal (prodWeight E (c' + intPoint L b) L x') := fun a b ↦ by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      congr 1; rw [prodWeight, Fin.prod_univ_succ]; congr 1
      · congr 1; congr 1
        have h0 : (c + intPoint L (Fin.cons a b)) 0 = c 0 + L * (a : ℝ) := rfl
        rw [h0, sub_add_eq_sub_sub,
          show |x 0 - c 0 - L * (a : ℝ)| / L = |(x 0 - c 0 - L * (a : ℝ)) / L| by
            rw [abs_div, abs_of_pos hL],
          sub_div, mul_div_cancel_left₀ _ hL.ne']
    simp_rw [e, Equiv.coe_fn_mk, hsplit, ENNReal.tsum_mul_left]
    calc ∑' a : ℤ, ENNReal.ofReal ((1 + |(x 0 - c 0) / L - (a : ℝ)|) ^ (-E)) *
            ∑' b : Fin n → ℤ, ENNReal.ofReal (prodWeight E (c' + intPoint L b) L x')
        ≤ ∑' a : ℤ, ENNReal.ofReal ((1 + |(x 0 - c 0) / L - (a : ℝ)|) ^ (-E)) *
            ENNReal.ofReal (4 ^ n) :=
          tsum_le_tsum fun _ ↦ mul_le_mul_right (ih c' x') _
      _ = (∑' a : ℤ, ENNReal.ofReal ((1 + |(x 0 - c 0) / L - (a : ℝ)|) ^ (-E))) *
            ENNReal.ofReal (4 ^ n) := ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (4 ^ n) :=
          mul_le_mul_left (tsum_one_add_abs_sub_int_rpow_le hE _) _
      _ = ENNReal.ofReal (4 ^ (n + 1)) := by rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']

/-- Multi-dimensional lattice sum lower bound for `prodWeight` (`E ≥ 0`). -/
lemma prodWeight_le_tsum_intPoint {n : ℕ} {E L : ℝ} (hE : 0 ≤ E) (hL : 0 < L)
    (c x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ))) ≤
      ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) := by
  let k₀ : Fin n → ℤ := fun i ↦ ⌊(x i - c i) / L⌋
  refine le_trans ?_ (le_tsum (f := fun k ↦ ENNReal.ofReal (prodWeight E (c + intPoint L k) L x))
    k₀)
  refine ENNReal.ofReal_le_ofReal (prodWeight_ge_on_cube hE hL fun i ↦ ?_)
  have h0 : (c + intPoint L k₀) i = c i + L * (k₀ i : ℝ) := rfl
  rw [h0, sub_add_eq_sub_sub]
  have h3 : 0 ≤ x i - c i - L * (k₀ i : ℝ) := by
    linarith [(le_div_iff₀ hL).mp (Int.floor_le ((x i - c i) / L))]
  have h4 : x i - c i - L * (k₀ i : ℝ) < L := by
    linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x i - c i) / L))]
  rw [abs_of_nonneg h3]; exact h4.le

/-- Upper bound on the total integral of `prodWeight E c L` for `E ≥ 2`. -/
lemma lintegral_prodWeight_le {n : ℕ} {E L : ℝ} (hE : 2 ≤ E) (hL : 0 < L)
    (c : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E c L x) ≤
      ENNReal.ofReal (4 ^ n * L ^ n) := by
  have hscale :
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E c L x) =
        ENNReal.ofReal (L ^ n) *
          ∫⁻ u : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E 0 1 u) := by
    have htr : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E c L x) =
        ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E 0 L y) := by
      rw [← (measurePreserving_add_right volume c).lintegral_comp
        (measurable_prodWeight E c hL).ennreal_ofReal]
      exact lintegral_congr fun y ↦ by rw [prodWeight_sub, add_sub_cancel_right]
    rw [htr]
    let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 L hL.ne')
    have hdet : LinearMap.det (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
        L ^ n := by
      have hsmul : (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          L • LinearMap.id := by ext x i; simp [e]
      rw [hsmul, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        ENNReal.ofReal (L ^ n)⁻¹ • volume := by
      have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (f := (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
        (by rw [hdet]; positivity)
      simpa [hdet, abs_of_pos (pow_pos hL n)] using h
    have hcov := lintegral_map (measurable_prodWeight E 0 hL).ennreal_ofReal
      e.continuous.measurable (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [hmap, lintegral_smul_measure] at hcov
    have hinv : ENNReal.ofReal (L ^ n) * ENNReal.ofReal (L ^ n)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (pow_pos hL n).le, mul_inv_cancel₀ (pow_pos hL n).ne',
        ENNReal.ofReal_one]
    have heq : ∫⁻ u : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E 0 L (e u)) =
        ∫⁻ u : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E 0 1 u) :=
      lintegral_congr fun u ↦ by
        rw [prodWeight_scale_one E 0 hL]; simp [e, inv_smul_smul₀ hL.ne']
    rw [heq] at hcov
    calc ∫⁻ y, ENNReal.ofReal (prodWeight E 0 L y)
        = (ENNReal.ofReal (L ^ n) * ENNReal.ofReal (L ^ n)⁻¹) *
            ∫⁻ y, ENNReal.ofReal (prodWeight E 0 L y) := by rw [hinv, one_mul]
      _ = ENNReal.ofReal (L ^ n) * (ENNReal.ofReal (L ^ n)⁻¹ *
            ∫⁻ y, ENNReal.ofReal (prodWeight E 0 L y)) := mul_assoc _ _ _
      _ = ENNReal.ofReal (L ^ n) * ∫⁻ u, ENNReal.ofReal (prodWeight E 0 1 u) := by
          rw [← hcov]; rfl
  rw [hscale]
  have h1 : ∫⁻ u : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E 0 1 u) ≤
      ENNReal.ofReal (4 ^ n) := by
    let Q : Set (EuclideanSpace ℝ (Fin n)) := {u | ∀ i : Fin n, u i ∈ Set.Ico (0 : ℝ) 1}
    have hQ_meas : MeasurableSet Q := by
      rw [show Q = ⋂ i : Fin n, (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) ⁻¹' Set.Ico 0 1 by
        ext u; simp [Q]]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
        (PiLp.continuous_apply 2 _ i).measurable
    have hQ_vol : volume Q = 1 := by
      have hmp := PiLp.volume_preserving_toLp (Fin n)
      have hpre : (WithLp.toLp 2) ⁻¹' Q = Set.univ.pi (fun _ : Fin n ↦ Set.Ico (0 : ℝ) 1) := by
        ext u; simp [Q]
      rw [← hmp.measure_preimage hQ_meas.nullMeasurableSet, hpre, volume_pi_pi]; simp
    have hdisj : Pairwise (fun k₁ k₂ : Fin n → ℤ ↦
        Disjoint ((fun u ↦ u + intPoint 1 k₁) '' Q) ((fun u ↦ u + intPoint 1 k₂) '' Q)) := by
      intro k₁ k₂ hne; rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      apply hne; funext i
      have hi : u₂ i + (k₂ i : ℝ) = u₁ i + (k₁ i : ℝ) := by
        simpa [intPoint] using congrFun (congrArg WithLp.ofLp hEq) i
      have h1i : k₁ i < k₂ i + 1 := by exact_mod_cast (by linarith [(hu₁ i).1, (hu₂ i).2] :
        ((k₁ i : ℤ) : ℝ) < (k₂ i : ℝ) + 1)
      have h2i : k₂ i < k₁ i + 1 := by exact_mod_cast (by linarith [(hu₂ i).1, (hu₁ i).2] :
        ((k₂ i : ℤ) : ℝ) < (k₁ i : ℝ) + 1)
      omega
    have hunion : (⋃ k : Fin n → ℤ, (fun u ↦ u + intPoint 1 k) '' Q) = Set.univ := by
      ext u; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
      refine ⟨fun i ↦ ⌊u i⌋, WithLp.toLp 2 (fun i ↦ u i - (⌊u i⌋ : ℝ)), fun i ↦ ?_, ?_⟩
      · exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
      · ext i; simp [intPoint]
    have htile_meas : ∀ k : Fin n → ℤ, MeasurableSet ((fun u ↦ u + intPoint 1 k) '' Q) := by
      intro k
      rw [show (fun u ↦ u + intPoint 1 k) '' Q = (fun u ↦ u - intPoint 1 k) ⁻¹' Q by
        ext v; constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro hv; exact ⟨v - intPoint 1 k, hv, sub_add_cancel v _⟩]
      exact hQ_meas.preimage (measurable_id.sub measurable_const)
    calc ∫⁻ u : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (prodWeight E 0 1 u)
        = ∫⁻ u in ⋃ k : Fin n → ℤ, (fun v ↦ v + intPoint 1 k) '' Q,
            ENNReal.ofReal (prodWeight E 0 1 u) := by rw [hunion, setLIntegral_univ]
      _ = ∑' k : Fin n → ℤ, ∫⁻ u in (fun v ↦ v + intPoint 1 k) '' Q,
            ENNReal.ofReal (prodWeight E 0 1 u) := lintegral_iUnion htile_meas hdisj _
      _ = ∑' k : Fin n → ℤ, ∫⁻ v in Q, ENNReal.ofReal (prodWeight E 0 1 (v + intPoint 1 k)) := by
          refine tsum_congr fun k ↦ ?_
          rw [← (measurePreserving_add_right volume (intPoint 1 k)).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.addRight (intPoint 1 k)).measurableEmbedding,
            Set.preimage_image_eq Q (add_left_injective _)]
      _ = ∫⁻ v in Q, ∑' k : Fin n → ℤ,
            ENNReal.ofReal (prodWeight E (0 + intPoint 1 (-k)) 1 v) := by
          have hmk : ∀ k : Fin n → ℤ, AEMeasurable
              (fun v ↦ ENNReal.ofReal (prodWeight E 0 1 (v + intPoint 1 k))) (volume.restrict Q) :=
            fun k ↦ ((measurable_prodWeight E 0 zero_lt_one).comp
              (measurable_id.add measurable_const)).ennreal_ofReal.aemeasurable
          rw [← lintegral_tsum hmk]
          refine setLIntegral_congr_fun hQ_meas fun v _ ↦ tsum_congr fun k ↦ ?_
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [show (v + intPoint 1 k) i - (0 : EuclideanSpace ℝ (Fin n)) i =
            v i - (0 + intPoint 1 (-k)) i by simp [intPoint]]
      _ = ∫⁻ v in Q, ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E (0 + intPoint 1 k) 1 v) :=
          setLIntegral_congr_fun hQ_meas fun v _ ↦ (Equiv.neg (Fin n → ℤ)).tsum_eq
            (fun k ↦ ENNReal.ofReal (prodWeight E (0 + intPoint 1 k) 1 v))
      _ ≤ ∫⁻ _v in Q, ENNReal.ofReal (4 ^ n) :=
          setLIntegral_mono_ae' hQ_meas (Filter.Eventually.of_forall fun v _ ↦
            tsum_prodWeight_intPoint_le hE zero_lt_one 0 v)
      _ = ENNReal.ofReal (4 ^ n) := by rw [setLIntegral_const, hQ_vol, mul_one]
  calc ENNReal.ofReal (L ^ n) * ∫⁻ u, ENNReal.ofReal (prodWeight E 0 1 u)
      ≤ ENNReal.ofReal (L ^ n) * ENNReal.ofReal (4 ^ n) := mul_le_mul_right h1 _
    _ = ENNReal.ofReal (4 ^ n * L ^ n) := by rw [← ENNReal.ofReal_mul (pow_pos hL n).le, mul_comm]

/-- Total mass bound `prodWeightMeasure E c L Set.univ ≤ 4 ^ n * L ^ n` for `E ≥ 2`. -/
lemma prodWeightMeasure_univ_le {n : ℕ} {E L : ℝ} (hE : 2 ≤ E) (hL : 0 < L)
    (c : EuclideanSpace ℝ (Fin n)) :
    prodWeightMeasure E c L Set.univ ≤ ENNReal.ofReal (4 ^ n * L ^ n) := by
  rw [prodWeightMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_prodWeight_le hE hL c

/-- Exact integral formula for `eLpNorm · (ofReal p) (prodWeightMeasure E c L) ^ p`. -/
lemma eLpNorm_prodWeightMeasure_rpow_of_continuous {n : ℕ} {E L p : ℝ} (hL : 0 < L) (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Continuous f) :
    eLpNorm f (ENNReal.ofReal p) (prodWeightMeasure E c L) ^ p =
      ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖f x‖ₑ ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one, prodWeightMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_prodWeight E c hL).ennreal_ofReal (hf.eNorm.measurable.pow_const p)]
  simp only [Pi.mul_apply]

/-- Weighted Hölder exponent comparison on `prodWeightMeasure E c L` for `0 < r ≤ q`. -/
lemma eLpNorm_prodWeightMeasure_le_of_le {n : ℕ} {E L r q : ℝ} (hE : 2 ≤ E) (hL : 0 < L)
    (hr : 0 < r) (hrq : r ≤ q) (c : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    eLpNorm f (ENNReal.ofReal r) (prodWeightMeasure E c L) ≤
      ENNReal.ofReal ((4 * L) ^ ((n : ℝ) * (1 / r - 1 / q))) *
        eLpNorm f (ENNReal.ofReal q) (prodWeightMeasure E c L) := by
  have hq : 0 < q := lt_of_lt_of_le hr hrq
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := f)
    (μ := prodWeightMeasure E c L) (ENNReal.ofReal_le_ofReal hrq) (ENNReal.ofReal_pos.mpr hr)
  rw [ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hq.le, mul_comm] at h
  refine h.trans (mul_le_mul_left ?_ _)
  have hexp : 0 ≤ 1 / r - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hr hrq)
  calc (prodWeightMeasure E c L Set.univ) ^ (1 / r - 1 / q)
      ≤ ENNReal.ofReal (4 ^ n * L ^ n) ^ (1 / r - 1 / q) :=
        ENNReal.rpow_le_rpow (prodWeightMeasure_univ_le hE hL c) hexp
    _ = ENNReal.ofReal ((4 * L) ^ ((n : ℝ) * (1 / r - 1 / q))) := by
        rw [← mul_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) hexp,
          ← Real.rpow_natCast (4 * L) n, ← Real.rpow_mul (by positivity)]

/-- Lattice sum of weighted `L^p` norms raised to `p` is bounded by `4 ^ n` times unweighted. -/
lemma tsum_eLpNorm_prodWeightMeasure_rpow_le {n : ℕ} {E L p : ℝ} (hE : 2 ≤ E) (hL : 0 < L)
    (hp : 0 < p) (c : EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Continuous f) :
    ∑' k : Fin n → ℤ,
        eLpNorm f (ENNReal.ofReal p) (prodWeightMeasure E (c + intPoint L k) L) ^ p ≤
      ENNReal.ofReal (4 ^ n) * eLpNorm f (ENNReal.ofReal p) volume ^ p := by
  simp_rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hL hp _ hf]
  rw [← lintegral_tsum (f := fun k x ↦ ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) *
      ‖f x‖ₑ ^ p) fun k ↦ (show Measurable fun x ↦
        ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) * ‖f x‖ₑ ^ p from
      (measurable_prodWeight E (c + intPoint L k) hL).ennreal_ofReal.mul
        (hf.eNorm.measurable.pow_const p)).aemeasurable]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [ENNReal.tsum_mul_right]; exact mul_le_mul_left (tsum_prodWeight_intPoint_le hE hL c x) _

end ProdWeight

/-! ### Section 2: Exact Weighted $L^2$ Almost-Orthogonality -/

section WeightedL2AlmostOrthogonality

/-- Every Schwartz function on `ℝ^n` is dominated by a constant multiple of `prodWeight E 0 1`. -/
lemma exists_schwartz_norm_le_prodWeight {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {E : ℝ} (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : EuclideanSpace ℝ (Fin n), ‖ψ z‖ ≤ C * prodWeight E 0 1 z := by
  let N : ℕ := n * ⌈E⌉₊
  obtain ⟨C₀, hC₀⟩ := ψ.decay' 0 0; obtain ⟨C₁, hC₁⟩ := ψ.decay' N 0
  let M : ℝ := (2 : ℝ) ^ N * max (max C₀ C₁) 1
  have hM_pos : 0 < M :=
    mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨M, hM_pos, fun z ↦ ?_⟩
  have h1 : (1 + ‖z‖) ^ N * ‖ψ z‖ ≤ M := by
    have h0 := hC₀ z; have hN := hC₁ z
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0; rw [norm_iteratedFDeriv_zero] at hN
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · calc (1 + ‖z‖) ^ N * ‖ψ z‖ ≤ (2 : ℝ) ^ N * C₀ :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) N) h0 (norm_nonneg _)
              (by positivity)
        _ ≤ M := mul_le_mul_of_nonneg_left
            ((le_max_left C₀ C₁).trans (le_max_left _ _)) (by positivity)
    · have hle : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      calc (1 + ‖z‖) ^ N * ‖ψ z‖ ≤ (2 * ‖z‖) ^ N * ‖ψ z‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle N) (norm_nonneg _)
        _ = (2 : ℝ) ^ N * (‖z‖ ^ N * ‖ψ z‖) := by rw [mul_pow, mul_assoc]
        _ ≤ (2 : ℝ) ^ N * C₁ := mul_le_mul_of_nonneg_left hN (by positivity)
        _ ≤ M := mul_le_mul_of_nonneg_left
            ((le_max_right C₀ C₁).trans (le_max_left _ _)) (by positivity)
  have hprod_le : ∏ i : Fin n, (1 + |z i|) ^ E ≤ (1 + ‖z‖) ^ N := by
    calc ∏ i : Fin n, (1 + |z i|) ^ E
        ≤ ∏ _i : Fin n, (1 + ‖z‖) ^ (⌈E⌉₊ : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ ?_
          have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
          exact (Real.rpow_le_rpow (by positivity) (by linarith) hE).trans
            (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg z))
              (Nat.le_ceil E))
      _ = (1 + ‖z‖) ^ N := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_natCast,
            ← pow_mul, N, mul_comm]
  have hpw : ((1 + ‖z‖) ^ N)⁻¹ ≤ prodWeight E 0 1 z := by
    have hinv : prodWeight E 0 1 z = (∏ i : Fin n, (1 + |z i|) ^ E)⁻¹ := by
      rw [prodWeight, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [PiLp.zero_apply, sub_zero, div_one, Real.rpow_neg (by positivity)]
    rw [hinv]
    exact inv_anti₀ (Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _) hprod_le
  have hpos : 0 < (1 + ‖z‖) ^ N := by positivity
  calc ‖ψ z‖ = ((1 + ‖z‖) ^ N)⁻¹ * ((1 + ‖z‖) ^ N * ‖ψ z‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ ((1 + ‖z‖) ^ N)⁻¹ * M := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    _ = M * ((1 + ‖z‖) ^ N)⁻¹ := mul_comm _ _
    _ ≤ M * prodWeight E 0 1 z := mul_le_mul_of_nonneg_left hpw hM_pos.le

/-- Translating and scaling a Schwartz function `ψ` to `x ↦ ψ (L⁻¹ • (x - a))`. -/
private noncomputable def shiftScaleSchwartz {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {L : ℝ} (hL : 0 < L) (a : EuclideanSpace ℝ (Fin n)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x + (-a)) (by fun_prop)
    (isometry_add_right (-a)).antilipschitzWith
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))) ψ)

private lemma shiftScaleSchwartz_apply {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {L : ℝ} (hL : 0 < L) (a x : EuclideanSpace ℝ (Fin n)) :
    shiftScaleSchwartz ψ hL a x = ψ (L⁻¹ • (x - a)) := by
  change ψ (L⁻¹ • (x + -a)) = _; rw [sub_eq_add_neg]

private lemma integral_circle_smul {n : ℕ} (u : Circle) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    ∫ x, u • f x = u • ∫ x, f x := integral_const_mul (u : ℂ) f

private lemma fourier_shiftScaleSchwartz_apply {n : ℕ} (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {L : ℝ} (hL : 0 < L) (a ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (shiftScaleSchwartz ψ hL a) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ =
      Real.fourierChar (-⟪a, ξ⟫) • ((L ^ n : ℝ) •
        (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (L • ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have hfun : (shiftScaleSchwartz ψ hL a : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ ψ (L⁻¹ • (x - a)) := funext (shiftScaleSchwartz_apply ψ hL a)
  rw [hfun, Real.fourier_eq,
    ← integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.fourierChar (-⟪x, ξ⟫) • ψ (L⁻¹ • (x - a))) a]
  have hpull : ∫ x, Real.fourierChar (-⟪x + a, ξ⟫) • ψ (L⁻¹ • (x + a - a)) =
      Real.fourierChar (-⟪a, ξ⟫) • ∫ x, Real.fourierChar (-⟪x, ξ⟫) • ψ (L⁻¹ • x) := by
    rw [← integral_circle_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      mul_comm (Real.fourierChar (-⟪x, ξ⟫)), mul_smul]
  rw [hpull]; congr 1
  have hdil := TauCeti.fourier_comp_smul (ψ : EuclideanSpace ℝ (Fin n) → ℂ) L⁻¹ ξ
  rw [Real.fourier_eq] at hdil
  simpa [finrank_euclideanSpace_fin, abs_of_pos hL, inv_pow] using hdil

/-- Exact weighted $L^2$ almost-orthogonality for `prodWeightMeasure E c L`. -/
theorem weighted_l2_almost_orthogonality (n : ℕ) {E r : ℝ} (hE : 2 ≤ E) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (S : Finset ι)
      (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
      {L : ℝ} (_hL : 0 < L) (c : EuclideanSpace ℝ (Fin n)) (M : ℕ),
      (∀ ξ : EuclideanSpace ℝ (Fin n), ∃ T ⊆ S, T.card ≤ M ∧
        ∀ i ∈ S, i ∉ T → ∀ η ∈ Function.support
          ((𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ),
          r / L ≤ dist ξ η) →
      eLpNorm (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) 2 (prodWeightMeasure E c L) ^ 2 ≤
        ENNReal.ofReal (C * (M : ℝ)) *
          ∑ i ∈ S,
            eLpNorm (f i : EuclideanSpace ℝ (Fin n) → ℂ) 2 (prodWeightMeasure E c L) ^ 2 := by
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope n hr
  let Φs : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ Φs
  have hψ_ge : ∀ z ∈ unitFreqCube n, 1 ≤ ‖ψ z‖ := fun z hz ↦ by
    have hcoe : (Φs : EuclideanSpace ℝ (Fin n) → ℂ) = Φ := rfl
    simpa [ψ, SchwartzMap.fourierInv_coe, hcoe] using hΦ.one_le_norm_fourierInv z hz
  have hψ_supp : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ ≠ 0 → ‖ξ‖ < r := fun ξ hne ↦ by
    have hΦne : Φ ξ ≠ 0 := by simpa [ψ, Φs, FourierTransform.fourier_fourierInv_eq] using hne
    simpa [Metric.mem_ball, dist_zero_right] using hΦ.tsupport_subset_ball (subset_tsupport Φ hΦne)
  obtain ⟨Cψ, hCψ_pos, hCψ⟩ := exists_schwartz_norm_le_prodWeight ψ (E := E) (by linarith)
  let C_const : ℝ := (2 : ℝ) ^ (E * (n : ℝ)) * (Cψ ^ 2 * (4 : ℝ) ^ n)
  refine ⟨C_const, by positivity, fun {ι} S f {L} hL c M hM ↦ ?_⟩
  let ψk : (Fin n → ℤ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    fun k ↦ shiftScaleSchwartz ψ hL (c + intPoint L k)
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ∑' k : Fin n → ℤ,
      ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) * ‖ψk k x‖ₑ ^ (2 : ℝ)
  have hw_lower : ∀ x, ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ))) *
      ENNReal.ofReal (prodWeight E c L x) ≤ w x := by
    intro x
    let k₀ : Fin n → ℤ := fun i ↦ ⌊(x i - c i) / L⌋
    refine le_trans ?_ (le_tsum (f := fun k ↦ ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
      ‖ψk k x‖ₑ ^ (2 : ℝ)) k₀)
    have hcube_abs : ∀ i : Fin n, |(L⁻¹ • (x - (c + intPoint L k₀))) i| ≤ 1 := by
      intro i
      simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        intPoint_apply, sub_add_eq_sub_sub, abs_mul, abs_inv, abs_of_pos hL]
      have h3 : 0 ≤ x i - c i - L * (k₀ i : ℝ) := by
        linarith [(le_div_iff₀ hL).mp (Int.floor_le ((x i - c i) / L))]
      have h4 : x i - c i - L * (k₀ i : ℝ) ≤ L := by
        linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((x i - c i) / L))]
      rw [abs_of_nonneg h3, ← div_eq_inv_mul]
      exact (div_le_one hL).mpr h4
    have hcube : L⁻¹ • (x - (c + intPoint L k₀)) ∈ unitFreqCube n :=
      fun i ↦ abs_le.mp (hcube_abs i)
    have hψ_ge1 : (1 : ℝ≥0∞) ≤ ‖ψk k₀ x‖ₑ ^ (2 : ℝ) := by
      have h1 : (1 : ℝ≥0∞) ≤ ‖ψk k₀ x‖ₑ := by
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [shiftScaleSchwartz_apply]; exact hψ_ge _ hcube)
      simpa using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    have hpeetre : (2 : ℝ) ^ (-E * (n : ℝ)) * prodWeight E c L x ≤
        prodWeight E 0 1 (intPoint 1 k₀) := by
      rw [prodWeight_scale_one E c hL x]
      have hdiff : L⁻¹ • (x - c) - intPoint 1 k₀ = L⁻¹ • (x - (c + intPoint L k₀)) := by
        ext i; simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, intPoint_apply, one_mul]
        field_simp [hL.ne']; ring
      have hge : (2 : ℝ) ^ (-E * (n : ℝ)) ≤ prodWeight E 0 1 (L⁻¹ • (x - c) - intPoint 1 k₀) := by
        rw [hdiff]; exact prodWeight_ge_on_cube (by linarith) zero_lt_one (by simpa using hcube_abs)
      calc (2 : ℝ) ^ (-E * (n : ℝ)) * prodWeight E 0 1 (L⁻¹ • (x - c))
          = prodWeight E 0 1 (L⁻¹ • (x - c)) * (2 : ℝ) ^ (-E * (n : ℝ)) := mul_comm _ _
        _ ≤ prodWeight E 0 1 (L⁻¹ • (x - c)) * prodWeight E 0 1 (L⁻¹ • (x - c) - intPoint 1 k₀) :=
            mul_le_mul_of_nonneg_left hge (prodWeight_nonneg zero_lt_one _ _)
        _ ≤ prodWeight E 0 1 (intPoint 1 k₀) := prodWeight_peetre (by linarith) zero_lt_one 0 _ _
    calc ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ))) * ENNReal.ofReal (prodWeight E c L x)
        = ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ)) * prodWeight E c L x) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)).symm
      _ ≤ ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k₀)) * 1 := by
          rw [mul_one]; exact ENNReal.ofReal_le_ofReal hpeetre
      _ ≤ ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k₀)) * ‖ψk k₀ x‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_right hψ_ge1 _
  have hw_upper : ∀ x, w x ≤
      ENNReal.ofReal (Cψ ^ 2 * (4 : ℝ) ^ n) * ENNReal.ofReal (prodWeight E c L x) := by
    intro x
    have hterm : ∀ k : Fin n → ℤ,
        ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) * ‖ψk k x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Cψ ^ 2 * prodWeight E c L x) *
            ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) := by
      intro k
      have hnorm : ‖ψk k x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Cψ ^ 2 * prodWeight (2 * E) (c + intPoint L k) L x) := by
        rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖ψk k x‖ ≤ Cψ * prodWeight E (c + intPoint L k) L x := by
          rw [shiftScaleSchwartz_apply, prodWeight_scale_one E (c + intPoint L k) hL x]
          exact hCψ _
        calc ‖ψk k x‖ ^ (2 : ℝ)
            ≤ (Cψ * prodWeight E (c + intPoint L k) L x) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
          _ = Cψ ^ 2 * prodWeight (2 * E) (c + intPoint L k) L x := by
              rw [Real.mul_rpow hCψ_pos.le (prodWeight_nonneg hL _ _), Real.rpow_two,
                prodWeight_rpow E _ hL, mul_comm E 2]
      refine (mul_le_mul_right hnorm _).trans ?_
      rw [← ENNReal.ofReal_mul (prodWeight_nonneg zero_lt_one _ _),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg Cψ) (prodWeight_nonneg hL _ _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [two_mul, prodWeight_add_exp E E _ hL]
      have hpeet : prodWeight E 0 1 (intPoint 1 k) * prodWeight E (c + intPoint L k) L x ≤
          prodWeight E c L x := by
        rw [prodWeight_scale_one E (c + intPoint L k) hL x, prodWeight_scale_one E c hL x]
        have hdiff : intPoint 1 k - L⁻¹ • (x - c) = -(L⁻¹ • (x - (c + intPoint L k))) := by
          ext i; simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_add,
            Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, intPoint_apply,
            one_mul]
          field_simp [hL.ne']; ring
        have hneg : prodWeight E 0 1 (intPoint 1 k - L⁻¹ • (x - c)) =
            prodWeight E 0 1 (L⁻¹ • (x - (c + intPoint L k))) := by rw [hdiff]; simp [prodWeight]
        rw [← hneg]
        exact prodWeight_peetre (by linarith) zero_lt_one 0 (intPoint 1 k) (L⁻¹ • (x - c))
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpeet (sq_nonneg Cψ))
        (prodWeight_nonneg (E := E) hL (c + intPoint L k) x)
      linarith
    calc w x ≤ ∑' k : Fin n → ℤ, ENNReal.ofReal (Cψ ^ 2 * prodWeight E c L x) *
            ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) := tsum_le_tsum hterm
      _ = ENNReal.ofReal (Cψ ^ 2 * prodWeight E c L x) *
            ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E (c + intPoint L k) L x) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Cψ ^ 2 * prodWeight E c L x) * ENNReal.ofReal (4 ^ n) :=
          mul_le_mul_right (tsum_prodWeight_intPoint_le hE hL c x) _
      _ = ENNReal.ofReal (Cψ ^ 2 * (4 : ℝ) ^ n) * ENNReal.ofReal (prodWeight E c L x) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg Cψ) (prodWeight_nonneg hL _ _)),
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hsingle : ∀ k : Fin n → ℤ,
      ∫⁻ x, ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ) ≤
        (M : ℝ≥0∞) * ∑ i ∈ S, ∫⁻ x, ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖f i x‖ₑ ^ (2 : ℝ) := by
    intro k
    let g : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      fun i ↦ SchwartzMap.smulLeftCLM ℂ (ψk k : EuclideanSpace ℝ (Fin n) → ℂ) (f i)
    have hnorm_sum : ∀ x,
        ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ) =
          ‖(∑ i ∈ S, g i : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) x‖ₑ ^ (2 : ℝ) := fun x ↦ by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← eNorm_mul]
      congr 2
      simp only [Finset.sum_apply, g, sum_apply,
        SchwartzMap.smulLeftCLM_apply_apply (ψk k).hasTemperateGrowth, smul_eq_mul, Finset.mul_sum]
    have hnorm_i : ∀ i x, ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖f i x‖ₑ ^ (2 : ℝ) = ‖g i x‖ₑ ^ (2 : ℝ) :=
      fun i x ↦ by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← eNorm_mul]
        congr 2; simp [g, SchwartzMap.smulLeftCLM_apply_apply (ψk k).hasTemperateGrowth]
    simp_rw [hnorm_sum, hnorm_i]
    have hplanch : ∀ h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) =
          ∫⁻ ξ, ‖(𝓕 h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ₑ ^ (2 : ℝ) := fun h ↦ by
      have hp := h.integrable.eLpNorm_fourier_two_eq (h.memLp 2 (by norm_num) volume)
      have hp2 := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) hp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (by rw [← SchwartzMap.fourier_coe]
                exact (𝓕 h : 𝓢(_, ℂ)).continuous.aestronglyMeasurable),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            h.continuous.aestronglyMeasurable] at hp2
      simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
        show (2 : ℝ)⁻¹ * 2 = 1 by norm_num, ENNReal.rpow_one, ← SchwartzMap.fourier_coe] at hp2
      exact hp2.symm
    rw [hplanch (∑ i ∈ S, g i), Finset.sum_congr rfl fun i _ ↦ hplanch (g i)]
    rw [← lintegral_finsetSum S fun i _ ↦
      ((𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).continuous.eNorm.measurable.pow_const 2),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)]
    refine lintegral_mono fun ξ ↦ ?_
    rw [FourierTransform.fourier_sum, sum_apply]
    obtain ⟨T, hTS, hTcard, hTfar⟩ := hM ξ
    have hzero : ∀ i ∈ S, i ∉ T → (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 0 := by
      intro i hi hni
      rw [SchwartzMap.fourier_smulLeftCLM_apply]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : (𝓕 (ψk k) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) t = 0
      · simp [ht]
      · have htnorm : ‖t‖ < r / L := by
          rw [fourier_shiftScaleSchwartz_apply] at ht
          have hne : (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (L • t) ≠ 0 := by
            intro h0; simp [h0] at ht
          have hlt := hψ_supp (L • t) hne
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL] at hlt
          exact (lt_div_iff₀' hL).mpr hlt
        have hf0 : (𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ - t) = 0 := by
          by_contra hne
          have hge := hTfar i hi hni (ξ - t) hne
          rw [dist_eq_norm, sub_sub_cancel] at hge; linarith
        simp [hf0]
    rw [← Finset.sum_subset hTS hzero]
    have hcs : ‖∑ i ∈ T, (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2 ≤
        (T.card : ℝ) * ∑ i ∈ T, ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2 := by
      calc ‖∑ i ∈ T, (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2
          ≤ (∑ i ∈ T, (1 : ℝ) * ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖) ^ 2 := by
            simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ _i ∈ T, (1 : ℝ) ^ 2) *
              ∑ i ∈ T, ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq T _ _
        _ = (T.card : ℝ) * ∑ i ∈ T, ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2 := by simp
    calc ‖∑ i ∈ T, (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ₑ ^ (2 : ℝ)
        = ENNReal.ofReal (‖∑ i ∈ T, (𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2) := by
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) *
            ∑ i ∈ T, ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hcs
      _ = (T.card : ℝ≥0∞) *
            ∑ i ∈ T, ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      _ ≤ (M : ℝ≥0∞) * ∑ i ∈ S, ‖(𝓕 (g i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' (Nat.cast_le.mpr hTcard) (Finset.sum_le_sum_of_subset hTS)
  have hsum_cont : Continuous (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert continuous_finsetSum S fun i _ ↦ (f i).continuous using 1; ext x; simp
  have heLp2 : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ, Continuous h →
      eLpNorm h 2 (prodWeightMeasure E c L) ^ 2 =
        ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖h x‖ₑ ^ (2 : ℝ) := fun h hh ↦ by
    simpa [ENNReal.ofReal_ofNat] using
      eLpNorm_prodWeightMeasure_rpow_of_continuous (E := E) hL (p := 2) zero_lt_two c hh
  rw [heLp2 _ hsum_cont]
  simp_rw [fun i ↦ heLp2 (f i : EuclideanSpace ℝ (Fin n) → ℂ) (f i).continuous]
  have hw_eq : ∀ h : EuclideanSpace ℝ (Fin n) → ℂ, Continuous h →
      ∫⁻ x, w x * ‖h x‖ₑ ^ (2 : ℝ) =
        ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
          ∫⁻ x, ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖h x‖ₑ ^ (2 : ℝ) := fun h hh ↦ by
    dsimp only [w]
    simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    rw [lintegral_tsum (f := fun k x ↦ ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
        (‖ψk k x‖ₑ ^ (2 : ℝ) * ‖h x‖ₑ ^ (2 : ℝ))) fun k ↦
      (show Measurable fun x ↦ ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
        (‖ψk k x‖ₑ ^ (2 : ℝ) * ‖h x‖ₑ ^ (2 : ℝ)) from
        measurable_const.mul (((ψk k).continuous.eNorm.measurable.pow_const 2).mul
          (hh.eNorm.measurable.pow_const 2))).aemeasurable]
    exact tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hlower_int :
      ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ))) *
          ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) *
            ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ x, w x * ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x ↦ by rw [← mul_assoc]; exact mul_le_mul_left (hw_lower x) _
  have hchain :
      ∫⁻ x, w x * ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ) ≤
        (M : ℝ≥0∞) * ENNReal.ofReal (Cψ ^ 2 * (4 : ℝ) ^ n) *
          ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖f i x‖ₑ ^ (2 : ℝ) := by
    rw [hw_eq _ hsum_cont]
    calc ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
            ∫⁻ x, ‖ψk k x‖ₑ ^ (2 : ℝ) *
              ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ)
        ≤ ∑' k : Fin n → ℤ, ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
            ((M : ℝ≥0∞) * ∑ i ∈ S, ∫⁻ x, ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖f i x‖ₑ ^ (2 : ℝ)) :=
          tsum_le_tsum fun k ↦ mul_le_mul_right (hsingle k) _
      _ = (M : ℝ≥0∞) * ∑' k : Fin n → ℤ, ∑ i ∈ S,
            ENNReal.ofReal (prodWeight E 0 1 (intPoint 1 k)) *
              ∫⁻ x, ‖ψk k x‖ₑ ^ (2 : ℝ) * ‖f i x‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k ↦ by rw [mul_left_comm, Finset.mul_sum]
      _ = (M : ℝ≥0∞) * ∑ i ∈ S, ∫⁻ x, w x * ‖f i x‖ₑ ^ (2 : ℝ) := by
          rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hw_eq _ (f i).continuous).symm
      _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (Cψ ^ 2 * (4 : ℝ) ^ n) *
            ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖f i x‖ₑ ^ (2 : ℝ) := by
          rw [mul_assoc]; refine mul_le_mul_right ?_ _; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun x ↦ by rw [← mul_assoc]; exact mul_le_mul_left (hw_upper x) _
  have hinv_pow : ENNReal.ofReal ((2 : ℝ) ^ (E * (n : ℝ))) *
      ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two,
      show E * (n : ℝ) + -E * (n : ℝ) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  calc ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) *
          ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ)
      = ENNReal.ofReal ((2 : ℝ) ^ (E * (n : ℝ))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-E * (n : ℝ))) *
            ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) *
              ‖(∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) x‖ₑ ^ (2 : ℝ)) := by
        rw [← mul_assoc, hinv_pow, one_mul]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (E * (n : ℝ))) *
          ((M : ℝ≥0∞) * ENNReal.ofReal (Cψ ^ 2 * (4 : ℝ) ^ n) *
            ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖f i x‖ₑ ^ (2 : ℝ)) :=
        mul_le_mul_right (hlower_int.trans hchain) _
    _ = ENNReal.ofReal (C_const * (M : ℝ)) *
          ∑ i ∈ S, ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖f i x‖ₑ ^ (2 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc]; congr 1
        rw [mul_right_comm, ← ENNReal.ofReal_natCast M,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

end WeightedL2AlmostOrthogonality

/-! ### Section 3: Weighted Isotropic and Anisotropic Bernstein Inequalities -/

section WeightedBernstein

private noncomputable def stdFreqCutoff (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  (χ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := (⊤ : ℕ∞))))

private lemma stdFreqCutoff_eq_one {n : ℕ} {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ≤ 1) :
    stdFreqCutoff n ξ = 1 := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  change (χ ξ : ℂ) = 1
  rw [χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right]),
    Complex.ofReal_one]

private lemma norm_fourierInv_shiftScale_eq {n : ℕ} (χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {R : ℝ} (hR : 0 < R) (ξ₀ z : EuclideanSpace ℝ (Fin n)) :
    ‖(𝓕⁻ (shiftScaleSchwartz χ hR ξ₀) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) z‖ =
      R ^ n * ‖(𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (R • z)‖ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe,
    fourier_shiftScaleSchwartz_apply, ← smul_neg, Circle.norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hR n)]

/-- Isotropic weighted $L^q \to L^\infty$ Bernstein inequality (`q > 1`, `E ≥ 0`, `1 ≤ R * L`). -/
theorem weighted_bernstein_lq_pointwise (n : ℕ) {E q : ℝ} (hE : 0 ≤ E) (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 0 < R → 0 < L → 1 ≤ R * L →
      ∀ (c ξ₀ : EuclideanSpace ℝ (Fin n)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
        Function.support ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ⊆ Metric.closedBall ξ₀ R →
        ∀ x : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (prodWeight E c L x) * ‖g x‖ₑ ^ q ≤
            ENNReal.ofReal (C * R ^ n) *
              eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal q)
                (prodWeightMeasure E c L) ^ q := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let q' : ℝ := q / (q - 1)
  have hq'1 : 1 < q' := by rw [one_lt_div (sub_pos.mpr hq)]; linarith
  have hconj : Real.HolderConjugate q' q :=
    Real.holderConjugate_iff.mpr ⟨hq'1, by
      have hqm : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
      dsimp only [q']; field_simp [hqm, hq0.ne']; ring⟩
  let χ := stdFreqCutoff n
  obtain ⟨Cχ, hCχ_pos, hCχ⟩ := exists_schwartz_norm_le_prodWeight (𝓕⁻ χ) (E := E + 2) (by linarith)
  let C_const : ℝ := Cχ ^ q * (4 : ℝ) ^ ((n : ℝ) * (q - 1))
  refine ⟨C_const, by positivity, fun {R L} hR hL hRL c ξ₀ g hsupp x ↦ ?_⟩
  let σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := shiftScaleSchwartz χ hR ξ₀
  have hrepro : g = SchwartzMap.fourierMultiplierCLM ℂ σ g := by
    refine (FourierPair.fourierInv_fourier_eq (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) g).symm.trans ?_
    rw [SchwartzMap.fourierMultiplierCLM_apply]; congr 1; ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply σ.hasTemperateGrowth]
    by_cases h0 : (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ = 0
    · simp [h0]
    · have hmem : ‖ξ - ξ₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsupp h0
      have hσ1 : σ ξ = 1 := by
        rw [shiftScaleSchwartz_apply]
        refine stdFreqCutoff_eq_one ?_
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, ← div_eq_inv_mul]
        exact (div_le_one hR).mpr hmem
      simp [hσ1]
  have hgx : g x = ∫ y, (𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y) • g y := by
    conv_lhs => rw [hrepro]
    exact SchwartzMap.fourierMultiplierCLM_apply_eq_integral σ g x
  have hL_le : R⁻¹ ≤ L := (inv_le_iff_one_le_mul₀ hR).mpr (by linarith)
  have hkern : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (prodWeight (E / q) c L x) *
        ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖ₑ * ‖g y‖ₑ ≤
      ENNReal.ofReal (Cχ * R ^ n) *
        (ENNReal.ofReal (prodWeight 2 0 R⁻¹ (x - y)) *
          (ENNReal.ofReal (prodWeight (E / q) c L y) * ‖g y‖ₑ)) := by
    intro y
    have hnormσ : ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖ ≤
        Cχ * R ^ n * prodWeight (E + 2) 0 R⁻¹ (x - y) := by
      rw [norm_fourierInv_shiftScale_eq χ hR ξ₀ (x - y),
        prodWeight_scale_one (E + 2) 0 (inv_pos.mpr hR), inv_inv, sub_zero]
      calc R ^ n * ‖(𝓕⁻ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (R • (x - y))‖
          ≤ R ^ n * (Cχ * prodWeight (E + 2) 0 1 (R • (x - y))) :=
            mul_le_mul_of_nonneg_left (hCχ _) (pow_nonneg hR.le n)
        _ = Cχ * R ^ n * prodWeight (E + 2) 0 1 (R • (x - y)) := by ring
    have hsplit : prodWeight (E + 2) 0 R⁻¹ (x - y) ≤
        prodWeight (E / q) 0 L (x - y) * prodWeight 2 0 R⁻¹ (x - y) := by
      rw [prodWeight_add_exp E 2 0 (inv_pos.mpr hR)]
      refine mul_le_mul_of_nonneg_right ?_ (prodWeight_nonneg (inv_pos.mpr hR) _ _)
      exact (prodWeight_mono_exp (div_le_self hE hq.le) (inv_pos.mpr hR) 0 (x - y)).trans
        (prodWeight_mono_scale (div_nonneg hE hq0.le) (inv_pos.mpr hR) hL_le 0 (x - y))
    have hreal : prodWeight (E / q) c L x *
        ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖ ≤
        Cχ * R ^ n * (prodWeight 2 0 R⁻¹ (x - y) * prodWeight (E / q) c L y) := by
      calc prodWeight (E / q) c L x * ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖
          ≤ prodWeight (E / q) c L x *
              (Cχ * R ^ n * (prodWeight (E / q) 0 L (x - y) * prodWeight 2 0 R⁻¹ (x - y))) :=
            mul_le_mul_of_nonneg_left
              (hnormσ.trans (mul_le_mul_of_nonneg_left hsplit (by positivity)))
              (prodWeight_nonneg hL _ _)
        _ = Cχ * R ^ n * (prodWeight 2 0 R⁻¹ (x - y) *
              (prodWeight (E / q) c L x * prodWeight (E / q) 0 L (x - y))) := by ring
        _ ≤ Cχ * R ^ n * (prodWeight 2 0 R⁻¹ (x - y) * prodWeight (E / q) c L y) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (prodWeight_peetre (div_nonneg hE hq0.le) hL c x y)
              (prodWeight_nonneg (inv_pos.mpr hR) _ _)) (by positivity)
    calc ENNReal.ofReal (prodWeight (E / q) c L x) *
            ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖ₑ * ‖g y‖ₑ
        = ENNReal.ofReal (prodWeight (E / q) c L x *
            ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖) * ‖g y‖ₑ := by
          rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
            ENNReal.ofReal_mul (prodWeight_nonneg hL _ _)]
      _ ≤ ENNReal.ofReal (Cχ * R ^ n *
            (prodWeight 2 0 R⁻¹ (x - y) * prodWeight (E / q) c L y)) * ‖g y‖ₑ :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _
      _ = ENNReal.ofReal (Cχ * R ^ n) *
            (ENNReal.ofReal (prodWeight 2 0 R⁻¹ (x - y)) *
              (ENNReal.ofReal (prodWeight (E / q) c L y) * ‖g y‖ₑ)) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (prodWeight_nonneg (inv_pos.mpr hR) _ _), mul_assoc, mul_assoc]
  let u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (prodWeight 2 0 R⁻¹ (x - y))
  let v : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (prodWeight (E / q) c L y) * ‖g y‖ₑ
  have hu_meas : AEMeasurable u volume :=
    ((measurable_prodWeight 2 0 (inv_pos.mpr hR)).comp
      (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable
  have hv_meas : AEMeasurable v volume :=
    ((measurable_prodWeight (E / q) c hL).ennreal_ofReal.mul
      g.continuous.eNorm.measurable).aemeasurable
  have hpt : ENNReal.ofReal (prodWeight (E / q) c L x) * ‖g x‖ₑ ≤
      ENNReal.ofReal (Cχ * R ^ n) * ∫⁻ y, u y * v y := by
    calc ENNReal.ofReal (prodWeight (E / q) c L x) * ‖g x‖ₑ
        ≤ ENNReal.ofReal (prodWeight (E / q) c L x) *
            ∫⁻ y, ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y) • g y‖ₑ := by
          rw [hgx]; exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
      _ = ∫⁻ y, ENNReal.ofReal (prodWeight (E / q) c L x) *
            ‖(𝓕⁻ σ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x - y)‖ₑ * ‖g y‖ₑ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun y ↦ by rw [smul_eq_mul, eNorm_mul, mul_assoc]
      _ ≤ ∫⁻ y, ENNReal.ofReal (Cχ * R ^ n) * (u y * v y) := lintegral_mono hkern
      _ = ENNReal.ofReal (Cχ * R ^ n) * ∫⁻ y, u y * v y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hu_int : ∫⁻ y, u y ^ q' ≤ ENNReal.ofReal (4 ^ n * R⁻¹ ^ n) := by
    calc ∫⁻ y, u y ^ q'
        ≤ ∫⁻ y, u y := lintegral_mono fun y ↦ ENNReal.rpow_le_self_of_le_one
          (by rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (prodWeight_le_one (by norm_num) (inv_pos.mpr hR) _ _))
          hq'1.le
      _ = ∫⁻ y, ENNReal.ofReal (prodWeight 2 x R⁻¹ y) :=
          lintegral_congr fun y ↦ congrArg ENNReal.ofReal (prodWeight_zero_sub_eq 2 R⁻¹ x y)
      _ ≤ ENNReal.ofReal (4 ^ n * R⁻¹ ^ n) := lintegral_prodWeight_le le_rfl (inv_pos.mpr hR) x
  have hv_int : ∫⁻ y, v y ^ q =
      eLpNorm (g : _ → ℂ) (ENNReal.ofReal q) (prodWeightMeasure E c L) ^ q := by
    rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hL hq0 c g.continuous]
    exact lintegral_congr fun y ↦ by
      simp only [v, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (prodWeight_nonneg hL _ _) hq0.le,
        prodWeight_rpow (E / q) c hL y q, div_mul_cancel₀ _ hq0.ne']
  have hqq' : q'⁻¹ * q = q - 1 := by dsimp only [q']; field_simp [hq0.ne', (sub_pos.mpr hq).ne']
  have hstep := ENNReal.rpow_le_rpow
    (hpt.trans (mul_le_mul_right
      (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hu_meas hv_meas) _)) hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.ofReal_rpow_of_nonneg (prodWeight_nonneg hL _ _) hq0.le, prodWeight_rpow _ c hL x q,
    div_mul_cancel₀ _ hq0.ne', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div, one_div,
    hqq', inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one, hv_int] at hstep
  refine hstep.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  calc ENNReal.ofReal (Cχ * R ^ n) ^ q * (∫⁻ y, u y ^ q') ^ (q - 1)
      ≤ ENNReal.ofReal (Cχ * R ^ n) ^ q * ENNReal.ofReal (4 ^ n * R⁻¹ ^ n) ^ (q - 1) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hu_int (sub_nonneg.mpr hq.le)) _
    _ = ENNReal.ofReal (C_const * R ^ n) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hq.le),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hCχ_pos.le (pow_nonneg hR.le n),
          Real.mul_rpow (by positivity) (pow_nonneg (inv_nonneg.mpr hR.le) n),
          ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le,
          ← Real.rpow_natCast 4 n, ← Real.rpow_mul (by norm_num),
          inv_pow, ← Real.rpow_natCast R n, ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le]
        dsimp only [C_const]
        calc Cχ ^ q * R ^ ((n : ℝ) * q) * (4 ^ ((n : ℝ) * (q - 1)) * R ^ (-(n : ℝ) * (q - 1)))
            = Cχ ^ q * 4 ^ ((n : ℝ) * (q - 1)) *
                (R ^ ((n : ℝ) * q) * R ^ (-(n : ℝ) * (q - 1))) := by ring
          _ = Cχ ^ q * 4 ^ ((n : ℝ) * (q - 1)) * R ^ ((n : ℝ) * q + -(n : ℝ) * (q - 1)) := by
              rw [← Real.rpow_add hR]
          _ = Cχ ^ q * 4 ^ ((n : ℝ) * (q - 1)) * R ^ (n : ℝ) := by
              rw [show (n : ℝ) * q + -(n : ℝ) * (q - 1) = (n : ℝ) by ring]

/-- Isotropic weighted $L^2 \to L^p$ Bernstein inequality (`2 ≤ p`, `E ≥ 0`, `1 ≤ R * L`). -/
theorem weighted_bernstein_l2_to_lp (n : ℕ) {E p : ℝ} (hE : 0 ≤ E) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R L : ℝ}, 0 < R → 0 < L → 1 ≤ R * L →
      ∀ (c ξ₀ : EuclideanSpace ℝ (Fin n)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
        Function.support ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) ⊆ Metric.closedBall ξ₀ R →
        eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p)
            (prodWeightMeasure (E * (p / 2)) c L) ≤
          ENNReal.ofReal (C * R ^ ((n : ℝ) * (1 / 2 - 1 / p))) *
            eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) 2 (prodWeightMeasure E c L) := by
  have hp0 : 0 < p := by linarith
  have hexp_nn : 0 ≤ 1 / 2 - 1 / p := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hp)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := weighted_bernstein_lq_pointwise n hE (q := 2) one_lt_two
  refine ⟨C₂ ^ (1 / 2 - 1 / p), Real.rpow_pos_of_pos hC₂_pos _,
    fun {R L} hR hL hRL c ξ₀ g hsupp ↦ ?_⟩
  have hpt := hC₂ hR hL hRL c ξ₀ g hsupp
  simp only [ENNReal.ofReal_ofNat] at hpt
  have hp2_nn : 0 ≤ (p - 2) / 2 := by linarith
  have hpow : eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p)
        (prodWeightMeasure (E * (p / 2)) c L) ^ p ≤
      ENNReal.ofReal (C₂ * R ^ n) ^ ((p - 2) / 2) *
        eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) 2 (prodWeightMeasure E c L) ^ p := by
    rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hL hp0 c g.continuous]
    calc ∫⁻ x, ENNReal.ofReal (prodWeight (E * (p / 2)) c L x) * ‖g x‖ₑ ^ p
        = ∫⁻ x, (ENNReal.ofReal (prodWeight E c L x) * ‖g x‖ₑ ^ (2 : ℝ)) ^ ((p - 2) / 2) *
            (ENNReal.ofReal (prodWeight E c L x) * ‖g x‖ₑ ^ (2 : ℝ)) := by
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp2_nn,
            ENNReal.ofReal_rpow_of_nonneg (prodWeight_nonneg hL _ _) hp2_nn,
            prodWeight_rpow E c hL x ((p - 2) / 2), ← ENNReal.rpow_mul,
            mul_mul_mul_comm, ← ENNReal.ofReal_mul (prodWeight_nonneg hL _ _),
            ← prodWeight_add_exp _ E c hL, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
              (by norm_num)]
          congr 2
          · congr 2; ring
          · ring
      _ ≤ ∫⁻ x, (ENNReal.ofReal (C₂ * R ^ n) *
              eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) 2 (prodWeightMeasure E c L) ^ (2 : ℝ)) ^
                ((p - 2) / 2) *
            (ENNReal.ofReal (prodWeight E c L x) * ‖g x‖ₑ ^ (2 : ℝ)) :=
          lintegral_mono fun x ↦ mul_le_mul_left (ENNReal.rpow_le_rpow (hpt x) hp2_nn) _
      _ = (ENNReal.ofReal (C₂ * R ^ n) *
              eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) 2 (prodWeightMeasure E c L) ^ (2 : ℝ)) ^
                ((p - 2) / 2) *
            ∫⁻ x, ENNReal.ofReal (prodWeight E c L x) * ‖g x‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul _ (show Measurable fun x ↦ ENNReal.ofReal (prodWeight E c L x) *
            ‖g x‖ₑ ^ (2 : ℝ) from (measurable_prodWeight E c hL).ennreal_ofReal.mul
              (g.continuous.eNorm.measurable.pow_const 2))
      _ = ENNReal.ofReal (C₂ * R ^ n) ^ ((p - 2) / 2) *
            eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) 2 (prodWeightMeasure E c L) ^ p := by
          have hl2 := eLpNorm_prodWeightMeasure_rpow_of_continuous (E := E) hL (p := 2) zero_lt_two
            c g.continuous
          simp only [ENNReal.ofReal_ofNat] at hl2
          rw [← hl2, ENNReal.mul_rpow_of_nonneg _ _ hp2_nn, mul_assoc, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by norm_num)]
          congr 2; ring
  have hfin := ENNReal.rpow_le_rpow hpow (inv_nonneg.mpr hp0.le)
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at hfin
  refine hfin.trans_eq ?_
  congr 1
  have hexp : (p - 2) / 2 * p⁻¹ = 1 / 2 - 1 / p := by field_simp [hp0.ne']
  rw [hexp, ENNReal.ofReal_rpow_of_nonneg (by positivity) hexp_nn,
    Real.mul_rpow hC₂_pos.le (pow_nonneg hR.le n), ← Real.rpow_natCast R n, ← Real.rpow_mul hR.le]

/-- Anisotropic $L^q \to L^\infty$ Bernstein inequality (`q > 1`, `E ≥ 0`, `R > 0`). -/
theorem anisotropic_bernstein_lq_pointwise (n : ℕ) {E q R : ℝ} (hE : 0 ≤ E) (hq : 1 < q)
    (_hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (ξ₀ : EuclideanSpace ℝ (Fin n)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      Function.support ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) ⊆ (fun ξ ↦ A ξ + ξ₀) '' Metric.closedBall 0 R →
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖g x‖ₑ ^ q ≤
          ENNReal.ofReal (C * |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin n))|) *
            ∫⁻ y, ENNReal.ofReal (prodWeight E 0 1 (A.adjointEquiv (x - y))) * ‖g y‖ₑ ^ q := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let R₀ : ℝ := max 1 R
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := weighted_bernstein_lq_pointwise n hE hq
  refine ⟨C₁ * R₀ ^ n, by positivity, fun A ξ₀ g hsupp x ↦ ?_⟩
  let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := A.adjointEquiv
  let h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B.symm g
  have hdetB : LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    simp [B]
  have hdetA_ne : LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hsupp_h : Function.support ((𝓕 h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
      EuclideanSpace ℝ (Fin n) → ℂ) ⊆ Metric.closedBall (A.symm ξ₀) R₀ := by
    intro η hη
    have hfour : (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η =
        |LinearMap.det (B.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹ •
          (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (A η) := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      have hcoe : (h : EuclideanSpace ℝ (Fin n) → ℂ) = (g : _ → ℂ) ∘ B.symm := rfl
      rw [hcoe, B.symm.fourier_comp]
      have hadj : ContinuousLinearMap.adjoint (B.symm.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) η =
          A η := by
        rw [ContinuousLinearEquiv.symm_symm]
        have hB : (B : EuclideanSpace ℝ (Fin n) →L[ℝ] _) =
            ContinuousLinearMap.adjoint (A : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
          ext v; simp [B]
        rw [hB, ContinuousLinearMap.adjoint_adjoint]; rfl
      rw [hadj]
    have hne : (𝓕 g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (A η) ≠ 0 := by
      intro h0
      have hη' : (𝓕 h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η ≠ 0 := hη
      rw [hfour, h0, smul_zero] at hη'; exact hη' rfl
    rcases hsupp hne with ⟨ξ, hξ, hEq⟩
    have hη_eq : η = ξ + A.symm ξ₀ := by
      simpa [map_add] using (congrArg A.symm hEq).symm
    rw [Metric.mem_closedBall, dist_eq_norm, hη_eq, add_sub_cancel_right]
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ : ‖ξ‖ ≤ R).trans
      (le_max_right 1 R)
  have hB_apply := hC₁ hR₀_pos zero_lt_one (by rw [mul_one]; exact le_max_left 1 R)
    (B x) (A.symm ξ₀) h hsupp_h (B x)
  rw [prodWeight_self, ENNReal.ofReal_one, one_mul,
    eLpNorm_prodWeightMeasure_rpow_of_continuous zero_lt_one hq0 (B x) h.continuous] at hB_apply
  have hhBx : h (B x) = g x := by simp [h]
  rw [hhBx] at hB_apply
  have hcov : ∫⁻ w, ENNReal.ofReal (prodWeight E (B x) 1 w) * ‖h w‖ₑ ^ q =
      ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n))| *
        ∫⁻ y, ENNReal.ofReal (prodWeight E 0 1 (B (x - y))) * ‖g y‖ₑ ^ q := by
    have hmap : Measure.map B (volume : Measure (EuclideanSpace ℝ (Fin n))) =
        ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)))⁻¹| • volume := by
      have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar
        (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (f := (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
        (by rw [hdetB]; exact hdetA_ne)
      simpa [hdetB] using h1
    have hmeas : Measurable fun w : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (prodWeight E (B x) 1 w) * ‖h w‖ₑ ^ q :=
      (measurable_prodWeight E (B x) zero_lt_one).ennreal_ofReal.mul
        (h.continuous.eNorm.measurable.pow_const q)
    have hlm := lintegral_map hmeas B.continuous.measurable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [hmap, lintegral_smul_measure] at hlm
    have hpos_det : 0 < |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n))| := abs_pos.mpr hdetA_ne
    have hinv : ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| *
        ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| = 1 := by
      rw [abs_inv, ← ENNReal.ofReal_mul hpos_det.le, mul_inv_cancel₀ hpos_det.ne',
        ENNReal.ofReal_one]
    have hsimp : ∫⁻ y, ENNReal.ofReal (prodWeight E (B x) 1 (B y)) * ‖h (B y)‖ₑ ^ q =
        ∫⁻ y, ENNReal.ofReal (prodWeight E 0 1 (B (x - y))) * ‖g y‖ₑ ^ q :=
      lintegral_congr fun y ↦ by
        rw [show h (B y) = g y by simp [h], prodWeight_sub]
        congr 2; simp only [prodWeight, PiLp.zero_apply, sub_zero, map_sub]
        exact Finset.prod_congr rfl fun _ _ ↦ by
          rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, abs_sub_comm]
    rw [hsimp] at hlm
    calc ∫⁻ w, ENNReal.ofReal (prodWeight E (B x) 1 w) * ‖h w‖ₑ ^ q
        = (ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| *
            ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹|) *
            ∫⁻ w, ENNReal.ofReal (prodWeight E (B x) 1 w) * ‖h w‖ₑ ^ q := by rw [hinv, one_mul]
      _ = ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| *
            (ENNReal.ofReal |(LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))⁻¹| •
              ∫⁻ w, ENNReal.ofReal (prodWeight E (B x) 1 w) * ‖h w‖ₑ ^ q) := mul_assoc _ _ _
      _ = ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)| *
            ∫⁻ y, ENNReal.ofReal (prodWeight E 0 1 (B (x - y))) * ‖g y‖ₑ ^ q := by rw [hlm]
  rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hB_apply; exact hB_apply

end WeightedBernstein

/-! ### Section 4: Universal Affine Frequency Rescaling -/

section FreqAffineRescaling

/-- Universal affine frequency rescaling: `𝓕 (freqAffineSchwartz B ξ₀ f) ξ = 𝓕 f (B ξ + ξ₀)`. -/
noncomputable def freqAffineSchwartz {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (FourierTransform.fourierInvCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ))).comp
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B).comp
      ((SchwartzMap.compCLMOfAntilipschitz ℂ
          (g := fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ + ξ₀) (by fun_prop)
          (isometry_add_right ξ₀).antilipschitzWith).comp
        (FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)))))

/-- Fourier evaluation of `freqAffineSchwartz B ξ₀ f` at `ξ`. -/
@[simp] lemma fourier_freqAffineSchwartz_apply {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (freqAffineSchwartz B ξ₀ f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) ξ =
      (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (B ξ + ξ₀) := by
  unfold freqAffineSchwartz
  simp only [ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
    FourierTransform.fourierCLM_apply, FourierTransform.fourier_fourierInv_eq]; rfl

/-- Fourier support characterization for `freqAffineSchwartz B ξ₀ f`. -/
lemma mem_support_fourier_freqAffineSchwartz_iff {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ Function.support ((𝓕 (freqAffineSchwartz B ξ₀ f) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) ↔
      B ξ + ξ₀ ∈ Function.support ((𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
        EuclideanSpace ℝ (Fin n) → ℂ) := by simp [Function.mem_support]

/-- Pointwise norm identity for `freqAffineSchwartz B ξ₀ f` in physical space. -/
lemma norm_freqAffineSchwartz_apply {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖freqAffineSchwartz B ξ₀ f x‖ =
      |LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹ *
        ‖f (B.adjointEquiv.symm x)‖ := by
  have h1 : freqAffineSchwartz B ξ₀ f x =
      𝓕⁻ (fun ξ ↦ (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (B ξ + ξ₀)) x := by
    unfold freqAffineSchwartz
    simp only [ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
      FourierTransform.fourierCLM_apply, SchwartzMap.fourierInv_coe]; rfl
  rw [h1]
  have hcomp : (fun ξ ↦ (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (B ξ + ξ₀)) =
      (fun η ↦ (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (η + ξ₀)) ∘ B := rfl
  rw [hcomp, B.fourierInv_comp]
  have hshift : 𝓕⁻ (fun η ↦ (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (η + ξ₀))
      (ContinuousLinearMap.adjoint (B.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x) =
      Real.fourierChar (-⟪ξ₀, B.adjointEquiv.symm x⟫) • f (B.adjointEquiv.symm x) := by
    rw [Real.fourierInv_eq, ContinuousLinearEquiv.adjointEquiv_symm_apply]
    set y : EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.adjoint (B.symm : _ →L[ℝ] _) x
    have htr := integral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun η : EuclideanSpace ℝ (Fin n) ↦
        Real.fourierChar ⟪η - ξ₀, y⟫ • (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η) ξ₀
    have heq : ∫ η, Real.fourierChar ⟪η, y⟫ • (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (η + ξ₀) =
        ∫ η, Real.fourierChar ⟪η - ξ₀, y⟫ • (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η := by
      simpa only [add_sub_cancel_right] using htr
    rw [heq]
    have hpull : ∫ η, Real.fourierChar ⟪η - ξ₀, y⟫ • (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η =
        Real.fourierChar (-⟪ξ₀, y⟫) •
          ∫ η, Real.fourierChar ⟪η, y⟫ • (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) η := by
      rw [← integral_circle_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only; rw [inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul,
        mul_comm (Real.fourierChar ⟪η, y⟫), mul_smul]
    rw [hpull]; congr 1
    have hinv := congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ↦ h y)
      (FourierPair.fourierInv_fourier_eq (F := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv; exact hinv
  rw [hshift, norm_smul, Circle.norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]

/-- Exact $L^p(\mathbb{R}^n)$ scaling identity for `freqAffineSchwartz B ξ₀`. -/
theorem eLpNorm_freqAffineSchwartz {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (freqAffineSchwartz B ξ₀ f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (|LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n))| ^ (1 / p - 1)) *
        eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume := by
  have hdet_ne : LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
  have hdet_pos : 0 < |LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))| := abs_pos.mpr hdet_ne
  let c : ℝ := |LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|⁻¹
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ f (B.adjointEquiv.symm x)
  have hnorm_eq : eLpNorm (freqAffineSchwartz B ξ₀ f : EuclideanSpace ℝ (Fin n) → ℂ)
        (ENNReal.ofReal p) volume =
      eLpNorm (c • g) (ENNReal.ofReal p) volume := by
    have hcont : Continuous (c • g) :=
      continuous_const.smul (f.continuous.comp B.adjointEquiv.symm.continuous)
    refine eLpNorm_congr_norm_ae (freqAffineSchwartz B ξ₀ f).continuous.aestronglyMeasurable
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_freqAffineSchwartz_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdet_pos)]
  rw [hnorm_eq, eLpNorm_const_smul]
  have hcomp : eLpNorm g (ENNReal.ofReal p) volume =
      eLpNorm ((f : _ → ℂ) ∘ B.adjointEquiv.symm) (ENNReal.ofReal p) volume := rfl
  rw [hcomp, Measure.eLpNorm_comp_continuousLinearEquiv volume _ B.adjointEquiv.symm]
  have hdet_adj : LinearMap.det (B.adjointEquiv.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) =
      (LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))⁻¹ := by
    have hmul : LinearMap.det (B.adjointEquiv.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) *
        LinearMap.det (B.adjointEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp1 : (B.adjointEquiv.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin n)).comp
          (B.adjointEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          LinearMap.id := by ext v; simp
      rw [hcomp1, LinearMap.det_id]
    rw [B.det_adjointEquiv, star_trivial] at hmul; exact eq_inv_of_mul_eq_one_left hmul
  rw [← mul_assoc, hdet_adj, inv_inv, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le, Real.eNorm_eq_ofReal (inv_nonneg.mpr hdet_pos.le),
    ENNReal.ofReal_rpow_of_nonneg hdet_pos.le (inv_nonneg.mpr hp.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hdet_pos.le)]
  congr 2; rw [← Real.rpow_neg_one, ← Real.rpow_add hdet_pos, one_div, add_comm, sub_eq_add_neg]

/-- Universal invariance of $\ell^q(L^p)$ decoupling inequalities under `freqAffineSchwartz`. -/
theorem decoupling_iff_freqAffineSchwartz {n : ℕ} {ι : Type*}
    (B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (ξ₀ : EuclideanSpace ℝ (Fin n)) (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) :
    eLpNorm (∑ i ∈ S, (freqAffineSchwartz B ξ₀ (f i) : EuclideanSpace ℝ (Fin n) → ℂ))
        (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        (∑ i ∈ S, eLpNorm (freqAffineSchwartz B ξ₀ (f i) : EuclideanSpace ℝ (Fin n) → ℂ)
          (ENNReal.ofReal p) volume ^ q) ^ (1 / q) ↔
    eLpNorm (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C *
        (∑ i ∈ S, eLpNorm (f i : EuclideanSpace ℝ (Fin n) → ℂ)
          (ENNReal.ofReal p) volume ^ q) ^ (1 / q) := by
  have hdet_pos : 0 < |LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))| :=
    abs_pos.mpr (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
  set s : ℝ≥0∞ := ENNReal.ofReal (|LinearMap.det (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n))| ^ (1 / p - 1))
  have hs_pos : s ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdet_pos _)).ne'
  have hs_top : s ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hLHS : eLpNorm (∑ i ∈ S, (freqAffineSchwartz B ξ₀ (f i) : EuclideanSpace ℝ (Fin n) → ℂ))
        (ENNReal.ofReal p) volume =
      s * eLpNorm (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) (ENNReal.ofReal p) volume := by
    have hsum1 : (∑ i ∈ S, (freqAffineSchwartz B ξ₀ (f i) : EuclideanSpace ℝ (Fin n) → ℂ)) =
        ((freqAffineSchwartz B ξ₀ (∑ i ∈ S, f i) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) := by
      rw [map_sum]; ext x; simp [Finset.sum_apply, sum_apply]
    have hsum2 : (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin n) → ℂ)) =
        ((∑ i ∈ S, f i : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) := by
      ext x; simp [Finset.sum_apply, sum_apply]
    rw [hsum1, hsum2]; exact eLpNorm_freqAffineSchwartz B ξ₀ (∑ i ∈ S, f i) hp
  have hRHS : (∑ i ∈ S, eLpNorm (freqAffineSchwartz B ξ₀ (f i) : EuclideanSpace ℝ (Fin n) → ℂ)
        (ENNReal.ofReal p) volume ^ q) ^ (1 / q) =
      s * (∑ i ∈ S, eLpNorm (f i : EuclideanSpace ℝ (Fin n) → ℂ)
        (ENNReal.ofReal p) volume ^ q) ^ (1 / q) := by
    simp_rw [eLpNorm_freqAffineSchwartz B ξ₀ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]; rfl
  rw [hLHS, hRHS, ← mul_assoc, mul_comm (ENNReal.ofReal C) s, mul_assoc]
  exact ENNReal.mul_le_mul_iff_right hs_pos hs_top

end FreqAffineRescaling

end MeasureTheory
