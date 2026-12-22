module

public import PaperLib.Analysis.Approximation.Jackson.Direct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Algebraic Jackson Approximation Theorem for Lipschitz Functions

Sharp Lipschitz approximation rates for the periodic Jackson operator `AddCircle.circleJacksonMean`
on `AddCircle T` (`norm_sub_circleJacksonMean_le_of_lipschitzWith`,
`bestTrigError_le_sqrt_two_mul_of_lipschitzWith`), Chebyshev conversion of symmetric trigonometric
polynomials (`exists_degreeLE_eval_cos_eq_re_symm`), and Jackson's algebraic polynomial
approximation theorem for Lipschitz continuous functions on compact real intervals `[a, b]`
(`Polynomial.exists_degreeLE_abs_eval_sub_le_of_lipschitzOn`,
`Polynomial.exists_degreeLE_abs_eval_sub_le_of_lipschitzOnWith`, and the strict bound
`Polynomial.exists_degreeLE_abs_eval_sub_lt_of_lipschitzOn`), together with concrete benchmark and
equioscillation sharpness witnesses for `x ↦ |x|` on `[-1, 1]` at degrees `1` and `2`.

## Main declarations

* `AddCircle.norm_sub_circleJacksonMean_le_of_lipschitzWith`,
  `AddCircle.bestTrigError_le_sqrt_two_mul_of_lipschitzWith`: sharp Lipschitz error bounds on
  `AddCircle T` obtained via `δ → 0⁺`.
* `AddCircle.exists_degreeLE_eval_cos_eq_re_symm`: conversion of symmetric trigonometric
  polynomials on `AddCircle (2 * π)` into real algebraic polynomials of degree `≤ s` via Chebyshev
  polynomials `Polynomial.Chebyshev.T`.
* `Polynomial.exists_degreeLE_abs_eval_sub_le_of_lipschitzOn`,
  `Polynomial.exists_degreeLE_abs_eval_sub_le_of_lipschitzOnWith`: Jackson's algebraic polynomial
  approximation theorem with constant `(b - a) * (1 + π ^ 2 / 2) * L / s` for `1 ≤ s`.
* `Polynomial.exists_degreeLE_abs_eval_sub_lt_of_lipschitzOn`,
  `Polynomial.exists_degreeLE_abs_eval_sub_lt_of_lipschitzOnWith`: strict algebraic Jackson
  approximation bound with constant `6 * (b - a) * L / s` on nondegenerate intervals `a < b`.
* `Polynomial.lipschitzOnWith_abs_Icc`, `Polynomial.exists_degreeLE_one_abs_eval_sub_le_abs`,
  `Polynomial.exists_degreeLE_two_abs_eval_sub_le_abs`,
  `Polynomial.exists_degreeLE_two_abs_eval_sub_lt_six_abs`,
  `Polynomial.abs_sub_eval_C_half_le_of_mem_Icc`,
  `Polynomial.not_exists_degreeLE_one_abs_sub_eval_lt_half`,
  `Polynomial.abs_sub_eval_X_sq_add_one_eighth_le_of_mem_Icc`,
  `Polynomial.not_exists_degreeLE_two_abs_sub_eval_lt_one_eighth`: benchmark witnesses and sharp
  equioscillation lower bounds for `|x|` on `[-1, 1]`.

## References

* Tyler Chen, Thomas Trogdon, Shashanka Ubaru, *Analysis of stochastic Lanczos quadrature for
  spectrum approximation*, arXiv:2105.06595 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Finset NNReal Real Topology

namespace AddCircle

section PeriodicLipschitzAndChebyshev

/-- **Sharp Lipschitz error bound for `AddCircle.circleJacksonMean`** (`1 ≤ m`) on
`AddCircle T`, obtained by letting the modulus scale `δ → 0⁺`. -/
theorem norm_sub_circleJacksonMean_le_of_lipschitzWith {T : ℝ} [hT : Fact (0 < T)]
    {m : ℕ} (hm : 1 ≤ m) {K : ℝ≥0} {f : C(AddCircle T, ℂ)} (hf : LipschitzWith K f) :
    ‖f - circleJacksonMean m f‖ ≤ T * (K : ℝ) / (Real.sqrt 2 * (m : ℝ)) := by
  have hT_pos := hT.out
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let g : ℝ → ℝ := fun δ ↦ (K : ℝ) * δ + T * (K : ℝ) / (Real.sqrt 2 * (m : ℝ))
  have h_ev : ∀ δ ∈ Set.Ioi (0 : ℝ), ‖f - circleJacksonMean m f‖ ≤ g δ := fun δ hδ ↦ by
    have hδ_pos : 0 < δ := hδ
    have hmod : supModulus f δ ≤ (K : ℝ) * δ := by
      simpa only [Real.rpow_one] using
        supModulus_le_of_norm_sub_le_mul_dist_rpow zero_le_one K.coe_nonneg
          (fun x y ↦ by simpa only [dist_eq_norm, Real.rpow_one] using hf.dist_le_mul x y)
          hδ_pos.le
    refine (norm_sub_circleJacksonMean_le hm hδ_pos f).trans
      ((mul_le_mul_of_nonneg_left hmod (by positivity)).trans_eq ?_)
    dsimp only [g]
    field_simp [hδ_pos.ne', hm_pos.ne']
  have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (T * (K : ℝ) / (Real.sqrt 2 * (m : ℝ)))) := by
    have h0 : ContinuousAt g 0 :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    rw [ContinuousAt, show g 0 = T * (K : ℝ) / (Real.sqrt 2 * (m : ℝ)) by simp [g]] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall h_ev)

/-- **Refined Lipschitz Jackson bound** on `AddCircle T` for all `N : ℕ`. -/
theorem bestTrigError_le_sqrt_two_mul_of_lipschitzWith {T : ℝ} [hT : Fact (0 < T)] (N : ℕ)
    {K : ℝ≥0} {f : C(AddCircle T, ℂ)} (hf : LipschitzWith K f) :
    bestTrigError N f ≤ Real.sqrt 2 * T * (K : ℝ) / ((N : ℝ) + 1) := by
  set m : ℕ := N / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (N / 2)
  have hmem : circleJacksonMean m f ∈ trigPolySubspace T N :=
    trigPolySubspace_mono (by omega : 2 * m - 2 ≤ N) (circleJacksonMean_mem_trigPolySubspace hm f)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (N : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast (show N + 1 ≤ 2 * m by omega)
  refine (bestTrigError_le_norm_sub f hmem).trans
    ((norm_sub_circleJacksonMean_le_of_lipschitzWith hm hf).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    T * (K : ℝ) * ((N : ℝ) + 1)
        ≤ T * (K : ℝ) * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h2m (mul_nonneg hT.out.le K.coe_nonneg)
    _ = Real.sqrt 2 * T * (K : ℝ) * (Real.sqrt 2 * (m : ℝ)) := by
          linear_combination -T * (K : ℝ) * (m : ℝ) * Real.sq_sqrt zero_le_two

/-- **Chebyshev conversion of trigonometric polynomials**: every `Q ∈ trigPolySubspace (2 * π) s`
admits a real polynomial `q ∈ Polynomial.degreeLE ℝ s` whose evaluation at `cos θ` agrees with
the real part of the even symmetrization `(Q θ̄ + Q (-θ̄)) / 2`. -/
theorem exists_degreeLE_eval_cos_eq_re_symm (s : ℕ)
    {Q : C(AddCircle (2 * Real.pi), ℂ)} (hQ : Q ∈ trigPolySubspace (2 * Real.pi) s) :
    ∃ q ∈ Polynomial.degreeLE ℝ s, ∀ θ : ℝ,
      q.eval (Real.cos θ) =
        ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set b := trigPolyBasis (T := 2 * Real.pi) s
  set c := b.repr ⟨Q, hQ⟩
  refine ⟨∑ k : Finset.Icc (-(s : ℤ)) s,
      Polynomial.C (c k).re * Polynomial.Chebyshev.T ℝ k.val, ?_, fun θ ↦ ?_⟩
  · refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ (Polynomial.mem_degreeLE.mpr ?_)
    rw [Polynomial.Chebyshev.degree_T]
    have hk := Finset.mem_Icc.mp k.property
    have hnat : k.val.natAbs ≤ s := by
      rw [← Int.ofNat_le]
      rcases Int.natAbs_eq k.val with h | h <;> linarith
    exact WithBot.coe_le_coe.mpr hnat
  · have hQ_sum (t : ℝ) : Q (t : AddCircle (2 * Real.pi)) =
        ∑ k : Finset.Icc (-(s : ℤ)) s,
          c k * fourier (T := 2 * Real.pi) k.val (t : AddCircle (2 * Real.pi)) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, FunLike.coe_sum,
        FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
        coe_trigPolyBasis] using
        (congr_arg (fun g : trigPolySubspace (2 * Real.pi) s ↦
          (g : C(AddCircle (2 * Real.pi), ℂ)) (t : AddCircle (2 * Real.pi)))
          (b.sum_repr ⟨Q, hQ⟩)).symm
    have hsum_even :
        ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re =
          ∑ k : Finset.Icc (-(s : ℤ)) s, (c k).re * Real.cos ((k.val : ℝ) * θ) := by
      rw [hQ_sum θ, hQ_sum (-θ), ← Finset.sum_add_distrib, Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hf (t : ℝ) : fourier (T := 2 * Real.pi) k.val (t : AddCircle (2 * Real.pi)) =
          Complex.exp (((k.val : ℝ) * t : ℝ) * Complex.I) := by
        rw [fourier_coe_apply]
        congr 1
        push_cast
        have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        field_simp [h2pi]
      rw [← mul_add, mul_div_assoc, hf θ, hf (-θ),
        show (Complex.exp (((k.val : ℝ) * θ : ℝ) * Complex.I) +
            Complex.exp (((k.val : ℝ) * -θ : ℝ) * Complex.I)) / 2 =
          (Real.cos ((k.val : ℝ) * θ) : ℂ) by
          rw [Complex.ofReal_cos, Complex.cos,
            show (((k.val : ℝ) * -θ : ℝ) : ℂ) * Complex.I =
              -(((k.val : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hsum_even]
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_real_cos] using
      map_sum (Polynomial.evalRingHom (Real.cos θ))
        (fun k : Finset.Icc (-(s : ℤ)) s ↦
          Polynomial.C (c k).re * Polynomial.Chebyshev.T ℝ k.val) Finset.univ

end PeriodicLipschitzAndChebyshev

end AddCircle

namespace Polynomial

section AlgebraicJackson

private lemma lipschitzWith_ofReal_comp_cos {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|) :
    LipschitzWith
      ⟨L * (b - a) / 2, div_nonneg (mul_nonneg hL (sub_nonneg.mpr hab.le)) zero_le_two⟩
      (fun θ : ℝ ↦ (f ((a + b) / 2 + ((b - a) / 2) * Real.cos θ) : ℂ)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  have hmem (θ : ℝ) : (a + b) / 2 + ((b - a) / 2) * Real.cos θ ∈ Set.Icc a b :=
    ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
  refine (hf _ (hmem θ₁) _ (hmem θ₂)).trans ?_
  have habs : |((a + b) / 2 + ((b - a) / 2) * Real.cos θ₁) -
      ((a + b) / 2 + ((b - a) / 2) * Real.cos θ₂)| =
      ((b - a) / 2) * |Real.cos θ₁ - Real.cos θ₂| := by
    rw [show ((a + b) / 2 + ((b - a) / 2) * Real.cos θ₁) -
        ((a + b) / 2 + ((b - a) / 2) * Real.cos θ₂) =
        ((b - a) / 2) * (Real.cos θ₁ - Real.cos θ₂) by ring,
      abs_mul, abs_of_pos (by linarith)]
  rw [habs, ← mul_assoc, ← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ₁ θ₂)
    (div_nonneg (mul_nonneg hL hba.le) zero_le_two)

/-- **Jackson's Algebraic Polynomial Approximation Theorem** for Lipschitz functions on `[a, b]`:
for every `a ≤ b`, `L ≥ 0`, `L`-Lipschitz function `f` on `Set.Icc a b`, and degree bound `1 ≤ s`,
there exists a real polynomial `p ∈ Polynomial.degreeLE ℝ s` such that
`|f x - p.eval x| ≤ (b - a) * (1 + π ^ 2 / 2) * L / s` for all `x ∈ Set.Icc a b`. -/
theorem exists_degreeLE_abs_eval_sub_le_of_lipschitzOn {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ p ∈ Polynomial.degreeLE ℝ s, ∀ x ∈ Set.Icc a b,
      |f x - p.eval x| ≤ (b - a) * (1 + Real.pi ^ 2 / 2) * L / (s : ℝ) := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · refine ⟨Polynomial.C (f a), Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (Nat.cast_nonneg s)), fun x hx ↦ ?_⟩
    obtain rfl : x = a := le_antisymm hx.2 hx.1
    simp
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set φ : ℝ → ℝ := fun u ↦ (a + b) / 2 + ((b - a) / 2) * u
  have hper : Function.Periodic (fun θ : ℝ ↦ (f (φ (Real.cos θ)) : ℂ)) (2 * Real.pi) :=
    fun θ ↦ by simp only [φ, Real.cos_add_two_pi]
  have hlip_R := lipschitzWith_ofReal_comp_cos hab' hL hf
  set F : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi)
      (fun θ : ℝ ↦ (f (φ (Real.cos θ)) : ℂ)) hper hlip_R.continuous
  set K : ℝ≥0 :=
    ⟨L * (b - a) / 2, div_nonneg (mul_nonneg hL (sub_nonneg.mpr hab'.le)) zero_le_two⟩
  have hF_lip : LipschitzWith K F := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    set ybar : AddCircle (2 * Real.pi) := (y₀ : AddCircle (2 * Real.pi))
    obtain ⟨u, hu_coe, hu_norm⟩ := AddCircle.exists_coe_eq_and_abs_eq_norm (x - ybar)
    have hx : x = ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add, hu_coe]
      change x = ybar + (x - ybar)
      abel
    have hdist : dist ((y₀ + u : ℝ) : AddCircle (2 * Real.pi)) ybar = |u| := by
      rw [← hx, dist_eq_norm, hu_norm]
    change dist (F x) (F ybar) ≤ (K : ℝ) * dist x ybar
    rw [hx, hdist]
    dsimp only [F, ybar]
    rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
    simpa only [Real.dist_eq, add_sub_cancel_left] using hlip_R.dist_le_mul (y₀ + u) y₀
  set m : ℕ := s / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (s / 2)
  have h2m_le : 2 * m - 2 ≤ s := by omega
  have hs_le_2m : (s : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show s ≤ 2 * m by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set Q : C(AddCircle (2 * Real.pi), ℂ) := AddCircle.circleJacksonMean m F
  have hQ_mem : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) s :=
    AddCircle.trigPolySubspace_mono h2m_le (AddCircle.circleJacksonMean_mem_trigPolySubspace hm F)
  have hFQ_le : ‖F - Q‖ ≤ (b - a) * (1 + Real.pi ^ 2 / 2) * L / (s : ℝ) := by
    have h1 := AddCircle.norm_sub_circleJacksonMean_le_of_lipschitzWith hm hF_lip
    have hamgm : Real.pi * Real.sqrt 2 ≤ 1 + Real.pi ^ 2 / 2 := by
      have hsq : 0 ≤ (Real.pi - Real.sqrt 2) ^ 2 := sq_nonneg _
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      linarith
    have hconst : (2 * Real.pi) * (L * (b - a) / 2 : ℝ) / (Real.sqrt 2 * (m : ℝ)) ≤
        (b - a) * (1 + Real.pi ^ 2 / 2) * L / (s : ℝ) := by
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hba_pos : 0 < b - a := sub_pos.mpr hab'
      rw [div_le_div_iff₀ (by positivity) hs_pos]
      have hstep1 : (2 * Real.pi) * (L * (b - a) / 2) * (s : ℝ) =
          L * (b - a) * (Real.pi * (s : ℝ)) := by ring
      have hstep2 : (b - a) * (1 + Real.pi ^ 2 / 2) * L * (Real.sqrt 2 * (m : ℝ)) =
          L * (b - a) * ((1 + Real.pi ^ 2 / 2) * (Real.sqrt 2 * (m : ℝ))) := by ring
      rw [hstep1, hstep2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL hba_pos.le)
      calc
        Real.pi * (s : ℝ)
            ≤ Real.pi * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hs_le_2m Real.pi_pos.le
        _ = (Real.pi * Real.sqrt 2) * (Real.sqrt 2 * (m : ℝ)) := by
            linear_combination -Real.pi * (m : ℝ) * Real.sq_sqrt zero_le_two
        _ ≤ (1 + Real.pi ^ 2 / 2) * (Real.sqrt 2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hamgm (by positivity)
    exact h1.trans hconst
  obtain ⟨q, hq_mem, hq_eval⟩ := AddCircle.exists_degreeLE_eval_cos_eq_re_symm s hQ_mem
  set ψPoly : ℝ[X] :=
    Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))
  refine ⟨q.comp ψPoly, Polynomial.mem_degreeLE.mpr ?_, fun x hx ↦ ?_⟩
  · refine Polynomial.degree_le_of_natDegree_le ?_
    have hq_nat : q.natDegree ≤ s :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq_mem)
    have hψ_nat : ψPoly.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      · simp
    exact Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul hq_nat hψ_nat).trans_eq (mul_one s))
  · set u : ℝ := (2 * x - (a + b)) / (b - a)
    have hba_pos : 0 < b - a := sub_pos.mpr hab'
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hba_pos]; linarith [hx.1]
      · rw [div_le_one hba_pos]; linarith [hx.2]
    set θ : ℝ := Real.arccos u
    have hcos : Real.cos θ = u := Real.cos_arccos hu_mem.1 hu_mem.2
    have hφ : φ (Real.cos θ) = x := by
      dsimp only [φ]
      rw [hcos]
      dsimp only [u]
      field_simp [hba_pos.ne']
      ring
    have hψ_eval : ψPoly.eval x = u := by
      dsimp only [ψPoly, u]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hp_eval : (q.comp ψPoly).eval x =
        ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))) / 2).re := by
      rw [Polynomial.eval_comp, hψ_eval, ← hcos, hq_eval θ]
    have hF_pos : F (θ : AddCircle (2 * Real.pi)) = (f x : ℂ) := by
      dsimp only [F]
      rw [AddCircle.liftPeriodic_coe, hφ]
    have hF_neg : F ((-θ : ℝ) : AddCircle (2 * Real.pi)) = (f x : ℂ) := by
      dsimp only [F]
      rw [AddCircle.liftPeriodic_coe, Real.cos_neg, hφ]
    have hdiff : f x - (q.comp ψPoly).eval x =
        (((F (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi))) +
          (F ((-θ : ℝ) : AddCircle (2 * Real.pi)) -
            Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))) / 2).re := by
      rw [hp_eval, hF_pos, hF_neg]
      simp only [Complex.div_ofNat, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      ring
    rw [hdiff]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    have hpt1 : ‖F (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi))‖ ≤ ‖F - Q‖ :=
      (F - Q).norm_coe_le_norm (θ : AddCircle (2 * Real.pi))
    have hpt2 : ‖F ((-θ : ℝ) : AddCircle (2 * Real.pi)) -
        Q ((-θ : ℝ) : AddCircle (2 * Real.pi))‖ ≤ ‖F - Q‖ :=
      (F - Q).norm_coe_le_norm ((-θ : ℝ) : AddCircle (2 * Real.pi))
    have hnorm_sum := norm_add_le
      (F (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi)))
      (F ((-θ : ℝ) : AddCircle (2 * Real.pi)) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi)))
    linarith

/-- **Jackson's Algebraic Polynomial Approximation Theorem** (`LipschitzOnWith` form) on `[a, b]`
for `1 ≤ s`. -/
theorem exists_degreeLE_abs_eval_sub_le_of_lipschitzOnWith {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) {s : ℕ} (hs : 1 ≤ s) :
    ∃ p ∈ Polynomial.degreeLE ℝ s, ∀ x ∈ Set.Icc a b,
      |f x - p.eval x| ≤ (b - a) * (1 + Real.pi ^ 2 / 2) * (K : ℝ) / (s : ℝ) :=
  exists_degreeLE_abs_eval_sub_le_of_lipschitzOn hab K.coe_nonneg
    (fun x hx y hy ↦ by simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy) hs

/-- **Strict Algebraic Jackson Approximation Bound** on nondegenerate compact intervals `a < b`
for `0 < L` and `1 ≤ s`: `|f x - p.eval x| < 6 * (b - a) * L / s`, using `π < 3.15` so
`1 + π ^ 2 / 2 < 6`. -/
theorem exists_degreeLE_abs_eval_sub_lt_of_lipschitzOn {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ p ∈ Polynomial.degreeLE ℝ s, ∀ x ∈ Set.Icc a b,
      |f x - p.eval x| < 6 * (b - a) * L / (s : ℝ) := by
  obtain ⟨p, hp_deg, hp_le⟩ :=
    exists_degreeLE_abs_eval_sub_le_of_lipschitzOn hab.le hL.le hf hs
  refine ⟨p, hp_deg, fun x hx ↦ (hp_le x hx).trans_lt ?_⟩
  have hpi : 1 + Real.pi ^ 2 / 2 < 6 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hbaL : 0 < (b - a) * L := mul_pos (sub_pos.mpr hab) hL
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hnum : (b - a) * (1 + Real.pi ^ 2 / 2) * L < 6 * (b - a) * L := by
    nlinarith
  exact div_lt_div_of_pos_right hnum hs_pos

/-- **Strict Algebraic Jackson Approximation Bound** (`LipschitzOnWith` form) on nondegenerate
intervals `a < b` for `0 < K` and `1 ≤ s`. -/
theorem exists_degreeLE_abs_eval_sub_lt_of_lipschitzOnWith {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    (hK : 0 < K) {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Set.Icc a b)) {s : ℕ} (hs : 1 ≤ s) :
    ∃ p ∈ Polynomial.degreeLE ℝ s, ∀ x ∈ Set.Icc a b,
      |f x - p.eval x| < 6 * (b - a) * (K : ℝ) / (s : ℝ) :=
  exists_degreeLE_abs_eval_sub_lt_of_lipschitzOn hab (NNReal.coe_pos.mpr hK)
    (fun x hx y hy ↦ by
      have h := hf.dist_le_mul x hx y hy
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h) hs

end AlgebraicJackson

section BenchmarkWitnesses

/-- The absolute value function `x ↦ |x|` is `1`-Lipschitz on every compact interval `[a, b]`. -/
theorem lipschitzOnWith_abs_Icc (a b : ℝ) :
    LipschitzOnWith 1 (fun x : ℝ ↦ |x|) (Set.Icc a b) :=
  LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le x y

/-- **Benchmark Jackson witness (`s = 1`)** for `x ↦ |x|` on `[-1, 1]`. -/
theorem exists_degreeLE_one_abs_eval_sub_le_abs :
    ∃ p ∈ Polynomial.degreeLE ℝ 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - p.eval x| ≤ 2 * (1 + Real.pi ^ 2 / 2) := by
  obtain ⟨p, hp_deg, hp_le⟩ := exists_degreeLE_abs_eval_sub_le_of_lipschitzOnWith
    (by norm_num : (-1 : ℝ) ≤ 1) (lipschitzOnWith_abs_Icc (-1) 1) (s := 1) le_rfl
  refine ⟨p, hp_deg, fun x hx ↦ (hp_le x hx).trans_eq ?_⟩
  norm_num

/-- **Benchmark Jackson witness (`s = 2`)** for `x ↦ |x|` on `[-1, 1]`. -/
theorem exists_degreeLE_two_abs_eval_sub_le_abs :
    ∃ p ∈ Polynomial.degreeLE ℝ 2, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - p.eval x| ≤ 1 + Real.pi ^ 2 / 2 := by
  obtain ⟨p, hp_deg, hp_le⟩ := exists_degreeLE_abs_eval_sub_le_of_lipschitzOnWith
    (by norm_num : (-1 : ℝ) ≤ 1) (lipschitzOnWith_abs_Icc (-1) 1) (s := 2) (by decide)
  refine ⟨p, hp_deg, fun x hx ↦ (hp_le x hx).trans_eq ?_⟩
  norm_num

/-- **Strict benchmark witness (`s = 2`)** for `x ↦ |x|` on `[-1, 1]`, yielding uniform error
strictly less than `6`. -/
theorem exists_degreeLE_two_abs_eval_sub_lt_six_abs :
    ∃ p ∈ Polynomial.degreeLE ℝ 2, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - p.eval x| < 6 := by
  obtain ⟨p, hp_deg, hp_lt⟩ := exists_degreeLE_abs_eval_sub_lt_of_lipschitzOnWith
    (by norm_num : (-1 : ℝ) < 1) zero_lt_one (lipschitzOnWith_abs_Icc (-1) 1) (s := 2) (by decide)
  refine ⟨p, hp_deg, fun x hx ↦ (hp_lt x hx).trans_eq ?_⟩
  norm_num

/-- **Exact minimax degree-`1` witness** for `x ↦ |x|` on `[-1, 1]`: the constant polynomial `1 / 2`
achieves uniform error `1 / 2`. -/
theorem abs_sub_eval_C_half_le_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x|) - (Polynomial.C (1 / 2 : ℝ)).eval x| ≤ 1 / 2 := by
  rw [Polynomial.eval_C, abs_sub_le_iff]
  have habs : |x| ≤ 1 := abs_le.mpr hx
  constructor <;> linarith [abs_nonneg x]

/-- **Minimax sharpness witness (`s = 1`)** for `x ↦ |x|` on `[-1, 1]`: no polynomial of degree
`≤ 1` achieves uniform error strictly less than `1 / 2` on `[-1, 1]`. -/
theorem not_exists_degreeLE_one_abs_sub_eval_lt_half :
    ¬ ∃ p ∈ Polynomial.degreeLE ℝ 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - p.eval x| < 1 / 2 := by
  rintro ⟨p, hp_deg, hp⟩
  have hnat : p.natDegree < 2 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp_deg))
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    rw [p.as_sum_range' 2 hnat, Finset.sum_range_succ, Finset.sum_range_one]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  set c₀ : ℝ := p.coeff 0
  set c₁ : ℝ := p.coeff 1
  have hm1 := hp (-1) ⟨le_rfl, by norm_num⟩
  have h0 := hp 0 ⟨by norm_num, by norm_num⟩
  have hp1 := hp 1 ⟨by norm_num, le_rfl⟩
  rw [hp_eq] at hm1 h0 hp1
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    abs_neg, abs_one, abs_zero, mul_neg, mul_one, mul_zero, add_zero] at hm1 h0 hp1
  rw [abs_sub_lt_iff] at hm1 h0 hp1
  linarith

/-- **Exact minimax degree-`2` witness** for `x ↦ |x|` on `[-1, 1]`: the quadratic `X ^ 2 + 1 / 8`
achieves uniform error `1 / 8`. -/
theorem abs_sub_eval_X_sq_add_one_eighth_le_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(|x|) - (Polynomial.X ^ 2 + Polynomial.C (1 / 8 : ℝ)).eval x| ≤ 1 / 8 := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [show x ^ 2 = |x| ^ 2 by rw [sq_abs], abs_sub_le_iff]
  have hsq : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg (|x| - 1 / 2)
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h1 : |x| ≤ 1 := abs_le.mpr hx
  have hprod : |x| * (1 - |x|) ≥ 0 := mul_nonneg h0 (sub_nonneg.mpr h1)
  constructor <;> nlinarith

/-- **Minimax sharpness witness (`s = 2`)** for `x ↦ |x|` on `[-1, 1]`: no polynomial of degree
`≤ 2` achieves uniform error strictly less than `1 / 8` on `[-1, 1]`. -/
theorem not_exists_degreeLE_two_abs_sub_eval_lt_one_eighth :
    ¬ ∃ p ∈ Polynomial.degreeLE ℝ 2, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |(|x|) - p.eval x| < 1 / 8 := by
  rintro ⟨p, hp_deg, hp⟩
  have hnat : p.natDegree < 3 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp_deg))
  have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
    rw [p.as_sum_range' 3 hnat, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [← Polynomial.C_mul_X_pow_eq_monomial]
  set c₀ : ℝ := p.coeff 0
  set c₁ : ℝ := p.coeff 1
  set c₂ : ℝ := p.coeff 2
  have hmhalf := hp (-1 / 2) ⟨by norm_num, by norm_num⟩
  have h0 := hp 0 ⟨by norm_num, by norm_num⟩
  have hphalf := hp (1 / 2) ⟨by norm_num, by norm_num⟩
  have hp1 := hp 1 ⟨by norm_num, le_rfl⟩
  rw [hp_eq] at hmhalf h0 hphalf hp1
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_pow] at hmhalf h0 hphalf hp1
  have habs_mh : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have habs_0 : |(0 : ℝ)| = 0 := abs_zero
  have habs_ph : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have habs_1 : |(1 : ℝ)| = 1 := abs_one
  rw [habs_mh, abs_sub_lt_iff] at hmhalf
  rw [habs_0, abs_sub_lt_iff] at h0
  rw [habs_ph, abs_sub_lt_iff] at hphalf
  rw [habs_1, abs_sub_lt_iff] at hp1
  linarith

end BenchmarkWitnesses

end Polynomial
