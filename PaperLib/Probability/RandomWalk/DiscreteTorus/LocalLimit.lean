module

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import PaperLib.Probability.RandomWalk.DiscreteTorus.SpectralKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Quantitative Local Central Limit Theorem and Riemann Quadrature on Discrete Tori

On the $d$-dimensional finite discrete torus $(\mathbb{Z}/N\mathbb{Z})^d$ modeled canonically as
`Fin d → ZMod N`, this module connects the rescaled continuous-time lazy simple random walk heat
kernel `heatKernelMatrix (torusSrwRate d N) (t * N^2) 0 x / torusUniform d N x` to the periodic
continuum heat kernel `UnitAddTorus.torusHeatKernel d (t / 2)` on `UnitAddTorus (Fin d)`:

1. **Canonical discrete-to-continuum torus embedding and character compatibility**:
   `ProbabilityTheory.torusEmbed`, exact additive group homomorphism laws for `[NeZero N]`,
   injectivity, and Fourier character compatibility `ProbabilityTheory.mFourier_torusEmbed`
   intertwining `mFourier k` on `UnitAddTorus (Fin d)` with `ZMod.piAddChar N` on
   `Fin d → ZMod N`.
2. **Quantitative local central limit theorem on $(\mathbb{Z}/N\mathbb{Z})^d$**:
   uniform $O(1 / N^2)$ supremum convergence `exists_local_clt_torusHeatKernel_sup_le` over
   compact diffusive time intervals `t ∈ Set.Icc a b` (`0 < a ≤ b`, `3 ≤ N`), together with
   $O(1 / N)$ supremum and discrete $L^p(\pi)$ corollaries for `p ∈ Set.Icc 1 2`.
3. **Grid-cube partition, Lipschitz Riemann quadrature, and $L^p$ continuum comparison**:
   the fundamental cube `ProbabilityTheory.torusGridCube`, exact cube-translate integral
   decomposition `ProbabilityTheory.integral_eq_sum_setIntegral_torusGridCube` and Haar volume
   `((N : ℝ) ^ d)⁻¹`, explicit Lipschitz Riemann-sum error `Real.sqrt d * L / N`, uniform $O(1 / N)$
   $L^p$ Riemann-sum comparison `exists_rpow_torusHeatKernel_sub_one_riemann_le` for
   `UnitAddTorus.torusHeatKernel d (t / 2)`, and combined discrete-to-continuum $L^p$ profile
   convergence `exists_local_clt_torusHeatKernel_sub_one_rpow_integral_le`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.torusEmbed`, `ProbabilityTheory.torusEmbed_add`,
  `ProbabilityTheory.torusEmbed_neg`, `ProbabilityTheory.torusEmbed_sub`,
  `ProbabilityTheory.torusEmbed_injective`, `ProbabilityTheory.mFourier_torusEmbed`.
* `ProbabilityTheory.exists_local_clt_torusHeatKernel_sup_le`,
  `ProbabilityTheory.exists_local_clt_torusHeatKernel_sup_le_div_natCast`,
  `ProbabilityTheory.exists_local_clt_torusHeatKernel_rpow_le`,
  `ProbabilityTheory.exists_local_clt_torusHeatKernel_rpow_sub_one_le`.
* `ProbabilityTheory.torusGridCube`, `ProbabilityTheory.measurableSet_torusGridCube`,
  `ProbabilityTheory.integral_eq_sum_setIntegral_torusGridCube`,
  `ProbabilityTheory.volume_real_torusGridCube`,
  `ProbabilityTheory.abs_sum_torusUniform_mul_sub_integral_le`,
  `ProbabilityTheory.exists_rpow_torusHeatKernel_sub_one_riemann_le`,
  `ProbabilityTheory.exists_local_clt_torusHeatKernel_sub_one_rpow_integral_le`.

## References

* Federico Sau, *Concentration and local smoothness of the averaging process*, arXiv:2311.14176
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Real Set Topology UnitAddTorus WithLp
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Canonical Discrete-to-Continuum Torus Embedding and Character Compatibility -/

section TorusEmbed

/-- Canonical embedding of the discrete torus `Fin d → ZMod N` into the continuum unit flat torus
`UnitAddTorus (Fin d)` mapping coordinate `x i` to `((x i).val : ℝ) / N` modulo `1`. -/
def torusEmbed {d N : ℕ} (x : Fin d → ZMod N) : UnitAddTorus (Fin d) :=
  fun i ↦ ((((x i).val : ℝ) / (N : ℝ)) : UnitAddCircle)

/-- Function-level definitional expansion of `ProbabilityTheory.torusEmbed`. -/
theorem torusEmbed_def {d N : ℕ} (x : Fin d → ZMod N) :
    torusEmbed x = fun i ↦ ((((x i).val : ℝ) / (N : ℝ)) : UnitAddCircle) := by rfl

/-- Coordinatewise evaluation of `ProbabilityTheory.torusEmbed`. -/
@[simp, grind =]
theorem torusEmbed_apply {d N : ℕ} (x : Fin d → ZMod N) (i : Fin d) :
    torusEmbed x i = ((((x i).val : ℝ) / (N : ℝ)) : UnitAddCircle) := by rfl

/-- `torusEmbed` maps the origin of `Fin d → ZMod N` to `0 : UnitAddTorus (Fin d)`. -/
@[simp, grind =]
theorem torusEmbed_zero (d N : ℕ) :
    torusEmbed (0 : Fin d → ZMod N) = 0 := by
  ext i; simp [torusEmbed_apply]

private lemma val_div_mem_Ico {N : ℕ} [NeZero N] (a : ZMod N) :
    ((a.val : ℝ) / (N : ℝ)) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
  ⟨by positivity, by
    rw [zero_add, div_lt_one (Nat.cast_pos.mpr (NeZero.pos N))]
    exact Nat.cast_lt.mpr (ZMod.val_lt a)⟩

private lemma equivIco_torusEmbed {d N : ℕ} [NeZero N] (x : Fin d → ZMod N) (i : Fin d) :
    (AddCircle.equivIco 1 0 (torusEmbed x i) : ℝ) = ((x i).val : ℝ) / (N : ℝ) :=
  AddCircle.equivIco_coe_of_mem (val_div_mem_Ico (x i))

/-- Additivity of `torusEmbed` on `Fin d → ZMod N` for `[NeZero N]`. -/
@[simp]
theorem torusEmbed_add {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N) :
    torusEmbed (x + y) = torusEmbed x + torusEmbed y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext i; simp only [torusEmbed_apply, Pi.add_apply]
  have hdiv : (((x i + y i).val : ℝ) / (N : ℝ)) + (((((x i).val + (y i).val) / N : ℕ) : ℤ) : ℝ) =
      ((x i).val : ℝ) / (N : ℝ) + ((y i).val : ℝ) / (N : ℝ) := by
    have hnat : (x i + y i).val + N * (((x i).val + (y i).val) / N) = (x i).val + (y i).val := by
      rw [ZMod.val_add, Nat.mod_add_div]
    have hreal : ((x i + y i).val : ℝ) + (N : ℝ) * ((((x i).val + (y i).val) / N : ℕ) : ℝ) =
        ((x i).val : ℝ) + ((y i).val : ℝ) := by exact_mod_cast hnat
    rw [Int.cast_natCast]; field_simp [hN]; linarith
  rw [← QuotientAddGroup.mk_add, ← hdiv, QuotientAddGroup.mk_add]
  have hper : ((((((x i).val + (y i).val) / N : ℕ) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨(((x i).val + (y i).val) / N : ℕ), by simp⟩
  rw [hper, add_zero]

/-- Negation equivariance of `torusEmbed` on `Fin d → ZMod N` for `[NeZero N]`. -/
@[simp]
theorem torusEmbed_neg {d N : ℕ} [NeZero N] (x : Fin d → ZMod N) :
    torusEmbed (-x) = -torusEmbed x :=
  eq_neg_of_add_eq_zero_left (by rw [← torusEmbed_add, neg_add_cancel, torusEmbed_zero])

/-- Subtraction equivariance of `torusEmbed` on `Fin d → ZMod N` for `[NeZero N]`. -/
@[simp]
theorem torusEmbed_sub {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N) :
    torusEmbed (x - y) = torusEmbed x - torusEmbed y := by
  rw [sub_eq_add_neg, torusEmbed_add, torusEmbed_neg, sub_eq_add_neg]

/-- Injectivity of `torusEmbed` for `[NeZero N]`. -/
theorem torusEmbed_injective {d N : ℕ} [NeZero N] :
    Function.Injective (torusEmbed (d := d) (N := N)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  intro x y hxy; ext i
  have hi := congrArg (fun u : UnitAddTorus (Fin d) ↦ (AddCircle.equivIco 1 0 (u i) : ℝ)) hxy
  simp only [equivIco_torusEmbed] at hi
  have hval : ((x i).val : ℝ) = ((y i).val : ℝ) := by
    calc ((x i).val : ℝ) = ((x i).val : ℝ) / (N : ℝ) * (N : ℝ) := (div_mul_cancel₀ _ hN).symm
      _ = ((y i).val : ℝ) / (N : ℝ) * (N : ℝ) := by rw [hi]
      _ = ((y i).val : ℝ) := div_mul_cancel₀ _ hN
  exact ZMod.val_injective N (Nat.cast_inj.mp hval)

/-- Continuum Fourier monomials restricted along `torusEmbed` agree with the canonical discrete
torus additive characters `ZMod.piAddChar`. -/
theorem mFourier_torusEmbed {d N : ℕ} [NeZero N] (k : Fin d → ℤ) (x : Fin d → ZMod N) :
    mFourier k (torusEmbed x) = ZMod.piAddChar N (fun i ↦ (k i : ZMod N)) x := by
  rw [torusEmbed_def, TauCeti.UnitAddTorus.mFourier_coe_apply, ZMod.piAddChar_apply]
  have hdot : (fun i : Fin d ↦ (k i : ZMod N)) ⬝ᵥ x =
      ((∑ i : Fin d, k i * ((x i).val : ℤ) : ℤ) : ZMod N) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hdot, ZMod.stdAddChar_coe]; congr 1; push_cast
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TorusEmbed

/-! ### 2. Quantitative Local Central Limit Theorem on the Discrete Torus -/

section LocalCLT

private abbrev valMinAbsVec {d N : ℕ} (m : Fin d → ZMod N) : Fin d → ℤ :=
  fun i ↦ (m i).valMinAbs

private lemma valMinAbsVec_injective {d N : ℕ} :
    Function.Injective (valMinAbsVec (d := d) (N := N)) := fun _ _ h ↦
  funext fun i ↦ ZMod.injective_valMinAbs (congrFun h i)

private lemma coe_valMinAbsVec {d N : ℕ} (m : Fin d → ZMod N) :
    (fun i ↦ ((valMinAbsVec m i : ℤ) : ZMod N)) = m :=
  funext fun i ↦ ZMod.coe_valMinAbs (m i)

private lemma abs_valMinAbs_le_half {N : ℕ} [NeZero N] (z : ZMod N) :
    |(z.valMinAbs : ℝ)| ≤ (N : ℝ) / 2 := by
  have hle : z.valMinAbs.natAbs * 2 ≤ N := by have := ZMod.natAbs_valMinAbs_le z; omega
  have hr : (z.valMinAbs.natAbs : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast hle
  have heq : |(z.valMinAbs : ℝ)| = (z.valMinAbs.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  linarith

private lemma exists_coord_ge_half_of_not_mem_image {d N : ℕ} [NeZero N] {k : Fin d → ℤ}
    (hk : k ∉ Finset.univ.image (valMinAbsVec (d := d) (N := N))) :
    ∃ i : Fin d, (N : ℝ) / 2 ≤ |(k i : ℝ)| := by
  have hnot : ¬ ∀ i : Fin d, k i * 2 ∈ Set.Ioc (- (N : ℤ)) (N : ℤ) := fun hall ↦
    hk (Finset.mem_image.mpr ⟨fun i ↦ (k i : ZMod N), Finset.mem_univ _, funext fun i ↦
      (ZMod.valMinAbs_spec (k i : ZMod N) (k i)).mpr ⟨rfl, hall i⟩⟩)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, ?_⟩
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hle | hgt
  · have h2 : (N : ℝ) ≤ -(k i : ℝ) * 2 := by exact_mod_cast (show (N : ℤ) ≤ -k i * 2 by omega)
    linarith [neg_le_abs (k i : ℝ)]
  · have h2 : (N : ℝ) ≤ (k i : ℝ) * 2 := by exact_mod_cast (show (N : ℤ) ≤ k i * 2 by omega)
    linarith [le_abs_self (k i : ℝ)]

private lemma torusEigenvalue1D_eq_valMinAbs {N : ℕ} [NeZero N] (z : ZMod N) :
    torusEigenvalue1D N z.val =
      1 - Real.cos (2 * Real.pi * (z.valMinAbs : ℝ) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hv := ZMod.val_eq_ite_valMinAbs z
  rw [torusEigenvalue1D_def]
  split_ifs at hv with hle
  · simp only [Nat.cast_zero, add_zero] at hv
    have hr : (z.val : ℝ) = (z.valMinAbs : ℝ) := by exact_mod_cast hv
    rw [hr]
  · have hr : (z.val : ℝ) = (z.valMinAbs : ℝ) + (N : ℝ) := by exact_mod_cast hv
    rw [hr, show 2 * Real.pi * ((z.valMinAbs : ℝ) + (N : ℝ)) / (N : ℝ) =
        2 * Real.pi * (z.valMinAbs : ℝ) / (N : ℝ) + 2 * Real.pi by field_simp [hN],
      Real.cos_add_two_pi]

private lemma eight_mul_sq_le_torusEigenvalue1D {N : ℕ} [NeZero N] (z : ZMod N) :
    8 * (z.valMinAbs : ℝ) ^ 2 ≤ torusEigenvalue1D N z.val * (N : ℝ) ^ 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have habs_le := abs_valMinAbs_le_half z
  have harg : |2 * Real.pi * (z.valMinAbs : ℝ) / (N : ℝ)| ≤ Real.pi := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos,
      abs_of_pos hN, div_le_iff₀ hN]; nlinarith [Real.pi_pos]
  have hcos := Real.cos_le_one_sub_mul_cos_sq harg
  refine (div_le_iff₀ (pow_pos hN 2)).mp ?_
  rw [torusEigenvalue1D_eq_valMinAbs]
  have hsimp : 2 / Real.pi ^ 2 * (2 * Real.pi * (z.valMinAbs : ℝ) / (N : ℝ)) ^ 2 =
      8 * (z.valMinAbs : ℝ) ^ 2 / (N : ℝ) ^ 2 := by field_simp [Real.pi_ne_zero, hN.ne']; ring
  linarith

private lemma torusEigenvalue1D_taylor_bounds {N : ℕ} [NeZero N] (z : ZMod N) :
    torusEigenvalue1D N z.val * (N : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * (z.valMinAbs : ℝ) ^ 2 ∧
      2 * Real.pi ^ 2 * (z.valMinAbs : ℝ) ^ 2 - torusEigenvalue1D N z.val * (N : ℝ) ^ 2 ≤
        2 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2) * (z.valMinAbs : ℝ) ^ 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set u : ℝ := Real.pi * |(z.valMinAbs : ℝ)| / (N : ℝ)
  have hu_nonneg : 0 ≤ u := by positivity
  have hsin_repr : torusEigenvalue1D N z.val = 2 * Real.sin u ^ 2 := by
    rw [torusEigenvalue1D_eq_valMinAbs,
      show 2 * Real.pi * (z.valMinAbs : ℝ) / (N : ℝ) =
        2 * (Real.pi * (z.valMinAbs : ℝ) / (N : ℝ)) by ring,
      Real.cos_two_mul', Real.cos_sq']
    have habs_sin : Real.sin (Real.pi * (z.valMinAbs : ℝ) / (N : ℝ)) ^ 2 = Real.sin u ^ 2 := by
      rcases le_or_gt 0 (z.valMinAbs : ℝ) with h0 | h0
      · simp [u, abs_of_nonneg h0]
      · simp [u, abs_of_neg h0, mul_neg, neg_div, Real.sin_neg]
    linarith
  have hu2 : u ^ 2 * (N : ℝ) ^ 2 = Real.pi ^ 2 * (z.valMinAbs : ℝ) ^ 2 := by
    simp only [u, div_pow, mul_pow, sq_abs]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  constructor
  · rw [hsin_repr]; nlinarith [ (Real.sin_sq_le_sq : Real.sin u ^ 2 ≤ u ^ 2), pow_pos hN 2]
  · rw [hsin_repr]
    rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
    · have hz0 : (z.valMinAbs : ℝ) = 0 := by
        have : Real.pi * |(z.valMinAbs : ℝ)| / (N : ℝ) = 0 := hu0.symm
        rcases mul_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hN.ne') with hpi | habs
        · exact absurd hpi Real.pi_ne_zero
        · exact abs_eq_zero.mp habs
      simp [← hu0, hz0]
    · have hu_lt_two : u ≤ 2 := by
        dsimp only [u]
        rw [div_le_iff₀ hN]
        have h1 := mul_le_mul_of_nonneg_left (abs_valMinAbs_le_half z) Real.pi_pos.le
        have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : 0 ≤ (N : ℝ) / 2)
        linarith
      have hsin_ge : (u - u ^ 3 / 6) ^ 2 ≤ Real.sin u ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) (Real.sin_gt_sub_cube hu_pos).le 2
      have hsin_N : (u - u ^ 3 / 6) ^ 2 * (N : ℝ) ^ 2 ≤ Real.sin u ^ 2 * (N : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsin_ge (pow_pos hN 2).le
      have hu4 : u ^ 4 * (N : ℝ) ^ 2 =
          Real.pi ^ 4 / (N : ℝ) ^ 2 * (z.valMinAbs : ℝ) ^ 4 := by
        have hsq_abs : |(z.valMinAbs : ℝ)| ^ 4 = (z.valMinAbs : ℝ) ^ 4 := by
          calc |(z.valMinAbs : ℝ)| ^ 4 = (|(z.valMinAbs : ℝ)| ^ 2) ^ 2 := by ring
            _ = ((z.valMinAbs : ℝ) ^ 2) ^ 2 := by rw [sq_abs]
            _ = (z.valMinAbs : ℝ) ^ 4 := by ring
        simp only [u, div_pow, mul_pow, hsq_abs]; field_simp [hN.ne']
      have hu6 : 0 ≤ u ^ 6 * (N : ℝ) ^ 2 := by positivity
      have hexp4 : (u ^ 4 * (N : ℝ) ^ 2) / 3 =
          Real.pi ^ 4 / (3 * (N : ℝ) ^ 2) * (z.valMinAbs : ℝ) ^ 4 := by rw [hu4]; ring
      linarith [show (u - u ^ 3 / 6) ^ 2 * (N : ℝ) ^ 2 =
          u ^ 2 * (N : ℝ) ^ 2 - (u ^ 4 * (N : ℝ) ^ 2) / 3 + (u ^ 6 * (N : ℝ) ^ 2) / 36 by ring,
        show 2 * (Real.pi ^ 4 / (3 * (N : ℝ) ^ 2) * (z.valMinAbs : ℝ) ^ 4) =
          2 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2) * (z.valMinAbs : ℝ) ^ 4 by ring]

private lemma summable_exp_neg_mul_sum_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
  set s : ℝ := c / (4 * Real.pi ^ 2)
  have hs : 0 < s := by positivity
  have hsum := ((UnitAddTorus.hasSum_torusHeatKernel_mFourier (n := d) hs).map
    (ContinuousMap.evalCLM ℂ 0) (ContinuousMap.evalCLM ℂ 0).continuous).summable.norm
  refine hsum.congr fun k ↦ ?_
  rw [Function.comp_apply, ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    norm_smul, norm_mFourier_apply, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  congr 1; simp only [s]; field_simp [Real.pi_ne_zero]

private lemma summable_sum_fourth_mul_exp_neg {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable fun k : Fin d → ℤ ↦
      (∑ i : Fin d, (k i : ℝ) ^ 4) * Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2) := by
  set b : ℝ := c / 2
  have hb : 0 < b := half_pos hc
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_exp_neg_mul_sum_sq (d := d) hb).mul_left (2 / b ^ 2))
  set q : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfourth : ∑ i : Fin d, (k i : ℝ) ^ 4 ≤ q ^ 2 := by
    have h1 : ∑ i : Fin d, ((k i : ℝ) ^ 2) ^ 2 ≤ (∑ i : Fin d, (k i : ℝ) ^ 2) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg (k i : ℝ)
    simpa [show ∀ i : Fin d, ((k i : ℝ) ^ 2) ^ 2 = (k i : ℝ) ^ 4 from fun _ ↦ by ring] using h1
  have hexp_bound : q ^ 2 * Real.exp (-b * q) ≤ 2 / b ^ 2 := by
    have hfac := Real.pow_div_factorial_le_exp (b * q) (by positivity) 2
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hfac2 : b ^ 2 * q ^ 2 / 2 ≤ Real.exp (b * q) := by
      simpa [Nat.factorial_two, mul_pow] using hfac
    calc q ^ 2 = 2 / b ^ 2 * (b ^ 2 * q ^ 2 / 2) := by field_simp [hb.ne']
      _ ≤ 2 / b ^ 2 * Real.exp (b * q) := mul_le_mul_of_nonneg_left hfac2 (by positivity)
  calc (∑ i : Fin d, (k i : ℝ) ^ 4) * Real.exp (-c * q)
      ≤ q ^ 2 * Real.exp (-c * q) := mul_le_mul_of_nonneg_right hfourth (Real.exp_pos _).le
    _ = (q ^ 2 * Real.exp (-b * q)) * Real.exp (-b * q) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [b]; ring
    _ ≤ 2 / b ^ 2 * Real.exp (-b * q) :=
        mul_le_mul_of_nonneg_right hexp_bound (Real.exp_pos _).le

private lemma abs_exp_neg_sub_exp_neg_le {A B : ℝ} (hAB : A ≤ B) :
    |Real.exp (-A) - Real.exp (-B)| ≤ (B - A) * Real.exp (-A) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have h1 : 1 - Real.exp (-(B - A)) ≤ B - A := by linarith [Real.add_one_le_exp (-(B - A))]
  calc Real.exp (-A) - Real.exp (-B)
      = Real.exp (-A) * (1 - Real.exp (-(B - A))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    _ ≤ (B - A) * Real.exp (-A) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- **Quantitative Local Central Limit Theorem on the Discrete Torus**: on any compact diffusive
time interval `[a, b]` (`0 < a ≤ b`) and modulus `3 ≤ N`, the rescaled lazy simple random walk
density `heatKernelMatrix (torusSrwRate d N) (t * N^2) 0 x / torusUniform d N x` approximates the
continuum torus heat kernel `UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x)` uniformly in
`x : Fin d → ZMod N` at rate `O(1 / N^2)`. -/
theorem exists_local_clt_torusHeatKernel_sup_le (d : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ x : Fin d → ZMod N,
        |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
          UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x)| ≤ C / (N : ℝ) ^ 2 := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hsum4 := summable_sum_fourth_mul_exp_neg (d := d) (c := 8 * a) (by positivity)
  have hsumG := summable_exp_neg_mul_sum_sq (d := d) (c := Real.pi ^ 2 * a) (by positivity)
  set S4 : ℝ := ∑' k : Fin d → ℤ,
    (∑ i : Fin d, (k i : ℝ) ^ 4) * Real.exp (-(8 * a) * ∑ i : Fin d, (k i : ℝ) ^ 2)
  set SG : ℝ := ∑' k : Fin d → ℤ, Real.exp (-(Real.pi ^ 2 * a) * ∑ i : Fin d, (k i : ℝ) ^ 2)
  have hS4_nonneg : 0 ≤ S4 :=
    tsum_nonneg fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (Real.exp_pos _).le
  have hSG_nonneg : 0 ≤ SG := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  set C : ℝ := 1 + 2 * Real.pi ^ 4 * b / 3 * S4 + 4 / (Real.pi ^ 2 * a) * SG
  refine ⟨C, by positivity, fun {N} _ hN {t} ht x ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN_pos 2
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have ht2_pos : 0 < t / 2 := half_pos ht_pos
  let f_disc : (Fin d → ZMod N) → ℂ := fun y ↦
    ((heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 y : ℝ) : ℂ)
  have hdisc_eq : ((heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x /
      torusUniform d N x : ℝ) : ℂ) =
      ∑ m : Fin d → ZMod N,
        ((Real.exp (-torusEigenvalue d N m * (t * (N : ℝ) ^ 2)) : ℝ) : ℂ) *
          ZMod.piAddChar N m x := by
    have hidft := congrFun (ZMod.piIDFT_piDFT f_disc) x
    rw [ZMod.piIDFT_apply_sum, Fintype.card_fin] at hidft
    have hNd_ne : ((N : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
    rw [torusUniform_apply, div_inv_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, show ((heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x :
        ℝ) : ℂ) = f_disc x from rfl, ← hidft, mul_comm _ ((N : ℂ) ^ d), ← mul_assoc,
      mul_inv_cancel₀ hNd_ne, one_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [piDFT_heatKernelMatrix_torusSrwRate_zero hN, ZMod.piAddChar_symm]
  let F : (Fin d → ℤ) → ℂ := fun k ↦
    ((Real.exp (-2 * Real.pi ^ 2 * t * ∑ i : Fin d, (k i : ℝ) ^ 2) : ℝ) : ℂ) *
      mFourier k (torusEmbed x)
  have hF_hasSum : HasSum F ((UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) : ℝ) : ℂ) := by
    have hpt := (UnitAddTorus.hasSum_torusHeatKernel_mFourier (n := d) ht2_pos).map
      (ContinuousMap.evalCLM ℂ (torusEmbed x)) (ContinuousMap.evalCLM ℂ (torusEmbed x)).continuous
    refine hpt.congr_fun fun k ↦ ?_
    dsimp only [F]
    rw [Function.comp_apply, ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    congr 2; ring
  let S : Finset (Fin d → ℤ) := Finset.univ.image (valMinAbsVec (d := d) (N := N))
  let Sc : Set (Fin d → ℤ) := (S : Set (Fin d → ℤ))ᶜ
  have hcont_split : ((UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) : ℝ) : ℂ) =
      (∑ m : Fin d → ZMod N, F (valMinAbsVec m)) + ∑' k : Sc, F k.val := by
    rw [← hF_hasSum.tsum_eq, ← hF_hasSum.summable.sum_add_tsum_compl (s := S),
      Finset.sum_image (fun _ _ _ _ h ↦ valMinAbsVec_injective h)]
  have hbox : ‖∑ m : Fin d → ZMod N,
      (((Real.exp (-torusEigenvalue d N m * (t * (N : ℝ) ^ 2)) : ℝ) : ℂ) * ZMod.piAddChar N m x -
        F (valMinAbsVec m))‖ ≤
      (2 * Real.pi ^ 4 * b / 3 * S4) / (N : ℝ) ^ 2 := by
    let w : (Fin d → ℤ) → ℝ := fun k ↦
      (2 * Real.pi ^ 4 * b / (3 * (N : ℝ) ^ 2)) *
        ((∑ i : Fin d, (k i : ℝ) ^ 4) * Real.exp (-(8 * a) * ∑ i : Fin d, (k i : ℝ) ^ 2))
    calc ‖∑ m : Fin d → ZMod N,
          (((Real.exp (-torusEigenvalue d N m * (t * (N : ℝ) ^ 2)) : ℝ) : ℂ) *
            ZMod.piAddChar N m x - F (valMinAbsVec m))‖
        ≤ ∑ m : Fin d → ZMod N,
            ‖((Real.exp (-torusEigenvalue d N m * (t * (N : ℝ) ^ 2)) : ℝ) : ℂ) *
              ZMod.piAddChar N m x - F (valMinAbsVec m)‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin d → ZMod N, w (valMinAbsVec m) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hchar : mFourier (valMinAbsVec m) (torusEmbed x) = ZMod.piAddChar N m x := by
            rw [mFourier_torusEmbed, coe_valMinAbsVec]
          simp only [F, hchar, ← sub_mul, norm_mul, ZMod.norm_piAddChar, mul_one,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          set A : ℝ := torusEigenvalue d N m * (t * (N : ℝ) ^ 2)
          set B : ℝ := 2 * Real.pi ^ 2 * t * ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2
          have hlam_le : torusEigenvalue d N m * (N : ℝ) ^ 2 ≤
              2 * Real.pi ^ 2 * ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2 := by
            rw [torusEigenvalue_def, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ (torusEigenvalue1D_taylor_bounds (m i)).1
          have hAB : A ≤ B := by
            have h1 := mul_le_mul_of_nonneg_left hlam_le ht_pos.le
            linarith [show A = t * (torusEigenvalue d N m * (N : ℝ) ^ 2) by simp only [A]; ring,
              show B = t * (2 * Real.pi ^ 2 * ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) by
                simp only [B]; ring]
          have hBA : B - A ≤ (2 * Real.pi ^ 4 * b / (3 * (N : ℝ) ^ 2)) *
              ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 4 := by
            have hdiff : 2 * Real.pi ^ 2 * (∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) -
                torusEigenvalue d N m * (N : ℝ) ^ 2 ≤
                (2 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) *
                  ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 4 := by
              rw [torusEigenvalue_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
                Finset.mul_sum]
              exact Finset.sum_le_sum fun i _ ↦ (torusEigenvalue1D_taylor_bounds (m i)).2
            calc B - A = t * (2 * Real.pi ^ 2 * (∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) -
                    torusEigenvalue d N m * (N : ℝ) ^ 2) := by simp only [A, B]; ring
              _ ≤ t * ((2 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) *
                    ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_left hdiff ht_pos.le
              _ ≤ b * ((2 * Real.pi ^ 4 / (3 * (N : ℝ) ^ 2)) *
                    ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 4) :=
                  mul_le_mul_of_nonneg_right ht.2 (by positivity)
              _ = (2 * Real.pi ^ 4 * b / (3 * (N : ℝ) ^ 2)) *
                    ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 4 := by ring
          have hA_ge : 8 * a * (∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) ≤ A := by
            have hq : 8 * (∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) ≤
                torusEigenvalue d N m * (N : ℝ) ^ 2 := by
              rw [torusEigenvalue_def, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_le_sum fun i _ ↦ eight_mul_sq_le_torusEigenvalue1D (m i)
            calc 8 * a * (∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2)
                ≤ 8 * t * (∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith [ht.1])
                    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              _ = t * (8 * ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) := by ring
              _ ≤ t * (torusEigenvalue d N m * (N : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hq ht_pos.le
              _ = A := by simp only [A]; ring
          have hexpA : Real.exp (-A) ≤
              Real.exp (-(8 * a) * ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [show -torusEigenvalue d N m * (t * (N : ℝ) ^ 2) = -A by simp only [A]; ring,
            show -2 * Real.pi ^ 2 * t * ∑ i : Fin d, (valMinAbsVec m i : ℝ) ^ 2 = -B by
              simp only [B]; ring]
          exact (abs_exp_neg_sub_exp_neg_le hAB).trans
            ((mul_le_mul hBA hexpA (Real.exp_pos _).le
              (by positivity)).trans_eq (by simp only [w]; ring))
      _ = ∑ k ∈ S, w k :=
          (Finset.sum_image (fun _ _ _ _ h ↦ valMinAbsVec_injective h)).symm
      _ ≤ ∑' k : Fin d → ℤ, w k :=
          (hsum4.mul_left _).sum_le_tsum S fun _ _ ↦ by positivity
      _ = (2 * Real.pi ^ 4 * b / 3 * S4) / (N : ℝ) ^ 2 := by
          simp only [w, tsum_mul_left, S4]; ring
  have htail : ‖∑' k : Sc, F k.val‖ ≤
      (4 / (Real.pi ^ 2 * a) * SG) / (N : ℝ) ^ 2 := by
    let g_tail : (Fin d → ℤ) → ℝ := fun k ↦
      (4 / (Real.pi ^ 2 * a * (N : ℝ) ^ 2)) *
        Real.exp (-(Real.pi ^ 2 * a) * ∑ i : Fin d, (k i : ℝ) ^ 2)
    have hgt_sum : Summable g_tail := hsumG.mul_left _
    have hdom : Summable fun k : Sc ↦ g_tail k.val :=
      hgt_sum.comp_injective Subtype.val_injective
    have hterm : ∀ k : Sc, ‖F k.val‖ ≤ g_tail k.val := fun ⟨k, hk_compl⟩ ↦ by
      have hk : k ∉ S := Finset.mem_coe.not.mp hk_compl
      obtain ⟨i₀, hi₀⟩ := exists_coord_ge_half_of_not_mem_image hk
      have hsq_ge : (N : ℝ) ^ 2 / 4 ≤ ∑ i : Fin d, (k i : ℝ) ^ 2 := by
        have hi_sq : (N : ℝ) ^ 2 / 4 ≤ (k i₀ : ℝ) ^ 2 := by
          have h1 : ((N : ℝ) / 2) ^ 2 ≤ |(k i₀ : ℝ)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hi₀ 2
          rw [sq_abs] at h1; linarith
        exact hi_sq.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (k i : ℝ))
          (Finset.mem_univ i₀))
      dsimp only [F, g_tail]
      rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      set q : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2
      have hexp_split : Real.exp (-2 * Real.pi ^ 2 * t * q) ≤
          Real.exp (-(Real.pi ^ 2 * a * (N : ℝ) ^ 2 / 4)) *
            Real.exp (-(Real.pi ^ 2 * a) * q) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h1 : Real.pi ^ 2 * a * q ≤ Real.pi ^ 2 * t * q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht.1 (sq_pos_of_pos Real.pi_pos).le) hq0
        have h2 : Real.pi ^ 2 * a * (N : ℝ) ^ 2 / 4 ≤ Real.pi ^ 2 * a * q := by
          have : Real.pi ^ 2 * a * (N : ℝ) ^ 2 / 4 = Real.pi ^ 2 * a * ((N : ℝ) ^ 2 / 4) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hsq_ge (by positivity)
        linarith
      have hexp_inv : Real.exp (-(Real.pi ^ 2 * a * (N : ℝ) ^ 2 / 4)) ≤
          4 / (Real.pi ^ 2 * a * (N : ℝ) ^ 2) := by
        set u : ℝ := Real.pi ^ 2 * a * (N : ℝ) ^ 2 / 4
        have hu : 0 < u := by positivity
        rw [Real.exp_neg, inv_eq_one_div,
          show 4 / (Real.pi ^ 2 * a * (N : ℝ) ^ 2) = 1 / u by simp only [u]; field_simp]
        exact one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])
      exact hexp_split.trans (mul_le_mul_of_nonneg_right hexp_inv (Real.exp_pos _).le)
    have hcompl_le : ∑' k : Sc, g_tail k.val ≤ ∑' k : Fin d → ℤ, g_tail k := by
      have hsp := hgt_sum.sum_add_tsum_compl (s := S)
      have hnn : 0 ≤ ∑ k ∈ S, g_tail k := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    calc ‖∑' k : Sc, F k.val‖
        ≤ ∑' k : Sc, g_tail k.val := tsum_of_norm_bounded hdom.hasSum hterm
      _ ≤ ∑' k : Fin d → ℤ, g_tail k := hcompl_le
      _ = (4 / (Real.pi ^ 2 * a) * SG) / (N : ℝ) ^ 2 := by
          simp only [g_tail, tsum_mul_left, SG]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hdisc_eq, hcont_split,
    show (∑ m : Fin d → ZMod N,
        ((Real.exp (-torusEigenvalue d N m * (t * (N : ℝ) ^ 2)) : ℝ) : ℂ) * ZMod.piAddChar N m x) -
      ((∑ m : Fin d → ZMod N, F (valMinAbsVec m)) + ∑' k : Sc, F k.val) =
      (∑ m : Fin d → ZMod N,
        (((Real.exp (-torusEigenvalue d N m * (t * (N : ℝ) ^ 2)) : ℝ) : ℂ) * ZMod.piAddChar N m x -
          F (valMinAbsVec m))) - ∑' k : Sc, F k.val by
      rw [Finset.sum_sub_distrib, sub_add_eq_sub_sub]]
  refine (norm_sub_le _ _).trans ((add_le_add hbox htail).trans ?_)
  simp only [C]; rw [add_div, add_div]; linarith [div_pos one_pos hN2_pos]

/-- First-order `O(1 / N)` supremum corollary of `exists_local_clt_torusHeatKernel_sup_le`. -/
theorem exists_local_clt_torusHeatKernel_sup_le_div_natCast (d : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ x : Fin d → ZMod N,
        |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
          UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x)| ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_local_clt_torusHeatKernel_sup_le d ha hab
  refine ⟨C, hC, fun {N} _ hN {t} ht x ↦ (hbd hN ht x).trans ?_⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  exact div_le_div_of_nonneg_left hC.le (by positivity) (by nlinarith)

/-- Discrete $L^p(\pi)$ local limit corollary: uniformly for `t ∈ Set.Icc a b` (`0 < a ≤ b`),
`p ∈ Set.Icc 1 2`, and `3 ≤ N`, the discrete $L^p(\pi)$ norm of the rescaled heat-kernel
difference is `O(1 / N)`. -/
theorem exists_local_clt_torusHeatKernel_rpow_le (d : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {p : ℝ}, p ∈ Set.Icc 1 2 →
        (∑ x : Fin d → ZMod N,
          torusUniform d N x *
            |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
              UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x)| ^ p) ^ (1 / p) ≤
          C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_local_clt_torusHeatKernel_sup_le_div_natCast d ha hab
  refine ⟨C, hC, fun {N} _ hN {t} ht {p} hp ↦ ?_⟩
  have hCN : 0 ≤ C / (N : ℝ) := by positivity
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp.1
  have hsum : ∑ x : Fin d → ZMod N,
      torusUniform d N x *
        |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
          UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x)| ^ p ≤ (C / (N : ℝ)) ^ p := by
    calc ∑ x : Fin d → ZMod N,
          torusUniform d N x *
            |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
              UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x)| ^ p
        ≤ ∑ x : Fin d → ZMod N, torusUniform d N x * (C / (N : ℝ)) ^ p :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (hbd hN ht x) hp_pos.le) (torusUniform_pos x).le
      _ = (C / (N : ℝ)) ^ p := by rw [← Finset.sum_mul, (isProbDist_torusUniform d N).2, one_mul]
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le
      (Real.rpow_nonneg (abs_nonneg _) _)) hsum (by positivity)).trans_eq
    (by rw [← Real.rpow_mul hCN, mul_one_div_cancel hp_pos.ne', Real.rpow_one])

end LocalCLT

/-! ### 3. Grid-Cube Partition, Lipschitz Riemann Quadrature, and $L^p$ Continuum Comparison -/

section RiemannQuadrature

/-- Fundamental half-open grid cube `[0, 1 / N)^d` inside `UnitAddTorus (Fin d)` cut out by
canonical `[0, 1)` coordinate representatives `AddCircle.equivIco 1 0`. -/
def torusGridCube (d N : ℕ) : Set (UnitAddTorus (Fin d)) :=
  {u | ∀ i : Fin d, (AddCircle.equivIco 1 0 (u i) : ℝ) ∈ Set.Ico 0 (1 / (N : ℝ))}

/-- Set-level definitional expansion of `ProbabilityTheory.torusGridCube`. -/
theorem torusGridCube_def (d N : ℕ) :
    torusGridCube d N =
      {u | ∀ i : Fin d, (AddCircle.equivIco 1 0 (u i) : ℝ) ∈ Set.Ico 0 (1 / (N : ℝ))} := by rfl

/-- Membership characterization for `ProbabilityTheory.torusGridCube`. -/
@[simp, grind =]
theorem mem_torusGridCube {d N : ℕ} {u : UnitAddTorus (Fin d)} :
    u ∈ torusGridCube d N ↔
      ∀ i : Fin d, (AddCircle.equivIco 1 0 (u i) : ℝ) ∈ Set.Ico 0 (1 / (N : ℝ)) := Iff.rfl

/-- Measurability of `ProbabilityTheory.torusGridCube d N`. -/
theorem measurableSet_torusGridCube (d N : ℕ) : MeasurableSet (torusGridCube d N) := by
  have heq : torusGridCube d N =
      ⋂ i : Fin d, (fun u : UnitAddTorus (Fin d) ↦ (AddCircle.equivIco 1 0 (u i) : ℝ)) ⁻¹'
        Set.Ico 0 (1 / (N : ℝ)) := by ext u; simp [torusGridCube_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
    (measurable_subtypeVal.comp
      ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply i)))

private def shiftedGridCube {d N : ℕ} (x : Fin d → ZMod N) : Set (UnitAddTorus (Fin d)) :=
  (fun z ↦ -torusEmbed x + z) ⁻¹' torusGridCube d N

private lemma measurableSet_shiftedGridCube {d N : ℕ} (x : Fin d → ZMod N) :
    MeasurableSet (shiftedGridCube x) :=
  (measurableSet_torusGridCube d N).preimage (Homeomorph.addLeft (-torusEmbed x)).measurable

private lemma mem_shiftedGridCube_iff {d N : ℕ} [NeZero N] (x : Fin d → ZMod N)
    (z : UnitAddTorus (Fin d)) :
    z ∈ shiftedGridCube x ↔
      ∀ i : Fin d, (AddCircle.equivIco 1 0 (z i) : ℝ) ∈
        Set.Ico (((x i).val : ℝ) / (N : ℝ)) ((((x i).val : ℝ) + 1) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  constructor
  · intro hz i
    have hy := hz i
    set y : UnitAddTorus (Fin d) := -torusEmbed x + z
    set r : ℝ := (AddCircle.equivIco 1 0 (y i) : ℝ)
    have hzi : z i = ((((x i).val : ℝ) / (N : ℝ) + r : ℝ) : UnitAddCircle) := by
      have hadd : z = torusEmbed x + y := by simp [y]
      rw [hadd, Pi.add_apply, torusEmbed_apply, QuotientAddGroup.mk_add,
        AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := y i)]
    have hmem_unit : ((x i).val : ℝ) / (N : ℝ) + r ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      have h0 : 0 ≤ r := hy.1
      have hlt : ((x i).val : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt (x i))
      refine ⟨by positivity, ?_⟩
      rw [zero_add]
      calc ((x i).val : ℝ) / (N : ℝ) + r
          < ((x i).val : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by linarith [hy.2]
        _ = (((x i).val : ℝ) + 1) / (N : ℝ) := by ring
        _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hlt hN.le
        _ = 1 := div_self hN.ne'
    rw [hzi, AddCircle.equivIco_coe_of_mem hmem_unit]
    exact ⟨by linarith [hy.1], by rw [add_div]; linarith [hy.2]⟩
  · intro hz
    rw [shiftedGridCube, Set.mem_preimage, mem_torusGridCube]
    intro i
    set s : ℝ := (AddCircle.equivIco 1 0 (z i) : ℝ) - ((x i).val : ℝ) / (N : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr (hz i).1
    have hs1 : s < 1 / (N : ℝ) := by have hlt := (hz i).2; rw [add_div] at hlt; linarith
    have hs_unit : s ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
      exact ⟨hs0, by linarith [div_le_one_of_le₀ hN1 hN.le]⟩
    have hyi : (-torusEmbed x + z) i = (s : UnitAddCircle) := by
      rw [Pi.add_apply, Pi.neg_apply, torusEmbed_apply]
      have hzr : z i = (((((x i).val : ℝ) / (N : ℝ) + s : ℝ)) : UnitAddCircle) := by
        have hsum : ((x i).val : ℝ) / (N : ℝ) + s = (AddCircle.equivIco 1 0 (z i) : ℝ) := by
          simp [s]
        rw [hsum, AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := z i)]
      rw [hzr, QuotientAddGroup.mk_add, neg_add_cancel_left]
    rw [hyi, AddCircle.equivIco_coe_of_mem hs_unit]
    exact ⟨hs0, hs1⟩

private lemma pairwise_disjoint_shiftedGridCube {d N : ℕ} [NeZero N] :
    Pairwise (Disjoint on (shiftedGridCube (d := d) (N := N))) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  intro x₁ x₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂; apply hne; ext i
  have h₁ := (mem_shiftedGridCube_iff x₁ z).mp hz₁ i
  have h₂ := (mem_shiftedGridCube_iff x₂ z).mp hz₂ i
  have hn₁ : (x₁ i).val < (x₂ i).val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hN).mp (lt_of_le_of_lt h₁.1 h₂.2)
  have hn₂ : (x₂ i).val < (x₁ i).val + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hN).mp (lt_of_le_of_lt h₂.1 h₁.2)
  exact ZMod.val_injective N (by omega)

private lemma iUnion_shiftedGridCube {d N : ℕ} [NeZero N] :
    ⋃ x : Fin d → ZMod N, shiftedGridCube x = Set.univ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let k : Fin d → ℕ := fun i ↦ ⌊(N : ℝ) * (AddCircle.equivIco 1 0 (z i) : ℝ)⌋₊
  refine ⟨fun i ↦ (k i : ZMod N), (mem_shiftedGridCube_iff _ z).mpr fun i ↦ ?_⟩
  have hr := (AddCircle.equivIco 1 0 (z i)).property
  have hNr0 : 0 ≤ (N : ℝ) * (AddCircle.equivIco 1 0 (z i) : ℝ) := mul_nonneg hN.le hr.1
  have hk_lt : k i < N := (Nat.floor_lt hNr0).mpr (by nlinarith [hr.2])
  rw [ZMod.val_natCast_of_lt hk_lt, Set.mem_Ico, div_le_iff₀ hN, lt_div_iff₀ hN]
  exact ⟨by simpa [mul_comm] using Nat.floor_le hNr0,
    by simpa [mul_comm] using Nat.lt_floor_add_one ((N : ℝ) * (AddCircle.equivIco 1 0 (z i) : ℝ))⟩

private lemma setIntegral_torusGridCube_add {d N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin d) → E) (x : Fin d → ZMod N) :
    ∫ y in torusGridCube d N, f (torusEmbed x + y) = ∫ z in shiftedGridCube x, f z := by
  have hpre : (fun y ↦ torusEmbed x + y) ⁻¹' shiftedGridCube x = torusGridCube d N := by
    ext y; simp [shiftedGridCube]
  rw [← hpre]
  exact (measurePreserving_add_left volume (torusEmbed x)).setIntegral_preimage_emb
    (Homeomorph.addLeft (torusEmbed x)).measurableEmbedding f (shiftedGridCube x)

/-- **Grid-cube integral decomposition on `UnitAddTorus (Fin d)`**: for every `[NeZero N]` and
Bochner-integrable `f : UnitAddTorus (Fin d) → E`, the torus integral decomposes as the sum over
`x : Fin d → ZMod N` of the integrals of `y ↦ f (torusEmbed x + y)` over `torusGridCube d N`. -/
theorem integral_eq_sum_setIntegral_torusGridCube {d N : ℕ} [NeZero N]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddTorus (Fin d) → E}
    (hf : Integrable f (volume : Measure (UnitAddTorus (Fin d)))) :
    ∫ u : UnitAddTorus (Fin d), f u =
      ∑ x : Fin d → ZMod N, ∫ y in torusGridCube d N, f (torusEmbed x + y) := by
  simp_rw [setIntegral_torusGridCube_add]
  have hbi : ⋃ x ∈ (Finset.univ : Finset (Fin d → ZMod N)), shiftedGridCube x = Set.univ := by
    simpa using iUnion_shiftedGridCube (d := d) (N := N)
  rw [← setIntegral_univ, ← hbi,
    integral_biUnion_finset Finset.univ (fun x _ ↦ measurableSet_shiftedGridCube x)
      (pairwise_disjoint_shiftedGridCube.set_pairwise _)
      (fun _ _ ↦ hf.integrableOn)]

/-- For `[NeZero N]`, the Haar probability volume of `torusGridCube d N` equals
`((N : ℝ) ^ d)⁻¹`. -/
theorem volume_real_torusGridCube {d N : ℕ} [NeZero N] :
    (volume : Measure (UnitAddTorus (Fin d))).real (torusGridCube d N) = ((N : ℝ) ^ d)⁻¹ := by
  have h1 := integral_eq_sum_setIntegral_torusGridCube (d := d) (N := N)
    (integrable_const (1 : ℝ))
  simp_rw [setIntegral_const] at h1
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- Identification of the real Haar volume of `torusGridCube d N` with `torusUniform d N x`. -/
theorem volume_real_torusGridCube_eq_torusUniform {d N : ℕ} [NeZero N] (x : Fin d → ZMod N) :
    (volume : Measure (UnitAddTorus (Fin d))).real (torusGridCube d N) = torusUniform d N x := by
  rw [volume_real_torusGridCube, torusUniform_apply]

private lemma norm_repIco_le_of_mem_torusGridCube {d N : ℕ} [NeZero N] {y : UnitAddTorus (Fin d)}
    (hy : y ∈ torusGridCube d N) :
    ‖toLp 2 (fun i : Fin d ↦ (AddCircle.equivIco 1 0 (y i) : ℝ))‖ ≤
      Real.sqrt d / (N : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsq : ‖toLp 2 (fun i : Fin d ↦ (AddCircle.equivIco 1 0 (y i) : ℝ))‖ ^ 2 ≤
      (Real.sqrt d / (N : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(AddCircle.equivIco 1 0 (y i) : ℝ)‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_of_nonneg (hy i).1]; exact pow_le_pow_left₀ (hy i).1 (hy i).2.le 2
      _ = (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
      _ = (Real.sqrt d / (N : ℝ)) ^ 2 := by
          conv_rhs => rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma nonneg_of_lipschitz_coe {d : ℕ} (hd : 0 < d) {f : UnitAddTorus (Fin d) → ℝ}
    {L : ℝ} (hf : ∀ x y : EuclideanSpace ℝ (Fin d),
      |f (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          f (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ L * ‖x - y‖) : 0 ≤ L := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd⟩
  have h := hf e0 0
  rw [sub_zero, he0, mul_one] at h
  exact (abs_nonneg _).trans h

private lemma abs_torusEmbed_sub_add_le_of_lipschitz {d N : ℕ} [NeZero N]
    {f : UnitAddTorus (Fin d) → ℝ} {L : ℝ}
    (hf : ∀ x y : EuclideanSpace ℝ (Fin d),
      |f (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          f (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ L * ‖x - y‖)
    (x : Fin d → ZMod N) {y : UnitAddTorus (Fin d)} (hy : y ∈ torusGridCube d N) :
    |f (torusEmbed x) - f (torusEmbed x + y)| ≤ Real.sqrt d * L / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim (torusEmbed x + y) (torusEmbed x), sub_self, abs_zero]
    rw [Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_div]
  · have hL0 := nonneg_of_lipschitz_coe hd hf
    let vx : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i ↦ ((x i).val : ℝ) / (N : ℝ))
    let vy : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (y i) : ℝ))
    have hvxy : (fun i : Fin d ↦ ((vx + vy).ofLp i : UnitAddCircle)) = torusEmbed x + y := by
      ext i; simp [vx, vy, torusEmbed_apply, QuotientAddGroup.mk_add, AddCircle.coe_equivIco]
    have hdiff := hf vx (vx + vy)
    rw [show (fun i : Fin d ↦ (vx.ofLp i : UnitAddCircle)) = torusEmbed x from rfl, hvxy,
      show vx - (vx + vy) = -vy by abel, norm_neg] at hdiff
    exact hdiff.trans ((mul_le_mul_of_nonneg_left (norm_repIco_le_of_mem_torusGridCube hy) hL0)
      |>.trans_eq (by ring))

/-- **Lipschitz Riemann-sum quadrature error on `UnitAddTorus (Fin d)`**: if the Euclidean lift of
`f : UnitAddTorus (Fin d) → ℝ` has global Lipschitz constant `L`, then the uniform discrete torus
average of `f ∘ torusEmbed` approximates `∫ u, f u` within `Real.sqrt d * L / N`. -/
theorem abs_sum_torusUniform_mul_sub_integral_le {d N : ℕ} [NeZero N]
    {f : UnitAddTorus (Fin d) → ℝ} {L : ℝ}
    (hf : ∀ x y : EuclideanSpace ℝ (Fin d),
      |f (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          f (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ L * ‖x - y‖) :
    |(∑ x : Fin d → ZMod N, torusUniform d N x * f (torusEmbed x)) -
        ∫ u : UnitAddTorus (Fin d), f u| ≤
      Real.sqrt d * L / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : (Finset.univ : Finset (Fin 0 → ZMod N)) = {0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x 0
    rw [huniv, Finset.sum_singleton, torusUniform_apply, pow_zero, inv_one, one_mul,
      show f = fun _ ↦ f (torusEmbed (0 : Fin 0 → ZMod N)) from
        funext fun u ↦ congrArg f (Subsingleton.elim u _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self, abs_zero,
      Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_div]
  · have hL0 := nonneg_of_lipschitz_coe hd hf
    have hf_cont : Continuous f := by
      refine TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.mpr ?_
      have hlip : LipschitzWith (Real.toNNReal L)
          (fun x : EuclideanSpace ℝ (Fin d) ↦ f (fun i ↦ (x.ofLp i : UnitAddCircle))) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.coe_toNNReal L hL0, Real.dist_eq, dist_eq_norm]; exact hf x y
      exact hlip.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
    have hf_int : Integrable f (volume : Measure (UnitAddTorus (Fin d))) :=
      hf_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_eq_sum_setIntegral_torusGridCube (N := N) hf_int]
    have hconst : ∀ x : Fin d → ZMod N,
        torusUniform d N x * f (torusEmbed x) =
          ∫ _y in torusGridCube d N, f (torusEmbed x) := fun x ↦ by
      rw [setIntegral_const, smul_eq_mul, volume_real_torusGridCube_eq_torusUniform x]
    simp_rw [hconst, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, (isProbDist_torusUniform d N).2, one_mul]))
    have hfx_int : IntegrableOn (fun y ↦ f (torusEmbed x + y)) (torusGridCube d N) :=
      (hf_int.comp_add_left (torusEmbed x)).integrableOn
    rw [← integral_sub (integrable_const (f (torusEmbed x))).integrableOn hfx_int]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    have hbd_ae : ∀ᵐ y ∂volume.restrict (torusGridCube d N),
        ‖f (torusEmbed x) - f (torusEmbed x + y)‖ ≤ Real.sqrt d * L / (N : ℝ) :=
      (ae_restrict_mem (measurableSet_torusGridCube d N)).mono fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact abs_torusEmbed_sub_add_le_of_lipschitz hf x hy
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (Real.sqrt d * L / (N : ℝ))).integrableOn hbd_ae).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, volume_real_torusGridCube_eq_torusUniform x]

private def stepExtend {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    (z : UnitAddTorus (Fin d)) : ℝ :=
  ∑ x : Fin d → ZMod N, (shiftedGridCube x).indicator (fun _ ↦ ψ x) z

private lemma measurable_stepExtend {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    Measurable (stepExtend ψ) :=
  Finset.measurable_sum _ fun x _ ↦ measurable_const.indicator (measurableSet_shiftedGridCube x)

private lemma stepExtend_eq_of_mem {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    {x : Fin d → ZMod N} {z : UnitAddTorus (Fin d)} (hz : z ∈ shiftedGridCube x) :
    stepExtend ψ z = ψ x := by
  rw [stepExtend, Finset.sum_eq_single x]
  · exact Set.indicator_of_mem hz _
  · intro x' _ hx'
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_disjoint_shiftedGridCube hx'.symm) hz) _
  · intro hm; exact False.elim (hm (Finset.mem_univ x))

private lemma stepExtend_torusEmbed_add {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    (x : Fin d → ZMod N) {y : UnitAddTorus (Fin d)} (hy : y ∈ torusGridCube d N) :
    stepExtend ψ (torusEmbed x + y) = ψ x :=
  stepExtend_eq_of_mem ψ (by simpa [shiftedGridCube] using hy)

private lemma memLp_stepExtend {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (q : ℝ≥0∞) :
    MemLp (stepExtend ψ) q (volume : Measure (UnitAddTorus (Fin d))) := by
  set B : ℝ := ∑ x : Fin d → ZMod N, |ψ x|
  refine memLp_of_bounded (a := -B) (b := B) (ae_of_all _ fun z ↦ ?_)
    (measurable_stepExtend ψ).aestronglyMeasurable q
  have hmem : z ∈ ⋃ x : Fin d → ZMod N, shiftedGridCube x := by
    rw [iUnion_shiftedGridCube]; trivial
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hmem
  rw [stepExtend_eq_of_mem ψ hx]
  have hle : |ψ x| ≤ B := Finset.single_le_sum (fun y _ ↦ abs_nonneg (ψ y)) (Finset.mem_univ x)
  exact ⟨by linarith [neg_abs_le (ψ x), hle], (le_abs_self (ψ x)).trans hle⟩

private lemma integral_rpow_abs_stepExtend {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫ u : UnitAddTorus (Fin d), |stepExtend ψ u| ^ p =
      ∑ x : Fin d → ZMod N, torusUniform d N x * |ψ x| ^ p := by
  have hmem : MemLp (stepExtend ψ) (ENNReal.ofReal p)
      (volume : Measure (UnitAddTorus (Fin d))) := memLp_stepExtend ψ _
  have hint : Integrable (fun u : UnitAddTorus (Fin d) ↦ |stepExtend ψ u| ^ p)
      (volume : Measure (UnitAddTorus (Fin d))) := by
    have h := hmem.integrable_norm_rpow
      (by positivity : ENNReal.ofReal p ≠ 0) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
      show (fun x ↦ ‖stepExtend ψ x‖ ^ p) = fun u ↦ |stepExtend ψ u| ^ p from
        funext fun u ↦ by rw [Real.norm_eq_abs]] at h
  rw [integral_eq_sum_setIntegral_torusGridCube (N := N) hint]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcongr : EqOn (fun y : UnitAddTorus (Fin d) ↦ |stepExtend ψ (torusEmbed x + y)| ^ p)
      (fun _ ↦ |ψ x| ^ p) (torusGridCube d N) :=
    fun y hy ↦ by dsimp only; rw [stepExtend_torusEmbed_add ψ x hy]
  rw [setIntegral_congr_fun (measurableSet_torusGridCube d N) hcongr, setIntegral_const,
    smul_eq_mul, volume_real_torusGridCube_eq_torusUniform x]

private lemma abs_rpow_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g₁ g₂ : Ω → ℝ} {p M : ℝ} (hp : 1 ≤ p) (hM0 : 0 ≤ M)
    (hg₁ : MemLp g₁ (ENNReal.ofReal p) μ) (hg₂ : MemLp g₂ (ENNReal.ofReal p) μ)
    (hdiff : ∀ ω, |g₁ ω - g₂ ω| ≤ M) :
    |(∫ ω, |g₁ ω| ^ p ∂μ) ^ (1 / p) - (∫ ω, |g₂ ω| ^ p ∂μ) ^ (1 / p)| ≤ M := by
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := by positivity
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mpr hp
  have htoReal : q.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have heq₁ : (∫ ω, |g₁ ω| ^ p ∂μ) ^ (1 / p) = (eLpNorm g₁ q μ).toReal := by
    have h := hg₁.eLpNorm_eq_integral_rpow_norm hq0 hqt
    rw [htoReal, ← one_div] at h; simp only [Real.norm_eq_abs] at h
    rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
  have heq₂ : (∫ ω, |g₂ ω| ^ p ∂μ) ^ (1 / p) = (eLpNorm g₂ q μ).toReal := by
    have h := hg₂.eLpNorm_eq_integral_rpow_norm hq0 hqt
    rw [htoReal, ← one_div] at h; simp only [Real.norm_eq_abs] at h
    rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
  have hsub_le : eLpNorm (g₁ - g₂) q μ ≤ ENNReal.ofReal M := by
    have h := eLpNorm_le_of_ae_bound (p := q) (hg₁.sub hg₂).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by change ‖g₁ ω - g₂ ω‖ ≤ M; rw [Real.norm_eq_abs]; exact hdiff ω)
    simpa [measure_univ] using h
  have hsub_le' : eLpNorm (g₂ - g₁) q μ ≤ ENNReal.ofReal M := by
    have h := eLpNorm_le_of_ae_bound (p := q) (hg₂.sub hg₁).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        change ‖g₂ ω - g₁ ω‖ ≤ M; rw [Real.norm_eq_abs, abs_sub_comm]; exact hdiff ω)
    simpa [measure_univ] using h
  have htri₁ : eLpNorm g₁ q μ ≤ eLpNorm (g₁ - g₂) q μ + eLpNorm g₂ q μ := by
    simpa [sub_add_cancel] using eLpNorm_add_le (f := g₁ - g₂) (g := g₂) (μ := μ) hq1
  have htri₂ : eLpNorm g₂ q μ ≤ eLpNorm (g₂ - g₁) q μ + eLpNorm g₁ q μ := by
    simpa [sub_add_cancel] using eLpNorm_add_le (f := g₂ - g₁) (g := g₁) (μ := μ) hq1
  have hr₁ : (eLpNorm g₁ q μ).toReal ≤ M + (eLpNorm g₂ q μ).toReal := by
    have hle : eLpNorm g₁ q μ ≤ ENNReal.ofReal M + eLpNorm g₂ q μ := htri₁.trans (by gcongr)
    have hfin : ENNReal.ofReal M + eLpNorm g₂ q μ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hg₂.eLpNorm_lt_top.ne⟩
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      (by rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hg₂.eLpNorm_lt_top.ne,
            ENNReal.toReal_ofReal hM0])
  have hr₂ : (eLpNorm g₂ q μ).toReal ≤ M + (eLpNorm g₁ q μ).toReal := by
    have hle : eLpNorm g₂ q μ ≤ ENNReal.ofReal M + eLpNorm g₁ q μ := htri₂.trans (by gcongr)
    have hfin : ENNReal.ofReal M + eLpNorm g₁ q μ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hg₁.eLpNorm_lt_top.ne⟩
    exact (ENNReal.toReal_mono hfin hle).trans_eq
      (by rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hg₁.eLpNorm_lt_top.ne,
            ENNReal.toReal_ofReal hM0])
  rw [heq₁, heq₂, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma exists_lipschitz_torusHeatKernel_of_ge (d : ℕ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ L > 0, ∀ {s : ℝ}, s₀ ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
      |UnitAddTorus.torusHeatKernel d s (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          UnitAddTorus.torusHeatKernel d s (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤
        L * ‖x - y‖ := by
  set c : ℝ := 2 * Real.pi ^ 2 * s₀
  have hc : 0 < c := by positivity
  have hsumG := summable_exp_neg_mul_sum_sq (d := d) (c := c) hc
  obtain ⟨M, _, hM⟩ : ∃ M > 0, ∀ u : ℝ, 0 ≤ u → u * Real.exp (-c * u) ≤ M := by
    refine ⟨1 / c, by positivity, fun u _ ↦ ?_⟩
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (c * u)
    have h2 : u ≤ 1 / c * (c * u + 1) := by
      have : 1 / c * (c * u) = u := by field_simp [hc.ne']
      linarith [div_pos one_pos hc]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  set w : (Fin d → ℤ) → ℝ := fun k ↦
    2 * Real.pi * ((d : ℝ) + M) * Real.exp (-c * ∑ i : Fin d, (k i : ℝ) ^ 2)
  have hw_sum : Summable w := hsumG.mul_left _
  set L : ℝ := 1 + ∑' k : Fin d → ℤ, w k
  have hL_pos : 0 < L := by
    have hw_nonneg : 0 ≤ ∑' k : Fin d → ℤ, w k := tsum_nonneg fun _ ↦ by positivity
    linarith
  refine ⟨L, hL_pos, fun {s} hs x y ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      HasSum (fun k : Fin d → ℤ ↦
        Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * z.ofLp i))
        (UnitAddTorus.torusHeatKernel d s (fun i ↦ (z.ofLp i : UnitAddCircle))) := by
    have hC := ((UnitAddTorus.hasSum_torusHeatKernel_mFourier (n := d) hs_pos).map
      (ContinuousMap.evalCLM ℂ (fun i ↦ (z.ofLp i : UnitAddCircle)))
      (ContinuousMap.evalCLM ℂ _).continuous).map Complex.reCLM Complex.reCLM.continuous
    refine hC.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, FunLike.coe_smul, ContinuousMap.evalCLM_apply,
      Pi.smul_apply, smul_eq_mul, TauCeti.UnitAddTorus.mFourier_coe_apply, Complex.reCLM_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin d, (k i : ℂ) * (z.ofLp i : ℂ)) =
        (((2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * z.ofLp i) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have hsub := (hpt x).sub (hpt y)
  have hterm : ∀ k : Fin d → ℤ,
      |Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x.ofLp i) -
        Real.exp (-4 * Real.pi ^ 2 * s * ∑ i : Fin d, (k i : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * y.ofLp i)| ≤
        w k * ‖x - y‖ := fun k ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    set θx : ℝ := 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x.ofLp i
    set θy : ℝ := 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * y.ofLp i
    have hcos_diff : |Real.cos θx - Real.cos θy| ≤ |θx - θy| := by
      rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      have h1 := Real.abs_sin_le_one ((θx + θy) / 2)
      have h2 : |Real.sin ((θx - θy) / 2)| ≤ |(θx - θy) / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at h2
      nlinarith [abs_nonneg (Real.sin ((θx - θy) / 2))]
    have hθ_diff : |θx - θy| ≤ 2 * Real.pi * (∑ i : Fin d, |(k i : ℝ)|) * ‖x - y‖ := by
      have heq : θx - θy = 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (x.ofLp i - y.ofLp i) := by
        simp only [θx, θy, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        mul_assoc (2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    set q : ℝ := ∑ i : Fin d, (k i : ℝ) ^ 2
    have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_abs_le : ∑ i : Fin d, |(k i : ℝ)| ≤ (d : ℝ) + q := by
      calc ∑ i : Fin d, |(k i : ℝ)|
          ≤ ∑ i : Fin d, (1 + (k i : ℝ) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [sq_abs (k i : ℝ), sq_nonneg (|(k i : ℝ)| - 1)]
        _ = (d : ℝ) + q := by simp [Finset.sum_add_distrib, q]
    have hexp_split : Real.exp (-4 * Real.pi ^ 2 * s * q) * (∑ i : Fin d, |(k i : ℝ)|) ≤
        ((d : ℝ) + M) * Real.exp (-c * q) := by
      have hs_le : Real.exp (-4 * Real.pi ^ 2 * s * q) ≤ Real.exp (-2 * c * q) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : 2 * c * q = 4 * Real.pi ^ 2 * s₀ * q := by simp only [c]; ring
        have h2 : 4 * Real.pi ^ 2 * s₀ * q ≤ 4 * Real.pi ^ 2 * s * q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) hq0
        linarith
      calc Real.exp (-4 * Real.pi ^ 2 * s * q) * (∑ i : Fin d, |(k i : ℝ)|)
          ≤ Real.exp (-2 * c * q) * ((d : ℝ) + q) :=
            mul_le_mul hs_le hsum_abs_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Real.exp_pos _).le
        _ = ((d : ℝ) * Real.exp (-c * q) + q * Real.exp (-c * q)) * Real.exp (-c * q) := by
            have he : Real.exp (-2 * c * q) = Real.exp (-c * q) * Real.exp (-c * q) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [he]; ring
        _ ≤ ((d : ℝ) * 1 + M) * Real.exp (-c * q) := by
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ (hM q hq0)) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
              (Nat.cast_nonneg d)
        _ = ((d : ℝ) + M) * Real.exp (-c * q) := by ring
    calc Real.exp (-4 * Real.pi ^ 2 * s * q) * |Real.cos θx - Real.cos θy|
        ≤ Real.exp (-4 * Real.pi ^ 2 * s * q) *
            (2 * Real.pi * (∑ i : Fin d, |(k i : ℝ)|) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hcos_diff.trans hθ_diff) (Real.exp_pos _).le
      _ = 2 * Real.pi * (Real.exp (-4 * Real.pi ^ 2 * s * q) * (∑ i : Fin d, |(k i : ℝ)|)) *
            ‖x - y‖ := by ring
      _ ≤ 2 * Real.pi * (((d : ℝ) + M) * Real.exp (-c * q)) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (norm_nonneg _)
      _ = w k * ‖x - y‖ := by simp only [w, q]; ring
  rw [← Real.norm_eq_abs]
  calc ‖UnitAddTorus.torusHeatKernel d s (fun i ↦ (x.ofLp i : UnitAddCircle)) -
          UnitAddTorus.torusHeatKernel d s (fun i ↦ (y.ofLp i : UnitAddCircle))‖
      ≤ ∑' k : Fin d → ℤ, w k * ‖x - y‖ :=
        hsub.norm_le_of_bounded (hw_sum.mul_right _).hasSum fun k ↦ by
          rw [Real.norm_eq_abs]; exact hterm k
    _ = (∑' k : Fin d → ℤ, w k) * ‖x - y‖ := tsum_mul_right
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right (by simp only [L]; linarith) (norm_nonneg _)

/-- **Uniform $L^p$ Riemann-sum comparison for the periodic heat kernel**: on any compact positive
time interval `[a, b]` (`0 < a ≤ b`) and exponent range `p ∈ [1, 2]`, the discrete torus $L^p(\pi)$
norm of `UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed ·) - 1` approximates the continuum
$L^p$ norm of `UnitAddTorus.torusHeatKernel d (t / 2) - 1` at rate `O(1 / N)`. -/
theorem exists_rpow_torusHeatKernel_sub_one_riemann_le (d : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N] {t : ℝ}, t ∈ Set.Icc a b → ∀ {p : ℝ}, p ∈ Set.Icc 1 2 →
      |(∑ x : Fin d → ZMod N,
          torusUniform d N x *
            |UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) - 1| ^ p) ^ (1 / p) -
        (∫ u : UnitAddTorus (Fin d),
          |UnitAddTorus.torusHeatKernel d (t / 2) u - 1| ^ p) ^ (1 / p)| ≤ C / (N : ℝ) := by
  have _ := hab
  obtain ⟨L, hL, hlip⟩ := exists_lipschitz_torusHeatKernel_of_ge d (s₀ := a / 2) (half_pos ha)
  set C : ℝ := (Real.sqrt d + 1) * L
  refine ⟨C, by positivity, fun {N} _ {t} ht {p} hp ↦ ?_⟩
  have ht2_ge : a / 2 ≤ t / 2 := by linarith [ht.1]
  have ht2_pos : 0 < t / 2 := lt_of_lt_of_le (half_pos ha) ht2_ge
  let ψ : (Fin d → ZMod N) → ℝ :=
    fun x ↦ UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) - 1
  let g : UnitAddTorus (Fin d) → ℝ :=
    fun u ↦ UnitAddTorus.torusHeatKernel d (t / 2) u - 1
  have hg_cont : Continuous g :=
    (UnitAddTorus.continuous_torusHeatKernel ht2_pos).sub continuous_const
  obtain ⟨B, _, hB⟩ : ∃ B ≥ 0, ∀ u, |g u| ≤ B :=
    ⟨‖(⟨g, hg_cont⟩ : C(UnitAddTorus (Fin d), ℝ))‖, norm_nonneg _,
      fun u ↦ (ContinuousMap.mk g hg_cont).norm_coe_le_norm u⟩
  have hg_memLp : MemLp g (ENNReal.ofReal p) (volume : Measure (UnitAddTorus (Fin d))) :=
    memLp_of_bounded (a := -B) (b := B)
      (ae_of_all _ fun u ↦ ⟨by linarith [neg_abs_le (g u), hB u], (le_abs_self (g u)).trans (hB u)⟩)
      hg_cont.aestronglyMeasurable _
  have hstep_diff : ∀ u : UnitAddTorus (Fin d),
      |stepExtend ψ u - g u| ≤ Real.sqrt d * L / (N : ℝ) := fun u ↦ by
    have hmem : u ∈ ⋃ x : Fin d → ZMod N, shiftedGridCube x := by
      rw [iUnion_shiftedGridCube]; trivial
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hmem
    rw [stepExtend_eq_of_mem ψ hx]
    set y : UnitAddTorus (Fin d) := -torusEmbed x + u
    have hu_eq : u = torusEmbed x + y := by simp [y]
    rw [hu_eq]; simp only [ψ, g, sub_sub_sub_cancel_right]
    exact abs_torusEmbed_sub_add_le_of_lipschitz (hlip ht2_ge) x hx
  rw [← integral_rpow_abs_stepExtend ψ hp.1]
  refine (abs_rpow_integral_sub_le hp.1 (by positivity) (memLp_stepExtend ψ _)
    hg_memLp hstep_diff).trans ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact div_le_div_of_nonneg_right (by simp only [C]; nlinarith) hN_pos.le

/-- Discrete $L^p(\pi)$ norm comparison around equilibrium `1` between the rescaled discrete torus
heat kernel and the embedded continuum torus heat kernel at rate `O(1 / N)` (`3 ≤ N`). -/
theorem exists_local_clt_torusHeatKernel_rpow_sub_one_le (d : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {p : ℝ}, p ∈ Set.Icc 1 2 →
        |(∑ x : Fin d → ZMod N,
            torusUniform d N x *
              |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
                1| ^ p) ^ (1 / p) -
          (∑ x : Fin d → ZMod N,
            torusUniform d N x *
              |UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) - 1| ^ p) ^ (1 / p)| ≤
          C / (N : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_local_clt_torusHeatKernel_sup_le_div_natCast d ha hab
  refine ⟨C, hC, fun {N} _ hN {t} ht {p} hp ↦ ?_⟩
  let ψ₁ : (Fin d → ZMod N) → ℝ := fun x ↦
    heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x - 1
  let ψ₂ : (Fin d → ZMod N) → ℝ := fun x ↦
    UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) - 1
  rw [← integral_rpow_abs_stepExtend ψ₁ hp.1, ← integral_rpow_abs_stepExtend ψ₂ hp.1]
  refine abs_rpow_integral_sub_le hp.1 (by positivity) (memLp_stepExtend ψ₁ _)
    (memLp_stepExtend ψ₂ _) fun u ↦ ?_
  have hmem : u ∈ ⋃ x : Fin d → ZMod N, shiftedGridCube x := by
    rw [iUnion_shiftedGridCube]; trivial
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hmem
  rw [stepExtend_eq_of_mem ψ₁ hx, stepExtend_eq_of_mem ψ₂ hx]
  simpa [ψ₁, ψ₂, sub_sub_sub_cancel_right] using hbd hN ht x

/-- **Quantitative discrete-to-continuum $L^p$ distance-to-equilibrium convergence**: uniformly for
`t ∈ Set.Icc a b` (`0 < a ≤ b`), `p ∈ Set.Icc 1 2`, and `3 ≤ N`, the discrete $L^p(\pi)$ distance
to stationarity of the rescaled lazy simple random walk converges to the continuum torus heat-kernel
$L^p$ distance to stationarity at rate `O(1 / N)`. -/
theorem exists_local_clt_torusHeatKernel_sub_one_rpow_integral_le (d : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {t : ℝ}, t ∈ Set.Icc a b →
      ∀ {p : ℝ}, p ∈ Set.Icc 1 2 →
        |(∑ x : Fin d → ZMod N,
            torusUniform d N x *
              |heatKernelMatrix (torusSrwRate d N) (t * (N : ℝ) ^ 2) 0 x / torusUniform d N x -
                1| ^ p) ^ (1 / p) -
          (∫ u : UnitAddTorus (Fin d),
            |UnitAddTorus.torusHeatKernel d (t / 2) u - 1| ^ p) ^ (1 / p)| ≤ C / (N : ℝ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_local_clt_torusHeatKernel_rpow_sub_one_le d ha hab
  obtain ⟨C₂, hC₂, h₂⟩ := exists_rpow_torusHeatKernel_sub_one_riemann_le d ha hab
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun {N} _ hN {t} ht {p} hp ↦ ?_⟩
  rw [add_div]
  exact (abs_sub_le _
    ((∑ x : Fin d → ZMod N,
      torusUniform d N x *
        |UnitAddTorus.torusHeatKernel d (t / 2) (torusEmbed x) - 1| ^ p) ^ (1 / p)) _).trans
    (add_le_add (h₁ hN ht hp) (h₂ ht hp))

end RiemannQuadrature

end ProbabilityTheory
