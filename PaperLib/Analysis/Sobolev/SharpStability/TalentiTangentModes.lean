module

public import PaperLib.Analysis.Sobolev.SharpStability.TalentiD1p0

import PaperLib.Analysis.Sobolev.SharpStability.TalentiVariational
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Linearized Yamabe Tangent Modes in `D^{1,2}_0(ℝⁿ)`

Constructs the canonical `(n + 1)`-dimensional family of tangent modes to the Talenti bubble
manifold around `U_{n,2} = TauCeti.talentiProfile 2` inside
`TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2` for `n ≥ 3`, proves that each
mode satisfies the weak linearized critical Yamabe equation
`⟪Z, v⟫ = (2* - 1) S_{n,2}^{-2} ∫ U_{n,2}^{2* - 2} Z v`, and establishes strict positivity and
pairwise orthogonality in the weighted `L²(U_{n,2}^{2* - 2} dy)` pairing.

## Main declarations

* `Sobolev.sobolevConjugate_two_inv_add_finrank_inv`: `1 / 2* + 1 / n = 1 / 2` in `ℝ≥0∞`.
* `Sobolev.memLp_talentiDilMode_two`, `Sobolev.memLp_talentiTransMode_two`,
  `Sobolev.integrable_talentiProfile_rpow_sub_two_mul`: critical `L^{2*}` membership of the
  tangent modes and weighted `L²(U_{n,2}^{2* - 2})` integrability.
* `Sobolev.talentiDilModeD1p0`, `Sobolev.sobolevEmbeddingL_talentiDilModeD1p0_ae`,
  `Sobolev.coe_talentiDilModeD1p0_ae`, `Sobolev.talentiDilModeD1p0_ne_zero`:
  dilation mode in `D^{1,2}_0(ℝⁿ)` with Sobolev-embedding, gradient, and nonvanishing properties.
* `Sobolev.talentiTransModeD1p0`, `Sobolev.sobolevEmbeddingL_talentiTransModeD1p0_ae`,
  `Sobolev.coe_talentiTransModeD1p0_ae`, `Sobolev.talentiTransModeD1p0_ne_zero`:
  translation modes in `D^{1,2}_0(ℝⁿ)` with Sobolev-embedding, gradient, and nonvanishing.
* `Sobolev.talentiDilModeD1p0_linearized_eq`, `Sobolev.talentiTransModeD1p0_linearized_eq`:
  weak linearized Yamabe identities for the `(n + 1)` tangent modes.
* `Sobolev.integral_talentiProfile_rpow_sub_two_mul_dil_sq_pos`,
  `Sobolev.integral_talentiProfile_rpow_sub_two_mul_trans_sq_pos`,
  `Sobolev.integral_talentiProfile_rpow_sub_two_mul_dil_trans_eq_zero`,
  `Sobolev.integral_talentiProfile_rpow_sub_two_mul_trans_trans_eq_zero`:
  strict positivity and pairwise orthogonality in `L²(U_{n,2}^{2* - 2} dy)`.

## References

* Antonio J. Fernández, María Medina, Angela Pistoia, *Blowing-up solutions to competitive
  critical systems in dimension 3*, arXiv:2411.07951 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Sobolev

/-! ### 1. Exponent plumbing and `ENNReal.ofReal 2 = 2` transfer on `D^{1,2}_0(ℝⁿ)` -/

section ExponentTransfer

/-- The `ℝ≥0∞` Sobolev conjugate exponent identity
`(ENNReal.ofReal (TauCeti.sobolevConjugate n 2))⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ =
2⁻¹` for `n ≥ 3`. -/
theorem sobolevConjugate_two_inv_add_finrank_inv {n : ℕ} (hn : 3 ≤ n) :
    (ENNReal.ofReal (TauCeti.sobolevConjugate n 2))⁻¹ +
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ =
      (2 : ℝ≥0∞)⁻¹ := by
  simpa only [ENNReal.ofReal_ofNat] using
    TauCeti.sobolevConjugate_inv_add_finrank_inv_of_pos (n := n) (p := 2) two_pos
      (by exact_mod_cast (by omega : 2 < n))

private lemma ofReal_two_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num

private lemma two_lt_natCast {n : ℕ} (hn : 3 ≤ n) : (2 : ℝ) < n := by
  exact_mod_cast (by omega : 2 < n)

private lemma two_lt_pstar {n : ℕ} (hn : 3 ≤ n) : 2 < TauCeti.sobolevConjugate n 2 :=
  TauCeti.lt_sobolevConjugate two_pos (two_lt_natCast hn)

private def d1p0Cast {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [IsFiniteMeasureOnCompacts mu] {Omega : Opens E} {p q : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] :
    TauCeti.D1p0 mu Omega p ≃ₗᵢ[ℝ] TauCeti.D1p0 mu Omega q := by
  subst hpq; have : hp = hq := Subsingleton.elim _ _; subst this; exact LinearIsometryEquiv.refl ℝ _

private lemma sobolevEmbeddingL_d1p0Cast {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [mu.IsAddHaarMeasure] {Omega : Opens E} {p q pstar : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)]
    (hexp_p : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (hexp_q : pstar⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = q⁻¹) (u : TauCeti.D1p0 mu Omega p) :
    TauCeti.D1p0.sobolevEmbeddingL hexp_q (d1p0Cast hpq u) =
      TauCeti.D1p0.sobolevEmbeddingL hexp_p u := by
  subst hpq; have : hp = hq := Subsingleton.elim _ _; subst this; rfl

private lemma coe_d1p0Cast_apply {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E}
    [IsFiniteMeasureOnCompacts mu] {Omega : Opens E} {p q : ℝ≥0∞} (hpq : p = q)
    [hp : Fact (1 ≤ p)] [hq : Fact (1 ≤ q)] (u : TauCeti.D1p0 mu Omega p) (y : E) :
    ((d1p0Cast hpq u : Lp E q (mu.restrict Omega)) : E → E) y =
      ((u : Lp E p (mu.restrict Omega)) : E → E) y := by
  subst hpq; have : hp = hq := Subsingleton.elim _ _; subst this; rfl

private lemma ae_vol_of_top {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (h : ∀ᵐ y ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))), P y) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P y :=
  (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hy ↦ hy trivial

private lemma integral_restrict_top {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y, f y ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) =
      ∫ y : EuclideanSpace ℝ (Fin n), f y := by
  rw [Opens.coe_top, Measure.restrict_univ]

private lemma coeFn_sum_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    (∑ i ∈ s, f i : Lp E p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → E) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero E p μ).mono fun x hx ↦ by simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

end ExponentTransfer

/-! ### 2. Smooth formulas, gradients, and `D^{1,2}_0(ℝⁿ)` lifts of the `(n + 1)` tangent modes -/

section TangentModesD1p0

private lemma talentiProfile_two_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.talentiProfile 2 y =
      TauCeti.talentiNormConst n 2 * (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) - 2) / 2) := by
  rw [TauCeti.talentiProfile_def, TauCeti.talentiRaw_def,
    show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]

private lemma talentiRadialDeriv_two_eq {n : ℕ} (r : ℝ) :
    TauCeti.talentiRadialDeriv n 2 r =
      -(TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * r * (1 + r ^ 2) ^ (-(n : ℝ) / 2)) := by
  rw [TauCeti.talentiRadialDeriv_def, show (1 : ℝ) / (2 - 1) = 1 by norm_num,
    show (2 : ℝ) / (2 - 1) = 2 by norm_num, show ((n : ℝ) - 2) / (2 - 1) = (n : ℝ) - 2 by norm_num,
    Real.rpow_one, Real.rpow_two]

private lemma talentiDilMode_two_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.talentiDilMode 2 y =
      (TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) / 2) * (1 - ‖y‖ ^ 2) *
        (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by
  rw [TauCeti.talentiDilMode_def, talentiProfile_two_eq, talentiRadialDeriv_two_eq,
    show -((n : ℝ) - 2) / 2 = 1 + (-(n : ℝ) / 2) by ring, Real.rpow_add (by positivity),
    Real.rpow_one]; ring

private lemma talentiTransMode_two_eq {n : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.talentiTransMode 2 i y =
      TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * y i * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by
  by_cases hy : y = 0
  · subst hy; rw [TauCeti.talentiTransMode_zero one_lt_two]; simp
  · rw [TauCeti.talentiTransMode_def, talentiRadialDeriv_two_eq]
    have hmul : ‖y‖ * (‖y‖⁻¹ * y i) = y i := by
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
    linear_combination
      TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) * hmul

private lemma hasFDerivAt_norm_sq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  refine (((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (real_inner_self_eq_norm_sq z).symm)).congr_fderiv ?_
  ext v; simp [real_inner_comm v y, two_mul]

private lemma contDiff_one_add_norm_sq_rpow {n : ℕ} (α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) ^ α) :=
  contDiff_iff_contDiffAt.mpr fun y ↦
    ((contDiff_const.add (contDiff_id.norm_sq ℝ)).contDiffAt (x := y)).rpow_const_of_ne
      (by positivity)

private lemma hasFDerivAt_one_add_norm_sq_rpow {n : ℕ} (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖z‖ ^ 2) ^ α)
      ((2 * α * (1 + ‖y‖ ^ 2) ^ (α - 1)) • innerSL ℝ y) y := by
  refine ((Real.hasDerivAt_rpow_const (p := α) (x := 1 + ‖y‖ ^ 2) (Or.inl (by positivity))
    ).comp_hasFDerivAt y ((hasFDerivAt_norm_sq y).const_add 1)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma contDiff_talentiDilMode_two {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (TauCeti.talentiDilMode (n := n) 2) := by
  rw [show (TauCeti.talentiDilMode (n := n) 2) = fun y ↦
      (TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) / 2) * (1 - ‖y‖ ^ 2) *
        (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) from funext talentiDilMode_two_eq]
  exact (contDiff_const.mul (contDiff_const.sub (contDiff_id.norm_sq ℝ))).mul
    (contDiff_one_add_norm_sq_rpow (-(n : ℝ) / 2))

private lemma contDiff_talentiTransMode_two {n : ℕ} (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (TauCeti.talentiTransMode (n := n) 2 i) := by
  rw [show (TauCeti.talentiTransMode (n := n) 2 i) = fun y ↦
      TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * EuclideanSpace.proj i y *
        (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) from funext fun y ↦ by rw [talentiTransMode_two_eq]; rfl]
  exact (contDiff_const.mul (EuclideanSpace.proj i).contDiff).mul
    (contDiff_one_add_norm_sq_rpow (-(n : ℝ) / 2))

private lemma gradient_talentiDilMode_two {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    gradient (TauCeti.talentiDilMode 2) y =
      ((TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) / 2) *
        (((n : ℝ) - 2) * ‖y‖ ^ 2 - ((n : ℝ) + 2)) *
        (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) • y := by
  let c : ℝ := TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) / 2
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c * (1 - ‖z‖ ^ 2))
      ((-2 * c) • innerSL ℝ y) y := by
    refine (((hasFDerivAt_norm_sq y).const_sub 1).const_mul c).congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, smul_eq_mul]; ring
  have hprod : HasFDerivAt (TauCeti.talentiDilMode 2) _ y :=
    (h1.mul (hasFDerivAt_one_add_norm_sq_rpow (-(n : ℝ) / 2) y)).congr_of_eventuallyEq
      (Eventually.of_forall talentiDilMode_two_eq)
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hprod.fderiv, real_inner_smul_left]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hpow : (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) =
      (1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) := by
    conv_lhs => rw [show -(n : ℝ) / 2 = 1 + (-(n : ℝ) / 2 - 1) by ring]
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  rw [hpow]; dsimp only [c]; ring

private lemma gradient_talentiTransMode_two {n : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (TauCeti.talentiTransMode 2 i) y =
      (TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) *
          (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2)) • EuclideanSpace.single i 1 -
        (TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * (n : ℝ) * y i *
          (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) • y := by
  let a : ℝ := TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ a * EuclideanSpace.proj i z)
      (a • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).const_mul a
  have hprod : HasFDerivAt (TauCeti.talentiTransMode 2 i) _ y :=
    (h1.mul (hasFDerivAt_one_add_norm_sq_rpow (-(n : ℝ) / 2) y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp only [a]; exact talentiTransMode_two_eq i z)
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, hprod.fderiv, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, conj_trivial, one_mul]
  have hproj (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace.proj i x = x i := rfl
  rw [hproj y, hproj v]; dsimp only [a]; ring

/-- The dilation mode `TauCeti.talentiDilMode 2` lies in `L^{2*}(ℝⁿ)` for `n ≥ 3`. -/
theorem memLp_talentiDilMode_two {n : ℕ} (hn : 3 ≤ n) :
    MemLp (TauCeti.talentiDilMode (n := n) 2)
      (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume := by
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  refine ((TauCeti.memLp_talentiProfile (n := n) one_lt_two hpn).const_mul
    (((n : ℝ) - 2) / 2 + ((n : ℝ) - 2) / (2 - 1))).mono'
    contDiff_talentiDilMode_two.continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]; exact TauCeti.abs_talentiDilMode_le_mul_talentiProfile one_lt_two hpn y

/-- Each coordinate translation mode `TauCeti.talentiTransMode 2 i` lies in `L^{2*}(ℝⁿ)`
for `n ≥ 3`. -/
theorem memLp_talentiTransMode_two {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    MemLp (TauCeti.talentiTransMode (n := n) 2 i)
      (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume := by
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  refine ((TauCeti.memLp_talentiProfile (n := n) one_lt_two hpn).const_mul
    (((n : ℝ) - 2) / (2 - 1))).mono'
    (contDiff_talentiTransMode_two i).continuous.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact TauCeti.abs_talentiTransMode_le_mul_talentiProfile one_lt_two hpn i y

private lemma memLp_one_add_norm_sq_neg_half_dim {n : ℕ} (hn : 3 ≤ n) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2)) 2 volume := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (memLp_two_iff_integrable_sq
    (contDiff_one_add_norm_sq_rpow (-(n : ℝ) / 2)).continuous.aestronglyMeasurable).mpr ?_
  refine (TauCeti.integrable_norm_rpow_mul_one_add_rpow_neg (n := n) (θ := 0) (q := 2)
    (τ := (n : ℝ)) (by omega) two_pos (by linarith) (by linarith)).congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Real.rpow_zero, one_mul, Real.rpow_two ‖y‖, ← Real.rpow_natCast ((1 + ‖y‖ ^ 2) ^ _) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)]
  congr 1; push_cast; ring

private lemma exists_d1p0_two_of_contDiff_decay {n : ℕ} (hn : 3 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_mem : MemLp f (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume)
    (hgrad_mem : MemLp (gradient f) 2 volume) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_mem : MemLp g 2 volume) (hcut_dom : ∀ y, 1 ≤ ‖y‖ → ‖y‖⁻¹ * |f y| ≤ g y) :
    ∃ u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
      (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f ∧
      ((u : Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] gradient f := by
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (TauCeti.sobolevConjugate n 2)
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) :=
    ⟨TauCeti.one_le_ofReal_sobolevConjugate one_lt_two (two_lt_natCast hn)⟩
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχd : Continuous (fun z : E ↦ ‖z‖ * ‖fderiv ℝ χ z‖) :=
    continuous_norm.mul ((χ.contDiff : ContDiff ℝ (⊤ : ℕ∞) χ).continuous_fderiv (by simp)).norm
  obtain ⟨Cχ, hCχ⟩ :=
    hχd.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ).norm.mul_left
  have hCχ0 : 0 ≤ Cχ := by simpa using hCχ 0
  let ψ : ℕ → E → ℝ := fun k y ↦ χ (((k : ℝ) + 1)⁻¹ • y)
  have hψ_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := χ.contDiff.comp (contDiff_const_smul _)
  let phi : ℕ → 𝓓((⊤ : Opens E), ℝ) := fun k ↦
    ⟨fun y ↦ ψ k y * f y, (hψ_smooth k).mul hf_smooth,
      (χ.hasCompactSupport.comp_smul (by positivity : ((k : ℝ) + 1)⁻¹ ≠ 0)).mul_right,
      subset_univ _⟩
  have hψ_one_ball (k : ℕ) {z : E} (hz : ‖z‖ ≤ (k : ℝ) + 1) : ψ k z = 1 :=
    χ.one_of_mem_closedBall (by
      have hr : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, mul_one]; exact hz)
  have hphi_eq_ev (y : E) : ∀ᶠ k : ℕ in atTop, (phi k : E → ℝ) =ᶠ[𝓝 y] f := by
    obtain ⟨K, hK⟩ := exists_nat_gt ‖y‖
    filter_upwards [eventually_ge_atTop K] with k hk
    have hyk : ‖y‖ < (k : ℝ) + 1 :=
      lt_trans hK (lt_of_le_of_lt (Nat.cast_le.mpr hk) (by linarith))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyk)] with z hz
    change ψ k z * f z = f z; rw [hψ_one_ball k (mem_ball_zero_iff.mp hz).le, one_mul]
  have hval_lim : Tendsto (fun k ↦ eLpNorm ((phi k : E → ℝ) - f) psE volume) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) ENNReal.ofReal_ne_top
      (Eventually.of_forall fun k ↦ (phi k).contDiff.continuous.aestronglyMeasurable) hf_mem
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ (tendsto_congr'
        ((hphi_eq_ev y).mono fun k hk ↦ hk.eq_of_nhds)).mpr tendsto_const_nhds)
    have hsub : |ψ k y * f y - f y| ≤ |f y| := by
      have habs : |ψ k y - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [χ.nonneg (x := ((k : ℝ) + 1)⁻¹ • y)],
          by linarith [χ.le_one (x := ((k : ℝ) + 1)⁻¹ • y)]⟩
      rw [show ψ k y * f y - f y = (ψ k y - 1) * f y by ring, abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right habs (abs_nonneg (f y))
    change ‖ψ k y * f y - f y‖ₑ ≤ (1 : ℝ≥0) * ‖f y‖ₑ
    simpa only [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs] using
      ENNReal.ofReal_le_ofReal hsub
  let dom : E → ℝ := fun y ↦ 2 * ‖gradient f y‖ + Cχ * |g y|
  have hgrad_lim : Tendsto (fun k ↦ eLpNorm (gradient (phi k : E → ℝ) - gradient f) 2 volume)
      atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (by norm_num)
      (Eventually.of_forall fun k ↦ ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((phi k).contDiff.continuous_fderiv (by simp))).aestronglyMeasurable)
      ((hgrad_mem.norm.const_mul 2).add (hg_mem.abs.const_mul Cχ))
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦
        (tendsto_congr' ((hphi_eq_ev y).mono fun k hk ↦ hk.gradient_eq)).mpr tendsto_const_nhds)
    rw [ENNReal.coe_one, one_mul, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg (by dsimp [dom]; positivity)]
    let r : ℝ := (k : ℝ) + 1
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hd_prod : fderiv ℝ (phi k : E → ℝ) y = ψ k y • fderiv ℝ f y + f y • fderiv ℝ (ψ k) y :=
      fderiv_mul ((hψ_smooth k).differentiable (by simp) y) (hf_smooth.differentiable (by simp) y)
    have hψ_bd : ‖fderiv ℝ (ψ k) y‖ * |f y| ≤ Cχ * |g y| := by
      by_cases hyr : r ≤ ‖y‖
      · have hy1 : 1 ≤ ‖y‖ := hr1.trans hyr
        have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
        have hcomp : fderiv ℝ (ψ k) y = r⁻¹ • fderiv ℝ χ (r⁻¹ • y) := by
          change fderiv ℝ (fun z ↦ χ (r⁻¹ • z)) y = _; rw [fderiv_comp_smul]
        have hs : ‖fderiv ℝ (ψ k) y‖ * ‖y‖ ≤ Cχ := by
          rw [hcomp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
          have h := (Real.le_norm_self _).trans (hCχ (r⁻¹ • y))
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)] at h; linarith
        rw [show ‖fderiv ℝ (ψ k) y‖ * |f y| = (‖fderiv ℝ (ψ k) y‖ * ‖y‖) * (‖y‖⁻¹ * |f y|) by
          field_simp [hy0.ne']]
        exact mul_le_mul hs ((hcut_dom y hy1).trans (le_abs_self _)) (by positivity) hCχ0
      · have hev : ψ k =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
          Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_of_not_ge hyr)))
            fun z hz ↦ hψ_one_ball k (mem_ball_zero_iff.mp hz).le
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero, zero_mul]; positivity
    rw [← (InnerProductSpace.toDual ℝ E).norm_map, map_sub, toDual_gradient, toDual_gradient,
      hd_prod]
    have hψ_abs : |ψ k y| ≤ 1 := abs_le.mpr ⟨by linarith [χ.nonneg (x := r⁻¹ • y)], χ.le_one⟩
    have hng : ‖fderiv ℝ f y‖ = ‖gradient f y‖ := by
      rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
    calc ‖ψ k y • fderiv ℝ f y + f y • fderiv ℝ (ψ k) y - fderiv ℝ f y‖
        ≤ ‖ψ k y • fderiv ℝ f y‖ + ‖f y • fderiv ℝ (ψ k) y‖ + ‖fderiv ℝ f y‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ dom y := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |f y|, hng]
          dsimp only [dom]
          nlinarith [mul_le_mul_of_nonneg_right hψ_abs (norm_nonneg (gradient f y))]
  have hres : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume :=
    Measure.restrict_univ
  obtain ⟨u, hu_val, hu_grad⟩ := TauCeti.D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto
    (mu := volume) (Omega := ⊤) (p := (2 : ℝ≥0∞)) (pstar := psE) ENNReal.ofReal_ne_top
    (sobolevConjugate_two_inv_add_finrank_inv hn) (hf_mem.mono_measure Measure.restrict_le_self)
    (hgrad_mem.mono_measure Measure.restrict_le_self) phi (hval_lim.congr fun _ ↦ by rw [hres])
    (hgrad_lim.congr fun _ ↦ by rw [hres])
  exact ⟨u, ae_vol_of_top hu_val, ae_vol_of_top hu_grad⟩

private lemma exists_talentiDilModeD1p0 {n : ℕ} (hn : 3 ≤ n) :
    ∃ u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
      (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] TauCeti.talentiDilMode 2 ∧
      ((u : Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        gradient (TauCeti.talentiDilMode 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  have hκ : 0 < TauCeti.talentiNormConst n 2 := TauCeti.talentiNormConst_pos one_lt_two hpn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr hpn
  have hgradV_mem : MemLp (gradient (TauCeti.talentiProfile (n := n) 2)) 2 volume := by
    simpa only [ENNReal.ofReal_ofNat] using TauCeti.memLp_gradient_talentiProfile one_lt_two hpn
  have hgradV_eq (y : E) : ‖gradient (TauCeti.talentiProfile 2) y‖ =
      TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by
    rw [TauCeti.norm_gradient_talentiProfile one_lt_two hpn y,
      TauCeti.abs_talentiRadialDeriv_eq one_lt_two hpn (norm_nonneg y),
      show (1 : ℝ) / (2 - 1) = 1 by norm_num, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
      show ((n : ℝ) - 2) / (2 - 1) = (n : ℝ) - 2 by norm_num, Real.rpow_one, Real.rpow_two]
  have hgrad_mem : MemLp (gradient (TauCeti.talentiDilMode (n := n) 2)) 2 volume := by
    refine (hgradV_mem.norm.const_mul (((n : ℝ) + 2) / 2)).mono'
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (contDiff_talentiDilMode_two.continuous_fderiv (by simp))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hbase : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hpoly : |((n : ℝ) - 2) * ‖y‖ ^ 2 - ((n : ℝ) + 2)| ≤ ((n : ℝ) + 2) * (1 + ‖y‖ ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖y‖]
    have hpow : (1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) =
        (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hbase.le (by linarith)]; congr 1; ring
    rw [gradient_talentiDilMode_two y, norm_smul, Real.norm_eq_abs, hgradV_eq y, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) / 2),
      abs_of_nonneg (Real.rpow_nonneg hbase.le _)]
    calc _ ≤ TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) / 2 * (((n : ℝ) + 2) * (1 + ‖y‖ ^ 2)) *
            (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) * ‖y‖ := by gcongr
      _ = ((n : ℝ) + 2) / 2 * (TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) * ‖y‖ *
            ((1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1))) := by ring
      _ = _ := by rw [hpow]
  let M_dil : ℝ := ((n : ℝ) - 2) / 2 + ((n : ℝ) - 2) / (2 - 1)
  refine exists_d1p0_two_of_contDiff_decay hn contDiff_talentiDilMode_two
    (memLp_talentiDilMode_two hn) hgrad_mem
    (hgradV_mem.norm.const_mul (M_dil * (2 / ((n : ℝ) - 2)))) fun y hy1 ↦ ?_
  have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
  have h1y : 1 + ‖y‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by nlinarith
  have hV_le : ‖y‖⁻¹ * TauCeti.talentiProfile 2 y ≤
      (2 / ((n : ℝ) - 2)) * ‖gradient (TauCeti.talentiProfile 2) y‖ := by
    rw [talentiProfile_two_eq, hgradV_eq y,
      show -((n : ℝ) - 2) / 2 = 1 + (-(n : ℝ) / 2) by ring, Real.rpow_add (by positivity),
      Real.rpow_one]
    calc _ ≤ ‖y‖⁻¹ * (TauCeti.talentiNormConst n 2 *
            ((2 * ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2))) := by gcongr
      _ = _ := by field_simp [hy0.ne', hn2.ne']
  calc ‖y‖⁻¹ * |TauCeti.talentiDilMode 2 y|
      ≤ ‖y‖⁻¹ * (M_dil * TauCeti.talentiProfile 2 y) := mul_le_mul_of_nonneg_left
          (TauCeti.abs_talentiDilMode_le_mul_talentiProfile one_lt_two hpn y) (by positivity)
    _ = M_dil * (‖y‖⁻¹ * TauCeti.talentiProfile 2 y) := by ring
    _ ≤ M_dil * ((2 / ((n : ℝ) - 2)) * ‖gradient (TauCeti.talentiProfile 2) y‖) :=
        mul_le_mul_of_nonneg_left hV_le (by positivity)
    _ = _ := by ring

/-- **Canonical dilation tangent mode in `D^{1,2}_0(ℝⁿ)`** (`n ≥ 3`), representing
`TauCeti.talentiDilMode 2` under `TauCeti.D1p0.sobolevEmbeddingL`. -/
def talentiDilModeD1p0 (n : ℕ) (hn : 3 ≤ n) :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 :=
  (exists_talentiDilModeD1p0 hn).choose

/-- The Sobolev embedding of `talentiDilModeD1p0 n hn` equals `TauCeti.talentiDilMode 2` a.e. -/
theorem sobolevEmbeddingL_talentiDilModeD1p0_ae (n : ℕ) (hn : 3 ≤ n) :
    (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn)
        (talentiDilModeD1p0 n hn) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      TauCeti.talentiDilMode 2 :=
  (exists_talentiDilModeD1p0 hn).choose_spec.1

/-- The recorded gradient of `talentiDilModeD1p0 n hn` equals
`gradient (TauCeti.talentiDilMode 2)` a.e. -/
theorem coe_talentiDilModeD1p0_ae (n : ℕ) (hn : 3 ≤ n) :
    ((talentiDilModeD1p0 n hn :
      Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      gradient (TauCeti.talentiDilMode 2) :=
  (exists_talentiDilModeD1p0 hn).choose_spec.2

private lemma exists_talentiTransModeD1p0 {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2,
      (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) u :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] TauCeti.talentiTransMode 2 i ∧
      ((u : Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
        gradient (TauCeti.talentiTransMode 2 i) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  have hκ : 0 < TauCeti.talentiNormConst n 2 := TauCeti.talentiNormConst_pos one_lt_two hpn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr hpn
  let a : ℝ := TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2)
  have ha : 0 < a := mul_pos hκ hn2
  have hbase_mem := memLp_one_add_norm_sq_neg_half_dim hn
  have hgrad_mem : MemLp (gradient (TauCeti.talentiTransMode (n := n) 2 i)) 2 volume := by
    refine (hbase_mem.const_mul (a * (1 + (n : ℝ)))).mono'
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_talentiTransMode_two i).continuous_fderiv (by simp))).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hbase : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hyi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hpow : ‖y‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) ≤ (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg hbase.le _)).trans_eq
        (by rw [← Real.rpow_one_add' hbase.le (by linarith)]; congr 1; ring)
    have he_norm : ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := by simp [EuclideanSpace.single]
    rw [gradient_talentiTransMode_two i y]
    calc ‖_ - _‖
        ≤ ‖(a * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2)) • EuclideanSpace.single i (1 : ℝ)‖ +
            ‖(a * (n : ℝ) * y i * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) • y‖ := norm_sub_le _ _
      _ = a * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) +
            a * (n : ℝ) * |y i| * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) * ‖y‖ := by
          dsimp only [a]
          simp only [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hκ,
            abs_of_pos hn2, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
            abs_of_nonneg (Real.rpow_nonneg hbase.le _)]
      _ ≤ a * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) + a * (n : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by
          have h1 : a * (n : ℝ) * |y i| * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) * ‖y‖ ≤
              a * (n : ℝ) * (‖y‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) := by
            have : a * (n : ℝ) * |y i| * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) * ‖y‖ ≤
                a * (n : ℝ) * ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) * ‖y‖ := by gcongr
            linarith
          have h2 : a * (n : ℝ) * (‖y‖ ^ 2 * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) ≤
              a * (n : ℝ) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by gcongr
          linarith
      _ = _ := by ring
  refine exists_d1p0_two_of_contDiff_decay hn (contDiff_talentiTransMode_two i)
    (memLp_talentiTransMode_two hn i) hgrad_mem (hbase_mem.const_mul a) fun y hy1 ↦ ?_
  have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy1
  have hyi : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  rw [talentiTransMode_two_eq i y]
  simp only [abs_mul, abs_of_pos hκ, abs_of_pos hn2,
    abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2) _)]
  calc _ ≤ ‖y‖⁻¹ * (a * ‖y‖ * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2)) := by gcongr
    _ = a * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) := by field_simp [hy0.ne']

/-- **Canonical coordinate translation tangent mode in `D^{1,2}_0(ℝⁿ)`** (`n ≥ 3`, `i : Fin n`),
representing `TauCeti.talentiTransMode 2 i` under `TauCeti.D1p0.sobolevEmbeddingL`. -/
def talentiTransModeD1p0 (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 :=
  (exists_talentiTransModeD1p0 hn i).choose

/-- The Sobolev embedding of `talentiTransModeD1p0 n hn i` equals
`TauCeti.talentiTransMode 2 i` a.e. -/
theorem sobolevEmbeddingL_talentiTransModeD1p0_ae (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn)
        (talentiTransModeD1p0 n hn i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      TauCeti.talentiTransMode 2 i :=
  (exists_talentiTransModeD1p0 hn i).choose_spec.1

/-- The recorded gradient of `talentiTransModeD1p0 n hn i` equals
`gradient (TauCeti.talentiTransMode 2 i)` a.e. -/
theorem coe_talentiTransModeD1p0_ae (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    ((talentiTransModeD1p0 n hn i :
      Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      gradient (TauCeti.talentiTransMode 2 i) :=
  (exists_talentiTransModeD1p0 hn i).choose_spec.2

end TangentModesD1p0

/-! ### 3. Weak linearized Yamabe equation for the `(n + 1)` tangent modes -/

section LinearizedEquation

private lemma gradient_talentiBubble_two {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (y₀ y : EuclideanSpace ℝ (Fin n)) :
    gradient (TauCeti.talentiBubble 2 1 lam y₀) y =
      (-(TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2)) * lam ^ (-(n : ℝ) / 2 - 1) *
        (1 + lam ^ (-2 : ℝ) * ‖y - y₀‖ ^ 2) ^ (-(n : ℝ) / 2)) • (y - y₀) := by
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, (TauCeti.hasFDerivAt_talentiBubble one_lt_two 1 lam y₀ y).fderiv]
  simp only [smul_apply, smul_eq_mul, one_mul, TauCeti.fderiv_talentiProfile one_lt_two,
    innerSL_apply_apply, real_inner_smul_left]
  rw [show (2 - (2 : ℝ)) / (2 - 1) = 0 by norm_num, show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show ((n : ℝ) - 2) / (2 - 1) = (n : ℝ) - 2 by norm_num, Real.rpow_zero, mul_one, Real.rpow_two,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), mul_pow, inv_pow,
    ← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam.le,
    show (-((2 : ℕ) : ℝ)) = (-2 : ℝ) by norm_num]
  have hlam_pow : lam ^ (-((n : ℝ) - 2) / 2) * lam⁻¹ * lam⁻¹ = lam ^ (-(n : ℝ) / 2 - 1) := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
  linear_combination -(TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) *
    (1 + lam ^ (-2 : ℝ) * ‖y - y₀‖ ^ 2) ^ (-(n : ℝ) / 2) * ⟪y - y₀, w⟫_ℝ) * hlam_pow

private lemma talentiBubble_eulerLagrange_testFunction {n : ℕ} (hn : 3 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        ⟪gradient (TauCeti.talentiBubble 2 1 lam y₀) y, gradient (phi : _ → ℝ) y⟫_ℝ =
      TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiBubble 2 1 lam y₀ y ^ (TauCeti.sobolevConjugate n 2 - 1) *
            (phi : _ → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  let psi : E → ℝ := fun z ↦ (phi : E → ℝ) (y₀ + lam • z)
  have hpsi_c1 : ContDiff ℝ 1 psi :=
    (phi.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_const.add (contDiff_const_smul lam))
  have hpsi_supp : HasCompactSupport psi := phi.hasCompactSupport.comp_homeomorph
    ((Homeomorph.smulOfNeZero lam hlam.ne').trans (Homeomorph.addLeft y₀))
  have hgrad_psi (z : E) : gradient psi z = lam • gradient (phi : E → ℝ) (y₀ + lam • z) := by
    apply ext_inner_right ℝ; intro w
    have hfd : HasFDerivAt psi
        ((fderiv ℝ (phi : E → ℝ) (y₀ + lam • z)).comp (lam • ContinuousLinearMap.id ℝ E)) z :=
      ((phi.contDiff.differentiable (by simp) _).hasFDerivAt).comp z
        (((hasFDerivAt_id z).const_smul lam).const_add y₀)
    rw [inner_gradient_left, hfd.fderiv, comp_apply, smul_apply, id_apply, map_smul, smul_eq_mul,
      ← inner_gradient_left, real_inner_smul_left]
  have hel := TauCeti.talenti_eulerLagrange_of_contDiff_hasCompactSupport (n := n) (p := 2)
    one_lt_two hpn hpsi_c1 hpsi_supp
  simp_rw [TauCeti.PDE.pLaplaceVec_two] at hel
  have hcov (F : E → ℝ) : ∫ y : E, F y = lam ^ n * ∫ z : E, F (y₀ + lam • z) := by
    have h2 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun y ↦ F (y₀ + y)) lam (hR := hlam.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at h2
    rw [← integral_add_left_eq_self F y₀, h2, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hlam.ne'), one_mul]
  have hlhs : ∫ y : E, ⟪gradient (TauCeti.talentiBubble 2 1 lam y₀) y, gradient (phi : E → ℝ) y⟫_ℝ =
      lam ^ ((n : ℝ) / 2 - 1) *
        ∫ z : E, ⟪gradient (TauCeti.talentiProfile 2) z, gradient psi z⟫_ℝ := by
    rw [hcov, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    have hgb : gradient (TauCeti.talentiBubble 2 1 lam y₀) (y₀ + lam • z) =
        lam ^ (-(n : ℝ) / 2) • gradient (TauCeti.talentiProfile 2) z := by
      rw [gradient_talentiBubble_two hlam, TauCeti.gradient_talentiProfile one_lt_two,
        add_sub_cancel_left, show (2 - (2 : ℝ)) / (2 - 1) = 0 by norm_num,
        show (2 : ℝ) / (2 - 1) = 2 by norm_num,
        show ((n : ℝ) - 2) / (2 - 1) = (n : ℝ) - 2 by norm_num, Real.rpow_zero, mul_one,
        Real.rpow_two, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, ← mul_assoc,
        ← Real.rpow_natCast lam 2, ← Real.rpow_add hlam, show (-2 : ℝ) + (2 : ℕ) = 0 by norm_num,
        Real.rpow_zero, one_mul, smul_smul, smul_smul]; congr 1
      have hpow : lam ^ (-(n : ℝ) / 2 - 1) * lam = lam ^ (-(n : ℝ) / 2) := by
        rw [← Real.rpow_add_one hlam.ne']; congr 1; ring
      linear_combination -(TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2) *
        (1 + ‖z‖ ^ 2) ^ (-(n : ℝ) / 2)) * hpow
    rw [hgb, hgrad_psi z, real_inner_smul_left, real_inner_smul_right]
    have hpow : lam ^ n * lam ^ (-(n : ℝ) / 2) = lam ^ ((n : ℝ) / 2 - 1) * lam := by
      rw [← Real.rpow_natCast lam n, ← Real.rpow_add hlam, ← Real.rpow_add_one hlam.ne']
      congr 1; ring
    linear_combination
      ⟪gradient (TauCeti.talentiProfile 2) z, gradient (phi : E → ℝ) (y₀ + lam • z)⟫_ℝ * hpow
  have hrhs : ∫ y : E, TauCeti.talentiBubble 2 1 lam y₀ y ^ (TauCeti.sobolevConjugate n 2 - 1) *
          (phi : E → ℝ) y =
      lam ^ ((n : ℝ) / 2 - 1) *
        ∫ z : E, TauCeti.talentiProfile 2 z ^ (TauCeti.sobolevConjugate n 2 - 1) * psi z := by
    rw [hcov, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    rw [TauCeti.talentiBubble_def, one_mul, add_sub_cancel_left, inv_smul_smul₀ hlam.ne',
      Real.mul_rpow (Real.rpow_nonneg hlam.le _) (TauCeti.talentiProfile_nonneg one_lt_two hpn z),
      ← Real.rpow_mul hlam.le, show -((n : ℝ) - 2) / 2 * (TauCeti.sobolevConjugate n 2 - 1) =
        -((n : ℝ) + 2) / 2 by
        rw [TauCeti.sobolevConjugate_def]; field_simp [(sub_pos.mpr hpn).ne']; ring]
    have hpow : lam ^ n * lam ^ (-((n : ℝ) + 2) / 2) = lam ^ ((n : ℝ) / 2 - 1) := by
      rw [← Real.rpow_natCast lam n, ← Real.rpow_add hlam]; congr 1; ring
    linear_combination
      (TauCeti.talentiProfile 2 z ^ (TauCeti.sobolevConjugate n 2 - 1) * psi z) * hpow
  rw [hlhs, hrhs, hel]; ring

private lemma hasDerivAt_integral_inner_grad_testFunction {n : ℕ} {s₀ r : ℝ} (hr : 0 < r)
    {G G' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hG_cont : ∀ s ∈ ball s₀ r, Continuous (G s))
    (hG'_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ G' p.1 p.2)
      (closedBall s₀ (r / 2) ×ˢ univ))
    (hderiv : ∀ s ∈ ball s₀ (r / 2), ∀ y, HasDerivAt (fun t ↦ G t y) (G' s y) s)
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    HasDerivAt
      (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin n), ⟪G s y, gradient (phi : _ → ℝ) y⟫_ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n), ⟪G' s₀ y, gradient (phi : _ → ℝ) y⟫_ℝ) s₀ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hgrad_cont : Continuous (gradient (phi : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (phi.contDiff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (gradient (phi : E → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact phi.hasCompactSupport fun y hy ↦ by
      by_contra hnot
      have heq : (phi : E → ℝ) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport (phi : E → ℝ)).isOpen_compl.mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      exact hy (by simp [gradient, heq.fderiv_eq])
  let K : Set E := tsupport (gradient (phi : E → ℝ))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ (r / 2)).prod hgrad_supp).exists_bound_of_continuousOn
    (hG'_cont.mono (Set.prod_mono_right (subset_univ K)))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun y : E ↦ ⟪G s y, gradient (phi : E → ℝ) y⟫_ℝ) volume := by
    filter_upwards [ball_mem_nhds s₀ hr] with s hs
    exact ((hG_cont s hs).inner hgrad_cont).aestronglyMeasurable
  have hF0_int : Integrable (fun y : E ↦ ⟪G s₀ y, gradient (phi : E → ℝ) y⟫_ℝ) volume := by
    refine ((hG_cont s₀ (mem_ball_self hr)).inner hgrad_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hgrad_supp fun y hy ↦ ?_)
    by_contra hnot; exact hy (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hF'0_meas : AEStronglyMeasurable
      (fun y : E ↦ ⟪G' s₀ y, gradient (phi : E → ℝ) y⟫_ℝ) volume :=
    ((continuousOn_univ.mp (hG'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y _ ↦
      ⟨mem_closedBall_self (half_pos hr).le, trivial⟩)).inner hgrad_cont).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s y ↦ ⟪G' s y, gradient (phi : E → ℝ) y⟫_ℝ)
    (bound := fun y : E ↦ max C 0 * ‖gradient (phi : E → ℝ) y‖)
    (ball_mem_nhds s₀ (half_pos hr)) hF_meas hF0_int hF'0_meas (ae_of_all _ fun y s hs ↦ ?_)
    (((continuous_const (y := max C 0)).mul hgrad_cont.norm).integrable_of_hasCompactSupport
      (hgrad_supp.norm.mul_left))
    (ae_of_all _ fun y s hs ↦ ((hderiv s hs y).inner ℝ (hasDerivAt_const s _)).congr_deriv
      (by simp only [inner_zero_right, zero_add]))).2
  rw [Real.norm_eq_abs]
  by_cases hyK : y ∈ K
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hC (s, y) ⟨ball_subset_closedBall hs, hyK⟩).trans (le_max_left C 0)) (norm_nonneg _))
  · rw [image_eq_zero_of_notMem_tsupport hyK, inner_zero_right, abs_zero, norm_zero, mul_zero]

private lemma talentiDilMode_linearized_testFunction {n : ℕ} (hn : 3 ≤ n)
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        ⟪gradient (TauCeti.talentiDilMode 2) y, gradient (phi : _ → ℝ) y⟫_ℝ =
      (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            TauCeti.talentiDilMode 2 y * (phi : _ → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  let a : ℝ := TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2)
  let G : ℝ → E → E := fun s y ↦
    (-a * s ^ (-(n : ℝ) / 2 - 1) * (1 + s ^ (-2 : ℝ) * ‖y‖ ^ 2) ^ (-(n : ℝ) / 2)) • y
  let G' : ℝ → E → E := fun s y ↦
    (-a * (((-(n : ℝ) / 2 - 1) * s ^ (-(n : ℝ) / 2 - 2)) *
        (1 + s ^ (-2 : ℝ) * ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) +
      s ^ (-(n : ℝ) / 2 - 1) * ((n : ℝ) * s ^ (-3 : ℝ) * ‖y‖ ^ 2 *
        (1 + s ^ (-2 : ℝ) * ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)))) • y
  have hs_pos {s : ℝ} (hs : s ∈ closedBall (1 : ℝ) (1 / 2)) : 0 < s := by
    have := mem_closedBall_iff_norm.mp hs; rw [Real.norm_eq_abs, abs_le] at this; linarith
  have hG_cont : ∀ s ∈ ball (1 : ℝ) (1 / 2), Continuous (G s) := fun s hs ↦ by
    have hs0 : 0 < s := hs_pos (ball_subset_closedBall hs)
    exact (continuous_const.mul ((continuous_const.add
      (continuous_const.mul (continuous_norm.pow 2))).rpow_const fun _ ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg (Real.rpow_nonneg hs0.le _) (sq_nonneg _))).ne')).smul continuous_id
  have hG'_cont : ContinuousOn (fun p : ℝ × E ↦ G' p.1 p.2)
      (closedBall (1 : ℝ) (1 / 4) ×ˢ univ) := by
    have hpos : ∀ p ∈ closedBall (1 : ℝ) (1 / 4) ×ˢ (univ : Set E), 0 < p.1 := fun p hp ↦
      hs_pos (closedBall_subset_closedBall (by norm_num) hp.1)
    have hq_pos : ∀ p ∈ closedBall (1 : ℝ) (1 / 4) ×ˢ (univ : Set E),
        1 + p.1 ^ (-2 : ℝ) * ‖p.2‖ ^ 2 ≠ 0 := fun p hp ↦
      (add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (Real.rpow_nonneg (hpos p hp).le _) (sq_nonneg _))).ne'
    have hq : ContinuousOn (fun p : ℝ × E ↦ 1 + p.1 ^ (-2 : ℝ) * ‖p.2‖ ^ 2) _ :=
      continuousOn_const.add ((continuousOn_fst.rpow_const fun p hp ↦ Or.inl (hpos p hp).ne').mul
        (continuousOn_snd.norm.pow 2))
    exact (continuousOn_const.mul (
      ((continuousOn_const.mul (continuousOn_fst.rpow_const fun p hp ↦ Or.inl (hpos p hp).ne')).mul
        (hq.rpow_const fun p hp ↦ Or.inl (hq_pos p hp))).add
      ((continuousOn_fst.rpow_const fun p hp ↦ Or.inl (hpos p hp).ne').mul
        (((continuousOn_const.mul (continuousOn_fst.rpow_const fun p hp ↦
            Or.inl (hpos p hp).ne')).mul (continuousOn_snd.norm.pow 2)).mul
          (hq.rpow_const fun p hp ↦ Or.inl (hq_pos p hp)))))).smul continuousOn_snd
  have hderiv : ∀ s ∈ ball (1 : ℝ) (1 / 4), ∀ y : E, HasDerivAt (fun t ↦ G t y) (G' s y) s := by
    intro s hs y
    have hs0 : 0 < s := hs_pos (ball_subset_closedBall (ball_subset_ball (by norm_num) hs))
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) / 2 - 1))
        ((-(n : ℝ) / 2 - 1) * s ^ (-(n : ℝ) / 2 - 2)) s := by
      simpa only [show (-(n : ℝ) / 2 - 1) - 1 = -(n : ℝ) / 2 - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := -(n : ℝ) / 2 - 1) (Or.inl hs0.ne')
    have hd_in : HasDerivAt (fun t : ℝ ↦ 1 + t ^ (-2 : ℝ) * ‖y‖ ^ 2)
        ((-2 : ℝ) * s ^ (-3 : ℝ) * ‖y‖ ^ 2) s := by
      have h0 := Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hs0.ne')
      rw [show (-2 : ℝ) - 1 = (-3 : ℝ) by norm_num] at h0; exact (h0.mul_const _).const_add 1
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ (-2 : ℝ) * ‖y‖ ^ 2) ^ (-(n : ℝ) / 2))
        ((n : ℝ) * s ^ (-3 : ℝ) * ‖y‖ ^ 2 *
          (1 + s ^ (-2 : ℝ) * ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) s :=
      (hd_in.rpow_const (p := -(n : ℝ) / 2)
        (Or.inl (by positivity : (0 : ℝ) < 1 + s ^ (-2 : ℝ) * ‖y‖ ^ 2).ne')).congr_deriv (by ring)
    exact (((hd1.mul hd2).const_mul (-a)).smul_const y).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp [G]; ring_nf)
  have hd_lhs := hasDerivAt_integral_inner_grad_testFunction (r := 1 / 2) (by norm_num)
    hG_cont (by simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using hG'_cont)
    (by simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using hderiv) phi
  have hd_rhs := (TauCeti.hasDerivAt_integral_talentiBubble_lam one_lt_two hpn (two_lt_pstar hn)
    one_pos 0 (phi.contDiff.continuous.memLp_of_hasCompactSupport phi.hasCompactSupport)).const_mul
    (TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ))
  have heq_ev : (fun s : ℝ ↦ ∫ y : E, ⟪G s y, gradient (phi : E → ℝ) y⟫_ℝ) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : E, TauCeti.talentiBubble 2 1 s 0 y ^ (TauCeti.sobolevConjugate n 2 - 1) *
          (phi : E → ℝ) y := by
    filter_upwards [ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hs0 : 0 < s := hs_pos (ball_subset_closedBall hs)
    rw [← talentiBubble_eulerLagrange_testFunction hn hs0 0 phi]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [gradient_talentiBubble_two hs0 0 y, sub_zero])
  have huniq := (hd_lhs.congr_of_eventuallyEq heq_ev.symm).unique hd_rhs
  have hG'1 (y : E) : G' 1 y = -gradient (TauCeti.talentiDilMode 2) y := by
    rw [gradient_talentiDilMode_two y, ← neg_smul]; dsimp only [G']; congr 1
    have hpow : (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2) =
        (1 + ‖y‖ ^ 2) * (1 + ‖y‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) := by
      conv_lhs => rw [show -(n : ℝ) / 2 = 1 + (-(n : ℝ) / 2 - 1) by ring]
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    dsimp only [a]; simp only [Real.one_rpow, one_mul, hpow]; ring
  simp_rw [hG'1, inner_neg_left, integral_neg] at huniq
  simp only [inv_one, mul_one, Real.one_rpow, one_mul, sub_zero, one_smul,
    TauCeti.talentiBubble_one_one_zero] at huniq; linarith

private lemma talentiTransMode_linearized_testFunction {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    (phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        ⟪gradient (TauCeti.talentiTransMode 2 i) y, gradient (phi : _ → ℝ) y⟫_ℝ =
      (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            TauCeti.talentiTransMode 2 i y * (phi : _ → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  let a : ℝ := TauCeti.talentiNormConst n 2 * ((n : ℝ) - 2)
  let e_i : E := EuclideanSpace.single i 1
  let G : ℝ → E → E := fun t y ↦ (-a * (1 + ‖y - t • e_i‖ ^ 2) ^ (-(n : ℝ) / 2)) • (y - t • e_i)
  let G' : ℝ → E → E := fun t y ↦
    (a * (1 + ‖y - t • e_i‖ ^ 2) ^ (-(n : ℝ) / 2)) • e_i -
      (a * (n : ℝ) * ⟪y - t • e_i, e_i⟫_ℝ * (1 + ‖y - t • e_i‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) •
        (y - t • e_i)
  have hG_cont : ∀ t ∈ ball (0 : ℝ) 1, Continuous (G t) := fun t _ ↦
    (continuous_const.mul ((continuous_const.add
      ((continuous_id.sub continuous_const).norm.pow 2)).rpow_const fun _ ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')).smul
      (continuous_id.sub continuous_const)
  have hG'_cont : ContinuousOn (fun p : ℝ × E ↦ G' p.1 p.2)
      (closedBall (0 : ℝ) (1 / 2) ×ˢ univ) := by
    have hz : Continuous (fun p : ℝ × E ↦ p.2 - p.1 • e_i) :=
      continuous_snd.sub (continuous_fst.smul continuous_const)
    have hq : Continuous (fun p : ℝ × E ↦ 1 + ‖p.2 - p.1 • e_i‖ ^ 2) :=
      continuous_const.add (hz.norm.pow 2)
    have hne : ∀ p : ℝ × E, 1 + ‖p.2 - p.1 • e_i‖ ^ 2 ≠ 0 := fun _ ↦
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    exact (((continuous_const.mul (hq.rpow_const fun p ↦ Or.inl (hne p))).smul continuous_const).sub
      (((continuous_const.mul (hz.inner continuous_const)).mul
        (hq.rpow_const fun p ↦ Or.inl (hne p))).smul hz)).continuousOn
  have hderiv : ∀ t ∈ ball (0 : ℝ) (1 / 2), ∀ y : E, HasDerivAt (fun s ↦ G s y) (G' t y) t := by
    intro t _ y
    have hvec : HasDerivAt (fun s : ℝ ↦ y - s • e_i) (-e_i) t := by
      simpa using ((hasDerivAt_id t).smul_const e_i).const_sub y
    have hnorm : HasDerivAt (fun s : ℝ ↦ 1 + ‖y - s • e_i‖ ^ 2) (-2 * ⟪y - t • e_i, e_i⟫_ℝ) t := by
      refine (((hvec.inner ℝ hvec).const_add 1).congr_of_eventuallyEq (Eventually.of_forall
        fun s ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])).congr_deriv ?_
      rw [inner_neg_left, inner_neg_right, real_inner_comm e_i]; ring
    have hrpow : HasDerivAt (fun s : ℝ ↦ -a * (1 + ‖y - s • e_i‖ ^ 2) ^ (-(n : ℝ) / 2))
        (-a * (n : ℝ) * ⟪y - t • e_i, e_i⟫_ℝ *
          (1 + ‖y - t • e_i‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) t :=
      ((hnorm.rpow_const (p := -(n : ℝ) / 2)
        (Or.inl (by positivity : (0 : ℝ) < 1 + ‖y - t • e_i‖ ^ 2).ne')).const_mul (-a)).congr_deriv
        (by ring)
    refine (hrpow.smul hvec).congr_deriv ?_; dsimp only [G']
    rw [smul_neg, neg_mul, neg_smul, neg_neg,
      show -a * (n : ℝ) * ⟪y - t • e_i, e_i⟫_ℝ * (1 + ‖y - t • e_i‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) =
        -(a * (n : ℝ) * ⟪y - t • e_i, e_i⟫_ℝ * (1 + ‖y - t • e_i‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) by
        ring, neg_smul]
    abel
  have hd_lhs := hasDerivAt_integral_inner_grad_testFunction (r := 1) one_pos
    hG_cont (by simpa only [one_div] using hG'_cont) (by simpa only [one_div] using hderiv) phi
  have hd_rhs := (TauCeti.hasDerivAt_integral_talentiBubble_coord one_lt_two hpn (two_lt_pstar hn)
    one_pos 0 i (phi.contDiff.continuous.memLp_of_hasCompactSupport
      phi.hasCompactSupport)).const_mul (TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ))
  have heq_ev : (fun t : ℝ ↦ ∫ y : E, ⟪G t y, gradient (phi : E → ℝ) y⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : E, TauCeti.talentiBubble 2 1 1 (0 + t • e_i) y ^ (TauCeti.sobolevConjugate n 2 - 1) *
          (phi : E → ℝ) y := by
    refine Eventually.of_forall fun t ↦ ?_; dsimp only
    rw [← talentiBubble_eulerLagrange_testFunction hn one_pos (0 + t • e_i) phi]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [gradient_talentiBubble_two one_pos (0 + t • e_i) y, zero_add, Real.one_rpow, Real.one_rpow,
      mul_one, one_mul]
  have huniq := (hd_lhs.congr_of_eventuallyEq heq_ev.symm).unique hd_rhs
  have hG'0 (y : E) : G' 0 y = gradient (TauCeti.talentiTransMode 2 i) y := by
    rw [gradient_talentiTransMode_two i y]; dsimp only [G', a, e_i]
    rw [zero_smul, sub_zero, EuclideanSpace.inner_single_right]; simp
  simp_rw [hG'0] at huniq
  simp only [inv_one, mul_one, Real.one_rpow, one_mul, sub_zero, one_smul,
    TauCeti.talentiBubble_one_one_zero] at huniq; linarith

private lemma linearized_eq_d1p0_of_testFunction {n : ℕ} (hn : 3 ≤ n)
    {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hMc : Continuous M)
    (hM_bound : ∃ K, ∀ y, |M y| ≤ K * TauCeti.talentiProfile 2 y)
    (hu_grad : ((u : Lp (EuclideanSpace ℝ (Fin n)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume] gradient M)
    (htest : ∀ phi : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      ∫ y : EuclideanSpace ℝ (Fin n), ⟪gradient M y, gradient (phi : _ → ℝ) y⟫_ℝ =
        (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y * (phi : _ → ℝ) y)
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪u, v⟫_ℝ =
      (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) v :
              EuclideanSpace ℝ (Fin n) → ℝ) y := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  have hps2 : 2 < TauCeti.sobolevConjugate n 2 := two_lt_pstar hn
  have hps1 : 1 < TauCeti.sobolevConjugate n 2 := by linarith
  let psE := ENNReal.ofReal (TauCeti.sobolevConjugate n 2)
  let qsE := ENNReal.ofReal (TauCeti.sobolevConjugate n 2 / (TauCeti.sobolevConjugate n 2 - 1))
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) :=
    ⟨TauCeti.one_le_ofReal_sobolevConjugate one_lt_two hpn⟩
  have hqs_fact : Fact ((1 : ℝ≥0∞) ≤ qsE) :=
    ⟨by rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sub_pos.mpr hps1)).mpr (by linarith))⟩
  have hconj : qsE.HolderConjugate psE := (TauCeti.holderConjugate_ofReal_div_sub_one hps1).symm
  obtain ⟨K, hK⟩ := hM_bound
  have hW_mem : MemLp (fun y : E ↦
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y) qsE nu := by
    rw [show nu = volume from Measure.restrict_univ]
    refine ((TauCeti.memLp_talentiProfile_rpow_sub_one (n := n) one_lt_two hpn).const_mul K).mono'
      (((TauCeti.contDiff_talentiProfile one_lt_two).continuous.rpow_const fun _ ↦
        Or.inr (sub_nonneg.mpr hps2.le)).mul hMc).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hV_pos := TauCeti.talentiProfile_pos one_lt_two hpn y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hV_pos.le _)]
    calc _ ≤ TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            (K * TauCeti.talentiProfile 2 y) :=
          mul_le_mul_of_nonneg_left (hK y) (Real.rpow_nonneg hV_pos.le _)
      _ = K * TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 1) := by
          rw [mul_left_comm, ← Real.rpow_add_one hV_pos.ne']; congr 2; ring
  let hexp := sobolevConjugate_two_inv_add_finrank_inv hn
  let B_mass : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let L₁ : TauCeti.D1p0 volume ⊤ 2 →L[ℝ] ℝ := innerSL ℝ u
  let L₂ : TauCeti.D1p0 volume ⊤ 2 →L[ℝ] ℝ :=
    ((TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ)) •
      (B_mass.lpPairing nu qsE psE (hW_mem.toLp _)).comp (TauCeti.D1p0.sobolevEmbeddingL hexp)
  have hL₂_val (w : TauCeti.D1p0 volume ⊤ 2) :
      L₂ w = (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
          (TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) y := by
    change _ * B_mass.lpPairing nu qsE psE (hW_mem.toLp _)
      (TauCeti.D1p0.sobolevEmbeddingL hexp w) = _
    rw [B_mass.lpPairing_eq_integral]; congr 1
    refine (integral_congr_ae (hW_mem.coeFn_toLp.mono fun y hy ↦ ?_)).trans
      (integral_restrict_top _)
    change B_mass ((hW_mem.toLp _) y) ((TauCeti.D1p0.sobolevEmbeddingL hexp w : E → ℝ) y) = _
    rw [ContinuousLinearMap.mul_apply', hy]
  rw [← hL₂_val v]; change L₁ v = L₂ v
  refine DenseRange.induction_on (TauCeti.D1p0.denseRange_ofTestFunctionₗ (mu := volume)
      (Omega := (⊤ : Opens E)) (p := 2)) (p := fun w ↦ L₁ w = L₂ w) v
    (isClosed_eq L₁.continuous L₂.continuous) fun phi ↦ ?_
  rw [hL₂_val]; change ⟪u, TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi⟫_ℝ = _
  rw [TauCeti.D1p0.inner_def, integral_restrict_top]
  have hphi_g : ∀ᵐ y : E ∂volume, (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi : Lp E 2 nu) y =
      gradient (phi : E → ℝ) y := by
    rw [TauCeti.D1p0.coe_ofTestFunctionₗ]
    exact ae_vol_of_top
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := (⊤ : Opens E)) 2 phi)
  have hphi_v : ∀ᵐ y : E ∂volume, (TauCeti.D1p0.sobolevEmbeddingL hexp
      (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi) : E → ℝ) y = (phi : E → ℝ) y := by
    rw [TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ ENNReal.ofReal_ne_top]
    exact ae_vol_of_top (TauCeti.testFunctionLp_apply_ae (mu := volume) psE phi)
  have hlhs : ∫ y : E, ⟪(u : Lp E 2 nu) y,
        (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi : Lp E 2 nu) y⟫_ℝ =
      ∫ y : E, ⟪gradient M y, gradient (phi : E → ℝ) y⟫_ℝ :=
    integral_congr_ae (hu_grad.and hphi_g |>.mono fun y ⟨h1, h2⟩ ↦ by
      change ⟪(u : Lp E 2 nu) y, (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi : Lp E 2 nu) y⟫_ℝ = _
      rw [h1, h2])
  have hrhs : ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
        (TauCeti.D1p0.sobolevEmbeddingL hexp (TauCeti.D1p0.ofTestFunctionₗ volume ⊤ 2 phi) :
          E → ℝ) y =
      ∫ y : E, TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * M y *
        (phi : E → ℝ) y :=
    integral_congr_ae (hphi_v.mono fun y hy ↦ by dsimp only; rw [hy])
  exact hlhs.trans ((htest phi).trans (congrArg _ hrhs.symm))

/-- **Weak linearized Yamabe identity for the dilation mode**: `talentiDilModeD1p0 n hn` solves
`⟪Z_dil, v⟫ = (2* - 1) S_{n,2}^{-2} ∫ U_{n,2}^{2* - 2} Z_dil v` for every `v ∈ D^{1,2}_0(ℝⁿ)`. -/
theorem talentiDilModeD1p0_linearized_eq (n : ℕ) (hn : 3 ≤ n)
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪talentiDilModeD1p0 n hn, v⟫_ℝ =
      (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            TauCeti.talentiDilMode 2 y *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) v :
              EuclideanSpace ℝ (Fin n) → ℝ) y :=
  linearized_eq_d1p0_of_testFunction hn contDiff_talentiDilMode_two.continuous
    ⟨_, TauCeti.abs_talentiDilMode_le_mul_talentiProfile one_lt_two (two_lt_natCast hn)⟩
    (coe_talentiDilModeD1p0_ae n hn) (talentiDilMode_linearized_testFunction hn) v

/-- **Weak linearized Yamabe identity for each translation mode**: `talentiTransModeD1p0 n hn i`
solves `⟪Z_trans,i, v⟫ = (2* - 1) S_{n,2}^{-2} ∫ U_{n,2}^{2* - 2} Z_trans,i v` for every
`v ∈ D^{1,2}_0(ℝⁿ)`. -/
theorem talentiTransModeD1p0_linearized_eq (n : ℕ) (hn : 3 ≤ n) (i : Fin n)
    (v : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2) :
    ⟪talentiTransModeD1p0 n hn i, v⟫_ℝ =
      (TauCeti.sobolevConjugate n 2 - 1) * TauCeti.sharpSobolevConst n 2 ^ (-2 : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
            TauCeti.talentiTransMode 2 i y *
            (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) v :
              EuclideanSpace ℝ (Fin n) → ℝ) y :=
  linearized_eq_d1p0_of_testFunction hn (contDiff_talentiTransMode_two i).continuous
    ⟨_, TauCeti.abs_talentiTransMode_le_mul_talentiProfile one_lt_two (two_lt_natCast hn) i⟩
    (coe_talentiTransModeD1p0_ae n hn i) (talentiTransMode_linearized_testFunction hn i) v

end LinearizedEquation

/-! ### 4. Weighted orthogonality and positivity of the `(n + 1)` kernel modes -/

section WeightedOrthogonality

/-- Weighted integrability against `U_{n,2}^{2* - 2}` for pairs of functions in `L^{2*}(ℝⁿ)`
(`n ≥ 3`). -/
theorem integrable_talentiProfile_rpow_sub_two_mul {n : ℕ} (hn : 3 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume)
    (hg : MemLp g (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * f y * g y) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  set pstar := TauCeti.sobolevConjugate n 2
  have hps2 : 2 < pstar := two_lt_pstar hn
  have hps0 : 0 < pstar := by linarith
  have hps_sub2 : 0 < pstar - 2 := sub_pos.mpr hps2
  have hconj : Real.HolderConjugate (pstar / (pstar - 2)) (pstar / 2) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hps_sub2]; linarith,
      by field_simp [hps0.ne', hps_sub2.ne']; ring⟩
  have hpow_int {h : E → ℝ} (hh : MemLp h (ENNReal.ofReal pstar) volume) :
      Integrable (fun y : E ↦ |h y| ^ pstar) volume := by
    have h1 := hh.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hps0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hps0.le] at h1
    exact h1.congr (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hbound_int : Integrable (fun y : E ↦
      ((pstar - 2) / pstar) * TauCeti.talentiProfile 2 y ^ pstar +
        pstar⁻¹ * |f y| ^ pstar + pstar⁻¹ * |g y| ^ pstar) volume :=
    (((TauCeti.integrable_talentiProfile_rpow_sobolevConjugate one_lt_two hpn).const_mul _).add
      ((hpow_int hf).const_mul _)).add ((hpow_int hg).const_mul _)
  refine hbound_int.mono' ((((TauCeti.contDiff_talentiProfile one_lt_two).continuous.rpow_const
    fun _ ↦ Or.inr hps_sub2.le).aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
      hg.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  have hV_nn : 0 ≤ TauCeti.talentiProfile 2 y := TauCeti.talentiProfile_nonneg one_lt_two hpn y
  have hyoung (u : ℝ) : TauCeti.talentiProfile 2 y ^ (pstar - 2) * u ^ 2 ≤
      ((pstar - 2) / pstar) * TauCeti.talentiProfile 2 y ^ pstar + (2 / pstar) * |u| ^ pstar := by
    have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hV_nn (pstar - 2))
      (sq_nonneg |u|) hconj
    rw [← Real.rpow_mul hV_nn, mul_div_cancel₀ _ hps_sub2.ne', ← Real.rpow_natCast |u| 2,
      ← Real.rpow_mul (abs_nonneg u), show ((2 : ℕ) : ℝ) * (pstar / 2) = pstar by push_cast; ring,
      Real.rpow_natCast, sq_abs] at hy
    calc _ ≤ TauCeti.talentiProfile 2 y ^ pstar / (pstar / (pstar - 2)) +
            |u| ^ pstar / (pstar / 2) := hy
      _ = _ := by field_simp [hps0.ne', hps_sub2.ne']
  have hamgm : |f y| * |g y| ≤ (f y ^ 2 + g y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|f y| - |g y|), sq_abs (f y), sq_abs (g y)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hV_nn _), mul_assoc]
  calc _ ≤ TauCeti.talentiProfile 2 y ^ (pstar - 2) * ((f y ^ 2 + g y ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg hV_nn _)
    _ = (TauCeti.talentiProfile 2 y ^ (pstar - 2) * f y ^ 2 +
          TauCeti.talentiProfile 2 y ^ (pstar - 2) * g y ^ 2) / 2 := by ring
    _ ≤ ((((pstar - 2) / pstar) * TauCeti.talentiProfile 2 y ^ pstar + (2 / pstar) * |f y| ^ pstar)
          + (((pstar - 2) / pstar) * TauCeti.talentiProfile 2 y ^ pstar +
            (2 / pstar) * |g y| ^ pstar)) / 2 := by linarith [hyoung (f y), hyoung (g y)]
    _ = _ := by field_simp [hps0.ne']; ring

private lemma weighted_sq_pos_of_memLp {n : ℕ} (hn : 3 ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f)
    (hf_mem : MemLp f (ENNReal.ofReal (TauCeti.sobolevConjugate n 2)) volume)
    {y₁ : EuclideanSpace ℝ (Fin n)} (hy₁ : f y₁ ≠ 0) :
    0 < ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * f y ^ 2 := by
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  let F : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * f y ^ 2
  have hFc : Continuous F := ((TauCeti.contDiff_talentiProfile one_lt_two).continuous.rpow_const
    fun _ ↦ Or.inr (sub_nonneg.mpr (two_lt_pstar hn).le)).mul (hf_cont.pow 2)
  have hFnn (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ F y :=
    mul_nonneg (Real.rpow_nonneg (TauCeti.talentiProfile_nonneg one_lt_two hpn y) _) (sq_nonneg _)
  have hFint : Integrable F volume :=
    (integrable_talentiProfile_rpow_sub_two_mul hn hf_mem hf_mem).congr
      (ae_of_all _ fun y ↦ by dsimp only [F]; ring)
  have hFy₁ : 0 < F y₁ := mul_pos
    (Real.rpow_pos_of_pos (TauCeti.talentiProfile_pos one_lt_two hpn y₁) _) (sq_pos_of_ne_zero hy₁)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hFc) y₁ hFy₁
  have hmeas_pos : 0 < volume {y | 0 < F y} :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume y₁ hδ) (measure_mono hsub)
  by_contra hle
  have hae0 : F =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hFnn hFint).mp
      (le_antisymm (not_lt.mp hle) (integral_nonneg hFnn))
  exact hmeas_pos.ne' (measure_mono_null (fun y (hy : 0 < F y) ↦ hy.ne') (ae_iff.mp hae0))

/-- Strict positivity of the weighted `L²(U_{n,2}^{2* - 2})` norm squared of the dilation mode
for `n ≥ 3`. -/
theorem integral_talentiProfile_rpow_sub_two_mul_dil_sq_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiDilMode 2 y ^ 2 := by
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  have hκ : 0 < TauCeti.talentiNormConst n 2 := TauCeti.talentiNormConst_pos one_lt_two hpn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr hpn
  exact weighted_sq_pos_of_memLp hn contDiff_talentiDilMode_two.continuous
    (memLp_talentiDilMode_two hn) (y₁ := 0)
    (by rw [TauCeti.talentiDilMode_zero one_lt_two]; positivity)

/-- Strict positivity of the weighted `L²(U_{n,2}^{2* - 2})` norm squared of each translation mode
for `n ≥ 3`. -/
theorem integral_talentiProfile_rpow_sub_two_mul_trans_sq_pos (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    0 < ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
        TauCeti.talentiTransMode 2 i y ^ 2 := by
  have hpn : (2 : ℝ) < n := two_lt_natCast hn
  have hκ : 0 < TauCeti.talentiNormConst n 2 := TauCeti.talentiNormConst_pos one_lt_two hpn
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr hpn
  refine weighted_sq_pos_of_memLp hn (contDiff_talentiTransMode_two i).continuous
    (memLp_talentiTransMode_two hn i) (y₁ := EuclideanSpace.single i 1) ?_
  rw [talentiTransMode_two_eq i,
    show (EuclideanSpace.single i (1 : ℝ)) i = 1 by simp [EuclideanSpace.single],
    show ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 by
      simp [EuclideanSpace.single]]
  positivity

/-- Weighted orthogonality between the dilation mode and every translation mode:
`∫ U_{n,2}^{2* - 2} Z_dil Z_{trans,i} = 0` by oddness under `y ↦ -y`. -/
theorem integral_talentiProfile_rpow_sub_two_mul_dil_trans_eq_zero (n : ℕ) (i : Fin n) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
          TauCeti.talentiDilMode 2 y * TauCeti.talentiTransMode 2 i y = 0 := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
      TauCeti.talentiDilMode 2 y * TauCeti.talentiTransMode 2 i y
  have hodd (y : EuclideanSpace ℝ (Fin n)) : F (-y) = -F y := by
    dsimp only [F]
    rw [TauCeti.talentiProfile_neg, TauCeti.talentiDilMode_def, TauCeti.talentiDilMode_def,
      TauCeti.talentiProfile_neg, TauCeti.talentiTransMode_def, TauCeti.talentiTransMode_def,
      norm_neg, PiLp.neg_apply]; ring
  have heq : ∫ y, F (-y) = ∫ y, F y := integral_neg_eq_self F volume
  have hneg : ∫ y, F (-y) = -(∫ y, F y) := by simp_rw [hodd, integral_neg]
  linarith

private def coordReflect {n : ℕ} (i : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun k ↦ if k = i then -y k else y k
  invFun y := WithLp.toLp 2 fun k ↦ if k = i then -y k else y k
  left_inv y := by ext k; dsimp only; split_ifs <;> simp
  right_inv y := by ext k; dsimp only; split_ifs <;> simp
  map_add' x y := by ext k; dsimp only; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; dsimp only; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖if k = i then -y k else y k‖ ^ 2 = ‖y k‖ ^ 2; split_ifs <;> simp

/-- Weighted orthogonality between distinct translation modes (`i ≠ j`):
`∫ U_{n,2}^{2* - 2} Z_{trans,i} Z_{trans,j} = 0` by oddness under reflection in coordinate `i`. -/
theorem integral_talentiProfile_rpow_sub_two_mul_trans_trans_eq_zero {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
          TauCeti.talentiTransMode 2 i y * TauCeti.talentiTransMode 2 j y = 0 := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) *
      TauCeti.talentiTransMode 2 i y * TauCeti.talentiTransMode 2 j y
  let R := coordReflect i
  have hodd (y : EuclideanSpace ℝ (Fin n)) : F (R y) = -F y := by
    dsimp only [F]
    rw [TauCeti.talentiProfile_def, TauCeti.talentiProfile_def,
      TauCeti.talentiTransMode_def, TauCeti.talentiTransMode_def,
      TauCeti.talentiTransMode_def, TauCeti.talentiTransMode_def, R.norm_map y,
      show (R y) i = -y i by simp [R, coordReflect],
      show (R y) j = y j by simp [R, coordReflect, hij.symm]]; ring
  have heq : ∫ y, F (R y) = ∫ y, F y :=
    R.measurePreserving.integral_comp R.toHomeomorph.toMeasurableEquiv.measurableEmbedding F
  have hneg : ∫ y, F (R y) = -(∫ y, F y) := by simp_rw [hodd, integral_neg]
  linarith

private lemma ne_zero_of_emb_ae_sq_pos {n : ℕ} {hn : 3 ≤ n}
    {u : TauCeti.D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hae : (TauCeti.D1p0.sobolevEmbeddingL (sobolevConjugate_two_inv_add_finrank_inv hn) u :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] f)
    (hpos : 0 < ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * f y ^ 2) : u ≠ 0 := by
  intro h0
  have hae0 : f =ᵐ[volume] 0 := by
    have h1 := hae.symm; rw [h0, map_zero] at h1
    exact h1.trans (ae_vol_of_top (Lp.coeFn_zero _ _ _))
  have hint0 : ∫ y : EuclideanSpace ℝ (Fin n),
      TauCeti.talentiProfile 2 y ^ (TauCeti.sobolevConjugate n 2 - 2) * f y ^ 2 = 0 :=
    (integral_congr_ae (hae0.mono fun y hy ↦ by simp [hy])).trans (integral_zero _ _)
  linarith

/-- The dilation mode `talentiDilModeD1p0 n hn` is nonzero in `D^{1,2}_0(ℝⁿ)`. -/
theorem talentiDilModeD1p0_ne_zero (n : ℕ) (hn : 3 ≤ n) : talentiDilModeD1p0 n hn ≠ 0 :=
  ne_zero_of_emb_ae_sq_pos (hn := hn) (sobolevEmbeddingL_talentiDilModeD1p0_ae n hn)
    (integral_talentiProfile_rpow_sub_two_mul_dil_sq_pos n hn)

/-- Each translation mode `talentiTransModeD1p0 n hn i` is nonzero in `D^{1,2}_0(ℝⁿ)`. -/
theorem talentiTransModeD1p0_ne_zero (n : ℕ) (hn : 3 ≤ n) (i : Fin n) :
    talentiTransModeD1p0 n hn i ≠ 0 :=
  ne_zero_of_emb_ae_sq_pos (hn := hn) (sobolevEmbeddingL_talentiTransModeD1p0_ae n hn i)
    (integral_talentiProfile_rpow_sub_two_mul_trans_sq_pos n hn i)

end WeightedOrthogonality
end Sobolev
