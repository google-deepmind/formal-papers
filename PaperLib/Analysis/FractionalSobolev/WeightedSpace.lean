module

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.FractionalSobolev.Gagliardo

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weighted Fractional Sobolev Hilbert Spaces and Zero-Outside Subspaces

For a finite-dimensional real inner product space `E` of dimension `N = Module.finrank ℝ E`,
fractional order `0 < s` with `2 * s < N`, a nonnegative measurable potential `V : E → ℝ`, and a
coupling parameter `0 < lam`, this module constructs the weighted fractional Sobolev Hilbert space
`PaperLib.RealFracSobolev.WeightedFracSobolev` and the closed zero-outside subspace
`PaperLib.RealFracSobolev.zeroOutsideSubmodule` on top of `PaperLib.RealFracSobolev E s`:

1. **Weighted fractional Sobolev inner product space (`WeightedFracSobolev`)**:
   elements `u ∈ RealFracSobolev E s` satisfying `∫ V(x) u(x)² dx < ∞`, equipped with the
   symmetric bilinear potential form `weightedPotentialForm u v = ∫ V(x) u(x) v(x) dx` and real
   inner product `⟪u, v⟫_ℝ = fracDirichletForm u v + lam * weightedPotentialForm u v`. Positive
   definiteness holds unconditionally for every nonnegative potential `V` by the homogeneous
   critical fractional Sobolev inequality (`exists_eLpNorm_critExp_le_fracSeminormSq`).
2. **Uniform Sobolev embeddings and Hilbert completeness under finite sublevel measure**:
   whenever `{x : E | V x ≤ M}` has finite Lebesgue measure for some `M > 0`, splitting `E` into
   the sublevel set (bounded via Hölder and `L^{2^*_s}`) and its complement (bounded via the
   potential energy) yields a constant `C > 0` independent of `lam ≥ lamStar > 0` such that
   `‖u.toFracSobolev.toLp‖² ≤ C * ‖u‖²` and `‖u.toFracSobolev‖² ≤ (1 + C) * ‖u‖²`.
   Consequently, `WeightedFracSobolev` embeds continuously into `RealFracSobolev E s` and `L^q(E)`
   (`2 ≤ q ≤ 2^*_s`), is a complete real Hilbert space (`completeSpace_of_finite_sublevel`), and
   enjoys weak sequential compactness and Hilbert norm splitting.
3. **Closed zero-outside subspace (`zeroOutsideSubmodule E s Ω`) and potential-well inclusion**:
   the submodule `{u : RealFracSobolev E s | ∀ᵐ x, x ∉ Ω → u.toLp x = 0}` is closed in
   `RealFracSobolev E s` (hence complete), preserved by pointwise absolute value (`0 < s < 1`),
   satisfies a fractional Poincaré inequality on finite-measure sets, and embeds continuously into
   `WeightedFracSobolev` with norm squared equal to `fracSeminormSq` whenever `V = 0` on `Ω`.

## Main declarations

* `PaperLib.RealFracSobolev.WeightedFracSobolev`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.weightedPotentialForm`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.integrable_weightedPotential`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.abs_weightedPotentialForm_le`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.instInnerProductSpace`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.inner_eq`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.norm_sq_eq`:
  carrier, potential bilinear form, and real inner product space structure.
* `PaperLib.RealFracSobolev.WeightedFracSobolev.exists_toLp_norm_sq_le`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.toFracSobolevCLM`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.completeSpace_of_finite_sublevel`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.exists_weak_tendsto_subseq`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.tendsto_weak_toFracSobolev`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.tendsto_norm_sq_sub_of_weak`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.toLpQCLM`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.toLpQCLM_ae`,
  `PaperLib.RealFracSobolev.WeightedFracSobolev.exists_eLpNorm_le_mul_norm`:
  uniform `λ`-independent embeddings, Hilbert completeness, weak compactness, and `L^q` maps.
* `PaperLib.RealFracSobolev.zeroOutsideSubmodule`,
  `PaperLib.RealFracSobolev.mem_zeroOutsideSubmodule_iff`,
  `PaperLib.RealFracSobolev.isClosed_zeroOutsideSubmodule`,
  `PaperLib.RealFracSobolev.instCompleteSpace_zeroOutsideSubmodule`,
  `PaperLib.RealFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule`,
  `PaperLib.RealFracSobolev.abs_mem_zeroOutsideSubmodule`,
  `PaperLib.RealFracSobolev.exists_norm_sq_le_fracSeminormSq_on_zeroOutside`,
  `PaperLib.RealFracSobolev.ofZeroOutside`,
  `PaperLib.RealFracSobolev.weightedPotentialForm_ofZeroOutside_eq_zero`,
  `PaperLib.RealFracSobolev.weightedPotentialForm_ofZeroOutside_right`,
  `PaperLib.RealFracSobolev.inner_ofZeroOutside_left`,
  `PaperLib.RealFracSobolev.norm_sq_ofZeroOutside`:
  closed zero-outside subspace, fractional Poincaré inequality, and potential-well embedding.
* `PaperLib.RealFracSobolev.exists_not_mem_zeroOutsideSubmodule_ball`,
  `PaperLib.RealFracSobolev.exists_confining_potential_witness`:
  domain-authentic positive and negative witnesses on nontrivial Euclidean spaces.
-/

public section

noncomputable section

namespace PaperLib.RealFracSobolev

open TauCeti TauCeti.RealFracSobolev
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Shared `L²` and Finite-Measure Sobolev Helpers -/

section MeasureHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lp_real_norm_sq_eq_integral (f : Lp ℝ 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ x : E, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [sq])

private theorem add_sq_le_two_mul_add {a b : ℝ} : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Finite-measure `L²` bound via Hölder and homogeneous critical Sobolev: for `0 < s`,
`2 * s < dim E`, and `volume D < ⊤`, `∫ x in D, (w.toLp x)² ≤ C₀ * w.fracSeminormSq`. -/
private theorem exists_setIntegral_sq_le_fracSeminormSq {s : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) {D : Set E} (hD_fin : volume D < ⊤) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ w : RealFracSobolev E s,
      (∫ x in D, (w.toLp x) ^ 2) ≤ C₀ * w.fracSeminormSq := by
  obtain ⟨S_crit, hS_pos, hS⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs hN
  have hr_pos : 0 < critExp E s := critExp_pos hs hN
  have hr2 : 2 < critExp E s := two_lt_critExp hs hN
  have hexp_nn : 0 ≤ 1 / (2 : ℝ) - 1 / critExp E s :=
    sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hr2.le)
  set factor : ℝ := (volume D).toReal ^ (1 / (2 : ℝ) - 1 / critExp E s)
  refine ⟨S_crit * factor ^ 2, by positivity, fun w ↦ ?_⟩
  set μD := (volume : Measure E).restrict D
  have hmem2 : MemLp w.toLp 2 μD := (Lp.memLp w.toLp).restrict D
  have heLp2 : (∫ x in D, (w.toLp x) ^ 2) = (eLpNorm w.toLp 2 μD).toReal ^ 2 := by
    have heq : eLpNorm w.toLp 2 μD ^ 2 = ∫⁻ x in D, ENNReal.ofReal ((w.toLp x) ^ 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem2.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
        ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul, Nat.cast_ofNat,
        inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← ENNReal.toReal_pow, heq,
      ← ofReal_integral_eq_lintegral_ofReal hmem2.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := μD) (f := w.toLp) (p := 2) (q := critExpENN E s)
    (two_lt_critExpENN hs hN).le hmem2.aestronglyMeasurable
  simp only [μD, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, critExpENN_def,
    ENNReal.toReal_ofReal hr_pos.le] at hholder
  rw [← critExpENN_def] at hholder
  have hmono : eLpNorm w.toLp (critExpENN E s) ((volume : Measure E).restrict D) ≤
      eLpNorm w.toLp (critExpENN E s) (volume : Measure E) :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hcomb : eLpNorm w.toLp 2 μD ≤
      eLpNorm w.toLp (critExpENN E s) (volume : Measure E) *
        volume D ^ (1 / (2 : ℝ) - 1 / critExp E s) :=
    hholder.trans (by gcongr)
  have htop : eLpNorm w.toLp (critExpENN E s) (volume : Measure E) *
      volume D ^ (1 / (2 : ℝ) - 1 / critExp E s) ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_critExp hs hN w).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn hD_fin.ne)
  have hreal : (eLpNorm w.toLp 2 μD).toReal ≤
      (eLpNorm w.toLp (critExpENN E s) (volume : Measure E)).toReal * factor := by
    have h := ENNReal.toReal_mono htop hcomb
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h
  rw [heLp2]
  calc (eLpNorm w.toLp 2 μD).toReal ^ 2
      ≤ ((eLpNorm w.toLp (critExpENN E s) (volume : Measure E)).toReal * factor) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    _ = (eLpNorm w.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 * factor ^ 2 :=
        mul_pow _ _ 2
    _ ≤ (S_crit * w.fracSeminormSq) * factor ^ 2 := by gcongr; exact hS w
    _ = (S_crit * factor ^ 2) * w.fracSeminormSq := by ring

end MeasureHelpers

/-! ### Part 1: Weighted Fractional Sobolev Hilbert Space -/

/-- The weighted real fractional Sobolev space `H^s_{V, λ}(E)` for `0 < s`, `2 * s < dim E`, a
nonnegative a.e.-strongly measurable potential `V : E → ℝ`, and parameter `0 < lam`, consisting of
elements `u : RealFracSobolev E s` with finite potential energy `∫ V(x) (u x)² dx < ∞`. -/
@[ext]
structure WeightedFracSobolev {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {lam : ℝ} (hlam : 0 < lam) where
  /-- The underlying unweighted real fractional Sobolev element in `RealFracSobolev E s`. -/
  toFracSobolev : RealFracSobolev E s
  /-- Integrability of the weighted quadratic density `x ↦ V x * (u.toLp x)²`. -/
  integrable_potential_mul_sq :
    Integrable (fun x : E ↦ V x * (toFracSobolev.toLp x) ^ 2) volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace WeightedFracSobolev

section CoreTheory

variable {s : ℝ} {hs : 0 < s} {hN : 2 * s < Module.finrank ℝ E}
  {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume} {hV_nn : ∀ x, 0 ≤ V x}
  {lam : ℝ} {hlam : 0 < lam}

/-- The forgetful projection `toFracSobolev` into `RealFracSobolev E s` is injective. -/
theorem toFracSobolev_injective :
    Function.Injective
      (toFracSobolev (E := E) (hs := hs) (hN := hN) (hV_meas := hV_meas)
        (hV_nn := hV_nn) (hlam := hlam)) :=
  fun _ _ h ↦ WeightedFracSobolev.ext h

private theorem integrable_potential_zero :
    Integrable (fun x : E ↦ V x * ((0 : RealFracSobolev E s).toLp x) ^ 2) volume := by
  refine (integrable_zero E ℝ volume).congr ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
  rw [toLp_zero, hx, Pi.zero_apply, zero_pow two_ne_zero, mul_zero]

private theorem integrable_potential_add (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    Integrable (fun x : E ↦ V x * ((u.toFracSobolev + v.toFracSobolev).toLp x) ^ 2) volume := by
  have hdom : Integrable
      (fun x : E ↦ 2 * (V x * (u.toFracSobolev.toLp x) ^ 2) +
        2 * (V x * (v.toFracSobolev.toLp x) ^ 2)) volume :=
    (u.integrable_potential_mul_sq.const_mul 2).add (v.integrable_potential_mul_sq.const_mul 2)
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ V x * ((u.toFracSobolev + v.toFracSobolev).toLp x) ^ 2) volume :=
    hV_meas.mul ((Lp.aestronglyMeasurable _).pow 2)
  refine hdom.mono' hmeas ?_
  filter_upwards [Lp.coeFn_add u.toFracSobolev.toLp v.toFracSobolev.toLp] with x hadd
  have hnn : 0 ≤ V x * ((u.toFracSobolev + v.toFracSobolev).toLp x) ^ 2 :=
    mul_nonneg (hV_nn x) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn, toLp_add, hadd, Pi.add_apply]
  have hle := mul_le_mul_of_nonneg_left
    (add_sq_le_two_mul_add (a := u.toFracSobolev.toLp x) (b := v.toFracSobolev.toLp x)) (hV_nn x)
  linarith

private theorem integrable_potential_neg (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    Integrable (fun x : E ↦ V x * ((-u.toFracSobolev).toLp x) ^ 2) volume := by
  refine u.integrable_potential_mul_sq.congr ?_
  filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp] with x hneg
  rw [toLp_neg, hneg, Pi.neg_apply, neg_sq]

private theorem integrable_potential_smul (c : ℝ)
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    Integrable (fun x : E ↦ V x * ((c • u.toFracSobolev).toLp x) ^ 2) volume := by
  refine (u.integrable_potential_mul_sq.const_mul (c ^ 2)).congr ?_
  filter_upwards [Lp.coeFn_smul c u.toFracSobolev.toLp] with x hsmul
  rw [toLp_smul, hsmul, Pi.smul_apply, smul_eq_mul]; ring

/-- Zero element of `WeightedFracSobolev`. -/
instance : Zero (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  zero := ⟨0, by exact integrable_potential_zero⟩

/-- Addition on `WeightedFracSobolev`. -/
instance : Add (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  add u v := ⟨u.toFracSobolev + v.toFracSobolev, by exact integrable_potential_add u v⟩

/-- Negation on `WeightedFracSobolev`. -/
instance : Neg (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  neg u := ⟨-u.toFracSobolev, by exact integrable_potential_neg u⟩

/-- Subtraction on `WeightedFracSobolev`. -/
instance : Sub (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  sub u v := ⟨u.toFracSobolev - v.toFracSobolev, by
    rw [sub_eq_add_neg]
    exact integrable_potential_add u ⟨-v.toFracSobolev, integrable_potential_neg v⟩⟩

/-- Real scalar multiplication on `WeightedFracSobolev`. -/
instance : SMul ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  smul c u := ⟨c • u.toFracSobolev, by exact integrable_potential_smul c u⟩

/-- Natural scalar multiplication on `WeightedFracSobolev`. -/
instance : SMul ℕ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  smul n u := ⟨n • u.toFracSobolev, by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact integrable_potential_smul (n : ℝ) u⟩

/-- Integer scalar multiplication on `WeightedFracSobolev`. -/
instance : SMul ℤ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  smul n u := ⟨n • u.toFracSobolev, by
    rw [← Int.cast_smul_eq_zsmul ℝ]; exact integrable_potential_smul (n : ℝ) u⟩

@[simp] theorem toFracSobolev_zero :
    (0 : WeightedFracSobolev hs hN hV_meas hV_nn hlam).toFracSobolev = 0 := by rfl

@[simp] theorem toFracSobolev_add (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    (u + v).toFracSobolev = u.toFracSobolev + v.toFracSobolev := by rfl

@[simp] theorem toFracSobolev_neg (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    (-u).toFracSobolev = -u.toFracSobolev := by rfl

@[simp] theorem toFracSobolev_sub (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    (u - v).toFracSobolev = u.toFracSobolev - v.toFracSobolev := by rfl

@[simp] theorem toFracSobolev_smul (c : ℝ) (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    (c • u).toFracSobolev = c • u.toFracSobolev := by rfl

/-- Additive commutative group structure on `WeightedFracSobolev`. -/
instance instAddCommGroup : AddCommGroup (WeightedFracSobolev hs hN hV_meas hV_nn hlam) :=
  fast_instance% toFracSobolev_injective.addCommGroup _ toFracSobolev_zero toFracSobolev_add
    toFracSobolev_neg toFracSobolev_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `WeightedFracSobolev`. -/
instance instModuleReal : Module ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) :=
  fast_instance% toFracSobolev_injective.module ℝ
    { toFun := toFracSobolev, map_zero' := toFracSobolev_zero, map_add' := toFracSobolev_add }
    toFracSobolev_smul

/-! ### Weighted Potential Bilinear Form -/

private theorem memLp_sqrtPotential (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    MemLp (fun x : E ↦ Real.sqrt (V x) * u.toFracSobolev.toLp x) 2 volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ Real.sqrt (V x) * u.toFracSobolev.toLp x) volume :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable hV_meas).mul
      (Lp.aestronglyMeasurable u.toFracSobolev.toLp)
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine u.integrable_potential_mul_sq.congr (.of_forall fun x ↦ ?_)
  dsimp only; rw [mul_pow, Real.sq_sqrt (hV_nn x)]

private def sqrtPotentialLp (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    Lp ℝ 2 (volume : Measure E) :=
  (memLp_sqrtPotential u).toLp _

private theorem sqrtPotentialLp_ae (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    (sqrtPotentialLp u : E → ℝ) =ᵐ[volume]
      fun x : E ↦ Real.sqrt (V x) * u.toFracSobolev.toLp x :=
  (memLp_sqrtPotential u).coeFn_toLp

private def sqrtPotentialLM :
    WeightedFracSobolev hs hN hV_meas hV_nn hlam →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun := sqrtPotentialLp
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [sqrtPotentialLp_ae (u + v), sqrtPotentialLp_ae u, sqrtPotentialLp_ae v,
      Lp.coeFn_add (sqrtPotentialLp u) (sqrtPotentialLp v),
      Lp.coeFn_add u.toFracSobolev.toLp v.toFracSobolev.toLp] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, toFracSobolev_add, toLp_add, h5, Pi.add_apply, mul_add]
  map_smul' c u := by
    refine Lp.ext ?_
    filter_upwards [sqrtPotentialLp_ae (c • u), sqrtPotentialLp_ae u,
      Lp.coeFn_smul c (sqrtPotentialLp u), Lp.coeFn_smul c u.toFracSobolev.toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, toFracSobolev_smul, toLp_smul, h4,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The symmetric weighted potential bilinear form
`weightedPotentialForm u v = ∫ x, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x`. -/
def weightedPotentialForm (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) : ℝ :=
  ∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x

/-- Definitional formula for `WeightedFracSobolev.weightedPotentialForm`. -/
theorem weightedPotentialForm_def (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u v =
      ∫ x : E, V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by rfl

/-- Integrability of the bilinear potential integrand `x ↦ V x * u(x) * v(x)`. -/
theorem integrable_weightedPotential (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    Integrable (fun x : E ↦ V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) volume := by
  refine (L2.integrable_inner (sqrtPotentialLM u) (sqrtPotentialLM v)).congr ?_
  filter_upwards [sqrtPotentialLp_ae u, sqrtPotentialLp_ae v] with x hu hv
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    show (sqrtPotentialLM u : E → ℝ) x = sqrtPotentialLp u x from rfl,
    show (sqrtPotentialLM v : E → ℝ) x = sqrtPotentialLp v x from rfl, hu, hv]
  calc Real.sqrt (V x) * v.toFracSobolev.toLp x * (Real.sqrt (V x) * u.toFracSobolev.toLp x)
      = (Real.sqrt (V x)) ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by ring
    _ = V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by rw [Real.sq_sqrt (hV_nn x)]

private theorem weightedPotentialForm_eq_inner
    (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u v = ⟪sqrtPotentialLM u, sqrtPotentialLM v⟫_ℝ := by
  rw [weightedPotentialForm_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sqrtPotentialLp_ae u, sqrtPotentialLp_ae v] with x hu hv
  rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    show (sqrtPotentialLM u : E → ℝ) x = sqrtPotentialLp u x from rfl,
    show (sqrtPotentialLM v : E → ℝ) x = sqrtPotentialLp v x from rfl, hu, hv]
  calc V x * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x
      = (Real.sqrt (V x)) ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by
        rw [Real.sq_sqrt (hV_nn x)]
    _ = Real.sqrt (V x) * v.toFracSobolev.toLp x * (Real.sqrt (V x) * u.toFracSobolev.toLp x) := by
        ring

private theorem weightedPotentialForm_self_eq_norm_sq
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u u = ‖sqrtPotentialLM u‖ ^ 2 := by
  rw [weightedPotentialForm_eq_inner, real_inner_self_eq_norm_sq]

/-- Symmetry of the weighted potential bilinear form. -/
theorem weightedPotentialForm_symm (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u v = weightedPotentialForm v u := by
  rw [weightedPotentialForm_eq_inner, weightedPotentialForm_eq_inner, real_inner_comm]

@[simp] theorem weightedPotentialForm_zero_left (v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm 0 v = 0 := by simp [weightedPotentialForm_eq_inner]

@[simp] theorem weightedPotentialForm_zero_right
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u 0 = 0 := by simp [weightedPotentialForm_eq_inner]

/-- Left additivity of `weightedPotentialForm`. -/
theorem weightedPotentialForm_add_left (u v w : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm (u + v) w =
      weightedPotentialForm u w + weightedPotentialForm v w := by
  simp only [weightedPotentialForm_eq_inner, map_add, inner_add_left]

/-- Right additivity of `weightedPotentialForm`. -/
theorem weightedPotentialForm_add_right (u v w : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u (v + w) =
      weightedPotentialForm u v + weightedPotentialForm u w := by
  simp only [weightedPotentialForm_eq_inner, map_add, inner_add_right]

/-- Left negation of `weightedPotentialForm`. -/
theorem weightedPotentialForm_neg_left (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm (-u) v = -weightedPotentialForm u v := by
  simp only [weightedPotentialForm_eq_inner, map_neg, inner_neg_left]

/-- Right negation of `weightedPotentialForm`. -/
theorem weightedPotentialForm_neg_right (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u (-v) = -weightedPotentialForm u v := by
  simp only [weightedPotentialForm_eq_inner, map_neg, inner_neg_right]

/-- Left subtraction of `weightedPotentialForm`. -/
theorem weightedPotentialForm_sub_left (u v w : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm (u - v) w =
      weightedPotentialForm u w - weightedPotentialForm v w := by
  simp only [weightedPotentialForm_eq_inner, map_sub, inner_sub_left]

/-- Right subtraction of `weightedPotentialForm`. -/
theorem weightedPotentialForm_sub_right (u v w : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u (v - w) =
      weightedPotentialForm u v - weightedPotentialForm u w := by
  simp only [weightedPotentialForm_eq_inner, map_sub, inner_sub_right]

/-- Left scalar linearity of `weightedPotentialForm`. -/
theorem weightedPotentialForm_smul_left (c : ℝ)
    (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm (c • u) v = c * weightedPotentialForm u v := by
  simp only [weightedPotentialForm_eq_inner, map_smul, inner_smul_left, conj_trivial]

/-- Right scalar linearity of `weightedPotentialForm`. -/
theorem weightedPotentialForm_smul_right (c : ℝ)
    (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u (c • v) = c * weightedPotentialForm u v := by
  simp only [weightedPotentialForm_eq_inner, map_smul, inner_smul_right]

/-- Diagonal formula `weightedPotentialForm u u = ∫ x, V x * (u.toFracSobolev.toLp x)²`. -/
theorem weightedPotentialForm_self_eq (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    weightedPotentialForm u u = ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 := by
  rw [weightedPotentialForm_def]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- Nonnegativity of `weightedPotentialForm` on the diagonal. -/
theorem weightedPotentialForm_self_nonneg (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    0 ≤ weightedPotentialForm u u := by
  rw [weightedPotentialForm_self_eq_norm_sq]; exact sq_nonneg _

/-- Cauchy--Schwarz inequality for the weighted potential bilinear form. -/
theorem abs_weightedPotentialForm_le (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    |weightedPotentialForm u v| ≤
      Real.sqrt (weightedPotentialForm u u) * Real.sqrt (weightedPotentialForm v v) := by
  rw [weightedPotentialForm_eq_inner, weightedPotentialForm_self_eq_norm_sq,
    weightedPotentialForm_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-! ### Real Inner Product Space Structure -/

private theorem eq_zero_of_fracSeminormSq_eq_zero (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {w : RealFracSobolev E s} (hw : w.fracSeminormSq = 0) : w = 0 := by
  obtain ⟨S_crit, _, hS⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs hN
  have hle : (eLpNorm w.toLp (critExpENN E s) (volume : Measure E)).toReal ^ 2 ≤ 0 := by
    simpa only [hw, mul_zero] using hS w
  have htoReal : (eLpNorm w.toLp (critExpENN E s) (volume : Measure E)).toReal = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hne_top : eLpNorm w.toLp (critExpENN E s) (volume : Measure E) ≠ ⊤ :=
    (memLp_critExp hs hN w).eLpNorm_ne_top
  have heLp0 : eLpNorm w.toLp (critExpENN E s) (volume : Measure E) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right hne_top
  have hq0 : critExpENN E s ≠ 0 := (zero_lt_two.trans (two_lt_critExpENN hs hN)).ne'
  have hae0 : (w.toLp : E → ℝ) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hq0).mp heLp0
  apply RealFracSobolev.ext
  rw [toLp_zero]
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℝ 2 (volume : Measure E)).symm)

/-- The real inner product space core on `WeightedFracSobolev`:
`⟪u, v⟫_ℝ = u.toFracSobolev.fracDirichletForm v.toFracSobolev + lam * weightedPotentialForm u v`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) where
  inner u v :=
    u.toFracSobolev.fracDirichletForm v.toFracSobolev + lam * weightedPotentialForm u v
  conj_inner_symm u v := by
    simp only [conj_trivial, fracDirichletForm_symm, weightedPotentialForm_symm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact add_nonneg
      (fracSeminormSq_def u.toFracSobolev ▸ fracSeminormSq_nonneg u.toFracSobolev)
      (mul_nonneg hlam.le (weightedPotentialForm_self_nonneg u))
  definite u hu := by
    have h1 : 0 ≤ u.toFracSobolev.fracSeminormSq := fracSeminormSq_nonneg u.toFracSobolev
    have h2 : 0 ≤ lam * weightedPotentialForm u u :=
      mul_nonneg hlam.le (weightedPotentialForm_self_nonneg u)
    have hfrac0 : u.toFracSobolev.fracSeminormSq = 0 := by
      rw [← fracSeminormSq_def] at hu; linarith
    exact toFracSobolev_injective
      ((eq_zero_of_fracSeminormSq_eq_zero hs hN hfrac0).trans toFracSobolev_zero.symm)
  add_left u v w := by
    simp only [toFracSobolev_add, fracDirichletForm_add_left, weightedPotentialForm_add_left]; ring
  smul_left u v r := by
    simp only [toFracSobolev_smul, fracDirichletForm_smul_left, weightedPotentialForm_smul_left,
      conj_trivial]; ring

/-- Normed additive commutative group structure on `WeightedFracSobolev`. -/
instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedFracSobolev hs hN hV_meas hV_nn hlam) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real inner product space structure on `WeightedFracSobolev`. -/
instance instInnerProductSpace :
    InnerProductSpace ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

/-- Explicit formula for the inner product on `WeightedFracSobolev`. -/
theorem inner_eq (u v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    ⟪u, v⟫_ℝ =
      u.toFracSobolev.fracDirichletForm v.toFracSobolev + lam * weightedPotentialForm u v := by rfl

/-- Squared norm identity:
`‖u‖² = u.toFracSobolev.fracSeminormSq + lam * ∫ x, V x * (u.toFracSobolev.toLp x)²`. -/
theorem norm_sq_eq (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    ‖u‖ ^ 2 =
      u.toFracSobolev.fracSeminormSq + lam * ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, ← fracSeminormSq_def,
    weightedPotentialForm_self_eq]

/-- Squared norm in terms of `weightedPotentialForm u u`. -/
theorem norm_sq_eq_weightedPotentialForm (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    ‖u‖ ^ 2 = u.toFracSobolev.fracSeminormSq + lam * weightedPotentialForm u u := by
  rw [norm_sq_eq, weightedPotentialForm_self_eq]

/-- The homogeneous fractional seminorm squared is bounded by the weighted norm squared. -/
theorem fracSeminormSq_le_norm_sq (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    u.toFracSobolev.fracSeminormSq ≤ ‖u‖ ^ 2 := by
  nlinarith [norm_sq_eq_weightedPotentialForm u,
    mul_nonneg hlam.le (weightedPotentialForm_self_nonneg u)]

/-- The scaled potential energy `lam * weightedPotentialForm u u` is bounded by `‖u‖²`. -/
theorem lam_mul_weightedPotentialForm_self_le_norm_sq
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    lam * weightedPotentialForm u u ≤ ‖u‖ ^ 2 := by
  nlinarith [norm_sq_eq_weightedPotentialForm u, fracSeminormSq_nonneg u.toFracSobolev]

private def sqrtPotentialCLM :
    WeightedFracSobolev hs hN hV_meas hV_nn hlam →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  sqrtPotentialLM.mkContinuous (Real.sqrt lam)⁻¹ fun u ↦ by
    have hsq : ‖sqrtPotentialLM u‖ ^ 2 ≤ ((Real.sqrt lam)⁻¹ * ‖u‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le]
      have hle := lam_mul_weightedPotentialForm_self_le_norm_sq u
      rw [weightedPotentialForm_self_eq_norm_sq] at hle
      exact (le_inv_mul_iff₀ hlam).mpr hle
    exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg u))

private theorem sqrtPotentialCLM_apply (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    sqrtPotentialCLM u = sqrtPotentialLM u := by rfl

end CoreTheory

/-! ### Uniform Sobolev-to-`L²` Embedding and Hilbert Completeness -/

section EmbeddingAndCompleteness

/-- **Uniform Sobolev-to-`L²` and `H^s` embedding**: if `{x : E | V x ≤ M}` has finite Lebesgue
measure for some `M > 0`, then for every threshold `lamStar > 0` there exists `C > 0`
(independent of `lam`) such that for all `lam ≥ lamStar` (`0 < lam`) and all
`u : WeightedFracSobolev hs hN hV_meas hV_nn hlam`,
`‖u.toFracSobolev.toLp‖² ≤ C * ‖u‖²` and `‖u.toFracSobolev‖² ≤ (1 + C) * ‖u‖²`. -/
theorem exists_toLp_norm_sq_le {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {M : ℝ} (hM_pos : 0 < M) (hM_fin : volume {x : E | V x ≤ M} < ⊤)
    {lamStar : ℝ} (hlamStar : 0 < lamStar) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : 0 < lam), lamStar ≤ lam →
      ∀ u : WeightedFracSobolev hs hN hV_meas hV_nn hlam,
        ‖u.toFracSobolev.toLp‖ ^ 2 ≤ C * ‖u‖ ^ 2 ∧
          ‖u.toFracSobolev‖ ^ 2 ≤ (1 + C) * ‖u‖ ^ 2 := by
  set V₀ : E → ℝ := hV_meas.aemeasurable.mk V
  have hV₀_meas : Measurable V₀ := hV_meas.aemeasurable.measurable_mk
  have hV_ae : V =ᵐ[volume] V₀ := hV_meas.aemeasurable.ae_eq_mk
  set D₀ : Set E := {x : E | V₀ x ≤ M}
  have hD₀_meas : MeasurableSet D₀ := hV₀_meas measurableSet_Iic
  have hD₀_eq : (D₀ : Set E) =ᵐ[volume] {x : E | V x ≤ M} :=
    hV_ae.mono fun x hx ↦ by simp [D₀, hx]
  have hD₀_fin : volume D₀ < ⊤ := (measure_congr hD₀_eq).trans_lt hM_fin
  obtain ⟨C₁, _, hC₁⟩ := exists_setIntegral_sq_le_fracSeminormSq (E := E) hs hN hD₀_fin
  set C : ℝ := max C₁ (lamStar * M)⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr (mul_pos hlamStar hM_pos)) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {lam} hlam hlam_ge u ↦ ?_⟩
  have hint_sq : Integrable (fun x : E ↦ (u.toFracSobolev.toLp x) ^ 2) volume :=
    (Lp.memLp u.toFracSobolev.toLp).integrable_sq
  have hsplit : ‖u.toFracSobolev.toLp‖ ^ 2 =
      (∫ x in D₀, (u.toFracSobolev.toLp x) ^ 2) +
        ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2 := by
    rw [lp_real_norm_sq_eq_integral, ← integral_add_compl hD₀_meas hint_sq]
  have hsub_le : (∫ x in D₀, (u.toFracSobolev.toLp x) ^ 2) ≤
      C * u.toFracSobolev.fracSeminormSq :=
    (hC₁ u.toFracSobolev).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (fracSeminormSq_nonneg _))
  have hcompl_M : M * ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2 ≤
      ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 := by
    rw [← integral_const_mul]
    have hpt : ∀ᵐ x ∂(volume.restrict D₀ᶜ),
        M * (u.toFracSobolev.toLp x) ^ 2 ≤ V x * (u.toFracSobolev.toLp x) ^ 2 := by
      filter_upwards [ae_restrict_of_ae hV_ae, ae_restrict_mem hD₀_meas.compl] with x hx hxD
      have hgt : M < V x := hx.symm ▸ not_le.mp hxD
      exact mul_le_mul_of_nonneg_right hgt.le (sq_nonneg _)
    exact (integral_mono_ae (hint_sq.integrableOn.const_mul M)
      u.integrable_potential_mul_sq.integrableOn hpt).trans
      (setIntegral_le_integral u.integrable_potential_mul_sq
        (.of_forall fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _)))
  have hcompl_nn : 0 ≤ ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2 :=
    setIntegral_nonneg hD₀_meas.compl fun _ _ ↦ sq_nonneg _
  have hcompl_le : (∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2) ≤
      C * (lam * ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2) := by
    have h1 : (lamStar * M) * ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2 ≤
        lam * ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 := by
      calc (lamStar * M) * ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2
          ≤ (lam * M) * ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlam_ge hM_pos.le) hcompl_nn
        _ = lam * (M * ∫ x in D₀ᶜ, (u.toFracSobolev.toLp x) ^ 2) := by ring
        _ ≤ lam * ∫ x : E, V x * (u.toFracSobolev.toLp x) ^ 2 :=
            mul_le_mul_of_nonneg_left hcompl_M hlam.le
    have h2 := (le_inv_mul_iff₀ (mul_pos hlamStar hM_pos)).mpr h1
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg hlam.le (integral_nonneg fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _))))
  have hL2 : ‖u.toFracSobolev.toLp‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
    rw [hsplit, norm_sq_eq]; linarith
  refine ⟨hL2, ?_⟩
  rw [RealFracSobolev.norm_sq_eq]
  linarith [fracSeminormSq_le_norm_sq u]

/-- Continuous real-linear embedding `WeightedFracSobolev →L[ℝ] RealFracSobolev E s` under the
finite-sublevel-measure condition `∃ M > 0, volume {x : E | V x ≤ M} < ⊤`. -/
def toFracSobolevCLM {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {lam : ℝ} (hlam : 0 < lam) (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤) :
    WeightedFracSobolev hs hN hV_meas hV_nn hlam →L[ℝ] RealFracSobolev E s :=
  let hspec := exists_toLp_norm_sq_le hs hN hV_meas hV_nn hsub.choose_spec.1 hsub.choose_spec.2 hlam
  let C := hspec.choose
  LinearMap.mkContinuous
    { toFun := toFracSobolev
      map_add' := toFracSobolev_add
      map_smul' := toFracSobolev_smul }
    (Real.sqrt (1 + C))
    (fun u ↦ by
      have hC_pos : 0 < C := hspec.choose_spec.1
      have hsq : ‖u.toFracSobolev‖ ^ 2 ≤ (Real.sqrt (1 + C) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact (hspec.choose_spec.2 hlam le_rfl u).2
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)))

@[simp]
theorem toFracSobolevCLM_apply {s : ℝ} {hs : 0 < s} {hN : 2 * s < Module.finrank ℝ E}
    {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume} {hV_nn : ∀ x, 0 ≤ V x}
    {lam : ℝ} {hlam : 0 < lam} (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤)
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    toFracSobolevCLM hs hN hV_meas hV_nn hlam hsub u = u.toFracSobolev := by rfl

/-- **Hilbert completeness of `WeightedFracSobolev`**: under the finite-sublevel-measure condition
`∃ M > 0, volume {x : E | V x ≤ M} < ⊤`, `WeightedFracSobolev hs hN hV_meas hV_nn hlam` is a
complete real Hilbert space. -/
theorem completeSpace_of_finite_sublevel {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {lam : ℝ} (hlam : 0 < lam) (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤) :
    CompleteSpace (WeightedFracSobolev hs hN hV_meas hV_nn hlam) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let ι := toFracSobolevCLM hs hN hV_meas hV_nn hlam hsub
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete (ι.uniformContinuous.comp_cauchySeq hu)
  have htoLp : Tendsto (fun n ↦ (u n).toFracSobolev.toLp) atTop (𝓝 w₀.toLp) := by
    simpa only [Function.comp_def, ι, RealFracSobolev.toLpCLM_apply, toFracSobolevCLM_apply] using
      (RealFracSobolev.toLpCLM.continuous.tendsto w₀).comp hw₀
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete
    ((sqrtPotentialCLM (hs := hs) (hN := hN) (hV_meas := hV_meas) (hV_nn := hV_nn)
      (hlam := hlam)).uniformContinuous.comp_cauchySeq hu)
  obtain ⟨φ, hφ, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htoLp).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hg₀.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hall_sqrt : ∀ᵐ x ∂volume, ∀ k : ℕ,
      (sqrtPotentialLp (u (φ (ψ k))) : E → ℝ) x =
        Real.sqrt (V x) * (u (φ (ψ k))).toFracSobolev.toLp x :=
    ae_all_iff.mpr fun k ↦ sqrtPotentialLp_ae (u (φ (ψ k)))
  have hg₀_ae : (g₀ : E → ℝ) =ᵐ[volume] fun x : E ↦ Real.sqrt (V x) * w₀.toLp x := by
    filter_upwards [hφ_ae, hψ_ae, hall_sqrt] with x hx_w hx_g hx_eq
    have hmul : Tendsto (fun k ↦ Real.sqrt (V x) * (u (φ (ψ k))).toFracSobolev.toLp x) atTop
        (𝓝 (Real.sqrt (V x) * w₀.toLp x)) :=
      (hx_w.comp hψ.tendsto_atTop).const_mul (Real.sqrt (V x))
    exact tendsto_nhds_unique hx_g (hmul.congr fun k ↦ (hx_eq k).symm)
  have hint_w₀ : Integrable (fun x : E ↦ V x * (w₀.toLp x) ^ 2) volume := by
    refine (Lp.memLp g₀).integrable_sq.congr ?_
    filter_upwards [hg₀_ae] with x hx
    rw [hx, mul_pow, Real.sq_sqrt (hV_nn x)]
  let u₀ : WeightedFracSobolev hs hN hV_meas hV_nn hlam := ⟨w₀, hint_w₀⟩
  have hsqrt_u₀ : sqrtPotentialLM u₀ = g₀ :=
    Lp.ext ((sqrtPotentialLp_ae u₀).trans hg₀_ae.symm)
  refine ⟨u₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hsq_le : ∀ n : ℕ, ‖u n - u₀‖ ^ 2 ≤
      ‖(u n).toFracSobolev - w₀‖ ^ 2 +
        lam * ‖sqrtPotentialLM (u n) - g₀‖ ^ 2 := fun n ↦ by
    rw [norm_sq_eq_weightedPotentialForm, weightedPotentialForm_self_eq_norm_sq,
      map_sub, hsqrt_u₀, toFracSobolev_sub]
    linarith [RealFracSobolev.fracSeminormSq_le_norm_sq ((u n).toFracSobolev - w₀)]
  have hw₀_zero : Tendsto (fun n ↦ ‖(u n).toFracSobolev - w₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ι, toFracSobolevCLM_apply, zero_pow two_ne_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hw₀).pow 2
  have hg₀_zero :
      Tendsto (fun n ↦ lam * ‖sqrtPotentialLM (u n) - g₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sqrtPotentialCLM_apply, zero_pow two_ne_zero, mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hg₀).pow 2).const_mul lam
  have hsq_zero : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using hw₀_zero.add hg₀_zero)
  have hsqrt_zero : Tendsto (fun n ↦ Real.sqrt (‖u n - u₀‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  exact hsqrt_zero.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end EmbeddingAndCompleteness

/-! ### Weak Compactness, Hilbert Splitting, and Uniform `L^q` Embeddings -/

section WeakAndLpEmbeddings

variable {s : ℝ} {hs : 0 < s} {hN : 2 * s < Module.finrank ℝ E}
  {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume} {hV_nn : ∀ x, 0 ≤ V x}
  {lam : ℝ} {hlam : 0 < lam}

/-- Weak sequential compactness in `WeightedFracSobolev`: under finite sublevel measure, every
norm-bounded sequence admits a weakly convergent subsequence. -/
theorem exists_weak_tendsto_subseq (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤)
    {u : ℕ → WeightedFracSobolev hs hN hV_meas hV_nn hlam}
    (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) :
    ∃ (u₀ : WeightedFracSobolev hs hN hV_meas hV_nn hlam) (φ : ℕ → ℕ),
      StrictMono φ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ
            (WeightedFracSobolev hs hN hV_meas hV_nn hlam) (u (φ n)))
          atTop
          (𝓝 (toWeakSpace ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) u₀)) := by
  have : CompleteSpace (WeightedFracSobolev hs hN hV_meas hV_nn hlam) :=
    completeSpace_of_finite_sublevel hs hN hV_meas hV_nn hlam hsub
  obtain ⟨B, hB⟩ := hbdd
  have hcmp : IsCompact (toWeakSpace ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) ''
      closedBall (0 : WeightedFracSobolev hs hN hV_meas hV_nn hlam) B) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 B
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
    (x := fun n ↦ toWeakSpace ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) (u n))
    (fun n ↦ ⟨u n, mem_closedBall_zero_iff.mpr (hB n), rfl⟩)
  exact ⟨u₀, φ, hφ, hlim⟩

/-- Weak convergence in `WeightedFracSobolev` implies weak convergence of `toFracSobolev` in
`RealFracSobolev E s` under finite sublevel measure. -/
theorem tendsto_weak_toFracSobolev (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤)
    {u : ℕ → WeightedFracSobolev hs hN hV_meas hV_nn hlam}
    {u₀ : WeightedFracSobolev hs hN hV_meas hV_nn hlam}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (WeightedFracSobolev hs hN hV_meas hV_nn hlam) (u n))
      atTop
      (𝓝 (toWeakSpace ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (RealFracSobolev E s) (u n).toFracSobolev) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) u₀.toFracSobolev)) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply, toFracSobolevCLM_apply] using
    hw (f.comp (toFracSobolevCLM hs hN hV_meas hV_nn hlam hsub))

/-- Weak Hilbert norm splitting in `WeightedFracSobolev`: if `w_n ⇀ w`, then
`‖w_n‖² - ‖w_n - w‖² → ‖w‖²`. -/
theorem tendsto_norm_sq_sub_of_weak
    {w : ℕ → WeightedFracSobolev hs hN hV_meas hV_nn hlam}
    {w₀ : WeightedFracSobolev hs hN hV_meas hV_nn hlam}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
        (WeightedFracSobolev hs hN hV_meas hV_nn hlam) (w n))
      atTop
      (𝓝 (toWeakSpace ℝ (WeightedFracSobolev hs hN hV_meas hV_nn hlam) w₀))) :
    Tendsto (fun n ↦ ‖w n‖ ^ 2 - ‖w n - w₀‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) := by
  have hinner : Tendsto (fun n ↦ ⟪w n, w₀⟫_ℝ) atTop (𝓝 ⟪w₀, w₀⟫_ℝ) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ w₀)
  have heq : (fun n ↦ ‖w n‖ ^ 2 - ‖w n - w₀‖ ^ 2) =
      fun n ↦ 2 * ⟪w n, w₀⟫_ℝ - ‖w₀‖ ^ 2 := by
    funext n; rw [norm_sub_sq_real]; ring
  rw [heq]
  have hlim := (hinner.const_mul 2).sub (tendsto_const_nhds (x := ‖w₀‖ ^ 2))
  rwa [real_inner_self_eq_norm_sq,
    show 2 * ‖w₀‖ ^ 2 - ‖w₀‖ ^ 2 = ‖w₀‖ ^ 2 by ring] at hlim

/-- Continuous real-linear Sobolev embedding
`WeightedFracSobolev →L[ℝ] Lp ℝ (ENNReal.ofReal q) volume` for `2 ≤ q ≤ critExp E s` under
finite sublevel measure. -/
def toLpQCLM (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x) (hlam : 0 < lam)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) [Fact (1 ≤ ENNReal.ofReal q)]
    (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤) :
    WeightedFracSobolev hs hN hV_meas hV_nn hlam →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  (RealFracSobolev.toLpQCLM hs hN hq2 hqr).comp
    (toFracSobolevCLM hs hN hV_meas hV_nn hlam hsub)

@[simp]
theorem toLpQCLM_apply {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤)
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    toLpQCLM hs hN hV_meas hV_nn hlam hq2 hqr hsub u =
      RealFracSobolev.toLpQCLM hs hN hq2 hqr u.toFracSobolev := by rfl

/-- The `L^q` embedding `toLpQCLM` agrees almost everywhere with `u.toFracSobolev.toLp`. -/
theorem toLpQCLM_ae {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s)
    [Fact (1 ≤ ENNReal.ofReal q)] (hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤)
    (u : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    (toLpQCLM hs hN hV_meas hV_nn hlam hq2 hqr hsub u : E → ℝ) =ᵐ[volume]
      u.toFracSobolev.toLp :=
  RealFracSobolev.toLpQCLM_ae hs hN hq2 hqr u.toFracSobolev

/-- Uniform `λ`-independent `L^q` embedding bound (`2 ≤ q ≤ critExp E s`): given `M > 0` with
`volume {x : E | V x ≤ M} < ⊤` and `lamStar > 0`, there exists `C > 0` independent of `lam` such
that for all `lam ≥ lamStar` (`0 < lam`) and all `u : WeightedFracSobolev`,
`eLpNorm u.toFracSobolev.toLp (ofReal q) volume ≤ ofReal C * ofReal ‖u‖`. -/
theorem exists_eLpNorm_le_mul_norm (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {M : ℝ} (hM_pos : 0 < M) (hM_fin : volume {x : E | V x ≤ M} < ⊤)
    {lamStar : ℝ} (hlamStar : 0 < lamStar)
    {q : ℝ} (hq2 : 2 ≤ q) (hqr : q ≤ critExp E s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ} (hlam : 0 < lam), lamStar ≤ lam →
      ∀ u : WeightedFracSobolev hs hN hV_meas hV_nn hlam,
        eLpNorm u.toFracSobolev.toLp (ENNReal.ofReal q) (volume : Measure E) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C_q, hCq_pos, hCq⟩ :=
    RealFracSobolev.exists_eLpNorm_le_mul_norm (E := E) hs hN hq2 hqr
  obtain ⟨C_emb, hCe_pos, hCe⟩ :=
    exists_toLp_norm_sq_le hs hN hV_meas hV_nn hM_pos hM_fin hlamStar
  refine ⟨C_q * Real.sqrt (1 + C_emb), by positivity, fun {lam} hlam hlam_ge u ↦ ?_⟩
  have hnorm : ‖u.toFracSobolev‖ ≤ Real.sqrt (1 + C_emb) * ‖u‖ := by
    have hsq : ‖u.toFracSobolev‖ ^ 2 ≤ (Real.sqrt (1 + C_emb) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (hCe hlam hlam_ge u).2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  calc eLpNorm u.toFracSobolev.toLp (ENNReal.ofReal q) (volume : Measure E)
      ≤ ENNReal.ofReal C_q * ENNReal.ofReal ‖u.toFracSobolev‖ := hCq u.toFracSobolev
    _ ≤ ENNReal.ofReal C_q * ENNReal.ofReal (Real.sqrt (1 + C_emb) * ‖u‖) := by gcongr
    _ = ENNReal.ofReal (C_q * Real.sqrt (1 + C_emb)) * ENNReal.ofReal ‖u‖ := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hCq_pos.le, mul_assoc]

end WeakAndLpEmbeddings

end WeightedFracSobolev

/-! ### Part 2: Closed Zero-Outside Subspace and Potential-Well Inclusion -/

section ZeroOutsideSubspace

variable (E) in
/-- The real linear subspace
`{u : RealFracSobolev E s | ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0}`
of fractional Sobolev functions vanishing almost everywhere outside `Ω : Set E`. -/
def zeroOutsideSubmodule (s : ℝ) (Ω : Set E) : Submodule ℝ (RealFracSobolev E s) where
  carrier := {u : RealFracSobolev E s | ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx _
    rw [toLp_zero, hx, Pi.zero_apply]
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, Lp.coeFn_add u.toLp v.toLp] with x hux hvx hadd hxΩ
    rw [toLp_add, hadd, Pi.add_apply, hux hxΩ, hvx hxΩ, add_zero]
  smul_mem' c {u} hu := by
    filter_upwards [hu, Lp.coeFn_smul c u.toLp] with x hux hsmul hxΩ
    rw [toLp_smul, hsmul, Pi.smul_apply, hux hxΩ, smul_zero]

@[simp, grind =]
theorem mem_zeroOutsideSubmodule_iff {s : ℝ} {Ω : Set E} {u : RealFracSobolev E s} :
    u ∈ zeroOutsideSubmodule E s Ω ↔ ∀ᵐ x ∂volume, x ∉ Ω → u.toLp x = 0 :=
  Iff.rfl

/-- `zeroOutsideSubmodule E s Ω` is a closed subspace of `RealFracSobolev E s` for every `s : ℝ`
and `Ω : Set E`. -/
theorem isClosed_zeroOutsideSubmodule (s : ℝ) (Ω : Set E) :
    IsClosed (zeroOutsideSubmodule E s Ω : Set (RealFracSobolev E s)) := by
  refine IsSeqClosed.isClosed fun u u₀ hu hlim ↦ ?_
  rw [SetLike.mem_coe, mem_zeroOutsideSubmodule_iff]
  have htoLp : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 u₀.toLp) := by
    simpa only [Function.comp_def, RealFracSobolev.toLpCLM_apply] using
      (RealFracSobolev.toLpCLM.continuous.tendsto u₀).comp hlim
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htoLp).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ, x ∉ Ω → (u (φ k)).toLp x = 0 :=
    ae_all_iff.mpr fun k ↦ mem_zeroOutsideSubmodule_iff.mp (hu (φ k))
  filter_upwards [hφ_ae, hall] with x hx_lim hx_zero hxΩ
  exact tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr fun k ↦ (hx_zero k hxΩ).symm)

/-- As a closed subspace of the complete Hilbert space `RealFracSobolev E s`,
`zeroOutsideSubmodule E s Ω` is complete. -/
instance instCompleteSpace_zeroOutsideSubmodule (s : ℝ) (Ω : Set E) :
    CompleteSpace (zeroOutsideSubmodule E s Ω) :=
  have : IsClosed (zeroOutsideSubmodule E s Ω : Set (RealFracSobolev E s)) :=
    isClosed_zeroOutsideSubmodule s Ω
  IsClosed.completeSpace_coe

/-- Every nonempty open set `Ω ⊆ E` supports a nonzero element in `zeroOutsideSubmodule E s Ω`. -/
theorem exists_nonzero_mem_zeroOutsideSubmodule {s : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) :
    ∃ u ∈ zeroOutsideSubmodule E s Ω, u ≠ 0 := by
  obtain ⟨u, hu_ne, -, hu_out, -⟩ := exists_nonzero_supported_in_open (s := s) hΩ hne
  refine ⟨u, mem_zeroOutsideSubmodule_iff.mpr ?_, hu_ne⟩
  simpa only [coe_apply] using hu_out

/-- Pointwise absolute value preserves `zeroOutsideSubmodule E s Ω` for `0 < s < 1`. -/
theorem abs_mem_zeroOutsideSubmodule {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E}
    {u : RealFracSobolev E s} (hu : u ∈ zeroOutsideSubmodule E s Ω) :
    TauCeti.RealFracSobolev.abs hs₀ hs₁ u ∈ zeroOutsideSubmodule E s Ω := by
  rw [mem_zeroOutsideSubmodule_iff] at hu ⊢
  filter_upwards [TauCeti.RealFracSobolev.abs_toLp_ae hs₀ hs₁ u, hu] with x habs hux hxΩ
  rw [habs, hux hxΩ, abs_zero]

/-- **Fractional Poincaré inequality on `zeroOutsideSubmodule`**: for `0 < s`, `2 * s < dim E`,
and any set `Ω ⊆ E` of finite Lebesgue measure `volume Ω < ⊤`, there exists `C > 0` such that
`‖u‖² ≤ C * u.fracSeminormSq` for all `u ∈ zeroOutsideSubmodule E s Ω`. -/
theorem exists_norm_sq_le_fracSeminormSq_on_zeroOutside {s : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) {Ω : Set E} (hΩ_fin : volume Ω < ⊤) :
    ∃ C > 0, ∀ u ∈ zeroOutsideSubmodule E s Ω, ‖u‖ ^ 2 ≤ C * u.fracSeminormSq := by
  set Ω' : Set E := toMeasurable volume Ω
  have hΩ'_meas : MeasurableSet Ω' := measurableSet_toMeasurable volume Ω
  have hΩ'_sub : Ω ⊆ Ω' := subset_toMeasurable volume Ω
  have hΩ'_fin : volume Ω' < ⊤ := (measure_toMeasurable Ω).trans_lt hΩ_fin
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_setIntegral_sq_le_fracSeminormSq (E := E) hs hN hΩ'_fin
  refine ⟨1 + C₀, by linarith, fun u hu ↦ ?_⟩
  have hint_sq : Integrable (fun x : E ↦ (u.toLp x) ^ 2) volume := (Lp.memLp u.toLp).integrable_sq
  have hcompl_zero : ∫ x in Ω'ᶜ, (u.toLp x) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [mem_zeroOutsideSubmodule_iff.mp hu] with x hux hxΩ'
    rw [hux fun h ↦ hxΩ' (hΩ'_sub h), zero_pow two_ne_zero]
  have hL2_eq : ‖u.toLp‖ ^ 2 = ∫ x in Ω', (u.toLp x) ^ 2 := by
    rw [lp_real_norm_sq_eq_integral, ← integral_add_compl hΩ'_meas hint_sq,
      hcompl_zero, add_zero]
  rw [RealFracSobolev.norm_sq_eq, hL2_eq]
  linarith [hC₀ u]

private theorem ae_potential_mul_eq_zero {s : ℝ} {V : E → ℝ} {Ω : Set E}
    (hV_Ω : ∀ x ∈ Ω, V x = 0) {u : RealFracSobolev E s}
    (hu : u ∈ zeroOutsideSubmodule E s Ω) (f : E → ℝ) :
    (fun x : E ↦ V x * u.toLp x * f x) =ᵐ[volume] 0 := by
  filter_upwards [mem_zeroOutsideSubmodule_iff.mp hu] with x hux
  by_cases hxΩ : x ∈ Ω <;> simp [hV_Ω, hux, hxΩ]

private theorem integrable_potential_of_mem_zeroOutside {s : ℝ}
    {V : E → ℝ} {Ω : Set E} (hV_Ω : ∀ x ∈ Ω, V x = 0)
    {u : RealFracSobolev E s} (hu : u ∈ zeroOutsideSubmodule E s Ω) :
    Integrable (fun x : E ↦ V x * (u.toLp x) ^ 2) volume := by
  refine (integrable_zero E ℝ volume).congr ?_
  filter_upwards [ae_potential_mul_eq_zero hV_Ω hu u.toLp] with x hx
  simpa only [Pi.zero_apply, sq, mul_assoc] using hx.symm

/-- When the potential `V` vanishes on `Ω`, every element of `zeroOutsideSubmodule E s Ω` embeds
via a continuous real-linear map into `WeightedFracSobolev` with norm squared equal to its
homogeneous fractional seminorm squared. -/
def ofZeroOutside {s : ℝ} (hs : 0 < s) (hN : 2 * s < Module.finrank ℝ E)
    {V : E → ℝ} (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x)
    {lam : ℝ} (hlam : 0 < lam) {Ω : Set E} (hV_Ω : ∀ x ∈ Ω, V x = 0) :
    zeroOutsideSubmodule E s Ω →L[ℝ] WeightedFracSobolev hs hN hV_meas hV_nn hlam :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, by exact integrable_potential_of_mem_zeroOutside hV_Ω u.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      let w : WeightedFracSobolev hs hN hV_meas hV_nn hlam :=
        ⟨u.val, integrable_potential_of_mem_zeroOutside hV_Ω u.property⟩
      change ‖w‖ ≤ 1 * ‖u‖
      have hpot0 : ∫ x : E, V x * (u.val.toLp x) ^ 2 = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_potential_mul_eq_zero hV_Ω u.property u.val.toLp] with x hx
        simpa only [Pi.zero_apply, sq, mul_assoc] using hx
      have hsq : ‖w‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
        rw [WeightedFracSobolev.norm_sq_eq, hpot0, mul_zero, add_zero, one_mul]
        exact RealFracSobolev.fracSeminormSq_le_norm_sq u.val
      exact le_of_sq_le_sq hsq (by positivity))

section OfZeroOutside

variable {s : ℝ} {hs : 0 < s} {hN : 2 * s < Module.finrank ℝ E}
  {V : E → ℝ} {hV_meas : AEStronglyMeasurable V volume} {hV_nn : ∀ x, 0 ≤ V x}
  {lam : ℝ} {hlam : 0 < lam} {Ω : Set E} {hV_Ω : ∀ x ∈ Ω, V x = 0}

@[simp]
theorem toFracSobolev_ofZeroOutside (u : zeroOutsideSubmodule E s Ω) :
    (ofZeroOutside hs hN hV_meas hV_nn hlam hV_Ω u).toFracSobolev = u.val := by rfl

/-- The weighted potential bilinear form vanishes whenever its left argument comes from
`ofZeroOutside` on the zero-locus `Ω` of `V`. -/
@[simp]
theorem weightedPotentialForm_ofZeroOutside_eq_zero (u : zeroOutsideSubmodule E s Ω)
    (v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    WeightedFracSobolev.weightedPotentialForm
      (ofZeroOutside hs hN hV_meas hV_nn hlam hV_Ω u) v = 0 := by
  rw [WeightedFracSobolev.weightedPotentialForm_def, toFracSobolev_ofZeroOutside]
  exact integral_eq_zero_of_ae (ae_potential_mul_eq_zero hV_Ω u.property v.toFracSobolev.toLp)

/-- The weighted potential bilinear form vanishes whenever its right argument comes from
`ofZeroOutside` on the zero-locus `Ω` of `V`. -/
theorem weightedPotentialForm_ofZeroOutside_right
    (v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) (u : zeroOutsideSubmodule E s Ω) :
    WeightedFracSobolev.weightedPotentialForm v
      (ofZeroOutside hs hN hV_meas hV_nn hlam hV_Ω u) = 0 := by
  rw [WeightedFracSobolev.weightedPotentialForm_symm, weightedPotentialForm_ofZeroOutside_eq_zero]

/-- Pairing `ofZeroOutside u` on the left in `WeightedFracSobolev` reduces to the homogeneous
fractional Dirichlet form `u.1.fracDirichletForm v.toFracSobolev`. -/
@[simp]
theorem inner_ofZeroOutside_left (u : zeroOutsideSubmodule E s Ω)
    (v : WeightedFracSobolev hs hN hV_meas hV_nn hlam) :
    ⟪ofZeroOutside hs hN hV_meas hV_nn hlam hV_Ω u, v⟫_ℝ =
      u.val.fracDirichletForm v.toFracSobolev := by
  rw [WeightedFracSobolev.inner_eq, weightedPotentialForm_ofZeroOutside_eq_zero,
    mul_zero, add_zero, toFracSobolev_ofZeroOutside]

/-- On `zeroOutsideSubmodule E s Ω`, the `WeightedFracSobolev` norm squared of `ofZeroOutside u`
equals the homogeneous fractional seminorm squared `u.1.fracSeminormSq`. -/
@[simp]
theorem norm_sq_ofZeroOutside (u : zeroOutsideSubmodule E s Ω) :
    ‖ofZeroOutside hs hN hV_meas hV_nn hlam hV_Ω u‖ ^ 2 = u.val.fracSeminormSq := by
  rw [WeightedFracSobolev.norm_sq_eq_weightedPotentialForm,
    weightedPotentialForm_ofZeroOutside_eq_zero, mul_zero, add_zero, toFracSobolev_ofZeroOutside]

end OfZeroOutside

end ZeroOutsideSubspace

/-! ### Part 3: Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem exists_unit_vec [Nontrivial E] : ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem five_halves_lt_norm_of_mem_shifted_ball {e x : E} (he : ‖e‖ = 1)
    (hx : x ∈ ball ((3 : ℝ) • e) (1 / 2)) : (5 / 2 : ℝ) < ‖x‖ := by
  have hdist : ‖x - (3 : ℝ) • e‖ < 1 / 2 := by simpa [mem_ball, dist_eq_norm] using hx
  have htri : ‖(3 : ℝ) • e‖ - ‖(3 : ℝ) • e - x‖ ≤ ‖x‖ := by
    simpa only [sub_sub_cancel] using norm_sub_norm_le ((3 : ℝ) • e) ((3 : ℝ) • e - x)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one, norm_sub_rev] at htri
  linarith

/-- **Negative witness for `zeroOutsideSubmodule`**: on any nontrivial finite-dimensional real
inner product space `E` and for any `s : ℝ`, there exists a nonzero smooth bump element
`u : RealFracSobolev E s` supported in `ball (3 • e) 1` (`‖e‖ = 1`) that does **not** belong to
`zeroOutsideSubmodule E s (ball 0 1)`. -/
theorem exists_not_mem_zeroOutsideSubmodule_ball [Nontrivial E] (s : ℝ) :
    ∃ u : RealFracSobolev E s, u ≠ 0 ∧ u ∉ zeroOutsideSubmodule E s (ball (0 : E) 1) := by
  obtain ⟨e, he⟩ := exists_unit_vec (E := E)
  let b : ContDiffBump ((3 : ℝ) • e) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let u : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hae : u.toLp =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hnot_mem : u ∉ zeroOutsideSubmodule E s (ball (0 : E) 1) := by
    intro hmem
    rw [mem_zeroOutsideSubmodule_iff] at hmem
    have hnull : ∀ᵐ x ∂volume, x ∉ ball ((3 : ℝ) • e) (1 / 2) := by
      filter_upwards [hae, hmem] with x hbx hux hx_in
      have hnorm_gt := five_halves_lt_norm_of_mem_shifted_ball he hx_in
      have hx_out : x ∉ ball (0 : E) 1 := by
        simp only [mem_ball, dist_zero_right, not_lt]; linarith
      have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx_in)
      linarith [hbx.symm.trans (hux hx_out)]
    have hmeas0 : volume (ball ((3 : ℝ) • e) (1 / 2)) = 0 := by
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    exact (measure_ball_pos volume ((3 : ℝ) • e) (by norm_num)).ne' hmeas0
  refine ⟨u, fun h0 ↦ hnot_mem (h0 ▸ (zeroOutsideSubmodule E s (ball (0 : E) 1)).zero_mem),
    hnot_mem⟩

/-- **Active confining potential-well witness**: for any `E`, `0 < s` with `2 * s < dim E`, and
`0 < lam`, the continuous confining potential `V x = max (‖x‖ - 1) 0` satisfies all hypotheses
of `WeightedFracSobolev`, `completeSpace_of_finite_sublevel`, and `ofZeroOutside` on
`ball (0 : E) 1`, and `WeightedFracSobolev` contains both a nonzero potential-well mode
(`weightedPotentialForm = 0`) and an exterior mode with strictly positive potential energy
(`0 < weightedPotentialForm`). -/
theorem exists_confining_potential_witness {s : ℝ} (hs : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (V : E → ℝ) (hV_meas : AEStronglyMeasurable V volume) (hV_nn : ∀ x, 0 ≤ V x),
      (∀ x ∈ ball (0 : E) 1, V x = 0) ∧
      (∃ M > 0, volume {x : E | V x ≤ M} < ⊤) ∧
      (∃ w₀ : WeightedFracSobolev hs hN hV_meas hV_nn hlam,
        w₀ ≠ 0 ∧ WeightedFracSobolev.weightedPotentialForm w₀ w₀ = 0) ∧
      (∃ w₁ : WeightedFracSobolev hs hN hV_meas hV_nn hlam,
        0 < WeightedFracSobolev.weightedPotentialForm w₁ w₁) := by
  have hN_pos : 0 < Module.finrank ℝ E := by
    exact_mod_cast (by linarith : (0 : ℝ) < Module.finrank ℝ E)
  have : Nontrivial E := Module.finrank_pos_iff.mp hN_pos
  let V : E → ℝ := fun x ↦ max (‖x‖ - 1) 0
  have hV_cont : Continuous V := (continuous_norm.sub continuous_const).max continuous_const
  have hV_meas : AEStronglyMeasurable V volume := hV_cont.aestronglyMeasurable
  have hV_nn : ∀ x : E, 0 ≤ V x := fun _ ↦ le_max_right _ _
  have hV_ball : ∀ x ∈ ball (0 : E) 1, V x = 0 := fun x hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    exact max_eq_right (by linarith)
  have hsub : ∃ M > 0, volume {x : E | V x ≤ M} < ⊤ := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hinc : {x : E | V x ≤ 1} ⊆ closedBall (0 : E) 2 := fun x hx ↦ by
      have hle : ‖x‖ - 1 ≤ 1 := (le_max_left (‖x‖ - 1) 0).trans hx
      rw [mem_closedBall, dist_zero_right]; linarith
    exact (measure_mono hinc).trans_lt measure_closedBall_lt_top
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := exists_nonzero_mem_zeroOutsideSubmodule (s := s)
    (isOpen_ball (x := (0 : E)) (ε := 1)) (nonempty_ball.mpr zero_lt_one)
  let w₀ := ofZeroOutside hs hN hV_meas hV_nn hlam hV_ball ⟨u₀, hu₀_mem⟩
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hu₀_ne (congrArg WeightedFracSobolev.toFracSobolev h0)
  have hw₀_pot : WeightedFracSobolev.weightedPotentialForm w₀ w₀ = 0 :=
    weightedPotentialForm_ofZeroOutside_eq_zero ⟨u₀, hu₀_mem⟩ w₀
  obtain ⟨e, he⟩ := exists_unit_vec (E := E)
  let b : ContDiffBump ((3 : ℝ) • e) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let u₁ : RealFracSobolev E s := ofCompactSupport b.contDiff b.hasCompactSupport
  have hae₁ : u₁.toLp =ᵐ[volume] b := ofCompactSupport_toLp_ae b.contDiff b.hasCompactSupport
  have hint_b : Integrable (fun x : E ↦ V x * (b x) ^ 2) volume :=
    (hV_cont.mul (b.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (b.hasCompactSupport.comp_left (zero_pow two_ne_zero)))
  have hint_u₁ : Integrable (fun x : E ↦ V x * (u₁.toLp x) ^ 2) volume :=
    hint_b.congr (hae₁.symm.mono fun x hx ↦ congrArg (fun t ↦ V x * t ^ 2) hx)
  let w₁ : WeightedFracSobolev hs hN hV_meas hV_nn hlam := ⟨u₁, hint_u₁⟩
  have hw₁_pot : 0 < WeightedFracSobolev.weightedPotentialForm w₁ w₁ := by
    rw [WeightedFracSobolev.weightedPotentialForm_self_eq,
      integral_congr_ae (hae₁.mono fun x hx ↦ congrArg (fun t ↦ V x * t ^ 2) hx)]
    set B := ball ((3 : ℝ) • e) (1 / 2)
    have hB_pos : (0 : ℝ) < volume.real B :=
      ENNReal.toReal_pos (measure_ball_pos volume ((3 : ℝ) • e) (by norm_num)).ne'
        measure_ball_lt_top.ne
    refine (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hB_pos).trans_le ?_
    calc (3 / 2 : ℝ) * volume.real B
        = ∫ _ in B, (3 / 2 : ℝ) := by simp [mul_comm]
      _ ≤ ∫ x in B, V x * (b x) ^ 2 := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            hint_b.integrableOn isOpen_ball.measurableSet fun x hx ↦ ?_
          have hnorm_gt := five_halves_lt_norm_of_mem_shifted_ball he hx
          have hb1 : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
          rw [hb1, one_pow, mul_one]
          exact le_trans (by linarith) (le_max_left (‖x‖ - 1) 0)
      _ ≤ ∫ x : E, V x * (b x) ^ 2 :=
          setIntegral_le_integral hint_b (.of_forall fun x ↦ mul_nonneg (hV_nn x) (sq_nonneg _))
  exact ⟨V, hV_meas, hV_nn, hV_ball, hsub,
    ⟨w₀, hw₀_ne, hw₀_pot⟩, ⟨w₁, hw₁_pot⟩⟩

end Witnesses

end PaperLib.RealFracSobolev
