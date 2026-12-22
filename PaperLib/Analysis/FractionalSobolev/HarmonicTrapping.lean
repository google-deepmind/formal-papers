module

public import PaperLib.Analysis.FractionalSobolev.Gagliardo
public import PaperLib.Analysis.FractionalSobolev.MixedOperator
public import PaperLib.Analysis.FractionalSobolev.TrappingCompactness
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Fractional Schrödinger Operators and NLS Carriers under Harmonic Trapping

For a nontrivial finite-dimensional real inner product space `E` equipped with Lebesgue measure
and fractional order `0 < s`, this module develops the variational, spectral, and dynamical
carriers for `(-Δ)^s + ‖x‖²` and the focusing fractional nonlinear Schrödinger (NLS) equation:
1. `HarmonicFracSobolev E hs`, unified modulus contraction `absLeOne` / `harmonicAbs` (`0 < s ≤ 1`),
   and compact subcritical `L^q` embedding `harmonicToLpQCLM` (`2 ≤ q < 2^*_s`).
2. Principal eigenvalue `harmonicFirstEigenvalue E hs > 0`, principal eigenfunction attainment,
   and coercivity of `harmonicShiftedFormCLM hs lam` for `lam < harmonicFirstEigenvalue E hs`.
3. Stationary ground-state, Pohožaev, Morse-index-`1`, and nondegeneracy predicates, together with
   `ComplexHarmonicFracSobolev E hs`, `IsHarmonicFracNLSSolutionOn`, orbital stability/instability,
   standing-wave global solutions, and exclusion of discontinuous jump trajectories.

## Main declarations

* `PaperLib.RealFracSobolev.HarmonicFracSobolev`, `harmonicKineticEnergy`,
  `harmonicPotentialEnergy`, `harmonicMass`, `harmonicSchrodingerForm`,
  `harmonicSchrodingerEnergy`, `harmonicAbs`, `IsHarmonicSobolevSubcritical`, `harmonicToLpQCLM`,
  `isCompactOperator_harmonicToLpQCLM`.
* `PaperLib.RealFracSobolev.harmonicFirstEigenvalue`, `harmonicFirstEigenvalue_pos`,
  `exists_harmonicPrincipalEigenfunction`, `harmonicShiftedFormCLM`,
  `isCoercive_harmonicShiftedFormCLM`.
* `PaperLib.RealFracSobolev.IsHarmonicWeakSolution`, `IsHarmonicGroundState`,
  `IsPositiveHarmonicGroundState`, `HarmonicPohozaevIdentity`, `HasHarmonicMorseIndexOne`,
  `IsHarmonicNondegenerate`.
* `PaperLib.RealFracSobolev.ComplexHarmonicFracSobolev`, `IsHarmonicFracNLSSolutionOn`,
  `IsHarmonicOrbitallyStable`, `IsHarmonicOrbitallyUnstable`,
  `standingWave_isHarmonicFracNLSSolutionOn`, `not_isHarmonicFracNLSSolutionOn_jump_to_zero`.

## References

* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib.RealFracSobolev

/-! ### 1. Harmonic Potential and Dimension-Free Harmonic Energy Space -/

section HarmonicPotential

/-- Quadratic harmonic trapping potential `V(x) = ‖x‖²` on `E`. -/
def harmonicPot (E : Type*) [Norm E] (x : E) : ℝ := ‖x‖ ^ 2
@[simp]
theorem harmonicPot_apply {E : Type*} [Norm E] (x : E) : harmonicPot E x = ‖x‖ ^ 2 := rfl
/-- `harmonicPot E` is pointwise nonnegative. -/
theorem harmonicPot_nonneg {E : Type*} [Norm E] (x : E) : 0 ≤ harmonicPot E x := sq_nonneg ‖x‖

/-- `harmonicPot E` is a.e.-strongly measurable with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_harmonicPot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    AEStronglyMeasurable (harmonicPot E) volume :=
  (continuous_norm.pow 2).aestronglyMeasurable

/-- On any seminormed group `E`, `harmonicPot E` tends to `+∞` along `cobounded E`. -/
theorem tendsto_harmonicPot_cobounded {E : Type*} [SeminormedAddCommGroup E] :
    Tendsto (harmonicPot E) (cobounded E) atTop :=
  (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop

end HarmonicPotential

section HarmonicSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Dimension-free harmonic fractional Sobolev Hilbert space `H^s(E) ∩ L²(E, ‖x‖² dx)` (`0 < s`). -/
abbrev HarmonicFracSobolev {s : ℝ} (hs : 0 < s) :=
  InhomogFracSobolev (E := E) hs aestronglyMeasurable_harmonicPot harmonicPot_nonneg

variable {s : ℝ} {hs : 0 < s}

/-- Homogeneous fractional kinetic energy `∫ (2π‖ξ‖)^{2s} ‖𝓕 u(ξ)‖² dξ`. -/
def harmonicKineticEnergy (u : HarmonicFracSobolev E hs) : ℝ := u.toFracSobolev.fracSeminormSq
theorem harmonicKineticEnergy_def (u : HarmonicFracSobolev E hs) :
    harmonicKineticEnergy u = u.toFracSobolev.fracSeminormSq := rfl
/-- Harmonic potential energy `∫ ‖x‖² (u x)² dx`. -/
def harmonicPotentialEnergy (u : HarmonicFracSobolev E hs) : ℝ :=
  ∫ x : E, ‖x‖ ^ 2 * (u.toFracSobolev.toLp x) ^ 2
theorem harmonicPotentialEnergy_def (u : HarmonicFracSobolev E hs) :
    harmonicPotentialEnergy u = ∫ x : E, ‖x‖ ^ 2 * (u.toFracSobolev.toLp x) ^ 2 := rfl
/-- `L²` mass `∫ (u x)² dx`. -/
def harmonicMass (u : HarmonicFracSobolev E hs) : ℝ := ∫ x : E, (u.toFracSobolev.toLp x) ^ 2

/-- Symmetric bilinear form of `(-Δ)^s + ‖x‖²` on `HarmonicFracSobolev E hs`. -/
def harmonicSchrodingerForm (u v : HarmonicFracSobolev E hs) : ℝ :=
  u.toFracSobolev.fracDirichletForm v.toFracSobolev +
    ∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x

/-- Total linear Schrödinger quadratic energy `harmonicKineticEnergy u + harmonicPotentialEnergy u`.
-/
def harmonicSchrodingerEnergy (u : HarmonicFracSobolev E hs) : ℝ :=
  harmonicKineticEnergy u + harmonicPotentialEnergy u
theorem harmonicSchrodingerEnergy_def (u : HarmonicFracSobolev E hs) :
    harmonicSchrodingerEnergy u = harmonicKineticEnergy u + harmonicPotentialEnergy u := rfl
theorem harmonicMass_eq_norm_toLp_sq (u : HarmonicFracSobolev E hs) :
    harmonicMass u = ‖u.toFracSobolev.toLp‖ ^ 2 := by
  rw [harmonicMass, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
theorem harmonicMass_eq_inner_self (u : HarmonicFracSobolev E hs) :
    harmonicMass u = ⟪u.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ := by
  rw [harmonicMass_eq_norm_toLp_sq, real_inner_self_eq_norm_sq]
theorem inner_toLp_eq_integral (u v : HarmonicFracSobolev E hs) :
    ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ =
      ∫ x : E, u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
theorem norm_sq_eq_harmonic (u : HarmonicFracSobolev E hs) :
    ‖u‖ ^ 2 = harmonicKineticEnergy u + harmonicPotentialEnergy u + harmonicMass u := by
  rw [InhomogFracSobolev.norm_sq_eq_split, harmonicKineticEnergy, harmonicPotentialEnergy,
    harmonicMass_eq_norm_toLp_sq]
  rfl
theorem norm_sq_eq_schrodingerEnergy_add_mass (u : HarmonicFracSobolev E hs) :
    ‖u‖ ^ 2 = harmonicSchrodingerEnergy u + harmonicMass u := by
  rw [norm_sq_eq_harmonic, harmonicSchrodingerEnergy]
theorem inner_eq_harmonicSchrodingerForm_add (u v : HarmonicFracSobolev E hs) :
    ⟪u, v⟫_ℝ = harmonicSchrodingerForm u v + ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ :=
  rfl
@[simp]
theorem harmonicSchrodingerForm_self (u : HarmonicFracSobolev E hs) :
    harmonicSchrodingerForm u u = harmonicSchrodingerEnergy u := by
  rw [harmonicSchrodingerForm, harmonicSchrodingerEnergy, harmonicKineticEnergy,
    harmonicPotentialEnergy, ← RealFracSobolev.fracSeminormSq_def]
  congr 1
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
theorem harmonicSchrodingerForm_symm (u v : HarmonicFracSobolev E hs) :
    harmonicSchrodingerForm u v = harmonicSchrodingerForm v u := by
  have h1 := inner_eq_harmonicSchrodingerForm_add u v
  have h2 := inner_eq_harmonicSchrodingerForm_add v u
  linarith [real_inner_comm u v, real_inner_comm u.toFracSobolev.toLp v.toFracSobolev.toLp]
theorem harmonicKineticEnergy_nonneg (u : HarmonicFracSobolev E hs) :
    0 ≤ harmonicKineticEnergy u :=
  RealFracSobolev.fracSeminormSq_nonneg u.toFracSobolev
theorem harmonicPotentialEnergy_nonneg (u : HarmonicFracSobolev E hs) :
    0 ≤ harmonicPotentialEnergy u :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg _)
theorem harmonicMass_nonneg (u : HarmonicFracSobolev E hs) : 0 ≤ harmonicMass u := by
  rw [harmonicMass_eq_norm_toLp_sq]; positivity
theorem harmonicSchrodingerEnergy_nonneg (u : HarmonicFracSobolev E hs) :
    0 ≤ harmonicSchrodingerEnergy u :=
  add_nonneg (harmonicKineticEnergy_nonneg u) (harmonicPotentialEnergy_nonneg u)
@[simp] theorem harmonicKineticEnergy_zero :
    harmonicKineticEnergy (0 : HarmonicFracSobolev E hs) = 0 := by
  rw [harmonicKineticEnergy, InhomogFracSobolev.toFracSobolev_zero,
    RealFracSobolev.fracSeminormSq_def, RealFracSobolev.fracDirichletForm_zero_left]
@[simp] theorem harmonicPotentialEnergy_zero :
    harmonicPotentialEnergy (0 : HarmonicFracSobolev E hs) = 0 := by
  have hsq : ‖(0 : HarmonicFracSobolev E hs)‖ ^ 2 = 0 := by simp
  rw [norm_sq_eq_harmonic] at hsq
  linarith [harmonicKineticEnergy_nonneg (0 : HarmonicFracSobolev E hs),
    harmonicPotentialEnergy_nonneg (0 : HarmonicFracSobolev E hs),
    harmonicMass_nonneg (0 : HarmonicFracSobolev E hs)]
@[simp] theorem harmonicMass_zero : harmonicMass (0 : HarmonicFracSobolev E hs) = 0 := by
  rw [harmonicMass_eq_norm_toLp_sq, InhomogFracSobolev.toFracSobolev_zero,
    RealFracSobolev.toLp_zero, norm_zero, zero_pow two_ne_zero]
@[simp] theorem harmonicMass_smul (c : ℝ) (u : HarmonicFracSobolev E hs) :
    harmonicMass (c • u) = c ^ 2 * harmonicMass u := by
  rw [harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq,
    InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
@[simp] theorem harmonicKineticEnergy_smul (c : ℝ) (u : HarmonicFracSobolev E hs) :
    harmonicKineticEnergy (c • u) = c ^ 2 * harmonicKineticEnergy u := by
  rw [harmonicKineticEnergy, harmonicKineticEnergy, InhomogFracSobolev.toFracSobolev_smul,
    RealFracSobolev.fracSeminormSq_def, RealFracSobolev.fracSeminormSq_def,
    RealFracSobolev.fracDirichletForm_smul_left, RealFracSobolev.fracDirichletForm_smul_right]
  ring
@[simp] theorem harmonicPotentialEnergy_smul (c : ℝ) (u : HarmonicFracSobolev E hs) :
    harmonicPotentialEnergy (c • u) = c ^ 2 * harmonicPotentialEnergy u := by
  have h1 := norm_sq_eq_harmonic (c • u)
  have h2 := norm_sq_eq_harmonic u
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, harmonicKineticEnergy_smul,
    harmonicMass_smul] at h1
  nlinarith
theorem harmonicMass_pos_of_ne_zero {u : HarmonicFracSobolev E hs} (hu : u ≠ 0) :
    0 < harmonicMass u := by
  rw [harmonicMass_eq_norm_toLp_sq]
  refine sq_pos_of_ne_zero fun h0 ↦ hu ?_
  exact InhomogFracSobolev.toFracSobolev_injective
    (RealFracSobolev.toLp_injective ((norm_eq_zero.mp h0).trans RealFracSobolev.toLp_zero.symm))

/-- On a nontrivial space `E`, every nonzero `u ∈ HarmonicFracSobolev E hs` has strictly positive
harmonic potential energy `∫ ‖x‖² (u x)² dx > 0`. -/
theorem harmonicPotentialEnergy_pos_of_ne_zero [Nontrivial E]
    {u : HarmonicFracSobolev E hs} (hu : u ≠ 0) :
    0 < harmonicPotentialEnergy u := by
  by_contra hle
  have hzero : harmonicPotentialEnergy u = 0 :=
    le_antisymm (not_lt.mp hle) (harmonicPotentialEnergy_nonneg u)
  have hae0 : (fun x : E ↦ ‖x‖ ^ 2 * (u.toFracSobolev.toLp x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun x ↦ mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg _))
      u.integrable_potential_sq).mp hzero
  have hne0 : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp [Classical.not_not]
  have hlp0 : u.toFracSobolev.toLp = 0 := Lp.ext <| by
    filter_upwards [hae0, hne0, Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx hnx hz
    have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnx)
    have hux : (u.toFracSobolev.toLp x) ^ 2 = 0 :=
      (mul_eq_zero.mp hx).resolve_left hnorm
    change u.toFracSobolev.toLp x = (0 : Lp ℝ 2 (volume : Measure E)) x
    rw [hz, Pi.zero_apply]
    exact sq_eq_zero_iff.mp hux
  exact hu (InhomogFracSobolev.toFracSobolev_injective
    (RealFracSobolev.toLp_injective (hlp0.trans RealFracSobolev.toLp_zero.symm)))
theorem harmonicSchrodingerEnergy_pos_of_ne_zero [Nontrivial E]
    {u : HarmonicFracSobolev E hs} (hu : u ≠ 0) :
    0 < harmonicSchrodingerEnergy u :=
  add_pos_of_nonneg_of_pos (harmonicKineticEnergy_nonneg u)
    (harmonicPotentialEnergy_pos_of_ne_zero hu)

/-- Nonzero compactly supported witness in `HarmonicFracSobolev E hs`. -/
theorem exists_nonzero_harmonicFracSobolev (hs : 0 < s) :
    ∃ u : HarmonicFracSobolev E hs, u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) := by
  obtain ⟨w, hw_ne, hw_nn, hw_supp, -⟩ :=
    RealFracSobolev.exists_nonzero_supported_in_open (E := E) (s := s)
      (Ω := Metric.ball (0 : E) 1) isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
  have hint : Integrable (fun x : E ↦ harmonicPot E x * (w.toLp x) ^ 2) volume := by
    refine ((Lp.memLp w.toLp).integrable_sq).mono'
      (aestronglyMeasurable_harmonicPot.mul ((Lp.aestronglyMeasurable w.toLp).pow 2)) ?_
    filter_upwards [hw_supp] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (harmonicPot_nonneg x) (sq_nonneg _)), harmonicPot_apply]
    by_cases hmem : x ∈ Metric.ball (0 : E) 1
    · have hle : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hmem).le
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      nlinarith [sq_nonneg (w.toLp x)]
    · rw [hx hmem, zero_pow two_ne_zero, mul_zero]
  let u₀ : HarmonicFracSobolev E hs := ⟨w, hint⟩
  exact ⟨u₀, fun h0 ↦ hw_ne (congrArg InhomogFracSobolev.toFracSobolev h0), hw_nn⟩

end HarmonicSpace

/-! ### 2. Modulus Contraction for All `0 < s ≤ 1` and Subcritical `L^q` Compactness -/

section ModulusAndCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Unified pointwise modulus `|u|` in `RealFracSobolev E s` for all `0 < s ≤ 1`, combining
Gagliardo contraction (`0 < s < 1`) with Stampacchia lattice contraction (`s = 1`). -/
def absLeOne {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (u : RealFracSobolev E s) :
    RealFracSobolev E s :=
  if hlt : s < 1 then
    TauCeti.RealFracSobolev.abs hs₀ hlt u
  else
    have heq : s = 1 := le_antisymm hs₁ (not_lt.mp hlt)
    heq ▸ W1p.toRealFracSobolevOne
      (W1p.abs ENNReal.ofNat_ne_top (W1p.toRealFracSobolevOne.symm (heq ▸ u)))
theorem absLeOne_toLp_ae {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (u : RealFracSobolev E s) :
    (absLeOne hs₀ hs₁ u).toLp =ᵐ[volume] fun x : E ↦ |u.toLp x| := by
  unfold absLeOne
  split_ifs with hlt
  · exact TauCeti.RealFracSobolev.abs_toLp_ae hs₀ hlt u
  · have heq : s = 1 := le_antisymm hs₁ (not_lt.mp hlt)
    subst heq
    let w := W1p.toRealFracSobolevOne.symm u
    have hw_ae : (W1p.toRealFracSobolevOne w).toLp = u.toLp := by simp [w]
    have habs : ∀ᵐ x : E ∂volume,
        W1p.value (W1p.abs ENNReal.ofNat_ne_top w) x = |W1p.value w x| :=
      (W1p.value_abs_ae (mu := (volume : Measure E)) (Omega := (⊤ : Opens E))
        (p := 2) ENNReal.ofNat_ne_top w).filter_mono (by rw [W1p.volume_restrict_top])
    filter_upwards [habs] with x hx
    rw [W1p.toLp_toRealFracSobolevOne_apply, hx, ← W1p.toLp_toRealFracSobolevOne_apply, hw_ae]
theorem norm_toLp_absLeOne {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (u : RealFracSobolev E s) :
    ‖(absLeOne hs₀ hs₁ u).toLp‖ = ‖u.toLp‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [absLeOne_toLp_ae hs₀ hs₁ u] with x hx
  simp [hx]
theorem fracSeminormSq_absLeOne_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : RealFracSobolev E s) :
    (absLeOne hs₀ hs₁ u).fracSeminormSq ≤ u.fracSeminormSq := by
  have hlp_all := norm_toLp_absLeOne hs₀ hs₁ u
  unfold absLeOne at hlp_all ⊢
  split_ifs with hlt
  · exact TauCeti.RealFracSobolev.fracSeminormSq_abs_le hs₀ hlt u
  · have heq : s = 1 := le_antisymm hs₁ (not_lt.mp hlt)
    subst heq
    have hdite : (if hlt : (1 : ℝ) < 1 then TauCeti.RealFracSobolev.abs hs₀ hlt u else
        W1p.toRealFracSobolevOne
          (W1p.abs ENNReal.ofNat_ne_top (W1p.toRealFracSobolevOne.symm u))) =
        W1p.toRealFracSobolevOne
          (W1p.abs ENNReal.ofNat_ne_top (W1p.toRealFracSobolevOne.symm u)) :=
      dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl (1 : ℝ))
    rw [hdite] at hlp_all
    let w := W1p.toRealFracSobolevOne.symm u
    have hnorm : ‖W1p.toRealFracSobolevOne (W1p.abs ENNReal.ofNat_ne_top w)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map, W1p.norm_abs]
      simp [w]
    rw [RealFracSobolev.norm_sq_eq, RealFracSobolev.norm_sq_eq, hlp_all] at hnorm
    linarith

/-- Pointwise modulus `|u|` in `HarmonicFracSobolev E hs` (`0 < s ≤ 1`). -/
def harmonicAbs {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (u : HarmonicFracSobolev E hs) :
    HarmonicFracSobolev E hs where
  toFracSobolev := absLeOne hs hs₁ u.toFracSobolev
  integrable_potential_sq := by
    refine u.integrable_potential_sq.congr ?_
    filter_upwards [absLeOne_toLp_ae hs hs₁ u.toFracSobolev] with x hx
    rw [hx, sq_abs]
theorem harmonicAbs_toLp_ae {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (u : HarmonicFracSobolev E hs) :
    (harmonicAbs hs₁ u).toFracSobolev.toLp =ᵐ[volume] fun x : E ↦ |u.toFracSobolev.toLp x| :=
  absLeOne_toLp_ae hs hs₁ u.toFracSobolev
theorem harmonicAbs_nonneg_ae {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    ∀ᵐ x : E ∂volume, 0 ≤ (harmonicAbs hs₁ u).toFracSobolev.toLp x :=
  (harmonicAbs_toLp_ae hs₁ u).mono fun _ hx ↦ hx ▸ abs_nonneg _
theorem harmonicKineticEnergy_abs_le {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    harmonicKineticEnergy (harmonicAbs hs₁ u) ≤ harmonicKineticEnergy u :=
  fracSeminormSq_absLeOne_le hs hs₁ u.toFracSobolev
@[simp] theorem harmonicPotentialEnergy_abs {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    harmonicPotentialEnergy (harmonicAbs hs₁ u) = harmonicPotentialEnergy u := by
  refine integral_congr_ae ?_
  filter_upwards [harmonicAbs_toLp_ae hs₁ u] with x hx
  rw [hx, sq_abs]
@[simp] theorem harmonicMass_abs {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (u : HarmonicFracSobolev E hs) :
    harmonicMass (harmonicAbs hs₁ u) = harmonicMass u := by
  rw [harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq]
  exact congrArg (· ^ 2) (norm_toLp_absLeOne hs hs₁ u.toFracSobolev)

/-- Sobolev subcriticality condition `2 < q < 2^*_s`: `2 < q` and `(dim E - 2s) q < 2 dim E`. -/
def IsHarmonicSobolevSubcritical (F : Type*) [AddCommGroup F] [Module ℝ F] (s q : ℝ) : Prop :=
  2 < q ∧ ((Module.finrank ℝ F : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ F : ℝ)

/-- Unified continuous linear embedding `HarmonicFracSobolev E hs →L[ℝ] Lp ℝ (ENNReal.ofReal q)`
for all `N ≥ 1`, `0 < s`, and `2 ≤ q` with `(N - 2s) q < 2N`. -/
def harmonicToLpQCLM [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ} (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] :
    HarmonicFracSobolev E hs →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  if hN : 2 * s < (Module.finrank ℝ E : ℝ) then
    have hqr : q < critExp E s := by
      rw [critExp_def]
      exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    (InhomogWeightedFracSobolev.toLpQCLM hs hN aestronglyMeasurable_harmonicPot
      harmonicPot_nonneg hq2 hqr.le).comp
      (ContinuousLinearEquiv.toContinuousLinearMap
        (InhomogFracSobolev.equivInhomogWeightedFracSobolev hN).symm.toContinuousLinearEquiv)
  else
    InhomogFracSobolev.toLpQCLMOfFinrankLe hs (not_lt.mp hN)
      aestronglyMeasurable_harmonicPot harmonicPot_nonneg hq2
theorem harmonicToLpQCLM_ae [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ} (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] (u : HarmonicFracSobolev E hs) :
    (harmonicToLpQCLM hs hq2 hsub u : E → ℝ) =ᵐ[volume] u.toFracSobolev.toLp := by
  unfold harmonicToLpQCLM
  split_ifs with hN
  · have hqr : q < critExp E s := by
      rw [critExp_def]; exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    let u' := (InhomogFracSobolev.equivInhomogWeightedFracSobolev hN).symm u
    have hae := InhomogWeightedFracSobolev.toLpQCLM_ae (E := E) hq2 hqr.le u'
    rwa [InhomogFracSobolev.equivInhomogWeightedFracSobolev_symm_toFracSobolev hN u] at hae
  · exact InhomogFracSobolev.toLpQCLMOfFinrankLe_ae (not_lt.mp hN) hq2 u

/-- **Compactness of the subcritical harmonic fractional Sobolev embedding** across all dimensions
`dim E ≥ 1`, orders `0 < s`, and exponents `2 ≤ q < 2^*_s`. -/
theorem isCompactOperator_harmonicToLpQCLM [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ}
    (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsCompactOperator (harmonicToLpQCLM (E := E) hs hq2 hsub) := by
  unfold harmonicToLpQCLM
  split_ifs with hN
  · have hqr : q < critExp E s := by
      rw [critExp_def]
      exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    exact (InhomogWeightedFracSobolev.isCompactOperator_toLpQCLM
      tendsto_harmonicPot_cobounded hq2 hqr).comp_clm _
  · exact InhomogFracSobolev.isCompactOperator_toLpQCLMOfFinrankLe
      (not_lt.mp hN) tendsto_harmonicPot_cobounded hq2
theorem tendsto_harmonicToLpQCLM_of_weak [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ}
    (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ℕ → HarmonicFracSobolev E hs} {u₀ : HarmonicFracSobolev E hs}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs) (u n))
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs) u₀))) :
    Tendsto (fun n ↦ harmonicToLpQCLM hs hq2 hsub (u n))
      atTop (𝓝 (harmonicToLpQCLM hs hq2 hsub u₀)) := by
  unfold harmonicToLpQCLM
  split_ifs with hN
  · have hqr : q < critExp E s := by
      rw [critExp_def]
      exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
    let W' := InhomogWeightedFracSobolev (E := E) hs hN
      aestronglyMeasurable_harmonicPot harmonicPot_nonneg
    let e : HarmonicFracSobolev E hs ≃L[ℝ] W' :=
      (InhomogFracSobolev.equivInhomogWeightedFracSobolev
        (hs := hs) (hV_meas := aestronglyMeasurable_harmonicPot)
        (hV_nn := harmonicPot_nonneg) hN).symm.toContinuousLinearEquiv
    have hwe : Tendsto (fun n ↦ toWeakSpace ℝ W' (e (u n)))
        atTop (𝓝 (toWeakSpace ℝ W' (e u₀))) := by
      rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
      intro f
      exact hw (f.comp e.toContinuousLinearMap)
    exact InhomogWeightedFracSobolev.tendsto_toLpQCLM_of_weak
      tendsto_harmonicPot_cobounded hq2 hqr hwe
  · exact InhomogFracSobolev.tendsto_toLpQCLMOfFinrankLe_of_weak
      (not_lt.mp hN) tendsto_harmonicPot_cobounded hq2 hw
theorem norm_harmonicToLpQCLM_rpow_eq_integral [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ}
    (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    [Fact (1 ≤ ENNReal.ofReal q)] (u : HarmonicFracSobolev E hs) :
    ‖harmonicToLpQCLM hs hq2 hsub u‖ ^ q = ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
  have hq0 : 0 < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hq_to : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  let f : Lp ℝ (ENNReal.ofReal q) (volume : Measure E) := harmonicToLpQCLM hs hq2 hsub u
  have hint_f : Integrable (fun x : E ↦ |f x| ^ q) volume := by
    simpa only [hq_to, Real.norm_eq_abs] using
      (Lp.memLp f).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have heq_enn : eLpNorm f (ENNReal.ofReal q) volume ^ q =
      ∫⁻ x : E, ENNReal.ofReal (|f x| ^ q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable f), hq_to, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (_root_.abs_nonneg _) hq0.le]
  rw [Lp.norm_def, ENNReal.toReal_rpow, heq_enn,
    ← ofReal_integral_eq_lintegral_ofReal hint_f (.of_forall fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  exact integral_congr_ae
    ((harmonicToLpQCLM_ae hs hq2 hsub u).mono fun _ hx ↦ congrArg (|·| ^ q) hx)
theorem integrable_abs_rpow_of_harmonicSubcritical [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ}
    (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    (u : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ |u.toFracSobolev.toLp x| ^ q) volume := by
  have hq0 : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let f := harmonicToLpQCLM hs hq2 hsub u
  have hint := (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top
  refine hint.congr ?_
  filter_upwards [harmonicToLpQCLM_ae hs hq2 hsub u] with x hx
  simp [f, hx, Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le]
theorem tendsto_integral_abs_rpow_of_weak [Nontrivial E] {s : ℝ} (hs : 0 < s) {q : ℝ}
    (hq2 : 2 ≤ q)
    (hsub : ((Module.finrank ℝ E : ℝ) - 2 * s) * q < 2 * (Module.finrank ℝ E : ℝ))
    {u : ℕ → HarmonicFracSobolev E hs} {u₀ : HarmonicFracSobolev E hs}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs) (u n))
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs) u₀))) :
    Tendsto (fun n ↦ ∫ x : E, |(u n).toFracSobolev.toLp x| ^ q)
      atTop (𝓝 (∫ x : E, |u₀.toFracSobolev.toLp x| ^ q)) := by
  have hq0 : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hlim := tendsto_harmonicToLpQCLM_of_weak hs hq2 hsub hw
  have hpow : Tendsto (fun n ↦ ‖harmonicToLpQCLM hs hq2 hsub (u n)‖ ^ q)
      atTop (𝓝 (‖harmonicToLpQCLM hs hq2 hsub u₀‖ ^ q)) :=
    ((Real.continuous_rpow_const hq0.le).continuousAt.tendsto).comp hlim.norm
  simpa only [Function.comp_def, norm_harmonicToLpQCLM_rpow_eq_integral hs hq2 hsub] using hpow

/-- Integrability of `|u|^{q-2} v w` for subcritical `u, v, w ∈ HarmonicFracSobolev E hs`. -/
theorem integrable_rpow_sub_two_mul_mul [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u v w : HarmonicFracSobolev E hs) :
    Integrable (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2) *
      v.toFracSobolev.toLp x * w.toFracSobolev.toLp x) volume := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hu_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 u
  have hv_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 v
  have hw_int := integrable_abs_rpow_of_harmonicSubcritical hs hq.1.le hq.2 w
  refine (hu_int.add (hv_int.add hw_int)).mono' ?_ (.of_forall fun x ↦ ?_)
  · exact ((((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
      (q - 2)).mul (Lp.aestronglyMeasurable v.toFracSobolev.toLp).aemeasurable).mul
      (Lp.aestronglyMeasurable w.toFracSobolev.toLp).aemeasurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    set M := max |u.toFracSobolev.toLp x|
      (max |v.toFracSobolev.toLp x| |w.toFracSobolev.toLp x|)
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have h1 : |u.toFracSobolev.toLp x| ≤ M := le_max_left _ _
    have h2 : |v.toFracSobolev.toLp x| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : |w.toFracSobolev.toLp x| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    calc |u.toFracSobolev.toLp x| ^ (q - 2) * |v.toFracSobolev.toLp x| * |w.toFracSobolev.toLp x|
        ≤ M ^ (q - 2) * M * M := by gcongr
      _ = M ^ q := by
          by_cases hM0 : M = 0
          · rw [hM0]; simp [Real.zero_rpow hq0.ne']
          · have hMp : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
            calc M ^ (q - 2) * M * M = M ^ (q - 2) * M ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
              _ = M ^ q := by rw [← Real.rpow_add hMp]; congr 1; ring
      _ ≤ |u.toFracSobolev.toLp x| ^ q +
          (|v.toFracSobolev.toLp x| ^ q + |w.toFracSobolev.toLp x| ^ q) := by
          rcases max_choice |u.toFracSobolev.toLp x|
            (max |v.toFracSobolev.toLp x| |w.toFracSobolev.toLp x|) with hmu | hmv
          · dsimp only [M]; rw [hmu]
            linarith [Real.rpow_nonneg (abs_nonneg (v.toFracSobolev.toLp x)) q,
              Real.rpow_nonneg (abs_nonneg (w.toFracSobolev.toLp x)) q]
          · dsimp only [M]; rw [hmv]
            rcases max_choice |v.toFracSobolev.toLp x| |w.toFracSobolev.toLp x| with hv' | hw'
            · rw [hv']
              linarith [Real.rpow_nonneg (abs_nonneg (u.toFracSobolev.toLp x)) q,
                Real.rpow_nonneg (abs_nonneg (w.toFracSobolev.toLp x)) q]
            · rw [hw']
              linarith [Real.rpow_nonneg (abs_nonneg (u.toFracSobolev.toLp x)) q,
                Real.rpow_nonneg (abs_nonneg (v.toFracSobolev.toLp x)) q]

end ModulusAndCompactness

/-! ### 3. Principal Eigenvalue, Attainment, Positivity, and Shifted Coercive Forms -/

section SpectrumAndCoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Bottom of the spectrum `λ_{1,s} = inf_{u ≠ 0} (⟨(-Δ)^s u, u⟩ + ∫ ‖x‖² u²) / ∫ u²` of
`(-Δ)^s + ‖x‖²` on `HarmonicFracSobolev E hs`. -/
def harmonicFirstEigenvalue {s : ℝ} (hs : 0 < s) : ℝ :=
  sInf {μ : ℝ | ∃ u : HarmonicFracSobolev E hs, u ≠ 0 ∧
    μ = harmonicSchrodingerEnergy u / harmonicMass u}
theorem harmonicFirstEigenvalue_def {s : ℝ} (hs : 0 < s) :
    harmonicFirstEigenvalue E hs = sInf {μ : ℝ | ∃ u : HarmonicFracSobolev E hs, u ≠ 0 ∧
      μ = harmonicSchrodingerEnergy u / harmonicMass u} := rfl
theorem harmonicFirstEigenvalue_le_rayleigh {s : ℝ} {hs : 0 < s}
    {u : HarmonicFracSobolev E hs} (hu : u ≠ 0) :
    harmonicFirstEigenvalue E hs ≤ harmonicSchrodingerEnergy u / harmonicMass u := by
  refine csInf_le ⟨0, fun μ hμ ↦ ?_⟩ ⟨u, hu, rfl⟩
  rcases hμ with ⟨v, _, rfl⟩
  exact div_nonneg (harmonicSchrodingerEnergy_nonneg v) (harmonicMass_nonneg v)

theorem harmonicFirstEigenvalue_mul_mass_le {s : ℝ} {hs : 0 < s}
    (u : HarmonicFracSobolev E hs) :
    harmonicFirstEigenvalue E hs * harmonicMass u ≤ harmonicSchrodingerEnergy u := by
  by_cases hu : u = 0
  · subst hu
    rw [harmonicMass_zero, mul_zero]
    exact harmonicSchrodingerEnergy_nonneg 0
  · exact (le_div_iff₀ (harmonicMass_pos_of_ne_zero hu)).mp
      (harmonicFirstEigenvalue_le_rayleigh hu)

private theorem norm_le_of_tendsto_weak_add {s : ℝ} {hs : 0 < s}
    {u : ℕ → HarmonicFracSobolev E hs} {u₀ : HarmonicFracSobolev E hs}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (HarmonicFracSobolev E hs) (u n))
      atTop (𝓝 (toWeakSpace ℝ (HarmonicFracSobolev E hs) u₀)))
    {C : ℝ} (hC : Tendsto (fun n ↦ ‖u n‖ ^ 2) atTop (𝓝 C)) :
    ‖u₀‖ ^ 2 ≤ C := by
  have hinner : Tendsto (fun n ↦ ⟪u₀, u n⟫_ℝ) atTop (𝓝 ⟪u₀, u₀⟫_ℝ) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
    simpa [innerSL_apply_apply] using hw (innerSL ℝ u₀)
  have hcs : ∀ n, (⟪u₀, u n⟫_ℝ) ^ 2 ≤ ‖u₀‖ ^ 2 * ‖u n‖ ^ 2 := fun n ↦ by
    calc (⟪u₀, u n⟫_ℝ) ^ 2 = |⟪u₀, u n⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖u₀‖ * ‖u n‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₀ (u n)) 2
      _ = ‖u₀‖ ^ 2 * ‖u n‖ ^ 2 := mul_pow _ _ 2
  have hlim_lhs : Tendsto (fun n ↦ (⟪u₀, u n⟫_ℝ) ^ 2) atTop (𝓝 ((‖u₀‖ ^ 2) ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner.pow 2
  have hlim_rhs : Tendsto (fun n ↦ ‖u₀‖ ^ 2 * ‖u n‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2 * C)) :=
    hC.const_mul (‖u₀‖ ^ 2)
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (.of_forall hcs)
  by_cases h0 : ‖u₀‖ ^ 2 = 0
  · rw [h0]
    exact ge_of_tendsto' hC fun n ↦ sq_nonneg _
  · exact le_of_mul_le_mul_left (by simpa [sq] using hle)
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0))

/-- Attainment of `harmonicFirstEigenvalue E hs` by an `L²`-normalized minimizer. -/
theorem exists_harmonicPrincipalEigenfunction {s : ℝ} (hs : 0 < s) :
    ∃ φ₁ : HarmonicFracSobolev E hs,
      harmonicMass φ₁ = 1 ∧ harmonicSchrodingerEnergy φ₁ = harmonicFirstEigenvalue E hs := by
  set S : Set ℝ := {μ : ℝ | ∃ u : HarmonicFracSobolev E hs, u ≠ 0 ∧
    μ = harmonicSchrodingerEnergy u / harmonicMass u}
  obtain ⟨w₀, hw₀_ne, -⟩ := exists_nonzero_harmonicFracSobolev (E := E) hs
  have hS_ne : S.Nonempty := ⟨_, w₀, hw₀_ne, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun μ hμ ↦ by
    rcases hμ with ⟨v, -, rfl⟩
    exact div_nonneg (harmonicSchrodingerEnergy_nonneg v) (harmonicMass_nonneg v)⟩
  set Λ : ℝ := harmonicFirstEigenvalue E hs
  have hΛ0 : 0 ≤ Λ := le_csInf hS_ne fun μ hμ ↦ by
    rcases hμ with ⟨w, -, rfl⟩
    exact div_nonneg (harmonicSchrodingerEnergy_nonneg w) (harmonicMass_nonneg w)
  have hseq : ∀ n : ℕ, ∃ v : HarmonicFracSobolev E hs,
      harmonicMass v = 1 ∧ harmonicSchrodingerEnergy v < Λ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : Λ < Λ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right Λ (by positivity)
    obtain ⟨μ, ⟨u, hu_ne, rfl⟩, hμ⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    have hm_pos : 0 < harmonicMass u := harmonicMass_pos_of_ne_zero hu_ne
    let c : ℝ := (Real.sqrt (harmonicMass u))⁻¹
    let v : HarmonicFracSobolev E hs := c • u
    have hmv : harmonicMass v = 1 := by
      rw [harmonicMass_smul]
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hm_pos.le, inv_mul_cancel₀ hm_pos.ne']
    have hev : harmonicSchrodingerEnergy v = harmonicSchrodingerEnergy u / harmonicMass u := by
      rw [harmonicSchrodingerEnergy, harmonicKineticEnergy_smul, harmonicPotentialEnergy_smul,
        ← mul_add, ← harmonicSchrodingerEnergy]
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hm_pos.le, inv_mul_eq_div]
    exact ⟨v, hmv, hev ▸ hμ⟩
  choose v hv_mass hv_en using hseq
  have hv_ge : ∀ n, Λ ≤ harmonicSchrodingerEnergy (v n) := fun n ↦ by
    have h := harmonicFirstEigenvalue_mul_mass_le (v n)
    rwa [hv_mass n, mul_one] at h
  have hv_lim : Tendsto (fun n ↦ harmonicSchrodingerEnergy (v n)) atTop (𝓝 Λ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hv_ge
      fun n ↦ (hv_en n).le
    simpa using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbdd : ∃ M : ℝ, ∀ n, ‖v n‖ ≤ M := by
    refine ⟨Real.sqrt (Λ + 2), fun n ↦ ?_⟩
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hsq : ‖v n‖ ^ 2 ≤ (Real.sqrt (Λ + 2)) ^ 2 := by
      rw [norm_sq_eq_schrodingerEnergy_add_mass, hv_mass n, Real.sq_sqrt (by linarith)]
      linarith [hv_en n]
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  obtain ⟨φ₁, ψ, hψ, hw⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq hbdd
  have hL2_sub := InhomogFracSobolev.tendsto_integral_sq_sub_zero_of_weak
    tendsto_harmonicPot_cobounded hw
  have hL2_norm : Tendsto (fun k ↦ ‖(v (ψ k)).toFracSobolev.toLp - φ₁.toFracSobolev.toLp‖ ^ 2)
      atTop (𝓝 0) := by
    refine hL2_sub.congr fun k ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v (ψ k)).toFracSobolev.toLp φ₁.toFracSobolev.toLp] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hL2_to : Tendsto (fun k ↦ (v (ψ k)).toFracSobolev.toLp) atTop (𝓝 φ₁.toFracSobolev.toLp) := by
    have hsqrt : Tendsto
        (fun k ↦ Real.sqrt (‖(v (ψ k)).toFracSobolev.toLp - φ₁.toFracSobolev.toLp‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hL2_norm
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
  have hmass_φ₁ : harmonicMass φ₁ = 1 := by
    have hm_lim : Tendsto (fun k ↦ harmonicMass (v (ψ k))) atTop (𝓝 (harmonicMass φ₁)) := by
      simp_rw [harmonicMass_eq_norm_toLp_sq]
      exact (hL2_to.norm).pow 2
    exact tendsto_nhds_unique hm_lim (tendsto_const_nhds.congr fun k ↦ (hv_mass (ψ k)).symm)
  have hnorm_lim : Tendsto (fun k ↦ ‖v (ψ k)‖ ^ 2) atTop (𝓝 (Λ + 1)) := by
    have heq : (fun k ↦ ‖v (ψ k)‖ ^ 2) = fun k ↦ harmonicSchrodingerEnergy (v (ψ k)) + 1 := by
      ext k; rw [norm_sq_eq_schrodingerEnergy_add_mass, hv_mass (ψ k)]
    rw [heq]
    exact (hv_lim.comp hψ.tendsto_atTop).add tendsto_const_nhds
  have hnorm_le : ‖φ₁‖ ^ 2 ≤ Λ + 1 := norm_le_of_tendsto_weak_add hw hnorm_lim
  rw [norm_sq_eq_schrodingerEnergy_add_mass, hmass_φ₁] at hnorm_le
  have hge : Λ ≤ harmonicSchrodingerEnergy φ₁ := by
    have h := harmonicFirstEigenvalue_mul_mass_le φ₁
    rwa [hmass_φ₁, mul_one] at h
  exact ⟨φ₁, hmass_φ₁, le_antisymm (by linarith) hge⟩

/-- **Strict positivity of the bottom of the spectrum**: `0 < harmonicFirstEigenvalue E hs` on any
nontrivial finite-dimensional inner product space `E`. -/
theorem harmonicFirstEigenvalue_pos [Nontrivial E] {s : ℝ} (hs : 0 < s) :
    0 < harmonicFirstEigenvalue E hs := by
  obtain ⟨φ₁, hmass, henergy⟩ := exists_harmonicPrincipalEigenfunction (E := E) hs
  have hne : φ₁ ≠ 0 := fun h0 ↦ by rw [h0, harmonicMass_zero] at hmass; norm_num at hmass
  rw [← henergy]
  exact harmonicSchrodingerEnergy_pos_of_ne_zero hne

/-- Continuous `L²` dual embedding `HarmonicFracSobolev E hs →L[ℝ] StrongDual ℝ _`. -/
def harmonicL2DualCLM {s : ℝ} (hs : 0 < s) :
    HarmonicFracSobolev E hs →L[ℝ] StrongDual ℝ (HarmonicFracSobolev E hs) :=
  (ContinuousLinearMap.toSesqForm
    (InhomogFracSobolev.toL2CLM hs aestronglyMeasurable_harmonicPot harmonicPot_nonneg)).comp
    (InhomogFracSobolev.toL2CLM hs aestronglyMeasurable_harmonicPot harmonicPot_nonneg)

@[simp]
theorem harmonicL2DualCLM_apply {s : ℝ} (hs : 0 < s) (u v : HarmonicFracSobolev E hs) :
    harmonicL2DualCLM hs u v = ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ := by
  simp [harmonicL2DualCLM, InhomogFracSobolev.toL2CLM_apply]

/-- Continuous symmetric bilinear form `(u, v) ↦ harmonicSchrodingerForm u v - λ ⟨u, v⟩_{L²}`. -/
def harmonicShiftedFormCLM {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    HarmonicFracSobolev E hs →L[ℝ] StrongDual ℝ (HarmonicFracSobolev E hs) :=
  InhomogWeightedFracSobolev.rieszBilin (HarmonicFracSobolev E hs) -
    (1 + lam) • harmonicL2DualCLM hs

@[simp]
theorem harmonicShiftedFormCLM_apply {s : ℝ} (hs : 0 < s) (lam : ℝ)
    (u v : HarmonicFracSobolev E hs) :
    harmonicShiftedFormCLM hs lam u v =
      harmonicSchrodingerForm u v - lam * ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ := by
  dsimp only [harmonicShiftedFormCLM, harmonicL2DualCLM]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
    Pi.smul_apply, InhomogWeightedFracSobolev.rieszBilin_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSesqForm_apply_coe, innerSL_apply_apply,
    InhomogFracSobolev.toL2CLM_apply, smul_eq_mul, inner_eq_harmonicSchrodingerForm_add]
  ring

theorem harmonicShiftedFormCLM_self {s : ℝ} (hs : 0 < s) (lam : ℝ)
    (u : HarmonicFracSobolev E hs) :
    harmonicShiftedFormCLM hs lam u u =
      harmonicSchrodingerEnergy u - lam * harmonicMass u := by
  rw [harmonicShiftedFormCLM_apply, harmonicSchrodingerForm_self, harmonicMass_eq_inner_self]

theorem harmonicShiftedFormCLM_symm {s : ℝ} (hs : 0 < s) (lam : ℝ)
    (u v : HarmonicFracSobolev E hs) :
    harmonicShiftedFormCLM hs lam u v = harmonicShiftedFormCLM hs lam v u := by
  rw [harmonicShiftedFormCLM_apply, harmonicShiftedFormCLM_apply, harmonicSchrodingerForm_symm,
    real_inner_comm]

/-- **Coercivity of `(-Δ)^s + ‖x‖² - λ`** on `HarmonicFracSobolev E hs` for every
`λ < harmonicFirstEigenvalue E hs`. -/
theorem isCoercive_harmonicShiftedFormCLM [Nontrivial E] {s : ℝ} (hs : 0 < s) {lam : ℝ}
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    IsCoercive (harmonicShiftedFormCLM (E := E) hs lam) := by
  set Λ := harmonicFirstEigenvalue E hs
  have hΛ_pos : 0 < Λ := harmonicFirstEigenvalue_pos hs
  rcases lt_or_ge lam 0 with hneg | hnn
  · refine ⟨min 1 (-lam), lt_min zero_lt_one (neg_pos.mpr hneg), fun u ↦ ?_⟩
    rw [harmonicShiftedFormCLM_self, mul_assoc, ← sq, norm_sq_eq_schrodingerEnergy_add_mass]
    have hE := harmonicSchrodingerEnergy_nonneg u
    have hM := harmonicMass_nonneg u
    have h1 : min 1 (-lam) ≤ 1 := min_le_left _ _
    have h2 : min 1 (-lam) ≤ -lam := min_le_right _ _
    nlinarith
  · set t : ℝ := (Λ - lam) / (2 * Λ)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hlam) (by positivity)
    have ht_lt : t < 1 := by
      dsimp only [t]
      rw [div_lt_one (by positivity)]
      linarith
    set c : ℝ := min t ((Λ - lam) / 2)
    have hc_pos : 0 < c := lt_min ht_pos (half_pos (sub_pos.mpr hlam))
    refine ⟨c, hc_pos, fun u ↦ ?_⟩
    rw [harmonicShiftedFormCLM_self, mul_assoc, ← sq, norm_sq_eq_schrodingerEnergy_add_mass]
    have hpoinc := harmonicFirstEigenvalue_mul_mass_le u
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt.le
    have hstep : (1 - t) * (Λ * harmonicMass u) ≤ (1 - t) * harmonicSchrodingerEnergy u :=
      mul_le_mul_of_nonneg_left hpoinc h1mt
    have hcoef : (1 - t) * Λ - lam = (Λ - lam) / 2 := by
      dsimp only [t]
      field_simp [hΛ_pos.ne']
      ring
    have hE := harmonicSchrodingerEnergy_nonneg u
    have hM := harmonicMass_nonneg u
    have hc1 : c ≤ t := min_le_left _ _
    have hc2 : c ≤ (Λ - lam) / 2 := min_le_right _ _
    nlinarith

end SpectrumAndCoercivity

/-! ### 4. Stationary Ground-State, Pohožaev, Morse-Index-`1`, and Nondegeneracy Predicates -/

section StationaryPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Weak solution predicate for `(-Δ)^s u + ‖x‖² u = λ u + |u|^{q-2} u` in
`HarmonicFracSobolev E hs`. -/
def IsHarmonicWeakSolution {s : ℝ} {hs : 0 < s} (q lam : ℝ) (u : HarmonicFracSobolev E hs) :
    Prop :=
  ∀ v : HarmonicFracSobolev E hs,
    harmonicSchrodingerForm u v - lam * ⟪u.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x

/-- Action functional `Φ_λ(u) = (1/2)(K(u) + P(u) - λ M(u)) - (1/q) ∫ |u|^q`. -/
def harmonicActionFunctional {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : ℝ :=
  (1 / 2) * (harmonicSchrodingerEnergy u - lam * harmonicMass u) -
    (1 / q) * ∫ x : E, |u.toFracSobolev.toLp x| ^ q

theorem harmonicActionFunctional_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) :
    harmonicActionFunctional q lam u =
      (1 / 2) * (harmonicSchrodingerEnergy u - lam * harmonicMass u) -
        (1 / q) * ∫ x : E, |u.toFracSobolev.toLp x| ^ q := rfl
/-- Nehari functional `I_λ(u) = K(u) + P(u) - λ M(u) - ∫ |u|^q`. -/
def harmonicNehariFunctional {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : ℝ :=
  harmonicSchrodingerEnergy u - lam * harmonicMass u -
    ∫ x : E, |u.toFracSobolev.toLp x| ^ q

theorem harmonicNehariFunctional_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) :
    harmonicNehariFunctional q lam u =
      harmonicSchrodingerEnergy u - lam * harmonicMass u -
        ∫ x : E, |u.toFracSobolev.toLp x| ^ q := rfl
/-- Ground state: nonzero weak solution minimizing `Φ_λ` over the Nehari manifold. -/
def IsHarmonicGroundState {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  u ≠ 0 ∧ IsHarmonicWeakSolution q lam u ∧
    ∀ w : HarmonicFracSobolev E hs, w ≠ 0 → harmonicNehariFunctional q lam w = 0 →
      harmonicActionFunctional q lam u ≤ harmonicActionFunctional q lam w

/-- Positive ground state (`0 < u(x)` a.e.). -/
def IsPositiveHarmonicGroundState {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  IsHarmonicGroundState q lam u ∧ ∀ᵐ x : E ∂volume, 0 < u.toFracSobolev.toLp x

/-- Harmonic Pohožaev integral identity `(N - 2s) K + (N + 2) P - λ N M = (2N / q) ∫ |u|^q`. -/
def HarmonicPohozaevIdentity {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  ((Module.finrank ℝ E : ℝ) - 2 * s) * harmonicKineticEnergy u +
    ((Module.finrank ℝ E : ℝ) + 2) * harmonicPotentialEnergy u -
    lam * (Module.finrank ℝ E : ℝ) * harmonicMass u =
      (2 * (Module.finrank ℝ E : ℝ) / q) * ∫ x : E, |u.toFracSobolev.toLp x| ^ q

theorem HarmonicPohozaevIdentity_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) :
    HarmonicPohozaevIdentity q lam u ↔
      ((Module.finrank ℝ E : ℝ) - 2 * s) * harmonicKineticEnergy u +
        ((Module.finrank ℝ E : ℝ) + 2) * harmonicPotentialEnergy u -
        lam * (Module.finrank ℝ E : ℝ) * harmonicMass u =
          (2 * (Module.finrank ℝ E : ℝ) / q) * ∫ x : E, |u.toFracSobolev.toLp x| ^ q := Iff.rfl
/-- Linearized bilinear form `L_{+,λ}(u)(v, w)` around a state `u ∈ HarmonicFracSobolev E hs`. -/
def harmonicLinearizedForm {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v w : HarmonicFracSobolev E hs) : ℝ :=
  harmonicSchrodingerForm v w - lam * ⟪v.toFracSobolev.toLp, w.toFracSobolev.toLp⟫_ℝ -
    (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      v.toFracSobolev.toLp x * w.toFracSobolev.toLp x

theorem harmonicLinearizedForm_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v w : HarmonicFracSobolev E hs) :
    harmonicLinearizedForm q lam u v w =
      harmonicSchrodingerForm v w - lam * ⟪v.toFracSobolev.toLp, w.toFracSobolev.toLp⟫_ℝ -
        (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          v.toFracSobolev.toLp x * w.toFracSobolev.toLp x := rfl
/-- Diagonal linearized quadratic form `L_{+,λ}(u)(v, v)`. -/
def harmonicLinearizedQuadForm {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v : HarmonicFracSobolev E hs) : ℝ :=
  harmonicSchrodingerEnergy v - lam * harmonicMass v -
    (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2

theorem harmonicLinearizedQuadForm_def {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u v : HarmonicFracSobolev E hs) :
    harmonicLinearizedQuadForm q lam u v =
      harmonicSchrodingerEnergy v - lam * harmonicMass v -
        (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2 := rfl
/-- Variational Morse-index-`1` property: `L_{+,λ}(u)(u, u) < 0` and `L_{+,λ}(u)` is nonnegative on
the kernel of a nonzero continuous linear functional on `HarmonicFracSobolev E hs`. -/
def HasHarmonicMorseIndexOne {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  harmonicLinearizedQuadForm q lam u u < 0 ∧
    ∃ ℓ : StrongDual ℝ (HarmonicFracSobolev E hs), ℓ ≠ 0 ∧
      ∀ v : HarmonicFracSobolev E hs, ℓ v = 0 → 0 ≤ harmonicLinearizedQuadForm q lam u v

/-- Non-degeneracy (`ker L_{+,λ}(u) = {0}`) in `HarmonicFracSobolev E hs`. -/
def IsHarmonicNondegenerate {s : ℝ} {hs : 0 < s} (q lam : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  ∀ v : HarmonicFracSobolev E hs,
    (∀ w : HarmonicFracSobolev E hs, harmonicLinearizedForm q lam u v w = 0) → v = 0

theorem isHarmonicWeakSolution_implies_nehari {s q lam : ℝ} {hs : 0 < s} (hq0 : q ≠ 0)
    {u : HarmonicFracSobolev E hs} (hu : IsHarmonicWeakSolution q lam u) :
    harmonicNehariFunctional q lam u = 0 := by
  have h := hu u
  rw [harmonicSchrodingerForm_self, ← harmonicMass_eq_inner_self] at h
  have hpow : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      u.toFracSobolev.toLp x * u.toFracSobolev.toLp x) =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : u.toFracSobolev.toLp x = 0
    · rw [hx]; simp [Real.zero_rpow hq0]
    · have ha : 0 < |u.toFracSobolev.toLp x| := abs_pos.mpr hx
      calc |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * u.toFracSobolev.toLp x
          = |u.toFracSobolev.toLp x| ^ (q - 2) * |u.toFracSobolev.toLp x| ^ (2 : ℝ) := by
            rw [Real.rpow_two, sq_abs]; ring
        _ = |u.toFracSobolev.toLp x| ^ q := by
            rw [← Real.rpow_add ha]; congr 1; ring
  rw [harmonicNehariFunctional, h, hpow, sub_self]

theorem integral_abs_rpow_pos_of_ne_zero [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs} (hu : u ≠ 0) :
    0 < ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hq.1])⟩
  rw [← norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 u]
  refine Real.rpow_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu ?_) q
  have hlp0 : u.toFracSobolev.toLp = 0 := Lp.ext <| by
    filter_upwards [(harmonicToLpQCLM_ae hs hq.1.le hq.2 u).symm.trans
      (h0 ▸ Lp.coeFn_zero ℝ (ENNReal.ofReal q) (volume : Measure E)),
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx hz
    change u.toFracSobolev.toLp x = (0 : Lp ℝ 2 (volume : Measure E)) x
    rw [hz]
    exact hx
  exact InhomogFracSobolev.toFracSobolev_injective
    (RealFracSobolev.toLp_injective (hlp0.trans RealFracSobolev.toLp_zero.symm))

end StationaryPredicates

/-! ### 5. Complex Harmonic Energy Space and Forward Fractional NLS Solutions -/

section ComplexFNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- Complex harmonic fractional Sobolev Hilbert space `H^s(E; ℂ) ∩ L²(E, ‖x‖² dx; ℂ)` (`0 < s`),
with Hilbert norm `‖ψ‖² = ‖ψ.re‖² + ‖ψ.im‖²`. -/
@[ext]
structure ComplexHarmonicFracSobolev {s : ℝ} (hs : 0 < s) where
  /-- Real component in `HarmonicFracSobolev E hs`. -/
  re : HarmonicFracSobolev E hs
  /-- Imaginary component in `HarmonicFracSobolev E hs`. -/
  im : HarmonicFracSobolev E hs

namespace ComplexHarmonicFracSobolev

variable {s : ℝ} {hs : 0 < s}

/-- Equivalence with the `ℓ²` Hilbert product `WithLp 2 (W × W)`. -/
def toWithLpEquiv :
    ComplexHarmonicFracSobolev E hs ≃ WithLp 2
      (HarmonicFracSobolev E hs × HarmonicFracSobolev E hs) where
  toFun ψ := WithLp.toLp 2 (ψ.re, ψ.im)
  invFun p := ⟨(WithLp.ofLp p).1, (WithLp.ofLp p).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Zero (ComplexHarmonicFracSobolev E hs) := ⟨⟨0, 0⟩⟩
instance : Add (ComplexHarmonicFracSobolev E hs) := ⟨fun ψ φ ↦ ⟨ψ.re + φ.re, ψ.im + φ.im⟩⟩
instance : Neg (ComplexHarmonicFracSobolev E hs) := ⟨fun ψ ↦ ⟨-ψ.re, -ψ.im⟩⟩
instance : Sub (ComplexHarmonicFracSobolev E hs) := ⟨fun ψ φ ↦ ⟨ψ.re - φ.re, ψ.im - φ.im⟩⟩
instance : SMul ℝ (ComplexHarmonicFracSobolev E hs) := ⟨fun c ψ ↦ ⟨c • ψ.re, c • ψ.im⟩⟩
instance : SMul ℕ (ComplexHarmonicFracSobolev E hs) := ⟨fun n ψ ↦ ⟨n • ψ.re, n • ψ.im⟩⟩
instance : SMul ℤ (ComplexHarmonicFracSobolev E hs) := ⟨fun n ψ ↦ ⟨n • ψ.re, n • ψ.im⟩⟩

@[simp] theorem re_zero : (0 : ComplexHarmonicFracSobolev E hs).re = 0 := rfl
@[simp] theorem im_zero : (0 : ComplexHarmonicFracSobolev E hs).im = 0 := rfl
@[simp] theorem re_add (ψ φ : ComplexHarmonicFracSobolev E hs) : (ψ + φ).re = ψ.re + φ.re := rfl
@[simp] theorem im_add (ψ φ : ComplexHarmonicFracSobolev E hs) : (ψ + φ).im = ψ.im + φ.im := rfl
@[simp] theorem re_neg (ψ : ComplexHarmonicFracSobolev E hs) : (-ψ).re = -ψ.re := rfl
@[simp] theorem im_neg (ψ : ComplexHarmonicFracSobolev E hs) : (-ψ).im = -ψ.im := rfl
@[simp] theorem re_sub (ψ φ : ComplexHarmonicFracSobolev E hs) : (ψ - φ).re = ψ.re - φ.re := rfl
@[simp] theorem im_sub (ψ φ : ComplexHarmonicFracSobolev E hs) : (ψ - φ).im = ψ.im - φ.im := rfl
@[simp] theorem re_smul (c : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (c • ψ).re = c • ψ.re := rfl
@[simp] theorem im_smul (c : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (c • ψ).im = c • ψ.im := rfl
instance instAddCommGroup : AddCommGroup (ComplexHarmonicFracSobolev E hs) :=
  fast_instance% toWithLpEquiv.injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (ComplexHarmonicFracSobolev E hs) :=
  fast_instance% toWithLpEquiv.injective.module ℝ
    { toFun := toWithLpEquiv, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Real inner product space core on `ComplexHarmonicFracSobolev E hs`. -/
abbrev innerCore : InnerProductSpace.Core ℝ (ComplexHarmonicFracSobolev E hs) where
  inner ψ φ := ⟪ψ.re, φ.re⟫_ℝ + ⟪ψ.im, φ.im⟫_ℝ
  conj_inner_symm ψ φ := by simp [real_inner_comm]
  re_inner_nonneg ψ := add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite ψ h0 := by
    change ⟪ψ.re, ψ.re⟫_ℝ + ⟪ψ.im, ψ.im⟫_ℝ = 0 at h0
    have h1 : 0 ≤ ⟪ψ.re, ψ.re⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪ψ.im, ψ.im⟫_ℝ := real_inner_self_nonneg
    ext1
    · exact inner_self_eq_zero.mp (le_antisymm (by linarith) h1)
    · exact inner_self_eq_zero.mp (le_antisymm (by linarith) h2)
  add_left _ _ _ := by simp [inner_add_left]; ring
  smul_left _ _ _ := by simp [inner_smul_left]; ring

instance instNormedAddCommGroup : NormedAddCommGroup (ComplexHarmonicFracSobolev E hs) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ (ComplexHarmonicFracSobolev E hs) :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

theorem inner_def (ψ φ : ComplexHarmonicFracSobolev E hs) :
    ⟪ψ, φ⟫_ℝ = ⟪ψ.re, φ.re⟫_ℝ + ⟪ψ.im, φ.im⟫_ℝ := rfl
theorem norm_sq_eq (ψ : ComplexHarmonicFracSobolev E hs) :
    ‖ψ‖ ^ 2 = ‖ψ.re‖ ^ 2 + ‖ψ.im‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Linear isometry with `WithLp 2 (W × W)`, yielding completeness. -/
def toWithLpLinearIsometryEquiv :
    ComplexHarmonicFracSobolev E hs ≃ₗᵢ[ℝ]
      WithLp 2 (HarmonicFracSobolev E hs × HarmonicFracSobolev E hs) where
  toFun := toWithLpEquiv
  invFun := toWithLpEquiv.symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    have hsq : ‖toWithLpEquiv ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_eq]; rfl
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg ψ))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))

instance instCompleteSpace : CompleteSpace (ComplexHarmonicFracSobolev E hs) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (toWithLpLinearIsometryEquiv.isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨toWithLpLinearIsometryEquiv.symm w, ?_⟩
  exact ((toWithLpLinearIsometryEquiv.symm.continuous.tendsto w).comp hw).congr fun n ↦
    toWithLpLinearIsometryEquiv.symm_apply_apply (u n)

/-- Underlying complex `L²(E; ℂ)` representative `re + i im`. -/
def toLp (ψ : ComplexHarmonicFracSobolev E hs) : Lp ℂ 2 (volume : Measure E) :=
  Complex.ofRealCLM.compLp ψ.re.toFracSobolev.toLp +
    Complex.I • Complex.ofRealCLM.compLp ψ.im.toFracSobolev.toLp

/-- Canonical embedding of a real profile `u ∈ HarmonicFracSobolev E hs`. -/
def ofReal (u : HarmonicFracSobolev E hs) : ComplexHarmonicFracSobolev E hs := ⟨u, 0⟩

/-- `U(1)` phase rotation `e^{iθ} ψ`. -/
def phaseRotate (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    ComplexHarmonicFracSobolev E hs where
  re := Real.cos θ • ψ.re - Real.sin θ • ψ.im
  im := Real.sin θ • ψ.re + Real.cos θ • ψ.im
@[simp] theorem norm_ofReal (u : HarmonicFracSobolev E hs) : ‖ofReal u‖ = ‖u‖ := by
  have hsq : ‖ofReal u‖ ^ 2 = ‖u‖ ^ 2 := by rw [norm_sq_eq]; simp [ofReal]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))
@[simp] theorem norm_phaseRotate (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    ‖phaseRotate θ ψ‖ = ‖ψ‖ := by
  have hsq : ‖phaseRotate θ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    dsimp only [phaseRotate]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right]
    simp only [mul_pow, sq_abs, conj_trivial]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg ψ))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Complex fractional kinetic energy `harmonicKineticEnergy ψ.re + harmonicKineticEnergy ψ.im`. -/
def kineticEnergy (ψ : ComplexHarmonicFracSobolev E hs) : ℝ :=
  harmonicKineticEnergy ψ.re + harmonicKineticEnergy ψ.im
theorem kineticEnergy_def (ψ : ComplexHarmonicFracSobolev E hs) :
    ψ.kineticEnergy = harmonicKineticEnergy ψ.re + harmonicKineticEnergy ψ.im := rfl
/-- Complex harmonic potential energy. -/
def potentialEnergy (ψ : ComplexHarmonicFracSobolev E hs) : ℝ :=
  harmonicPotentialEnergy ψ.re + harmonicPotentialEnergy ψ.im
theorem potentialEnergy_def (ψ : ComplexHarmonicFracSobolev E hs) :
    ψ.potentialEnergy = harmonicPotentialEnergy ψ.re + harmonicPotentialEnergy ψ.im := rfl
/-- Complex `L²` mass `harmonicMass ψ.re + harmonicMass ψ.im`. -/
def mass (ψ : ComplexHarmonicFracSobolev E hs) : ℝ :=
  harmonicMass ψ.re + harmonicMass ψ.im
theorem mass_def (ψ : ComplexHarmonicFracSobolev E hs) :
    ψ.mass = harmonicMass ψ.re + harmonicMass ψ.im := rfl
/-- Fractional NLS Hamiltonian energy `(1/2)(K(ψ) + P(ψ)) - (1/q) ∫ ‖ψ(x)‖^q dx`. -/
def hamiltonianEnergy (q : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) : ℝ :=
  (1 / 2) * (ψ.kineticEnergy + ψ.potentialEnergy) - (1 / q) * ∫ x : E, ‖ψ.toLp x‖ ^ q
theorem hamiltonianEnergy_def (q : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    ψ.hamiltonianEnergy q =
      (1 / 2) * (ψ.kineticEnergy + ψ.potentialEnergy) - (1 / q) * ∫ x : E, ‖ψ.toLp x‖ ^ q := rfl
/-- Sesquilinear Schrödinger form induced by `harmonicSchrodingerForm`. -/
def schrodingerSesqForm (Φ Ψ : ComplexHarmonicFracSobolev E hs) : ℂ :=
  ((harmonicSchrodingerForm Φ.re Ψ.re + harmonicSchrodingerForm Φ.im Ψ.im : ℝ) : ℂ) +
    Complex.I * ((harmonicSchrodingerForm Φ.re Ψ.im - harmonicSchrodingerForm Φ.im Ψ.re : ℝ) : ℂ)
theorem schrodingerSesqForm_def (Φ Ψ : ComplexHarmonicFracSobolev E hs) :
    schrodingerSesqForm Φ Ψ =
      ((harmonicSchrodingerForm Φ.re Ψ.re + harmonicSchrodingerForm Φ.im Ψ.im : ℝ) : ℂ) +
        Complex.I *
          ((harmonicSchrodingerForm Φ.re Ψ.im - harmonicSchrodingerForm Φ.im Ψ.re : ℝ) : ℂ) := rfl
theorem coeFn_toLp_ae (ψ : ComplexHarmonicFracSobolev E hs) :
    (ψ.toLp : E → ℂ) =ᵐ[volume] fun x : E ↦
      (ψ.re.toFracSobolev.toLp x : ℂ) + Complex.I * (ψ.im.toFracSobolev.toLp x : ℂ) := by
  unfold toLp
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp ψ.re.toFracSobolev.toLp)
      (Complex.I • Complex.ofRealCLM.compLp ψ.im.toFracSobolev.toLp),
    Complex.ofRealCLM.coeFn_compLp ψ.re.toFracSobolev.toLp,
    Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp ψ.im.toFracSobolev.toLp),
    Complex.ofRealCLM.coeFn_compLp ψ.im.toFracSobolev.toLp] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, smul_eq_mul]
  rfl

theorem norm_toLp_sq_ae (ψ : ComplexHarmonicFracSobolev E hs) :
    (fun x : E ↦ ‖ψ.toLp x‖ ^ 2) =ᵐ[volume] fun x : E ↦
      (ψ.re.toFracSobolev.toLp x) ^ 2 + (ψ.im.toFracSobolev.toLp x) ^ 2 := by
  filter_upwards [coeFn_toLp_ae ψ] with x hx
  rw [hx, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

theorem toLp_phaseRotate (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (phaseRotate θ ψ).toLp = Complex.exp ((θ : ℂ) * Complex.I) • ψ.toLp := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLp_ae (phaseRotate θ ψ),
    Lp.coeFn_smul (Complex.exp ((θ : ℂ) * Complex.I)) ψ.toLp, coeFn_toLp_ae ψ,
    Lp.coeFn_sub (Real.cos θ • ψ.re.toFracSobolev.toLp) (Real.sin θ • ψ.im.toFracSobolev.toLp),
    Lp.coeFn_add (Real.sin θ • ψ.re.toFracSobolev.toLp) (Real.cos θ • ψ.im.toFracSobolev.toLp),
    Lp.coeFn_smul (Real.cos θ) ψ.re.toFracSobolev.toLp,
    Lp.coeFn_smul (Real.sin θ) ψ.im.toFracSobolev.toLp,
    Lp.coeFn_smul (Real.sin θ) ψ.re.toFracSobolev.toLp,
    Lp.coeFn_smul (Real.cos θ) ψ.im.toFracSobolev.toLp]
    with x h1 h2 h3 hre him hc1 hs1 hs2 hc2
  rw [h1, h2, Pi.smul_apply, h3, Complex.exp_mul_I]
  change (((Real.cos θ • ψ.re.toFracSobolev - Real.sin θ • ψ.im.toFracSobolev).toLp x : ℝ) : ℂ) +
    Complex.I *
      (((Real.sin θ • ψ.re.toFracSobolev + Real.cos θ • ψ.im.toFracSobolev).toLp x : ℝ) : ℂ) = _
  rw [RealFracSobolev.toLp_sub, RealFracSobolev.toLp_add, RealFracSobolev.toLp_smul,
    RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul,
    hre, him, Pi.sub_apply, Pi.add_apply, hc1, hs1, hs2, hc2]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring
@[simp] theorem mass_phaseRotate (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (phaseRotate θ ψ).mass = ψ.mass := by
  dsimp only [mass, phaseRotate]
  rw [harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq,
    harmonicMass_eq_norm_toLp_sq, harmonicMass_eq_norm_toLp_sq]
  simp only [InhomogFracSobolev.toFracSobolev_sub, InhomogFracSobolev.toFracSobolev_add,
    InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_sub, RealFracSobolev.toLp_add,
    RealFracSobolev.toLp_smul, norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_left, inner_smul_right, conj_trivial]
  have hcs := Real.sin_sq_add_cos_sq θ
  nlinarith
@[simp] theorem hamiltonianEnergy_phaseRotate (q θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (phaseRotate θ ψ).hamiltonianEnergy q = ψ.hamiltonianEnergy q := by
  have hsum : (phaseRotate θ ψ).kineticEnergy + (phaseRotate θ ψ).potentialEnergy =
      ψ.kineticEnergy + ψ.potentialEnergy := by
    have h1 := norm_phaseRotate θ ψ
    have h2 : ∀ φ : ComplexHarmonicFracSobolev E hs,
        ‖φ‖ ^ 2 = φ.kineticEnergy + φ.potentialEnergy + φ.mass := fun φ ↦ by
      rw [norm_sq_eq, norm_sq_eq_harmonic, norm_sq_eq_harmonic]
      dsimp only [kineticEnergy, potentialEnergy, mass]; ring
    have hsq : ‖phaseRotate θ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [h1]
    rw [h2, h2, mass_phaseRotate] at hsq
    linarith
  have hnl : (∫ x : E, ‖(phaseRotate θ ψ).toLp x‖ ^ q) = ∫ x : E, ‖ψ.toLp x‖ ^ q := by
    rw [toLp_phaseRotate]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (Complex.exp ((θ : ℂ) * Complex.I)) ψ.toLp] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hamiltonianEnergy, hamiltonianEnergy, hsum, hnl]

end ComplexHarmonicFracSobolev

/-- Forward-time weak energy solution of the focusing fractional NLS with harmonic potential
`i ∂_t ψ = (-Δ)^s ψ + ‖x‖² ψ - ‖ψ‖^{q-2} ψ` on `[0, T)` (`0 < T ≤ ∞`). -/
def IsHarmonicFracNLSSolutionOn {s : ℝ} (hs : 0 < s) (q : ℝ) (T : ℝ≥0∞)
    (ψ : ℝ → ComplexHarmonicFracSobolev E hs) : Prop :=
  0 < T ∧
    ContinuousOn (fun t ↦ (ψ t).toLp) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
    ContinuousOn (fun t ↦ toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ t))
      {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
    (∀ Φ : ComplexHarmonicFracSobolev E hs,
      ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
        HasDerivWithinAt (fun τ ↦ ⟪Φ.toLp, (ψ τ).toLp⟫_ℂ)
          (-Complex.I * (ComplexHarmonicFracSobolev.schrodingerSesqForm Φ (ψ t) -
            ∫ x : E, (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) * ⟪Φ.toLp x, (ψ t).toLp x⟫_ℂ))
          {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T} t) ∧
    (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, (ψ t).mass = (ψ 0).mass) ∧
    (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
      (ψ t).hamiltonianEnergy q ≤ (ψ 0).hamiltonianEnergy q)

/-- **Orbital stability** (Grillakis–Shatah–Strauss Definition 1): for every `ε > 0`, there exists
`δ > 0` such that every forward fractional NLS weak energy solution `(T, ψ)` starting within `δ` of
`u` in `ComplexHarmonicFracSobolev E hs` stays within `ε` of `{e^{iθ} u : θ ∈ ℝ}` on `[0, T)`. -/
def IsHarmonicOrbitallyStable {s : ℝ} (hs : 0 < s) (q : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (T : ℝ≥0∞) (ψ : ℝ → ComplexHarmonicFracSobolev E hs),
      IsHarmonicFracNLSSolutionOn hs q T ψ →
      ‖ψ 0 - ComplexHarmonicFracSobolev.ofReal u‖ < δ →
      ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ∃ θ : ℝ,
        ‖ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
          (ComplexHarmonicFracSobolev.ofReal u)‖ < ε

theorem IsHarmonicFracNLSSolutionOn_def {s : ℝ} (hs : 0 < s) (q : ℝ) (T : ℝ≥0∞)
    (ψ : ℝ → ComplexHarmonicFracSobolev E hs) :
    IsHarmonicFracNLSSolutionOn hs q T ψ ↔
      0 < T ∧
        ContinuousOn (fun t ↦ (ψ t).toLp) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
        ContinuousOn (fun t ↦ toWeakSpace ℝ (ComplexHarmonicFracSobolev E hs) (ψ t))
          {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
        (∀ Φ : ComplexHarmonicFracSobolev E hs,
          ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
            HasDerivWithinAt (fun τ ↦ ⟪Φ.toLp, (ψ τ).toLp⟫_ℂ)
              (-Complex.I * (ComplexHarmonicFracSobolev.schrodingerSesqForm Φ (ψ t) -
                ∫ x : E, (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) * ⟪Φ.toLp x, (ψ t).toLp x⟫_ℂ))
              {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T} t) ∧
        (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, (ψ t).mass = (ψ 0).mass) ∧
        (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
          (ψ t).hamiltonianEnergy q ≤ (ψ 0).hamiltonianEnergy q) := Iff.rfl
theorem IsHarmonicOrbitallyStable_def {s : ℝ} (hs : 0 < s) (q : ℝ)
    (u : HarmonicFracSobolev E hs) :
    IsHarmonicOrbitallyStable hs q u ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (T : ℝ≥0∞) (ψ : ℝ → ComplexHarmonicFracSobolev E hs),
          IsHarmonicFracNLSSolutionOn hs q T ψ →
          ‖ψ 0 - ComplexHarmonicFracSobolev.ofReal u‖ < δ →
          ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ∃ θ : ℝ,
            ‖ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
              (ComplexHarmonicFracSobolev.ofReal u)‖ < ε := Iff.rfl
/-- **Orbital instability**: negation of `IsHarmonicOrbitallyStable`. -/
def IsHarmonicOrbitallyUnstable {s : ℝ} (hs : 0 < s) (q : ℝ)
    (u : HarmonicFracSobolev E hs) : Prop :=
  ¬ IsHarmonicOrbitallyStable hs q u

theorem IsHarmonicOrbitallyUnstable_def {s : ℝ} (hs : 0 < s) (q : ℝ)
    (u : HarmonicFracSobolev E hs) :
    IsHarmonicOrbitallyUnstable hs q u ↔ ¬ IsHarmonicOrbitallyStable hs q u := Iff.rfl
/-- **Standing-wave global solution theorem**: every weak solution `u` of the stationary equation
generates a global (`T = ⊤`) forward fractional NLS solution `t ↦ e^{-i λ t} u`. -/
theorem standingWave_isHarmonicFracNLSSolutionOn [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    IsHarmonicFracNLSSolutionOn hs q ⊤
      (fun t ↦ ComplexHarmonicFracSobolev.phaseRotate (-lam * t)
        (ComplexHarmonicFracSobolev.ofReal u)) := by
  set ψ : ℝ → ComplexHarmonicFracSobolev E hs := fun t ↦
    ComplexHarmonicFracSobolev.phaseRotate (-lam * t) (ComplexHarmonicFracSobolev.ofReal u)
  have hψ0 : ψ 0 = ComplexHarmonicFracSobolev.ofReal u := by
    ext <;> simp [ψ, ComplexHarmonicFracSobolev.phaseRotate, ComplexHarmonicFracSobolev.ofReal]
  have hψ_cont : Continuous ψ := by
    have hc1 : Continuous (fun t : ℝ ↦ Real.cos (-lam * t) • u) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const
    have hc2 : Continuous (fun t : ℝ ↦ Real.sin (-lam * t) • u) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const
    have hprod : Continuous (fun t : ℝ ↦ ((ψ t).re, (ψ t).im)) :=
      Continuous.prodMk (by simpa [ψ, ComplexHarmonicFracSobolev.phaseRotate,
        ComplexHarmonicFracSobolev.ofReal] using hc1)
        (by simpa [ψ, ComplexHarmonicFracSobolev.phaseRotate,
          ComplexHarmonicFracSobolev.ofReal] using hc2)
    have hwlp := (WithLp.prodContinuousLinearEquiv 2 ℝ
      (HarmonicFracSobolev E hs) (HarmonicFracSobolev E hs)).symm.continuous.comp hprod
    exact (ComplexHarmonicFracSobolev.toWithLpLinearIsometryEquiv.symm.continuous.comp hwlp).congr
      fun _ ↦ rfl
  have htoLp_clm : Continuous (ComplexHarmonicFracSobolev.toLp (E := E) (hs := hs)) := by
    let pEquiv := WithLp.prodContinuousLinearEquiv 2 ℝ
      (HarmonicFracSobolev E hs) (HarmonicFracSobolev E hs)
    have hre_c : Continuous (fun φ : ComplexHarmonicFracSobolev E hs ↦ φ.re) :=
      continuous_fst.comp
        (pEquiv.continuous.comp ComplexHarmonicFracSobolev.toWithLpLinearIsometryEquiv.continuous)
    have him_c : Continuous (fun φ : ComplexHarmonicFracSobolev E hs ↦ φ.im) :=
      continuous_snd.comp
        (pEquiv.continuous.comp ComplexHarmonicFracSobolev.toWithLpLinearIsometryEquiv.continuous)
    have hL2 := (InhomogFracSobolev.toL2CLM (E := E) hs aestronglyMeasurable_harmonicPot
      harmonicPot_nonneg).continuous
    have hc_ofReal := (Complex.ofRealCLM.compLpL 2 (volume : Measure E)).continuous
    have hre_lp : Continuous (fun φ : ComplexHarmonicFracSobolev E hs ↦
        Complex.ofRealCLM.compLp φ.re.toFracSobolev.toLp) :=
      (hc_ofReal.comp (hL2.comp hre_c)).congr fun φ ↦ by
        simp only [Function.comp_apply, InhomogFracSobolev.toL2CLM_apply]; rfl
    have him_lp : Continuous (fun φ : ComplexHarmonicFracSobolev E hs ↦
        Complex.ofRealCLM.compLp φ.im.toFracSobolev.toLp) :=
      (hc_ofReal.comp (hL2.comp him_c)).congr fun φ ↦ by
        simp only [Function.comp_apply, InhomogFracSobolev.toL2CLM_apply]; rfl
    exact hre_lp.add ((continuous_const : Continuous fun _ ↦ Complex.I).smul him_lp)
  refine ⟨ENNReal.zero_lt_top, (htoLp_clm.comp hψ_cont).continuousOn,
    ((toWeakSpaceCLM ℝ (ComplexHarmonicFracSobolev E hs)).continuous.comp hψ_cont).continuousOn,
    fun Φ t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · set uC := ComplexHarmonicFracSobolev.ofReal u
    have hinner_eq : ∀ τ : ℝ, ⟪Φ.toLp, (ψ τ).toLp⟫_ℂ =
        Complex.exp ((-lam * τ : ℝ) * Complex.I) * ⟪Φ.toLp, uC.toLp⟫_ℂ := fun τ ↦ by
      dsimp only [ψ]
      rw [ComplexHarmonicFracSobolev.toLp_phaseRotate, inner_smul_right]
    have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (-lam * τ))
        (-Real.sin (-lam * t) * (-lam)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * τ) (-lam) t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul (-lam)
      exact (Real.hasDerivAt_cos (-lam * t)).comp t hlin
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (-lam * τ))
        (Real.cos (-lam * t) * (-lam)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * τ) (-lam) t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul (-lam)
      exact (Real.hasDerivAt_sin (-lam * t)).comp t hlin
    let mulC (z : ℂ) : ℝ →L[ℝ] ℂ :=
      (LinearMap.mkContinuous
        { toFun := fun r : ℝ ↦ (r : ℂ) * z
          map_add' := fun a b ↦ by push_cast; ring
          map_smul' := fun c a ↦ by simp; ring }
        ‖z‖ fun r ↦ by simp [mul_comm])
    have hlhs_d : HasDerivAt (fun τ : ℝ ↦ ⟪Φ.toLp, (ψ τ).toLp⟫_ℂ)
        ((-Complex.I) * ((lam : ℂ) * Complex.exp ((-lam * t : ℝ) * Complex.I) *
          ⟪Φ.toLp, uC.toLp⟫_ℂ)) t := by
      have hc1 : HasDerivAt (fun τ : ℝ ↦ (Real.cos (-lam * τ) : ℂ) * ⟪Φ.toLp, uC.toLp⟫_ℂ)
          (((-Real.sin (-lam * t) * (-lam) : ℝ) : ℂ) * ⟪Φ.toLp, uC.toLp⟫_ℂ) t :=
        ((mulC ⟪Φ.toLp, uC.toLp⟫_ℂ).hasFDerivAt).comp_hasDerivAt t hcos
      have hc2 : HasDerivAt
          (fun τ : ℝ ↦ (Real.sin (-lam * τ) : ℂ) * (Complex.I * ⟪Φ.toLp, uC.toLp⟫_ℂ))
          (((Real.cos (-lam * t) * (-lam) : ℝ) : ℂ) * (Complex.I * ⟪Φ.toLp, uC.toLp⟫_ℂ)) t :=
        ((mulC (Complex.I * ⟪Φ.toLp, uC.toLp⟫_ℂ)).hasFDerivAt).comp_hasDerivAt t hsin
      have hsum := hc1.add hc2
      refine (hsum.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)).congr_deriv ?_
      · rw [hinner_eq τ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Pi.add_apply]
        ring
      · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hpair_uC : ⟪Φ.toLp, uC.toLp⟫_ℂ =
        ((⟪Φ.re.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ : ℝ) : ℂ) -
          Complex.I * ((⟪Φ.im.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ : ℝ) : ℂ) := by
      rw [L2.inner_def, inner_toLp_eq_integral, inner_toLp_eq_integral]
      have hint_re : Integrable (fun x : E ↦
          Φ.re.toFracSobolev.toLp x * u.toFracSobolev.toLp x) volume :=
        (L2.integrable_inner (𝕜 := ℝ) Φ.re.toFracSobolev.toLp u.toFracSobolev.toLp).congr
          (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
      have hint_im : Integrable (fun x : E ↦
          Φ.im.toFracSobolev.toLp x * u.toFracSobolev.toLp x) volume :=
        (L2.integrable_inner (𝕜 := ℝ) Φ.im.toFracSobolev.toLp u.toFracSobolev.toLp).congr
          (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
      change (∫ x : E, ⟪Φ.toLp x, uC.toLp x⟫_ℂ) =
        Complex.ofRealCLM (∫ x : E, Φ.re.toFracSobolev.toLp x * u.toFracSobolev.toLp x) -
          Complex.I *
            Complex.ofRealCLM (∫ x : E, Φ.im.toFracSobolev.toLp x * u.toFracSobolev.toLp x)
      rw [← Complex.ofRealCLM.integral_comp_comm hint_re,
        ← Complex.ofRealCLM.integral_comp_comm hint_im, ← integral_const_mul,
        ← integral_sub (Complex.ofRealCLM.integrable_comp hint_re)
          ((Complex.ofRealCLM.integrable_comp hint_im).const_mul Complex.I)]
      refine integral_congr_ae ?_
      filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae Φ,
        ComplexHarmonicFracSobolev.coeFn_toLp_ae uC,
        Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hΦ huC hz
      have huC' : uC.toLp x = (u.toFracSobolev.toLp x : ℂ) := by
        rw [huC]
        change (u.toFracSobolev.toLp x : ℂ) +
          Complex.I * (((0 : HarmonicFracSobolev E hs).toFracSobolev.toLp x : ℝ) : ℂ) = _
        rw [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero, hz,
          Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
      rw [hΦ, huC', RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofReal]
      simp only [Complex.ofRealCLM_apply]
      push_cast; ring
    have hsesq : ComplexHarmonicFracSobolev.schrodingerSesqForm Φ (ψ t) =
        Complex.exp ((-lam * t : ℝ) * Complex.I) *
          (((harmonicSchrodingerForm u Φ.re : ℝ) : ℂ) -
            Complex.I * ((harmonicSchrodingerForm u Φ.im : ℝ) : ℂ)) := by
      dsimp only [ψ, uC, ComplexHarmonicFracSobolev.schrodingerSesqForm,
        ComplexHarmonicFracSobolev.phaseRotate, ComplexHarmonicFracSobolev.ofReal]
      rw [Complex.exp_mul_I]
      have hsmul_r : ∀ (v : HarmonicFracSobolev E hs) (a : ℝ) (w : HarmonicFracSobolev E hs),
          harmonicSchrodingerForm v (a • w) = a * harmonicSchrodingerForm v w := fun v a w ↦ by
        have h := ContinuousLinearMap.map_smul (harmonicShiftedFormCLM hs 0 v) a w
        simp only [harmonicShiftedFormCLM_apply, zero_mul, sub_zero, smul_eq_mul] at h
        exact h
      simp only [smul_zero, sub_zero, add_zero, hsmul_r,
        harmonicSchrodingerForm_symm Φ.re u, harmonicSchrodingerForm_symm Φ.im u]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hnl : (∫ x : E, (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) * ⟪Φ.toLp x, (ψ t).toLp x⟫_ℂ) =
        Complex.exp ((-lam * t : ℝ) * Complex.I) *
          (((∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
              u.toFracSobolev.toLp x * Φ.re.toFracSobolev.toLp x : ℝ) : ℂ) -
            Complex.I * ((∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
              u.toFracSobolev.toLp x * Φ.im.toFracSobolev.toLp x : ℝ) : ℂ)) := by
      have hint1 := integrable_rpow_sub_two_mul_mul hq u u Φ.re
      have hint2 := integrable_rpow_sub_two_mul_mul hq u u Φ.im
      change _ = Complex.exp ((-lam * t : ℝ) * Complex.I) *
        (Complex.ofRealCLM (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
            u.toFracSobolev.toLp x * Φ.re.toFracSobolev.toLp x) -
          Complex.I * Complex.ofRealCLM (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
            u.toFracSobolev.toLp x * Φ.im.toFracSobolev.toLp x))
      rw [← Complex.ofRealCLM.integral_comp_comm hint1,
        ← Complex.ofRealCLM.integral_comp_comm hint2, ← integral_const_mul,
        ← integral_sub (Complex.ofRealCLM.integrable_comp hint1)
          ((Complex.ofRealCLM.integrable_comp hint2).const_mul Complex.I), ← integral_const_mul]
      refine integral_congr_ae ?_
      have heq_t : (ψ t).toLp = Complex.exp ((-lam * t : ℝ) * Complex.I) • uC.toLp :=
        ComplexHarmonicFracSobolev.toLp_phaseRotate (-lam * t) uC
      filter_upwards [Lp.coeFn_smul (Complex.exp ((-lam * t : ℝ) * Complex.I)) uC.toLp,
        ComplexHarmonicFracSobolev.coeFn_toLp_ae Φ,
        ComplexHarmonicFracSobolev.coeFn_toLp_ae uC,
        Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hsmx hΦx huCx hz
      have huCx' : uC.toLp x = (u.toFracSobolev.toLp x : ℂ) := by
        rw [huCx]
        change (u.toFracSobolev.toLp x : ℂ) +
          Complex.I * (((0 : HarmonicFracSobolev E hs).toFracSobolev.toLp x : ℝ) : ℂ) = _
        rw [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero, hz,
          Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
      have hpt : (ψ t).toLp x =
          Complex.exp ((-lam * t : ℝ) * Complex.I) * (u.toFracSobolev.toLp x : ℂ) := by
        rw [heq_t, hsmx, Pi.smul_apply, huCx', smul_eq_mul]
      rw [hpt, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, hΦx, RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.conj_ofReal]
      simp only [Complex.ofRealCLM_apply]
      push_cast; ring
    have hrhs_eq : ComplexHarmonicFracSobolev.schrodingerSesqForm Φ (ψ t) -
        (∫ x : E, (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) * ⟪Φ.toLp x, (ψ t).toLp x⟫_ℂ) =
        (lam : ℂ) * Complex.exp ((-lam * t : ℝ) * Complex.I) * ⟪Φ.toLp, uC.toLp⟫_ℂ := by
      rw [hsesq, hnl, hpair_uC]
      have h1 := hu Φ.re
      have h2 := hu Φ.im
      have hr1 : harmonicSchrodingerForm u Φ.re -
          (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
            u.toFracSobolev.toLp x * Φ.re.toFracSobolev.toLp x) =
          lam * ⟪Φ.re.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ := by
        rw [real_inner_comm]; linarith
      have hr2 : harmonicSchrodingerForm u Φ.im -
          (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
            u.toFracSobolev.toLp x * Φ.im.toFracSobolev.toLp x) =
          lam * ⟪Φ.im.toFracSobolev.toLp, u.toFracSobolev.toLp⟫_ℝ := by
        rw [real_inner_comm]; linarith
      have hc1 := congrArg (Complex.ofReal : ℝ → ℂ) hr1
      have hc2 := congrArg (Complex.ofReal : ℝ → ℂ) hr2
      push_cast at hc1 hc2
      linear_combination Complex.exp ((-lam * t : ℝ) * Complex.I) * hc1 -
        Complex.exp ((-lam * t : ℝ) * Complex.I) * Complex.I * hc2
    rw [hrhs_eq]
    exact hlhs_d.hasDerivWithinAt
  · dsimp only [ψ]
    rw [ComplexHarmonicFracSobolev.mass_phaseRotate, ComplexHarmonicFracSobolev.mass_phaseRotate]
  · dsimp only [ψ]
    rw [ComplexHarmonicFracSobolev.hamiltonianEnergy_phaseRotate,
      ComplexHarmonicFracSobolev.hamiltonianEnergy_phaseRotate]

/-- **Exclusion of discontinuous jump trajectories**: a step jump from a nonzero state `ψ₀` at
`t = 0` to `0` for `t > 0` cannot satisfy `IsHarmonicFracNLSSolutionOn`. -/
theorem not_isHarmonicFracNLSSolutionOn_jump_to_zero {s q : ℝ} (hs : 0 < s) {T : ℝ≥0∞}
    {ψ₀ : ComplexHarmonicFracSobolev E hs} (hψ₀ : ψ₀ ≠ 0) :
    ¬ IsHarmonicFracNLSSolutionOn hs q T (fun t ↦ if t = 0 then ψ₀ else 0) := by
  intro ⟨hT_pos, _, hweak, _, _, _⟩
  set ψ : ℝ → ComplexHarmonicFracSobolev E hs := fun t ↦ if t = 0 then ψ₀ else 0
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
    simp [hT_pos]
  have hw0 := hweak 0 h0_mem
  rw [ContinuousWithinAt, tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw0
  have hself := hw0 (innerSL ℝ ψ₀)
  set r₀ : ℝ := if T = ⊤ then 1 / 2 else T.toReal / 2
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    split_ifs with htop
    · norm_num
    · exact half_pos (ENNReal.toReal_pos hT_pos.ne' htop)
  set seq : ℕ → ℝ := fun n ↦ r₀ * (1 / ((n : ℝ) + 1))
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ mul_pos hr₀_pos (by positivity)
  have hseq_mem : ∀ n, seq n ∈ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} := fun n ↦ by
    refine ⟨(hseq_pos n).le, ?_⟩
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hle_r₀ : seq n ≤ r₀ := by
      dsimp only [seq]
      nlinarith
    dsimp only [r₀] at hle_r₀
    split_ifs at hle_r₀ with htop
    · rw [htop]; exact ENNReal.ofReal_lt_top
    · have hT_pos' : 0 < T.toReal := ENNReal.toReal_pos hT_pos.ne' htop
      calc ENNReal.ofReal (seq n) < ENNReal.ofReal T.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hT_pos').mpr (by linarith)
        _ = T := ENNReal.ofReal_toReal htop
  have hseq_lim : Tendsto seq atTop (𝓝 0) := by
    simpa [seq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r₀
  have hseq_nhds : Tendsto seq atTop (𝓝[{t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, .of_forall hseq_mem⟩
  have heval := hself.comp hseq_nhds
  have hzero_seq : ∀ n, innerSL ℝ ψ₀ (ψ (seq n)) = 0 := fun n ↦ by
    have hψ_n : ψ (seq n) = 0 := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hseq_pos n).ne'
    rw [hψ_n, map_zero]
  have hlim0 : Tendsto (fun n ↦ innerSL ℝ ψ₀ (ψ (seq n))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hzero_seq n).symm
  have heq : innerSL ℝ ψ₀ (ψ 0) = 0 := tendsto_nhds_unique heval hlim0
  have hψ_0 : ψ 0 = ψ₀ := ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0
  rw [hψ_0, innerSL_apply_apply, real_inner_self_eq_norm_sq] at heq
  exact hψ₀ (norm_eq_zero.mp (sq_eq_zero_iff.mp heq))

end ComplexFNLS

end PaperLib.RealFracSobolev
