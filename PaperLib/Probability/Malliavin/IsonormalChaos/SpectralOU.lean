module

public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos

/-!
# Spectral Ornstein–Uhlenbeck Semigroup and Sharp Spectral Poincaré Inequality

This module develops the spectral Ornstein–Uhlenbeck contraction semigroup and the spectral
Dirichlet energy and Poincaré inequality on `(ι → ℝ, γ^ι)` (`γ = gaussianReal 0 1`), building on
the multivariate Wiener–Itô chaos decomposition in
`PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos`:

1. **Spectral Ornstein–Uhlenbeck semigroup**: self-adjoint contraction semigroup
   `ProbabilityTheory.spectralOUSemigroup` diagonalized by the multivariate Hermite basis and
   Wiener–Itô chaos projections, with `e ^ (-2 * t)` exponential variance decay for centered
   functionals.
2. **Spectral Dirichlet energy and sharp Poincaré inequality**: `ℝ≥0∞`-valued
   `ProbabilityTheory.spectralDirichletEnergy`, chaos-shell representation, unconditional `ℝ≥0∞`
   and real spectral Poincaré inequalities `Var[F; γ^ι] ≤ ∑' a, |a| * ‖repr F a‖ ^ 2`, and sharp
   equality characterization (`∀ n ≥ 2, wienerChaosProj ι n F = 0`).

## Main declarations

* `ProbabilityTheory.spectralOUSemigroup`, `ProbabilityTheory.spectralOUSemigroup_zero`,
  `ProbabilityTheory.spectralOUSemigroup_add`,
  `ProbabilityTheory.isSelfAdjoint_spectralOUSemigroup`,
  `ProbabilityTheory.norm_spectralOUSemigroup_le_one`,
  `ProbabilityTheory.spectralOUSemigroup_gaussianHermitePiBasis`,
  `ProbabilityTheory.wienerChaosProj_spectralOUSemigroup`,
  `ProbabilityTheory.norm_spectralOUSemigroup_sq_le_of_wienerChaosProj_zero`.
* `ProbabilityTheory.spectralDirichletEnergy`,
  `ProbabilityTheory.spectralDirichletEnergy_eq_tsum_norm_wienerChaosProj_sq`,
  `ProbabilityTheory.spectralDirichletEnergy_lt_top_iff_summable`,
  `ProbabilityTheory.toReal_spectralDirichletEnergy`,
  `ProbabilityTheory.tsum_deg_mul_norm_repr_sq_eq_tsum_wienerChaosProj`,
  `ProbabilityTheory.variance_le_tsum_multiIndexDeg_mul_norm_repr_sq`,
  `ProbabilityTheory.variance_eq_tsum_multiIndexDeg_mul_norm_repr_sq_iff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal lp

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Spectral Ornstein–Uhlenbeck Semigroup and Exponential Variance Decay -/

section SpectralOUSemigroup

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The **spectral Ornstein–Uhlenbeck semigroup** `spectralOUSemigroup ι t` (`t : ℝ≥0`) on
`L²(γ^ι)`, multiplying each multivariate Hermite mode `Ψ_a` by `exp (-|a| * t)`. -/
def spectralOUSemigroup (t : ℝ≥0) : Lp ℝ 2 γ[ι] →L[ℝ] Lp ℝ 2 γ[ι] :=
  let m : (ι → ℕ) → ℝ := fun a ↦ Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ))
  have hm_le : ∀ a, |m a| ≤ 1 := fun a ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hnn : 0 ≤ (multiIndexDeg a : ℝ) * (t : ℝ) := by positivity
    linarith
  let mulCLM : ℓ²(ι → ℕ, ℝ) →L[ℝ] ℓ²(ι → ℕ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun a ↦ m a * f a, (lp.memℓp f).mono' fun a ↦ by
          change ‖m a * f a‖ ≤ ‖f a‖; rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hm_le a) (norm_nonneg _)).trans_eq (one_mul _)⟩
        map_add' := fun f g ↦ by ext a; exact mul_add (m a) (f a) (g a)
        map_smul' := fun c f ↦ by ext a; simp [mul_left_comm] }
      1 fun f ↦ by
        rw [one_mul]; refine lp.norm_mono two_ne_zero fun a ↦ ?_
        change ‖m a * f a‖ ≤ ‖f a‖; rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hm_le a) (norm_nonneg _)).trans_eq (one_mul _)
  (TauCeti.gaussianHermitePiBasis ℝ ι).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mulCLM.comp
      (TauCeti.gaussianHermitePiBasis ℝ ι).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Multivariate Hermite coordinates of `spectralOUSemigroup ι t F`. -/
@[simp, grind =]
theorem gaussianHermitePiBasis_repr_spectralOUSemigroup (t : ℝ≥0)
    (F : Lp ℝ 2 γ[ι]) (a : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (spectralOUSemigroup ι t F) a =
      Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) *
        (TauCeti.gaussianHermitePiBasis ℝ ι).repr F a := by
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  have hsymm : ∀ g : ℓ²(ι → ℕ, ℝ),
      b.repr (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap g) = g :=
    fun g ↦ b.repr.apply_symm_apply g
  dsimp only [spectralOUSemigroup, ContinuousLinearMap.comp_apply]; rw [hsymm]; rfl

/-- Unconditional Hermite series representation of `spectralOUSemigroup ι t F`. -/
theorem hasSum_spectralOUSemigroup (t : ℝ≥0) (F : Lp ℝ 2 γ[ι]) :
    HasSum
      (fun a : ι → ℕ ↦
        (Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) *
          (TauCeti.gaussianHermitePiBasis ℝ ι).repr F a) •
            TauCeti.gaussianHermitePiBasis ℝ ι a)
      (spectralOUSemigroup ι t F) := by
  simpa only [gaussianHermitePiBasis_repr_spectralOUSemigroup] using
    (TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_repr (spectralOUSemigroup ι t F)

/-- At `t = 0`, `spectralOUSemigroup ι 0 = ContinuousLinearMap.id ℝ _`. -/
@[simp]
theorem spectralOUSemigroup_zero :
    spectralOUSemigroup ι 0 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun F ↦ ?_
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective; ext a; simp

/-- Semigroup law for `spectralOUSemigroup`:
`spectralOUSemigroup ι (s + t) = (spectralOUSemigroup ι s).comp (spectralOUSemigroup ι t)`. -/
theorem spectralOUSemigroup_add (s t : ℝ≥0) :
    spectralOUSemigroup ι (s + t) =
      (spectralOUSemigroup ι s).comp (spectralOUSemigroup ι t) := by
  refine ContinuousLinearMap.ext fun F ↦ ?_
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective; ext a
  simp only [ContinuousLinearMap.comp_apply, gaussianHermitePiBasis_repr_spectralOUSemigroup,
    NNReal.coe_add, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `spectralOUSemigroup ι t` is self-adjoint on `L²(γ^ι)`. -/
theorem isSelfAdjoint_spectralOUSemigroup (t : ℝ≥0) :
    IsSelfAdjoint (spectralOUSemigroup ι t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro F G
  change inner ℝ (spectralOUSemigroup ι t F) G = inner ℝ F (spectralOUSemigroup ι t G)
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  rw [← b.repr.inner_map_map (spectralOUSemigroup ι t F) G,
    ← b.repr.inner_map_map F (spectralOUSemigroup ι t G), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun a ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup,
    gaussianHermitePiBasis_repr_spectralOUSemigroup]; ring

/-- `spectralOUSemigroup ι t` is a linear contraction: `‖spectralOUSemigroup ι t‖ ≤ 1`. -/
theorem norm_spectralOUSemigroup_le_one (t : ℝ≥0) : ‖spectralOUSemigroup ι t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun F ↦ ?_
  rw [one_mul, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr.norm_map (spectralOUSemigroup ι t F),
    ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr.norm_map F]
  refine lp.norm_mono two_ne_zero fun a ↦ ?_
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup, norm_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ (multiIndexDeg a : ℝ) * (t : ℝ) := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (one_mul _)

/-- Eigenfunction action `spectralOUSemigroup ι t (Ψ_a) = exp (-|a| * t) • Ψ_a`. -/
theorem spectralOUSemigroup_gaussianHermitePiBasis (t : ℝ≥0) (a : ι → ℕ) :
    spectralOUSemigroup ι t (TauCeti.gaussianHermitePiBasis ℝ ι a) =
      Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) • TauCeti.gaussianHermitePiBasis ℝ ι a := by
  classical
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  apply b.repr.injective; ext c
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal c a]
  split_ifs with hca
  · subst hca; ring
  · simp

/-- Eigenvalue commutation:
`wienerChaosProj ι n (spectralOUSemigroup ι t F) = exp (-n * t) • wienerChaosProj ι n F`. -/
@[simp]
theorem wienerChaosProj_spectralOUSemigroup (n : ℕ) (t : ℝ≥0) (F : Lp ℝ 2 γ[ι]) :
    wienerChaosProj ι n (spectralOUSemigroup ι t F) =
      Real.exp (-(n : ℝ) * (t : ℝ)) • wienerChaosProj ι n F := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective; ext a
  rw [gaussianHermitePiBasis_repr_wienerChaosProj, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, gaussianHermitePiBasis_repr_wienerChaosProj,
    gaussianHermitePiBasis_repr_spectralOUSemigroup]
  split_ifs with ha
  · have hdeg : multiIndexDeg a = n := by simpa using ha
    rw [hdeg]
  · rw [mul_zero]

/-- Action of `spectralOUSemigroup ι t` on `wienerChaosProj ι n F`. -/
@[simp]
theorem spectralOUSemigroup_wienerChaosProj (n : ℕ) (t : ℝ≥0) (F : Lp ℝ 2 γ[ι]) :
    spectralOUSemigroup ι t (wienerChaosProj ι n F) =
      Real.exp (-(n : ℝ) * (t : ℝ)) • wienerChaosProj ι n F := by
  apply (TauCeti.gaussianHermitePiBasis ℝ ι).repr.injective; ext a
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, gaussianHermitePiBasis_repr_wienerChaosProj]
  split_ifs with ha
  · have hdeg : multiIndexDeg a = n := by simpa using ha
    rw [hdeg]
  · rw [mul_zero, mul_zero]

/-- **Exponential `L²` variance decay**: when `wienerChaosProj ι 0 F = 0`,
`‖spectralOUSemigroup ι t F‖ ^ 2 ≤ Real.exp (-2 * t) * ‖F‖ ^ 2`. -/
theorem norm_spectralOUSemigroup_sq_le_of_wienerChaosProj_zero (t : ℝ≥0)
    {F : Lp ℝ 2 γ[ι]} (hF0 : wienerChaosProj ι 0 F = 0) :
    ‖spectralOUSemigroup ι t F‖ ^ 2 ≤ Real.exp (-2 * (t : ℝ)) * ‖F‖ ^ 2 := by
  let b := TauCeti.gaussianHermitePiBasis ℝ ι
  have hc0 : b.repr F 0 = 0 := by
    have h0 := congrArg (fun G ↦ b.repr G 0) hF0
    rw [gaussianHermitePiBasis_repr_wienerChaosProj, b.repr.map_zero, FunLike.coe_zero,
      Pi.zero_apply, ite_eq_left (by simp)] at h0
    exact h0
  have hsum_lhs : HasSum (fun a : ι → ℕ ↦ ‖b.repr (spectralOUSemigroup ι t F) a‖ ^ 2)
      (‖spectralOUSemigroup ι t F‖ ^ 2) := by
    simpa only [b.repr_apply_apply] using b.hasSum_norm_inner_sq (spectralOUSemigroup ι t F)
  have hsum_rhs : HasSum (fun a : ι → ℕ ↦ Real.exp (-2 * (t : ℝ)) * ‖b.repr F a‖ ^ 2)
      (Real.exp (-2 * (t : ℝ)) * ‖F‖ ^ 2) := by
    have hp : HasSum (fun a : ι → ℕ ↦ ‖b.repr F a‖ ^ 2) (‖F‖ ^ 2) := by
      simpa only [b.repr_apply_apply] using b.hasSum_norm_inner_sq F
    exact hp.mul_left (Real.exp (-2 * (t : ℝ)))
  refine hasSum_le (fun a ↦ ?_) hsum_lhs hsum_rhs
  rw [gaussianHermitePiBasis_repr_spectralOUSemigroup, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases ha : a = 0
  · subst ha; rw [hc0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · have hdeg_pos : 1 ≤ multiIndexDeg a := by
      have hne : multiIndexDeg a ≠ 0 := mt multiIndexDeg_eq_zero_iff.mp ha; omega
    have hexp_le : Real.exp (-(multiIndexDeg a : ℝ) * (t : ℝ)) ^ 2 ≤ Real.exp (-2 * (t : ℝ)) := by
      rw [sq, ← Real.exp_add, Real.exp_le_exp]
      have hdeg_real : (1 : ℝ) ≤ (multiIndexDeg a : ℝ) := by exact_mod_cast hdeg_pos
      nlinarith [t.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)

end SpectralOUSemigroup

/-! ### 2. Spectral Dirichlet Energy and Sharp Spectral Poincaré Inequality -/

section SpectralPoincare

variable {ι : Type*} [Fintype ι]

/-- The **spectral Dirichlet energy** `spectralDirichletEnergy F : ℝ≥0∞` of `F ∈ L²(γ^ι)`, valued in
`ℝ≥0∞` so infinite energy is represented as `⊤` without `tsum` junk-value collapse. -/
def spectralDirichletEnergy (F : Lp ℝ 2 γ[ι]) : ℝ≥0∞ :=
  ∑' a : ι → ℕ, (multiIndexDeg a : ℝ≥0∞) *
    ENNReal.ofReal (‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)

/-- Definitional expansion of `spectralDirichletEnergy F`. -/
lemma spectralDirichletEnergy_def (F : Lp ℝ 2 γ[ι]) :
    spectralDirichletEnergy F = ∑' a : ι → ℕ, (multiIndexDeg a : ℝ≥0∞) *
      ENNReal.ofReal (‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) := rfl

/-- The spectral Dirichlet energy of the zero observable is `0`. -/
@[simp]
lemma spectralDirichletEnergy_zero : spectralDirichletEnergy (0 : Lp ℝ 2 γ[ι]) = 0 := by
  simp [spectralDirichletEnergy]

private lemma tsum_ennreal_eq_tsum_multiIndexFiber (g : (ι → ℕ) → ℝ≥0∞) :
    ∑' a : ι → ℕ, g a = ∑' n : ℕ, ∑ a ∈ multiIndexFiber ι n, g a := by
  rw [← tsum_fiberwise g multiIndexDeg]
  refine tsum_congr fun n ↦ ?_
  have hsub : multiIndexDeg ⁻¹' ({n} : Set ℕ) = (multiIndexFiber ι n : Set (ι → ℕ)) := by
    ext a; simp
  rw [tsum_congr_set_coe g hsub]; exact Finset.tsum_subtype (multiIndexFiber ι n) g

private lemma hasSum_fiber_multiIndex {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    {g : (ι → ℕ) → E} {s : E} (hg : HasSum g s) :
    HasSum (fun n : ℕ ↦ ∑ a ∈ multiIndexFiber ι n, g a) s := by
  refine (hg.tsum_fiberwise multiIndexDeg).congr_fun fun n ↦ ?_
  have hsub : multiIndexDeg ⁻¹' ({n} : Set ℕ) = (multiIndexFiber ι n : Set (ι → ℕ)) := by
    ext a; simp
  rw [tsum_congr_set_coe g hsub]; exact (Finset.tsum_subtype (multiIndexFiber ι n) g).symm

/-- Chaos-shell representation:
`spectralDirichletEnergy F = ∑' n, (n + 1) * ofReal (‖wienerChaosProj ι (n + 1) F‖ ^ 2)`. -/
theorem spectralDirichletEnergy_eq_tsum_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    spectralDirichletEnergy F =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖wienerChaosProj ι (n + 1) F‖ ^ 2) := by
  rw [spectralDirichletEnergy, tsum_ennreal_eq_tsum_multiIndexFiber]
  have hterm : ∀ n : ℕ,
      (∑ a ∈ multiIndexFiber ι n,
        (multiIndexDeg a : ℝ≥0∞) *
          ENNReal.ofReal (‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) =
        (n : ℝ≥0∞) * ENNReal.ofReal (‖wienerChaosProj ι n F‖ ^ 2) := fun n ↦ by
    rw [norm_wienerChaosProj_sq, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg : multiIndexDeg a = n := by simpa using ha
    rw [hdeg]
  simp_rw [hterm]
  have hshift := tsum_eq_zero_add'
    (f := fun n : ℕ ↦ (n : ℝ≥0∞) * ENNReal.ofReal (‖wienerChaosProj ι n F‖ ^ 2))
    CompleteLattice.summable
  rw [hshift]; simp

/-- Finiteness `spectralDirichletEnergy F < ∞` iff `fun a ↦ |a| * ‖repr F a‖ ^ 2` is summable. -/
theorem spectralDirichletEnergy_lt_top_iff_summable (F : Lp ℝ 2 γ[ι]) :
    spectralDirichletEnergy F < ∞ ↔
      Summable (fun a : ι → ℕ ↦
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) := by
  let term : (ι → ℕ) → ℝ≥0 := fun a ↦
    ⟨(multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2, by positivity⟩
  have heq : spectralDirichletEnergy F = ∑' a : ι → ℕ, (term a : ℝ≥0∞) := by
    rw [spectralDirichletEnergy]
    refine tsum_congr fun a ↦ ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show ((multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) =
        (term a : ℝ) from rfl,
      ENNReal.ofReal_coe_nnreal]
  rw [heq, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]; rfl

/-- When `fun a ↦ |a| * ‖repr F a‖ ^ 2` is summable, `(spectralDirichletEnergy F).toReal` equals its
real `tsum`. -/
theorem toReal_spectralDirichletEnergy {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    (spectralDirichletEnergy F).toReal =
      ∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 := by
  have heq : spectralDirichletEnergy F =
      ENNReal.ofReal (∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, spectralDirichletEnergy]
    refine tsum_congr fun a ↦ ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [heq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

/-- Grouping the real Dirichlet energy series by chaos degree `n + 1`. -/
theorem hasSum_wienerChaosProj_of_summable_deg {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖wienerChaosProj ι (n + 1) F‖ ^ 2)
      (∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) := by
  have hfib := hasSum_fiber_multiIndex hsum.hasSum
  have hcongr : (fun n : ℕ ↦ ∑ a ∈ multiIndexFiber ι n,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) =
      fun n : ℕ ↦ (n : ℝ) * ‖wienerChaosProj ι n F‖ ^ 2 := by
    ext n; rw [norm_wienerChaosProj_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg : multiIndexDeg a = n := by simpa using ha
    rw [hdeg]
  rw [hcongr] at hfib
  simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hfib

/-- Equality of the multi-index and chaos-degree real `tsum` forms of the Dirichlet energy. -/
theorem tsum_deg_mul_norm_repr_sq_eq_tsum_wienerChaosProj {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    (∑' a : ι → ℕ,
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖wienerChaosProj ι (n + 1) F‖ ^ 2 :=
  (hasSum_wienerChaosProj_of_summable_deg hsum).tsum_eq.symm

/-- **Spectral Poincaré inequality (`ℝ≥0∞` unconditional form)**:
`ENNReal.ofReal (Var[F; γ^ι]) ≤ spectralDirichletEnergy F`. -/
theorem ofReal_variance_le_spectralDirichletEnergy (F : Lp ℝ 2 γ[ι]) :
    ENNReal.ofReal (Var[F; γ[ι]]) ≤ spectralDirichletEnergy F := by
  have hvar_sum : Summable (fun n : ℕ ↦ ‖wienerChaosProj ι (n + 1) F‖ ^ 2) :=
    (summable_norm_wienerChaosProj_sq F).comp_injective (add_left_injective 1)
  rw [variance_eq_tsum_norm_wienerChaosProj_succ_sq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hvar_sum,
    spectralDirichletEnergy_eq_tsum_norm_wienerChaosProj_sq]
  refine tsum_le_tsum fun n ↦ ?_
  calc ENNReal.ofReal (‖wienerChaosProj ι (n + 1) F‖ ^ 2)
      = 1 * ENNReal.ofReal (‖wienerChaosProj ι (n + 1) F‖ ^ 2) := (one_mul _).symm
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (‖wienerChaosProj ι (n + 1) F‖ ^ 2) := by
        gcongr; exact_mod_cast Nat.succ_pos n

/-- **Spectral Poincaré inequality**: whenever `fun a ↦ |a| * ‖repr F a‖ ^ 2` is summable,
`Var[F; γ^ι] ≤ ∑' a, |a| * ‖repr F a‖ ^ 2`. -/
theorem variance_le_tsum_multiIndexDeg_mul_norm_repr_sq {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    Var[F; γ[ι]] ≤
      ∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 := by
  have hvar_hasSum : HasSum (fun n : ℕ ↦ ‖wienerChaosProj ι (n + 1) F‖ ^ 2) (Var[F; γ[ι]]) := by
    rw [variance_eq_tsum_norm_wienerChaosProj_succ_sq]
    exact ((summable_norm_wienerChaosProj_sq F).comp_injective (add_left_injective 1)).hasSum
  refine hasSum_le (fun n ↦ ?_) hvar_hasSum (hasSum_wienerChaosProj_of_summable_deg hsum)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact (one_mul (‖wienerChaosProj ι (n + 1) F‖ ^ 2)).symm.trans_le
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

/-- **Sharpness of the spectral Poincaré inequality**: when `fun a ↦ |a| * ‖repr F a‖ ^ 2` is
summable, `Var[F; γ^ι] = ∑' a, |a| * ‖repr F a‖ ^ 2 ↔ ∀ n ≥ 2, wienerChaosProj ι n F = 0`. -/
theorem variance_eq_tsum_multiIndexDeg_mul_norm_repr_sq_iff {F : Lp ℝ 2 γ[ι]}
    (hsum : Summable (fun a : ι → ℕ ↦
      (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2)) :
    Var[F; γ[ι]] =
      (∑' a : ι → ℕ,
        (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) ↔
      ∀ n : ℕ, 2 ≤ n → wienerChaosProj ι n F = 0 := by
  have hvar_hasSum : HasSum (fun n : ℕ ↦ ‖wienerChaosProj ι (n + 1) F‖ ^ 2) (Var[F; γ[ι]]) := by
    rw [variance_eq_tsum_norm_wienerChaosProj_succ_sq]
    exact ((summable_norm_wienerChaosProj_sq F).comp_injective (add_left_injective 1)).hasSum
  have hdiff_hasSum : HasSum
      (fun n : ℕ ↦ (n : ℝ) * ‖wienerChaosProj ι (n + 1) F‖ ^ 2)
      ((∑' a : ι → ℕ,
          (multiIndexDeg a : ℝ) * ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) -
        Var[F; γ[ι]]) := by
    refine ((hasSum_wienerChaosProj_of_summable_deg hsum).sub hvar_hasSum).congr_fun fun n ↦ ?_
    push_cast; ring
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖wienerChaosProj ι (n + 1) F‖ ^ 2 := fun _ ↦ by positivity
  constructor
  · intro heq m hm
    have hall := (hasSum_zero_iff_of_nonneg hnn).mp (by simpa [heq] using hdiff_hasSum)
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := Nat.exists_eq_add_of_le' hm
    have hk : ((k + 1 : ℕ) : ℝ) * ‖wienerChaosProj ι (k + 2) F‖ ^ 2 = 0 := congrFun hall (k + 1)
    have hk_pos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hk_pos))
  · intro hvanish
    have hzero_sum : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖wienerChaosProj ι (n + 1) F‖ ^ 2) 0 := by
      refine hasSum_zero.congr_fun fun n ↦ ?_
      rcases n with _ | k
      · simp
      · rw [show k + 1 + 1 = k + 2 from rfl, hvanish (k + 2) (by omega)]; simp
    linarith [hdiff_hasSum.unique hzero_sum]

end SpectralPoincare

end ProbabilityTheory
