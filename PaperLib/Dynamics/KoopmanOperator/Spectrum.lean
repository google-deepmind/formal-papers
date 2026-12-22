module

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum
public import TauCeti.MeasureTheory.Measure.Atom
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Spectral Structure of $L^2(\mu)$ Koopman Operators

This module develops operator-spectral characterizations for normal operators, non-surjective linear
isometries, bounded non-measure-preserving Koopman operators, and ergodic probability-preserving
Koopman operators on $L^2(\mu; \mathbb{C})$:

1. **Operator spectral criteria**:
   - `ContinuousLinearMap.approximatePointSpectrum_eq_spectrum_of_isStarNormal`: for every normal
     bounded operator on a Hilbert space over `ℝ` or `ℂ`, the approximate point spectrum equals the
     full spectrum (Weyl's criterion).
   - `LinearIsometry.spectrum_eq_closedBall_of_not_surjective`: every non-surjective linear
     isometry on a complex Banach space has spectrum equal to the closed unit disk
     `Metric.closedBall (0 : ℂ) 1`.
2. **Bounded non-measure-preserving $L^2(\mu)$ Koopman operators**:
   - `MeasureTheory.boundedKoopmanL2CLM`: for any map `T : X → X` with
     `Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C`, precomposition defines a bounded
     `ℂ`-linear operator on `Lp ℂ 2 μ` with norm at most `C` and spectrum inside
     `Metric.closedBall (0 : ℂ) C`, agreeing with `MeasureTheory.koopmanL2CLM` when `T` preserves
     `μ`.
3. **Ergodic Koopman spectrum trichotomy and multiplicative closure**:
   - `MeasureTheory.MeasurePreserving.spectrum_koopmanL2CLM_of_not_surjective` (and
     `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_of_not_surjective`): when `koopmanL2CLM` is not
     surjective, `spectrum ℂ K = Metric.closedBall (0 : ℂ) 1`.
   - `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_of_surjective_of_isAtom`: when `koopmanL2CLM` is
     surjective and `μ` admits an atom, `spectrum ℂ K = {z : ℂ | z ^ m = 1}` for some `m > 0`.
   - `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_of_surjective_of_noAtoms`: when `koopmanL2CLM`
     is surjective and `μ` has no atoms, `spectrum ℂ K = Metric.sphere (0 : ℂ) 1`.
   - `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_trichotomy` and
     `MeasureTheory.Ergodic.mul_mem_spectrum_koopmanL2CLM`: complete trichotomy and multiplicative
     submonoid closure of `spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving)`.
4. **Explicit examples for all three spectral regimes**:
   - One-sided Bernoulli shift on `ℕ → Bool` (`spectrum = closedBall 0 1`, `0 ∈ σ(K) \ σ_ap(K)`).
   - Two-state swap `Bool.not` on `Bool` (`spectrum = {z : ℂ | z ^ 2 = 1}`).
   - Irrational circle rotation by `√2` on `AddCircle (1 : ℝ)` (`spectrum = sphere 0 1`, via
     `AddCircle.noAtoms_haarAddCircle`).

## Main declarations

- `ContinuousLinearMap.approximatePointSpectrum_eq_spectrum_of_isStarNormal`,
  `LinearIsometry.spectrum_eq_closedBall_of_not_surjective`.
- `MeasureTheory.boundedKoopmanL2CLM`, `MeasureTheory.coeFn_boundedKoopmanL2CLM`,
  `MeasureTheory.norm_boundedKoopmanL2CLM_apply_le`,
  `MeasureTheory.norm_boundedKoopmanL2CLM_le`,
  `MeasureTheory.spectrum_boundedKoopmanL2CLM_subset_closedBall`,
  `MeasureTheory.boundedKoopmanL2CLM_eq_koopmanL2CLM`.
- `MeasureTheory.MeasurePreserving.spectrum_koopmanL2CLM_of_not_surjective`,
  `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_of_not_surjective`,
  `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_of_surjective_of_isAtom`,
  `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_of_surjective_of_noAtoms`,
  `MeasureTheory.Ergodic.spectrum_koopmanL2CLM_trichotomy`,
  `MeasureTheory.Ergodic.one_mem_spectrum_koopmanL2CLM`,
  `MeasureTheory.Ergodic.mul_mem_spectrum_koopmanL2CLM`,
  `MeasureTheory.Ergodic.inv_mem_spectrum_koopmanL2CLM_of_surjective`.
- `AddCircle.noAtoms_haarAddCircle`,
  `MeasureTheory.bernoulliShift_koopmanL2CLM_not_surjective`,
  `MeasureTheory.bernoulliShift_koopmanL2CLM_spectrum_eq_closedBall`,
  `MeasureTheory.bernoulliShift_zero_notMem_approximatePointSpectrum`,
  `MeasureTheory.boolNot_koopmanL2CLM_spectrum_eq`,
  `MeasureTheory.irrationalRotation_koopmanL2CLM_spectrum_eq_sphere`.

## References

* Jason J. Bramburger, *On the lattice property of the Koopman operator spectrum*,
  arXiv:2507.23498 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Operator-theoretic spectral characterizations -/

namespace ContinuousLinearMap

section NormalWeyl

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma isStarNormal_sub_smul_one {T : H →L[𝕜] H} (hT : IsStarNormal T) (z : 𝕜) :
    IsStarNormal (T - z • (1 : H →L[𝕜] H)) := ⟨by
  rw [star_sub, star_smul, star_one]
  exact (hT.star_comm_self.sub_right ((Commute.one_right _).smul_right z)).sub_left
    (((Commute.one_left T).sub_right ((Commute.one_right _).smul_right z)).smul_left (star z))⟩

private lemma isClosed_range_of_forall_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {A : E →L[𝕜] E} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : E, c * ‖x‖ ≤ ‖A x‖) : IsClosed (A.range : Set E) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  choose u hu_mem hu_dist using fun n : ℕ ↦
    Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity)
  choose pre hpre using hu_mem
  have hcauchy : CauchySeq pre := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (mul_pos hc (half_pos hε))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : dist y (A (pre m)) < 1 / ((N : ℝ) + 1) := by
      rw [show A (pre m) = u m from hpre m]
      refine (hu_dist m).trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right hm 1
    have hn' : dist y (A (pre n)) < 1 / ((N : ℝ) + 1) := by
      rw [show A (pre n) = u n from hpre n]
      refine (hu_dist n).trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right hn 1
    have hdiff : ‖A (pre m - pre n)‖ < c * ε := by
      calc ‖A (pre m - pre n)‖ = dist (A (pre m)) (A (pre n)) := by rw [map_sub, dist_eq_norm]
        _ ≤ dist (A (pre m)) y + dist y (A (pre n)) := dist_triangle _ _ _
        _ = dist y (A (pre m)) + dist y (A (pre n)) := by rw [dist_comm]
        _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_lt_add hm' hn'
        _ < c * (ε / 2) + c * (ε / 2) := add_lt_add hN hN
        _ = c * ε := by ring
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left ((hbound (pre m - pre n)).trans_lt hdiff) hc.le
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim₁ : Tendsto (fun n ↦ A (pre n)) atTop (𝓝 (A x₀)) :=
    (A.continuous.tendsto x₀).comp hx₀
  have hlim₂ : Tendsto (fun n ↦ A (pre n)) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, show A (pre n) = u n from hpre n]
    refine (hu_dist n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hN)
    exact_mod_cast Nat.add_le_add_right hn 1
  exact ⟨x₀, tendsto_nhds_unique hlim₁ hlim₂⟩

/-- **Weyl's criterion for normal Hilbert-space operators**: for every normal bounded operator
`T : H →L[𝕜] H`, `T.approximatePointSpectrum = spectrum 𝕜 T`. -/
theorem approximatePointSpectrum_eq_spectrum_of_isStarNormal (T : H →L[𝕜] H)
    (hT : IsStarNormal T) : T.approximatePointSpectrum = spectrum 𝕜 T := by
  refine Subset.antisymm T.approximatePointSpectrum_subset_spectrum fun z hz ↦ ?_
  by_contra hnot
  obtain ⟨c, hc, hbound⟩ := (T.notMem_approximatePointSpectrum_iff z).mp hnot
  let A : H →L[𝕜] H := T - z • (1 : H →L[𝕜] H)
  have hA_bound : ∀ x : H, c * ‖x‖ ≤ ‖A x‖ := fun x ↦ by
    simpa only [A, sub_apply, smul_apply, one_apply_eq_self] using hbound x
  have hA_norm : IsStarNormal A := isStarNormal_sub_smul_one hT z
  have hA_closed : IsClosed (A.range : Set H) :=
    isClosed_range_of_forall_mul_norm_le hc hA_bound
  have hA_adj_inj : Function.Injective A.adjoint := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hle : c * ‖x‖ ≤ 0 := by
      have h1 := hA_bound x
      rwa [isStarNormal_iff_norm_eq_adjoint.mp hA_norm x, hx, norm_zero] at h1
    exact norm_le_zero_iff.mp (le_of_not_gt fun hpos ↦ (mul_pos hc hpos).not_ge hle)
  have hA_range_top : A.range = ⊤ := by
    calc A.range = A.range.topologicalClosure := hA_closed.submodule_topologicalClosure_eq.symm
      _ = A.rangeᗮᗮ := A.range.orthogonal_orthogonal_eq_closure.symm
      _ = A.adjoint.kerᗮ := by rw [A.orthogonal_range]
      _ = (⊥ : Submodule 𝕜 H)ᗮ := by rw [LinearMap.ker_eq_bot.mpr hA_adj_inj]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  obtain ⟨e, he⟩ := isInvertible_of_surjective_of_forall_norm_le
    (LinearMap.range_eq_top.mp hA_range_top) fun x ↦
      (le_inv_mul_iff₀ hc).mpr (by simpa only [mul_comm] using hA_bound x)
  have hA_unit : IsUnit A :=
    ⟨⟨e, e.symm, ext fun _ ↦ e.apply_symm_apply _, ext fun _ ↦ e.symm_apply_apply _⟩, he⟩
  have hneg : algebraMap 𝕜 (H →L[𝕜] H) z - T = -A := by
    simp only [A, Algebra.algebraMap_eq_smul_one, neg_sub]
  exact (spectrum.mem_iff.mp hz) (hneg ▸ hA_unit.neg)

end NormalWeyl

end ContinuousLinearMap

namespace LinearIsometry

section NonSurjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Every non-surjective linear isometry on a complex Banach space has spectrum equal to the
closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem spectrum_eq_closedBall_of_not_surjective (V : E →ₗᵢ[ℂ] E)
    (hsurj : ¬ Function.Surjective V) :
    spectrum ℂ V.toContinuousLinearMap = Metric.closedBall (0 : ℂ) 1 := by
  let T : E →L[ℂ] E := V.toContinuousLinearMap
  refine Subset.antisymm
    ((spectrum.subset_closedBall_norm T).trans
      (Metric.closedBall_subset_closedBall V.norm_toContinuousLinearMap_le)) ?_
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff, map_zero, zero_sub]
    rintro ⟨u, hu⟩
    have hTu : T = -(u : E →L[ℂ] E) := by rw [hu, neg_neg]
    refine hsurj fun y ↦ ⟨-((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y, ?_⟩
    change T (-((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) y) = y
    rw [map_neg, hTu, neg_apply, neg_neg, ← mul_apply_eq_comp, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_apply_eq_self]
  have hball_notMem_ap : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∉ T.approximatePointSpectrum := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [T.notMem_approximatePointSpectrum_iff w]
    refine ⟨1 - ‖w‖, sub_pos.mpr hw, fun x ↦ ?_⟩
    calc (1 - ‖w‖) * ‖x‖ = ‖x‖ - ‖w‖ * ‖x‖ := by ring
      _ = ‖T x‖ - ‖w • x‖ := by rw [coe_toContinuousLinearMap, V.norm_map x, norm_smul]
      _ ≤ ‖T x - w • x‖ := norm_sub_norm_le _ _
  have hball_sub_int : Metric.ball (0 : ℂ) 1 ⊆ interior (spectrum ℂ T) := by
    have hfront : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ∉ frontier (spectrum ℂ T) := fun w hw hf ↦
      hball_notMem_ap w hw (T.frontier_spectrum_subset_approximatePointSpectrum hf)
    have hcov : Metric.ball (0 : ℂ) 1 ⊆ interior (spectrum ℂ T) ∪ (spectrum ℂ T)ᶜ := by
      intro w hw
      by_cases hmem : w ∈ interior (spectrum ℂ T)
      · exact Or.inl hmem
      · exact Or.inr fun hs ↦ hfront w hw ⟨subset_closure hs, hmem⟩
    have hne : (Metric.ball (0 : ℂ) 1 ∩ interior (spectrum ℂ T)).Nonempty := by
      refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
      by_contra hnot
      exact hfront 0 (Metric.mem_ball_self zero_lt_one) ⟨subset_closure h0_mem, hnot⟩
    exact (convex_ball (0 : ℂ) 1).isPreconnected.subset_left_of_subset_union
      isOpen_interior (spectrum.isClosed (𝕜 := ℂ) T).isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hcov hne
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact (closure_mono (hball_sub_int.trans interior_subset)).trans_eq
    (spectrum.isClosed (𝕜 := ℂ) T).closure_eq

end NonSurjective

end LinearIsometry

/-! ### 2. Bounded non-measure-preserving $L^2(\mu)$ Koopman operators -/

namespace MeasureTheory

section BoundedKoopman

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The **bounded $L^2(\mu)$ Koopman operator** associated with a transformation `T : X → X`
satisfying `Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C`, acting on `Lp ℂ 2 μ` by
`φ ↦ φ ∘ T` with operator norm at most `C`. -/
noncomputable def boundedKoopmanL2CLM (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (hT.memLp_comp (Lp.memLp φ)).toLp (⇑φ ∘ T)
      map_add' := fun φ ψ ↦ Lp.ext_iff.mpr <| by
        refine (MemLp.coeFn_toLp _).trans ?_
        have hadd := hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add φ ψ)
        have hto :
            ⇑((hT.memLp_comp (Lp.memLp φ)).toLp (⇑φ ∘ T) +
              (hT.memLp_comp (Lp.memLp ψ)).toLp (⇑ψ ∘ T)) =ᵐ[μ] ⇑φ ∘ T + ⇑ψ ∘ T := by
          refine (Lp.coeFn_add _ _).trans ?_
          filter_upwards [MemLp.coeFn_toLp (hT.memLp_comp (Lp.memLp φ)),
            MemLp.coeFn_toLp (hT.memLp_comp (Lp.memLp ψ))] with x hx₁ hx₂
          simp [hx₁, hx₂]
        exact hadd.trans hto.symm
      map_smul' := fun c φ ↦ Lp.ext_iff.mpr <| by
        refine (MemLp.coeFn_toLp _).trans ?_
        have hsmul := hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c φ)
        have hto : ⇑(c • (hT.memLp_comp (Lp.memLp φ)).toLp (⇑φ ∘ T)) =ᵐ[μ] c • (⇑φ ∘ T) := by
          refine (Lp.coeFn_smul c _).trans ?_
          filter_upwards [MemLp.coeFn_toLp (hT.memLp_comp (Lp.memLp φ))] with x hx
          simp [hx]
        exact hsmul.trans hto.symm }
    C
    (fun φ ↦ by
      change ‖(hT.memLp_comp (Lp.memLp φ)).toLp (⇑φ ∘ T)‖ ≤ C * ‖φ‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hne_top : ENNReal.ofReal C * eLpNorm ⇑φ 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp φ).eLpNorm_ne_top
      calc (eLpNorm (⇑φ ∘ T) 2 μ).toReal
          ≤ (ENNReal.ofReal C * eLpNorm ⇑φ 2 μ).toReal :=
            ENNReal.toReal_mono hne_top (hT.eLpNorm_comp_le ⇑φ)
        _ = C * (eLpNorm ⇑φ 2 μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hT.nonneg])

/-- Definitional unfolding of `MeasureTheory.boundedKoopmanL2CLM` on `φ : Lp ℂ 2 μ`. -/
lemma boundedKoopmanL2CLM_def (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) (φ : Lp ℂ 2 μ) :
    boundedKoopmanL2CLM T hT φ = (hT.memLp_comp (Lp.memLp φ)).toLp (⇑φ ∘ T) :=
  rfl

/-- Almost-everywhere evaluation of `MeasureTheory.boundedKoopmanL2CLM`:
`⇑(boundedKoopmanL2CLM T hT φ) =ᵐ[μ] ⇑φ ∘ T`. -/
theorem coeFn_boundedKoopmanL2CLM (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) (φ : Lp ℂ 2 μ) :
    ⇑(boundedKoopmanL2CLM T hT φ) =ᵐ[μ] ⇑φ ∘ T :=
  MemLp.coeFn_toLp (hT.memLp_comp (Lp.memLp φ))

/-- Evaluation of `MeasureTheory.boundedKoopmanL2CLM` on `hf.toLp f`. -/
@[simp, grind =]
theorem boundedKoopmanL2CLM_toLp (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) {f : X → ℂ}
    (hf : MemLp f 2 μ) :
    boundedKoopmanL2CLM T hT (hf.toLp f) = (hT.memLp_comp hf).toLp (f ∘ T) :=
  Lp.ext_iff.mpr <| (coeFn_boundedKoopmanL2CLM T hT (hf.toLp f)).trans <|
    (hT.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
      (MemLp.coeFn_toLp (hT.memLp_comp hf)).symm

/-- Operator-norm bound `‖boundedKoopmanL2CLM T hT‖ ≤ C`. -/
theorem norm_boundedKoopmanL2CLM_le (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) :
    ‖boundedKoopmanL2CLM T hT‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hT.nonneg _

/-- Norm bound on applications of `MeasureTheory.boundedKoopmanL2CLM`:
`‖boundedKoopmanL2CLM T hT φ‖ ≤ C * ‖φ‖`. -/
theorem norm_boundedKoopmanL2CLM_apply_le (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) (φ : Lp ℂ 2 μ) :
    ‖boundedKoopmanL2CLM T hT φ‖ ≤ C * ‖φ‖ :=
  (boundedKoopmanL2CLM T hT).le_of_opNorm_le (norm_boundedKoopmanL2CLM_le T hT) φ

/-- Spectral localization `spectrum ℂ (boundedKoopmanL2CLM T hT) ⊆ Metric.closedBall (0 : ℂ) C`.
-/
theorem spectrum_boundedKoopmanL2CLM_subset_closedBall (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) :
    spectrum ℂ (boundedKoopmanL2CLM T hT) ⊆ Metric.closedBall (0 : ℂ) C :=
  (spectrum.subset_closedBall_norm _).trans
    (Metric.closedBall_subset_closedBall (norm_boundedKoopmanL2CLM_le T hT))

/-- For a measure-preserving map `T`, `MeasureTheory.boundedKoopmanL2CLM` coincides with
`MeasureTheory.koopmanL2CLM`. -/
theorem boundedKoopmanL2CLM_eq_koopmanL2CLM (T : X → X) (hT : MeasurePreserving T μ μ) :
    boundedKoopmanL2CLM T hT.hasBoundedKoopmanPullback = koopmanL2CLM T hT := by
  ext1 φ
  exact Lp.ext_iff.mpr ((coeFn_boundedKoopmanL2CLM T _ φ).trans (coeFn_koopmanL2 T hT φ).symm)

/-- The identity map induces the identity continuous linear operator under
`MeasureTheory.boundedKoopmanL2CLM`. -/
@[simp]
theorem boundedKoopmanL2CLM_id :
    boundedKoopmanL2CLM (id : X → X) (MeasurePreserving.id μ).hasBoundedKoopmanPullback =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  rw [boundedKoopmanL2CLM_eq_koopmanL2CLM id (MeasurePreserving.id μ), koopmanL2CLM_id]

/-- Contravariant composition law for `MeasureTheory.boundedKoopmanL2CLM`. -/
theorem boundedKoopmanL2CLM_comp {T₁ T₂ : X → X} {C₁ C₂ : ℝ}
    (h₁ : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T₁ C₁)
    (h₂ : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T₂ C₂) :
    boundedKoopmanL2CLM (T₁ ∘ T₂) (h₁.comp h₂) =
      (boundedKoopmanL2CLM T₂ h₂).comp (boundedKoopmanL2CLM T₁ h₁) := by
  ext1 φ
  refine Lp.ext_iff.mpr ?_
  refine (coeFn_boundedKoopmanL2CLM (T₁ ∘ T₂) (h₁.comp h₂) φ).trans ?_
  have h1 := coeFn_boundedKoopmanL2CLM T₁ h₁ φ
  have h2 := coeFn_boundedKoopmanL2CLM T₂ h₂ (boundedKoopmanL2CLM T₁ h₁ φ)
  exact (h₂.quasiMeasurePreserving.ae_eq_comp h1).symm.trans h2.symm

/-- Iterated powers of `MeasureTheory.boundedKoopmanL2CLM T hT` act via `T^[n]`. -/
theorem boundedKoopmanL2CLM_pow_apply (T : X → X) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) (n : ℕ) (φ : Lp ℂ 2 μ) :
    (boundedKoopmanL2CLM T hT ^ n) φ = boundedKoopmanL2CLM (T^[n]) (hT.iterate n) φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    have hcomp := DFunLike.congr_fun (boundedKoopmanL2CLM_comp (hT.iterate n) hT) φ
    rw [← ContinuousLinearMap.comp_apply, ← hcomp]
    refine Lp.ext_iff.mpr <| (coeFn_boundedKoopmanL2CLM _ _ φ).trans ?_
    refine (EventuallyEq.of_eq <| by ext x; simp).trans
      (coeFn_boundedKoopmanL2CLM _ _ φ).symm

end BoundedKoopman

/-! ### 3. Ergodic $L^2(\mu)$ Koopman spectrum trichotomy and multiplicative structure -/

section ErgodicSpectrum

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma coeFn_indicatorConstLp_preimage {T : X → X} (hT : MeasurePreserving T μ μ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    koopmanL2CLM T hT (indicatorConstLp 2 hs hμs (1 : ℂ)) =
      indicatorConstLp 2 (hT.measurable hs)
        (by rwa [hT.measure_preimage hs.nullMeasurableSet]) (1 : ℂ) := by
  refine Lp.ext_iff.mpr ?_
  refine (coeFn_koopmanL2 T hT _).trans ?_
  have hcomp := hT.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := s) (hs := hs) (hμs := hμs) (c := (1 : ℂ)))
  have hind : (fun x ↦ s.indicator (fun _ ↦ (1 : ℂ)) (T x)) =
      (T ⁻¹' s).indicator (fun _ ↦ (1 : ℂ)) := rfl
  exact hcomp.trans ((EventuallyEq.of_eq hind).trans indicatorConstLp_coeFn.symm)

private lemma preimage_iUnion_iterate_fin_ae_eq {T : X → X} {A : Set X} {m : ℕ}
    (hm : 0 < m) (hAe : T^[m] ⁻¹' A =ᵐ[μ] A) :
    T ⁻¹' (⋃ j : Fin m, T^[j.val] ⁻¹' A) =ᵐ[μ] ⋃ j : Fin m, T^[j.val] ⁻¹' A := by
  let S : Set X := ⋃ j : Fin m, T^[j.val] ⁻¹' A
  have hTpre : T ⁻¹' S = (⋃ j ∈ Finset.Ico 1 m, T^[j] ⁻¹' A) ∪ T^[m] ⁻¹' A := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_iUnion, Set.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj⟩
      change T^[j.val] (T x) ∈ A at hj
      rw [← Function.iterate_succ_apply T j.val x, Nat.succ_eq_add_one] at hj
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt j.isLt) with hlt | heq
      · exact Or.inl ⟨j.val + 1, ⟨Nat.succ_pos _, hlt⟩, hj⟩
      · exact Or.inr (heq ▸ hj)
    · rintro (⟨j, ⟨hj1, hjm⟩, hj⟩ | hm_mem)
      · refine ⟨⟨j - 1, by omega⟩, ?_⟩
        change T^[j - 1] (T x) ∈ A
        rwa [← Function.iterate_succ_apply T (j - 1) x, show (j - 1).succ = j by omega]
      · refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ?_⟩
        change T^[m - 1] (T x) ∈ A
        rwa [← Function.iterate_succ_apply T (m - 1) x, show (m - 1).succ = m by omega]
  have hSunion : S = (⋃ j ∈ Finset.Ico 1 m, T^[j] ⁻¹' A) ∪ A := by
    ext x
    simp only [S, Set.mem_iUnion, Set.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j.val 0 with h0 | hne
      · right; simpa [h0] using hj
      · exact Or.inl ⟨j.val, ⟨Nat.pos_of_ne_zero hne, j.isLt⟩, hj⟩
    · rintro (⟨j, ⟨_, hjm⟩, hj⟩ | hA0)
      · exact ⟨⟨j, hjm⟩, hj⟩
      · exact ⟨⟨0, hm⟩, by simpa using hA0⟩
  change T ⁻¹' S =ᵐ[μ] S
  rw [hTpre, hSunion]
  exact Filter.EventuallyEqSet.rfl.union hAe

private lemma pairwise_aedisjoint_iterate_preimage {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hAm : MeasurableSet A) (m : ℕ)
    (hzero : ∀ n : ℕ, 0 < n → n < m → μ (A ∩ T^[n] ⁻¹' A) = 0) :
    Pairwise (AEDisjoint μ on fun j : Fin m ↦ T^[j.val] ⁻¹' A) := by
  intro i j hij
  wlog hlt : i.val < j.val generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij).symm)).symm
  have hinter :
      T^[i.val] ⁻¹' A ∩ T^[j.val] ⁻¹' A = T^[i.val] ⁻¹' (A ∩ T^[j.val - i.val] ⁻¹' A) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    conv_lhs => rw [show j.val = (j.val - i.val) + i.val by omega, Function.iterate_add_apply]
  change μ (T^[i.val] ⁻¹' A ∩ T^[j.val] ⁻¹' A) = 0
  rw [hinter, (hT.iterate i.val).measure_preimage
    (hAm.inter ((hT.iterate (j.val - i.val)).measurable hAm)).nullMeasurableSet,
    hzero (j.val - i.val) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)]

private lemma spectrum_subset_roots_of_pow_eq_one {A : Type*} [Ring A] [Algebra ℂ A]
    {x : A} {m : ℕ} (hx : x ^ m = 1) : spectrum ℂ x ⊆ {z : ℂ | z ^ m = 1} := by
  intro z hz
  dsimp only [Set.mem_ofPred_eq]
  by_contra hzm
  have hdiff_ne : z ^ m - 1 ≠ 0 := sub_ne_zero.mpr hzm
  let S_op : A := ∑ r ∈ Finset.range m, (z • (1 : A)) ^ r * x ^ (m - 1 - r)
  have hcomm : Commute (z • (1 : A)) x := by simp [Commute, SemiconjBy]
  have hleft : (z • (1 : A) - x) * S_op = (z ^ m - 1) • 1 := by
    rw [Commute.mul_geom_sum₂ hcomm m, smul_pow, one_pow, hx, sub_smul, one_smul]
  have hright : S_op * (z • (1 : A) - x) = (z ^ m - 1) • 1 := by
    rw [Commute.geom_sum₂_mul hcomm m, smul_pow, one_pow, hx, sub_smul, one_smul]
  have hunit : IsUnit (algebraMap ℂ A z - x) := by
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨⟨z • 1 - x, (z ^ m - 1)⁻¹ • S_op, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, hleft, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
    · rw [smul_mul_assoc, hright, smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul]
  exact (spectrum.mem_iff.mp hz) hunit

private lemma isAtom_preimage_of_surjective [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (hsurj : Function.Surjective (koopmanL2CLM T hT))
    {E : Set X} (hE : μ.IsAtom E) : μ.IsAtom (T ⁻¹' E) := by
  have ⟨hEm, _, _⟩ := hE
  refine ⟨hT.measurable hEm, ?_, fun B hBE hBm ↦ ?_⟩
  · rwa [hT.measure_preimage hEm.nullMeasurableSet]
  obtain ⟨φ, hφ⟩ := hsurj (indicatorConstLp 2 hBm (measure_ne_top μ B) (1 : ℂ))
  obtain ⟨c, hc⟩ :=
    ((Lp.aestronglyMeasurable φ).aemeasurable.restrict).exists_ae_eq_const_restrict_of_atom
      (measure_ne_top μ E) hE
  have hφ_pre := hT.quasiMeasurePreserving.ae ((ae_restrict_iff' hEm).mp hc)
  have hK : ⇑φ ∘ T =ᵐ[μ] B.indicator (fun _ ↦ (1 : ℂ)) :=
    (coeFn_koopmanL2 T hT φ).symm.trans <| (Lp.ext_iff.mp hφ).trans indicatorConstLp_coeFn
  have hind : ∀ᵐ x ∂μ, x ∈ T ⁻¹' E → B.indicator (fun _ ↦ (1 : ℂ)) x = c := by
    filter_upwards [hφ_pre, hK] with x hx_pre hx_K hxE
    exact hx_K.symm.trans (hx_pre hxE)
  by_cases hc0 : c = 0
  · left
    have hnull : ∀ᵐ x ∂μ, x ∉ B := hind.mono fun x hx hxB ↦ by
      have h10 := hx (hBE hxB)
      simp only [Set.indicator_of_mem hxB, hc0] at h10
      exact one_ne_zero h10
    exact measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp hnull)
  · right
    have hdiff_null : μ (T ⁻¹' E \ B) = 0 := by
      have hnull : ∀ᵐ x ∂μ, x ∉ T ⁻¹' E \ B := hind.mono fun x hx ⟨hxE, hxnB⟩ ↦ by
        have h0c := hx hxE
        simp only [Set.indicator_of_notMem hxnB] at h0c
        exact hc0 h0c.symm
      exact measure_mono_null (fun x hx ↦ not_not.mpr hx) (ae_iff.mp hnull)
    rw [← measure_inter_add_sdiff (T ⁻¹' E) hBm, hdiff_null, add_zero, inter_eq_right.mpr hBE]

private lemma isAtom_iterate_preimage_of_surjective [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (hsurj : Function.Surjective (koopmanL2CLM T hT))
    {A : Set X} (hA : μ.IsAtom A) (n : ℕ) : μ.IsAtom (T^[n] ⁻¹' A) := by
  induction n with
  | zero => simpa using hA
  | succ n ih =>
    have hpre : T^[n + 1] ⁻¹' A = T ⁻¹' (T^[n] ⁻¹' A) := by ext x; rfl
    rw [hpre]
    exact isAtom_preimage_of_surjective hT hsurj ih

private lemma exists_pos_iterate_inter_isAtom [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : μ.IsAtom A) :
    ∃ n : ℕ, 0 < n ∧ 0 < μ (A ∩ T^[n] ⁻¹' A) := by
  rcases hA with ⟨hAm, hApos, _⟩
  by_contra hno
  push Not at hno
  have hzero : ∀ n : ℕ, 0 < n → μ (A ∩ T^[n] ⁻¹' A) = 0 := fun n hn ↦
    nonpos_iff_eq_zero.mp (hno n hn)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hApos.ne' (measure_ne_top μ A))
  have hdisj := pairwise_aedisjoint_iterate_preimage hT hAm (N + 1) fun n hn _ ↦ hzero n hn
  have hsum_le : ∑ j : Fin (N + 1), μ (T^[j.val] ⁻¹' A) ≤ 1 := by
    rw [← measure_biUnion_finset₀ (fun i _ j _ hij ↦ hdisj hij)
      (fun j _ ↦ ((hT.iterate j.val).measurable hAm).nullMeasurableSet)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hsum_eq : ∑ j : Fin (N + 1), μ (T^[j.val] ⁻¹' A) = ((N : ℝ≥0∞) + 1) * μ A := by
    calc ∑ j : Fin (N + 1), μ (T^[j.val] ⁻¹' A)
        = ∑ _ : Fin (N + 1), μ A :=
          Finset.sum_congr rfl fun j _ ↦ (hT.iterate j.val).measure_preimage hAm.nullMeasurableSet
      _ = ((N + 1 : ℕ) : ℝ≥0∞) * μ A := by simp [Finset.sum_const]
      _ = ((N : ℝ≥0∞) + 1) * μ A := by push_cast; rfl
  rw [hsum_eq] at hsum_le
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one] at hreal
  have hlt1 : 1 < ((N : ℝ) + 1) * μ.real A := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hN
  exact hlt1.not_ge hreal

/-- When `T : X → X` is measure-preserving on a measure space `(X, μ)` and its `L²` Koopman
operator is not surjective, its complex spectrum is the entire closed unit disk
`Metric.closedBall (0 : ℂ) 1`. -/
theorem MeasurePreserving.spectrum_koopmanL2CLM_of_not_surjective {T : X → X}
    (hT : MeasurePreserving T μ μ)
    (hsurj : ¬ Function.Surjective (koopmanL2CLM T hT)) :
    spectrum ℂ (koopmanL2CLM T hT) = Metric.closedBall (0 : ℂ) 1 :=
  (koopmanL2 T hT).spectrum_eq_closedBall_of_not_surjective hsurj

/-- When `T : X → X` is ergodic on a measure space `(X, μ)` and its `L²` Koopman operator is
not surjective, its complex spectrum is the entire closed unit disk `Metric.closedBall (0 : ℂ) 1`.
-/
theorem Ergodic.spectrum_koopmanL2CLM_of_not_surjective {T : X → X}
    (hT : Ergodic T μ)
    (hsurj : ¬ Function.Surjective (koopmanL2CLM T hT.toMeasurePreserving)) :
    spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = Metric.closedBall (0 : ℂ) 1 :=
  hT.toMeasurePreserving.spectrum_koopmanL2CLM_of_not_surjective hsurj

/-- When `T : X → X` is ergodic on a probability space `(X, μ)` with surjective `L²` Koopman
operator and `μ` admits an atom `A`, the spectrum of `koopmanL2CLM T hT.toMeasurePreserving` is
the finite group of `m`-th roots of unity `{z : ℂ | z ^ m = 1}` for some `m > 0`. -/
theorem Ergodic.spectrum_koopmanL2CLM_of_surjective_of_isAtom [IsProbabilityMeasure μ]
    {T : X → X} (hT : Ergodic T μ)
    (hsurj : Function.Surjective (koopmanL2CLM T hT.toMeasurePreserving))
    {A : Set X} (hA : μ.IsAtom A) :
    ∃ m : ℕ, 0 < m ∧
      spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = {z : ℂ | z ^ m = 1} := by
  classical
  let K := koopmanL2CLM T hT.toMeasurePreserving
  have hex := exists_pos_iterate_inter_isAtom hT.toMeasurePreserving hA
  let m : ℕ := Nat.find hex
  have hm_spec : 0 < m ∧ 0 < μ (A ∩ T^[m] ⁻¹' A) := Nat.find_spec hex
  have hm_pos : 0 < m := hm_spec.1
  have hm_min : ∀ n : ℕ, 0 < n → n < m → μ (A ∩ T^[n] ⁻¹' A) = 0 := fun n hn hlt ↦ by
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact nonpos_iff_eq_zero.mp (hnot hn)
  have ⟨hAm, hApos, hAsub⟩ := hA
  have hTm_meas : MeasurableSet (T^[m] ⁻¹' A) := (hT.toMeasurePreserving.iterate m).measurable hAm
  have hTm_eq : μ (T^[m] ⁻¹' A) = μ A :=
    (hT.toMeasurePreserving.iterate m).measure_preimage hAm.nullMeasurableSet
  have hinter_eq : μ (A ∩ T^[m] ⁻¹' A) = μ A :=
    (hAsub (A ∩ T^[m] ⁻¹' A) Set.inter_subset_left
      (hAm.inter hTm_meas)).resolve_left hm_spec.2.ne'
  have hAm_ae : T^[m] ⁻¹' A =ᵐ[μ] A := by
    have hsdiff : μ (A \ T^[m] ⁻¹' A) = 0 := by
      have hadd := measure_inter_add_sdiff (μ := μ) A hTm_meas
      rw [hinter_eq] at hadd
      have hreal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ _)] at hreal
      by_contra hne
      have hpos : 0 < (μ (A \ T^[m] ⁻¹' A)).toReal := ENNReal.toReal_pos hne (measure_ne_top μ _)
      linarith
    have hnot_sdiff : ∀ᵐ x ∂μ, x ∉ A \ T^[m] ⁻¹' A := by
      rw [ae_iff, show {a | ¬ a ∉ A \ T^[m] ⁻¹' A} = A \ T^[m] ⁻¹' A from by ext; simp]
      exact hsdiff
    have hA_sub_ae : A ≤ᵐ[μ] T^[m] ⁻¹' A :=
      hnot_sdiff.mono fun x hx hxA ↦ by_contra fun hnx ↦ hx ⟨hxA, hnx⟩
    exact (ae_eq_of_ae_subset_of_measure_ge hA_sub_ae hTm_eq.le hAm.nullMeasurableSet
      (measure_ne_top μ (T^[m] ⁻¹' A))).symm
  let S : Set X := ⋃ j : Fin m, T^[j.val] ⁻¹' A
  have hSm : MeasurableSet S :=
    MeasurableSet.iUnion fun j ↦ (hT.toMeasurePreserving.iterate j.val).measurable hAm
  have hS_inv : T ⁻¹' S =ᵐ[μ] S := preimage_iUnion_iterate_fin_ae_eq hm_pos hAm_ae
  have hS_univ : S =ᵐ[μ] Set.univ := by
    refine (hT.ae_empty_or_univ hSm.nullMeasurableSet hS_inv).resolve_left fun h0 ↦ ?_
    have hle : μ A ≤ μ S :=
      measure_mono (Set.subset_iUnion (fun j : Fin m ↦ T^[j.val] ⁻¹' A) ⟨0, hm_pos⟩)
    rw [measure_congr h0, measure_empty] at hle
    exact hApos.not_ge hle
  have hdisj := pairwise_aedisjoint_iterate_preimage hT.toMeasurePreserving hAm m hm_min
  let B : Fin m → Set X := fun j ↦ T^[j.val] ⁻¹' A
  have hBm : ∀ j : Fin m, MeasurableSet (B j) := fun j ↦
    (hT.toMeasurePreserving.iterate j.val).measurable hAm
  let v : Fin m → Lp ℂ 2 μ := fun j ↦ indicatorConstLp 2 (hBm j) (measure_ne_top μ (B j)) (1 : ℂ)
  let next (j : Fin m) : Fin m := ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hK_step : ∀ j : Fin m, K (v j) = v (next j) := fun j ↦ by
    refine Lp.ext_iff.mpr ?_
    refine (coeFn_koopmanL2 T hT.toMeasurePreserving (v j)).trans ?_
    have hcomp := hT.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := B j) (hs := hBm j)
        (hμs := measure_ne_top μ (B j)) (c := (1 : ℂ)))
    have hB_ae : (B (next j) : Set X) =ᵐ[μ] T ⁻¹' B j := by
      by_cases hjm : j.val + 1 < m
      · have hnext : (next j).val = j.val + 1 := Nat.mod_eq_of_lt hjm
        exact EventuallyEqSet.of_eq <| by
          ext x
          simp only [B, hnext, Set.mem_preimage, Function.iterate_succ_apply]
      · have heq : j.val + 1 = m := le_antisymm j.isLt (not_lt.mp hjm)
        have hnext : (next j).val = 0 := by simp [next, heq]
        have hBnext : B (next j) = A := by simp [B, hnext]
        have hTpre : T ⁻¹' B j = T^[m] ⁻¹' A := by
          ext x
          simp only [B, Set.mem_preimage]
          rw [← Function.iterate_succ_apply T j.val x, Nat.succ_eq_add_one, heq]
        rw [hBnext, hTpre]
        exact hAm_ae.symm
    have hind_ae : (fun x ↦ (B j).indicator (fun _ ↦ (1 : ℂ)) (T x)) =ᵐ[μ]
        (B (next j)).indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [hB_ae.symm] with x hx
      have hx' : x ∈ T ⁻¹' B j ↔ x ∈ B (next j) := hx
      simp only [Set.indicator_apply, Set.mem_preimage] at hx' ⊢
      split_ifs with hmem₁ hmem₂ hmem₂
      · rfl
      · exact False.elim (hmem₂ (hx'.mp hmem₁))
      · exact False.elim (hmem₁ (hx'.mpr hmem₂))
      · rfl
    exact hcomp.trans (hind_ae.trans indicatorConstLp_coeFn.symm)
  have hspan : ∀ ψ : Lp ℂ 2 μ, ∃ c : Fin m → ℂ, ψ = ∑ j : Fin m, c j • v j := by
    intro ψ
    have hconsts : ∀ j : Fin m, ∃ c : ℂ, ⇑ψ =ᵐ[μ.restrict (B j)] fun _ ↦ c := fun j ↦
      ((Lp.aestronglyMeasurable ψ).aemeasurable.restrict).exists_ae_eq_const_restrict_of_atom
        (measure_ne_top μ (B j))
        (isAtom_iterate_preimage_of_surjective hT.toMeasurePreserving hsurj hA j.val)
    choose c hc using hconsts
    refine ⟨c, Lp.ext_iff.mpr ?_⟩
    have hae_all : ∀ᵐ x ∂μ, ∀ j : Fin m, x ∈ B j → ψ x = c j :=
      ae_all_iff.mpr fun j ↦ (ae_restrict_iff' (hBm j)).mp (hc j)
    have hae_disj : ∀ᵐ x ∂μ, ∀ i j : Fin m, i ≠ j → ¬ (x ∈ B i ∧ x ∈ B j) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
        if hij : i = j then Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
        else by
          have hnot : ∀ᵐ x ∂μ, ¬ (x ∈ B i ∧ x ∈ B j) := by
            rw [ae_iff,
              show {a | ¬¬(a ∈ B i ∧ a ∈ B j)} = T^[i.val] ⁻¹' A ∩ T^[j.val] ⁻¹' A from
                by ext; simp [B]]
            exact hdisj hij
          exact hnot.mono fun _ hx _ ↦ hx
    have hae_cov : ∀ᵐ x ∂μ, x ∈ S := hS_univ.mono fun x hx ↦ hx.mpr (Set.mem_univ x)
    have hae_sum : ⇑(∑ j : Fin m, c j • v j) =ᵐ[μ]
        fun x ↦ ∑ j : Fin m, c j * (B j).indicator (fun _ ↦ (1 : ℂ)) x := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        refine (Lp.coeFn_zero ℂ 2 μ).trans ?_
        filter_upwards with x
        simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        simp_rw [Finset.sum_insert has]
        refine (Lp.coeFn_add _ _).trans ?_
        filter_upwards [Lp.coeFn_smul (c a) (v a),
          (indicatorConstLp_coeFn : ⇑(v a) =ᵐ[μ] _), ih] with x hsm hxa hih
        change (c a • v a) x + (∑ j ∈ s, c j • v j) x =
          c a * (B a).indicator (fun _ ↦ (1 : ℂ)) x +
            ∑ j ∈ s, c j * (B j).indicator (fun _ ↦ (1 : ℂ)) x
        rw [hsm, Pi.smul_apply, smul_eq_mul, hxa, hih]
    refine EventuallyEq.symm (hae_sum.trans ?_)
    filter_upwards [hae_all, hae_disj, hae_cov] with x hx_all hx_disj hx_cov
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hx_cov
    have huniq : ∀ j : Fin m, j ≠ j₀ → x ∉ B j := fun j hne hxj ↦
      hx_disj j j₀ hne ⟨hxj, hj₀⟩
    calc ∑ j : Fin m, c j * (B j).indicator (fun _ ↦ (1 : ℂ)) x
        = c j₀ * (B j₀).indicator (fun _ ↦ (1 : ℂ)) x :=
          Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [Set.indicator_of_notMem (huniq j hne)])
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
      _ = c j₀ := by rw [Set.indicator_of_mem hj₀, mul_one]
      _ = ψ x := (hx_all j₀ hj₀).symm
  have hK_pow_v : ∀ (r : ℕ) (j : Fin m),
      (K ^ r) (v j) = v ⟨(j.val + r) % m, Nat.mod_lt _ hm_pos⟩ := by
    intro r
    induction r with
    | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
    | succ r ih =>
      intro j
      rw [pow_succ', mul_apply_eq_comp, ih, hK_step]
      congr 1; ext
      simp only [next]
      rw [Nat.mod_add_mod, Nat.add_assoc]
  have hKm : K ^ m = 1 := by
    ext1 ψ
    obtain ⟨c, rfl⟩ := hspan ψ
    simp only [map_sum, map_smul, one_apply_eq_self]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hK_pow_v m j]
    congr 2; ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  refine ⟨m, hm_pos, Subset.antisymm (spectrum_subset_roots_of_pow_eq_one hKm) fun z hz ↦ ?_⟩
  dsimp only [Set.mem_ofPred_eq] at hz
  have hz_ne : z ≠ 0 := fun hz0 ↦ by simp [hz0, hm_pos.ne'] at hz
  let u : Lp ℂ 2 μ := ∑ j : Fin m, (z ^ (-(j.val : ℤ))) • v j
  have hu_ne : u ≠ 0 := by
    intro hu0
    let j₀ : Fin m := ⟨0, hm_pos⟩
    have hinner : ⟪v j₀, u⟫_ℂ = ((μ.real A : ℂ)) := by
      rw [inner_sum]
      have hterm : ∀ j : Fin m, ⟪v j₀, (z ^ (-(j.val : ℤ))) • v j⟫_ℂ =
          if j = j₀ then (μ.real A : ℂ) else 0 := fun j ↦ by
        rw [inner_smul_right]
        split_ifs with hjj
        · subst hjj
          have hv0 : ⟪v j₀, v j₀⟫_ℂ = (μ.real (B j₀) : ℂ) := by
            rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one, inter_self]; rfl
          have hB0 : B j₀ = A := by simp [B, j₀]
          simpa [j₀] using hv0.trans (congrArg (fun s ↦ (μ.real s : ℂ)) hB0)
        · have horth : ⟪v j₀, v j⟫_ℂ = 0 := by
            rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one, measureReal_def,
              show B j₀ ∩ B j = T^[j₀.val] ⁻¹' A ∩ T^[j.val] ⁻¹' A from rfl,
              hdisj (Ne.symm hjj)]
            simp
          rw [horth, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq' Finset.univ j₀]
      simp
    have h0 : ⟪v j₀, u⟫_ℂ = 0 := by rw [hu0, inner_zero_right]
    rw [hinner] at h0
    exact (ENNReal.toReal_pos hApos.ne' (measure_ne_top μ A)).ne' (Complex.ofReal_eq_zero.mp h0)
  have hKu : K u = z • u := by
    calc K u = ∑ j : Fin m, (z ^ (-(j.val : ℤ))) • K (v j) := by simp [u]
      _ = ∑ j : Fin m, (z ^ (-(j.val : ℤ))) • v (next j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hK_step]
      _ = ∑ j : Fin m, (z * z ^ (-((next j).val : ℤ))) • v (next j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        by_cases hjm : j.val + 1 < m
        · have hnext : (next j).val = j.val + 1 := Nat.mod_eq_of_lt hjm
          rw [hnext, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hz_ne, zpow_neg_one,
            mul_comm (z ^ (-(j.val : ℤ))), ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
        · have heq : j.val + 1 = m := le_antisymm j.isLt (not_lt.mp hjm)
          have hnext : (next j).val = 0 := by simp [next, heq]
          have hj_eq : (-(j.val : ℤ)) = 1 - (m : ℤ) := by omega
          rw [hnext, Nat.cast_zero, neg_zero, zpow_zero, mul_one, hj_eq, sub_eq_add_neg,
            zpow_add₀ hz_ne, zpow_one, zpow_neg, zpow_natCast, hz, inv_one, mul_one]
      _ = z • ∑ j : Fin m, (z ^ (-((next j).val : ℤ))) • v (next j) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm
      _ = z • u := by
        congr 1
        refine Finset.sum_bij (fun j _ ↦ next j) (fun _ _ ↦ Finset.mem_univ _)
          (fun i _ j _ hij ↦ ?_) (fun j _ ↦ ?_) (fun _ _ ↦ rfl)
        · have hmod : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
          ext
          rcases eq_or_ne (i.val + 1) m with hi | hi <;>
            rcases eq_or_ne (j.val + 1) m with hj | hj
          · omega
          · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [hj, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hj0 : j.val = 0
          · refine ⟨⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩, Finset.mem_univ _, ?_⟩
            ext; change (m - 1 + 1) % m = j.val
            rw [Nat.sub_add_cancel hm_pos, Nat.mod_self, hj0]
          · refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            ext
            simp only [next]
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), Nat.mod_eq_of_lt j.isLt]
  exact mem_spectrum_of_koopmanL2CLM_eigenvalue T hT.toMeasurePreserving hu_ne hKu

private lemma exists_pairwise_disjoint_iterate_preimage [IsProbabilityMeasure μ] [NoAtoms μ]
    {T : X → X} (hT : Ergodic T μ) :
    ∀ N : ℕ, 0 < N →
      ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧
        Pairwise (Disjoint on fun j : Fin N ↦ T^[j.val] ⁻¹' B) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨Set.univ, MeasurableSet.univ, by simp, fun i j hij ↦ ?_⟩
    exact False.elim (hij (Subsingleton.elim i j))
  | succ N hN_pos ih =>
    obtain ⟨B, hBm, hBpos, hBdisj⟩ := ih
    have h2N_ne_top : (2 : ℝ≥0∞) * (N : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)
    have ht_pos : 0 < min (μ B) (1 / (2 * (N : ℝ≥0∞))) :=
      lt_min hBpos (ENNReal.div_pos one_ne_zero h2N_ne_top)
    obtain ⟨D, hDB, hDm, hDt⟩ :=
      NoAtoms.exists_measurable_subset_measure_eq hBm (min_le_left (μ B) (1 / (2 * (N : ℝ≥0∞))))
    have hDpos : 0 < μ D := hDt.symm ▸ ht_pos
    have hDle : μ D ≤ 1 / (2 * (N : ℝ≥0∞)) := hDt.symm ▸ min_le_right _ _
    let C : Set X := D \ T^[N] ⁻¹' D
    have hTNm : MeasurableSet (T^[N] ⁻¹' D) := (hT.toMeasurePreserving.iterate N).measurable hDm
    have hCm : MeasurableSet C := hDm.diff hTNm
    have hCpos : 0 < μ C := by
      by_contra hC0
      have hC_null : μ C = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hC0)
      have hnotC : ∀ᵐ x ∂μ, x ∉ C := by
        rw [ae_iff, show {a | ¬ a ∉ C} = C from by ext; simp]
        exact hC_null
      have hD_sub_ae : D ≤ᵐ[μ] T^[N] ⁻¹' D :=
        hnotC.mono fun x hx hxD ↦ by_contra fun hnx ↦ hx ⟨hxD, hnx⟩
      have hTD_eq : μ (T^[N] ⁻¹' D) = μ D :=
        (hT.toMeasurePreserving.iterate N).measure_preimage hDm.nullMeasurableSet
      have hD_ae : D =ᵐ[μ] T^[N] ⁻¹' D :=
        ae_eq_of_ae_subset_of_measure_ge hD_sub_ae hTD_eq.le hDm.nullMeasurableSet
          (measure_ne_top μ (T^[N] ⁻¹' D))
      let S : Set X := ⋃ j : Fin N, T^[j.val] ⁻¹' D
      have hSm : MeasurableSet S :=
        MeasurableSet.iUnion fun j ↦ (hT.toMeasurePreserving.iterate j.val).measurable hDm
      have hS_inv : T ⁻¹' S =ᵐ[μ] S := preimage_iUnion_iterate_fin_ae_eq hN_pos hD_ae.symm
      rcases hT.prob_eq_zero_or_one hSm.nullMeasurableSet hS_inv with hS0 | hS1
      · have hle : μ D ≤ μ S :=
          measure_mono (Set.subset_iUnion (fun j : Fin N ↦ T^[j.val] ⁻¹' D) ⟨0, hN_pos⟩)
        rw [hS0] at hle
        exact hDpos.not_ge hle
      · have hS_le : μ S ≤ (N : ℝ≥0∞) * μ D := by
          calc μ S ≤ ∑ j : Fin N, μ (T^[j.val] ⁻¹' D) := measure_iUnion_fintype_le _ _
            _ = ∑ _j : Fin N, μ D :=
              Finset.sum_congr rfl fun j _ ↦
                (hT.toMeasurePreserving.iterate j.val).measure_preimage hDm.nullMeasurableSet
            _ = (N : ℝ≥0∞) * μ D := by simp [Finset.sum_const]
        have hN_ne : N ≠ 0 := by omega
        have hND : (N : ℝ≥0∞) * μ D ≤ 1 / 2 := by
          calc (N : ℝ≥0∞) * μ D
              ≤ (N : ℝ≥0∞) * (1 / (2 * (N : ℝ≥0∞))) := mul_le_mul_right hDle _
            _ = 1 / 2 := by
              rw [one_div, one_div (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞) (N : ℝ≥0∞),
                ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)), ← mul_assoc,
                ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN_ne)
                  (ENNReal.natCast_ne_top N), one_mul]
        have h12 : (1 : ℝ≥0∞) ≤ 1 / 2 := calc
          (1 : ℝ≥0∞) = μ S := hS1.symm
          _ ≤ (N : ℝ≥0∞) * μ D := hS_le
          _ ≤ 1 / 2 := hND
        exact absurd h12 (by norm_num)
    refine ⟨C, hCm, hCpos, fun i j hij ↦ ?_⟩
    wlog hlt : i.val < j.val generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij).symm)).symm
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hjN | hjN
    · have hdisjB := hBdisj (i := ⟨i.val, lt_trans hlt hjN⟩) (j := ⟨j.val, hjN⟩)
        (Fin.ne_of_val_ne hlt.ne)
      exact hdisjB.mono ((Set.preimage_mono Set.sdiff_subset).trans (Set.preimage_mono hDB))
        ((Set.preimage_mono Set.sdiff_subset).trans (Set.preimage_mono hDB))
    · by_cases hi0 : i.val = 0
      · have hiC : T^[i.val] ⁻¹' C = C := by simp [hi0]
        have hjC : T^[j.val] ⁻¹' C ⊆ T^[N] ⁻¹' D := by
          rw [hjN]
          exact Set.preimage_mono Set.sdiff_subset
        change Disjoint (T^[i.val] ⁻¹' C) (T^[j.val] ⁻¹' C)
        rw [hiC]
        exact disjoint_sdiff_self_left.mono_right hjC
      · have hk_pos : 0 < N - i.val := by omega
        have hk_lt : N - i.val < N := by omega
        have hdisjB := hBdisj (i := ⟨0, hN_pos⟩) (j := ⟨N - i.val, hk_lt⟩)
          (Fin.ne_of_val_ne (show (0 : ℕ) ≠ N - i.val by omega))
        have hdisjC : Disjoint C (T^[N - i.val] ⁻¹' C) :=
          hdisjB.mono (Set.sdiff_subset.trans hDB)
            (Set.preimage_mono (Set.sdiff_subset.trans hDB))
        have hj_eq : T^[j.val] ⁻¹' C = T^[i.val] ⁻¹' (T^[N - i.val] ⁻¹' C) := by
          ext x
          simp only [Set.mem_preimage]
          conv_lhs => rw [hjN, show N = (N - i.val) + i.val by omega, Function.iterate_add_apply]
        change Disjoint (T^[i.val] ⁻¹' C) (T^[j.val] ⁻¹' C)
        rw [hj_eq]
        exact hdisjC.preimage (T^[i.val])

/-- For an ergodic measure-preserving transformation `T` on an atomless probability space `(X, μ)`,
the entire unit circle `Metric.sphere (0 : ℂ) 1` lies in the approximate point spectrum (hence the
spectrum) of `koopmanL2CLM T hT.toMeasurePreserving`, even without assuming surjectivity. -/
theorem Ergodic.sphere_subset_approximatePointSpectrum_koopmanL2CLM_of_noAtoms
    [IsProbabilityMeasure μ] [NoAtoms μ] {T : X → X} (hT : Ergodic T μ) :
    Metric.sphere (0 : ℂ) 1 ⊆
      (koopmanL2CLM T hT.toMeasurePreserving).approximatePointSpectrum := by
  let K := koopmanL2CLM T hT.toMeasurePreserving
  intro w hw
  rw [Metric.mem_sphere, dist_zero_right] at hw
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  rw [K.mem_approximatePointSpectrum_iff_forall_pos]
  intro ε hε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (4 / ε ^ 2)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    have h4 : 0 < (4 : ℝ) / ε ^ 2 := by positivity
    linarith [hN0 ▸ hN_gt]
  obtain ⟨B, hBm, hBpos, hBdisj⟩ :=
    exists_pairwise_disjoint_iterate_preimage hT N hN_pos
  let A : ℕ → Set X := fun j ↦ T^[j] ⁻¹' B
  have hAm : ∀ j : ℕ, MeasurableSet (A j) := fun j ↦
    (hT.toMeasurePreserving.iterate j).measurable hBm
  let v : ℕ → Lp ℂ 2 μ := fun j ↦ indicatorConstLp 2 (hAm j) (measure_ne_top μ (A j)) (1 : ℂ)
  have hv_norm : ∀ j : ℕ, ‖v j‖ = Real.sqrt (μ.real B) := fun j ↦ by
    have hnorm : ‖v j‖ = (μ.real (A j)) ^ (1 / 2 : ℝ) := by
      simpa using norm_indicatorConstLp (p := 2) (μ := μ) (s := A j) (hs := hAm j)
        (hμs := measure_ne_top μ (A j)) (c := (1 : ℂ)) (by norm_num) (by norm_num)
    have hAj : μ (A j) = μ B :=
      (hT.toMeasurePreserving.iterate j).measure_preimage hBm.nullMeasurableSet
    rw [hnorm, measureReal_def, hAj, ← measureReal_def, Real.sqrt_eq_rpow]
  have hK_v : ∀ j : ℕ, K (v j) = v (j + 1) := fun j ↦ by
    have hpre : T ⁻¹' A j = A (j + 1) := by ext x; rfl
    simpa [K, hpre] using coeFn_indicatorConstLp_preimage hT.toMeasurePreserving (hAm j)
      (measure_ne_top μ (A j))
  let ψ : Lp ℂ 2 μ := ∑ j ∈ Finset.range N, (w⁻¹ ^ j) • v j
  have hψ_sq : ‖ψ‖ ^ 2 = (N : ℝ) * μ.real B := by
    have hinner : ⟪ψ, ψ⟫_ℂ = (((N : ℝ) * μ.real B : ℝ) : ℂ) := by
      simp only [ψ, sum_inner, inner_sum]
      have hrow : ∀ i ∈ Finset.range N,
          ∑ j ∈ Finset.range N, ⟪(w⁻¹ ^ i) • v i, (w⁻¹ ^ j) • v j⟫_ℂ = (μ.real B : ℂ) := by
        intro i hi
        have hcol : ∀ j ∈ Finset.range N,
            ⟪(w⁻¹ ^ i) • v i, (w⁻¹ ^ j) • v j⟫_ℂ =
              if j = i then (μ.real B : ℂ) else 0 := fun j hj ↦ by
          rw [inner_smul_left, inner_smul_right]
          split_ifs with hij
          · subst hij
            have hconj : star (w⁻¹ ^ j) * (w⁻¹ ^ j) = 1 := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_pow, norm_inv, hw,
                inv_one, one_pow, Complex.ofReal_one, one_pow]
            have hvv : ⟪v j, v j⟫_ℂ = (μ.real B : ℂ) := by
              rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one, inter_self, measureReal_def,
                (hT.toMeasurePreserving.iterate j).measure_preimage hBm.nullMeasurableSet,
                ← measureReal_def]
              rfl
            rw [hvv, ← mul_assoc, ← Complex.star_def, hconj, one_mul]
          · have hvv : ⟪v i, v j⟫_ℂ = 0 := by
              rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
              have hdisj_ij : Disjoint (A i) (A j) :=
                hBdisj (i := ⟨i, Finset.mem_range.mp hi⟩) (j := ⟨j, Finset.mem_range.mp hj⟩)
                  (Fin.ne_of_val_ne (Ne.symm hij))
              simp [hdisj_ij.inter_eq]
            rw [hvv, mul_zero, mul_zero]
        rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Finset.range N) i]
        simp [hi]
      rw [Finset.sum_comm, Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast; rfl
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (Lp ℂ 2 μ) _ _ _ ψ, hinner]
    simp
  have hψ_norm : ‖ψ‖ = Real.sqrt ((N : ℝ) * μ.real B) :=
    (Real.sqrt_sq (norm_nonneg ψ)).symm.trans (congrArg Real.sqrt hψ_sq)
  have hμB_pos : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' (measure_ne_top μ B)
  have hψ_pos : 0 < ‖ψ‖ := by
    rw [hψ_norm]
    exact Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hN_pos) hμB_pos)
  have hres : K ψ - w • ψ = (w⁻¹ ^ (N - 1)) • v N - w • v 0 := by
    have hKψ : K ψ = ∑ j ∈ Finset.range N, (w⁻¹ ^ j) • v (j + 1) := by
      simp only [ψ, map_sum, map_smul, hK_v]
    have hwψ : w • ψ = ∑ j ∈ Finset.range N, (w * w⁻¹ ^ j) • v j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    have hsplit₁ : ∑ j ∈ Finset.range N, (w⁻¹ ^ j) • v (j + 1) =
        (∑ j ∈ Finset.range (N - 1), (w⁻¹ ^ j) • v (j + 1)) + (w⁻¹ ^ (N - 1)) • v N := by
      have hrange : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
      conv_lhs => rw [hrange, Finset.sum_range_succ]
      rw [Nat.sub_add_cancel hN_pos]
    have hsplit₂ : ∑ j ∈ Finset.range N, (w * w⁻¹ ^ j) • v j =
        w • v 0 + ∑ j ∈ Finset.range (N - 1), (w⁻¹ ^ j) • v (j + 1) := by
      have hrange : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
      conv_lhs => rw [hrange, Finset.sum_range_succ']
      rw [pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]
    rw [hKψ, hwψ, hsplit₁, hsplit₂]
    abel
  have hres_le : ‖K ψ - w • ψ‖ ≤ 2 * Real.sqrt (μ.real B) := by
    rw [hres]
    calc ‖(w⁻¹ ^ (N - 1)) • v N - w • v 0‖
        ≤ ‖(w⁻¹ ^ (N - 1)) • v N‖ + ‖w • v 0‖ := norm_sub_le _ _
      _ = Real.sqrt (μ.real B) + Real.sqrt (μ.real B) := by
        rw [norm_smul, norm_pow, norm_inv, hw, inv_one, one_pow, one_mul, hv_norm N,
          norm_smul, hw, one_mul, hv_norm 0]
      _ = 2 * Real.sqrt (μ.real B) := by ring
  refine ⟨((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hψ_pos.le),
      inv_mul_cancel₀ hψ_pos.ne']
  · have hscale : K (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ) - w • (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ) =
        ((‖ψ‖⁻¹ : ℝ) : ℂ) • (K ψ - w • ψ) := by
      rw [map_smul, smul_comm w, smul_sub]
    rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hψ_pos.le)]
    calc ‖ψ‖⁻¹ * ‖K ψ - w • ψ‖
        ≤ ‖ψ‖⁻¹ * (2 * Real.sqrt (μ.real B)) := mul_le_mul_of_nonneg_left hres_le (by positivity)
      _ = 2 / Real.sqrt N := by
        rw [hψ_norm, Real.sqrt_mul (Nat.cast_nonneg N), mul_inv, inv_mul_eq_div]
        have hsqrt_ne : Real.sqrt (μ.real B) ≠ 0 := (Real.sqrt_pos.mpr hμB_pos).ne'
        field_simp [hsqrt_ne]
      _ < ε := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos))]
        have hsq : 4 < (N : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN_gt
        have h1 : (2 : ℝ) ^ 2 < (ε * Real.sqrt N) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          linarith
        exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp h1

/-- When `T : X → X` is ergodic on an atomless probability space `(X, μ)` and `koopmanL2CLM` is
surjective, its spectrum equals the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem Ergodic.spectrum_koopmanL2CLM_of_surjective_of_noAtoms [IsProbabilityMeasure μ]
    [NoAtoms μ] {T : X → X} (hT : Ergodic T μ)
    (hsurj : Function.Surjective (koopmanL2CLM T hT.toMeasurePreserving)) :
    spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = Metric.sphere (0 : ℂ) 1 := by
  let e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    LinearIsometryEquiv.ofSurjective (koopmanL2 T hT.toMeasurePreserving) hsurj
  let u := Unitary.linearIsometryEquiv.symm e
  have hu : (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = koopmanL2CLM T hT.toMeasurePreserving := by
    ext1 φ; rfl
  have hunit : koopmanL2CLM T hT.toMeasurePreserving ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    hu ▸ u.property
  exact Subset.antisymm (spectrum.subset_circle_of_unitary hunit)
    ((Ergodic.sphere_subset_approximatePointSpectrum_koopmanL2CLM_of_noAtoms hT).trans
      (koopmanL2CLM T hT.toMeasurePreserving).approximatePointSpectrum_subset_spectrum)

/-- **Ergodic Koopman spectrum trichotomy**: for any ergodic transformation `T` on a probability
space `(X, μ)`, the complex `L²(μ)` Koopman spectrum is either the closed unit disk
`Metric.closedBall (0 : ℂ) 1` (non-surjective isometry), the unit circle
`Metric.sphere (0 : ℂ) 1` (surjective on an atomless space), or the finite cyclic subgroup
`{z : ℂ | z ^ m = 1}` for some `m > 0` (surjective on an atomic space). -/
theorem Ergodic.spectrum_koopmanL2CLM_trichotomy [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) :
    spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = Metric.closedBall (0 : ℂ) 1 ∨
      spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = Metric.sphere (0 : ℂ) 1 ∨
      ∃ m : ℕ, 0 < m ∧
        spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = {z : ℂ | z ^ m = 1} := by
  by_cases hsurj : Function.Surjective (koopmanL2CLM T hT.toMeasurePreserving)
  · by_cases hatom : ∃ A : Set X, μ.IsAtom A
    · obtain ⟨A, hA⟩ := hatom
      exact Or.inr (Or.inr (Ergodic.spectrum_koopmanL2CLM_of_surjective_of_isAtom hT hsurj hA))
    · have : NoAtoms μ := (noAtoms_iff μ).mpr (not_exists.mp hatom)
      exact Or.inr (Or.inl (Ergodic.spectrum_koopmanL2CLM_of_surjective_of_noAtoms hT hsurj))
  · exact Or.inl (Ergodic.spectrum_koopmanL2CLM_of_not_surjective hT hsurj)

/-- For any ergodic probability-preserving map, `1` lies in the complex `L²` Koopman spectrum. -/
theorem Ergodic.one_mem_spectrum_koopmanL2CLM [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) :
    (1 : ℂ) ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) := by
  rcases Ergodic.spectrum_koopmanL2CLM_trichotomy hT with h | h | ⟨m, _, h⟩ <;> rw [h] <;> simp

/-- **Multiplicative closure of the ergodic Koopman spectrum**: for any ergodic
probability-preserving map `T`, if `λ, η ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving)`, then
`λ * η ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving)`. -/
theorem Ergodic.mul_mem_spectrum_koopmanL2CLM [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving))
    (hc₂ : c₂ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving)) :
    c₁ * c₂ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) := by
  rcases Ergodic.spectrum_koopmanL2CLM_trichotomy hT with h | h | ⟨m, _, h⟩ <;>
    rw [h] at hc₁ hc₂ ⊢
  · rw [Metric.mem_closedBall, dist_zero_right] at hc₁ hc₂ ⊢
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _)).trans
      (by simpa only [one_mul] using hc₂)
  · rw [Metric.mem_sphere, dist_zero_right] at hc₁ hc₂ ⊢
    rw [norm_mul, hc₁, hc₂, one_mul]
  · dsimp only [Set.mem_ofPred_eq] at hc₁ hc₂ ⊢
    rw [mul_pow, hc₁, hc₂, one_mul]

/-- When `T` is ergodic on `(X, μ)` and `koopmanL2CLM T hT.toMeasurePreserving` is surjective,
its spectrum is also closed under multiplicative inversion. -/
theorem Ergodic.inv_mem_spectrum_koopmanL2CLM_of_surjective [IsProbabilityMeasure μ] {T : X → X}
    (hT : Ergodic T μ)
    (hsurj : Function.Surjective (koopmanL2CLM T hT.toMeasurePreserving)) {c : ℂ}
    (hc : c ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving)) :
    c⁻¹ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) := by
  by_cases hatom : ∃ A : Set X, μ.IsAtom A
  · obtain ⟨A, hA⟩ := hatom
    obtain ⟨m, _, hm⟩ := Ergodic.spectrum_koopmanL2CLM_of_surjective_of_isAtom hT hsurj hA
    rw [hm] at hc ⊢
    dsimp only [Set.mem_ofPred_eq] at hc ⊢
    rw [inv_pow, hc, inv_one]
  · have : NoAtoms μ := (noAtoms_iff μ).mpr (not_exists.mp hatom)
    rw [Ergodic.spectrum_koopmanL2CLM_of_surjective_of_noAtoms hT hsurj] at hc ⊢
    rw [Metric.mem_sphere, dist_zero_right] at hc ⊢
    rw [norm_inv, hc, inv_one]

end ErgodicSpectrum

end MeasureTheory

/-! ### 4. Concrete domain-authentic witnesses for all three spectral regimes -/

namespace AddCircle

open MeasureTheory

/-- Normalized Haar measure `AddCircle.haarAddCircle` on `AddCircle p` (`0 < p`) has no atoms. -/
theorem noAtoms_haarAddCircle {p : ℝ} [hp : Fact (0 < p)] :
    NoAtoms (@AddCircle.haarAddCircle p hp) := by
  have : NullSingletonClass (@AddCircle.haarAddCircle p hp) := ⟨fun x ↦ by
    have hmp := @AddCircle.measurePreserving_mk p hp 0
    have hvol : (volume : Measure (AddCircle p)) =
        ENNReal.ofReal p • (@AddCircle.haarAddCircle p hp) := AddCircle.volume_eq_smul_haarAddCircle
    have hsing_vol : (volume : Measure (AddCircle p)) {x} = 0 := by
      rw [← hmp.map_eq, Measure.map_apply AddCircle.measurable_mk' (measurableSet_singleton x),
        Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton x))]
      have hcount : ((((↑) : ℝ → AddCircle p) ⁻¹' {x}) ∩ Set.Ioc 0 (0 + p)).Subsingleton := by
        rintro a ⟨ha, haI⟩ b ⟨hb, hbI⟩
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp <|
          QuotientAddGroup.eq_iff_sub_mem.mp (ha.trans hb.symm)
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
          have hmul : k • p ≤ -p := by rw [zsmul_eq_mul]; nlinarith [hp.out]
          linarith [haI.1, haI.2, hbI.1, hbI.2]
        · simp at hk; exact sub_eq_zero.mp hk.symm
        · have hge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk_pos
          have hmul : p ≤ k • p := by rw [zsmul_eq_mul]; nlinarith [hp.out]
          linarith [haI.1, haI.2, hbI.1, hbI.2]
      exact hcount.countable.measure_zero volume
    rw [hvol, smul_apply, smul_eq_mul, mul_eq_zero] at hsing_vol
    exact hsing_vol.resolve_left (ENNReal.ofReal_pos.mpr hp.out).ne'⟩
  exact (noAtoms_iff _).mpr fun s ↦ Measure.not_isAtom_of_nullSingletonClass s

end AddCircle

namespace MeasureTheory

section SpectrumWitnesses

private lemma coordZero_sign_memLp
    (μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure)
    [IsFiniteMeasure μ] :
    MemLp (fun ω : ℕ → Bool ↦ if ω 0 then (1 : ℂ) else -1) 2 μ := by
  refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
  · exact ((measurable_of_countable fun b : Bool ↦ if b then (1 : ℂ) else -1).comp
      (measurable_pi_apply 0)).aestronglyMeasurable
  · cases ω 0 <;> simp

/-- For the one-sided Bernoulli shift on
`(ℕ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)`, the `L²` Koopman operator is not
surjective: the coordinate-`0` sign observable is unit-norm and orthogonal to its entire range. -/
theorem bernoulliShift_koopmanL2CLM_not_surjective :
    let hmp := (Measure.isStronglyMixing_shift_infinitePi_const
      uniformBoolMeasure).ergodic.toMeasurePreserving
    ¬ Function.Surjective (koopmanL2CLM (TauCeti.Probability.shift Bool) hmp) := by
  intro hmp hsurj
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure
  have hmem : MemLp (fun ω : ℕ → Bool ↦ if ω 0 then (1 : ℂ) else -1) 2 P := coordZero_sign_memLp P
  let ψ : Lp ℂ 2 P := hmem.toLp _
  obtain ⟨φ, hφ⟩ := hsurj ψ
  have hindep : ProbabilityTheory.iIndepFun (fun (n : ℕ) (ω : ℕ → Bool) ↦ ω n) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  let Z : ℕ → (ℕ → Bool) → Bool := fun n ω ↦ ω n
  have hblock := TauCeti.Probability.indep_blockSigma_of_disjoint (μ := P) hindep
    (fun n ↦ measurable_pi_apply n)
    (Set.disjoint_singleton_left.mpr (by simp : (0 : ℕ) ∉ Set.Ici 1))
  have hf_meas : Measurable[TauCeti.Probability.blockSigma Z {0}]
      (fun ω : ℕ → Bool ↦ star (if ω 0 then (1 : ℂ) else -1)) :=
    (measurable_of_countable (fun b : Bool ↦ star (if b then (1 : ℂ) else -1))).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Set.mem_singleton 0))
  let φ_rep : (ℕ → Bool) → ℂ := (Lp.aestronglyMeasurable φ).mk φ
  have hφ_rep_ae : (⇑φ : (ℕ → Bool) → ℂ) =ᵐ[P] φ_rep := (Lp.aestronglyMeasurable φ).ae_eq_mk
  have hg_meas : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici 1)]
      (fun ω : ℕ → Bool ↦ φ_rep (TauCeti.Probability.shift Bool ω)) := by
    have hshift_meas : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici 1)]
        (TauCeti.Probability.shift Bool) := by
      refine @Measurable.of_eval (ℕ → Bool) ℕ (fun _ ↦ Bool)
        (TauCeti.Probability.blockSigma Z (Set.Ici 1)) (fun _ ↦ inferInstance)
        (TauCeti.Probability.shift Bool) fun n ↦ ?_
      have hn : n + 1 ∈ Set.Ici (1 : ℕ) := by simp
      simpa [TauCeti.Probability.shift_apply] using
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) hn
    exact (Lp.aestronglyMeasurable φ).measurable_mk.comp hshift_meas
  have hind_fun : ProbabilityTheory.IndepFun
      (fun ω : ℕ → Bool ↦ star (if ω 0 then (1 : ℂ) else -1))
      (fun ω : ℕ → Bool ↦ φ_rep (TauCeti.Probability.shift Bool ω)) P :=
    ProbabilityTheory.indep_of_indep_of_le hblock hf_meas.comap_le hg_meas.comap_le
  have hint_f :
      AEStronglyMeasurable (fun ω : ℕ → Bool ↦ star (if ω 0 then (1 : ℂ) else -1)) P :=
    (hf_meas.mono (TauCeti.Probability.blockSigma_le {0}
      fun n _ ↦ measurable_pi_apply n) le_rfl).aestronglyMeasurable
  have hint_g :
      AEStronglyMeasurable (fun ω : ℕ → Bool ↦ φ_rep (TauCeti.Probability.shift Bool ω)) P :=
    (hg_meas.mono (TauCeti.Probability.blockSigma_le (Set.Ici 1)
      fun n _ ↦ measurable_pi_apply n) le_rfl).aestronglyMeasurable
  have hf_zero : ∫ ω : ℕ → Bool, star (if ω 0 then (1 : ℂ) else -1) ∂P = 0 := by
    have hch : ∫ ω : ℕ → Bool, (fun b : Bool ↦ star (if b then (1 : ℂ) else -1)) (ω 0) ∂P =
        ∫ b : Bool, star (if b then (1 : ℂ) else -1) ∂uniformBoolMeasure := by
      rw [← Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformBoolMeasure) (0 : ℕ),
        integral_map (measurable_pi_apply 0).aemeasurable
          (measurable_of_countable
            (fun b : Bool ↦ star (if b then (1 : ℂ) else -1))).aestronglyMeasurable]
    rw [hch, uniformBoolMeasure_def, integral_smul_measure,
      integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
    simp
  have hinner_zero : ⟪ψ, koopmanL2CLM (TauCeti.Probability.shift Bool) hmp φ⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪ψ ω, (koopmanL2CLM _ hmp φ) ω⟫_ℂ) =ᵐ[P]
        fun ω ↦ star (if ω 0 then (1 : ℂ) else -1) * φ_rep (TauCeti.Probability.shift Bool ω) := by
      filter_upwards [hmem.coeFn_toLp, coeFn_koopmanL2 _ hmp φ,
        hmp.quasiMeasurePreserving.ae_eq_comp hφ_rep_ae] with ω hψω hKω hrepω
      dsimp only [Function.comp_apply] at hrepω
      rw [RCLike.inner_apply, mul_comm, Complex.star_def, ← Complex.star_def, hψω,
        koopmanL2CLM_apply, hKω, Function.comp_apply, hrepω]
    rw [integral_congr_ae hae,
      ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_fun hint_f hint_g,
      hf_zero, zero_mul]
  have hinner_one : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪ψ ω, ψ ω⟫_ℂ) =ᵐ[P] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hmem.coeFn_toLp] with ω hψω
      rw [RCLike.inner_apply, hψω]
      cases ω 0 <;> simp
    rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  rw [hφ, hinner_one] at hinner_zero
  exact one_ne_zero hinner_zero

/-- **Non-surjective ergodic spectral disk witness**: for the one-sided Bernoulli shift on
`(ℕ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)`, the `L²` Koopman spectrum is the
entire closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem bernoulliShift_koopmanL2CLM_spectrum_eq_closedBall :
    let hErg := (Measure.isStronglyMixing_shift_infinitePi_const uniformBoolMeasure).ergodic
    spectrum ℂ (koopmanL2CLM (TauCeti.Probability.shift Bool) hErg.toMeasurePreserving) =
      Metric.closedBall (0 : ℂ) 1 := by
  intro hErg
  exact Ergodic.spectrum_koopmanL2CLM_of_not_surjective hErg
    bernoulliShift_koopmanL2CLM_not_surjective

/-- **Approximate-point spectrum separation witness**: for the one-sided Bernoulli shift on
`ℕ → Bool`, `0 ∈ spectrum ℂ K` yet `0 ∉ K.approximatePointSpectrum`. -/
theorem bernoulliShift_zero_notMem_approximatePointSpectrum :
    let hErg := (Measure.isStronglyMixing_shift_infinitePi_const uniformBoolMeasure).ergodic
    let K := koopmanL2CLM (TauCeti.Probability.shift Bool) hErg.toMeasurePreserving
    (0 : ℂ) ∈ spectrum ℂ K ∧ (0 : ℂ) ∉ K.approximatePointSpectrum := by
  intro hErg K
  refine ⟨?_, ?_⟩
  · rw [bernoulliShift_koopmanL2CLM_spectrum_eq_closedBall]
    exact Metric.mem_closedBall_self zero_le_one
  · rw [K.notMem_approximatePointSpectrum_iff]
    exact ⟨1, zero_lt_one, fun φ ↦ by simp [K]⟩

/-- **Atomic ergodic finite-root witness**: for `Bool.not` on `(Bool, uniformBoolMeasure)`, the
`L²` Koopman spectrum equals `{z : ℂ | z ^ 2 = 1}` (i.e. `{1, -1}`). -/
theorem boolNot_koopmanL2CLM_spectrum_eq :
    let K := koopmanL2CLM Bool.not ergodic_not_uniformBoolMeasure.toMeasurePreserving
    spectrum ℂ K = {z : ℂ | z ^ 2 = 1} := by
  intro K
  have hmp := ergodic_not_uniformBoolMeasure.toMeasurePreserving
  have hK2 : K ^ 2 = 1 := by
    ext1 φ
    refine Lp.ext_iff.mpr ?_
    have h1 := coeFn_koopmanL2 Bool.not hmp φ
    have h2 := (coeFn_koopmanL2 Bool.not hmp (K φ)).trans (hmp.quasiMeasurePreserving.ae_eq_comp h1)
    refine h2.trans ?_
    filter_upwards with b
    simp [Function.comp_apply, Bool.not_not]
  refine Subset.antisymm (spectrum_subset_roots_of_pow_eq_one hK2) fun z hz ↦ ?_
  dsimp only [Set.mem_ofPred_eq] at hz
  let eT : Lp ℂ 2 uniformBoolMeasure :=
    indicatorConstLp 2 (measurableSet_singleton true) (measure_ne_top _ _) (1 : ℂ)
  let eF : Lp ℂ 2 uniformBoolMeasure :=
    indicatorConstLp 2 (measurableSet_singleton false) (measure_ne_top _ _) (1 : ℂ)
  have hpreT : Bool.not ⁻¹' ({true} : Set Bool) = {false} := by ext b; cases b <;> simp
  have hpreF : Bool.not ⁻¹' ({false} : Set Bool) = {true} := by ext b; cases b <;> simp
  have hKT : K eT = eF := by
    simpa [K, hpreT] using
      coeFn_indicatorConstLp_preimage hmp (measurableSet_singleton true) (measure_ne_top _ _)
  have hKF : K eF = eT := by
    simpa [K, hpreF] using
      coeFn_indicatorConstLp_preimage hmp (measurableSet_singleton false) (measure_ne_top _ _)
  let v : Lp ℂ 2 uniformBoolMeasure := eT + z • eF
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : ⟪eT, v⟫_ℂ = ((uniformBoolMeasure.real {true} : ℝ) : ℂ) := by
      rw [inner_add_right, inner_smul_right,
        L2.inner_indicatorConstLp_one_indicatorConstLp_one, inter_self,
        L2.inner_indicatorConstLp_one_indicatorConstLp_one]
      simp [show ({true} ∩ {false} : Set Bool) = ∅ by ext b; cases b <;> simp]
    rw [hv0, inner_zero_right, eq_comm, Complex.ofReal_eq_zero,
      measureReal_uniformBoolMeasure_singleton] at h1
    norm_num at h1
  have hKv : K v = z • v := by
    simp only [v, map_add, map_smul, hKT, hKF, smul_add, smul_smul, ← pow_two, hz, one_smul,
      add_comm]
  exact mem_spectrum_of_koopmanL2CLM_eigenvalue Bool.not hmp hv_ne hKv

/-- **Atomless unitary ergodic spectral-circle witness**: for the irrational rotation by `√2` on
`(AddCircle (1 : ℝ), AddCircle.haarAddCircle)`, the `L²` Koopman spectrum equals the full unit
circle `Metric.sphere (0 : ℂ) 1`. -/
theorem irrationalRotation_koopmanL2CLM_spectrum_eq_sphere :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    let hmp := measurePreserving_add_left (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) a
    spectrum ℂ (koopmanL2CLM (a + ·) hmp) = Metric.sphere (0 : ℂ) 1 := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro a hmp
  have ha_ord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq; rw [div_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = @AddCircle.haarAddCircle 1 hp := by
    simpa using (@AddCircle.volume_eq_smul_haarAddCircle 1 hp)
  have hErg : Ergodic (a + ·) (@AddCircle.haarAddCircle 1 hp) :=
    hvol ▸ AddCircle.ergodic_add_left.mpr ha_ord
  have hsurj : Function.Surjective (koopmanL2CLM (a + ·) hErg.toMeasurePreserving) := by
    intro φ
    refine ⟨koopmanL2CLM (-a + ·) (measurePreserving_add_left AddCircle.haarAddCircle (-a)) φ, ?_⟩
    refine Lp.ext_iff.mpr <| (coeFn_koopmanL2 (a + ·) hErg.toMeasurePreserving _).trans ?_
    refine (hErg.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_koopmanL2 (-a + ·) _ φ)).trans ?_
    filter_upwards with x
    simp
  have : NoAtoms (@AddCircle.haarAddCircle 1 hp) := AddCircle.noAtoms_haarAddCircle
  exact Ergodic.spectrum_koopmanL2CLM_of_surjective_of_noAtoms hErg hsurj

end SpectrumWitnesses

end MeasureTheory
