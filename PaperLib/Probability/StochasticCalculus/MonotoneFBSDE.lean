module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.StochasticCalculus.LinearBSDEExt
public import PaperLib.Probability.StochasticCalculus.VectorItoCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Energy Stability and Uniqueness for Coupled Monotone FBSDEs

This module proves the global $L^2$ Peng--Wu a priori energy stability estimate and global
strong uniqueness on any finite horizon $[0, T]$ for coupled monotone forward-backward stochastic
differential equations driven by a finite family of independent continuous filtered Brownian
motions `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`, under both monotonicity sign
conventions `s = 1` and `s = -1`:
$$\mathrm{d}X_t = b(t, X_t, Y_t, Z_t)\,\mathrm{d}t
  + \sigma(t, X_t, Y_t, Z_t)\,\mathrm{d}B_t, \qquad X_0 = a,$$
$$-\mathrm{d}Y_t = f(t, X_t, Y_t, Z_t)\,\mathrm{d}t - Z_t\,\mathrm{d}B_t,
  \qquad Y_T = g(X_T).$$

Setting $A(t, \omega, x, y, z) \coloneqq (-f, b, \sigma)(t, \omega, x, y, z)$, the $s$-monotonicity
hypotheses require $\beta_2 \|w - w'\|^2 \le s \langle A(t, w) - A(t, w'), w - w' \rangle$ and
$\beta_2 \|x - x'\|^2 \le -s \langle g(x) - g(x'), x - x' \rangle$ for $s \in \{1, -1\}$ and
$\beta_2 > 0$ (without Lipschitz continuity).

## Main declarations

* `ProbabilityTheory.IsVectorMultiItoProcess.congr_ite_drift_diff`: coefficient congruence on
  `((timeMeasure T).prod P)` for stopped-at-`T` vector multi-Brownian Itô processes.
* `ProbabilityTheory.monotoneFBSDE_energy_sub_le`: a priori $L^2$ Peng--Wu energy stability bound.
* `ProbabilityTheory.monotoneFBSDESolution_indist`: global uniqueness up to indistinguishability of
  `X`, `Y` and `((timeMeasure T).prod P)`-a.e. equality of `Z`.

## References

* Shaolin Ji, Shige Peng, Ying Peng, Xichuan Zhang, *A Novel Control Method for Solving
  High-Dimensional Hamiltonian Systems Through Deep Neural Networks*, arXiv:2111.02636 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Phase-Space Helpers and $L^2$ Congruence Utilities -/

section Helpers

private abbrev DualVec (n ι : Type*) :=
  WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))

private abbrev PhaseVec (n ι : Type*) :=
  WithLp 2 (EuclideanSpace ℝ n × DualVec n ι)

private abbrev mkPhaseVec {n ι : Type*} (x y : EuclideanSpace ℝ n)
    (z : EuclideanSpace ℝ (n × ι)) : PhaseVec n ι :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, z))

private abbrev colVec {n ι : Type*} (z : EuclideanSpace ℝ (n × ι)) (j : ι) :
    EuclideanSpace ℝ n :=
  WithLp.toLp 2 fun i : n ↦ z.ofLp (i, j)

private lemma mkPhaseVec_sub {n ι : Type*} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ n)
    (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    mkPhaseVec (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) =
      mkPhaseVec x₁ y₁ z₁ - mkPhaseVec x₂ y₂ z₂ := by rfl

private lemma inner_mkPhaseVec {n ι : Type*} [Fintype n] [Fintype ι]
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ n) (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    ⟪mkPhaseVec x₁ y₁ z₁, mkPhaseVec x₂ y₂ z₂⟫_ℝ =
      ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  change ⟪x₁, x₂⟫_ℝ + (⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ) = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ
  ring

private lemma norm_sq_mkPhaseVec {n ι : Type*} [Fintype n] [Fintype ι]
    (x y : EuclideanSpace ℝ n) (z : EuclideanSpace ℝ (n × ι)) :
    ‖mkPhaseVec x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkPhaseVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma sum_inner_colVec {n ι : Type*} [Fintype n] [Fintype ι]
    (z₁ z₂ : EuclideanSpace ℝ (n × ι)) :
    ∑ j : ι, ⟪colVec z₁ j, colVec z₂ j⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]

private lemma memLp_mkPhaseVec {α n ι : Type*} [Fintype n] [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {X Y : α → EuclideanSpace ℝ n}
    {Z : α → EuclideanSpace ℝ (n × ι)}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    MemLp (fun p ↦ mkPhaseVec (X p) (Y p) (Z p)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun p ↦ mkPhaseVec (X p) (Y p) (Z p)) μ :=
    (WithLp.prod_continuous_toLp (p := 2) _ _).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk
        ((WithLp.prod_continuous_toLp (p := 2) _ _).comp_aestronglyMeasurable
          (hY.aestronglyMeasurable.prodMk hZ.aestronglyMeasurable)))
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  have hint : Integrable (fun p ↦ ‖X p‖ ^ 2 + ‖Y p‖ ^ 2 + ‖Z p‖ ^ 2) μ :=
    (((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX).add
      ((memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY)).add
      ((memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).mp hZ)
  exact hint.congr (.of_forall fun p ↦ (norm_sq_mkPhaseVec (X p) (Y p) (Z p)).symm)

private lemma integrable_inner_of_memLp_two {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  simp only [h1, h2]

private lemma ae_prod_all_of_ite_gt {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {f g : ℝ≥0 → Ω → E}
    (hf_gt : ∀ t ω, T < t → f t ω = g t ω)
    (heq : Function.uncurry f =ᵐ[(timeMeasure T).prod P] Function.uncurry g) (S : ℝ≥0) :
    Function.uncurry f =ᵐ[(timeMeasure S).prod P] Function.uncurry g := by
  let B : Set (ℝ≥0 × Ω) := {p | f p.1 p.2 ≠ g p.1 p.2}
  have hB_sub : B ⊆ Iic T ×ˢ Set.univ := fun p hp ↦ by
    refine ⟨?_, trivial⟩
    by_contra hnot
    exact hp (hf_gt p.1 p.2 (lt_of_not_ge hnot))
  have hsub_meas : ((timeMeasure S).prod P).restrict (Iic T ×ˢ Set.univ) ≤
      (timeMeasure T).prod P := by
    rw [← Measure.prod_restrict]
    refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S) (s' := Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  have hB_T : ((timeMeasure T).prod P) B = 0 := ae_iff.mp heq
  have hB_S : ((timeMeasure S).prod P) B = 0 := by
    refine le_antisymm ?_ bot_le
    calc ((timeMeasure S).prod P) B
        = ((timeMeasure S).prod P) (B ∩ (Iic T ×ˢ Set.univ)) := by
          rw [Set.inter_eq_left.mpr hB_sub]
      _ = (((timeMeasure S).prod P).restrict (Iic T ×ˢ Set.univ)) B := by
          rw [Measure.restrict_apply' (measurableSet_Iic.prod MeasurableSet.univ)]
      _ ≤ ((timeMeasure T).prod P) B := hsub_meas B
      _ = 0 := hB_T
  exact ae_iff.mpr hB_S

private lemma ae_ae_prod_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {p : ℝ≥0 × Ω → Prop}
    (hp : ∀ᵐ q ∂((timeMeasure T).prod P), p q) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(timeMeasure T), p (s, ω) := by
  have hswap : ∀ᵐ x ∂(P.prod (timeMeasure T)), p (Prod.swap x) :=
    (Measure.measurePreserving_swap
      (μ := P) (ν := timeMeasure T)).quasiMeasurePreserving.tendsto_ae.eventually hp
  exact Measure.ae_ae_of_ae_prod hswap

/-- Replace stopped-at-`T` drift and diffusion coefficients of an `IsVectorMultiItoProcess`
by `((timeMeasure T).prod P)`-a.e. equal `BrownianIntegrable` coefficients. -/
theorem IsVectorMultiItoProcess.congr_ite_drift_diff
    {Ω ι n : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (B k) P}
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a a' : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {b b' : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ B P hW X X₀
      (fun t ω ↦ if t ≤ T then a t ω else 0)
      (fun j t ω ↦ if t ≤ T then b j t ω else 0))
    (ha'_bi : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then a' t ω else 0).ofLp i))
    (hb'_bi : ∀ j : ι, ∀ i : n,
      BrownianIntegrable ℱ P (fun t ω ↦ (if t ≤ T then b' j t ω else 0).ofLp i))
    (ha_eq : Function.uncurry (fun t ω ↦ if t ≤ T then a t ω else 0) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun t ω ↦ if t ≤ T then a' t ω else 0))
    (hb_eq : ∀ j : ι,
      Function.uncurry (fun t ω ↦ if t ≤ T then b j t ω else 0) =ᵐ[(timeMeasure T).prod P]
      Function.uncurry (fun t ω ↦ if t ≤ T then b' j t ω else 0)) :
    IsVectorMultiItoProcess ℱ B P hW X X₀
      (fun t ω ↦ if t ≤ T then a' t ω else 0)
      (fun j t ω ↦ if t ≤ T then b' j t ω else 0) := by
  intro i
  rw [isMultiItoProcess_iff]
  have ha_ofLp : ∀ S : ℝ≥0,
      Function.uncurry (fun t ω ↦ (if t ≤ T then a t ω else 0).ofLp i) =ᵐ[(timeMeasure S).prod P]
      Function.uncurry (fun t ω ↦ (if t ≤ T then a' t ω else 0).ofLp i) := fun S ↦
    (ae_prod_all_of_ite_gt (fun t ω ht ↦ by simp [not_le_of_gt ht]) ha_eq S).mono fun p hp ↦
      congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hp
  have hb_ofLp (j : ι) : ∀ S : ℝ≥0,
      Function.uncurry (fun t ω ↦ (if t ≤ T then b j t ω else 0).ofLp i)
        =ᵐ[(timeMeasure S).prod P]
      Function.uncurry (fun t ω ↦ (if t ≤ T then b' j t ω else 0).ofLp i) := fun S ↦
    (ae_prod_all_of_ite_gt (fun t ω ht ↦ by simp [not_le_of_gt ht]) (hb_eq j) S).mono
      fun p hp ↦ congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hp
  refine ⟨(hX i).stronglyMeasurable_init, (hX i).memLp_init, (hX i).isStronglyPredictable_X,
    (hX i).ae_continuous_X, (hX i).memLp_X, ha'_bi i, fun j ↦ hb'_bi j i, fun t ↦ ?_⟩
  have hdrift_eq : (fun ω ↦ ∫ s in Set.Ioc 0 t, (if s ≤ T then a s ω else 0).ofLp i ∂nnvolume)
      =ᵐ[P] fun ω ↦ ∫ s in Set.Ioc 0 t, (if s ≤ T then a' s ω else 0).ofLp i ∂nnvolume := by
    filter_upwards [ae_ae_prod_right (ha_ofLp t)] with ω hω
    rw [← timeMeasure_eq_nnvolume_restrict]
    exact integral_congr_ae hω
  have hito_eq (j : ι) :
      (hW j).itoIntegral (fun s ω ↦ (if s ≤ T then b j s ω else 0).ofLp i) t =ᵐ[P]
      (hW j).itoIntegral (fun s ω ↦ (if s ≤ T then b' j s ω else 0).ofLp i) t :=
    ((hW j).itoIntegral_congr_indist (hc j) ((hX i).brownianIntegrable_diff j)
      ((hb'_bi j i).isStronglyPredictable) (hb_ofLp j)).ae_eq_eval t
  filter_upwards [(hX i).ae_eq t, hdrift_eq, ae_all_iff.mpr hito_eq] with ω hXt hdr hito
  rw [hXt, hdr]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hito j

private lemma isVectorMultiItoProcess_eq_ite_T_of_gt
    {Ω ι n : Type*} [Fintype ι] [Finite n] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (B k) P}
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ n} {Y₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY : IsVectorMultiItoProcess ℱ B P hW Y Y₀
      (fun t ω ↦ if t ≤ T then a t ω else 0)
      (fun j t ω ↦ if t ≤ T then b j t ω else 0)) {t : ℝ≥0} (ht : T < t) :
    Y t =ᵐ[P] Y T := by
  have hcoord (i : n) : (fun ω ↦ (Y t ω).ofLp i) =ᵐ[P] fun ω ↦ (Y T ω).ofLp i := by
    have hdrift_eq (ω : Ω) :
        ∫ s in Set.Ioc 0 t, (if s ≤ T then a s ω else 0).ofLp i ∂nnvolume =
        ∫ s in Set.Ioc 0 T, (if s ≤ T then a s ω else 0).ofLp i ∂nnvolume := by
      have hinter1 : Set.Ioc 0 t ∩ Set.Iic T = Set.Ioc 0 T := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun h1 ↦ ⟨h1.1.1, h1.2⟩, fun h1 ↦ ⟨⟨h1.1, h1.2.trans ht.le⟩, h1.2⟩⟩
      rw [show (∫ s in Set.Ioc 0 t, (if s ≤ T then a s ω else 0).ofLp i ∂nnvolume) =
          ∫ s in Set.Ioc 0 t, (Set.Iic T).indicator (fun s ↦ (a s ω).ofLp i) s ∂nnvolume by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        by_cases hs : s ≤ T <;> simp [hs],
        setIntegral_indicator measurableSet_Iic, hinter1]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [hs.2]
    have hito_eq (j : ι) :
        (hW j).itoIntegral (fun s ω ↦ (if s ≤ T then b j s ω else 0).ofLp i) t =ᵐ[P]
        (hW j).itoIntegral (fun s ω ↦ (if s ≤ T then b j s ω else 0).ofLp i) T := by
      have hind := ((hW j).itoIntegral_indicator_Iic_indist (hc j)
        ((hY i).brownianIntegrable_diff j) T).ae_eq_eval t
      have hcut : (fun s ω ↦ if s ≤ T then (if s ≤ T then b j s ω else 0).ofLp i else 0) =
          fun s ω ↦ (if s ≤ T then b j s ω else 0).ofLp i := by
        ext s ω; by_cases hs : s ≤ T <;> simp [hs]
      rw [hcut, min_eq_right ht.le] at hind
      exact hind
    filter_upwards [(hY i).ae_eq t, (hY i).ae_eq T, ae_all_iff.mpr hito_eq] with ω hYt hYT hito
    rw [hYt, hYT, hdrift_eq ω]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hito j
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact WithLp.ofLp_injective 2 (funext hω)

private lemma memLp_coupledCoeffTriple {Ω ι n : Type*} [Fintype ι] [Fintype n]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (B k) P}
    {T : ℝ≥0} {b : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → PhaseVec n ι → EuclideanSpace ℝ n}
    {a₀ : Ω → EuclideanSpace ℝ n} {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    {φ γ : ℝ≥0 → Ω → EuclideanSpace ℝ n} {ψ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hφ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ t ω).ofLp i))
    (hψ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ t ω).ofLp (i, j)))
    (hγ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ t ω).ofLp i))
    (hX : IsVectorMultiItoProcess ℱ B P hW X a₀
      (fun t ω ↦ if t ≤ T then b t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + φ t ω else 0)
      (fun j t ω ↦ if t ≤ T then
        colVec (σ t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) + ψ t ω) j else 0))
    (hY : IsVectorMultiItoProcess ℱ B P hW Y (Y 0)
      (fun t ω ↦ if t ≤ T then -f t ω (mkPhaseVec (X t ω) (Y t ω) (Z t ω)) - γ t ω else 0)
      (fun j t ω ↦ if t ≤ T then colVec (Z t ω) j else 0)) :
    MemLp (fun p : ℝ≥0 × Ω ↦ mkPhaseVec
      (-f p.1 p.2 (mkPhaseVec (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)))
      (b p.1 p.2 (mkPhaseVec (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)))
      (σ p.1 p.2 (mkPhaseVec (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)))) 2 ((timeMeasure T).prod P) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  let w (p : ℝ≥0 × Ω) := mkPhaseVec (X p.1 p.2) (Y p.1 p.2) (Z p.1 p.2)
  have hIoc_ae : ∀ᵐ p : ℝ≥0 × Ω ∂μ, p.1 ≤ T := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact hp.2
  have hX_dr : MemLp (fun p : ℝ≥0 × Ω ↦ b p.1 p.2 (w p)) 2 μ := by
    have htot := (forall_brownianIntegrable_ofLp_iff.mp fun i ↦
      (hX i).brownianIntegrable_drift).2 T
    have hφ_lp := (forall_brownianIntegrable_ofLp_iff.mp hφ).2 T
    have heq : (fun p : ℝ≥0 × Ω ↦ b p.1 p.2 (w p)) =ᵐ[μ] fun p ↦
        (if p.1 ≤ T then b p.1 p.2 (w p) + φ p.1 p.2 else 0) - φ p.1 p.2 := by
      filter_upwards [hIoc_ae] with p hp
      rw [ite_eq_left hp, add_sub_cancel_right]
    exact (htot.sub hφ_lp).ae_eq heq.symm
  have hX_df : MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 (w p)) 2 μ := by
    have hcol (j : ι) := (forall_brownianIntegrable_ofLp_iff.mp fun i ↦
      (hX i).brownianIntegrable_diff j).2 T
    have hψ_lp := (forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hψ p.1 p.2).2 T
    have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 (w p)) μ := by
      have hm : AEMeasurable (fun p (q : n × ι) ↦ (σ p.1 p.2 (w p)).ofLp q) μ :=
        AEMeasurable.of_eval fun q ↦ by
          have hq1 := ((memLp_two_euclidean_iff.mp (hcol q.2)) q.1).aestronglyMeasurable
          have hq2 := ((memLp_two_euclidean_iff.mp hψ_lp) q).aestronglyMeasurable
          have heq_q : (fun p : ℝ≥0 × Ω ↦ (σ p.1 p.2 (w p)).ofLp q) =ᵐ[μ] fun p ↦
              (if p.1 ≤ T then colVec (σ p.1 p.2 (w p) + ψ p.1 p.2) q.2 else 0).ofLp q.1 -
                (ψ p.1 p.2).ofLp q := by
            filter_upwards [hIoc_ae] with p hp
            change (σ p.1 p.2 (w p)).ofLp (q.1, q.2) = _
            rw [ite_eq_left hp]
            change _ = (σ p.1 p.2 (w p)).ofLp (q.1, q.2) + (ψ p.1 p.2).ofLp (q.1, q.2) -
              (ψ p.1 p.2).ofLp (q.1, q.2)
            ring
          exact (hq1.sub hq2).congr heq_q.symm |>.aemeasurable
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using
        (PiLp.continuous_toLp 2 fun _ : n × ι ↦ ℝ).comp_aestronglyMeasurable
          hm.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
    have hsum : Integrable (fun p : ℝ≥0 × Ω ↦
        2 * ∑ j : ι, ‖if p.1 ≤ T then colVec (σ p.1 p.2 (w p) + ψ p.1 p.2) j else 0‖ ^ 2 +
          2 * ‖ψ p.1 p.2‖ ^ 2) μ :=
      ((integrable_finsetSum Finset.univ fun j _ ↦
        (memLp_two_iff_integrable_sq_norm (hcol j).aestronglyMeasurable).mp
          (hcol j)).const_mul 2).add
        (((memLp_two_iff_integrable_sq_norm hψ_lp.aestronglyMeasurable).mp hψ_lp).const_mul 2)
    refine hsum.mono' (haesm.norm.pow 2) ?_
    filter_upwards [hIoc_ae] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum_col : ‖σ p.1 p.2 (w p) + ψ p.1 p.2‖ ^ 2 =
        ∑ j : ι, ‖if p.1 ≤ T then colVec (σ p.1 p.2 (w p) + ψ p.1 p.2) j else 0‖ ^ 2 := by
      have h1 : ∀ j, (if p.1 ≤ T then colVec (σ p.1 p.2 (w p) + ψ p.1 p.2) j else 0) =
          colVec (σ p.1 p.2 (w p) + ψ p.1 p.2) j := fun j ↦ ite_eq_left hp
      simp_rw [h1, ← real_inner_self_eq_norm_sq, sum_inner_colVec]
    rw [← hsum_col]
    have htri : ‖σ p.1 p.2 (w p)‖ ≤ ‖σ p.1 p.2 (w p) + ψ p.1 p.2‖ + ‖ψ p.1 p.2‖ := by
      simpa only [add_sub_cancel_right] using
        norm_sub_le (σ p.1 p.2 (w p) + ψ p.1 p.2) (ψ p.1 p.2)
    nlinarith [norm_nonneg (σ p.1 p.2 (w p)),
      sq_nonneg (‖σ p.1 p.2 (w p) + ψ p.1 p.2‖ - ‖ψ p.1 p.2‖)]
  have hY_dr : MemLp (fun p : ℝ≥0 × Ω ↦ -f p.1 p.2 (w p)) 2 μ := by
    have htot := (forall_brownianIntegrable_ofLp_iff.mp fun i ↦
      (hY i).brownianIntegrable_drift).2 T
    have hγ_lp := (forall_brownianIntegrable_ofLp_iff.mp hγ).2 T
    have heq : (fun p : ℝ≥0 × Ω ↦ -f p.1 p.2 (w p)) =ᵐ[μ] fun p ↦
        (if p.1 ≤ T then -f p.1 p.2 (w p) - γ p.1 p.2 else 0) + γ p.1 p.2 := by
      filter_upwards [hIoc_ae] with p hp
      rw [ite_eq_left hp, sub_add_cancel]
    exact (htot.add hγ_lp).ae_eq heq.symm
  exact memLp_mkPhaseVec hY_dr hX_dr hX_df

end Helpers

/-! ### 2. Peng--Wu Energy Stability Estimate and Uniqueness -/

section EnergyAndUniqueness

variable {Ω ι n : Type*} [Fintype ι] [Fintype n] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Peng--Wu $L^2$ energy stability estimate** for coupled monotone FBSDEs on $[0, T]$ under
both monotonicity signs $s \in \{1, -1\}$: the terminal state $L^2(P)$ norm and full triple
$L^2((0, T] \times \Omega)$ norm of the difference of two solutions are controlled by
$\beta_2^{-2}$ times the $L^2$ norm of the inhomogeneous forcing differences. -/
theorem monotoneFBSDE_energy_sub_le
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {s β₂ : ℝ} (hs : s = 1 ∨ s = -1) (hβ₂ : 0 < β₂)
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      β₂ * ‖w - w'‖ ^ 2 ≤
        s * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
          WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ)
    (hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪g ω x - g ω x', x - x'⟫_ℝ)
    {a₁ a₂ : Ω → EuclideanSpace ℝ n}
    {φ₁ φ₂ γ₁ γ₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {ψ₁ ψ₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ n}
    (ha_eq : a₁ =ᵐ[P] a₂)
    (hφ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ₁ t ω).ofLp i))
    (hφ₂ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (φ₂ t ω).ofLp i))
    (hψ₁ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ₁ t ω).ofLp (i, j)))
    (hψ₂ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (ψ₂ t ω).ofLp (i, j)))
    (hγ₁ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ₁ t ω).ofLp i))
    (hγ₂ : ∀ i : n, BrownianIntegrable ℱ P (fun t ω ↦ (γ₂ t ω).ofLp i))
    (hξ₁ : MemLp ξ₁ 2 P) (hξ₂ : MemLp ξ₂ 2 P)
    {X₁ X₂ Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX₁ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₁ a₁
      (fun t ω ↦ if t ≤ T then
        b t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω))) + φ₁ t ω else 0)
      (fun j t ω ↦ if t ≤ T then
        WithLp.toLp 2 fun i ↦
          (σ t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω))) + ψ₁ t ω).ofLp (i, j)
        else 0))
    (hY₁ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₁ (Y₁ 0)
      (fun t ω ↦ if t ≤ T then
        -f t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω))) - γ₁ t ω else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 fun i ↦ (Z₁ t ω).ofLp (i, j) else 0))
    (hYT₁ : Y₁ T =ᵐ[P] fun ω ↦ g ω (X₁ T ω) + ξ₁ ω)
    (hZ₁ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z₁ t ω).ofLp (i, j)))
    (hX₂ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a₂
      (fun t ω ↦ if t ≤ T then
        b t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω))) + φ₂ t ω else 0)
      (fun j t ω ↦ if t ≤ T then
        WithLp.toLp 2 fun i ↦
          (σ t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω))) + ψ₂ t ω).ofLp (i, j)
        else 0))
    (hY₂ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₂ (Y₂ 0)
      (fun t ω ↦ if t ≤ T then
        -f t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω))) - γ₂ t ω else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 fun i ↦ (Z₂ t ω).ofLp (i, j) else 0))
    (hYT₂ : Y₂ T =ᵐ[P] fun ω ↦ g ω (X₂ T ω) + ξ₂ ω)
    (hZ₂ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z₂ t ω).ofLp (i, j))) :
    (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P) +
      (∫ p, (‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 + ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 +
        ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P)) ≤
      (1 / β₂ ^ 2) *
        ((∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) +
          ∫ p, (‖γ₁ p.1 p.2 - γ₂ p.1 p.2‖ ^ 2 + ‖φ₁ p.1 p.2 - φ₂ p.1 p.2‖ ^ 2 +
            ‖ψ₁ p.1 p.2 - ψ₂ p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P)) := by
  have := hB.isProbabilityMeasure
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have horth : IsCrossOrthogonalBrownian ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) := by
    rw [isCrossOrthogonalBrownian_iff]
    intro j₁ j₂ hne H₁ H₂ hH₁ hH₂ t
    exact hB.integral_itoIntegral_mul_of_ne hne (hc j₁) (hc j₂) hH₁ hH₂ t
  have hDX := hX₁.sub hc hX₂
  have hDY := hY₁.sub hc hY₂
  have hibp := hDX.integral_inner_sub_eq hc horth hDY T
  have hDX0 : (∫ ω, ⟪(a₁ - a₂) ω, (Y₁ 0 - Y₂ 0) ω⟫_ℝ ∂P) = 0 := by
    have hz : (fun ω ↦ ⟪(a₁ - a₂) ω, (Y₁ 0 - Y₂ 0) ω⟫_ℝ) =ᵐ[P] 0 :=
      ha_eq.mono fun ω hω ↦ by simp [Pi.sub_apply, hω]
    rw [integral_congr_ae hz]
    simp only [Pi.zero_apply, integral_zero]
  rw [hDX0, sub_zero] at hibp
  let w₁ (p : ℝ≥0 × Ω) := mkPhaseVec (X₁ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p.1 p.2)
  let w₂ (p : ℝ≥0 × Ω) := mkPhaseVec (X₂ p.1 p.2) (Y₂ p.1 p.2) (Z₂ p.1 p.2)
  let Aw (k : Fin 2) (p : ℝ≥0 × Ω) := match k with
    | 0 => mkPhaseVec (-f p.1 p.2 (w₁ p)) (b p.1 p.2 (w₁ p)) (σ p.1 p.2 (w₁ p))
    | 1 => mkPhaseVec (-f p.1 p.2 (w₂ p)) (b p.1 p.2 (w₂ p)) (σ p.1 p.2 (w₂ p))
  let I₁ (p : ℝ≥0 × Ω) := mkPhaseVec (-γ₁ p.1 p.2) (φ₁ p.1 p.2) (ψ₁ p.1 p.2)
  let I₂ (p : ℝ≥0 × Ω) := mkPhaseVec (-γ₂ p.1 p.2) (φ₂ p.1 p.2) (ψ₂ p.1 p.2)
  have hw₁_lp : MemLp w₁ 2 μ := memLp_mkPhaseVec (hX₁.memLp_timeMeasure hc T)
    (hY₁.memLp_timeMeasure hc T)
    ((forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hZ₁ p.1 p.2).2 T)
  have hw₂_lp : MemLp w₂ 2 μ := memLp_mkPhaseVec (hX₂.memLp_timeMeasure hc T)
    (hY₂.memLp_timeMeasure hc T)
    ((forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hZ₂ p.1 p.2).2 T)
  have hdw_lp : MemLp (fun p ↦ w₁ p - w₂ p) 2 μ := hw₁_lp.sub hw₂_lp
  have hI₁_lp : MemLp I₁ 2 μ := memLp_mkPhaseVec
    ((forall_brownianIntegrable_ofLp_iff.mp hγ₁).2 T).neg
    ((forall_brownianIntegrable_ofLp_iff.mp hφ₁).2 T)
    ((forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hψ₁ p.1 p.2).2 T)
  have hI₂_lp : MemLp I₂ 2 μ := memLp_mkPhaseVec
    ((forall_brownianIntegrable_ofLp_iff.mp hγ₂).2 T).neg
    ((forall_brownianIntegrable_ofLp_iff.mp hφ₂).2 T)
    ((forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hψ₂ p.1 p.2).2 T)
  have hdI_lp : MemLp (fun p ↦ I₁ p - I₂ p) 2 μ := hI₁_lp.sub hI₂_lp
  have hAw_lp (k : Fin 2) : MemLp (fun p ↦ Aw k p) 2 μ := by
    fin_cases k
    · exact memLp_coupledCoeffTriple hφ₁ hψ₁ hγ₁ hX₁ hY₁
    · exact memLp_coupledCoeffTriple hφ₂ hψ₂ hγ₂ hX₂ hY₂
  have hdAw_lp : MemLp (fun p ↦ Aw 0 p - Aw 1 p) 2 μ := (hAw_lp 0).sub (hAw_lp 1)
  have hg₁_lp : MemLp (fun ω ↦ g ω (X₁ T ω)) 2 P :=
    ((hY₁.memLp T).sub hξ₁).ae_eq (hYT₁.mono fun ω hω ↦ by simp [hω])
  have hg₂_lp : MemLp (fun ω ↦ g ω (X₂ T ω)) 2 P :=
    ((hY₂.memLp T).sub hξ₂).ae_eq (hYT₂.mono fun ω hω ↦ by simp [hω])
  have hdg_lp : MemLp (fun ω ↦ g ω (X₁ T ω) - g ω (X₂ T ω)) 2 P := hg₁_lp.sub hg₂_lp
  have hdXT_lp : MemLp (fun ω ↦ X₁ T ω - X₂ T ω) 2 P := (hX₁.memLp T).sub (hX₂.memLp T)
  have hdξ_lp : MemLp (fun ω ↦ ξ₁ ω - ξ₂ ω) 2 P := hξ₁.sub hξ₂
  have hLHS_eq : s * ∫ ω, ⟪(X₁ - X₂) T ω, (Y₁ - Y₂) T ω⟫_ℝ ∂P =
      s * (∫ ω, ⟪X₁ T ω - X₂ T ω, g ω (X₁ T ω) - g ω (X₂ T ω)⟫_ℝ ∂P) +
        s * (∫ ω, ⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ ∂P) := by
    have hae : (fun ω ↦ ⟪(X₁ - X₂) T ω, (Y₁ - Y₂) T ω⟫_ℝ) =ᵐ[P] fun ω ↦
        ⟪X₁ T ω - X₂ T ω, g ω (X₁ T ω) - g ω (X₂ T ω)⟫_ℝ +
          ⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ := by
      filter_upwards [hYT₁, hYT₂] with ω h1 h2
      simp only [Pi.sub_apply]
      rw [h1, h2, show g ω (X₁ T ω) + ξ₁ ω - (g ω (X₂ T ω) + ξ₂ ω) =
        (g ω (X₁ T ω) - g ω (X₂ T ω)) + (ξ₁ ω - ξ₂ ω) by abel, inner_add_right]
    rw [integral_congr_ae hae,
      integral_add (integrable_inner_of_memLp_two hdXT_lp hdg_lp)
        (integrable_inner_of_memLp_two hdXT_lp hdξ_lp)]
    ring
  have hRHS_eq : s * ∫ p,
        (⟪(X₁ - X₂) p.1 p.2,
            ((fun t ω ↦ if t ≤ T then -f t ω (w₁ (t, ω)) - γ₁ t ω else 0) -
              (fun t ω ↦ if t ≤ T then -f t ω (w₂ (t, ω)) - γ₂ t ω else 0)) p.1 p.2⟫_ℝ +
          ⟪(Y₁ - Y₂) p.1 p.2,
            ((fun t ω ↦ if t ≤ T then b t ω (w₁ (t, ω)) + φ₁ t ω else 0) -
              (fun t ω ↦ if t ≤ T then b t ω (w₂ (t, ω)) + φ₂ t ω else 0)) p.1 p.2⟫_ℝ +
          ∑ j : ι, ⟪((fun j t ω ↦ if t ≤ T then colVec (σ t ω (w₁ (t, ω)) + ψ₁ t ω) j else 0) -
              (fun j t ω ↦ if t ≤ T then colVec (σ t ω (w₂ (t, ω)) + ψ₂ t ω) j else 0)) j p.1 p.2,
            ((fun j t ω ↦ if t ≤ T then colVec (Z₁ t ω) j else 0) -
              (fun j t ω ↦ if t ≤ T then colVec (Z₂ t ω) j else 0)) j p.1 p.2⟫_ℝ) ∂μ =
      (∫ p, s * ⟪Aw 0 p - Aw 1 p, w₁ p - w₂ p⟫_ℝ ∂μ) +
        (∫ p, s * ⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ ∂μ) := by
    rw [← integral_const_mul,
      ← integral_add ((integrable_inner_of_memLp_two hdAw_lp hdw_lp).const_mul s)
        ((integrable_inner_of_memLp_two hdI_lp hdw_lp).const_mul s)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
      with p hp
    simp only [Pi.sub_apply, ite_eq_left hp.2]
    have hcol_sub (j : ι) :
        colVec (σ p.1 p.2 (w₁ p) + ψ₁ p.1 p.2) j - colVec (σ p.1 p.2 (w₂ p) + ψ₂ p.1 p.2) j =
          colVec ((σ p.1 p.2 (w₁ p) - σ p.1 p.2 (w₂ p)) + (ψ₁ p.1 p.2 - ψ₂ p.1 p.2)) j := by
      ext i; simp only [colVec, PiLp.sub_apply, PiLp.add_apply]; ring
    have hz_sub (j : ι) :
        colVec (Z₁ p.1 p.2) j - colVec (Z₂ p.1 p.2) j = colVec (Z₁ p.1 p.2 - Z₂ p.1 p.2) j := by
      ext i; rfl
    simp_rw [hcol_sub, hz_sub, sum_inner_colVec, inner_add_left]
    simp only [Aw, I₁, I₂, w₁, w₂]
    change s * (⟪X₁ p.1 p.2 - X₂ p.1 p.2,
          (-f p.1 p.2 (w₁ p) - γ₁ p.1 p.2) - (-f p.1 p.2 (w₂ p) - γ₂ p.1 p.2)⟫_ℝ +
        ⟪Y₁ p.1 p.2 - Y₂ p.1 p.2,
          (b p.1 p.2 (w₁ p) + φ₁ p.1 p.2) - (b p.1 p.2 (w₂ p) + φ₂ p.1 p.2)⟫_ℝ +
        (⟪σ p.1 p.2 (w₁ p) - σ p.1 p.2 (w₂ p), Z₁ p.1 p.2 - Z₂ p.1 p.2⟫_ℝ +
          ⟪ψ₁ p.1 p.2 - ψ₂ p.1 p.2, Z₁ p.1 p.2 - Z₂ p.1 p.2⟫_ℝ)) = _
    have hinnerA : ⟪mkPhaseVec (-f p.1 p.2 (w₁ p)) (b p.1 p.2 (w₁ p)) (σ p.1 p.2 (w₁ p)) -
        mkPhaseVec (-f p.1 p.2 (w₂ p)) (b p.1 p.2 (w₂ p)) (σ p.1 p.2 (w₂ p)),
        mkPhaseVec (X₁ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p.1 p.2) -
          mkPhaseVec (X₂ p.1 p.2) (Y₂ p.1 p.2) (Z₂ p.1 p.2)⟫_ℝ =
        ⟪-f p.1 p.2 (w₁ p) - -f p.1 p.2 (w₂ p), X₁ p.1 p.2 - X₂ p.1 p.2⟫_ℝ +
          ⟪b p.1 p.2 (w₁ p) - b p.1 p.2 (w₂ p), Y₁ p.1 p.2 - Y₂ p.1 p.2⟫_ℝ +
          ⟪σ p.1 p.2 (w₁ p) - σ p.1 p.2 (w₂ p), Z₁ p.1 p.2 - Z₂ p.1 p.2⟫_ℝ := by
      rw [← mkPhaseVec_sub, ← mkPhaseVec_sub]
      exact inner_mkPhaseVec _ _ _ _ _ _
    have hinnerI : ⟪mkPhaseVec (-γ₁ p.1 p.2) (φ₁ p.1 p.2) (ψ₁ p.1 p.2) -
        mkPhaseVec (-γ₂ p.1 p.2) (φ₂ p.1 p.2) (ψ₂ p.1 p.2),
        mkPhaseVec (X₁ p.1 p.2) (Y₁ p.1 p.2) (Z₁ p.1 p.2) -
          mkPhaseVec (X₂ p.1 p.2) (Y₂ p.1 p.2) (Z₂ p.1 p.2)⟫_ℝ =
        ⟪-γ₁ p.1 p.2 - -γ₂ p.1 p.2, X₁ p.1 p.2 - X₂ p.1 p.2⟫_ℝ +
          ⟪φ₁ p.1 p.2 - φ₂ p.1 p.2, Y₁ p.1 p.2 - Y₂ p.1 p.2⟫_ℝ +
          ⟪ψ₁ p.1 p.2 - ψ₂ p.1 p.2, Z₁ p.1 p.2 - Z₂ p.1 p.2⟫_ℝ := by
      rw [← mkPhaseVec_sub, ← mkPhaseVec_sub]
      exact inner_mkPhaseVec _ _ _ _ _ _
    rw [hinnerA, hinnerI]
    have hx1 : ⟪X₁ p.1 p.2 - X₂ p.1 p.2,
        (-f p.1 p.2 (w₁ p) - γ₁ p.1 p.2) - (-f p.1 p.2 (w₂ p) - γ₂ p.1 p.2)⟫_ℝ =
        ⟪-f p.1 p.2 (w₁ p) - -f p.1 p.2 (w₂ p), X₁ p.1 p.2 - X₂ p.1 p.2⟫_ℝ +
        ⟪-γ₁ p.1 p.2 - -γ₂ p.1 p.2, X₁ p.1 p.2 - X₂ p.1 p.2⟫_ℝ := by
      rw [show (-f p.1 p.2 (w₁ p) - γ₁ p.1 p.2) - (-f p.1 p.2 (w₂ p) - γ₂ p.1 p.2) =
        (-f p.1 p.2 (w₁ p) - -f p.1 p.2 (w₂ p)) + (-γ₁ p.1 p.2 - -γ₂ p.1 p.2) by abel,
        inner_add_right, real_inner_comm (X₁ p.1 p.2 - X₂ p.1 p.2),
        real_inner_comm (X₁ p.1 p.2 - X₂ p.1 p.2)]
    have hy1 : ⟪Y₁ p.1 p.2 - Y₂ p.1 p.2,
        (b p.1 p.2 (w₁ p) + φ₁ p.1 p.2) - (b p.1 p.2 (w₂ p) + φ₂ p.1 p.2)⟫_ℝ =
        ⟪b p.1 p.2 (w₁ p) - b p.1 p.2 (w₂ p), Y₁ p.1 p.2 - Y₂ p.1 p.2⟫_ℝ +
        ⟪φ₁ p.1 p.2 - φ₂ p.1 p.2, Y₁ p.1 p.2 - Y₂ p.1 p.2⟫_ℝ := by
      rw [show (b p.1 p.2 (w₁ p) + φ₁ p.1 p.2) - (b p.1 p.2 (w₂ p) + φ₂ p.1 p.2) =
        (b p.1 p.2 (w₁ p) - b p.1 p.2 (w₂ p)) + (φ₁ p.1 p.2 - φ₂ p.1 p.2) by abel,
        inner_add_right, real_inner_comm (Y₁ p.1 p.2 - Y₂ p.1 p.2),
        real_inner_comm (Y₁ p.1 p.2 - Y₂ p.1 p.2)]
    rw [hx1, hy1]; ring
  have hrel := congrArg (s * ·) hibp
  rw [hLHS_eq, hRHS_eq] at hrel
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hXT_mono : β₂ * ∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P ≤
      -s * ∫ ω, ⟪X₁ T ω - X₂ T ω, g ω (X₁ T ω) - g ω (X₂ T ω)⟫_ℝ ∂P := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm
        hdXT_lp.aestronglyMeasurable).mp hdXT_lp |>.const_mul β₂)
      ((integrable_inner_of_memLp_two hdXT_lp hdg_lp).const_mul (-s)) (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [real_inner_comm]
    exact hg_mono ω (X₁ T ω) (X₂ T ω)
  have hA_mono_int : β₂ * ∫ p, ‖w₁ p - w₂ p‖ ^ 2 ∂μ ≤
      ∫ p, s * ⟪Aw 0 p - Aw 1 p, w₁ p - w₂ p⟫_ℝ ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm
        hdw_lp.aestronglyMeasurable).mp hdw_lp |>.const_mul β₂)
      ((integrable_inner_of_memLp_two hdAw_lp hdw_lp).const_mul s) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (by rw [timeMeasure_eq_nnvolume_restrict]; exact ae_restrict_mem measurableSet_Ioc)]
      with p hp
    exact hA_mono p.1 hp.2 p.2 (w₁ p) (w₂ p)
  have hyoung_T : s * ∫ ω, ⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ ∂P ≤
      (β₂ / 2) * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P) +
        (1 / (2 * β₂)) * (∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) := by
    have h1 := integral_mono_ae ((integrable_inner_of_memLp_two hdXT_lp hdξ_lp).const_mul s)
      (((memLp_two_iff_integrable_sq_norm hdXT_lp.aestronglyMeasurable).mp
        hdXT_lp |>.const_mul (β₂ / 2)).add
        ((memLp_two_iff_integrable_sq_norm hdξ_lp.aestronglyMeasurable).mp
          hdξ_lp |>.const_mul (1 / (2 * β₂)))) (.of_forall fun ω ↦ by
      have hcs : s * ⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ ≤
          ‖X₁ T ω - X₂ T ω‖ * ‖ξ₁ ω - ξ₂ ω‖ := by
        calc s * ⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ
            ≤ |s * ⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ| := le_abs_self _
          _ = |s| * |⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ| := abs_mul _ _
          _ = |⟪X₁ T ω - X₂ T ω, ξ₁ ω - ξ₂ ω⟫_ℝ| := by rw [habs_s, one_mul]
          _ ≤ ‖X₁ T ω - X₂ T ω‖ * ‖ξ₁ ω - ξ₂ ω‖ := abs_real_inner_le_norm _ _
      have hy : ‖X₁ T ω - X₂ T ω‖ * ‖ξ₁ ω - ξ₂ ω‖ ≤
          (β₂ / 2) * ‖X₁ T ω - X₂ T ω‖ ^ 2 + (1 / (2 * β₂)) * ‖ξ₁ ω - ξ₂ ω‖ ^ 2 := by
        have hsq := sq_nonneg (β₂ * ‖X₁ T ω - X₂ T ω‖ - ‖ξ₁ ω - ξ₂ ω‖)
        nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (2 * β₂) ≠ 0)]
      exact hcs.trans hy)
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul] at h1
    rw [integral_add ((memLp_two_iff_integrable_sq_norm
        hdXT_lp.aestronglyMeasurable).mp hdXT_lp |>.const_mul (β₂ / 2))
      ((memLp_two_iff_integrable_sq_norm hdξ_lp.aestronglyMeasurable).mp
        hdξ_lp |>.const_mul (1 / (2 * β₂))),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hyoung_I : -(∫ p, s * ⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ ∂μ) ≤
      (β₂ / 2) * (∫ p, ‖w₁ p - w₂ p‖ ^ 2 ∂μ) +
        (1 / (2 * β₂)) * (∫ p, ‖I₁ p - I₂ p‖ ^ 2 ∂μ) := by
    have hint_neg : Integrable (fun p ↦ -(s * ⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ)) μ :=
      ((integrable_inner_of_memLp_two hdI_lp hdw_lp).const_mul s).neg
    have h1 := integral_mono_ae hint_neg
      (((memLp_two_iff_integrable_sq_norm hdw_lp.aestronglyMeasurable).mp
        hdw_lp |>.const_mul (β₂ / 2)).add
        ((memLp_two_iff_integrable_sq_norm hdI_lp.aestronglyMeasurable).mp
          hdI_lp |>.const_mul (1 / (2 * β₂)))) (.of_forall fun p ↦ by
      have hcs : -(s * ⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ) ≤ ‖I₁ p - I₂ p‖ * ‖w₁ p - w₂ p‖ := by
        calc -(s * ⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ)
            ≤ |s * ⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ| := neg_le_abs _
          _ = |s| * |⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ| := abs_mul _ _
          _ = |⟪I₁ p - I₂ p, w₁ p - w₂ p⟫_ℝ| := by rw [habs_s, one_mul]
          _ ≤ ‖I₁ p - I₂ p‖ * ‖w₁ p - w₂ p‖ := abs_real_inner_le_norm _ _
      have hy : ‖I₁ p - I₂ p‖ * ‖w₁ p - w₂ p‖ ≤
          (β₂ / 2) * ‖w₁ p - w₂ p‖ ^ 2 + (1 / (2 * β₂)) * ‖I₁ p - I₂ p‖ ^ 2 := by
        have hsq := sq_nonneg (β₂ * ‖w₁ p - w₂ p‖ - ‖I₁ p - I₂ p‖)
        nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (2 * β₂) ≠ 0)]
      exact hcs.trans hy)
    dsimp only [Pi.add_apply] at h1
    rw [integral_neg] at h1
    rw [integral_add ((memLp_two_iff_integrable_sq_norm
        hdw_lp.aestronglyMeasurable).mp hdw_lp |>.const_mul (β₂ / 2))
      ((memLp_two_iff_integrable_sq_norm hdI_lp.aestronglyMeasurable).mp
        hdI_lp |>.const_mul (1 / (2 * β₂))),
      integral_const_mul (β₂ / 2), integral_const_mul (1 / (2 * β₂))] at h1
    exact h1
  have hsum_half :
      (β₂ / 2) * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P) + (∫ p, ‖w₁ p - w₂ p‖ ^ 2 ∂μ)) ≤
      (1 / (2 * β₂)) * ((∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) + (∫ p, ‖I₁ p - I₂ p‖ ^ 2 ∂μ)) := by
    linarith
  have hfin :
      (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P) + (∫ p, ‖w₁ p - w₂ p‖ ^ 2 ∂μ) ≤
      (1 / β₂ ^ 2) * ((∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) + (∫ p, ‖I₁ p - I₂ p‖ ^ 2 ∂μ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_half (by positivity : 0 ≤ 2 / β₂)
    have hL_eq : (2 / β₂) * ((β₂ / 2) * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P) +
        (∫ p, ‖w₁ p - w₂ p‖ ^ 2 ∂μ))) =
        (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P) + (∫ p, ‖w₁ p - w₂ p‖ ^ 2 ∂μ) := by
      field_simp [hβ₂.ne']
    have hR_eq : (2 / β₂) * ((1 / (2 * β₂)) * ((∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) +
        (∫ p, ‖I₁ p - I₂ p‖ ^ 2 ∂μ))) =
        (1 / β₂ ^ 2) * ((∫ ω, ‖ξ₁ ω - ξ₂ ω‖ ^ 2 ∂P) + (∫ p, ‖I₁ p - I₂ p‖ ^ 2 ∂μ)) := by
      field_simp [hβ₂.ne']
    linarith
  have hw_sq (p : ℝ≥0 × Ω) : ‖w₁ p - w₂ p‖ ^ 2 =
      ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 + ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 +
        ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2 := by
    change ‖mkPhaseVec (X₁ p.1 p.2 - X₂ p.1 p.2) (Y₁ p.1 p.2 - Y₂ p.1 p.2)
      (Z₁ p.1 p.2 - Z₂ p.1 p.2)‖ ^ 2 = _
    exact norm_sq_mkPhaseVec _ _ _
  have hI_sq (p : ℝ≥0 × Ω) : ‖I₁ p - I₂ p‖ ^ 2 =
      ‖γ₁ p.1 p.2 - γ₂ p.1 p.2‖ ^ 2 + ‖φ₁ p.1 p.2 - φ₂ p.1 p.2‖ ^ 2 +
        ‖ψ₁ p.1 p.2 - ψ₂ p.1 p.2‖ ^ 2 := by
    change ‖mkPhaseVec (-γ₁ p.1 p.2 - -γ₂ p.1 p.2) (φ₁ p.1 p.2 - φ₂ p.1 p.2)
      (ψ₁ p.1 p.2 - ψ₂ p.1 p.2)‖ ^ 2 = _
    rw [norm_sq_mkPhaseVec, neg_sub_neg, norm_sub_rev]
  simpa only [hw_sq, hI_sq] using hfin

/-- **Global uniqueness of monotone coupled FBSDE solutions** up to indistinguishability for
`X` and `Y` and `((timeMeasure T).prod P)`-a.e. equality for `Z`, under either monotonicity sign
`s = 1` or `s = -1` (without requiring Lipschitz continuity). -/
theorem monotoneFBSDESolution_indist
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {T : ℝ≥0} {s β₂ : ℝ} (hs : s = 1 ∨ s = -1) (hβ₂ : 0 < β₂)
    {b : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {σ : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ (n × ι)}
    {f : ℝ≥0 → Ω → WithLp 2 (EuclideanSpace ℝ n ×
      WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))) → EuclideanSpace ℝ n}
    {g : Ω → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA_mono : ∀ t ≤ T, ∀ ω : Ω, ∀ w w' : WithLp 2 (EuclideanSpace ℝ n ×
        WithLp 2 (EuclideanSpace ℝ n × EuclideanSpace ℝ (n × ι))),
      β₂ * ‖w - w'‖ ^ 2 ≤
        s * ⟪WithLp.toLp 2 (-f t ω w, WithLp.toLp 2 (b t ω w, σ t ω w)) -
          WithLp.toLp 2 (-f t ω w', WithLp.toLp 2 (b t ω w', σ t ω w')), w - w'⟫_ℝ)
    (hg_mono : ∀ ω : Ω, ∀ x x' : EuclideanSpace ℝ n,
      β₂ * ‖x - x'‖ ^ 2 ≤ -s * ⟪g ω x - g ω x', x - x'⟫_ℝ)
    {a₁ a₂ : Ω → EuclideanSpace ℝ n} (ha_eq : a₁ =ᵐ[P] a₂)
    {X₁ X₂ Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    {Z₁ Z₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (n × ι)}
    (hX₁ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₁ a₁
      (fun t ω ↦ if t ≤ T then
        b t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω))) else 0)
      (fun j t ω ↦ if t ≤ T then
        WithLp.toLp 2 fun i ↦
          (σ t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω)))).ofLp (i, j)
        else 0))
    (hY₁ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₁ (Y₁ 0)
      (fun t ω ↦ if t ≤ T then
        -f t ω (WithLp.toLp 2 (X₁ t ω, WithLp.toLp 2 (Y₁ t ω, Z₁ t ω))) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 fun i ↦ (Z₁ t ω).ofLp (i, j) else 0))
    (hYT₁ : Y₁ T =ᵐ[P] fun ω ↦ g ω (X₁ T ω))
    (hZ₁ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z₁ t ω).ofLp (i, j)))
    (hX₂ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a₂
      (fun t ω ↦ if t ≤ T then
        b t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω))) else 0)
      (fun j t ω ↦ if t ≤ T then
        WithLp.toLp 2 fun i ↦
          (σ t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω)))).ofLp (i, j)
        else 0))
    (hY₂ : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₂ (Y₂ 0)
      (fun t ω ↦ if t ≤ T then
        -f t ω (WithLp.toLp 2 (X₂ t ω, WithLp.toLp 2 (Y₂ t ω, Z₂ t ω))) else 0)
      (fun j t ω ↦ if t ≤ T then WithLp.toLp 2 fun i ↦ (Z₂ t ω).ofLp (i, j) else 0))
    (hYT₂ : Y₂ T =ᵐ[P] fun ω ↦ g ω (X₂ T ω))
    (hZ₂ : ∀ i : n, ∀ j : ι, BrownianIntegrable ℱ P (fun t ω ↦ (Z₂ t ω).ofLp (i, j))) :
    X₁ ≡ᵐ[P] X₂ ∧ Y₁ ≡ᵐ[P] Y₂ ∧
      Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have := hB.isProbabilityMeasure
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hbi0 : ∀ i : n, BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := fun _ ↦
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hbi0_mat : ∀ i : n, ∀ j : ι,
      BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := fun i _ ↦ hbi0 i
  have hX₁' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₁ a₁
      (fun t ω ↦ if t ≤ T then b t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) + 0 else 0)
      (fun j t ω ↦ if t ≤ T then
        colVec (σ t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) + 0) j else 0) := by
    simpa only [add_zero] using hX₁
  have hY₁' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₁ (Y₁ 0)
      (fun t ω ↦ if t ≤ T then -f t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) - 0 else 0)
      (fun j t ω ↦ if t ≤ T then colVec (Z₁ t ω) j else 0) := by
    simpa only [sub_zero] using hY₁
  have hX₂' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a₂
      (fun t ω ↦ if t ≤ T then b t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) + 0 else 0)
      (fun j t ω ↦ if t ≤ T then
        colVec (σ t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) + 0) j else 0) := by
    simpa only [add_zero] using hX₂
  have hY₂' : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) Y₂ (Y₂ 0)
      (fun t ω ↦ if t ≤ T then -f t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) - 0 else 0)
      (fun j t ω ↦ if t ≤ T then colVec (Z₂ t ω) j else 0) := by
    simpa only [sub_zero] using hY₂
  have hen := monotoneFBSDE_energy_sub_le hB hc hs hβ₂ hA_mono hg_mono ha_eq hbi0 hbi0
    hbi0_mat hbi0_mat hbi0 hbi0 MemLp.zero MemLp.zero
    hX₁' hY₁' (by simpa only [Pi.zero_apply, add_zero] using hYT₁) hZ₁
    hX₂' hY₂' (by simpa only [Pi.zero_apply, add_zero] using hYT₂) hZ₂
  simp only [Pi.zero_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, integral_zero, add_zero, mul_zero] at hen
  have hXT_nn : 0 ≤ ∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hw_nn : 0 ≤ ∫ p, (‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 + ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 +
      ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have hXT_zero : ∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂P = 0 := le_antisymm (by linarith) hXT_nn
  have hw_zero : ∫ p, (‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 + ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 +
      ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2) ∂μ = 0 := le_antisymm (by linarith) hw_nn
  have hXT_int : Integrable (fun ω ↦ ‖X₁ T ω - X₂ T ω‖ ^ 2) P := by
    have h := (hX₁.memLp T).sub (hX₂.memLp T)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hXT_ae : X₁ T =ᵐ[P] X₂ T := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hXT_int).mp hXT_zero]
      with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hw_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 + ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 +
        ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2) μ := by
    have hX_lp := (hX₁.memLp_timeMeasure hc T).sub (hX₂.memLp_timeMeasure hc T)
    have hY_lp := (hY₁.memLp_timeMeasure hc T).sub (hY₂.memLp_timeMeasure hc T)
    have hZ_lp := ((forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hZ₁ p.1 p.2).2 T).sub
      ((forall_brownianIntegrable_ofLp_iff.mp fun p : n × ι ↦ hZ₂ p.1 p.2).2 T)
    exact (((memLp_two_iff_integrable_sq_norm hX_lp.aestronglyMeasurable).mp hX_lp).add
      ((memLp_two_iff_integrable_sq_norm hY_lp.aestronglyMeasurable).mp hY_lp)).add
      ((memLp_two_iff_integrable_sq_norm hZ_lp.aestronglyMeasurable).mp hZ_lp)
  have hw_ae : ∀ᵐ p ∂μ, X₁ p.1 p.2 = X₂ p.1 p.2 ∧ Y₁ p.1 p.2 = Y₂ p.1 p.2 ∧
      Z₁ p.1 p.2 = Z₂ p.1 p.2 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hw_int).mp hw_zero]
      with p hp
    dsimp only [Pi.zero_apply] at hp
    have h1 : ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖X₁ p.1 p.2 - X₂ p.1 p.2‖,
        sq_nonneg ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖, sq_nonneg ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖]
    have h2 : ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖X₁ p.1 p.2 - X₂ p.1 p.2‖,
        sq_nonneg ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖, sq_nonneg ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖]
    have h3 : ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖X₁ p.1 p.2 - X₂ p.1 p.2‖,
        sq_nonneg ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖, sq_nonneg ‖Z₁ p.1 p.2 - Z₂ p.1 p.2‖]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h3))⟩
  have hX_congr : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a₁
      (fun t ω ↦ if t ≤ T then b t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) else 0)
      (fun j t ω ↦ if t ≤ T then
        colVec (σ t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω))) j else 0) := by
    have hcon : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₂ a₁
        (fun t ω ↦ if t ≤ T then b t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω)) else 0)
        (fun j t ω ↦ if t ≤ T then
          colVec (σ t ω (mkPhaseVec (X₂ t ω) (Y₂ t ω) (Z₂ t ω))) j else 0) :=
      hX₂.congr_init hX₁.stronglyMeasurable_init hX₁.memLp_init ha_eq
    exact hcon.congr_ite_drift_diff hc
      (fun i ↦ (hX₁ i).brownianIntegrable_drift) (fun j i ↦ (hX₁ i).brownianIntegrable_diff j)
      (hw_ae.mono fun p ⟨hx, hy, hz⟩ ↦ by dsimp only [Function.uncurry]; rw [hx, hy, hz])
      (fun j ↦ hw_ae.mono fun p ⟨hx, hy, hz⟩ ↦ by dsimp only [Function.uncurry]; rw [hx, hy, hz])
  have hX_indist : X₁ ≡ᵐ[P] X₂ := by
    refine (indist_iff_forall_ae_eq hX₁.ae_continuous hX₂.ae_continuous).mpr fun t ↦ ?_
    have hX₁m : IsVectorMultiItoProcess ℱ B P (fun j ↦ hB.coord_isFilteredPreBrownianReal j) X₁ a₁
        (fun t ω ↦ if t ≤ T then b t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω)) else 0)
        (fun j t ω ↦ if t ≤ T then
          colVec (σ t ω (mkPhaseVec (X₁ t ω) (Y₁ t ω) (Z₁ t ω))) j else 0) := hX₁
    have hsub := hX₁m.sub hc hX_congr
    have hz_coord (i : n) : (fun ω ↦ (X₁ t ω - X₂ t ω).ofLp i) =ᵐ[P] 0 := by
      have hito0 (j : ι) : (hB.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω' ↦
          ((fun j' t' ω'' ↦ if t' ≤ T then colVec (σ t' ω'' (mkPhaseVec (X₁ t' ω'')
            (Y₁ t' ω'') (Z₁ t' ω''))) j' else 0) j s ω' -
          (fun j' t' ω'' ↦ if t' ≤ T then colVec (σ t' ω'' (mkPhaseVec (X₁ t' ω'')
            (Y₁ t' ω'') (Z₁ t' ω''))) j' else 0) j s ω').ofLp i) t =ᵐ[P] 0 := by
        have hzero_fn : (fun s ω' ↦
            ((if s ≤ T then colVec (σ s ω' (mkPhaseVec (X₁ s ω') (Y₁ s ω') (Z₁ s ω'))) j else 0) -
              (if s ≤ T then colVec (σ s ω' (mkPhaseVec (X₁ s ω') (Y₁ s ω') (Z₁ s ω'))) j
                else 0)).ofLp i) = 0 := by
          ext s ω'; simp
        have h0 := ((hB.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist
          (hc j)).ae_eq_eval t
        filter_upwards [h0] with ω hω
        simpa only [Pi.sub_apply, hzero_fn, Pi.zero_apply] using hω
      filter_upwards [(hsub i).ae_eq t, ae_all_iff.mpr hito0] with ω hω hito
      simp only [Pi.sub_apply, sub_self, WithLp.ofLp_zero, Pi.zero_apply, integral_zero,
        add_zero, zero_add] at hω hito ⊢
      rw [hω, Finset.sum_eq_zero fun j _ ↦ hito j]
    filter_upwards [ae_all_iff.mpr hz_coord] with ω hω
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (funext fun i ↦ hω i))
  have hY_indist : Y₁ ≡ᵐ[P] Y₂ := by
    refine (indist_iff_forall_ae_eq hY₁.ae_continuous hY₂.ae_continuous).mpr fun t ↦ ?_
    have hYT_eq : Y₁ T =ᵐ[P] Y₂ T := by
      filter_upwards [hYT₁, hYT₂, hXT_ae] with ω h1 h2 hX
      rw [h1, h2, hX]
    rcases le_or_gt t T with ht | ht
    · have hce1 := linearBSDE_zero_condExp_ae_eq hB hc hY₁ hYT₁ ht
      have hce2 := linearBSDE_zero_condExp_ae_eq hB hc hY₂ hYT₂ ht
      have harg_ae :
          (fun ω ↦ g ω (X₁ T ω) + ∫ s in Set.Ioc t T,
            f s ω (mkPhaseVec (X₁ s ω) (Y₁ s ω) (Z₁ s ω)) ∂nnvolume) =ᵐ[P]
          fun ω ↦ g ω (X₂ T ω) + ∫ s in Set.Ioc t T,
            f s ω (mkPhaseVec (X₂ s ω) (Y₂ s ω) (Z₂ s ω)) ∂nnvolume := by
        filter_upwards [hXT_ae, ae_ae_prod_right hw_ae] with ω hX hω
        rw [hX]
        congr 1
        have hsub : nnvolume.restrict (Set.Ioc t T) ≤ timeMeasure T := by
          rw [timeMeasure_eq_nnvolume_restrict]
          exact Measure.restrict_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_mono hsub hω)] with s hs hmem
        obtain ⟨hx, hy, hz⟩ := hs hmem
        rw [hx, hy, hz]
      exact hce1.trans ((condExp_congr_ae (m := ℱ t) harg_ae).trans hce2.symm)
    · exact (isVectorMultiItoProcess_eq_ite_T_of_gt hc hY₁ ht).trans
        (hYT_eq.trans (isVectorMultiItoProcess_eq_ite_T_of_gt hc hY₂ ht).symm)
  exact ⟨hX_indist, hY_indist, hw_ae.mono fun _ ⟨_, _, hz⟩ ↦ hz⟩

end EnergyAndUniqueness

end ProbabilityTheory

end
