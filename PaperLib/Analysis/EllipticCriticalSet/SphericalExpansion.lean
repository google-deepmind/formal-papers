module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Solid-Ball Spherical Harmonic Expansions and Parseval Identities

This module develops spherical harmonic series expansions and solid-ball Parseval identities for
harmonic functions on closed balls $\overline{B_R(0)} \subseteq \mathbb{R}^d$ ($d \ge 2$).

## Main declarations

- `harmonic_solidBall_parseval`: exact power-series Parseval expansions on $B_r(0)$ ($0 < r < R$)
  for both the solid-ball oscillation $\int_{B_r(0)} (h(x) - h(0))^2 \, dx$ and the radial
  homogeneity error $\int_{B_r(0)} (\langle x, \nabla h(x) \rangle - N(h(x) - h(0)))^2 \, dx$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace MvPolynomial TauCeti
open TauCeti.Probability
open scoped ContDiff Gradient RealInnerProductSpace

private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x v : E} :
    ⟪v, ∇ f x⟫_ℝ = fderiv ℝ f x v := by
  rw [real_inner_comm, inner_gradient_left]


section SphericalHarmonicExpansion

private lemma finrank_harmonicSubmodule_le_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ k) ≤ (k + d) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hle_multi : Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ k) ≤ d.multichoose k := by
    cases k with
    | zero =>
      rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
    | succ k' =>
      cases k' with
      | zero =>
        rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
      | succ k'' =>
        rw [finrank_harmonicSubmodule_add_two, Fintype.card_fin]
        exact Nat.sub_le _ _
  have hmulti : d.multichoose k ≤ (k + d) ^ d := by
    rw [Nat.multichoose_eq]
    have hchoose : (d + k - 1).choose k = (d + k - 1).choose (d - 1) := by
      have hsub : d + k - 1 - k = d - 1 := by omega
      rw [← hsub]
      exact (Nat.choose_symm (by omega)).symm
    rw [hchoose]
    calc (d + k - 1).choose (d - 1)
        ≤ (d + k - 1) ^ (d - 1) := by
          rw [Nat.choose_eq_descFactorial_div_factorial]
          exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow _ _)
      _ ≤ (k + d) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (k + d) ^ d := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  exact hle_multi.trans hmulti

private lemma summable_pow_mul_geom {d : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun k : ℕ ↦ ((k + d : ℕ) : ℝ) ^ d * ρ ^ k) := by
  have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ d) * ρ ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hρ0])
  have h2 : Summable (fun k : ℕ ↦ ((2 * d : ℝ) ^ d) * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have h3 : Summable
      (fun k : ℕ ↦ (2 : ℝ) ^ d * ((k : ℝ) ^ d * ρ ^ k) + (2 * d : ℝ) ^ d * ρ ^ k) :=
    (h1.mul_left _).add h2
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h3
  have hpow : ((k + d : ℕ) : ℝ) ^ d ≤
      (2 : ℝ) ^ d * (k : ℝ) ^ d + (2 * (d : ℝ)) ^ d := by
    rcases le_total (k : ℝ) (d : ℝ) with h | h
    · have hle : ((k + d : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
      calc ((k + d : ℕ) : ℝ) ^ d ≤ (2 * (d : ℝ)) ^ d :=
            pow_le_pow_left₀ (by positivity) hle d
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have hle : ((k + d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
      calc ((k + d : ℕ) : ℝ) ^ d ≤ (2 * (k : ℝ)) ^ d :=
            pow_le_pow_left₀ (by positivity) hle d
        _ = (2 : ℝ) ^ d * (k : ℝ) ^ d := mul_pow _ _ _
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hρk : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
  nlinarith

private lemma norm_sq_sum_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] {b : ι → E} (hb : Orthonormal ℝ b) (c : ι → ℝ) :
    ‖∑ j, c j • b j‖ ^ 2 = ∑ j, c j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_inner, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hb.1 j, one_pow, mul_one, sq]
  · intro j' _ hne
    rw [real_inner_smul_left, real_inner_smul_right, hb.2 hne, mul_zero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sphericalHarmonicHilbertBasis_slice_orthonormal {d : ℕ} [Nonempty (Fin d)]
    (k : ℕ) :
    Orthonormal ℝ (fun j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) k)) ↦
      (⟨sphericalHarmonicHilbertBasis (σ := Fin d) ⟨k, j⟩,
        sphericalHarmonicHilbertBasis_mem ⟨k, j⟩⟩ :
        sphericalHarmonicLpSubmodule (Fin d) k)) := by
  have horth := (sphericalHarmonicHilbertBasis (σ := Fin d)).orthonormal
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
  · exact horth.1 ⟨k, j⟩
  · have hne' :
        (⟨k, j₁⟩ : Σ m,
          Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) m))) ≠
        ⟨k, j₂⟩ := fun h ↦ hne (by simpa using h)
    exact horth.2 hne'

private lemma tendsto_sum_sphericalHarmonic_proj {d : ℕ} [Nonempty (Fin d)]
    (gLp : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) :
    let ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
    let B := sphericalHarmonicHilbertBasis (σ := Fin d)
    let projLp (k : ℕ) : sphericalHarmonicLpSubmodule (Fin d) k :=
      ∑ j, ⟪(B ⟨k, j⟩ : Lp ℝ 2 ν), gLp⟫_ℝ •
        (⟨B ⟨k, j⟩, sphericalHarmonicHilbertBasis_mem ⟨k, j⟩⟩ :
          sphericalHarmonicLpSubmodule (Fin d) k)
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν)) atTop (𝓝 gLp) := by
  let ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let B := sphericalHarmonicHilbertBasis (σ := Fin d)
  let projLp (k : ℕ) : sphericalHarmonicLpSubmodule (Fin d) k :=
    ∑ j, ⟪(B ⟨k, j⟩ : Lp ℝ 2 ν), gLp⟫_ℝ •
      (⟨B ⟨k, j⟩, sphericalHarmonicHilbertBasis_mem ⟨k, j⟩⟩ :
        sphericalHarmonicLpSubmodule (Fin d) k)
  have hsum : HasSum (fun idx ↦ B.repr gLp idx • (B idx : Lp ℝ 2 ν)) gLp := B.hasSum_repr gLp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum ε hε)
  let N₀ : ℕ := (F.image Sigma.fst).sup id + 1
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let G : Finset (Σ k : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) k))) :=
    (Finset.range N).sigma (fun _ ↦ Finset.univ)
  have hFG : F ⊆ G := by
    intro idx hidx
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
    have hle : idx.1 ≤ (F.image Sigma.fst).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Sigma.fst hidx)
    omega
  have hG_eq : ∑ idx ∈ G, B.repr gLp idx • (B idx : Lp ℝ 2 ν) =
      ∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [projLp, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [B.repr_apply_apply gLp ⟨k, j⟩]
  rw [← hG_eq]
  exact hF G hFG

private lemma unitBall_spherical_proj {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hcont_u : ContinuousOn u (closedBall 0 1)) :
    let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
    let ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
    let g : C(S, ℝ) := ⟨fun y ↦ u y.val,
      hcont_u.comp_continuous continuous_subtypeVal fun y ↦ sphere_subset_closedBall y.property⟩
    let gLp : Lp ℝ 2 ν := ContinuousMap.toLp 2 ν ℝ g
    ∃ (P : ℕ → MvPolynomial (Fin d) ℝ)
      (Y : ∀ k, sphericalHarmonicSubmodule (Fin d) k)
      (projLp : ∀ k, sphericalHarmonicLpSubmodule (Fin d) k),
      (∀ k, P k ∈ harmonicSubmodule (Fin d) ℝ k) ∧
      (∀ k, sphereEval (P k) = (Y k : C(S, ℝ))) ∧
      (∀ k, sphericalHarmonicEquivLp k (Y k) = projLp k) ∧
      (∀ k, ‖(sphereEval (P k) : C(S, ℝ))‖ ≤ ((k + d : ℕ) : ℝ) ^ d * ‖gLp‖) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν)) atTop (𝓝 gLp) := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let g : C(S, ℝ) := ⟨fun y ↦ u y.val,
    hcont_u.comp_continuous continuous_subtypeVal fun y ↦ sphere_subset_closedBall y.property⟩
  let gLp : Lp ℝ 2 ν := ContinuousMap.toLp 2 ν ℝ g
  let B := sphericalHarmonicHilbertBasis (σ := Fin d)
  let projLp (k : ℕ) : sphericalHarmonicLpSubmodule (Fin d) k :=
    ∑ j, ⟪(B ⟨k, j⟩ : Lp ℝ 2 ν), gLp⟫_ℝ •
      (⟨B ⟨k, j⟩, sphericalHarmonicHilbertBasis_mem ⟨k, j⟩⟩ :
        sphericalHarmonicLpSubmodule (Fin d) k)
  let Y (k : ℕ) : sphericalHarmonicSubmodule (Fin d) k :=
    (sphericalHarmonicEquivLp k).symm (projLp k)
  have hP_ex : ∀ k, ∃ p ∈ harmonicSubmodule (Fin d) ℝ k,
      sphereEval p = (Y k : C(S, ℝ)) := fun k ↦
    mem_sphericalHarmonicSubmodule_iff.mp (Y k).property
  choose P hP_mem hP_eval using hP_ex
  have hproj_norm : ∀ k, ‖(projLp k : Lp ℝ 2 ν)‖ ≤ ‖gLp‖ := fun k ↦ by
    have hnorm_sq : ‖projLp k‖ ^ 2 = ∑ j, ⟪(B ⟨k, j⟩ : Lp ℝ 2 ν), gLp⟫_ℝ ^ 2 :=
      norm_sq_sum_orthonormal (sphericalHarmonicHilbertBasis_slice_orthonormal k) _
    have hparseval := B.hasSum_inner_mul_inner gLp gLp
    have hsum_le : ∑ j, ⟪(B ⟨k, j⟩ : Lp ℝ 2 ν), gLp⟫_ℝ ^ 2 ≤ ‖gLp‖ ^ 2 := by
      let emb : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) k)) ↪
          Σ m, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule (Fin d) m)) :=
        ⟨fun j ↦ ⟨k, j⟩, fun _ _ h ↦ by simpa using h⟩
      have hfin : (Finset.univ.map emb).sum
          (fun idx ↦ ⟪gLp, B idx⟫_ℝ * ⟪B idx, gLp⟫_ℝ) ≤ ⟪gLp, gLp⟫_ℝ := by
        rw [← hparseval.tsum_eq]
        exact hparseval.summable.sum_le_tsum (Finset.univ.map emb)
          (fun idx _ ↦ by rw [real_inner_comm gLp]; exact mul_self_nonneg _)
      rw [Finset.sum_map, real_inner_self_eq_norm_sq] at hfin
      refine le_trans (le_of_eq ?_) hfin
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ =
        ⟪gLp, (B ⟨k, j⟩ : Lp ℝ 2 ν)⟫_ℝ * ⟪(B ⟨k, j⟩ : Lp ℝ 2 ν), gLp⟫_ℝ
      rw [real_inner_comm gLp, sq]
    rw [Submodule.norm_coe]
    nlinarith [norm_nonneg (projLp k), norm_nonneg gLp]
  have hY_bound : ∀ k, ‖(sphereEval (P k) : C(S, ℝ))‖ ≤
      ((k + d : ℕ) : ℝ) ^ d * ‖gLp‖ := fun k ↦ by
    rw [hP_eval k]
    have hnik := norm_le_sqrt_finrank_mul_norm_toLp k (Y k)
    have htoLp : ‖ContinuousMap.toLp 2 ν ℝ (Y k : C(S, ℝ))‖ =
        ‖(projLp k : Lp ℝ 2 ν)‖ := by
      rw [← coe_sphericalHarmonicEquivLp_apply, LinearEquiv.apply_symm_apply]
    rw [htoLp] at hnik
    have hfr : Real.sqrt (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ k)) ≤
        ((k + d : ℕ) : ℝ) ^ d := by
      have h1 : (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ k) : ℝ) ≤
          (((k + d : ℕ) : ℝ) ^ d) ^ 2 := by
        have hnat : Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ k) ≤ (k + d) ^ d :=
          finrank_harmonicSubmodule_le_pow hd1 k
        have hge1 : (1 : ℝ) ≤ ((k + d : ℕ) : ℝ) ^ d := by
          have : (1 : ℕ) ≤ (k + d) ^ d := Nat.one_le_pow _ _ (by omega)
          exact_mod_cast this
        calc (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ k) : ℝ)
            ≤ ((k + d : ℕ) : ℝ) ^ d := by exact_mod_cast hnat
          _ ≤ (((k + d : ℕ) : ℝ) ^ d) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    exact hnik.trans (mul_le_mul hfr (hproj_norm k) (norm_nonneg _) (by positivity))
  exact ⟨P, Y, projLp, hP_mem, hP_eval, fun k ↦ LinearEquiv.apply_symm_apply _ _,
    hY_bound, tendsto_sum_sphericalHarmonic_proj gLp⟩

private lemma unitBall_spherical_pointwise_hasSum {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HarmonicOnNhd u (closedBall 0 1))
    {P : ℕ → MvPolynomial (Fin d) ℝ}
    {Y : ∀ k, sphericalHarmonicSubmodule (Fin d) k}
    {projLp : ∀ k, sphericalHarmonicLpSubmodule (Fin d) k}
    (hP_mem : ∀ k, P k ∈ harmonicSubmodule (Fin d) ℝ k)
    (hP_eval : ∀ k, sphereEval (P k) = (Y k : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)))
    (hY_Lp : ∀ k, sphericalHarmonicEquivLp k (Y k) = projLp k)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hY_bound : ∀ k,
      ‖(sphereEval (P k) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))‖ ≤
      ((k + d : ℕ) : ℝ) ^ d * Cg)
    (hL2_tendsto : Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (projLp k : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))))) atTop
      (𝓝 (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ℝ
        ⟨fun y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ u y.val,
          hu.continuousOn.comp_continuous continuous_subtypeVal
            fun y ↦ sphere_subset_closedBall y.property⟩)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    HasSum (fun k : ℕ ↦ eval (fun i ↦ x i) (P k)) (u x) := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let ν := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hcont_u : ContinuousOn u (closedBall 0 1) := hu.continuousOn
  let g : C(S, ℝ) := ⟨fun y ↦ u y.val,
    hcont_u.comp_continuous continuous_subtypeVal fun y ↦ sphere_subset_closedBall y.property⟩
  let gLp : Lp ℝ 2 ν := ContinuousMap.toLp 2 ν ℝ g
  have hux : u x = ballPoissonIntegral (fun y : S ↦ u y.val) x :=
    eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hcont_u
      (hu.mono ball_subset_closedBall) hx
  have hQN : ∀ N, ∑ k ∈ Finset.range N, eval (fun i ↦ x i) (P k) =
      ballPoissonIntegral (fun y : S ↦ ∑ k ∈ Finset.range N, sphereEval (P k) y) x := by
    intro N
    let q : MvPolynomial (Fin d) ℝ := ∑ k ∈ Finset.range N, P k
    have hq_harm : HarmonicOnNhd (fun z : EuclideanSpace ℝ (Fin d) ↦ eval (fun i ↦ z i) q)
        (ball 0 1) := by
      have hlap : MvPolynomial.laplacian q = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun k _ ↦ (mem_harmonicSubmodule_iff.mp (hP_mem k)).2
      exact ((MvPolynomial.harmonicOnNhd_eval_euclidean_iff q).mpr hlap).mono (subset_univ _)
    have hq_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦ eval (fun i ↦ z i) q)
        (closedBall 0 1) :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap q).continuousOn.mono
          (subset_univ _)
    have hrep := eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hq_cont hq_harm hx
    dsimp only at hrep
    have heval_sum : ∀ z : EuclideanSpace ℝ (Fin d),
        eval (fun i ↦ z i) q =
          ∑ k ∈ Finset.range N, eval (fun i ↦ z i) (P k) := fun z ↦ by
      simp [q]
    rw [← heval_sum x, hrep, ballPoissonIntegral_def, ballPoissonIntegral_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [heval_sum, sphereEval_apply]
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hQN, hux]
    have hK_cont : Continuous fun y : S ↦ ballPoissonKernel d x y :=
      continuous_ballPoissonKernel_on_sphere x
    obtain ⟨CK, hCK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_cont.continuousOn
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd1⟩
    have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd1⟩
    have hCK0 : 0 ≤ CK := le_trans (norm_nonneg _) (hCK ⟨e₀, he₀⟩ (mem_univ _))
    have hSvol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ := by
      rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
      have := volume_real_unitBall_pos d
      positivity
    have hnorm_diff : ∀ N,
        |ballPoissonIntegral (fun y : S ↦ ∑ k ∈ Finset.range N, sphereEval (P k) y) x -
          ballPoissonIntegral (fun y : S ↦ u y.val) x| ≤
        CK * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
          ‖(∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν)) - gLp‖ := by
      intro N
      let fN : C(S, ℝ) := ∑ k ∈ Finset.range N, (Y k : C(S, ℝ))
      have hfN_eval : ∀ y : S, fN y = ∑ k ∈ Finset.range N, sphereEval (P k) y := fun y ↦ by
        simp [fN, hP_eval]
      have hfN_Lp : ContinuousMap.toLp 2 ν ℝ (fN - g) =
          (∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν)) - gLp := by
        rw [map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← coe_sphericalHarmonicEquivLp_apply, hY_Lp k]
      have hdiff_int :
          ballPoissonIntegral (fun y : S ↦ ∑ k ∈ Finset.range N, sphereEval (P k) y) x -
            ballPoissonIntegral (fun y : S ↦ u y.val) x =
          ∫ y : S, ballPoissonKernel d x y * (fN y - g y) ∂volume.toSphere := by
        simp_rw [ballPoissonIntegral_def, ← hfN_eval]
        have hi1 := integrable_ballPoissonKernel_mul (x := x)
          (fN.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        have hi2 := integrable_ballPoissonKernel_mul (x := x)
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        change (∫ y : S, ballPoissonKernel d x y * fN y ∂volume.toSphere) -
          (∫ y : S, ballPoissonKernel d x y * g y ∂volume.toSphere) = _
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        ring
      rw [hdiff_int]
      have h1 : |∫ y : S, ballPoissonKernel d x y * (fN y - g y) ∂volume.toSphere| ≤
          ∫ y : S, CK * |fN y - g y| ∂volume.toSphere := by
        refine abs_integral_le_integral_abs.trans ?_
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (((fN - g).continuous.abs.integrable_of_hasCompactSupport
            (.of_compactSpace _)).const_mul CK)
          (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hCK y (mem_univ y)) (abs_nonneg _)
      have h2 : ∫ y : S, |fN y - g y| ∂volume.toSphere =
          (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
            ∫ y : S, |fN y - g y| ∂ν := by
        have hν_eq : ν = ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ)⁻¹ •
            (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
          uniformSphereMeasure_def (EuclideanSpace ℝ (Fin d))
        rw [hν_eq, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          ← Measure.real_def, mul_inv_cancel_left₀ hSvol.ne']
      have h3 : ∫ y : S, |fN y - g y| ∂ν ≤ ‖ContinuousMap.toLp 2 ν ℝ (fN - g)‖ := by
        let oneC : C(S, ℝ) := ContinuousMap.const S (1 : ℝ)
        let absC : C(S, ℝ) := ⟨fun y ↦ |fN y - g y|, (fN - g).continuous.abs⟩
        have hcs := abs_real_inner_le_norm
          (ContinuousMap.toLp 2 ν ℝ oneC) (ContinuousMap.toLp 2 ν ℝ absC)
        have hinner : ⟪ContinuousMap.toLp 2 ν ℝ oneC, ContinuousMap.toLp 2 ν ℝ absC⟫_ℝ =
            ∫ y : S, |fN y - g y| ∂ν := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) oneC,
            ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) absC] with y h1y h2y
          rw [h1y, h2y, RCLike.inner_apply, starRingEnd_apply, star_trivial]
          simp [oneC, absC]
        have hone_norm : ‖ContinuousMap.toLp 2 ν ℝ oneC‖ = 1 := by
          have hsq : ‖ContinuousMap.toLp 2 ν ℝ oneC‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hae : (fun y : S ↦ ⟪(ContinuousMap.toLp 2 ν ℝ oneC) y,
                (ContinuousMap.toLp 2 ν ℝ oneC) y⟫_ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
              filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) oneC]
                with y hy
              rw [hy, RCLike.inner_apply, starRingEnd_apply, star_trivial]
              simp [oneC]
            rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]
          nlinarith [norm_nonneg (ContinuousMap.toLp 2 ν ℝ oneC)]
        have habs_norm : ‖ContinuousMap.toLp 2 ν ℝ absC‖ =
            ‖ContinuousMap.toLp 2 ν ℝ (fN - g)‖ := by
          have hsq : ‖ContinuousMap.toLp 2 ν ℝ absC‖ ^ 2 =
              ‖ContinuousMap.toLp 2 ν ℝ (fN - g)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
              L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) absC,
              ContinuousMap.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) (fN - g)] with y h1y h2y
            rw [h1y, h2y, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply,
              starRingEnd_apply, star_trivial, star_trivial, ← sq, ← sq]
            exact sq_abs (fN y - g y)
          nlinarith [norm_nonneg (ContinuousMap.toLp 2 ν ℝ absC),
            norm_nonneg (ContinuousMap.toLp 2 ν ℝ (fN - g))]
        rw [hinner, hone_norm, habs_norm, one_mul,
          abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hcs
        exact hcs
      rw [integral_const_mul, h2] at h1
      rw [← hfN_Lp]
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hCK0 hSvol.le)]
    have hzero : Tendsto (fun N ↦ CK *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
        ‖(∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν)) - gLp‖) atTop (𝓝 0) := by
      have hL2' : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν))
          atTop (𝓝 gLp) :=
        hL2_tendsto
      have hsub : Tendsto
          (fun N ↦ ‖(∑ k ∈ Finset.range N, (projLp k : Lp ℝ 2 ν)) - gLp‖)
          atTop (𝓝 0) := by
        simpa using (hL2'.sub_const gLp).norm
      simpa using hsub.const_mul _
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hzero) ε hε] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    rw [Real.dist_eq]
    exact (hnorm_diff N).trans_lt hN
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_pow_mul_geom (d := d) (norm_nonneg x) hx1).mul_right Cg)
    rcases eq_or_ne x 0 with rfl | hx0
    · have hzero_fun : (fun i : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) i) = fun _ ↦ 0 := rfl
      rw [hzero_fun]
      cases k with
      | zero =>
        let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd1⟩
        have he₀ : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_sphere_zero_iff_norm]
          exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, hd1⟩
        have h0 : eval (fun _ ↦ (0 : ℝ)) (P 0) = sphereEval (P 0) ⟨e₀, he₀⟩ := by
          have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem 0)).1
          have := hhom.eval_smul 0 (fun i ↦ e₀ i)
          simpa [sphereEval_apply] using this
        rw [h0]
        calc ‖sphereEval (P 0) _‖ ≤ ‖(sphereEval (P 0) : C(S, ℝ))‖ :=
              ContinuousMap.norm_coe_le_norm _ _
          _ ≤ ((0 + d : ℕ) : ℝ) ^ d * Cg := hY_bound 0
          _ = _ := by simp
      | succ k' =>
        have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem (k' + 1))).1
        have h0 : eval (fun _ ↦ (0 : ℝ)) (P (k' + 1)) = 0 := by
          have := hhom.eval_smul 0 (fun _ ↦ (0 : ℝ))
          simpa [zero_pow (Nat.succ_ne_zero k')] using this
        rw [h0, norm_zero]
        positivity
    · have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem k)).1
      have heval := hhom.eval_algebraMap_eq_norm_pow_smul_sphereEval hx0
      simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at heval
      rw [heval, norm_mul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k)]
      calc ‖x‖ ^ k * ‖sphereEval (P k) _‖
          ≤ ‖x‖ ^ k * ‖(sphereEval (P k) : C(S, ℝ))‖ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _)
              (pow_nonneg (norm_nonneg x) k)
        _ ≤ ‖x‖ ^ k * (((k + d : ℕ) : ℝ) ^ d * Cg) :=
            mul_le_mul_of_nonneg_left (hY_bound k) (pow_nonneg (norm_nonneg x) k)
        _ = ((k + d : ℕ) : ℝ) ^ d * ‖x‖ ^ k * Cg := by ring

private lemma unitBall_spherical_radial_hasSum {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HarmonicOnNhd u (closedBall 0 1))
    {P : ℕ → MvPolynomial (Fin d) ℝ}
    (hP_mem : ∀ k, P k ∈ harmonicSubmodule (Fin d) ℝ k)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hY_bound : ∀ k,
      ‖(sphereEval (P k) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))‖ ≤
      ((k + d : ℕ) : ℝ) ^ d * Cg)
    (hpointwise : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      HasSum (fun k : ℕ ↦ eval (fun i ↦ x i) (P k)) (u x))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * eval (fun i ↦ x i) (P k)) ⟪x, ∇ u x⟫_ℝ := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [inner_zero_left]
    refine (hasSum_zero (α := ℝ)).congr_fun fun k ↦ ?_
    cases k with
    | zero => simp
    | succ k' =>
      have hzero_fun : (fun i : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) i) = fun _ ↦ 0 := rfl
      have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem (k' + 1))).1
      have h0 : eval (fun _ ↦ (0 : ℝ)) (P (k' + 1)) = 0 := by
        have := hhom.eval_smul 0 (fun _ ↦ (0 : ℝ))
        simpa [zero_pow (Nat.succ_ne_zero k')] using this
      rw [hzero_fun, h0, mul_zero]
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    let θ : S := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
    let ρ : ℝ := (‖x‖ + 1) / 2
    have hρ_gt : ‖x‖ < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := lt_trans (norm_pos_iff.mpr hx0) hρ_gt
    let f : ℕ → ℝ → ℝ := fun k t ↦ t ^ k * sphereEval (P k) θ
    let f' : ℕ → ℝ → ℝ := fun k t ↦ (k : ℝ) * t ^ (k - 1) * sphereEval (P k) θ
    have hf_eq : ∀ t ∈ Ioo (-ρ) ρ,
        HasSum (fun k ↦ f k t) (u (t • (θ : EuclideanSpace ℝ (Fin d)))) := by
      intro t ht
      have ht_ball : t • (θ : EuclideanSpace ℝ (Fin d)) ∈
          ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
        exact (abs_lt.mpr ht).trans hρ_lt
      refine (hpointwise _ ht_ball).congr_fun fun k ↦ ?_
      have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem k)).1
      symm
      change eval (t • fun i ↦ (θ : EuclideanSpace ℝ (Fin d)) i) (P k) = f k t
      rw [hhom.eval_smul]
      simp only [f, sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have hderiv_term : ∀ k t, HasDerivAt (f k) (f' k t) t := fun k t ↦ by
      cases k with
      | zero => simp [f, f', hasDerivAt_const]
      | succ k' =>
        simpa [f, f'] using (hasDerivAt_pow (k' + 1) t).mul_const (sphereEval (P (k' + 1)) θ)
    let bound : ℕ → ℝ := fun k ↦ ((k + d : ℕ) : ℝ) ^ d * ρ ^ k * Cg
    have hbound_sum : Summable (fun k : ℕ ↦ (k : ℝ) * ρ⁻¹ * bound k) := by
      have hgeom : Summable (fun k : ℕ ↦ ((k + d : ℕ) : ℝ) ^ (d + 1) * ρ ^ k) := by
        have := summable_pow_mul_geom (d := d + 1) hρ_pos.le hρ_lt
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) this
        gcongr; omega
      refine Summable.of_nonneg_of_le
        (fun k : ℕ ↦ by dsimp only [bound]; positivity) (fun k ↦ ?_)
        ((hgeom.mul_right Cg).mul_left ρ⁻¹)
      have hkle : (k : ℝ) ≤ ((k + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k d
      have hpow : (k : ℝ) * ((k + d : ℕ) : ℝ) ^ d ≤ ((k + d : ℕ) : ℝ) ^ (d + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (Nat.cast_nonneg (k + d) : (0 : ℝ) ≤ (k + d : ℕ)) d]
      dsimp only [bound]
      have hnonneg : 0 ≤ ρ⁻¹ * (ρ ^ k * Cg) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hpow hnonneg]
    have hderiv_bound : ∀ k t, |t| ≤ ρ → ‖f' k t‖ ≤
        (k : ℝ) * ρ⁻¹ * bound k := fun k t ht_le ↦ by
      cases k with
      | zero => simp [f']
      | succ k' =>
        rw [Real.norm_eq_abs]
        dsimp only [f']
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, Nat.add_sub_cancel]
        have h1 : |t| ^ k' ≤ ρ ^ k' := pow_le_pow_left₀ (abs_nonneg t) ht_le k'
        have h2 : |sphereEval (P (k' + 1)) θ| ≤ ((k' + 1 + d : ℕ) : ℝ) ^ d * Cg :=
          (ContinuousMap.norm_coe_le_norm _ _).trans (hY_bound (k' + 1))
        have h3 : ρ⁻¹ * ρ ^ (k' + 1) = ρ ^ k' := by
          rw [pow_succ, mul_comm (ρ ^ k') ρ, ← mul_assoc,
            inv_mul_cancel₀ hρ_pos.ne', one_mul]
        dsimp only [bound]
        calc ((k' + 1 : ℕ) : ℝ) * |t| ^ k' * |sphereEval (P (k' + 1)) θ|
            ≤ ((k' + 1 : ℕ) : ℝ) * ρ ^ k' * (((k' + 1 + d : ℕ) : ℝ) ^ d * Cg) := by
              gcongr
          _ = ((k' + 1 : ℕ) : ℝ) * ρ⁻¹ *
              (((k' + 1 + d : ℕ) : ℝ) ^ d * ρ ^ (k' + 1) * Cg) := by
              rw [← h3]; ring
    have hderiv_sum : HasDerivAt (fun t ↦ ∑' k, f k t) (∑' k, f' k ‖x‖) ‖x‖ :=
      hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
        (u := fun k : ℕ ↦ (k : ℝ) * ρ⁻¹ * bound k) (t := Ioo (-ρ) ρ) (y₀ := 0)
        hbound_sum isOpen_Ioo isPreconnected_Ioo (fun k t _ ↦ hderiv_term k t)
        (fun k t ht ↦ hderiv_bound k t (abs_lt.mpr ht).le)
        ⟨neg_lt_zero.mpr hρ_pos, hρ_pos⟩
        (hf_eq 0 ⟨neg_lt_zero.mpr hρ_pos, hρ_pos⟩).summable
        ⟨by linarith [norm_nonneg x], hρ_gt⟩
    have hcongr_nhds : (fun t ↦ ∑' k, f k t) =ᶠ[𝓝 ‖x‖]
        (fun t ↦ u (t • (θ : EuclideanSpace ℝ (Fin d)))) := by
      have hx_mem : ‖x‖ ∈ Ioo (-ρ) ρ := ⟨by linarith [norm_nonneg x], hρ_gt⟩
      filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with t ht
      exact (hf_eq t ht).tsum_eq
    have hx_eq : ‖x‖ • (θ : EuclideanSpace ℝ (Fin d)) = x := by
      simp [θ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hderiv_u : HasDerivAt (fun t ↦ u (t • (θ : EuclideanSpace ℝ (Fin d))))
        ⟪(θ : EuclideanSpace ℝ (Fin d)), ∇ u x⟫_ℝ ‖x‖ := by
      have hdu : DifferentiableAt ℝ u x :=
        ((hu x (ball_subset_closedBall hx)).1.of_le (by norm_num)).differentiableAt one_ne_zero
      have hdu' : HasFDerivAt u (fderiv ℝ u x)
          (‖x‖ • (θ : EuclideanSpace ℝ (Fin d))) := by
        rw [hx_eq]; exact hdu.hasFDerivAt
      have hsmul : HasDerivAt (fun t : ℝ ↦ t • (θ : EuclideanSpace ℝ (Fin d)))
          (θ : EuclideanSpace ℝ (Fin d)) ‖x‖ := by
        simpa using (hasDerivAt_id ‖x‖).smul_const (θ : EuclideanSpace ℝ (Fin d))
      have hcomp : HasDerivAt (fun t : ℝ ↦ u (t • (θ : EuclideanSpace ℝ (Fin d))))
          (fderiv ℝ u x (θ : EuclideanSpace ℝ (Fin d))) ‖x‖ :=
        hdu'.comp_hasDerivAt ‖x‖ hsmul
      rwa [← inner_gradient_eq_fderiv] at hcomp
    have hEq := (hderiv_sum.congr_of_eventuallyEq hcongr_nhds.symm).unique hderiv_u
    have hsum_f' : Summable (fun k ↦ f' k ‖x‖) :=
      Summable.of_norm_bounded (g := fun k : ℕ ↦ (k : ℝ) * ρ⁻¹ * bound k)
        hbound_sum fun k ↦
        hderiv_bound k ‖x‖ (by rw [abs_of_nonneg (norm_nonneg x)]; exact hρ_gt.le)
    have hmul := hsum_f'.hasSum.mul_left ‖x‖
    rw [hEq, ← real_inner_smul_left, hx_eq] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp [f']
    | succ k' =>
      have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem (k' + 1))).1
      have heval := hhom.eval_algebraMap_eq_norm_pow_smul_sphereEval hx0
      simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at heval
      rw [heval]
      dsimp only [f', θ]
      rw [Nat.add_sub_cancel, pow_succ]
      ring

private lemma harmonic_unitBall_spherical_series {d : ℕ} (hd : 2 ≤ d)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : HarmonicOnNhd u (closedBall 0 1)) :
    ∃ (P : ℕ → MvPolynomial (Fin d) ℝ) (a : ℕ → ℝ),
      (∀ k, P k ∈ harmonicSubmodule (Fin d) ℝ k) ∧
      (∀ k, a k = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (sphereEval (P k) θ) ^ 2 ∂volume.toSphere) ∧
      (∀ k, 0 ≤ a k) ∧
      (∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ k,
        ‖(sphereEval (P k) : C(_, ℝ))‖ ≤ ((k + d : ℕ) : ℝ) ^ d * Cg) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        HasSum (fun k : ℕ ↦ eval (fun i ↦ x i) (P k)) (u x)) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        HasSum (fun k : ℕ ↦ (k : ℝ) * eval (fun i ↦ x i) (P k)) ⟪x, ∇ u x⟫_ℝ) := by
  obtain ⟨P, Y, projLp, hP_mem, hP_eval, hY_Lp, hY_bound, hL2_tendsto⟩ :=
    unitBall_spherical_proj hd hu.continuousOn
  let a : ℕ → ℝ := fun k ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    (sphereEval (P k) θ) ^ 2 ∂volume.toSphere
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      HasSum (fun k : ℕ ↦ eval (fun i ↦ x i) (P k)) (u x) := fun _ hx ↦
    unitBall_spherical_pointwise_hasSum hd hu hP_mem hP_eval hY_Lp (norm_nonneg _)
      hY_bound hL2_tendsto hx
  have hrad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      HasSum (fun k : ℕ ↦ (k : ℝ) * eval (fun i ↦ x i) (P k))
        ⟪x, ∇ u x⟫_ℝ := fun _ hx ↦
    unitBall_spherical_radial_hasSum hu hP_mem (norm_nonneg _) hY_bound hpt hx
  exact ⟨P, a, hP_mem, fun _ ↦ rfl, fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _,
    ⟨_, norm_nonneg _, hY_bound⟩, hpt, hrad⟩

private lemma unitBall_parseval_general {d : ℕ} (hd : 2 ≤ d)
    {P : ℕ → MvPolynomial (Fin d) ℝ} {a₀ : ℕ → ℝ} {Cg : ℝ}
    (hP_mem : ∀ k, P k ∈ harmonicSubmodule (Fin d) ℝ k)
    (ha₀_eq : ∀ k, a₀ k = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (sphereEval (P k) θ) ^ 2 ∂volume.toSphere)
    (ha₀_nonneg : ∀ k, 0 ≤ a₀ k) (hCg0 : 0 ≤ Cg)
    (hY_bound : ∀ k,
      ‖(sphereEval (P k) : C(sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))‖ ≤
      ((k + d : ℕ) : ℝ) ^ d * Cg)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {c : ℕ → ℝ}
    (hc : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k, |c k| ≤ C₀ * (k + 1 : ℝ)) :
    Summable (fun k : ℕ ↦ c (k + 1) ^ 2 *
      (a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) * t ^ (2 * (k + 1) + d))) ∧
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) t,
        (∑' k : ℕ, c (k + 1) * eval (fun i ↦ x i) (P (k + 1))) ^ 2 =
      ∑' k : ℕ, c (k + 1) ^ 2 *
        (a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) * t ^ (2 * (k + 1) + d)) := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  obtain ⟨C₀, hC₀0, hc_bound⟩ := hc
  let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hcoeff_sum : ∀ s : ℝ, 0 ≤ s → s ≤ t →
      Summable (fun k : ℕ ↦
        |c (k + 1)| * s ^ (k + 1) * ‖(sphereEval (P (k + 1)) : C(S, ℝ))‖) := by
    intro s hs0 hst
    have hgeom := summable_pow_mul_geom (d := d + 1) ht0.le ht1
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((hgeom.mul_left C₀).mul_right Cg)
    have h1 : |c (k + 1)| ≤ C₀ * ((k + 1 + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hc_bound (k + 1)
    have h2 : s ^ (k + 1) ≤ t ^ k := by
      calc s ^ (k + 1) ≤ t ^ (k + 1) := pow_le_pow_left₀ hs0 hst _
        _ = t ^ k * t := pow_succ t k
        _ ≤ t ^ k * 1 := mul_le_mul_of_nonneg_left ht1.le (pow_nonneg ht0.le k)
        _ = t ^ k := mul_one _
    have h3 : ‖(sphereEval (P (k + 1)) : C(S, ℝ))‖ ≤ ((k + 1 + d : ℕ) : ℝ) ^ d * Cg :=
      hY_bound (k + 1)
    have hkd : ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + d : ℕ) : ℝ) ^ d ≤
        ((k + (d + 1) : ℕ) : ℝ) ^ (d + 1) := by
      rw [show k + 1 + d = k + (d + 1) by omega, pow_succ']
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : k + 1 + 1 ≤ k + (d + 1))) (by positivity)
    calc |c (k + 1)| * s ^ (k + 1) * ‖(sphereEval (P (k + 1)) : C(S, ℝ))‖
        ≤ (C₀ * ((k + 1 + 1 : ℕ) : ℝ)) * t ^ k *
            (((k + 1 + d : ℕ) : ℝ) ^ d * Cg) := by gcongr
      _ = C₀ * (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 + d : ℕ) : ℝ) ^ d) * t ^ k * Cg := by ring
      _ ≤ C₀ * (((k + (d + 1) : ℕ) : ℝ) ^ (d + 1) * t ^ k) * Cg := by
          have : 0 ≤ C₀ * (t ^ k * Cg) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hkd this]
  have hsphere : ∀ s ∈ Ioo (0 : ℝ) t,
      ∫ θ : S, (∑' k : ℕ, c (k + 1) *
          eval (fun i ↦ (s • (θ : EuclideanSpace ℝ (Fin d))) i) (P (k + 1))) ^ 2
          ∂volume.toSphere =
        ∑' k : ℕ, c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hst : s ≤ t := hs.2.le
    have hterm_eq : ∀ k (θ : S),
        c (k + 1) * eval (fun i ↦ (s • (θ : EuclideanSpace ℝ (Fin d))) i) (P (k + 1)) =
          c (k + 1) * s ^ (k + 1) * sphereEval (P (k + 1)) θ := fun k θ ↦ by
      have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem (k + 1))).1
      change c (k + 1) * eval (s • fun i ↦ (θ : EuclideanSpace ℝ (Fin d)) i) (P (k + 1)) = _
      rw [hhom.eval_smul]
      simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]
    simp_rw [hterm_eq]
    let μS := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    let fn : ℕ → C(S, ℝ) := fun k ↦ (c (k + 1) * s ^ (k + 1)) • sphereEval (P (k + 1))
    have hsum_fn : Summable (fun k ↦ ‖fn k‖) := by
      refine (hcoeff_sum s hs0.le hst).congr fun k ↦ ?_
      simp only [fn, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hs0.le _)]
    let F : C(S, ℝ) := ∑' k, fn k
    have hF_apply : ∀ θ : S,
        F θ = ∑' k, c (k + 1) * s ^ (k + 1) * sphereEval (P (k + 1)) θ := by
      intro θ
      have hhas := (ContinuousMap.evalCLM ℝ θ).hasSum (Summable.of_norm hsum_fn).hasSum
      exact hhas.tsum_eq.symm
    have hFLp_hasSum : HasSum (fun k ↦ ContinuousMap.toLp 2 μS ℝ (fn k))
        (ContinuousMap.toLp 2 μS ℝ F) :=
      (ContinuousMap.toLp 2 μS ℝ).hasSum (Summable.of_norm hsum_fn).hasSum
    have horth : Pairwise fun j k ↦
        ⟪ContinuousMap.toLp 2 μS ℝ (fn j), ContinuousMap.toLp 2 μS ℝ (fn k)⟫_ℝ = 0 := by
      intro j k hjk
      rw [L2.inner_def]
      have hae : (fun θ : S ↦ ⟪(ContinuousMap.toLp 2 μS ℝ (fn j)) θ,
          (ContinuousMap.toLp 2 μS ℝ (fn k)) θ⟫_ℝ) =ᵐ[μS]
          fun θ : S ↦ (c (k + 1) * s ^ (k + 1)) * (c (j + 1) * s ^ (j + 1)) *
            (sphereEval (P (j + 1)) θ * sphereEval (P (k + 1)) θ) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μS) (𝕜 := ℝ) (fn j),
          ContinuousMap.coeFn_toLp (p := 2) (μ := μS) (𝕜 := ℝ) (fn k)] with θ hj hk
        rw [hj, hk]
        simp only [fn, smul_apply, smul_eq_mul, RCLike.inner_apply,
          starRingEnd_apply, star_trivial]
        ring
      rw [integral_congr_ae hae, integral_const_mul,
        integral_sphereEval_mul_toSphere_eq_zero_of_ne (hP_mem (j + 1)) (hP_mem (k + 1))
          (by omega), mul_zero]
    have hsq_sum : HasSum (fun k ↦ ‖ContinuousMap.toLp 2 μS ℝ (fn k)‖ ^ 2)
        (‖ContinuousMap.toLp 2 μS ℝ F‖ ^ 2) := by
      have hnorm_tend := (hFLp_hasSum.tendsto_sum_nat.norm).pow 2
      have hpyth : ∀ N, ‖∑ k ∈ Finset.range N, ContinuousMap.toLp 2 μS ℝ (fn k)‖ ^ 2 =
          ∑ k ∈ Finset.range N, ‖ContinuousMap.toLp 2 μS ℝ (fn k)‖ ^ 2 := by
        intro N
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [inner_sum, Finset.sum_eq_single j]
        · rw [real_inner_self_eq_norm_sq]
        · intro k _ hkj; exact horth hkj.symm
        · intro h; exact absurd hj h
      simp_rw [hpyth] at hnorm_tend
      exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).mpr hnorm_tend
    have hF_int : ∫ θ : S, (F θ) ^ 2 ∂μS = ‖ContinuousMap.toLp 2 μS ℝ F‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μS) (𝕜 := ℝ) F] with θ hθ
      rw [hθ, RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
    have hterm_int : ∀ k, ‖ContinuousMap.toLp 2 μS ℝ (fn k)‖ ^ 2 =
        c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1) := by
      intro k
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun θ : S ↦ ⟪(ContinuousMap.toLp 2 μS ℝ (fn k)) θ,
          (ContinuousMap.toLp 2 μS ℝ (fn k)) θ⟫_ℝ) =ᵐ[μS]
          fun θ : S ↦ c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * (sphereEval (P (k + 1)) θ) ^ 2 := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μS) (𝕜 := ℝ) (fn k)]
          with θ hθ
        rw [hθ]
        simp only [fn, smul_apply, smul_eq_mul, RCLike.inner_apply,
          starRingEnd_apply, star_trivial]
        rw [pow_mul]
        ring
      rw [integral_congr_ae hae, integral_const_mul, ← ha₀_eq]
    have hlhs : ∫ θ : S,
        (∑' k : ℕ, c (k + 1) * s ^ (k + 1) * sphereEval (P (k + 1)) θ) ^ 2 ∂μS =
        ‖ContinuousMap.toLp 2 μS ℝ F‖ ^ 2 := by
      simpa only [← hF_apply] using hF_int
    rw [hlhs, ← hsq_sum.tsum_eq]
    exact tsum_congr hterm_int
  have hterm_rad : ∀ k, ∫ s in Ioo (0 : ℝ) t,
      s ^ (d - 1) * (c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1)) =
      c (k + 1) ^ 2 * (a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) * t ^ (2 * (k + 1) + d)) := by
    intro k
    have hexp : ∀ s : ℝ, s ^ (d - 1) * (c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1)) =
        (c (k + 1) ^ 2 * a₀ (k + 1)) * s ^ (2 * (k + 1) + (d - 1)) := fun s ↦ by
      rw [pow_add]; ring
    simp_rw [hexp, integral_const_mul]
    have hint_pow : ∫ s in (0 : ℝ)..t, s ^ (2 * (k + 1) + (d - 1)) =
        t ^ (2 * (k + 1) + d) / (2 * (k + 1 : ℝ) + d) := by
      rw [integral_pow]
      have he1 : 2 * (k + 1) + (d - 1) + 1 = 2 * (k + 1) + d := by omega
      rw [he1, zero_pow (by omega), sub_zero]
      congr 1
      have he2 : ((2 * (k + 1) + (d - 1) : ℕ) : ℝ) + 1 = 2 * (k + 1 : ℝ) + d := by
        have := congrArg (fun n : ℕ ↦ (n : ℝ)) he1
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this ⊢
        linarith
      exact he2
    rw [intervalIntegral.integral_of_le ht0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      at hint_pow
    rw [hint_pow]; ring
  have ha₀_le : ∀ k,
      a₀ k ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
      (((k + d : ℕ) : ℝ) ^ d * Cg) ^ 2 := by
    intro k
    rw [ha₀_eq k]
    calc ∫ θ : S, (sphereEval (P k) θ) ^ 2 ∂volume.toSphere
        ≤ ∫ _ : S, (((k + d : ℕ) : ℝ) ^ d * Cg) ^ 2 ∂volume.toSphere := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun θ ↦ ?_)
          have h1 := (ContinuousMap.norm_coe_le_norm (sphereEval (P k)) θ).trans (hY_bound k)
          rw [Real.norm_eq_abs] at h1
          have := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at this
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hsum_final : Summable (fun k : ℕ ↦
      c (k + 1) ^ 2 * (a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) * t ^ (2 * (k + 1) + d))) := by
    have hgeom := summable_pow_mul_geom (d := 2 * (d + 1)) (pow_nonneg ht0.le 2)
      (by nlinarith : t ^ 2 < 1)
    let M₀ : ℝ := C₀ ^ 2 *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
      Cg ^ 2 * t ^ d
    refine Summable.of_nonneg_of_le
      (fun k ↦ by have := ha₀_nonneg (k + 1); positivity) (fun k ↦ ?_) (hgeom.mul_left M₀)
    have h1 : c (k + 1) ^ 2 ≤ (C₀ * ((k + 1 + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Nat.cast_add, Nat.cast_one] using hc_bound (k + 1)) 2
    have h2 : a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) ≤ a₀ (k + 1) :=
      div_le_self (ha₀_nonneg _) (by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith [Nat.cast_nonneg (α := ℝ) k])
    have h3 : t ^ (2 * (k + 1) + d) ≤ (t ^ 2) ^ k * t ^ d := by
      rw [pow_add, pow_mul, pow_succ]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have : (t ^ 2) ^ k * t ^ 2 ≤ (t ^ 2) ^ k * 1 :=
        mul_le_mul_of_nonneg_left ht2 (by positivity)
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h4 : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 + d : ℕ) : ℝ) ^ d) ^ 2 ≤
        ((k + 2 * (d + 1) : ℕ) : ℝ) ^ (2 * (d + 1)) := by
      have ha : ((k + 1 + 1 : ℕ) : ℝ) ≤ ((k + 2 * (d + 1) : ℕ) : ℝ) := by norm_cast; omega
      have hb : ((k + 1 + d : ℕ) : ℝ) ≤ ((k + 2 * (d + 1) : ℕ) : ℝ) := by norm_cast; omega
      have hpa := pow_le_pow_left₀ (by positivity) ha 2
      have hpb := pow_le_pow_left₀ (by positivity) hb (2 * d)
      calc ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 + d : ℕ) : ℝ) ^ d) ^ 2
          = ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 + d : ℕ) : ℝ) ^ (2 * d) := by
            rw [← pow_mul, mul_comm d 2]
        _ ≤ ((k + 2 * (d + 1) : ℕ) : ℝ) ^ 2 * ((k + 2 * (d + 1) : ℕ) : ℝ) ^ (2 * d) := by
            gcongr
        _ = ((k + 2 * (d + 1) : ℕ) : ℝ) ^ (2 * (d + 1)) := by rw [← pow_add]; congr 1; omega
    have ha_k := ha₀_le (k + 1)
    have ha_nonneg_k := ha₀_nonneg (k + 1)
    calc c (k + 1) ^ 2 * (a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) * t ^ (2 * (k + 1) + d))
        ≤ (C₀ * ((k + 1 + 1 : ℕ) : ℝ)) ^ 2 *
            (a₀ (k + 1) * ((t ^ 2) ^ k * t ^ d)) := by gcongr
      _ ≤ (C₀ * ((k + 1 + 1 : ℕ) : ℝ)) ^ 2 *
          (((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ *
            (((k + 1 + d : ℕ) : ℝ) ^ d * Cg) ^ 2) * ((t ^ 2) ^ k * t ^ d)) := by gcongr
      _ = M₀ * (((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
            (((k + 1 + d : ℕ) : ℝ) ^ d) ^ 2) * (t ^ 2) ^ k := by
          dsimp only [M₀]; ring
      _ ≤ M₀ * (((k + 2 * (d + 1) : ℕ) : ℝ) ^ (2 * (d + 1)) * (t ^ 2) ^ k) := by
          have hM0 : 0 ≤ M₀ * (t ^ 2) ^ k := by
            dsimp only [M₀]
            have : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ :=
              ENNReal.toReal_nonneg
            positivity
          nlinarith [mul_le_mul_of_nonneg_right h4 hM0]
  have hcont_ball : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∑' k : ℕ, c (k + 1) * eval (fun i ↦ x i) (P (k + 1))) ^ 2) (closedBall 0 t) := by
    refine ContinuousOn.pow ?_ 2
    refine continuousOn_tsum
      (u := fun k ↦ |c (k + 1)| * t ^ (k + 1) * ‖(sphereEval (P (k + 1)) : C(S, ℝ))‖)
      (fun k ↦ ?_) (hcoeff_sum t ht0.le le_rfl) (fun k x hx ↦ ?_)
    · exact continuousOn_const.mul ((AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap (P (k + 1))).continuousOn.mono
          (subset_univ _))
    · rw [Real.norm_eq_abs, abs_mul]
      rcases eq_or_ne x 0 with rfl | hx0
      · have hzero_fun :
            (fun i : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) i) = fun _ ↦ 0 := rfl
        rw [hzero_fun]
        have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem (k + 1))).1
        have h0 : eval (fun _ ↦ (0 : ℝ)) (P (k + 1)) = 0 := by
          have := hhom.eval_smul 0 (fun _ ↦ (0 : ℝ))
          simpa [zero_pow (Nat.succ_ne_zero k)] using this
        rw [h0, abs_zero, mul_zero]; positivity
      · have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem (k + 1))).1
        have heval := hhom.eval_algebraMap_eq_norm_pow_smul_sphereEval hx0
        simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at heval
        rw [heval, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) _)]
        have hxt : ‖x‖ ≤ t := mem_closedBall_zero_iff.mp hx
        have hpow : ‖x‖ ^ (k + 1) ≤ t ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg x) hxt _
        have hsp := ContinuousMap.norm_coe_le_norm (sphereEval (P (k + 1)))
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
        rw [Real.norm_eq_abs] at hsp
        calc |c (k + 1)| * (‖x‖ ^ (k + 1) * |sphereEval (P (k + 1)) _|)
            ≤ |c (k + 1)| * (t ^ (k + 1) * ‖(sphereEval (P (k + 1)) : C(S, ℝ))‖) := by
              gcongr
          _ = _ := by ring
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∑' k : ℕ, c (k + 1) * eval (fun i ↦ x i) (P (k + 1))) ^ 2) (ball 0 t) volume :=
    (hcont_ball.integrableOn_compact (isCompact_closedBall 0 t)).mono_set ball_subset_closedBall
  refine ⟨hsum_final, ?_⟩
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hcongr : EqOn (fun s ↦ s ^ (d - 1) • ∫ θ : S,
      (∑' k : ℕ, c (k + 1) * eval (fun i ↦ (s • (θ : EuclideanSpace ℝ (Fin d))) i)
        (P (k + 1))) ^ 2 ∂volume.toSphere)
      (fun s ↦ ∑' k : ℕ, s ^ (d - 1) * (c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1)))
      (Ioo 0 t) := by
    intro s hs
    dsimp only
    rw [smul_eq_mul, hsphere s hs, tsum_mul_left]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioo (0 : ℝ) t))
    (F := fun (k : ℕ) (s : ℝ) ↦
      s ^ (d - 1) * (c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1)))
    (fun k ↦ ((by fun_prop : Continuous fun s : ℝ ↦
      s ^ (d - 1) * (c (k + 1) ^ 2 * s ^ (2 * (k + 1)) * a₀ (k + 1)))
      |>.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (by
      refine hsum_final.congr fun k ↦ ?_
      rw [← hterm_rad k]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hs.1.le
      have ha0 : 0 ≤ a₀ (k + 1) := ha₀_nonneg (k + 1)
      exact (Real.norm_of_nonneg (by positivity)).symm)
  rw [← htsum_int]
  exact tsum_congr hterm_rad

/-- **Solid-ball spherical harmonic Parseval identities** for any harmonic function $h$ on
$\overline{B_R(0)} \subseteq \mathbb{R}^d$ ($d \ge 2$, $R > 0$): there exists a nonnegative sequence
$(a_k)_{k \ge 1}$ such that for every $0 < r < R$ and every $N \in \mathbb{R}$, both the solid-ball
oscillation $\int_{B_r(0)} (h(x) - h(0))^2 \, dx$ and the radial homogeneity error
$\int_{B_r(0)} (\langle x, \nabla h(x) \rangle - N (h(x) - h(0)))^2 \, dx$ are given by exact
convergent power series in $r$. -/
theorem harmonic_solidBall_parseval {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hR : 0 < R)
    (hh : HarmonicOnNhd h (closedBall 0 R)) :
    ∃ a : ℕ → ℝ,
      (∀ k, 0 ≤ a k) ∧
      (∀ r, 0 < r → r < R →
        Summable (fun k : ℕ ↦ a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d)) ∧
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, (h x - h 0) ^ 2 =
          ∑' k : ℕ, a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d)) ∧
      (∀ r, 0 < r → r < R → ∀ N : ℝ,
        Summable (fun k : ℕ ↦ ((k + 1 : ℝ) - N) ^ 2 *
          (a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d))) ∧
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r,
            (⟪x, ∇ h x⟫_ℝ - N * (h x - h 0)) ^ 2 =
          ∑' k : ℕ, ((k + 1 : ℝ) - N) ^ 2 *
            (a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d))) := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ h (R • z)
  have hu : HarmonicOnNhd u (closedBall 0 1) := by
    have hpre : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =
        (fun z ↦ (0 : EuclideanSpace ℝ (Fin d)) + R • z) ⁻¹' closedBall 0 R := by
      ext z
      simp only [mem_closedBall, dist_zero_right, zero_add, mem_preimage, norm_smul,
        Real.norm_of_nonneg hR.le]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have := (harmonicOnNhd_comp_const_add_smul_iff (0 : EuclideanSpace ℝ (Fin d)) hR.ne'
      (f := h) (s := closedBall 0 R)).mpr hh
    simpa only [hpre, zero_add] using this
  obtain ⟨P, a₀, hP_mem, ha₀_eq, ha₀_nonneg, ⟨Cg, hCg0, hY_bound⟩, hpt, hrad⟩ :=
    harmonic_unitBall_spherical_series hd hu
  let a : ℕ → ℝ := fun k ↦ a₀ k * (R⁻¹) ^ (2 * k)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ mul_nonneg (ha₀_nonneg k) (by positivity)
  have hP0_eq : ∀ x : EuclideanSpace ℝ (Fin d), eval (fun i ↦ x i) (P 0) = u 0 := by
    have h0 := hpt 0 (mem_ball_self zero_lt_one)
    have hsum0 : ∑' k, eval (fun _ ↦ (0 : ℝ)) (P k) = eval (fun _ ↦ (0 : ℝ)) (P 0) := by
      refine tsum_eq_single 0 fun k hk ↦ ?_
      have hhom := (mem_harmonicSubmodule_iff.mp (hP_mem k)).1
      have := hhom.eval_smul 0 (fun _ ↦ (0 : ℝ))
      simpa [zero_pow hk] using this
    have hu0 : eval (fun _ ↦ (0 : ℝ)) (P 0) = u 0 := hsum0.symm.trans h0.tsum_eq
    intro x
    have hhom0 := (mem_harmonicSubmodule_iff.mp (hP_mem 0)).1
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hhom0
    rw [← hu0, hhom0, eval_C, eval_C]
  have hu_sub_series : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      u z - u 0 = ∑' k : ℕ, eval (fun i ↦ z i) (P (k + 1)) := by
    intro z hz
    have h1 := (hpt z hz).tsum_eq
    rw [← h1, (hpt z hz).summable.tsum_eq_zero_add, hP0_eq z]
    simp
  have hu_rad_series : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1, ∀ N : ℝ,
      ⟪z, ∇ u z⟫_ℝ - N * (u z - u 0) =
        ∑' k : ℕ, ((k + 1 : ℝ) - N) * eval (fun i ↦ z i) (P (k + 1)) := by
    intro z hz N
    have h1 := hrad z hz
    have h2 : HasSum (fun k : ℕ ↦ eval (fun i ↦ z i) (P (k + 1))) (u z - u 0) := by
      have h' := (hasSum_nat_add_iff' 1).mpr (hpt z hz)
      simpa [hP0_eq z] using h'
    have h1' : HasSum (fun k : ℕ ↦ (k + 1 : ℝ) * eval (fun i ↦ z i) (P (k + 1)))
        ⟪z, ∇ u z⟫_ℝ := by
      have h' := (hasSum_nat_add_iff' 1).mpr h1
      simpa [Nat.cast_add, Nat.cast_one] using h'
    have hsub := h1'.sub (h2.mul_left N)
    rw [← hsub.tsum_eq]
    exact tsum_congr fun k ↦ by ring
  have hchange_ball : ∀ (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), 0 < r →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin d)) r, f x =
        R ^ d * ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) (r / R), f (R • z) := by
    intro r f hr
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun x ↦ (ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator f x) R (hR := hR.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
    have hscale : ∫ z, (ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator f (R • z) =
        ∫ z, (ball (0 : EuclideanSpace ℝ (Fin d)) (r / R)).indicator
            (fun w ↦ f (R • w)) z := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hiff : R • z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r ↔ z ∈ ball 0 (r / R) := by
        simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le, lt_div_iff₀' hR]
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (r / R)
      · dsimp only; rw [indicator_of_mem (hiff.mpr hz), indicator_of_mem hz]
      · dsimp only; rw [indicator_of_notMem (mt hiff.mp hz), indicator_of_notMem hz]
    rw [hscale] at hsmul
    have hRpow : R ^ d ≠ 0 := pow_ne_zero d hR.ne'
    have := congrArg (R ^ d * ·) hsmul
    simpa [← mul_assoc, mul_inv_cancel₀ hRpow] using this.symm
  have hterm_scale : ∀ (r : ℝ) (k : ℕ),
      R ^ d * (a₀ (k + 1) / (2 * (k + 1 : ℝ) + d) * (r / R) ^ (2 * (k + 1) + d)) =
        a (k + 1) / (2 * (k + 1 : ℝ) + d) * r ^ (2 * (k + 1) + d) := by
    intro r k
    dsimp only [a]
    rw [div_pow, pow_add, pow_add, inv_pow]
    field_simp [hR.ne']
  have hgrad_u : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪z, ∇ u z⟫_ℝ = ⟪R • z, ∇ h (R • z)⟫_ℝ := by
    intro z hz
    have hRz : R • z ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hR.le).trans_eq (mul_one R)
    have hdh : DifferentiableAt ℝ h (R • z) :=
      ((hh (R • z) hRz).1.of_le (by norm_num)).differentiableAt one_ne_zero
    have hdu : HasFDerivAt u
        ((fderiv ℝ h (R • z)).comp (R • ContinuousLinearMap.id ℝ _)) z :=
      hdh.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R)
    rw [inner_gradient_eq_fderiv, inner_gradient_eq_fderiv, hdu.fderiv]
    simp [map_smul, smul_eq_mul]
  refine ⟨a, ha_nonneg, ?_, ?_⟩
  · intro r hr hrR
    have ht0 : 0 < r / R := div_pos hr hR
    have ht1 : r / R < 1 := (div_lt_one hR).mpr hrR
    obtain ⟨hsum, heq⟩ :=
      unitBall_parseval_general hd hP_mem ha₀_eq ha₀_nonneg hCg0 hY_bound
      ht0 ht1 ⟨1, zero_le_one, fun k ↦ by
        rw [abs_one, one_mul]; exact_mod_cast Nat.le_add_left 1 k⟩
    simp only [one_pow, one_mul] at hsum heq
    refine ⟨(hsum.mul_left (R ^ d)).congr (fun k ↦ hterm_scale r k), ?_⟩
    rw [hchange_ball r (fun x ↦ (h x - h 0) ^ 2) hr]
    have hball_eq : ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) (r / R),
        (h (R • z) - h 0) ^ 2 =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) (r / R),
          (∑' k : ℕ, eval (fun i ↦ z i) (P (k + 1))) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      have hz1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := ball_subset_ball ht1.le hz
      have hu0 : u 0 = h 0 := by simp [u]
      rw [← hu_sub_series z hz1, hu0]
    rw [hball_eq, heq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ hterm_scale r k
  · intro r hr hrR N
    have ht0 : 0 < r / R := div_pos hr hR
    have ht1 : r / R < 1 := (div_lt_one hR).mpr hrR
    obtain ⟨hsum, heq⟩ :=
      unitBall_parseval_general hd hP_mem ha₀_eq ha₀_nonneg hCg0 hY_bound
      ht0 ht1 (c := fun k ↦ (k : ℝ) - N)
      ⟨1 + |N|, by positivity, fun k ↦ by
        calc |(k : ℝ) - N| ≤ |(k : ℝ)| + |N| := abs_sub _ _
          _ = (k : ℝ) + |N| := by rw [abs_of_nonneg (Nat.cast_nonneg k)]
          _ ≤ (1 + |N|) * ((k : ℝ) + 1) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg N]⟩
    simp only [Nat.cast_add, Nat.cast_one] at hsum heq
    refine ⟨(hsum.mul_left (R ^ d)).congr (fun k ↦ by rw [← hterm_scale r k]; ring), ?_⟩
    rw [hchange_ball r (fun x ↦ (⟪x, ∇ h x⟫_ℝ - N * (h x - h 0)) ^ 2) hr]
    have hball_eq : ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) (r / R),
        (⟪R • z, ∇ h (R • z)⟫_ℝ - N * (h (R • z) - h 0)) ^ 2 =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) (r / R),
          (∑' k : ℕ, ((k + 1 : ℝ) - N) * eval (fun i ↦ z i) (P (k + 1))) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      have hz1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := ball_subset_ball ht1.le hz
      have hu0 : u 0 = h 0 := by simp [u]
      rw [← hgrad_u z hz1, ← hu0, ← hu_rad_series z hz1 N]
    rw [hball_eq, heq, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [← hterm_scale r k]; ring

end SphericalHarmonicExpansion
