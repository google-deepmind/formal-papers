module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Metric Covering Bounds and Quantitative `C¹` Flow Estimates on Compact Riemannian Manifolds

This file establishes metric entropy growth bounds and uniform quantitative estimates for flows of
`C¹` vector fields on compact boundaryless smooth Riemannian manifolds.

## Main declarations

* `Dynamics.exists_compact_manifold_covering_bound`: polynomial upper bound `C * r ^ (-d)` on the
  cardinality of an `r`-net of a compact `d`-dimensional Riemannian manifold for `r ∈ (0, 1]`.
* `Dynamics.exists_compact_manifold_packing_bound`: matching polynomial upper bound on `r`-separated
  subsets of a compact `d`-dimensional Riemannian manifold.
* `Dynamics.dist_le_mul_of_norm_mfderiv_le`: a global `C¹` self-map of a Riemannian manifold whose
  differential is bounded in operator norm by `C > 0` is `C`-Lipschitz for the Riemannian distance.
* `Dynamics.dist_le_mul_norm_riemannianLog_sub` and
  `Dynamics.norm_riemannianLog_sub_le_mul_dist`: quantitative bi-Lipschitz comparison between the
  Riemannian distance and normal coordinates on a small normal ball.
* `Dynamics.exists_norm_mfderiv_globalFlow_le`: exponential growth bound
  `‖d(ϕ_t)_x v‖ ≤ exp (L * |t|) * ‖v‖` for the differential of the global flow `ϕ` of a `C¹`
  vector field on a compact Riemannian manifold.
* `Dynamics.exists_flow_lipschitz_and_speed_bound`: uniform exponential Lipschitz bound for `ϕ_t`
  and two-sided exponential speed comparison
  `exp (-L * |t|) * ‖X x‖ ≤ ‖X (ϕ_t x)‖ ≤ exp (L * |t|) * ‖X x‖`.
* `Dynamics.exists_vectorField_norm_lipschitz`: global Lipschitz continuity of `x ↦ ‖X x‖` on a
  compact Riemannian manifold.
* `Dynamics.exists_vectorField_norm_ratio_radius`: uniform proportional radius `c > 0` within which
  `‖X y‖` stays within a factor of `2` of `‖X x‖` around any regular point `x`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 6.
* S. Gan and L. Wen, *Nonsingular star flows satisfy Axiom A and the no-cycle condition*,
  Invent. Math. 164 (2006), 279–315.
* X. Wen and L. Wen, *A rescaled expansiveness for flows*, Trans. Amer. Math. Soc. 371 (2019),
  3179–3207, Section 2.
* Meijie Zhao, Xiao Wen, *Topological and Metric Pressure for Singular Flows*, arXiv:2510.27216
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Dynamics

/-! ### Auxiliary Euclidean and `C¹` lemmas -/

/-- A one-dimensional grid of `2 * N` points covering `[-A, A]` at tolerance `ε > 0`. -/
private lemma exists_grid_Icc {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ A / ε + 1 ∧
      ∃ g : Fin (2 * N) → ℝ, (∀ k, g k ∈ Icc (-A) A) ∧
        ∀ t ∈ Icc (-A) A, ∃ k : Fin (2 * N), |t - g k| < ε := by
  let N : ℕ := Nat.floor (A / ε) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hNgt : A / ε < (N : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (A / ε)
  have hNle : (N : ℝ) ≤ A / ε + 1 := by
    have hfl : (Nat.floor (A / ε) : ℝ) ≤ A / ε := Nat.floor_le (div_nonneg hA.le hε.le)
    simp only [N, Nat.cast_add, Nat.cast_one]
    linarith
  let step : ℝ := A / (N : ℝ)
  have hstep_pos : 0 < step := div_pos hA hNpos
  have hstep_lt : step < ε := by
    rw [div_lt_iff₀ hNpos]
    have h1 := (div_lt_iff₀ hε).mp hNgt
    linarith
  let g : Fin (2 * N) → ℝ := fun k ↦ -A + ((k : ℝ) + 1 / 2) * step
  refine ⟨N, hN1, hNle, g, ?_, ?_⟩
  · intro k
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk1 : (k : ℝ) + 1 ≤ (2 * N : ℝ) := by
      have : (k : ℕ) + 1 ≤ 2 * N := k.isLt
      exact_mod_cast this
    constructor
    · dsimp only [g]
      nlinarith
    · dsimp only [g]
      have h2N : (2 * N : ℝ) * step = 2 * A := by
        dsimp only [step]
        field_simp [hNpos.ne']
      nlinarith
  · intro t ht
    have hq0 : 0 ≤ (t + A) / step := div_nonneg (by linarith [ht.1]) hstep_pos.le
    have hqle : (t + A) / step ≤ (2 * N : ℝ) := by
      rw [div_le_iff₀ hstep_pos]
      have h2N : (2 * N : ℝ) * step = 2 * A := by
        dsimp only [step]
        field_simp [hNpos.ne']
      linarith [ht.2]
    let j : ℕ := min (2 * N - 1) (Nat.floor ((t + A) / step))
    have hjlt : j < 2 * N := by
      have h2Npos : 0 < 2 * N := by omega
      exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt h2Npos Nat.zero_lt_one)
    refine ⟨⟨j, hjlt⟩, ?_⟩
    have hdiff : |t - g ⟨j, hjlt⟩| ≤ step / 2 := by
      dsimp only [g]
      have h1 : (j : ℝ) ≤ (t + A) / step := by
        rcases le_total (2 * N - 1) (Nat.floor ((t + A) / step)) with hle | hle
        · have hj_eq : j = 2 * N - 1 := min_eq_left hle
          rw [hj_eq]
          have hcast : ((2 * N - 1 : ℕ) : ℝ) ≤ (Nat.floor ((t + A) / step) : ℝ) := by
            exact_mod_cast hle
          exact hcast.trans (Nat.floor_le hq0)
        · have hj_eq : j = Nat.floor ((t + A) / step) := min_eq_right hle
          rw [hj_eq]
          exact Nat.floor_le hq0
      have h2 : (t + A) / step ≤ (j : ℝ) + 1 := by
        rcases le_total (2 * N - 1) (Nat.floor ((t + A) / step)) with hle | hle
        · have hj_eq : j = 2 * N - 1 := min_eq_left hle
          rw [hj_eq]
          have h2Nge : 1 ≤ 2 * N := by omega
          have hcast : ((2 * N - 1 : ℕ) : ℝ) + 1 = (2 * N : ℝ) := by
            rw [Nat.cast_sub h2Nge, Nat.cast_one]
            push_cast
            ring
          rw [hcast]
          exact hqle
        · have hj_eq : j = Nat.floor ((t + A) / step) := min_eq_right hle
          rw [hj_eq]
          exact (Nat.lt_floor_add_one _).le
      have h1' : (j : ℝ) * step ≤ t + A := (le_div_iff₀ hstep_pos).mp h1
      have h2' : t + A ≤ ((j : ℝ) + 1) * step := (div_le_iff₀ hstep_pos).mp h2
      rw [abs_le]
      constructor <;> linarith
    linarith

/-- A `C¹` map between real normed spaces is Lipschitz on any compact convex subset of its open
domain of `C¹`-regularity. -/
private lemma exists_lipschitz_on_of_contDiffOn {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : F₁ → F₂} {U K : Set F₁} (hU : IsOpen U) (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hKU : K ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hcont : ContinuousOn (fderiv ℝ f) K :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hcont
  let C : ℝ := max C₀ 0
  refine ⟨C, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.contDiffAt (hU.mem_nhds (hKU hz))).differentiableAt one_ne_zero
  have hbound : ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ C := fun z hz ↦ (hC₀ z hz).trans (le_max_left _ _)
  exact hKconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx

/-! ### Covering and packing growth on compact Riemannian manifolds -/

section CoveringAndPacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

include I

omit [CompactSpace M] in
/-- Local polynomial covering bound on a normal neighbourhood of a point `p : M`. -/
private lemma exists_local_normal_covering_bound (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) 1,
      ∃ S : Finset M, (S.card : ℝ) ≤ C * r ^ (-(Module.finrank ℝ E : ℝ)) ∧
        ∀ x ∈ U, ∃ y ∈ S, dist x y < r := by
  classical
  obtain ⟨ρ, hρ, hnorm, hlip⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball_lipschitzOnWith_riemannianExp
      (I := I) (M := M) p (c := 2) (by norm_num)
  let d : ℕ := Module.finrank ℝ (TangentSpace I p)
  have hd : d = Module.finrank ℝ E := rfl
  let e : (Fin d → ℝ) ≃L[ℝ] TangentSpace I p :=
    (Module.finBasis ℝ (TangentSpace I p)).equivFun.symm.toContinuousLinearEquiv
  let M₁ : ℝ := max ‖e.toContinuousLinearMap‖ 1
  let M₂ : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hM₂ : 1 ≤ M₂ := le_max_right _ _
  have hM₁pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁
  have hM₂pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one hM₂
  let r_p : ℝ := ρ / (2 * M₁ * M₂)
  have hrp_pos : 0 < r_p := by positivity
  have hrp_le : r_p ≤ ρ := by
    dsimp only [r_p]
    have hdenom : 1 ≤ 2 * M₁ * M₂ := by nlinarith
    exact div_le_self hρ.le hdenom
  have hnorm_sub : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r_p) :=
    hnorm.ball (Metric.ball_subset_ball hrp_le) hrp_pos
  let A : ℝ := M₂ * r_p
  have hApos : 0 < A := mul_pos hM₂pos hrp_pos
  have hM₁A : M₁ * A = ρ / 2 := by
    dsimp only [A, r_p]
    field_simp [hM₁pos.ne', hM₂pos.ne']
  let C : ℝ := (2 * (2 * M₁ * A + 1)) ^ d
  have hCpos : 0 < C := by positivity
  refine ⟨TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r_p,
    hnorm_sub.isOpen_image, hnorm_sub.self_mem_image, C, hCpos, ?_⟩
  intro r hr
  have hrpos : 0 < r := hr.1
  have hrle : r ≤ 1 := hr.2
  let ε : ℝ := r / (2 * M₁)
  have hεpos : 0 < ε := by positivity
  obtain ⟨N, -, hNle, g, hg_mem, hg_cov⟩ := exists_grid_Icc hApos hεpos
  let pts : Finset (TangentSpace I p) :=
    Finset.univ.image (fun f : Fin d → Fin (2 * N) ↦ e (fun i ↦ g (f i)))
  let S : Finset M := pts.image (TauCeti.Manifold.riemannianExp I M p)
  refine ⟨S, ?_, ?_⟩
  · have hScard : S.card ≤ (2 * N) ^ d := by
      calc S.card ≤ pts.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin d → Fin (2 * N))).card := Finset.card_image_le
        _ = (2 * N) ^ d := by simp [Fintype.card_pi]
    have h2Nle : (2 * N : ℝ) ≤ (2 * (2 * M₁ * A + 1)) * r⁻¹ := by
      have hAε : A / ε = 2 * M₁ * A / r := by
        dsimp only [ε]
        field_simp [hM₁pos.ne', hrpos.ne']
      have hNle' : (N : ℝ) ≤ (2 * M₁ * A + 1) / r := by
        rw [hAε] at hNle
        have h1r : (1 : ℝ) ≤ 1 / r := (one_le_div hrpos).mpr hrle
        linarith [show (2 * M₁ * A + 1) / r = 2 * M₁ * A / r + 1 / r by ring]
      have h2N' : (2 * N : ℝ) ≤ 2 * ((2 * M₁ * A + 1) / r) := by linarith
      calc (2 * N : ℝ) ≤ 2 * ((2 * M₁ * A + 1) / r) := h2N'
        _ = (2 * (2 * M₁ * A + 1)) * r⁻¹ := by ring
    calc (S.card : ℝ) ≤ (2 * N : ℝ) ^ d := by exact_mod_cast hScard
      _ ≤ ((2 * (2 * M₁ * A + 1)) * r⁻¹) ^ d := by
          exact pow_le_pow_left₀ (by positivity) h2Nle d
      _ = C * (r⁻¹) ^ d := by rw [mul_pow]
      _ = C * r ^ (-(Module.finrank ℝ E : ℝ)) := by
          rw [← hd, Real.rpow_neg hrpos.le, Real.rpow_natCast, inv_pow]
  · rintro x ⟨v, hv, rfl⟩
    have hv_norm : ‖v‖ < r_p := mem_ball_zero_iff.mp hv
    have hev_lt : ‖e.symm v‖ < A := by
      have hle : ‖e.symm v‖ ≤ M₂ * ‖v‖ :=
        (e.symm.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      exact lt_of_le_of_lt hle (mul_lt_mul_of_pos_left hv_norm hM₂pos)
    have hcoord : ∀ i : Fin d, e.symm v i ∈ Icc (-A) A := fun i ↦ by
      have hi : |e.symm v i| ≤ ‖e.symm v‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (e.symm v) i
      exact abs_le.mp (hi.trans hev_lt.le)
    choose f hf using fun i : Fin d ↦ hg_cov (e.symm v i) (hcoord i)
    let y : Fin d → ℝ := fun i ↦ g (f i)
    have hy_norm : ‖y‖ ≤ A := by
      rw [pi_norm_le_iff_of_nonneg hApos.le]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      exact hg_mem (f i)
    have hey_mem : e y ∈ Metric.ball (0 : TangentSpace I p) ρ := by
      rw [mem_ball_zero_iff]
      have hle : ‖e y‖ ≤ M₁ * ‖y‖ :=
        (e.toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hle2 : ‖e y‖ ≤ M₁ * A := hle.trans (mul_le_mul_of_nonneg_left hy_norm hM₁pos.le)
      linarith [hM₁A]
    have hv_mem : v ∈ Metric.ball (0 : TangentSpace I p) ρ :=
      Metric.ball_subset_ball hrp_le hv
    have hdiff_lt : ‖e.symm v - y‖ < ε := by
      rw [pi_norm_lt_iff hεpos]
      intro i
      simpa only [Pi.sub_apply, Real.norm_eq_abs, y] using hf i
    have hv_ey : dist v (e y) < r / 2 := by
      rw [dist_eq_norm]
      have hve : v - e y = e (e.symm v - y) := by simp
      rw [hve]
      have hle : ‖e (e.symm v - y)‖ ≤ M₁ * ‖e.symm v - y‖ :=
        (e.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hlt : M₁ * ‖e.symm v - y‖ < M₁ * ε := mul_lt_mul_of_pos_left hdiff_lt hM₁pos
      have hM₁ε : M₁ * ε = r / 2 := by
        dsimp only [ε]
        field_simp [hM₁pos.ne']
      linarith
    refine ⟨TauCeti.Manifold.riemannianExp I M p (e y),
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)), ?_⟩
    have hdist_le : dist (TauCeti.Manifold.riemannianExp I M p v)
        (TauCeti.Manifold.riemannianExp I M p (e y)) ≤ 2 * dist v (e y) := by
      have h := hlip.dist_le_mul v hv_mem (e y) hey_mem
      simpa only [NNReal.coe_ofNat] using h
    linarith

/-- **Polynomial covering bound on a compact Riemannian manifold.** There exists a constant `C > 0`
such that for every `r ∈ (0, 1]`, the compact Riemannian manifold `M` can be covered by a finite
set `S` of open `r`-balls with `S.card ≤ C * r ^ (-dim M)`. -/
theorem exists_compact_manifold_covering_bound :
    ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ S : Finset M,
      (S.card : ℝ) ≤ C * r ^ (-(Module.finrank ℝ E : ℝ)) ∧
        ∀ x : M, ∃ y ∈ S, dist x y < r := by
  classical
  choose U hUopen hpU C_loc hC_loc hcov using
    exists_local_normal_covering_bound (I := I) (M := M)
  obtain ⟨K, hKcov⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  let C : ℝ := (∑ p ∈ K, C_loc p) + 1
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ p ∈ K, C_loc p := Finset.sum_nonneg fun p _ ↦ (hC_loc p).le
    linarith
  refine ⟨C, hCpos, fun r hr ↦ ?_⟩
  choose S_loc hScard hScov using fun p : M ↦ hcov p r hr
  let S : Finset M := K.biUnion S_loc
  refine ⟨S, ?_, ?_⟩
  · have hcard : (S.card : ℝ) ≤ ∑ p ∈ K, ((S_loc p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le : ∑ p ∈ K, ((S_loc p).card : ℝ) ≤
        (∑ p ∈ K, C_loc p) * r ^ (-(Module.finrank ℝ E : ℝ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ ↦ hScard p
    have hrpow : 0 ≤ r ^ (-(Module.finrank ℝ E : ℝ)) := Real.rpow_nonneg hr.1.le _
    calc (S.card : ℝ) ≤ (∑ p ∈ K, C_loc p) * r ^ (-(Module.finrank ℝ E : ℝ)) :=
          hcard.trans hsum_le
      _ ≤ C * r ^ (-(Module.finrank ℝ E : ℝ)) := by
          gcongr
          linarith
  · intro x
    have hx : x ∈ ⋃ p ∈ K, U p := hKcov (mem_univ x)
    obtain ⟨p, hpK, hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hyS, hxy⟩ := hScov p x hxp
    exact ⟨y, Finset.mem_biUnion.mpr ⟨p, hpK, hyS⟩, hxy⟩

/-- **Polynomial packing bound on a compact Riemannian manifold.** There exists a constant `C > 0`
such that for every `r ∈ (0, 1]`, every `r`-separated finite subset `E_sep` of `M` has cardinality
at most `C * r ^ (-dim M)`. -/
theorem exists_compact_manifold_packing_bound :
    ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ E_sep : Finset M,
      (∀ x ∈ E_sep, ∀ y ∈ E_sep, x ≠ y → r ≤ dist x y) →
      (E_sep.card : ℝ) ≤ C * r ^ (-(Module.finrank ℝ E : ℝ)) := by
  classical
  obtain ⟨C₀, hC₀pos, hcov⟩ := exists_compact_manifold_covering_bound (I := I) (M := M)
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let C : ℝ := C₀ * (2 : ℝ) ^ d
  have hCpos : 0 < C := mul_pos hC₀pos (Real.rpow_pos_of_pos two_pos d)
  refine ⟨C, hCpos, fun r hr E_sep hsep ↦ ?_⟩
  have hr2 : r / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hr.1, by linarith [hr.2]⟩
  obtain ⟨S, hScard, hScov⟩ := hcov (r / 2) hr2
  choose f hfS hfdist using fun x : M ↦ hScov x
  have hinj : Set.InjOn f (E_sep : Set M) := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hsep x hx y hy hne
    have h2 : dist x y ≤ dist x (f x) + dist (f x) y := dist_triangle x (f x) y
    have h3 : dist (f x) y = dist y (f y) := by rw [hxy, dist_comm]
    linarith [hfdist x, hfdist y]
  have hcard : E_sep.card ≤ S.card :=
    Finset.card_le_card_of_injOn f (fun x _ ↦ hfS x) hinj
  have hpow : (r / 2) ^ (-d) = (2 : ℝ) ^ d * r ^ (-d) := by
    rw [div_eq_mul_inv, Real.mul_rpow hr.1.le (by positivity),
      Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv, mul_comm]
  calc (E_sep.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    _ ≤ C₀ * (r / 2) ^ (-d) := hScard
    _ = C * r ^ (-d) := by rw [hpow]; ring

end CoveringAndPacking

/-! ### Global Lipschitz from differential bounds and normal-ball bi-Lipschitz comparison -/

section DistLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Mean-value Lipschitz bound for `C¹` self-maps of a Riemannian manifold.** If a globally `C¹`
map `f : M → M` satisfies `‖df_z v‖ ≤ C * ‖v‖` for all `z : M` and `v : T_z M` with `0 ≤ C`, then
`dist (f x) (f y) ≤ C * dist x y` for all `x, y : M`. -/
theorem dist_le_mul_of_norm_mfderiv_le {f : M → M}
    (hf : ContMDiff I I 1 f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z : M, ∀ v : TangentSpace I z, ‖mfderiv I I f z v‖ ≤ C * ‖v‖) (x y : M) :
    dist (f x) (f y) ≤ C * dist x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let r : ℝ := dist x y + ε / (C + 1)
  have hr : dist x y < r := by
    dsimp only [r]
    linarith [div_pos hε (by linarith : 0 < C + 1)]
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I) hr
  have hfγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (f ∘ γ) (Icc 0 1) := hf.comp_contMDiffOn hγ
  have hed : edist (f x) (f y) ≤ pathELength I (f ∘ γ) 0 1 := by
    simpa only [Function.comp_apply, hγ0, hγ1] using
      TauCeti.IsRiemannianManifold.edist_le_pathELength (I := I) hfγ zero_le_one
  have hpath_le : pathELength I (f ∘ γ) 0 1 ≤ ENNReal.ofReal C * pathELength I γ 0 1 := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    have hγdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
      (hγ.contMDiffAt (isOpen_Ioo.mem_nhds hs |> Filter.mem_of_superset <|
        Ioo_subset_Icc_self)).mdifferentiableAt one_ne_zero
    have hfdiff : MDifferentiableAt I I f (γ s) := (hf (γ s)).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp_apply s hfdiff hγdiff 1, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal (hC (γ s) _)
  have hed_le : edist (f x) (f y) ≤ ENNReal.ofReal (C * r) := by
    calc edist (f x) (f y) ≤ ENNReal.ofReal C * pathELength I γ 0 1 := hed.trans hpath_le
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (C * r) := (ENNReal.ofReal_mul hC0).symm
  have hdist_le : dist (f x) (f y) ≤ C * r := by
    rw [dist_edist]
    exact (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (dist_nonneg.trans hr.le)) hed_le)
  have hCε : C * (ε / (C + 1)) ≤ ε := by
    have hpos : 0 < C + 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith
  calc dist (f x) (f y) ≤ C * (dist x y + ε / (C + 1)) := hdist_le
    _ = C * dist x y + C * (ε / (C + 1)) := mul_add _ _ _
    _ ≤ C * dist x y + ε := by linarith

end DistLipschitz

section MetricComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Upper Lipschitz bound for the exponential map on a normal ball.** If `d(exp_p)` has operator
norm at most `c ≥ 0` on `ball 0 R`, then `dist (exp_p v₁) (exp_p v₂) ≤ c * ‖v₁ - v₂‖` for all
`v₁, v₂ ∈ ball 0 R`. -/
theorem dist_le_mul_norm_riemannianLog_sub {p : M} {R c : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 R)) (hc0 : 0 ≤ c)
    (hexp : ∀ v ∈ Metric.ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) v w‖ ≤ c * ‖w‖)
    {v₁ v₂ : TangentSpace I p} (hv₁ : v₁ ∈ Metric.ball 0 R) (hv₂ : v₂ ∈ Metric.ball 0 R) :
    dist (TauCeti.Manifold.riemannianExp I M p v₁)
        (TauCeti.Manifold.riemannianExp I M p v₂) ≤ c * ‖v₁ - v₂‖ := by
  have hseg := (convex_ball (0 : TangentSpace I p) R).segment_subset hv₁ hv₂
  have hed := TauCeti.IsRiemannianManifold.edist_le_of_norm_mfderiv_le
    (I := I) (f := TauCeti.Manifold.riemannianExp I M p)
    (fun z hz ↦ (TauCeti.Manifold.contMDiffAt_riemannianExp
      (hnorm.subset_expDomain (hseg hz))).of_le (by simp))
    (fun z hz ↦ hexp z (hseg hz) (v₂ - v₁))
  rw [dist_edist]
  have hle := ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc0 (norm_nonneg _)) hed
  simpa only [norm_sub_rev] using hle

/-- **Lower Lipschitz bound for the exponential map on a quarter normal ball.** If `d(log_p)` has
operator norm at most `c ≥ 0` on `exp_p '' ball 0 R`, then
`‖v₁ - v₂‖ ≤ c * dist (exp_p v₁) (exp_p v₂)` for all `v₁, v₂ ∈ ball 0 (R / 4)`. -/
theorem norm_riemannianLog_sub_le_mul_dist {p : M} {R c : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 R)) (hc0 : 0 ≤ c)
    (hlog : ∀ q ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 R,
      ∀ w : TangentSpace I q,
        ‖mfderiv I 𝓘(ℝ, TangentSpace I p)
          (TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 R)) q w‖ ≤ c * ‖w‖)
    {v₁ v₂ : TangentSpace I p}
    (hv₁ : v₁ ∈ Metric.ball 0 (R / 4)) (hv₂ : v₂ ∈ Metric.ball 0 (R / 4)) :
    ‖v₁ - v₂‖ ≤ c * dist (TauCeti.Manifold.riemannianExp I M p v₁)
      (TauCeti.Manifold.riemannianExp I M p v₂) := by
  have hR : 0 < R := by
    have : (0 : ℝ) ≤ ‖v₁‖ := norm_nonneg _
    have hlt := mem_ball_zero_iff.mp hv₁
    linarith
  have hv₁B : v₁ ∈ Metric.ball (0 : TangentSpace I p) R :=
    Metric.ball_subset_ball (by linarith) hv₁
  have hv₂B : v₂ ∈ Metric.ball (0 : TangentSpace I p) R :=
    Metric.ball_subset_ball (by linarith) hv₂
  set y₁ := TauCeti.Manifold.riemannianExp I M p v₁
  set y₂ := TauCeti.Manifold.riemannianExp I M p v₂
  have hdy₁ : dist p y₁ < R / 4 := by
    rw [hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₁B]
    exact mem_ball_zero_iff.mp hv₁
  have hdy₂ : dist p y₂ < R / 4 := by
    rw [hnorm.dist_riemannianExp_eq_of_mem_ball Subset.rfl hv₂B]
    exact mem_ball_zero_iff.mp hv₂
  have hdy₁₂ : dist y₁ y₂ < R / 2 := by
    calc dist y₁ y₂ ≤ dist y₁ p + dist p y₂ := dist_triangle y₁ p y₂
      _ = dist p y₁ + dist p y₂ := by rw [dist_comm y₁ p]
      _ < R / 4 + R / 4 := add_lt_add hdy₁ hdy₂
      _ = R / 2 := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / (c + 1)) ((R / 2 - dist y₁ y₂) / 2)
  have hδpos : 0 < δ := lt_min (div_pos hε (by linarith)) (by linarith)
  let r : ℝ := dist y₁ y₂ + δ
  have hr_gt : dist y₁ y₂ < r := by dsimp only [r]; linarith
  have hr_lt : r < R / 2 := by
    have hle : δ ≤ (R / 2 - dist y₁ y₂) / 2 := min_le_right _ _
    dsimp only [r]
    linarith
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := I) hr_gt
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1,
      γ s ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 R := by
    intro s hs
    rw [hnorm.image_riemannianExp_ball Subset.rfl, Metric.mem_eball']
    have hed_y₁ : edist p (γ 0) < ENNReal.ofReal (R / 4) := by
      rw [hγ0, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdy₁
    have hed_s : edist (γ 0) (γ s) ≤ pathELength I γ 0 1 :=
      (TauCeti.IsRiemannianManifold.edist_le_pathELength (I := I)
        (hγ.mono (Icc_subset_Icc le_rfl hs.2)) hs.1).trans (pathELength_mono le_rfl hs.2)
    have hlt_34 : edist p (γ s) < ENNReal.ofReal (3 * R / 4) := by
      calc edist p (γ s) ≤ edist p (γ 0) + edist (γ 0) (γ s) := edist_triangle _ _ _
        _ ≤ edist p (γ 0) + pathELength I γ 0 1 := add_le_add le_rfl hed_s
        _ < ENNReal.ofReal (R / 4) + ENNReal.ofReal r := ENNReal.add_lt_add hed_y₁ hlen
        _ = ENNReal.ofReal (R / 4 + r) :=
            (ENNReal.ofReal_add (by positivity) (dist_nonneg.trans hr_gt.le)).symm
        _ < ENNReal.ofReal (3 * R / 4) :=
            (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact hlt_34.trans ((ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith))
  let C_nn : ℝ≥0 := ⟨c, hc0⟩
  have hbound := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := I)
    (f := TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 R))
    zero_le_one (hγ.mdifferentiableOn one_ne_zero)
    ((hnorm.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ hγ_mem)
    (fun s hs ↦ hnorm.mdifferentiableAt_riemannianLog (hγ_mem s hs))
    (C := C_nn) fun s hs ↦ by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C_nn.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hlog (γ s) (hγ_mem s hs) _)
  rw [hγ0, hγ1, hnorm.riemannianLog_riemannianExp hv₁B,
    hnorm.riemannianLog_riemannianExp hv₂B, ← ofReal_norm, norm_sub_rev] at hbound
  have hle_r : ‖v₁ - v₂‖ ≤ c * r := by
    have h1 : ENNReal.ofReal ‖v₁ - v₂‖ ≤ ENNReal.ofReal (c * r) := by
      calc ENNReal.ofReal ‖v₁ - v₂‖ ≤ (C_nn : ℝ≥0∞) * pathELength I γ 0 1 := hbound
        _ ≤ (C_nn : ℝ≥0∞) * ENNReal.ofReal r := by gcongr
        _ = ENNReal.ofReal (c * r) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_nn.coe_nonneg]; rfl
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 (dist_nonneg.trans hr_gt.le))).mp h1
  have hcδ : c * δ ≤ ε := by
    have hδle : δ ≤ ε / (c + 1) := min_le_left _ _
    calc c * δ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hδle hc0
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  calc ‖v₁ - v₂‖ ≤ c * (dist y₁ y₂ + δ) := hle_r
    _ = c * dist y₁ y₂ + c * δ := mul_add _ _ _
    _ ≤ c * dist y₁ y₂ + ε := by linarith

end MetricComparison

/-! ### Uniform `C¹` flow differential, Lipschitz, and speed bounds -/

section FlowBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [CompactSpace M] [IsRiemannianManifold I M] in
/-- Smoothness of the pullback metric `riemannianExpPullbackMetric I M p` on a normal ball. -/
private lemma contDiffOn_riemannianExpPullbackMetric_ball (p : M) {R : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 R)) :
    ContDiffOn ℝ ∞ (TauCeti.Manifold.riemannianExpPullbackMetric I M p) (Metric.ball 0 R) := by
  intro v hv
  refine (contMDiffAt_iff_contDiffAt.mp ?_).contDiffWithinAt
  apply TauCeti.contMDiffAt_clm_apply.mpr
  intro w
  apply TauCeti.contMDiffAt_clm_apply.mpr
  intro z
  rw [funext fun u ↦ TauCeti.Manifold.riemannianExpPullbackMetric_apply p u w z]
  exact contMDiffAt_iff_contDiffAt.mpr
    (((TauCeti.Manifold.contMDiffOn_riemannianExp (I := I) p).contDiffOn_inner_mfderiv
      (m := ∞) (by simp) (TauCeti.Manifold.isOpen_expDomain p) w z).contDiffAt
      ((TauCeti.Manifold.isOpen_expDomain p).mem_nhds (hnorm.subset_expDomain hv)))

omit [IsRiemannianManifold I M] in
/-- Local short-time exponential growth bound for `mfderiv I I (ϕ t)` near a point `p : M`. -/
private lemma exists_local_norm_mfderiv_globalFlow_le
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ L > 0, ∃ δ > 0,
      ∀ t ∈ Icc (-δ) δ, ∀ x ∈ U, ∀ u : TangentSpace I x,
        ‖mfderiv I I
          (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t) x u‖ ≤
          Real.exp (L * |t|) * ‖u‖ := by
  set hcomp := TauCeti.isCompleteVectorField_of_compactSpace hX
  set ϕ := TauCeti.globalFlow X hX hcomp
  obtain ⟨R, hR, hnorm, hexp_b, hlog_b⟩ :=
    TauCeti.Manifold.exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p (c := 2)
      (by norm_num)
  let B : Set (TangentSpace I p) := Metric.ball 0 R
  let expP := TauCeti.Manifold.riemannianExp I M p
  let logP := TauCeti.Manifold.riemannianLog I M p B
  let V : TangentSpace I p → TangentSpace I p :=
    fun v ↦ mvfderiv I logP (expP v) (X (expP v))
  have hV_c1 : ContDiffOn ℝ 1 V B := by
    rw [← contMDiffOn_iff_contDiffOn]
    have hlogV : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) 1
        (fun q ↦ mvfderiv I logP q (X q)) (expP '' B) :=
      hnorm.contMDiffOn_riemannianLog.contMDiffOn_mvfderiv_apply hnorm.isOpen_image
        hX.contMDiffOn (by simp)
    exact hlogV.comp ((TauCeti.Manifold.contMDiffOn_riemannianExp p).mono hnorm.subset_expDomain
      |>.of_le (by simp)) (fun v hv ↦ mem_image_of_mem expP hv)
  let K₃ : Set (TangentSpace I p) := Metric.closedBall 0 (3 * R / 4)
  have hK₃_sub : K₃ ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hK₃_comp : IsCompact K₃ := isCompact_closedBall 0 (3 * R / 4)
  have hK₃_conv : Convex ℝ K₃ := convex_closedBall 0 (3 * R / 4)
  obtain ⟨M_V₀, hMV₀⟩ := hK₃_comp.exists_bound_of_continuousOn (hV_c1.continuousOn.mono hK₃_sub)
  let M_V : ℝ := max M_V₀ 0
  have hMV_nonneg : 0 ≤ M_V := le_max_right _ _
  have hMV : ∀ v ∈ K₃, ‖V v‖ ≤ M_V := fun v hv ↦ (hMV₀ v hv).trans (le_max_left _ _)
  obtain ⟨K_V, hKV_nonneg, hV_lip⟩ := exists_lipschitz_on_of_contDiffOn
    Metric.isOpen_ball hK₃_comp hK₃_conv hK₃_sub hV_c1
  have hG_c1 : ContDiffOn ℝ 1 (TauCeti.Manifold.riemannianExpPullbackMetric I M p) B :=
    (contDiffOn_riemannianExpPullbackMetric_ball p hnorm).of_le (by simp)
  obtain ⟨M_G, hMG_nonneg, hG_lip⟩ := exists_lipschitz_on_of_contDiffOn
    Metric.isOpen_ball hK₃_comp hK₃_conv hK₃_sub hG_c1
  -- Short-time invariance: `ϕ t (exp_p v)` stays inside `exp_p '' ball 0 (3 * R / 4)`.
  let K₁ : Set (TangentSpace I p) := Metric.closedBall 0 (R / 2)
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall 0 (R / 2)
  have hnorm_34 : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 (3 * R / 4)) :=
    hnorm.ball (Metric.ball_subset_ball (by linarith)) (by positivity)
  have hstay : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v ∈ K₁,
      ϕ t (expP v) ∈ expP '' Metric.ball 0 (3 * R / 4) := by
    apply hK₁_comp.eventually_forall_of_forall_eventually
    intro v hv
    have hv34 : v ∈ Metric.ball (0 : TangentSpace I p) (3 * R / 4) :=
      Metric.closedBall_subset_ball (by linarith) hv
    have hcont : ContinuousAt (fun q : ℝ × TangentSpace I p ↦ ϕ q.1 (expP q.2)) (0, v) := by
      have h1 : ContinuousAt (fun q : ℝ × M ↦ ϕ q.1 q.2) (0, expP v) :=
        (ϕ.continuous continuous_fst continuous_snd).continuousAt
      have h2 : ContinuousAt (fun q : ℝ × TangentSpace I p ↦ (q.1, expP q.2)) (0, v) :=
        continuousAt_fst.prodMk
          ((TauCeti.Manifold.continuousAt_riemannianExp
            (hnorm.subset_expDomain (Metric.ball_subset_ball (by linarith) hv34))).comp
            continuousAt_snd)
      exact h1.comp (f := fun q : ℝ × TangentSpace I p ↦ (q.1, expP q.2)) h2
    have hmem : ϕ 0 (expP v) ∈ expP '' Metric.ball 0 (3 * R / 4) := by
      rw [Flow.map_zero_apply]
      exact mem_image_of_mem expP hv34
    exact hcont.preimage_mem_nhds (hnorm_34.isOpen_image.mem_nhds hmem)
  obtain ⟨δ', hδ'pos, hδ'⟩ := Metric.eventually_nhds_iff_ball.mp hstay
  let δ : ℝ := δ' / 2
  have hδpos : 0 < δ := half_pos hδ'pos
  have hstay_Icc : ∀ t ∈ Icc (-δ) δ, ∀ v ∈ K₁,
      ϕ t (expP v) ∈ expP '' Metric.ball 0 (3 * R / 4) := fun t ht v hv ↦
    hδ' t (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (abs_le.mpr ht).trans_lt (by dsimp only [δ]; linarith)) v hv
  let ψ : ℝ → TangentSpace I p → TangentSpace I p := fun t v ↦ logP (ϕ t (expP v))
  have hψ_mem_K₃ : ∀ t ∈ Icc (-δ) δ, ∀ v ∈ K₁, ψ t v ∈ K₃ := fun t ht v hv ↦ by
    obtain ⟨w, hw, hw_eq⟩ := hstay_Icc t ht v hv
    have hwB : w ∈ B := Metric.ball_subset_ball (by linarith) hw
    have hψw : ψ t v = w := by
      dsimp only [ψ]
      rw [← hw_eq]
      exact hnorm.riemannianLog_riemannianExp hwB
    rw [hψw]
    exact Metric.ball_subset_closedBall hw
  have hψ_mem_B : ∀ t ∈ Icc (-δ) δ, ∀ v ∈ K₁, ψ t v ∈ B := fun t ht v hv ↦
    hK₃_sub (hψ_mem_K₃ t ht v hv)
  have hψ_exp : ∀ t ∈ Icc (-δ) δ, ∀ v ∈ K₁, expP (ψ t v) = ϕ t (expP v) := fun t ht v hv ↦ by
    have hmem : ϕ t (expP v) ∈ expP '' B :=
      image_mono (Metric.ball_subset_ball (by linarith)) (hstay_Icc t ht v hv)
    exact TauCeti.Manifold.riemannianExp_riemannianLog hmem
  have hψ_deriv : ∀ v ∈ K₁, ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun τ ↦ ψ τ v) (V (ψ s v)) s := by
    intro v hv s hs
    have hmem : ϕ s (expP v) ∈ expP '' B :=
      image_mono (Metric.ball_subset_ball (by linarith)) (hstay_Icc s hs v hv)
    have hlogd : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) logP (ϕ s (expP v)) :=
      hnorm.mdifferentiableAt_riemannianLog hmem
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve hlogd
      (TauCeti.isMIntegralCurve_globalFlow hX hcomp (expP v) s)
    dsimp only [ψ, V]
    rwa [hψ_exp s hs v hv]
  have hnorm_half : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 (R / 2)) :=
    hnorm.ball (Metric.ball_subset_ball (by linarith)) (by positivity)
  let L : ℝ := 2 * M_G * M_V + 4 * K_V + 1
  have hLpos : 0 < L := by positivity
  refine ⟨expP '' Metric.ball 0 (R / 2), hnorm_half.isOpen_image, hnorm_half.self_mem_image,
    L, hLpos, δ, hδpos, ?_⟩
  intro t ht x hx u
  obtain ⟨v₀, hv₀, rfl⟩ := hx
  have hv₀K₁ : v₀ ∈ K₁ := Metric.ball_subset_closedBall hv₀
  have hv₀B : v₀ ∈ B := Metric.ball_subset_ball (by linarith) hv₀
  let L₀ : TangentSpace I p →L[ℝ] TangentSpace I (expP v₀) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I expP v₀
  let L₀inv : TangentSpace I (expP v₀) →L[ℝ] TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) logP (expP v₀)
  have hL₀_inv_left : ∀ w : TangentSpace I p, L₀inv (L₀ w) = w := fun w ↦
    DFunLike.congr_fun (hnorm.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv₀B) w
  have hL₀_inv_right : ∀ z : TangentSpace I (expP v₀), L₀ (L₀inv z) = z := fun z ↦
    DFunLike.congr_fun (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv₀B) z
  have hL₀_le : ∀ w : TangentSpace I p, ‖L₀ w‖ ≤ 2 * ‖w‖ := fun w ↦ (hexp_b v₀ hv₀B w).2
  have hL₀_ge : ∀ w : TangentSpace I p, 2⁻¹ * ‖w‖ ≤ ‖L₀ w‖ := fun w ↦ (hexp_b v₀ hv₀B w).1
  have hL₀inv_le : ∀ z : TangentSpace I (expP v₀), ‖L₀inv z‖ ≤ 2 * ‖z‖ := fun z ↦
    (hlog_b (expP v₀) (mem_image_of_mem expP hv₀B) z).2
  -- Step 1: Grönwall inequality in the frozen norm `‖L₀ ·‖` along `s ↦ ψ (sgn * s, v)`.
  let sgn : ℝ := if 0 ≤ t then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hsgn_mul : sgn * |t| = t := by
    dsimp only [sgn]
    split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  have hsgn_mem : ∀ s ∈ Icc 0 |t|, sgn * s ∈ Icc (-δ) δ := fun s hs ↦ by
    have habs : |sgn * s| ≤ δ := by
      rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg hs.1]
      exact hs.2.trans (abs_le.mpr ht)
    exact abs_le.mp habs
  have hgronwall : ∀ v₁ ∈ K₁,
      ‖L₀ (ψ t v₁ - ψ t v₀)‖ ≤ Real.exp (4 * K_V * |t|) * ‖L₀ (v₁ - v₀)‖ := by
    intro v₁ hv₁
    let g : ℝ → TangentSpace I (expP v₀) := fun s ↦ L₀ (ψ (sgn * s) v₁ - ψ (sgn * s) v₀)
    let g' : ℝ → TangentSpace I (expP v₀) :=
      fun s ↦ L₀ (sgn • V (ψ (sgn * s) v₁) - sgn • V (ψ (sgn * s) v₀))
    have hg_deriv : ∀ s ∈ Icc 0 |t|, HasDerivAt g (g' s) s := by
      intro s hs
      have hlin := (hasDerivAt_id' s).const_mul sgn
      rw [mul_one] at hlin
      have hd₁ : HasDerivAt (fun τ ↦ ψ (sgn * τ) v₁) (sgn • V (ψ (sgn * s) v₁)) s := by
        simpa only [Function.comp_def, smul_eq_mul] using
          (hψ_deriv v₁ hv₁ (sgn * s) (hsgn_mem s hs)).scomp s hlin
      have hd₀ : HasDerivAt (fun τ ↦ ψ (sgn * τ) v₀) (sgn • V (ψ (sgn * s) v₀)) s := by
        simpa only [Function.comp_def, smul_eq_mul] using
          (hψ_deriv v₀ hv₀K₁ (sgn * s) (hsgn_mem s hs)).scomp s hlin
      exact L₀.hasFDerivAt.comp_hasDerivAt s (hd₁.sub hd₀)
    have hg_cont : ContinuousOn g (Icc 0 |t|) := fun s hs ↦
      (hg_deriv s hs).continuousAt.continuousWithinAt
    have hg_bound : ∀ s ∈ Ico 0 |t|, ‖g' s‖ ≤ (4 * K_V) * ‖g s‖ + 0 := by
      intro s hs
      have hs' := hsgn_mem s (Ico_subset_Icc_self hs)
      rw [add_zero]
      have hdiff_eq : sgn • V (ψ (sgn * s) v₁) - sgn • V (ψ (sgn * s) v₀) =
          sgn • (V (ψ (sgn * s) v₁) - V (ψ (sgn * s) v₀)) := (smul_sub _ _ _).symm
      calc ‖g' s‖ ≤ 2 * ‖sgn • V (ψ (sgn * s) v₁) - sgn • V (ψ (sgn * s) v₀)‖ := hL₀_le _
        _ = 2 * ‖V (ψ (sgn * s) v₁) - V (ψ (sgn * s) v₀)‖ := by
            rw [hdiff_eq, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
        _ ≤ 2 * (K_V * ‖ψ (sgn * s) v₁ - ψ (sgn * s) v₀‖) := by
            gcongr
            exact hV_lip _ (hψ_mem_K₃ _ hs' v₁ hv₁) _ (hψ_mem_K₃ _ hs' v₀ hv₀K₁)
        _ = 2 * K_V * ‖L₀inv (g s)‖ := by
            dsimp only [g]
            rw [hL₀_inv_left]
            ring
        _ ≤ 2 * K_V * (2 * ‖g s‖) := by
            gcongr
            exact hL₀inv_le _
        _ = 4 * K_V * ‖g s‖ := by ring
    have hg0 : g 0 = L₀ (v₁ - v₀) := by
      dsimp only [g, ψ]
      rw [mul_zero, Flow.map_zero_apply, Flow.map_zero_apply]
      dsimp only [logP, expP, B]
      rw [hnorm.riemannianLog_riemannianExp (Metric.closedBall_subset_ball (by linarith) hv₁),
        hnorm.riemannianLog_riemannianExp hv₀B]
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont
      (fun s hs ↦ (hg_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by rw [hg0]) hg_bound |t| ⟨abs_nonneg t, le_rfl⟩
    rw [sub_zero, gronwallBound_ε0, mul_comm] at hgb
    simpa only [g, hsgn_mul] using hgb
  -- Step 2: Differentiate at `v₀` to bound `‖L₀ (fderiv ℝ (ψ t) v₀ w)‖`.
  have hψt_diff : DifferentiableAt ℝ (ψ t) v₀ := by
    have h1 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I expP v₀ :=
      (TauCeti.Manifold.contMDiffAt_riemannianExp (hnorm.subset_expDomain hv₀B)).mdifferentiableAt
        (by simp)
    have h2 : MDifferentiableAt I I (ϕ t) (expP v₀) :=
      (TauCeti.contMDiff_globalFlow_apply hcomp le_rfl hX t (expP v₀)).mdifferentiableAt one_ne_zero
    have h3 : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) logP (ϕ t (expP v₀)) :=
      hnorm.mdifferentiableAt_riemannianLog
        (image_mono (Metric.ball_subset_ball (by linarith)) (hstay_Icc t ht v₀ hv₀K₁))
    exact mdifferentiableAt_iff_differentiableAt.mp (h3.comp v₀ (h2.comp v₀ h1))
  have hderiv_bound : ∀ w : TangentSpace I p,
      ‖L₀ (fderiv ℝ (ψ t) v₀ w)‖ ≤ Real.exp (4 * K_V * |t|) * ‖L₀ w‖ := by
    intro w
    let curve : ℝ → TangentSpace I (expP v₀) := fun ε ↦ L₀ (ψ t (v₀ + ε • w))
    have hcd : HasDerivAt curve (L₀ (fderiv ℝ (ψ t) v₀ w)) 0 := by
      have hlin := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v₀
      rw [one_smul] at hlin
      have hψt_at : HasFDerivAt (ψ t) (fderiv ℝ (ψ t) v₀) (v₀ + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hψt_diff.hasFDerivAt
      have hc1 : HasDerivAt (fun ε : ℝ ↦ ψ t (v₀ + ε • w)) (fderiv ℝ (ψ t) v₀ w) 0 := by
        simpa only [Function.comp_def] using hψt_at.comp_hasDerivAt 0 hlin
      exact L₀.hasFDerivAt.comp_hasDerivAt 0 hc1
    have htend : Tendsto (fun ε : ℝ ↦ ‖ε⁻¹ • (curve ε - curve 0)‖) (𝓝[>] 0)
        (𝓝 ‖L₀ (fderiv ℝ (ψ t) v₀ w)‖) := by
      have hslope' : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (curve ε - curve 0)) (𝓝[>] 0)
          (𝓝 (L₀ (fderiv ℝ (ψ t) v₀ w))) := by
        refine (hasDerivAt_iff_tendsto_slope.mp hcd).mono_left ?_ |>.congr' ?_
        · exact nhdsWithin_mono 0 (fun ε (hε : 0 < ε) ↦ hε.ne')
        · filter_upwards [self_mem_nhdsWithin] with ε _
          simp [slope_def_module]
      exact hslope'.norm
    refine le_of_tendsto htend ?_
    have hmem_nhds : ∀ᶠ ε : ℝ in 𝓝 0, v₀ + ε • w ∈ Metric.ball 0 (R / 2) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ v₀ + ε • w) 0 := by fun_prop
      have hv₀_nhds : Metric.ball (0 : TangentSpace I p) (R / 2) ∈ 𝓝 (v₀ + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]
        exact Metric.isOpen_ball.mem_nhds hv₀
      exact hcont.preimage_mem_nhds hv₀_nhds
    filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin] with ε hεmem hεpos
    have hεpos' : 0 < ε := hεpos
    have hcurve0 : curve ε - curve 0 = L₀ (ψ t (v₀ + ε • w) - ψ t v₀) := by
      dsimp only [curve]
      rw [zero_smul, add_zero, map_sub]
    rw [hcurve0, norm_smul, norm_inv, Real.norm_of_nonneg hεpos'.le]
    have hg := hgronwall (v₀ + ε • w) (Metric.ball_subset_closedBall hεmem)
    have hvsub : v₀ + ε • w - v₀ = ε • w := add_sub_cancel_left v₀ (ε • w)
    rw [hvsub, map_smul, norm_smul, Real.norm_of_nonneg hεpos'.le] at hg
    calc ε⁻¹ * ‖L₀ (ψ t (v₀ + ε • w) - ψ t v₀)‖
        ≤ ε⁻¹ * (Real.exp (4 * K_V * |t|) * (ε * ‖L₀ w‖)) := by gcongr
      _ = Real.exp (4 * K_V * |t|) * ‖L₀ w‖ := by field_simp [hεpos'.ne']
  -- Step 3: Displacement bound `‖ψ t v₀ - v₀‖ ≤ M_V * |t|`.
  have hdisp : ‖ψ t v₀ - v₀‖ ≤ M_V * |t| := by
    let cpath : ℝ → TangentSpace I p := fun s ↦ ψ (sgn * s) v₀
    have hcd : ∀ s ∈ Icc 0 |t|, HasDerivAt cpath (sgn • V (ψ (sgn * s) v₀)) s := fun s hs ↦ by
      have hlin := (hasDerivAt_id' s).const_mul sgn
      rw [mul_one] at hlin
      simpa only [Function.comp_def, smul_eq_mul] using
        (hψ_deriv v₀ hv₀K₁ (sgn * s) (hsgn_mem s hs)).scomp s hlin
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := cpath) (f' := fun s ↦ sgn • V (ψ (sgn * s) v₀))
      (s := Icc 0 |t|) (C := M_V)
      (fun s hs ↦ (hcd s hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
        exact hMV _ (hψ_mem_K₃ _ (hsgn_mem s hs) v₀ hv₀K₁))
      (convex_Icc 0 |t|) ⟨le_rfl, abs_nonneg t⟩ ⟨abs_nonneg t, le_rfl⟩
    have hc0 : cpath 0 = v₀ := by
      dsimp only [cpath, ψ]
      rw [mul_zero, Flow.map_zero_apply]
      exact hnorm.riemannianLog_riemannianExp hv₀B
    have hct : cpath |t| = ψ t v₀ := by dsimp only [cpath]; rw [hsgn_mul]
    rw [hct, hc0, sub_zero, Real.norm_of_nonneg (abs_nonneg t)] at hmv
    exact hmv
  -- Step 4: Compare Riemannian metric at `ψ t v₀` and `v₀` via `riemannianExpPullbackMetric`.
  let a : TangentSpace I p := fderiv ℝ (ψ t) v₀ (L₀inv u)
  have hmf_eq : mfderiv I I (ϕ t) (expP v₀) u =
      mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a := by
    have hcomp_eq : ϕ t =ᶠ[𝓝 (expP v₀)] (expP ∘ ψ t ∘ logP) := by
      have hopen : IsOpen (expP '' Metric.ball 0 (R / 2)) := hnorm_half.isOpen_image
      filter_upwards [hopen.mem_nhds (mem_image_of_mem expP hv₀)] with q hq
      obtain ⟨w, hw, rfl⟩ := hq
      have hwB : w ∈ B := Metric.ball_subset_ball (by linarith) hw
      have hlw : logP (expP w) = w := hnorm.riemannianLog_riemannianExp hwB
      simp only [Function.comp_apply, hlw]
      exact (hψ_exp t ht w (Metric.ball_subset_closedBall hw)).symm
    have hlogd : MDifferentiableAt I 𝓘(ℝ, TangentSpace I p) logP (expP v₀) :=
      hnorm.mdifferentiableAt_riemannianLog (mem_image_of_mem expP hv₀B)
    have hψd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I p) (ψ t) v₀ :=
      mdifferentiableAt_iff_differentiableAt.mpr hψt_diff
    have hexpd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) :=
      (TauCeti.Manifold.contMDiffAt_riemannianExp
        (hnorm.subset_expDomain (hψ_mem_B t ht v₀ hv₀K₁))).mdifferentiableAt (by simp)
    rw [hcomp_eq.mfderiv_eq]
    have hlogv : logP (expP v₀) = v₀ := hnorm.riemannianLog_riemannianExp hv₀B
    have hexpd_comp : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (expP ∘ ψ t) (logP (expP v₀)) := by
      rw [hlogv]
      exact hexpd.comp v₀ hψd
    have hstep1 := mfderiv_comp_apply (expP v₀) hexpd_comp hlogd u
    have hstep2 := mfderiv_comp_apply v₀ hexpd hψd (L₀inv u)
    have hstep1' : mfderiv I I (expP ∘ ψ t ∘ logP) (expP v₀) u =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (expP ∘ ψ t) v₀ (L₀inv u) := by
      have htr : ∀ {w : TangentSpace I p} (_ : w = v₀)
          (f : TangentSpace I p → M) (z : TangentSpace I p),
          mfderiv 𝓘(ℝ, TangentSpace I p) I f w z = mfderiv 𝓘(ℝ, TangentSpace I p) I f v₀ z := by
        rintro w rfl f z
        rfl
      exact hstep1.trans (htr hlogv (expP ∘ ψ t) (L₀inv u))
    change mfderiv I I (expP ∘ ψ t ∘ logP) (expP v₀) u =
      mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a
    rw [hstep1', hstep2]
    congr 1
    exact DFunLike.congr_fun
      (mfderiv_eq_fderiv (𝕜 := ℝ) (E := TangentSpace I p) (E' := TangentSpace I p)
        (f := ψ t) (x := v₀)) (L₀inv u)
  have hnorm_eq : ‖mfderiv I I (ϕ t) (expP v₀) u‖ =
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ := by
    have htr : ∀ {y : M} (_ : expP (ψ t v₀) = y)
        (z : TangentSpace I y) (z' : TangentSpace I (expP (ψ t v₀))),
        (@Eq E z z') → ‖z‖ = ‖z'‖ := by
      rintro y rfl z z' h
      exact congrArg norm h
    exact htr (hψ_exp t ht v₀ hv₀K₁) _ _ hmf_eq
  rw [hnorm_eq]
  have hnorm_a_le : ‖a‖ ≤ 2 * ‖L₀ a‖ := by
    have := hL₀_ge a
    linarith
  have hsq_diff : ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ ^ 2 - ‖L₀ a‖ ^ 2 ≤
      M_G * ‖ψ t v₀ - v₀‖ * ‖a‖ ^ 2 := by
    let G := TauCeti.Manifold.riemannianExpPullbackMetric I M p
    have hG1 : G (ψ t v₀) a a = ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ ^ 2 := by
      dsimp only [G, expP]
      rw [TauCeti.Manifold.riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq]
    have hG0 : G v₀ a a = ‖L₀ a‖ ^ 2 := by
      dsimp only [G, L₀, expP]
      rw [TauCeti.Manifold.riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq]
      rfl
    rw [← hG1, ← hG0]
    have hsub : G (ψ t v₀) a a - G v₀ a a = ((G (ψ t v₀) - G v₀) a) a := rfl
    rw [hsub]
    calc ((G (ψ t v₀) - G v₀) a) a ≤ ‖((G (ψ t v₀) - G v₀) a) a‖ := le_abs_self _
      _ ≤ ‖(G (ψ t v₀) - G v₀) a‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ a
      _ ≤ (‖G (ψ t v₀) - G v₀‖ * ‖a‖) * ‖a‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ a
      _ = ‖G (ψ t v₀) - G v₀‖ * ‖a‖ ^ 2 := by ring
      _ ≤ (M_G * ‖ψ t v₀ - v₀‖) * ‖a‖ ^ 2 := by
          gcongr
          exact hG_lip _ (hψ_mem_K₃ t ht v₀ hv₀K₁) _
            (Metric.closedBall_subset_closedBall (by linarith) hv₀K₁)
  have hsq_bound : ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ ^ 2 ≤
      Real.exp (4 * M_G * M_V * |t|) * ‖L₀ a‖ ^ 2 := by
    have h1 : ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ ^ 2 ≤
        (1 + 4 * M_G * M_V * |t|) * ‖L₀ a‖ ^ 2 := by
      have ha2 : ‖a‖ ^ 2 ≤ 4 * ‖L₀ a‖ ^ 2 := by nlinarith [norm_nonneg a, norm_nonneg (L₀ a)]
      have hterm : M_G * ‖ψ t v₀ - v₀‖ * ‖a‖ ^ 2 ≤ 4 * M_G * M_V * |t| * ‖L₀ a‖ ^ 2 := by
        calc M_G * ‖ψ t v₀ - v₀‖ * ‖a‖ ^ 2
            ≤ M_G * (M_V * |t|) * (4 * ‖L₀ a‖ ^ 2) := by
                have h1' : M_G * ‖ψ t v₀ - v₀‖ ≤ M_G * (M_V * |t|) :=
                  mul_le_mul_of_nonneg_left hdisp hMG_nonneg
                exact mul_le_mul h1' ha2 (sq_nonneg _) (by positivity)
          _ = 4 * M_G * M_V * |t| * ‖L₀ a‖ ^ 2 := by ring
      linarith
    have hexp1 : 1 + 4 * M_G * M_V * |t| ≤ Real.exp (4 * M_G * M_V * |t|) := by
      linarith [Real.add_one_le_exp (4 * M_G * M_V * |t|)]
    exact h1.trans (mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _))
  have hL₀a : ‖L₀ a‖ ≤ Real.exp (4 * K_V * |t|) * ‖u‖ := by
    simpa only [a, hL₀_inv_right] using hderiv_bound (L₀inv u)
  have hL_ge : 4 * M_G * M_V + 8 * K_V ≤ 2 * L := by
    dsimp only [L]
    linarith
  have hsq_final : ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ ^ 2 ≤
      (Real.exp (L * |t|) * ‖u‖) ^ 2 := by
    calc ‖mfderiv 𝓘(ℝ, TangentSpace I p) I expP (ψ t v₀) a‖ ^ 2
        ≤ Real.exp (4 * M_G * M_V * |t|) * ‖L₀ a‖ ^ 2 := hsq_bound
      _ ≤ Real.exp (4 * M_G * M_V * |t|) * (Real.exp (4 * K_V * |t|) * ‖u‖) ^ 2 := by
          gcongr
      _ = Real.exp ((4 * M_G * M_V + 8 * K_V) * |t|) * ‖u‖ ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (2 * L * |t|) * ‖u‖ ^ 2 := by
          gcongr
      _ = (Real.exp (L * |t|) * ‖u‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_natCast_mul]
          congr 2
          ring
  have hfinal := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hfinal
  exact hfinal

omit [IsRiemannianManifold I M] in
/-- **Global exponential differential bound for a `C¹` flow on a compact Riemannian manifold.**
There exists `L > 0` such that the differential of the time-`t` map `ϕ_t` satisfies
`‖d(ϕ_t)_x u‖ ≤ exp (L * |t|) * ‖u‖` for all `t : ℝ`, `x : M`, and `u : T_x M`. -/
theorem exists_norm_mfderiv_globalFlow_le
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ L > 0, ∀ t : ℝ, ∀ x : M, ∀ u : TangentSpace I x,
      ‖mfderiv I I
        (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t) x u‖ ≤
        Real.exp (L * |t|) * ‖u‖ := by
  classical
  set hcomp := TauCeti.isCompleteVectorField_of_compactSpace hX
  set ϕ := TauCeti.globalFlow X hX hcomp
  choose U hUopen hpU L_loc hL_loc δ_loc hδ_loc hbound using
    exists_local_norm_mfderiv_globalFlow_le (I := I) (M := M) X hX
  obtain ⟨K, hKcov⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, fun t x _ ↦ ?_⟩
    exact False.elim (by simpa using hKcov (mem_univ x))
  let L : ℝ := K.sup' hKne L_loc
  let δ : ℝ := K.inf' hKne δ_loc
  have hLpos : 0 < L := (Finset.lt_sup'_iff hKne).mpr ⟨hKne.choose, hKne.choose_spec, hL_loc _⟩
  have hδpos : 0 < δ := (Finset.lt_inf'_iff hKne).mpr fun p _ ↦ hδ_loc p
  have hshort : ∀ s ∈ Icc (-δ) δ, ∀ x : M, ∀ u : TangentSpace I x,
      ‖mfderiv I I (ϕ s) x u‖ ≤ Real.exp (L * |s|) * ‖u‖ := by
    intro s hs x u
    obtain ⟨p, hpK, hxp⟩ := mem_iUnion₂.mp (hKcov (mem_univ x))
    have hδle : δ ≤ δ_loc p := Finset.inf'_le δ_loc hpK
    have hLle : L_loc p ≤ L := Finset.le_sup' L_loc hpK
    have hs_loc : s ∈ Icc (-δ_loc p) (δ_loc p) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc ‖mfderiv I I (ϕ s) x u‖ ≤ Real.exp (L_loc p * |s|) * ‖u‖ := hbound p s hs_loc x hxp u
      _ ≤ Real.exp (L * |s|) * ‖u‖ := by gcongr
  refine ⟨L, hLpos, fun t x u ↦ ?_⟩
  let n : ℕ := Nat.floor (|t| / δ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos _
  let h : ℝ := t / (n : ℝ)
  have hh_abs : |h| ≤ δ := by
    dsimp only [h]
    rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    have hlt : |t| / δ < (n : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (|t| / δ)
    have h1 := (div_lt_iff₀ hδpos).mp hlt
    linarith
  have hh_mem : h ∈ Icc (-δ) δ := abs_le.mp hh_abs
  have hiter : ∀ k : ℕ, ∀ y : M, ∀ w : TangentSpace I y,
      ‖mfderiv I I (ϕ ((k : ℝ) * h)) y w‖ ≤ Real.exp (L * |h|) ^ k * ‖w‖ := by
    intro k
    induction k with
    | zero =>
      intro y w
      have h0 : ϕ ((0 : ℕ) * h) = id := by
        funext z
        simp only [Nat.cast_zero, zero_mul, Flow.map_zero_apply, id_eq]
      rw [h0, mfderiv_id, pow_zero, one_mul]
      exact le_rfl
    | succ k ih =>
      intro y w
      have hcomp_fun : ϕ (((k + 1 : ℕ) : ℝ) * h) = ϕ h ∘ ϕ ((k : ℝ) * h) := by
        funext z
        have heq : (((k + 1 : ℕ) : ℝ) * h) = h + (k : ℝ) * h := by push_cast; ring
        rw [heq, Function.comp_apply, Flow.map_add]
      rw [hcomp_fun]
      have hd1 : MDifferentiableAt I I (ϕ h) (ϕ ((k : ℝ) * h) y) :=
        (TauCeti.contMDiff_globalFlow_apply hcomp le_rfl hX h _).mdifferentiableAt one_ne_zero
      have hd2 : MDifferentiableAt I I (ϕ ((k : ℝ) * h)) y :=
        (TauCeti.contMDiff_globalFlow_apply hcomp le_rfl hX _ y).mdifferentiableAt one_ne_zero
      rw [mfderiv_comp_apply y hd1 hd2 w]
      calc ‖mfderiv I I (ϕ h) (ϕ ((k : ℝ) * h) y) (mfderiv I I (ϕ ((k : ℝ) * h)) y w)‖
          ≤ Real.exp (L * |h|) * ‖mfderiv I I (ϕ ((k : ℝ) * h)) y w‖ := hshort h hh_mem _ _
        _ ≤ Real.exp (L * |h|) * (Real.exp (L * |h|) ^ k * ‖w‖) := by
            gcongr
            exact ih y w
        _ = Real.exp (L * |h|) ^ (k + 1) * ‖w‖ := by rw [pow_succ', mul_assoc]
  have hnh : (n : ℝ) * h = t := mul_div_cancel₀ t hn_pos.ne'
  have hpow : Real.exp (L * |h|) ^ n = Real.exp (L * |t|) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    dsimp only [h]
    rw [abs_div, abs_of_pos hn_pos]
    field_simp [hn_pos.ne']
  rw [← hpow, ← hnh]
  exact hiter n x u

/-- **Uniform flow Lipschitz and vector field speed bounds.** For a `C¹` vector field `X` on a
compact boundaryless smooth Riemannian manifold `M` with global flow `ϕ`, there exists `L > 0` such
that:
1. `dist (ϕ t x) (ϕ t y) ≤ exp (L * |t|) * dist x y` for all `t : ℝ` and `x, y : M`;
2. `exp (-L * |t|) * ‖X x‖ ≤ ‖X (ϕ t x)‖ ≤ exp (L * |t|) * ‖X x‖` for all `t : ℝ` and `x : M`. -/
theorem exists_flow_lipschitz_and_speed_bound
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ L > 0,
      (∀ t : ℝ, ∀ x y : M,
        dist (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t x)
          (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t y) ≤
          Real.exp (L * |t|) * dist x y) ∧
      (∀ t : ℝ, ∀ x : M,
        Real.exp (-L * |t|) * ‖X x‖ ≤
          ‖X (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t x)‖ ∧
        ‖X (TauCeti.globalFlow X hX (TauCeti.isCompleteVectorField_of_compactSpace hX) t x)‖ ≤
          Real.exp (L * |t|) * ‖X x‖) := by
  set hcomp := TauCeti.isCompleteVectorField_of_compactSpace hX
  set ϕ := TauCeti.globalFlow X hX hcomp
  obtain ⟨L, hLpos, hderiv⟩ := exists_norm_mfderiv_globalFlow_le (I := I) (M := M) X hX
  refine ⟨L, hLpos, ?_, ?_⟩
  · intro t x y
    exact dist_le_mul_of_norm_mfderiv_le (I := I)
      (TauCeti.contMDiff_globalFlow_apply hcomp le_rfl hX t)
      (Real.exp_nonneg _) (hderiv t) x y
  · intro t x
    have hupper : ∀ s : ℝ, ∀ z : M, ‖X (ϕ s z)‖ ≤ Real.exp (L * |s|) * ‖X z‖ := fun s z ↦ by
      rw [← TauCeti.mfderiv_globalFlow_apply_self hX hcomp s z]
      exact hderiv s z (X z)
    refine ⟨?_, hupper t x⟩
    have hback := hupper (-t) (ϕ t x)
    have hinv : ϕ (-t) (ϕ t x) = x := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
    rw [hinv, abs_neg] at hback
    calc Real.exp (-L * |t|) * ‖X x‖
        ≤ Real.exp (-L * |t|) * (Real.exp (L * |t|) * ‖X (ϕ t x)‖) := by gcongr
      _ = ‖X (ϕ t x)‖ := by
          rw [← mul_assoc, ← Real.exp_add]
          have : -L * |t| + L * |t| = 0 := by ring
          rw [this, Real.exp_zero, one_mul]

/-- **Global Lipschitz continuity of the speed `x ↦ ‖X x‖`.** For a `C¹` vector field `X` on a
compact boundaryless smooth Riemannian manifold `M`, there exists `K > 0` such that
`|‖X x‖ - ‖X y‖| ≤ K * dist x y` for all `x, y : M`. -/
theorem exists_vectorField_norm_lipschitz
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ K > 0, ∀ x y : M, |‖X x‖ - ‖X y‖| ≤ K * dist x y := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- Local Lipschitz bound on a small normal ball around each `p : M`.
  have hloc : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ K_p ≥ (0 : ℝ),
      ∀ x ∈ U, ∀ y ∈ U, |‖X x‖ - ‖X y‖| ≤ K_p * dist x y := by
    intro p
    obtain ⟨R, hR, hnorm, hexp_b, hlog_b⟩ :=
      TauCeti.Manifold.exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) (M := M) p (c := 2)
        (by norm_num)
    let B : Set (TangentSpace I p) := Metric.ball 0 R
    let expP := TauCeti.Manifold.riemannianExp I M p
    let logP := TauCeti.Manifold.riemannianLog I M p B
    let V : TangentSpace I p → TangentSpace I p :=
      fun v ↦ mvfderiv I logP (expP v) (X (expP v))
    have hV_c1 : ContDiffOn ℝ 1 V B := by
      rw [← contMDiffOn_iff_contDiffOn]
      have hlogV : ContMDiffOn I 𝓘(ℝ, TangentSpace I p) 1
          (fun q ↦ mvfderiv I logP q (X q)) (expP '' B) :=
        hnorm.contMDiffOn_riemannianLog.contMDiffOn_mvfderiv_apply hnorm.isOpen_image
          hX.contMDiffOn (by simp)
      exact hlogV.comp ((TauCeti.Manifold.contMDiffOn_riemannianExp p).mono hnorm.subset_expDomain
        |>.of_le (by simp)) (fun v hv ↦ mem_image_of_mem expP hv)
    let K_ball : Set (TangentSpace I p) := Metric.closedBall 0 (R / 2)
    have hK_sub : K_ball ⊆ B := Metric.closedBall_subset_ball (by linarith)
    have hK_comp : IsCompact K_ball := isCompact_closedBall 0 (R / 2)
    have hK_conv : Convex ℝ K_ball := convex_closedBall 0 (R / 2)
    obtain ⟨M_V₀, hMV₀⟩ := hK_comp.exists_bound_of_continuousOn (hV_c1.continuousOn.mono hK_sub)
    let M_V : ℝ := max M_V₀ 0
    have hMV : ∀ v ∈ K_ball, ‖V v‖ ≤ M_V := fun v hv ↦ (hMV₀ v hv).trans (le_max_left _ _)
    obtain ⟨K_V, hKV_nonneg, hV_lip⟩ := exists_lipschitz_on_of_contDiffOn
      Metric.isOpen_ball hK_comp hK_conv hK_sub hV_c1
    have hG_c1 : ContDiffOn ℝ 1 (TauCeti.Manifold.riemannianExpPullbackMetric I M p) B :=
      (contDiffOn_riemannianExpPullbackMetric_ball p hnorm).of_le (by simp)
    obtain ⟨M_G, hMG_nonneg, hG_lip⟩ := exists_lipschitz_on_of_contDiffOn
      Metric.isOpen_ball hK_comp hK_conv hK_sub hG_c1
    have hnorm_q : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 (R / 4)) :=
      hnorm.ball (Metric.ball_subset_ball (by linarith)) (by positivity)
    let K_p : ℝ := 2 * (2 * K_V + M_G * M_V)
    refine ⟨expP '' Metric.ball 0 (R / 4), hnorm_q.isOpen_image, hnorm_q.self_mem_image,
      K_p, by positivity, ?_⟩
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
    have hv₁K : v₁ ∈ K_ball :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv₁)
    have hv₂K : v₂ ∈ K_ball :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hv₂)
    have hv₁B : v₁ ∈ B := hK_sub hv₁K
    have hv₂B : v₂ ∈ B := hK_sub hv₂K
    let L₁ : TangentSpace I p →L[ℝ] TangentSpace I (expP v₁) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I expP v₁
    let L₂ : TangentSpace I p →L[ℝ] TangentSpace I (expP v₂) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I expP v₂
    have hX₁ : X (expP v₁) = L₁ (V v₁) := by
      dsimp only [L₁, V]
      exact (DFunLike.congr_fun
        (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv₁B) (X (expP v₁))).symm
    have hX₂ : X (expP v₂) = L₂ (V v₂) := by
      dsimp only [L₂, V]
      exact (DFunLike.congr_fun
        (hnorm.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv₂B) (X (expP v₂))).symm
    rw [hX₁, hX₂]
    have hterm1 : |‖L₁ (V v₁)‖ - ‖L₁ (V v₂)‖| ≤ 2 * K_V * ‖v₁ - v₂‖ := by
      calc |‖L₁ (V v₁)‖ - ‖L₁ (V v₂)‖| ≤ ‖L₁ (V v₁) - L₁ (V v₂)‖ := abs_norm_sub_norm_le _ _
        _ = ‖L₁ (V v₁ - V v₂)‖ := by rw [← map_sub]
        _ ≤ 2 * ‖V v₁ - V v₂‖ := (hexp_b v₁ hv₁B _).2
        _ ≤ 2 * (K_V * ‖v₁ - v₂‖) := by gcongr; exact hV_lip v₁ hv₁K v₂ hv₂K
        _ = 2 * K_V * ‖v₁ - v₂‖ := by ring
    have hterm2 : |‖L₁ (V v₂)‖ - ‖L₂ (V v₂)‖| ≤ M_G * M_V * ‖v₁ - v₂‖ := by
      set a := V v₂
      by_cases ha : a = 0
      · simp only [ha, map_zero, norm_zero, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hMG_nonneg (le_max_right _ _)) (norm_nonneg _)
      · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hsum_ge : ‖a‖ ≤ ‖L₁ a‖ + ‖L₂ a‖ := by
          have h1 : 2⁻¹ * ‖a‖ ≤ ‖L₁ a‖ := (hexp_b v₁ hv₁B a).1
          have h2 : 2⁻¹ * ‖a‖ ≤ ‖L₂ a‖ := (hexp_b v₂ hv₂B a).1
          linarith
        have hsum_pos : 0 < ‖L₁ a‖ + ‖L₂ a‖ := hpos.trans_le hsum_ge
        let G := TauCeti.Manifold.riemannianExpPullbackMetric I M p
        have hsq : |‖L₁ a‖ ^ 2 - ‖L₂ a‖ ^ 2| ≤ M_G * ‖v₁ - v₂‖ * ‖a‖ ^ 2 := by
          have hG1 : G v₁ a a = ‖L₁ a‖ ^ 2 := by
            dsimp only [G, L₁, expP]
            rw [TauCeti.Manifold.riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq]
            rfl
          have hG2 : G v₂ a a = ‖L₂ a‖ ^ 2 := by
            dsimp only [G, L₂, expP]
            rw [TauCeti.Manifold.riemannianExpPullbackMetric_apply, real_inner_self_eq_norm_sq]
            rfl
          rw [← hG1, ← hG2]
          have hsub : G v₁ a a - G v₂ a a = ((G v₁ - G v₂) a) a := rfl
          rw [hsub]
          calc |((G v₁ - G v₂) a) a| = ‖((G v₁ - G v₂) a) a‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(G v₁ - G v₂) a‖ * ‖a‖ := ContinuousLinearMap.le_opNorm _ a
            _ ≤ (‖G v₁ - G v₂‖ * ‖a‖) * ‖a‖ := by
                gcongr
                exact ContinuousLinearMap.le_opNorm _ a
            _ = ‖G v₁ - G v₂‖ * ‖a‖ ^ 2 := by ring
            _ ≤ M_G * ‖v₁ - v₂‖ * ‖a‖ ^ 2 := by
                gcongr
                exact hG_lip v₁ hv₁K v₂ hv₂K
        have hfact : |‖L₁ a‖ ^ 2 - ‖L₂ a‖ ^ 2| = |‖L₁ a‖ - ‖L₂ a‖| * (‖L₁ a‖ + ‖L₂ a‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_pos hsum_pos, mul_comm]
        rw [hfact] at hsq
        have hdiv : |‖L₁ a‖ - ‖L₂ a‖| ≤ M_G * ‖v₁ - v₂‖ * ‖a‖ := by
          rw [← mul_le_mul_iff_left₀ hpos]
          calc |‖L₁ a‖ - ‖L₂ a‖| * ‖a‖ ≤ |‖L₁ a‖ - ‖L₂ a‖| * (‖L₁ a‖ + ‖L₂ a‖) :=
                mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
            _ ≤ M_G * ‖v₁ - v₂‖ * ‖a‖ ^ 2 := hsq
            _ = M_G * ‖v₁ - v₂‖ * ‖a‖ * ‖a‖ := by ring
        calc |‖L₁ a‖ - ‖L₂ a‖| ≤ M_G * ‖v₁ - v₂‖ * ‖a‖ := hdiv
          _ ≤ M_G * ‖v₁ - v₂‖ * M_V := by
              gcongr
              exact hMV v₂ hv₂K
          _ = M_G * M_V * ‖v₁ - v₂‖ := by ring
    have htri : |‖L₁ (V v₁)‖ - ‖L₂ (V v₂)‖| ≤ (2 * K_V + M_G * M_V) * ‖v₁ - v₂‖ := by
      have hsplit : ‖L₁ (V v₁)‖ - ‖L₂ (V v₂)‖ =
          (‖L₁ (V v₁)‖ - ‖L₁ (V v₂)‖) + (‖L₁ (V v₂)‖ - ‖L₂ (V v₂)‖) := by ring
      rw [hsplit]
      linarith [abs_add_le (‖L₁ (V v₁)‖ - ‖L₁ (V v₂)‖) (‖L₁ (V v₂)‖ - ‖L₂ (V v₂)‖)]
    have hdist := norm_riemannianLog_sub_le_mul_dist hnorm (by norm_num)
      (fun q hq w ↦ (hlog_b q hq w).2) hv₁ hv₂
    calc |‖L₁ (V v₁)‖ - ‖L₂ (V v₂)‖| ≤ (2 * K_V + M_G * M_V) * ‖v₁ - v₂‖ := htri
      _ ≤ (2 * K_V + M_G * M_V) * (2 * dist (expP v₁) (expP v₂)) := by
          exact mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = K_p * dist (expP v₁) (expP v₂) := by dsimp only [K_p]; ring
  choose U hUopen hpU K_loc hK_loc hU_lip using hloc
  obtain ⟨S_fin, hScov⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (c := fun p : S_fin ↦ U p.val) (fun p ↦ hUopen p.val)
    (fun x _ ↦ by
      obtain ⟨p, hpS, hxp⟩ := mem_iUnion₂.mp (hScov (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨p, hpS⟩, hxp⟩)
  have hXcont : Continuous (fun x : M ↦ ‖X x‖) :=
    Continuous.norm_bundle (b := id) (v := X) hX.continuous
  obtain ⟨B_X₀, hBX₀⟩ := isCompact_univ.exists_bound_of_continuousOn hXcont.continuousOn
  let B_X : ℝ := max B_X₀ 0
  have hBX : ∀ x : M, ‖X x‖ ≤ B_X := fun x ↦ by
    have h := hBX₀ x (mem_univ x)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  let K_sup : ℝ := S_fin.sum K_loc
  let K : ℝ := max K_sup (2 * B_X / δ) + 1
  have hKpos : 0 < K := by
    have h1 : 0 ≤ K_sup := Finset.sum_nonneg fun p _ ↦ hK_loc p
    have h2 : 0 ≤ max K_sup (2 * B_X / δ) := h1.trans (le_max_left _ _)
    linarith
  refine ⟨K, hKpos, fun x y ↦ ?_⟩
  by_cases hxy : dist x y < δ
  · obtain ⟨⟨p, hpS⟩, hball⟩ := hleb x (mem_univ x)
    have hxU : x ∈ U p := hball (Metric.mem_ball_self hδpos)
    have hyU : y ∈ U p := hball (by rwa [Metric.mem_ball, dist_comm])
    have hKp_le : K_loc p ≤ K := by
      have h1 : K_loc p ≤ K_sup := Finset.single_le_sum (fun q _ ↦ hK_loc q) hpS
      have h2 : K_sup ≤ max K_sup (2 * B_X / δ) := le_max_left _ _
      linarith
    exact (hU_lip p x hxU y hyU).trans (mul_le_mul_of_nonneg_right hKp_le dist_nonneg)
  · push Not at hxy
    have hbound : |‖X x‖ - ‖X y‖| ≤ 2 * B_X := by
      rw [abs_le]
      constructor <;> linarith [norm_nonneg (X x), norm_nonneg (X y), hBX x, hBX y]
    have hKge : 2 * B_X / δ ≤ K := by
      have h1 : 2 * B_X / δ ≤ max K_sup (2 * B_X / δ) := le_max_right _ _
      linarith
    calc |‖X x‖ - ‖X y‖| ≤ 2 * B_X := hbound
      _ = (2 * B_X / δ) * δ := by field_simp [hδpos.ne']
      _ ≤ K * dist x y := mul_le_mul hKge hxy hδpos.le hKpos.le

/-- **Uniform proportional speed-comparison radius.** For a `C¹` vector field `X` on a compact
boundaryless smooth Riemannian manifold `M`, there exists `c > 0` such that whenever `X x ≠ 0` and
`dist x y < c * ‖X x‖`, the speed at `y` satisfies `‖X x‖ / 2 ≤ ‖X y‖ ≤ 2 * ‖X x‖`. -/
theorem exists_vectorField_norm_ratio_radius
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    ∃ c > 0, ∀ x y : M, X x ≠ 0 → dist x y < c * ‖X x‖ →
      ‖X x‖ / 2 ≤ ‖X y‖ ∧ ‖X y‖ ≤ 2 * ‖X x‖ := by
  obtain ⟨K, hKpos, hKlip⟩ := exists_vectorField_norm_lipschitz (I := I) (M := M) X hX
  refine ⟨1 / (2 * K), by positivity, fun x y hx hdist ↦ ?_⟩
  have h1 : |‖X x‖ - ‖X y‖| ≤ ‖X x‖ / 2 := by
    calc |‖X x‖ - ‖X y‖| ≤ K * dist x y := hKlip x y
      _ ≤ K * (1 / (2 * K) * ‖X x‖) := mul_le_mul_of_nonneg_left hdist.le hKpos.le
      _ = ‖X x‖ / 2 := by field_simp [hKpos.ne']
  rw [abs_le] at h1
  constructor <;> linarith [norm_nonneg (X x)]

end FlowBounds

end Dynamics

end
