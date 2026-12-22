module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Analysis.Fourier.HalfRangeL4
import PaperLib.Geometry.Symplectic.RabinowitzChord.ChordGalerkinAction
import PaperLib.Topology.CompactOpen.Ascoli
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Hamiltonian Chords via Fourier--Galerkin Minimax Approximation

This module proves an existence theorem for $C^1$ Hamiltonian chords connecting two distinct
points $q_0 \ne q_1$ in a finite-dimensional real inner product space $E$ for any $C^1$
Hamiltonian $G : E \times E \to \mathbb{R}$ satisfying quadratic fiber growth, Euler
coercivity, and fiber/base gradient bounds. Building on the finite-dimensional Galerkin critical
points from `PaperLib.Geometry.Symplectic.RabinowitzChord.ChordGalerkinAction`, we derive
truncation-independent $H^1$ and $C^{0, 1/2}$ bounds via the half-range Fourier $L^4$ inequality,
extract a uniformly convergent subsequence by Arzelà--Ascoli, and pass to the limit in the
Fourier--Galerkin mode equations to recover the Hamiltonian ODEs.

## Main Results

* `RabinowitzFloer.exists_hamiltonianChord_of_quadraticFiberBounds`: existence of a $C^1$
  Hamiltonian chord $(q, p) : [0, 1] \to E \times E$ with $q(0) = q_0$, $q(1) = q_1$,
  $q'(t) = \nabla_p G(q(t), p(t))$, and $p'(t) = -\nabla_q G(q(t), p(t))$.
-/

public section

namespace RabinowitzFloer

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-! ### Mode equations, uniform `H¹` bounds, and Hölder estimates -/

section UniformBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma inner_intervalIntegral_eq {f : ℝ → E} (hf : Continuous f) (e : E) :
    ⟪∫ t in (0 : ℝ)..1, f t, e⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪f t, e⟫_ℝ := by
  rw [real_inner_comm]
  change innerSL ℝ e (∫ t in (0 : ℝ)..1, f t) = _
  rw [← (innerSL ℝ e).intervalIntegral_comp_comm (hf.intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [innerSL_apply_apply, real_inner_comm]

private lemma sum_Icc_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ i ∈ Finset.range N, f (i + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩
      omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩, by omega⟩)
    (fun k hk ↦ by rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩; congr 1; omega)

private lemma continuous_sum_finset {X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] {ι : Type*} (s : Finset ι) {f : ι → X → F}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hadd : Continuous fun x ↦ f a x + ∑ i ∈ s, f i x :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using hadd

private lemma gal_critPt_modeA
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ)
    {u : GalV E N} (hcrit : fderiv ℝ (galAction G q₀ q₁ α N) u = 0)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ((1 / 2 : ℝ) * (k : ℝ) * Real.pi) • galB α N u k =
      ∫ t in (0 : ℝ)..1,
        Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t) := by
  refine ext_inner_right ℝ fun e ↦ ?_
  set δ := galPureA α N (fun j ↦ if j = k then e else 0)
  have h0 : fderiv ℝ (galAction G q₀ q₁ α N) u δ = 0 := by rw [hcrit]; rfl
  rw [fderiv_galAction_galPureA hG_cd] at h0
  have hsin : ∀ t, MeasureTheory.sinePoly N (galA N δ) t = Real.sin (k * Real.pi * t) • e := by
    intro t; rw [MeasureTheory.sinePoly_apply, Finset.sum_eq_single k]
    · rw [galA_galPureA_of_mem α hk]; simp
    · intro j hj hjk; rw [galA_galPureA_of_mem α hj]; simp [hjk]
    · intro hnk; exact absurd hk hnk
  have hsum : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * Real.pi * ⟪galB α N u j, if j = k then e else 0⟫_ℝ =
      (k : ℝ) * Real.pi * ⟪galB α N u k, e⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnk; exact absurd hk hnk
  have hcont : Continuous fun t : ℝ ↦
      Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (k * Real.pi * t)).smul
      ((continuous_gradQ hG_cd).comp ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u)))
  have hint_eq :
      ∫ t in (0 : ℝ)..1,
        fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t) (MeasureTheory.sinePoly N (galA N δ) t, 0) =
      ⟪∫ t in (0 : ℝ)..1,
        Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t), e⟫_ℝ := by
    rw [inner_intervalIntegral_eq hcont e]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hsin t, show (Real.sin (k * Real.pi * t) • e, (0 : E)) =
      Real.sin (k * Real.pi * t) • (e, (0 : E)) from by simp, map_smul, ← inner_gradQ,
      real_inner_smul_left, smul_eq_mul]
  rw [hsum, hint_eq] at h0; rw [real_inner_smul_left]; linarith

private lemma gal_critPt_modeB0
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ)
    {u : GalV E N} (hcrit : fderiv ℝ (galAction G q₀ q₁ α N) u = 0) :
    q₁ - q₀ = ∫ t in (0 : ℝ)..1, gradP G (galQ q₀ q₁ N u t, galP α N u t) := by
  refine ext_inner_right ℝ fun e ↦ ?_
  set δ := galPureB N e (fun _ ↦ 0)
  have h0 : fderiv ℝ (galAction G q₀ q₁ α N) u δ = 0 := by rw [hcrit]; rfl
  rw [fderiv_galAction_galPureB hG_cd] at h0
  have hcos : ∀ t, MeasureTheory.cosinePoly N (galB α N δ) t = e := fun t ↦ by
    rw [MeasureTheory.cosinePoly_apply, Finset.sum_eq_single 0]
    · dsimp only [δ]; rw [galB_galPureB_zero]; simp
    · intro j hj hj0
      dsimp only [δ]
      rw [galB_galPureB_of_mem α (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩), smul_zero]
    · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0'
  have hcont : Continuous fun t : ℝ ↦ gradP G (galQ q₀ q₁ N u t, galP α N u t) :=
    (continuous_gradP hG_cd).comp ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u))
  have hint_eq :
      ∫ t in (0 : ℝ)..1,
        fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (0, MeasureTheory.cosinePoly N (galB α N δ) t) =
      ⟪∫ t in (0 : ℝ)..1, gradP G (galQ q₀ q₁ N u t, galP α N u t), e⟫_ℝ := by
    rw [inner_intervalIntegral_eq hcont e]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [hcos t, ← inner_gradP]
  simp only [inner_zero_left, mul_zero, Finset.sum_const_zero, add_zero] at h0
  rw [hint_eq, real_inner_comm (q₁ - q₀) e] at h0; linarith

private lemma gal_critPt_modeB
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ)
    {u : GalV E N} (hcrit : fderiv ℝ (galAction G q₀ q₁ α N) u = 0)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ((1 / 2 : ℝ) * (k : ℝ) * Real.pi) • galA N u k =
      ∫ t in (0 : ℝ)..1,
        Real.cos (k * Real.pi * t) • gradP G (galQ q₀ q₁ N u t, galP α N u t) := by
  refine ext_inner_right ℝ fun e ↦ ?_
  set δ := galPureB N 0 (fun j ↦ if j = k then e else 0)
  have h0 : fderiv ℝ (galAction G q₀ q₁ α N) u δ = 0 := by rw [hcrit]; rfl
  rw [fderiv_galAction_galPureB hG_cd, inner_zero_left, zero_add] at h0
  have hcos : ∀ t, MeasureTheory.cosinePoly N (galB α N δ) t = Real.cos (k * Real.pi * t) • e := by
    intro t
    have hk_range : k ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    rw [MeasureTheory.cosinePoly_apply, Finset.sum_eq_single k]
    · dsimp only [δ]; rw [galB_galPureB_of_mem α hk]; simp
    · intro j hj hjk
      dsimp only [δ]
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [galB_galPureB_zero, smul_zero]
      · rw [galB_galPureB_of_mem α (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0,
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)]; simp [hjk]
    · intro hnk; exact absurd hk_range hnk
  have hsum : ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * Real.pi * ⟪if j = k then e else 0, galA N u j⟫_ℝ =
      (k : ℝ) * Real.pi * ⟪e, galA N u k⟫_ℝ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnk; exact absurd hk hnk
  have hcont : Continuous fun t : ℝ ↦
      Real.cos (k * Real.pi * t) • gradP G (galQ q₀ q₁ N u t, galP α N u t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (k * Real.pi * t)).smul
      ((continuous_gradP hG_cd).comp ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u)))
  have hint_eq :
      ∫ t in (0 : ℝ)..1,
        fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (0, MeasureTheory.cosinePoly N (galB α N δ) t) =
      ⟪∫ t in (0 : ℝ)..1,
        Real.cos (k * Real.pi * t) • gradP G (galQ q₀ q₁ N u t, galP α N u t), e⟫_ℝ := by
    rw [inner_intervalIntegral_eq hcont e]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hcos t, show ((0 : E), Real.cos (k * Real.pi * t) • e) =
      Real.cos (k * Real.pi * t) • ((0 : E), e) from by simp, map_smul, ← inner_gradP,
      real_inner_smul_left, smul_eq_mul]
  rw [hsum, hint_eq, real_inner_comm (galA N u k) e] at h0; rw [real_inner_smul_left]; linarith

private lemma norm_sub_le_sqrt_of_integral_deriv_sq_le
    {f f' : ℝ → E} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {K : ℝ} (hK : 0 ≤ K) (hbd : ∫ t in (0 : ℝ)..1, ‖f' t‖ ^ 2 ≤ K)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖f t - f s‖ ≤ Real.sqrt (K + 1) * Real.sqrt |t - s| := by
  have hle : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      ‖f b - f a‖ ≤ Real.sqrt (K + 1) * Real.sqrt (b - a) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hftc : ∫ x in a..b, f' x = f b - f a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf x) (hf'.intervalIntegrable a b)
    have hnorm : ‖f b - f a‖ ≤ ∫ x in a..b, ‖f' x‖ := by
      rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hab
    have hsub_int : ∫ x in a..b, ‖f' x‖ ^ 2 ≤ K := by
      have h0a : 0 ≤ ∫ x in (0 : ℝ)..a, ‖f' x‖ ^ 2 :=
        intervalIntegral.integral_nonneg ha.1 fun _ _ ↦ sq_nonneg _
      have hb1 : 0 ≤ ∫ x in b..1, ‖f' x‖ ^ 2 :=
        intervalIntegral.integral_nonneg hb.2 fun _ _ ↦ sq_nonneg _
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun x ↦ ‖f' x‖ ^ 2)
        ((hf'.norm.pow 2).intervalIntegrable 0 a) ((hf'.norm.pow 2).intervalIntegrable a b)
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun x ↦ ‖f' x‖ ^ 2)
        ((hf'.norm.pow 2).intervalIntegrable 0 b) ((hf'.norm.pow 2).intervalIntegrable b 1)
      linarith
    set lam : ℝ := Real.sqrt ((K + 1) / (b - a))
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hlt))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      (f := fun x ↦ ‖f' x‖) (g := fun x ↦ (1 / 2 : ℝ) * lam + (1 / (2 * lam)) * ‖f' x‖ ^ 2)
      (hf'.norm.intervalIntegrable a b)
      ((continuous_const.add (continuous_const.mul (hf'.norm.pow 2))).intervalIntegrable a b)
      fun x _ ↦ by
        have hsq : 0 ≤ (1 / (2 * lam)) * (‖f' x‖ - lam) ^ 2 := by positivity
        have hlam0 : lam ≠ 0 := hlam_pos.ne'
        have hid : (1 / (2 * lam)) * (‖f' x‖ - lam) ^ 2 =
            (1 / (2 * lam)) * ‖f' x‖ ^ 2 - ‖f' x‖ + (1 / 2 : ℝ) * lam := by field_simp; ring
        linarith
    rw [intervalIntegral.integral_add (f := fun _ ↦ (1 / 2 : ℝ) * lam)
      (g := fun x ↦ (1 / (2 * lam)) * ‖f' x‖ ^ 2) intervalIntegrable_const
      ((continuous_const.mul (hf'.norm.pow 2)).intervalIntegrable a b),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hmono
    have hstep : ‖f b - f a‖ ≤ (b - a) * ((1 / 2 : ℝ) * lam) + (1 / (2 * lam)) * (K + 1) := by
      have hpos : 0 ≤ 1 / (2 * lam) := by positivity
      nlinarith
    have heq : (b - a) * ((1 / 2 : ℝ) * lam) + (1 / (2 * lam)) * (K + 1) =
        Real.sqrt (K + 1) * Real.sqrt (b - a) := by
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hK1 : 0 < K + 1 := by linarith
      have hsba0 : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hba).ne'
      have hsK0 : Real.sqrt (K + 1) ≠ 0 := (Real.sqrt_pos.mpr hK1).ne'
      rw [show lam = Real.sqrt (K + 1) / Real.sqrt (b - a) from Real.sqrt_div (by linarith) (b - a)]
      field_simp; nlinarith [Real.sq_sqrt hba.le, Real.sq_sqrt hK1.le]
    linarith
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle hs ht hst
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle ht hs hts

private lemma gal_critPt_uniform_bounds
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G)
    {cLo C₀ C₁ C₂ M : ℝ}
    (hcLo : 0 < cLo) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hM : 0 ≤ M)
    (hG_euler : ∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ fderiv ℝ G (q, p) (0, p) - G (q, p))
    (hG_dp : ∀ q p δp : E, |fderiv ℝ G (q, p) (0, δp)| ≤ C₁ * ‖p‖ * ‖δp‖)
    (hG_dq : ∀ q p δq : E, |fderiv ℝ G (q, p) (δq, 0)| ≤ C₂ * ‖p‖ ^ 2 * ‖δq‖)
    (q₀ q₁ : E) (α : ℝ) :
    ∃ (Kq Kp Rbd : ℝ), 0 ≤ Kq ∧ 0 ≤ Kp ∧ 0 ≤ Rbd ∧
      ∀ (N : ℕ) (u : GalV E N),
        fderiv ℝ (galAction G q₀ q₁ α N) u = 0 → galAction G q₀ q₁ α N u ≤ M →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖galQ q₀ q₁ N u t - galQ q₀ q₁ N u s‖ ≤ Real.sqrt (Kq + 1) * Real.sqrt |t - s| ∧
          ‖galP α N u t - galP α N u s‖ ≤ Real.sqrt (Kp + 1) * Real.sqrt |t - s|) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(galQ q₀ q₁ N u t, galP α N u t)‖ ≤ Rbd) := by
  obtain ⟨C4, hC4_pos, hL4⟩ := MeasureTheory.integral_norm_cosinePoly_pow_four_le
  set K₀ : ℝ := (M + C₀) / cLo
  have hK₀ : 0 ≤ K₀ := by positivity
  set Kq : ℝ := 2 * ‖q₁ - q₀‖ ^ 2 + 2 * C₁ ^ 2 * K₀
  have hKq : 0 ≤ Kq := by positivity
  set B : ℝ := max (Real.sqrt K₀) (2 * C₂ * K₀ / Real.pi)
  have hB : 0 ≤ B := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  set Kp : ℝ := C₂ ^ 2 * (C4 * B ^ 4)
  have hKp : 0 ≤ Kp := by positivity
  set Rbd : ℝ := max (‖q₀‖ + Real.sqrt (Kq + 1)) (Real.sqrt (Kp + 1) + (1 + K₀) / 2)
  refine ⟨Kq, Kp, Rbd, hKq, hKp, le_trans (by positivity) (le_max_left _ _),
    fun N u hcrit hact ↦ ?_⟩
  have hL2_p : ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 ≤ K₀ := by
    have ⟨heul, _⟩ := gal_euler_test_le hG_cd hG_euler q₀ q₁ α N u
    rw [hcrit, zero_apply, sub_zero] at heul
    exact (le_div_iff₀ hcLo).mpr (by nlinarith)
  have hL2_q' : ∫ t in (0 : ℝ)..1, ‖galQDeriv q₀ q₁ N u t‖ ^ 2 ≤ Kq := by
    have ⟨hqd, _⟩ := gal_qDeriv_test_le hG_cd hG_dp q₀ q₁ α N u
    rw [hcrit, zero_apply, zero_add] at hqd
    rw [galQDeriv_eq_cosinePoly, MeasureTheory.integral_norm_sq_cosinePoly]
    simp only [↓reduceIte]
    have hsum : ∑ k ∈ Finset.Icc 1 N,
        ‖if k = 0 then q₁ - q₀
          else if k ∈ Finset.Icc 1 N then ((k : ℝ) * Real.pi) • galA N u k else 0‖ ^ 2 =
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
      simp only [hk0, hk, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsum]; have hC1sq : 0 ≤ C₁ ^ 2 := sq_nonneg C₁
    dsimp [Kq]; nlinarith [sq_nonneg ‖q₁ - q₀‖]
  have hb0_le : ‖galB α N u 0‖ ≤ B := by
    have hsq : ‖galB α N u 0‖ ^ 2 ≤ K₀ := by
      have hL2 : ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 =
          ‖galB α N u 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2 := by
        rw [galP_def]; exact MeasureTheory.integral_norm_sq_cosinePoly N (galB α N u)
      have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    exact ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)).trans
      (le_max_left _ _)
  have hbk_le : ∀ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ≤ B / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hnorm := congrArg (‖·‖) (gal_critPt_modeA hG_cd q₀ q₁ α N hcrit hk)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hnorm
    have hgrad_bd : ∀ t : ℝ,
        ‖Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t)‖ ≤
        C₂ * ‖galP α N u t‖ ^ 2 := fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have hgq : ‖gradQ G (galQ q₀ q₁ N u t, galP α N u t)‖ ≤ C₂ * ‖galP α N u t‖ ^ 2 := by
        rw [gradQ_apply, (InnerProductSpace.toDual ℝ E).symm.norm_map]
        exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δq ↦ by
          simpa [Real.norm_eq_abs] using hG_dq (galQ q₀ q₁ N u t) (galP α N u t) δq
      exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)).trans
        (by simpa using hgq)
    have hint_bd :
        ‖∫ t in (0 : ℝ)..1,
          Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t)‖ ≤ C₂ * K₀ := by
      have hcont_sm : Continuous fun t : ℝ ↦
          Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t) :=
        (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (k * Real.pi * t)).smul
          ((continuous_gradQ hG_cd).comp
            ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u)))
      have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (f := fun t ↦ ‖Real.sin (k * Real.pi * t) • gradQ G (galQ q₀ q₁ N u t, galP α N u t)‖)
        (g := fun t ↦ C₂ * ‖galP α N u t‖ ^ 2)
        (hcont_sm.norm.intervalIntegrable 0 1)
        ((continuous_const.mul ((continuous_galP α N u).norm.pow 2)).intervalIntegrable 0 1)
        (fun t _ ↦ hgrad_bd t)
      rw [intervalIntegral.integral_const_mul] at h2
      exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        (h2.trans (mul_le_mul_of_nonneg_left hL2_p hC₂))
    have hle1 : ‖galB α N u k‖ ≤ (2 * C₂ * K₀ / Real.pi) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; exact (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    exact hle1.trans (div_le_div_of_nonneg_right (le_max_right _ _) hk_pos.le)
  have hL4_p : ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 4 ≤ C4 * B ^ 4 := by
    rw [galP_def]; exact hL4 N (galB α N u) hB hb0_le hbk_le
  let p' : ℝ → E := fun t ↦
    ∑ k ∈ Finset.range (N + 1),
      (-((k : ℝ) * Real.pi * Real.sin (k * Real.pi * t))) • galB α N u k
  have hp'_deriv : ∀ t, HasDerivAt (galP α N u) (p' t) t := by
    rw [galP_def]; exact MeasureTheory.hasDerivAt_cosinePoly N (galB α N u)
  have hp'_cont : Continuous p' := continuous_sum_finset _ fun _ _ ↦ by fun_prop
  have hL2_p' : ∫ t in (0 : ℝ)..1, ‖p' t‖ ^ 2 ≤ Kp := by
    set δ := galPureA α N (fun k ↦ ((k : ℝ) * Real.pi) • galB α N u k)
    have h0 : fderiv ℝ (galAction G q₀ q₁ α N) u δ = 0 := by rw [hcrit]; rfl
    rw [fderiv_galAction_galPureA hG_cd] at h0
    have hsin_eq : ∀ t, MeasureTheory.sinePoly N (galA N δ) t = -p' t := fun t ↦ by
      simp only [p', MeasureTheory.sinePoly_apply]
      rw [Finset.sum_range_succ']
      simp only [CharP.cast_eq_zero, zero_mul, neg_zero, zero_smul, add_zero,
        ← Finset.sum_neg_distrib, sum_Icc_eq_sum_range_succ]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [galA_galPureA_of_mem α
        (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩),
        neg_smul, neg_neg, smul_smul]
      congr 1; ring
    have hnorm_p' : ∫ t in (0 : ℝ)..1, ‖p' t‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galB α N u k‖ ^ 2 := by
      rw [show (fun t ↦ ‖p' t‖ ^ 2) = fun t ↦ ‖MeasureTheory.sinePoly N (galA N δ) t‖ ^ 2 from by
        ext t; rw [hsin_eq t, norm_neg], MeasureTheory.integral_norm_sq_sinePoly]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [galA_galPureA_of_mem α hk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 N,
        (k : ℝ) * Real.pi * ⟪galB α N u k, ((k : ℝ) * Real.pi) • galB α N u k⟫_ℝ =
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galB α N u k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hsum_eq] at h0
    have hc1 : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * ‖p' t‖ ^ 2 :=
      continuous_const.mul (hp'_cont.norm.pow 2)
    have hc2 : Continuous fun t : ℝ ↦ (C₂ ^ 2 / 2) * ‖galP α N u t‖ ^ 4 :=
      continuous_const.mul ((continuous_galP α N u).norm.pow 4)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (f := fun t ↦ fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
        (MeasureTheory.sinePoly N (galA N δ) t, 0))
      (g := fun t ↦ (1 / 2 : ℝ) * ‖p' t‖ ^ 2 + (C₂ ^ 2 / 2) * ‖galP α N u t‖ ^ 4)
      ((((hG_cd.continuous_fderiv one_ne_zero).comp
        ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u))).clm_apply
        ((MeasureTheory.continuous_sinePoly N _).prodMk continuous_const)).intervalIntegrable 0 1)
      ((hc1.add hc2).intervalIntegrable 0 1) fun t _ ↦ by
        rw [hsin_eq t]
        have h1 := (le_abs_self _).trans (hG_dq (galQ q₀ q₁ N u t) (galP α N u t) (-p' t))
        rw [norm_neg] at h1
        have hsq : 0 ≤ (1 / 2 : ℝ) * (‖p' t‖ - C₂ * ‖galP α N u t‖ ^ 2) ^ 2 := by positivity
        nlinarith
    rw [intervalIntegral.integral_add (f := fun t ↦ (1 / 2 : ℝ) * ‖p' t‖ ^ 2)
      (g := fun t ↦ (C₂ ^ 2 / 2) * ‖galP α N u t‖ ^ 4)
      (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hC2sq : 0 ≤ C₂ ^ 2 := sq_nonneg C₂
    dsimp [Kp]; nlinarith
  have hHolderQ := fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
    norm_sub_le_sqrt_of_integral_deriv_sq_le
      (hasDerivAt_galQ q₀ q₁ N u) (continuous_galQDeriv q₀ q₁ N u) hKq hL2_q' hs ht
  have hHolderP := fun (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
    norm_sub_le_sqrt_of_integral_deriv_sq_le hp'_deriv hp'_cont hKp hL2_p' hs ht
  refine ⟨fun s hs t ht ↦ ⟨hHolderQ s hs t ht, hHolderP s hs t ht⟩, fun t ht ↦ ?_⟩
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have hq0 := hHolderQ 0 ⟨le_refl 0, zero_le_one⟩ t ht
    have habs : Real.sqrt |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]; exact (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one
    have htri : ‖galQ q₀ q₁ N u t‖ ≤ ‖q₀‖ + ‖galQ q₀ q₁ N u t - galQ q₀ q₁ N u 0‖ := by
      simpa [galQ_zero] using norm_add_le (galQ q₀ q₁ N u 0) (galQ q₀ q₁ N u t - galQ q₀ q₁ N u 0)
    exact (htri.trans (by nlinarith [Real.sqrt_nonneg (Kq + 1)])).trans (le_max_left _ _)
  · have hid : galP α N u t =
        (∫ s in (0 : ℝ)..1, (galP α N u t - galP α N u s)) + ∫ s in (0 : ℝ)..1, galP α N u s := by
      rw [← intervalIntegral.integral_add (f := fun s ↦ galP α N u t - galP α N u s)
        (g := galP α N u) ((continuous_const.sub (continuous_galP α N u)).intervalIntegrable 0 1)
        ((continuous_galP α N u).intervalIntegrable 0 1)]
      simp
    have h1 : ‖∫ s in (0 : ℝ)..1, (galP α N u t - galP α N u s)‖ ≤ Real.sqrt (Kp + 1) := by
      have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (f := fun s ↦ ‖galP α N u t - galP α N u s‖) (g := fun _ ↦ Real.sqrt (Kp + 1))
        ((continuous_const.sub (continuous_galP α N u)).norm.intervalIntegrable 0 1)
        intervalIntegrable_const fun s hs ↦ by
          have h := hHolderP s hs t ht
          have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
          have habs : Real.sqrt |t - s| ≤ 1 := (Real.sqrt_le_sqrt hts).trans_eq Real.sqrt_one
          nlinarith [Real.sqrt_nonneg (Kp + 1)]
      simpa using (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans hb
    have h2 : ‖∫ s in (0 : ℝ)..1, galP α N u s‖ ≤ (1 + K₀) / 2 := by
      have hb := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (f := fun s ↦ ‖galP α N u s‖) (g := fun s ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖galP α N u s‖ ^ 2)
        ((continuous_galP α N u).norm.intervalIntegrable 0 1)
        ((continuous_const.add (continuous_const.mul ((continuous_galP α N u).norm.pow 2)))
          |>.intervalIntegrable 0 1)
        fun s _ ↦ by nlinarith [sq_nonneg (‖galP α N u s‖ - 1)]
      rw [intervalIntegral.integral_add (f := fun _ ↦ (1 / 2 : ℝ))
        (g := fun s ↦ (1 / 2 : ℝ) * ‖galP α N u s‖ ^ 2) intervalIntegrable_const
        ((continuous_const.mul ((continuous_galP α N u).norm.pow 2)).intervalIntegrable 0 1),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hb
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
        (f := galP α N u)
      linarith
    have htri := norm_add_le (∫ s in (0 : ℝ)..1, (galP α N u t - galP α N u s))
      (∫ s in (0 : ℝ)..1, galP α N u s)
    rw [← hid] at htri
    exact (htri.trans (add_le_add h1 h2)).trans (le_max_right _ _)

end UniformBounds

/-! ### Uniform-limit integral convergence and integration by parts -/

section LimitHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma tendstoUniformlyOn_comp_closedBall [FiniteDimensional ℝ E]
    {zSeq : ℕ → ℝ → E × E} {zLim : ℝ → E × E} {φ : E × E → E} {Rbd : ℝ}
    (hφ : Continuous φ) (hunif : TendstoUniformlyOn zSeq zLim atTop (Set.Icc 0 1))
    (hS : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, zSeq n t ∈ Metric.closedBall (0 : E × E) Rbd) :
    TendstoUniformlyOn (fun n t ↦ φ (zSeq n t)) (fun t ↦ φ (zLim t)) atTop (Set.Icc 0 1) := by
  have hS_lim : ∀ t ∈ Set.Icc (0 : ℝ) 1, zLim t ∈ Metric.closedBall (0 : E × E) Rbd := fun t ht ↦
    Metric.isClosed_closedBall.mem_of_tendsto (hunif.tendsto_at ht)
      (Eventually.of_forall fun n ↦ hS n t ht)
  have huc := (isCompact_closedBall (0 : E × E) Rbd).uniformContinuousOn_of_continuous
    hφ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε; obtain ⟨δ, hδ, hδ_uc⟩ := huc ε hε
  filter_upwards [hunif δ hδ] with n hn t ht
  exact hδ_uc (zLim t) (hS_lim t ht) (zSeq n t) (hS n t ht) (hn t ht)

omit [CompleteSpace E] in
private lemma tendsto_intervalIntegral_smul_of_tendstoUniformlyOn
    {f : ℕ → ℝ → E} {g : ℝ → E} {w : ℝ → ℝ}
    (hf_cont : ∀ n, ContinuousOn (f n) (Set.Icc 0 1)) (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hw_cont : Continuous w) (hw_bd : ∀ t, |w t| ≤ 1)
    (hunif : TendstoUniformlyOn f g atTop (Set.Icc 0 1)) :
    Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1, w t • f n t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, w t • g t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    (f := fun t ↦ w t • f n t) (g := fun t ↦ w t • g t)
    ((hw_cont.continuousOn.smul (hf_cont n)).intervalIntegrable_of_Icc zero_le_one)
    ((hw_cont.continuousOn.smul hg_cont).intervalIntegrable_of_Icc zero_le_one)]
  have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
    (f := fun t ↦ w t • f n t - w t • g t)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (f := fun t ↦ ‖w t • f n t - w t • g t‖) (g := fun _ ↦ ε / 2)
    (((hw_cont.continuousOn.smul (hf_cont n)).sub (hw_cont.continuousOn.smul hg_cont)).norm
      |>.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const fun t ht ↦ by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      have hd : ‖f n t - g t‖ < ε / 2 := by rw [← dist_eq_norm, dist_comm]; exact hN₀ n hn t ht
      exact (mul_le_mul_of_nonneg_right (hw_bd t) (norm_nonneg _)).trans (by linarith)
  have h3 : (∫ _ in (0 : ℝ)..1, ε / 2) = ε / 2 := by simp
  linarith

omit [CompleteSpace E] in
private lemma integral_smul_sub_eq_zero {w : ℝ → ℝ} {f g : ℝ → E}
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g)
    (heq : ∫ t in (0 : ℝ)..1, w t • f t = ∫ t in (0 : ℝ)..1, w t • g t) :
    ∫ t in (0 : ℝ)..1, w t • (f t - g t) = 0 := by
  rw [intervalIntegral.integral_congr fun t _ ↦ smul_sub (w t) (f t) (g t),
    intervalIntegral.integral_sub (f := fun t ↦ w t • f t) (g := fun t ↦ w t • g t)
      ((hw.smul hf).intervalIntegrable 0 1) ((hw.smul hg).intervalIntegrable 0 1),
    heq, sub_self]

private lemma ibp_sin_integral {g : ℝ → E} (hg : Continuous g) (k : ℕ) :
    let F : ℝ → E := fun t ↦ -∫ s in (0 : ℝ)..t, g s
    ((k : ℝ) * Real.pi) • ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • F t =
      ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • g t := by
  intro F
  have hF_deriv : ∀ t, HasDerivAt F (-g t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).neg
  have hF_cont : Continuous F :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0).neg
  have hprod : ∀ t, HasDerivAt (fun s ↦ Real.sin (k * Real.pi * s) • F s)
      (Real.sin (k * Real.pi * t) • (-g t) +
        (((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * t)) • F t) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (k * Real.pi * s))
        (((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * t)) t := by
      have h1 := (Real.hasDerivAt_sin ((k : ℝ) * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi))
      exact h1.congr_deriv (by ring)
    exact hs.smul (hF_deriv t)
  have hc1 : Continuous fun t : ℝ ↦ Real.sin (k * Real.pi * t) • (-g t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (k * Real.pi * t)).smul hg.neg
  have hc2 : Continuous fun t : ℝ ↦ (((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * t)) • F t :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * t)).smul
      hF_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ ↦ hprod t) ((hc1.add hc2).intervalIntegrable 0 1)
  have hbdry : Real.sin (k * Real.pi * 1) • F 1 - Real.sin (k * Real.pi * 0) • F 0 = 0 := by
    simp [Real.sin_nat_mul_pi]
  rw [hbdry, intervalIntegral.integral_add (f := fun t ↦ Real.sin (k * Real.pi * t) • (-g t))
    (g := fun t ↦ (((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * t)) • F t)
    (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)] at hftc
  have h1 : ∫ t in (0 : ℝ)..1, (((k : ℝ) * Real.pi) * Real.cos (k * Real.pi * t)) • F t =
      ((k : ℝ) * Real.pi) • ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • F t := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_smul]
  have h2 : ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • (-g t) =
      -(∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • g t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp [smul_neg]
  rw [h1, h2] at hftc
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hftc)

private lemma ibp_cos_hasDerivAt {f f' : ℝ → E}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') (k : ℕ) :
    ((k : ℝ) * Real.pi) • ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • f t =
      (f 0 - Real.cos (k * Real.pi) • f 1) +
        ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • f' t := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hprod : ∀ t, HasDerivAt (fun s ↦ Real.cos (k * Real.pi * s) • f s)
      (Real.cos (k * Real.pi * t) • f' t +
        (-(((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * t))) • f t) t := fun t ↦ by
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (k * Real.pi * s))
        (-(((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * t))) t := by
      have h1 := (Real.hasDerivAt_cos ((k : ℝ) * Real.pi * t)).comp t
        ((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi))
      exact h1.congr_deriv (by ring)
    exact hc.smul (hf t)
  have hc1 : Continuous fun t : ℝ ↦ Real.cos (k * Real.pi * t) • f' t :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (k * Real.pi * t)).smul hf'
  have hc2 : Continuous fun t : ℝ ↦ (-(((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * t))) • f t :=
    (by fun_prop : Continuous fun t : ℝ ↦ -(((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * t))).smul
      hf_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ ↦ hprod t) ((hc1.add hc2).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (f := fun t ↦ Real.cos (k * Real.pi * t) • f' t)
    (g := fun t ↦ (-(((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * t))) • f t)
    (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)] at hftc
  have h1 : ∫ t in (0 : ℝ)..1, (-(((k : ℝ) * Real.pi) * Real.sin (k * Real.pi * t))) • f t =
      -(((k : ℝ) * Real.pi) • ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • f t) := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [neg_smul, smul_smul]
  have hbdry : Real.cos (k * Real.pi * 1) • f 1 - Real.cos (k * Real.pi * 0) • f 0 =
      Real.cos (k * Real.pi) • f 1 - f 0 := by simp
  rw [h1, hbdry] at hftc
  have hsub := sub_eq_zero.mpr hftc
  exact eq_of_sub_eq_zero (by rw [← neg_eq_zero] at hsub; abel_nf at hsub ⊢; exact hsub)

end LimitHelpers

/-! ### Main Theorem -/

/-- **Existence of a $C^1$ Hamiltonian chord under quadratic fiber bounds**:
for any $C^1$ Hamiltonian $G : E \times E \to \mathbb{R}$ on a finite-dimensional real inner
product space $E$ satisfying quadratic fiber growth, Euler coercivity, and fiber/base gradient
bounds, and any distinct endpoints $q_0 \ne q_1 \in E$, there exists a $C^1$ Hamiltonian chord
$(q, p) : [0, 1] \to E \times E$ with $q(0) = q_0$, $q(1) = q_1$,
$q'(t) = \nabla_p G(q(t), p(t))$, and $p'(t) = -\nabla_q G(q(t), p(t))$. -/
theorem exists_hamiltonianChord_of_quadraticFiberBounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G)
    {cLo cHi C₀ C₁ C₂ : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hG_upper : ∀ q p : E, G (q, p) ≤ cHi * ‖p‖ ^ 2)
    (hG_lower : ∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ G (q, p))
    (hG_euler : ∀ q p : E,
      cLo * ‖p‖ ^ 2 - C₀ ≤ fderiv ℝ G (q, p) (0, p) - G (q, p))
    (hG_dp : ∀ q p δp : E, |fderiv ℝ G (q, p) (0, δp)| ≤ C₁ * ‖p‖ * ‖δp‖)
    (hG_dq : ∀ q p δq : E, |fderiv ℝ G (q, p) (δq, 0)| ≤ C₂ * ‖p‖ ^ 2 * ‖δq‖)
    {q₀ q₁ : E} (hq : q₀ ≠ q₁) :
    ∃ (q p : ℝ → E),
      ContinuousOn q (Set.Icc 0 1) ∧ ContinuousOn p (Set.Icc 0 1) ∧
      q 0 = q₀ ∧ q 1 = q₁ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt q ((InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ G (q t, p t)).comp (ContinuousLinearMap.inr ℝ E E)))
          (Set.Icc 0 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt p (-((InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ G (q t, p t)).comp (ContinuousLinearMap.inl ℝ E E))))
          (Set.Icc 0 1) t) := by
  let α : ℝ := 1 / (2 * cHi)
  let m : ℝ := (1 / (4 * cHi)) * ‖q₁ - q₀‖ ^ 2
  let M : ℝ := ‖q₁ - q₀‖ ^ 2 / (2 * cLo) + C₀ + m + 1
  have hM : 0 ≤ M := by positivity
  have hex : ∀ n : ℕ, ∃ u : GalV E (n + 1),
      fderiv ℝ (galAction G q₀ q₁ α (n + 1)) u = 0 ∧
      m ≤ galAction G q₀ q₁ α (n + 1) u ∧ galAction G q₀ q₁ α (n + 1) u ≤ M :=
    fun n ↦ exists_gal_critPt hG_cd hcLo hcHi hG_upper hG_lower hG_euler hG_dp hq (n + 1)
  choose uSeq huCrit _ huUpper using hex
  obtain ⟨Kq, Kp, Rbd, hKq, hKp, _, hUnif⟩ :=
    gal_critPt_uniform_bounds hG_cd hcLo hC₀ hC₂ hM hG_euler hG_dp hG_dq q₀ q₁ α
  let I := Set.Icc (0 : ℝ) 1
  let zSeq : ℕ → C(I, E × E) := fun n ↦
    ⟨fun t ↦ (galQ q₀ q₁ (n + 1) (uSeq n) t.val, galP α (n + 1) (uSeq n) t.val),
      ((continuous_galQ q₀ q₁ (n + 1) (uSeq n)).prodMk (continuous_galP α (n + 1) (uSeq n))).comp
        continuous_subtypeVal⟩
  set Ch := max (Real.sqrt (Kq + 1)) (Real.sqrt (Kp + 1))
  have hC_hold : 0 < Ch := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) (le_max_left _ _)
  have heq_global : Equicontinuous (fun n : ℕ ↦ (zSeq n : I → E × E)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨(ε / Ch) ^ 2, by positivity, fun x hx n ↦ ?_⟩
    have hbd := (hUnif (n +
        1) (uSeq n) (huCrit n) (huUpper n)).1 x₀.val x₀.property x.val x.property
    have hdist : dist (zSeq n x₀) (zSeq n x) ≤ Ch * Real.sqrt (dist x x₀) := by
      rw [dist_comm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      have hdx : |x.val - x₀.val| = dist x x₀ := rfl
      rw [hdx] at hbd
      exact max_le
        (hbd.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
        (hbd.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
    have hsqrt : Real.sqrt (dist x x₀) < ε / Ch :=
      (Real.sqrt_lt_sqrt dist_nonneg hx).trans_eq (Real.sqrt_sq (by positivity))
    exact hdist.trans_lt ((mul_lt_mul_of_pos_left hsqrt hC_hold).trans_eq
      (mul_div_cancel₀ ε hC_hold.ne'))
  have heq_all : ∀ K : Set I, IsCompact K →
      EquicontinuousOn (fun n : ℕ ↦ (zSeq n : I → E × E)) K :=
    fun K _ ↦ heq_global.equicontinuousOn K
  have hpt : ∀ x : I, IsCompact (closure (Set.range fun n : ℕ ↦ zSeq n x)) := fun x ↦
    (isCompact_closedBall (0 : E × E) Rbd).of_isClosed_subset isClosed_closure
      (closure_minimal (by
        rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
        exact (hUnif (n + 1) (uSeq n) (huCrit n) (huUpper n)).2 x.val x.property)
        Metric.isClosed_closedBall)
  obtain ⟨σ, hσ, zLim, hzLim⟩ :=
    PaperLib.ContinuousMap.exists_subseq_tendsto_of_equicontinuousOn heq_all hpt
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hzLim
  let q : ℝ → E := fun t ↦ (zLim (Set.projIcc 0 1 zero_le_one t)).1
  let p : ℝ → E := fun t ↦ (zLim (Set.projIcc 0 1 zero_le_one t)).2
  have hq_cont : Continuous q := continuous_fst.comp (zLim.continuous.comp continuous_projIcc)
  have hp_cont : Continuous p := continuous_snd.comp (zLim.continuous.comp continuous_projIcc)
  let qSub : ℕ → ℝ → E := fun j t ↦ galQ q₀ q₁ (σ j + 1) (uSeq (σ j)) t
  let pSub : ℕ → ℝ → E := fun j t ↦ galP α (σ j + 1) (uSeq (σ j)) t
  have hunif_z : TendstoUniformlyOn (fun j t ↦ (qSub j t, pSub j t)) (fun t ↦ (q t, p t))
      atTop (Set.Icc 0 1) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq2 : ((fun t ↦ (q t, p t)) ∘ Subtype.val) = fun (t : I) ↦ zLim t := by
      ext t <;> simp [q, p, Set.projIcc_val]
    rw [heq2]; exact hzLim
  have hunif_q : TendstoUniformlyOn qSub q atTop (Set.Icc 0 1) :=
    uniformContinuous_fst.comp_tendstoUniformlyOn hunif_z
  have hunif_p : TendstoUniformlyOn pSub p atTop (Set.Icc 0 1) :=
    uniformContinuous_snd.comp_tendstoUniformlyOn hunif_z
  have hS_sub : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (qSub j t, pSub j t) ∈ Metric.closedBall (0 : E × E) Rbd := fun j t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hUnif (σ j + 1) (uSeq (σ j)) (huCrit (σ j)) (huUpper (σ j))).2 t ht
  have hunif_gradP := tendstoUniformlyOn_comp_closedBall (continuous_gradP hG_cd) hunif_z hS_sub
  have hunif_gradQ := tendstoUniformlyOn_comp_closedBall (continuous_gradQ hG_cd) hunif_z hS_sub
  have hq0 : q 0 = q₀ := by
    have h1 := hunif_q.tendsto_at (⟨le_refl 0, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    rw [show (fun j ↦ qSub j 0) = fun _ ↦ q₀ from by ext j; exact galQ_zero q₀ q₁ _ _] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hq1 : q 1 = q₁ := by
    have h1 := hunif_q.tendsto_at (⟨zero_le_one, le_refl 1⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    rw [show (fun j ↦ qSub j 1) = fun _ ↦ q₁ from by ext j; exact galQ_one q₀ q₁ _ _] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hp_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt p (-gradQ G (q t, p t)) (Set.Icc 0 1) t := by
    let Fp : ℝ → E := fun t ↦ -∫ s in (0 : ℝ)..t, gradQ G (q s, p s)
    have hgq_cont : Continuous fun t ↦ gradQ G (q t, p t) :=
      (continuous_gradQ hG_cd).comp (hq_cont.prodMk hp_cont)
    have hFp_cont : Continuous Fp :=
      (intervalIntegral.continuous_primitive (fun a b ↦ hgq_cont.intervalIntegrable a b) 0).neg
    have hFp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t = p 0 + Fp t := by
      have horth : ∀ k : ℕ, 0 < k →
          ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • (p t - Fp t) = 0 := by
        intro k hk
        have hlim_lhs := (tendsto_intervalIntegral_smul_of_tendstoUniformlyOn
          (w := fun t ↦ Real.cos (k * Real.pi * t))
          (fun j ↦ (continuous_galP α _ _).continuousOn) hp_cont.continuousOn
          (by fun_prop) (fun t ↦ Real.abs_cos_le_one _) hunif_p).const_smul ((k : ℝ) * Real.pi)
        have hlim_rhs := tendsto_intervalIntegral_smul_of_tendstoUniformlyOn
          (f := fun j t ↦ gradQ G (qSub j t, pSub j t))
          (w := fun t ↦ Real.sin (k * Real.pi * t))
          (fun j ↦ ((continuous_gradQ hG_cd).comp
            ((continuous_galQ q₀ q₁ _ _).prodMk (continuous_galP α _ _))).continuousOn)
          hgq_cont.continuousOn (by fun_prop) (fun t ↦ Real.abs_sin_le_one _) hunif_gradQ
        have hev : ∀ᶠ j in atTop,
            ((k : ℝ) * Real.pi) • ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • pSub j t =
            ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • gradQ G (qSub j t, pSub j t) := by
          filter_upwards [Filter.eventually_ge_atTop k] with j hj
          have hle : j ≤ σ j := hσ.id_le j
          have hkN : k ≤ σ j + 1 := by omega
          have hcos := MeasureTheory.integral_cosinePoly_mul_cos (σ j + 1)
            (galB α (σ j + 1) (uSeq (σ j))) hkN
          simp only [hk.ne', ↓reduceIte] at hcos
          have hcos' : ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • pSub j t =
              (1 / 2 : ℝ) • galB α (σ j + 1) (uSeq (σ j)) k := by
            dsimp only [pSub]; rw [galP_def]; exact hcos
          have hmode := gal_critPt_modeA hG_cd q₀ q₁ α (σ j + 1) (huCrit (σ j))
            (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
          rw [hcos', smul_smul, ← hmode]; congr 1; ring
        have hkpi : (k : ℝ) * Real.pi ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') Real.pi_ne_zero
        exact integral_smul_sub_eq_zero (by fun_prop) hp_cont hFp_cont
          (smul_right_injective E hkpi ((tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs).trans
            (ibp_sin_integral hgq_cont k).symm))
      have hconst := MeasureTheory.eq_const_of_forall_pos_integral_cos_pi_eq_zero
        (hp_cont.sub hFp_cont).continuousOn horth
      intro t ht; have ht' : p t - Fp t = p 0 - Fp 0 := hconst t ht
      have hFp0 : Fp 0 = 0 := by simp [Fp]
      rw [hFp0, sub_zero] at ht'; exact eq_add_of_sub_eq ht'
    intro t ht
    have hderiv : HasDerivAt (fun s ↦ p 0 + Fp s) (-gradQ G (q t, p t)) t := by
      simpa using (hasDerivAt_const t (p 0)).fun_add
        ((intervalIntegral.integral_hasDerivAt_right (hgq_cont.intervalIntegrable 0 t)
          (hgq_cont.stronglyMeasurableAtFilter _ _) hgq_cont.continuousAt).neg)
    exact hderiv.hasDerivWithinAt.congr hFp_eq (hFp_eq t ht)
  have hq_ode : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt q (gradP G (q t, p t)) (Set.Icc 0 1) t := by
    let Fq : ℝ → E := fun t ↦ q₀ + ∫ s in (0 : ℝ)..t, gradP G (q s, p s)
    have hgp_cont : Continuous fun t ↦ gradP G (q t, p t) :=
      (continuous_gradP hG_cd).comp (hq_cont.prodMk hp_cont)
    have hFq_cont : Continuous Fq :=
      continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b ↦ hgp_cont.intervalIntegrable a b) 0)
    have hFq0 : Fq 0 = q₀ := by simp [Fq]
    have hFq1 : Fq 1 = q₁ := by
      have hlim := tendsto_intervalIntegral_smul_of_tendstoUniformlyOn
        (f := fun j t ↦ gradP G (qSub j t, pSub j t))
        (fun j ↦ ((continuous_gradP hG_cd).comp
          ((continuous_galQ q₀ q₁ _ _).prodMk (continuous_galP α _ _))).continuousOn)
        hgp_cont.continuousOn (w := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ by norm_num)
        hunif_gradP
      simp only [one_smul] at hlim
      rw [show (fun j ↦ ∫ t in (0 : ℝ)..1, gradP G (qSub j t, pSub j t)) = fun _ ↦ q₁ - q₀ from by
        ext j; exact (gal_critPt_modeB0 hG_cd q₀ q₁ α (σ j + 1) (huCrit (σ j))).symm] at hlim
      dsimp [Fq]; rw [tendsto_nhds_unique hlim tendsto_const_nhds]; abel
    have hFq_deriv : ∀ t, HasDerivAt Fq (gradP G (q t, p t)) t := fun t ↦ by
      simpa only [Fq, zero_add] using (hasDerivAt_const t q₀).fun_add
        (intervalIntegral.integral_hasDerivAt_right (hgp_cont.intervalIntegrable 0 t)
          (hgp_cont.stronglyMeasurableAtFilter _ _) hgp_cont.continuousAt)
    have hFq_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t = Fq t := by
      have horth : ∀ k : ℕ, 0 < k →
          ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • (q t - Fq t) = 0 := by
        intro k hk
        have hlim_lhs := (tendsto_intervalIntegral_smul_of_tendstoUniformlyOn
          (w := fun t ↦ Real.sin (k * Real.pi * t))
          (fun j ↦ (continuous_galQ q₀ q₁ _ _).continuousOn) hq_cont.continuousOn
          (by fun_prop) (fun t ↦ Real.abs_sin_le_one _) hunif_q).const_smul ((k : ℝ) * Real.pi)
        have hlim_rhs := (tendsto_const_nhds (x := q₀ - Real.cos (k * Real.pi) • q₁)).add
          (tendsto_intervalIntegral_smul_of_tendstoUniformlyOn
            (f := fun j t ↦ gradP G (qSub j t, pSub j t))
            (w := fun t ↦ Real.cos (k * Real.pi * t))
            (fun j ↦ ((continuous_gradP hG_cd).comp
              ((continuous_galQ q₀ q₁ _ _).prodMk (continuous_galP α _ _))).continuousOn)
            hgp_cont.continuousOn (by fun_prop) (fun t ↦ Real.abs_cos_le_one _) hunif_gradP)
        have hev : ∀ᶠ j in atTop,
            ((k : ℝ) * Real.pi) • ∫ t in (0 : ℝ)..1, Real.sin (k * Real.pi * t) • qSub j t =
            (q₀ - Real.cos (k * Real.pi) • q₁) +
              ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • gradP G (qSub j t, pSub j t) := by
          filter_upwards [Filter.eventually_ge_atTop k] with j hj
          have hle : j ≤ σ j := hσ.id_le j
          have hkN : k ≤ σ j + 1 := by omega
          set N := σ j + 1
          set uj := uSeq (σ j)
          have hibp_j := ibp_cos_hasDerivAt (hasDerivAt_galQ q₀ q₁ N uj)
            (continuous_galQDeriv q₀ q₁ N uj) k
          rw [galQ_zero, galQ_one] at hibp_j
          have hproj : ∫ t in (0 : ℝ)..1, Real.cos (k * Real.pi * t) • galQDeriv q₀ q₁ N uj t =
              ((1 / 2 : ℝ) * (k : ℝ) * Real.pi) • galA N uj k := by
            rw [galQDeriv_eq_cosinePoly, MeasureTheory.integral_cosinePoly_mul_cos N _ hkN]
            have hk0 : k ≠ 0 := hk.ne'
            have hkIcc : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk, hkN⟩
            simp only [hk0, hkIcc, ↓reduceIte, smul_smul, mul_assoc]
          have hmode := gal_critPt_modeB hG_cd q₀ q₁ α N (huCrit (σ j))
            (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
          dsimp only [qSub, pSub]; rw [hibp_j, hproj, hmode]
        have hibp_Fq := ibp_cos_hasDerivAt hFq_deriv hgp_cont k
        rw [hFq0, hFq1] at hibp_Fq
        have hkpi : (k : ℝ) * Real.pi ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') Real.pi_ne_zero
        exact integral_smul_sub_eq_zero (by fun_prop) hq_cont hFq_cont
          (smul_right_injective E hkpi ((tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs).trans
            hibp_Fq.symm))
      have hzero := MeasureTheory.eq_zero_of_forall_pos_integral_sin_pi_eq_zero
        (hq_cont.sub hFq_cont).continuousOn horth
      exact fun t ht ↦ sub_eq_zero.mp (hzero t ht)
    intro t ht
    exact (hFq_deriv t).hasDerivWithinAt.congr hFq_eq (hFq_eq t ht)
  exact ⟨q, p, hq_cont.continuousOn, hp_cont.continuousOn, hq0, hq1,
    fun t ht ↦ by simpa only [gradP_apply] using hq_ode t ht,
    fun t ht ↦ by simpa only [gradQ_apply] using hp_ode t ht⟩

end RabinowitzFloer
