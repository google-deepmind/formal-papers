module

public import PaperLib.Dynamics.Nonautonomous.DiscreteObserver.Basic

import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Discrete-Time Unknown Input Observers: Stability, $\ell_\infty$ Gain, and Input Reconstruction

Lyapunov stability, peak-to-peak and asymptotic $\ell_\infty$-gain bounds, asymptotic unknown
input reconstruction, and planar scaling sharpness constructions for discrete-time unknown input
observers:

$$x_{k+1} = A x_k + B w_k, \qquad y_k = C x_k + D w_k, \qquad \hat{x}_{k+1} = Q \hat{x}_k + L y_k.$$

This module develops:
1. **Sequence $\ell_\infty$ boundedness and norm**:
   - Boundedness predicate `PaperLib.Dynamics.SeqLinfBounded` and supremum norm
     `PaperLib.Dynamics.seqLinfNorm`, together with nonnegativity, pointwise domination, supremum
     upper bounds, and zero-sequence lemmas.
2. **Global uniform exponential stability for zero input**:
   - `PaperLib.Dynamics.observer_gues`, bounding `‖e k‖` in terms of the extreme eigenvalues of
     `P`, the decay factor `(1 - α) ^ (((k : ℝ) - k₀) / 2)`, and `‖e k₀‖`.
3. **Peak-to-peak and asymptotic $\ell_\infty$-gain bounds**:
   - `PaperLib.Dynamics.observer_lyapunov_decay_bound`,
     `PaperLib.Dynamics.observer_perf_norm_sq_bound`,
     `PaperLib.Dynamics.observer_linf_gain_zero_init`, and
     `PaperLib.Dynamics.observer_limsup_perf_le`.
4. **Asymptotic unknown input reconstruction**:
   - Input estimator `PaperLib.Dynamics.observerInputEstimate`, exact estimation-error identities
     `PaperLib.Dynamics.observerInputEstimate_sub_eq` and
     `PaperLib.Dynamics.observerInputEstimate_zero_row_sub_eq`, and asymptotic $\ell_\infty$-gain
     error bounds `PaperLib.Dynamics.observer_limsup_input_error_le` and
     `PaperLib.Dynamics.observer_limsup_input_error_zero_row_le`.
5. **Planar observer LMI example and pseudoinverse scaling sharpness**:
   - Scalar-multiple LMI synthesis criterion `PaperLib.Dynamics.isObserverLmiSolution_smul_one`,
     an unnamed `Fin 2` LMI feasibility example, and the pseudoinverse scaling sharpness theorem
     `PaperLib.Dynamics.planar_input_scaling_sharpness`.

## Main definitions

- `PaperLib.Dynamics.SeqLinfBounded`, `PaperLib.Dynamics.seqLinfNorm`: $\ell_\infty$ boundedness
  predicate and supremum norm for sequences in a normed additive commutative group.
- `PaperLib.Dynamics.observerInputEstimate`: unknown input reconstruction estimator via a left
  inverse / pseudoinverse gain matrix.

## Main results

- `PaperLib.Dynamics.seqLinfBounded_def`, `PaperLib.Dynamics.seqLinfBounded_iff`,
  `PaperLib.Dynamics.seqLinfNorm_def`, `PaperLib.Dynamics.seqLinfNorm_nonneg`,
  `PaperLib.Dynamics.norm_le_seqLinfNorm`, `PaperLib.Dynamics.seqLinfNorm_le`,
  `PaperLib.Dynamics.seqLinfBounded_zero`, `PaperLib.Dynamics.seqLinfNorm_zero`.
- `PaperLib.Dynamics.observer_gues`.
- `PaperLib.Dynamics.observer_lyapunov_decay_bound`,
  `PaperLib.Dynamics.observer_perf_norm_sq_bound`,
  `PaperLib.Dynamics.observer_linf_gain_zero_init`,
  `PaperLib.Dynamics.observer_limsup_perf_le`.
- `PaperLib.Dynamics.observerInputEstimate_def`,
  `PaperLib.Dynamics.observerInputEstimate_sub_eq`,
  `PaperLib.Dynamics.observer_limsup_input_error_le`,
  `PaperLib.Dynamics.observerInputEstimate_zero_row_sub_eq`,
  `PaperLib.Dynamics.observer_limsup_input_error_zero_row_le`.
- `PaperLib.Dynamics.smul_one_inv`, `PaperLib.Dynamics.isObserverLmiSolution_smul_one`,
  `PaperLib.Dynamics.planar_input_scaling_sharpness` (together with an unnamed `Fin 2` observer
  LMI feasibility example).

## References

- M. Tranninger, H. Niederwieser, R. Seeber, and M. Horn, *Unknown input observer design for
  linear time-invariant systems—A unifying framework*, International Journal of Robust and
  Nonlinear Control, 2022, DOI `10.1002/rnc.6399`.
- M. C. Nguyen and H. Trinh, *Observer Design for One-Sided Lipschitz Discrete-Time Systems
  Subject to Delays and Unknown Inputs*, SIAM Journal on Control and Optimization, 2016,
  DOI `10.1137/15m1030182`.
- S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*,
  Classics in Applied Mathematics, Society for Industrial and Applied Mathematics, 2009,
  DOI `10.1137/1.9780898719048`.
* Alireza Mohammadi, Mehdi Rahmati, Hafiz Malik, *Location-aware Beamforming for MIMO-enabled
  UAV Communications: An Unknown Input Observer Approach*, arXiv:2111.10665 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.Dynamics

/-! ### 1. Sequence $\ell_\infty$ Boundedness and Norm -/

section SequenceLinf

/-- Predicate that a sequence `w : ℕ → E` in a normed group is $\ell_\infty$-bounded, i.e., the
set `{‖w k‖ | k : ℕ}` is bounded above in `ℝ`. -/
@[expose] def SeqLinfBounded {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) : Prop :=
  BddAbove (Set.range fun k ↦ ‖w k‖)

/-- Definitional equality for `PaperLib.Dynamics.SeqLinfBounded`. -/
theorem seqLinfBounded_def {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) :
    SeqLinfBounded w = BddAbove (Set.range fun k ↦ ‖w k‖) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.SeqLinfBounded`. -/
@[simp, grind =]
theorem seqLinfBounded_iff {E : Type*} [NormedAddCommGroup E] {w : ℕ → E} :
    SeqLinfBounded w ↔ BddAbove (Set.range fun k ↦ ‖w k‖) :=
  Iff.rfl

/-- The sequence $\ell_\infty$ norm `‖w‖_∞ = sup_{k : ℕ} ‖w k‖`. -/
@[expose] noncomputable def seqLinfNorm {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) : ℝ :=
  sSup (Set.range fun k ↦ ‖w k‖)

/-- Defining formula for `PaperLib.Dynamics.seqLinfNorm`. -/
theorem seqLinfNorm_def {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) :
    seqLinfNorm w = sSup (Set.range fun k ↦ ‖w k‖) :=
  rfl

/-- The sequence $\ell_\infty$ norm is always nonnegative. -/
theorem seqLinfNorm_nonneg {E : Type*} [NormedAddCommGroup E] (w : ℕ → E) :
    0 ≤ seqLinfNorm w := by
  rw [seqLinfNorm_def]
  exact Real.sSup_nonneg (by rintro _ ⟨k, rfl⟩; exact norm_nonneg (w k))

/-- Each term norm `‖w k‖` of an $\ell_\infty$-bounded sequence is bounded above by
`seqLinfNorm w`. -/
theorem norm_le_seqLinfNorm {E : Type*} [NormedAddCommGroup E] {w : ℕ → E}
    (hw : SeqLinfBounded w) (k : ℕ) :
    ‖w k‖ ≤ seqLinfNorm w := by
  rw [seqLinfNorm_def]
  exact le_csSup (seqLinfBounded_iff.mp hw) ⟨k, rfl⟩

/-- If every term norm `‖w k‖` is bounded above by `c`, then `seqLinfNorm w ≤ c`. -/
theorem seqLinfNorm_le {E : Type*} [NormedAddCommGroup E] {w : ℕ → E} {c : ℝ}
    (hw : ∀ k, ‖w k‖ ≤ c) :
    seqLinfNorm w ≤ c := by
  rw [seqLinfNorm_def]
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hw k)

/-- The zero sequence is $\ell_\infty$-bounded. -/
theorem seqLinfBounded_zero {E : Type*} [NormedAddCommGroup E] :
    SeqLinfBounded (0 : ℕ → E) := by
  rw [seqLinfBounded_iff]
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  simp

/-- The sequence $\ell_\infty$ norm of the zero sequence is `0`. -/
@[simp]
theorem seqLinfNorm_zero {E : Type*} [NormedAddCommGroup E] :
    seqLinfNorm (0 : ℕ → E) = 0 :=
  le_antisymm (seqLinfNorm_le fun _ ↦ by simp) (seqLinfNorm_nonneg 0)

end SequenceLinf

/-! ### 2. Global Uniform Exponential Stability for Zero Input -/

section ExponentialStability

/-- **Global uniform exponential stability for zero input**: if `(P, Z, μ)` is an
$\ell_\infty$-gain observer LMI solution with `0 < α < 1` and `n` nonempty, then along any
zero-input trajectory `e (j + 1) = (A - P⁻¹ * Z * C) e j`,
`‖e k‖ ≤ √(λ_max(P) / λ_min(P)) * (1 - α) ^ ((k - k₀) / 2) * ‖e k₀‖` for all `k₀ ≤ k`. -/
theorem observer_gues
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ)
    {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j))
    (hw : ∀ j, w j = 0) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ‖e k‖ ≤ Real.sqrt (hsol.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
      hsol.1.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      (1 - α) ^ (((k : ℝ) - k₀) / 2) * ‖e k₀‖ := by
  classical
  have hP : P.PosDef := hsol.1
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁.le
  have hstep : ∀ j, ⟪e (j + 1), P.toEuclideanLin (e (j + 1))⟫_ℝ ≤
      (1 - α) * ⟪e j, P.toEuclideanLin (e j)⟫_ℝ := by
    intro j
    have hlyap := observer_lyapunov_step hsol (e j) (w j)
    dsimp only at hlyap
    have hw0 : α * ‖w j‖ ^ 2 ≤ 0 := by
      rw [hw j, norm_zero, zero_pow two_ne_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hα₀.le le_rfl
    rw [← he j] at hlyap
    linarith
  have hdecay : ∀ d : ℕ, ⟪e (k₀ + d), P.toEuclideanLin (e (k₀ + d))⟫_ℝ ≤
      (1 - α) ^ d * ⟪e k₀, P.toEuclideanLin (e k₀)⟫_ℝ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, pow_succ]
      calc ⟪e (k₀ + d + 1), P.toEuclideanLin (e (k₀ + d + 1))⟫_ℝ
          ≤ (1 - α) * ⟪e (k₀ + d), P.toEuclideanLin (e (k₀ + d))⟫_ℝ := hstep (k₀ + d)
        _ ≤ (1 - α) * ((1 - α) ^ d * ⟪e k₀, P.toEuclideanLin (e k₀)⟫_ℝ) :=
            mul_le_mul_of_nonneg_left ih h1α
        _ = (1 - α) ^ d * (1 - α) * ⟪e k₀, P.toEuclideanLin (e k₀)⟫_ℝ := by ring
  have hVk : ⟪e k, P.toEuclideanLin (e k)⟫_ℝ ≤
      (1 - α) ^ (k - k₀) * ⟪e k₀, P.toEuclideanLin (e k₀)⟫_ℝ := by
    have hk_add : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
    simpa only [hk_add] using hdecay (k - k₀)
  let idxMax : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  let idxMin : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set lamMax : ℝ := hP.isHermitian.eigenvalues₀ idxMax
  set lamMin : ℝ := hP.isHermitian.eigenvalues₀ idxMin
  have hlamMin_pos : 0 < lamMin := by
    have hT := _root_.Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    have hb_norm : ‖b idxMin‖ = 1 := b.orthonormal.1 idxMin
    let v : n → ℝ := (b idxMin).ofLp
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hn : ‖b idxMin‖ = 0 := by
        rw [EuclideanSpace.norm_eq]
        simp [v, h0]
      linarith
    have hpos_quad : 0 < ⟪b idxMin, P.toEuclideanLin (b idxMin)⟫_ℝ := by
      have hdot :=
        (_root_.Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 (x := v) (by simpa using hv_ne)
      simpa only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
        _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply, mul_comm] using hdot
    have heig : P.toEuclideanLin (b idxMin) = lamMin • b idxMin :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idxMin
    rwa [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hb_norm, one_pow, mul_one] at
      hpos_quad
  have hlamMax_pos : 0 < lamMax :=
    lt_of_lt_of_le hlamMin_pos (hP.isHermitian.eigenvalues₀_antitone (Fin.zero_le idxMin))
  have hlo : lamMin * ‖e k‖ ^ 2 ≤ ⟪e k, P.toEuclideanLin (e k)⟫_ℝ :=
    hP.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (e k)
  have hhi : ⟪e k₀, P.toEuclideanLin (e k₀)⟫_ℝ ≤ lamMax * ‖e k₀‖ ^ 2 :=
    hP.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (e k₀)
  have hnorm_sq : ‖e k‖ ^ 2 ≤ (lamMax / lamMin) * (1 - α) ^ (k - k₀) * ‖e k₀‖ ^ 2 := by
    have hmul : lamMin * ‖e k‖ ^ 2 ≤
        lamMin * ((lamMax / lamMin) * (1 - α) ^ (k - k₀) * ‖e k₀‖ ^ 2) := by
      have hring : lamMin * ((lamMax / lamMin) * (1 - α) ^ (k - k₀) * ‖e k₀‖ ^ 2) =
          (1 - α) ^ (k - k₀) * (lamMax * ‖e k₀‖ ^ 2) := by
        field_simp [hlamMin_pos.ne']
      rw [hring]
      calc lamMin * ‖e k‖ ^ 2
          ≤ ⟪e k, P.toEuclideanLin (e k)⟫_ℝ := hlo
        _ ≤ (1 - α) ^ (k - k₀) * ⟪e k₀, P.toEuclideanLin (e k₀)⟫_ℝ := hVk
        _ ≤ (1 - α) ^ (k - k₀) * (lamMax * ‖e k₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hhi (pow_nonneg h1α _)
    exact le_of_mul_le_mul_left hmul hlamMin_pos
  have hrpow : ((1 - α) ^ (((k : ℝ) - k₀) / 2)) ^ 2 = (1 - α) ^ (k - k₀) := by
    rw [← Real.rpow_natCast ((1 - α) ^ (((k : ℝ) - k₀) / 2)) 2, ← Real.rpow_mul h1α]
    norm_num
    rw [← Nat.cast_sub hk, Real.rpow_natCast]
  have hrhs_nonneg : 0 ≤ Real.sqrt (lamMax / lamMin) *
      (1 - α) ^ (((k : ℝ) - k₀) / 2) * ‖e k₀‖ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h1α _)) (norm_nonneg _)
  have hsq : ‖e k‖ ^ 2 ≤
      (Real.sqrt (lamMax / lamMin) * (1 - α) ^ (((k : ℝ) - k₀) / 2) * ‖e k₀‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlamMax_pos.le hlamMin_pos.le), hrpow]
    exact hnorm_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero hrhs_nonneg hsq

end ExponentialStability

/-! ### 3. Peak-to-Peak and Asymptotic $\ell_\infty$-Gain Bounds -/

section LinfGainBounds

private lemma isCoboundedUnder_le_of_nonneg {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := by
  refine ⟨0, fun a ha ↦ ?_⟩
  rw [Filter.eventually_map, Filter.eventually_atTop] at ha
  obtain ⟨N, hN⟩ := ha
  exact (hu N).trans (hN N le_rfl)

private lemma limsup_le_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_nonneg : ∀ k, 0 ≤ u k) (huv : ∀ k, u k ≤ v k)
    (hv : Filter.Tendsto v Filter.atTop (nhds L)) :
    Filter.limsup u Filter.atTop ≤ L := by
  have hle : Filter.limsup u Filter.atTop ≤ Filter.limsup v Filter.atTop :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall huv)
      (isCoboundedUnder_le_of_nonneg hu_nonneg) hv.isBoundedUnder_le
  rwa [hv.limsup_eq] at hle

/-- **Discrete-time Lyapunov energy decay bound**: under `0 < α < 1`, an $\ell_\infty$-gain
observer LMI solution `(P, Z, μ)`, and $\ell_\infty$-bounded disturbance `w`, the quadratic
Lyapunov energy `V(e_k) = ⟨e_k, P e_k⟩` satisfies
`V(e_k) ≤ (1 - α)^k V(e_0) + (1 - (1 - α)^k) ‖w‖_∞^2` for all `k`. -/
theorem observer_lyapunov_decay_bound
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ)
    {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j))
    (hw : SeqLinfBounded w) (k : ℕ) :
    ⟪e k, P.toEuclideanLin (e k)⟫_ℝ ≤
      (1 - α) ^ k * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
        (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2 := by
  classical
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα₁.le
  induction k with
  | zero => simp
  | succ k ih =>
    have hlyap := observer_lyapunov_step hsol (e k) (w k)
    dsimp only at hlyap
    rw [← he k] at hlyap
    have hwk_sq : ‖w k‖ ^ 2 ≤ seqLinfNorm w ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (w k)) (norm_le_seqLinfNorm hw k) 2
    have hstep1 : ⟪e (k + 1), P.toEuclideanLin (e (k + 1))⟫_ℝ ≤
        (1 - α) * ⟪e k, P.toEuclideanLin (e k)⟫_ℝ + α * seqLinfNorm w ^ 2 := by
      have hmul : α * ‖w k‖ ^ 2 ≤ α * seqLinfNorm w ^ 2 :=
        mul_le_mul_of_nonneg_left hwk_sq hα₀.le
      linarith
    have hstep2 : (1 - α) * ⟪e k, P.toEuclideanLin (e k)⟫_ℝ ≤
        (1 - α) * ((1 - α) ^ k * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
          (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2) :=
      mul_le_mul_of_nonneg_left ih h1α
    calc ⟪e (k + 1), P.toEuclideanLin (e (k + 1))⟫_ℝ
        ≤ (1 - α) * ((1 - α) ^ k * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
            (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2) + α * seqLinfNorm w ^ 2 := by linarith
      _ = (1 - α) ^ (k + 1) * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
            (1 - (1 - α) ^ (k + 1)) * seqLinfNorm w ^ 2 := by ring

/-- **Peak-to-peak squared performance output bound**: for all `k : ℕ`,
`‖H e_k‖^2 ≤ μ (1 - α)^k ⟨e_0, P e_0⟩ + (√μ)^2 (1 - (1 - α)^k) ‖w‖_∞^2`. -/
theorem observer_perf_norm_sq_bound
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q] [DecidableEq q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ)
    {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j))
    (hw : SeqLinfBounded w) (k : ℕ) :
    ‖H.toEuclideanLin (e k)‖ ^ 2 ≤
      μ * (1 - α) ^ k * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
        Real.sqrt μ ^ 2 * (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2 := by
  classical
  have hμ : 0 < μ := hsol.2.1
  have hperf := observer_perf_sq_le hsol (e k)
  have hdec := observer_lyapunov_decay_bound hα₀ hα₁ hsol he hw k
  calc ‖H.toEuclideanLin (e k)‖ ^ 2
      ≤ μ * ⟪e k, P.toEuclideanLin (e k)⟫_ℝ := hperf
    _ ≤ μ * ((1 - α) ^ k * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
          (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2) :=
        mul_le_mul_of_nonneg_left hdec hμ.le
    _ = μ * (1 - α) ^ k * ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ +
          Real.sqrt μ ^ 2 * (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2 := by
        rw [Real.sq_sqrt hμ.le]
        ring

/-- **Zero-initial-error $\ell_\infty$ gain**: when `e 0 = 0`, `‖H e_k‖ ≤ √μ * ‖w‖_∞` for all
`k : ℕ`. -/
theorem observer_linf_gain_zero_init
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q] [DecidableEq q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ)
    {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j))
    (hw : SeqLinfBounded w) (he₀ : e 0 = 0) :
    ∀ k, ‖H.toEuclideanLin (e k)‖ ≤ Real.sqrt μ * seqLinfNorm w := by
  classical
  intro k
  have hsq := observer_perf_norm_sq_bound hα₀ hα₁ hsol he hw k
  rw [he₀, inner_zero_left, mul_zero, zero_add] at hsq
  have hone_sub_le : 1 - (1 - α) ^ k ≤ 1 := sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hα₁.le) k)
  have hsq' : ‖H.toEuclideanLin (e k)‖ ^ 2 ≤ (Real.sqrt μ * seqLinfNorm w) ^ 2 := by
    calc ‖H.toEuclideanLin (e k)‖ ^ 2
        ≤ Real.sqrt μ ^ 2 * (1 - (1 - α) ^ k) * seqLinfNorm w ^ 2 := hsq
      _ ≤ Real.sqrt μ ^ 2 * 1 * seqLinfNorm w ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hone_sub_le (sq_nonneg _)) (sq_nonneg _)
      _ = (Real.sqrt μ * seqLinfNorm w) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (seqLinfNorm_nonneg _)) hsq'

/-- **Asymptotic $\ell_\infty$ gain for arbitrary initial error**:
`limsup_{k → ∞} ‖H e_k‖ ≤ √μ * ‖w‖_∞`. -/
theorem observer_limsup_perf_le
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q] [DecidableEq q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ)
    {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j))
    (hw : SeqLinfBounded w) :
    Filter.limsup (fun k ↦ ‖H.toEuclideanLin (e k)‖) Filter.atTop ≤
      Real.sqrt μ * seqLinfNorm w := by
  classical
  let V₀ : ℝ := ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ
  let W : ℝ := seqLinfNorm w
  let b : ℕ → ℝ := fun k ↦ μ * (1 - α) ^ k * V₀ + Real.sqrt μ ^ 2 * (1 - (1 - α) ^ k) * W ^ 2
  have hbound : ∀ k, ‖H.toEuclideanLin (e k)‖ ≤ Real.sqrt (b k) := fun k ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (H.toEuclideanLin (e k)))]
    exact Real.sqrt_le_sqrt (observer_perf_norm_sq_bound hα₀ hα₁ hsol he hw k)
  have habs : |1 - α| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow0 : Filter.Tendsto (fun k : ℕ ↦ (1 - α) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds ((Real.sqrt μ * W) ^ 2)) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ μ * (1 - α) ^ k * V₀) Filter.atTop (nhds (μ * 0 * V₀)) :=
      ((hpow0.const_mul μ).mul_const V₀)
    have h2 : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt μ ^ 2 * (1 - (1 - α) ^ k) * W ^ 2)
        Filter.atTop (nhds (Real.sqrt μ ^ 2 * (1 - 0) * W ^ 2)) :=
      (((tendsto_const_nhds.sub hpow0).const_mul (Real.sqrt μ ^ 2)).mul_const (W ^ 2))
    have hlim : μ * 0 * V₀ + Real.sqrt μ ^ 2 * (1 - 0) * W ^ 2 = (Real.sqrt μ * W) ^ 2 := by ring
    simpa only [b, hlim] using h1.add h2
  have hsqrt_tendsto : Filter.Tendsto (fun k ↦ Real.sqrt (b k))
      Filter.atTop (nhds (Real.sqrt μ * W)) := by
    have hsq_eq : Real.sqrt ((Real.sqrt μ * W) ^ 2) = Real.sqrt μ * W :=
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (seqLinfNorm_nonneg _))
    simpa only [hsq_eq] using hb_tendsto.sqrt
  exact limsup_le_of_le_tendsto (fun k ↦ norm_nonneg _) hbound hsqrt_tendsto

end LinfGainBounds

/-! ### 4. Asymptotic Unknown Input Reconstruction Bound -/

section InputReconstruction

open scoped _root_.Matrix.Norms.L2Operator

/-- Unknown input reconstruction estimator
`w_hat k = K ((x_hat (k + 1) - A x_hat k), (y k - C x_hat k))` using a left inverse / pseudoinverse
matrix `K : Matrix m (n ⊕ p) ℝ`. -/
@[expose] noncomputable def observerInputEstimate
    {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (K : Matrix m (n ⊕ p) ℝ) (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (xhat : ℕ → EuclideanSpace ℝ n) (y : ℕ → EuclideanSpace ℝ p)
    (k : ℕ) : EuclideanSpace ℝ m :=
  K.toEuclideanLin
    (WithLp.toLp 2
      (Sum.elim (xhat (k + 1) - A.toEuclideanLin (xhat k)).ofLp
        (y k - C.toEuclideanLin (xhat k)).ofLp))

/-- Defining formula for `PaperLib.Dynamics.observerInputEstimate`. -/
theorem observerInputEstimate_def
    {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p]
    (K : Matrix m (n ⊕ p) ℝ) (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (xhat : ℕ → EuclideanSpace ℝ n) (y : ℕ → EuclideanSpace ℝ p)
    (k : ℕ) :
    observerInputEstimate K A C xhat y k =
      K.toEuclideanLin
        (WithLp.toLp 2
          (Sum.elim (xhat (k + 1) - A.toEuclideanLin (xhat k)).ofLp
            (y k - C.toEuclideanLin (xhat k)).ofLp)) :=
  rfl

private lemma fromRows_toEuclideanLin_apply
    {n m p : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) (D : Matrix p m ℝ) (v : EuclideanSpace ℝ m) :
    (_root_.Matrix.fromRows B D).toEuclideanLin v =
      WithLp.toLp 2 (Sum.elim (B.toEuclideanLin v).ofLp (D.toEuclideanLin v).ofLp) := by
  ext (i | j) <;>
    simp [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply, _root_.Matrix.fromRows_mulVec]

private lemma fromCols_zero_toEuclideanLin_apply
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (K : Matrix m n ℝ) (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ p) :
    (_root_.Matrix.fromCols K (0 : Matrix m p ℝ)).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)) =
      K.toEuclideanLin u := by
  ext i
  simp [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply]

private lemma dotProduct_mulVec_eq_inner_euclid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ (M *ᵥ v) = ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
    _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_toLp_sum_elim_le
    {n p : Type*} [Fintype n] [Fintype p]
    (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ p) :
    ‖(WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) : EuclideanSpace ℝ (n ⊕ p))‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖(WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp) : EuclideanSpace ℝ (n ⊕ p))‖ ^ 2 ≤
      (‖u‖ + ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have h1 : (∑ i : n, ‖(WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)).ofLp (.inl i)‖ ^ 2) =
        ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have h2 : (∑ j : p, ‖(WithLp.toLp 2 (Sum.elim u.ofLp v.ofLp)).ofLp (.inr j)‖ ^ 2) =
        ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [h1, h2]
    have hcross : 0 ≤ 2 * ‖u‖ * ‖v‖ := by positivity
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (norm_nonneg u) (norm_nonneg v)) hsq

private lemma norm_toEuclideanLin_le_l2
    {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]
    (M : Matrix r c ℝ) (x : EuclideanSpace ℝ c) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  simpa [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply] using M.l2_opNorm_mulVec x

private lemma error_dynamics_of_plant_observer
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix n p ℝ}
    {x : ℕ → EuclideanSpace ℝ n} {y : ℕ → EuclideanSpace ℝ p}
    {w : ℕ → EuclideanSpace ℝ m} {xhat : ℕ → EuclideanSpace ℝ n}
    (hx : ∀ j, x (j + 1) = A.toEuclideanLin (x j) + B.toEuclideanLin (w j))
    (hy : ∀ j, y j = C.toEuclideanLin (x j) + D.toEuclideanLin (w j))
    (hxhat : ∀ j, xhat (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (xhat j) +
      (P⁻¹ * Z).toEuclideanLin (y j)) :
    ∀ j, (xhat (j + 1) - x (j + 1)) =
      (A - P⁻¹ * Z * C).toEuclideanLin (xhat j - x j) +
        (P⁻¹ * Z * D - B).toEuclideanLin (w j) := by
  intro j
  rw [hxhat j, hy j, hx j]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, _root_.Matrix.toEuclideanLin,
    _root_.Matrix.toLpLin_apply, _root_.Matrix.sub_mulVec, _root_.Matrix.mul_assoc,
    WithLp.ofLp_add, WithLp.ofLp_sub, _root_.Matrix.mulVec_add, _root_.Matrix.mulVec_sub,
    ← _root_.Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
  ring

private lemma limsup_error_norm_le_and_bounded
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D (1 : Matrix n n ℝ) P Z μ)
    {e : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j))
    (hw : SeqLinfBounded w) :
    Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ Real.sqrt μ * seqLinfNorm w ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) := by
  classical
  have h1 : ∀ k, ‖(1 : Matrix n n ℝ).toEuclideanLin (e k)‖ = ‖e k‖ := fun k ↦ by
    simp [_root_.Matrix.toEuclideanLin]
  have hlim : Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ Real.sqrt μ * seqLinfNorm w := by
    simpa only [h1] using observer_limsup_perf_le hα₀ hα₁ hsol he hw
  have hμ : 0 < μ := hsol.2.1
  let V₀ : ℝ := ⟪e 0, P.toEuclideanLin (e 0)⟫_ℝ
  let W : ℝ := seqLinfNorm w
  have hV₀_nonneg : 0 ≤ V₀ := by
    have hdot := hsol.1.posSemidef.dotProduct_mulVec_nonneg (e 0).ofLp
    rwa [dotProduct_mulVec_eq_inner_euclid] at hdot
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖) := by
    refine ⟨Real.sqrt (μ * V₀ + Real.sqrt μ ^ 2 * W ^ 2), ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop]
    refine ⟨0, fun k _ ↦ ?_⟩
    have hsq := observer_perf_norm_sq_bound hα₀ hα₁ hsol he hw k
    rw [h1 k] at hsq
    have hpow_le : (1 - α) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hα₁.le) (sub_le_self 1 hα₀.le)
    have hone_sub_le : 1 - (1 - α) ^ k ≤ 1 :=
      sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hα₁.le) k)
    have hsq' : ‖e k‖ ^ 2 ≤ μ * V₀ + Real.sqrt μ ^ 2 * W ^ 2 := by
      have h1_le : μ * (1 - α) ^ k * V₀ ≤ μ * 1 * V₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hμ.le) hV₀_nonneg
      have h2_le : Real.sqrt μ ^ 2 * (1 - (1 - α) ^ k) * W ^ 2 ≤ Real.sqrt μ ^ 2 * 1 * W ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hone_sub_le (sq_nonneg _)) (sq_nonneg _)
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (e k))]
    exact Real.sqrt_le_sqrt hsq'
  exact ⟨hlim, hbdd⟩

private lemma limsup_shift_le_of_limsup_le {u : ℕ → ℝ} {L : ℝ}
    (hu_nonneg : ∀ k, 0 ≤ u k)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hu : Filter.limsup u Filter.atTop ≤ L) :
    Filter.limsup (fun k ↦ u (k + 1)) Filter.atTop ≤ L := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : Filter.limsup u Filter.atTop < L + ε := lt_of_le_of_lt hu (lt_add_of_pos_right L hε)
  have hev : ∀ᶠ k in Filter.atTop, u k < L + ε :=
    Filter.eventually_lt_of_limsup_lt hlt hu_bdd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hev1 : ∀ᶠ k in Filter.atTop, u (k + 1) ≤ L + ε := by
    rw [Filter.eventually_atTop]
    exact ⟨N, fun k hk ↦ (hN (k + 1) (Nat.le_succ_of_le hk)).le⟩
  exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_nonneg fun k ↦ hu_nonneg (k + 1)) hev1

private lemma limsup_add_const_mul_le {u v : ℕ → ℝ} {c L₁ L₂ : ℝ}
    (hc : 0 ≤ c) (hu_nonneg : ∀ k, 0 ≤ u k) (hv_nonneg : ∀ k, 0 ≤ v k)
    (hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u)
    (hv_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v)
    (hu : Filter.limsup u Filter.atTop ≤ L₁)
    (hv : Filter.limsup v Filter.atTop ≤ L₂) :
    Filter.limsup (fun k ↦ u k + c * v k) Filter.atTop ≤ L₁ + c * L₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (c + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hev_u : ∀ᶠ k in Filter.atTop, u k < L₁ + δ :=
    Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hu (lt_add_of_pos_right L₁ hδ)) hu_bdd
  have hev_v : ∀ᶠ k in Filter.atTop, v k < L₂ + δ :=
    Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hv (lt_add_of_pos_right L₂ hδ)) hv_bdd
  have hev_sum : ∀ᶠ k in Filter.atTop, u k + c * v k ≤ L₁ + c * L₂ + ε := by
    filter_upwards [hev_u, hev_v] with k huk hvk
    have hmul : c * v k ≤ c * (L₂ + δ) := mul_le_mul_of_nonneg_left hvk.le hc
    have hcd : (c + 1) * δ = ε := mul_div_cancel₀ ε (by linarith)
    linarith
  exact Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_nonneg fun k ↦ add_nonneg (hu_nonneg k) (mul_nonneg hc (hv_nonneg k)))
    hev_sum

private lemma limsup_shift_add_const_mul_norm_le
    {n : Type*} [Fintype n] (e : ℕ → EuclideanSpace ℝ n) {c L : ℝ} (hc : 0 ≤ c)
    (hlim : Filter.limsup (fun k ↦ ‖e k‖) Filter.atTop ≤ L)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e k‖)) :
    Filter.limsup (fun k ↦ ‖e (k + 1)‖ + c * ‖e k‖) Filter.atTop ≤ (1 + c) * L ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e (k + 1)‖ + c * ‖e k‖) := by
  have hlim1 : Filter.limsup (fun k ↦ ‖e (k + 1)‖) Filter.atTop ≤ L :=
    limsup_shift_le_of_limsup_le (fun k ↦ norm_nonneg (e k)) hbdd hlim
  have hbdd1 : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e (k + 1)‖) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop] at hM ⊢
    obtain ⟨N, hN⟩ := hM
    exact ⟨N, fun k hk ↦ hN (k + 1) (Nat.le_succ_of_le hk)⟩
  have hlim_sum : Filter.limsup (fun k ↦ ‖e (k + 1)‖ + c * ‖e k‖) Filter.atTop ≤ (1 + c) * L := by
    have h := limsup_add_const_mul_le hc (fun k ↦ norm_nonneg (e (k + 1)))
      (fun k ↦ norm_nonneg (e k)) hbdd1 hbdd hlim1 hlim
    rwa [show L + c * L = (1 + c) * L by ring] at h
  have hbdd_sum : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖e (k + 1)‖ + c * ‖e k‖) := by
    obtain ⟨M₁, hM₁⟩ := hbdd1
    obtain ⟨M₀, hM₀⟩ := hbdd
    refine ⟨M₁ + c * M₀, ?_⟩
    rw [Filter.eventually_map] at hM₁ hM₀ ⊢
    filter_upwards [hM₁, hM₀] with k hk₁ hk₀
    exact add_le_add hk₁ (mul_le_mul_of_nonneg_left hk₀ hc)
  exact ⟨hlim_sum, hbdd_sum⟩

private lemma limsup_le_const_mul_of_pointwise
    {err innerSum : ℕ → ℝ} {K M : ℝ} (hK : 0 ≤ K)
    (herr_nonneg : ∀ k, 0 ≤ err k)
    (hpt : ∀ k, err k ≤ K * innerSum k)
    (hlim : Filter.limsup innerSum Filter.atTop ≤ M)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop innerSum) :
    Filter.limsup err Filter.atTop ≤ K * M := by
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have herr0 : ∀ k, err k ≤ 0 := fun k ↦ by simpa using hpt k
    have hle : Filter.limsup err Filter.atTop ≤ 0 :=
      Filter.limsup_le_of_le (isCoboundedUnder_le_of_nonneg herr_nonneg)
        (Filter.Eventually.of_forall herr0)
    simpa using hle
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ k in Filter.atTop, innerSum k < M + ε / K :=
      Filter.eventually_lt_of_limsup_lt
        (lt_of_le_of_lt hlim (lt_add_of_pos_right M (div_pos hε hK_pos))) hbdd
    have hev_err : ∀ᶠ k in Filter.atTop, err k ≤ K * M + ε := by
      filter_upwards [hev] with k hk
      have hmul : K * innerSum k ≤ K * M + ε := by
        have h := mul_le_mul_of_nonneg_left hk.le hK
        rwa [mul_add, mul_div_cancel₀ _ hK_pos.ne'] at h
      exact (hpt k).trans hmul
    exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_nonneg herr_nonneg) hev_err

/-- **Exact input estimation error identity (full measurement block)**: for
`G = _root_.Matrix.fromRows B D` with injective column action,
`w_hat k - w k = (PaperLib.Matrix.leftMoorePenrose G) ((e (k + 1) - A e k), -C e k)`. -/
theorem observerInputEstimate_sub_eq
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {x : ℕ → EuclideanSpace ℝ n} {y : ℕ → EuclideanSpace ℝ p} {w : ℕ → EuclideanSpace ℝ m}
    (hx : ∀ j, x (j + 1) = A.toEuclideanLin (x j) + B.toEuclideanLin (w j))
    (hy : ∀ j, y j = C.toEuclideanLin (x j) + D.toEuclideanLin (w j))
    (hG : Function.Injective (_root_.Matrix.fromRows B D).toEuclideanLin)
    (xhat : ℕ → EuclideanSpace ℝ n) (k : ℕ) :
    let G : Matrix (n ⊕ p) m ℝ := _root_.Matrix.fromRows B D
    observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G) A C xhat y k - w k =
      (PaperLib.Matrix.leftMoorePenrose G).toEuclideanLin
        (WithLp.toLp 2
          (Sum.elim ((xhat (k + 1) - x (k + 1)) - A.toEuclideanLin (xhat k - x k)).ofLp
            (-C.toEuclideanLin (xhat k - x k)).ofLp)) := by
  intro G
  have hGw : G.toEuclideanLin (w k) =
      WithLp.toLp 2
        (Sum.elim (x (k + 1) - A.toEuclideanLin (x k)).ofLp
          (y k - C.toEuclideanLin (x k)).ofLp) := by
    rw [fromRows_toEuclideanLin_apply]
    have hB : B.toEuclideanLin (w k) = x (k + 1) - A.toEuclideanLin (x k) :=
      eq_sub_of_add_eq' (hx k).symm
    have hD : D.toEuclideanLin (w k) = y k - C.toEuclideanLin (x k) :=
      eq_sub_of_add_eq' (hy k).symm
    rw [hB, hD]
  have hleft :
      (PaperLib.Matrix.leftMoorePenrose G).toEuclideanLin (G.toEuclideanLin (w k)) = w k := by
    have hmul : PaperLib.Matrix.leftMoorePenrose G * G = 1 :=
      PaperLib.Matrix.leftMoorePenrose_mul_self hG
    calc (PaperLib.Matrix.leftMoorePenrose G).toEuclideanLin (G.toEuclideanLin (w k))
        = (PaperLib.Matrix.leftMoorePenrose G * G).toEuclideanLin (w k) := by
            simp only [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_mul_same,
              LinearMap.comp_apply]
      _ = (1 : Matrix m m ℝ).toEuclideanLin (w k) := by rw [hmul]
      _ = w k := by simp [_root_.Matrix.toEuclideanLin]
  rw [observerInputEstimate_def, ← hleft, hGw, ← map_sub]
  congr 1
  ext (i | j)
  · simp [map_sub]
    ring
  · simp [map_sub]

/-- **Asymptotic unknown input reconstruction error bound (full measurement block)**:
`limsup_{k → ∞} ‖w_hat k - w k‖ ≤ ‖PaperLib.Matrix.leftMoorePenrose G‖ * (1 + ‖A‖ + ‖C‖) * √μ *
‖w‖_∞`. -/
theorem observer_limsup_input_error_le
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D (1 : Matrix n n ℝ) P Z μ)
    {x : ℕ → EuclideanSpace ℝ n} {y : ℕ → EuclideanSpace ℝ p}
    {w : ℕ → EuclideanSpace ℝ m} {xhat : ℕ → EuclideanSpace ℝ n}
    (hx : ∀ j, x (j + 1) = A.toEuclideanLin (x j) + B.toEuclideanLin (w j))
    (hy : ∀ j, y j = C.toEuclideanLin (x j) + D.toEuclideanLin (w j))
    (hxhat : ∀ j, xhat (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (xhat j) +
      (P⁻¹ * Z).toEuclideanLin (y j))
    (hw : SeqLinfBounded w)
    (hG : Function.Injective (_root_.Matrix.fromRows B D).toEuclideanLin) :
    let G : Matrix (n ⊕ p) m ℝ := _root_.Matrix.fromRows B D
    Filter.limsup
        (fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G) A C xhat y k - w k‖)
        Filter.atTop ≤
      ‖PaperLib.Matrix.leftMoorePenrose G‖ * (1 + ‖A‖ + ‖C‖) * Real.sqrt μ * seqLinfNorm w := by
  intro G
  let e : ℕ → EuclideanSpace ℝ n := fun j ↦ xhat j - x j
  have he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j) :=
    error_dynamics_of_plant_observer hx hy hxhat
  obtain ⟨hlim_e, hbdd_e⟩ := limsup_error_norm_le_and_bounded hα₀ hα₁ hsol he hw
  obtain ⟨hlim_inner, hbdd_inner⟩ := limsup_shift_add_const_mul_norm_le e
    (add_nonneg (norm_nonneg A) (norm_nonneg C)) hlim_e hbdd_e
  let err : ℕ → ℝ :=
    fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G) A C xhat y k - w k‖
  let innerSum : ℕ → ℝ := fun k ↦ ‖e (k + 1)‖ + (‖A‖ + ‖C‖) * ‖e k‖
  have hpt : ∀ k, err k ≤ ‖PaperLib.Matrix.leftMoorePenrose G‖ * innerSum k := by
    intro k
    change ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G) A C xhat y k - w k‖ ≤ _
    rw [observerInputEstimate_sub_eq hx hy hG xhat k]
    have h1 := norm_toEuclideanLin_le_l2 (PaperLib.Matrix.leftMoorePenrose G)
      (WithLp.toLp 2 (Sum.elim (e (k + 1) - A.toEuclideanLin (e k)).ofLp
        (-C.toEuclideanLin (e k)).ofLp))
    have h2 := norm_toLp_sum_elim_le (e (k + 1) - A.toEuclideanLin (e k)) (-C.toEuclideanLin (e k))
    have h3 : ‖e (k + 1) - A.toEuclideanLin (e k)‖ ≤ ‖e (k + 1)‖ + ‖A‖ * ‖e k‖ := by
      have hA := norm_toEuclideanLin_le_l2 A (e k)
      have hsub := norm_sub_le (e (k + 1)) (A.toEuclideanLin (e k))
      linarith
    have h4 : ‖-C.toEuclideanLin (e k)‖ ≤ ‖C‖ * ‖e k‖ := by
      rw [norm_neg]
      exact norm_toEuclideanLin_le_l2 C (e k)
    have hsum : ‖e (k + 1) - A.toEuclideanLin (e k)‖ + ‖-C.toEuclideanLin (e k)‖ ≤ innerSum k := by
      simp only [innerSum]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hsum) (norm_nonneg _))
  have hbound := limsup_le_const_mul_of_pointwise
    (norm_nonneg (PaperLib.Matrix.leftMoorePenrose G))
    (fun k ↦ norm_nonneg _) hpt hlim_inner hbdd_inner
  have hring :
      ‖PaperLib.Matrix.leftMoorePenrose G‖ * ((1 + (‖A‖ + ‖C‖)) * (Real.sqrt μ * seqLinfNorm w)) =
        ‖PaperLib.Matrix.leftMoorePenrose G‖ * (1 + ‖A‖ + ‖C‖) * Real.sqrt μ * seqLinfNorm w := by
    ring
  exact hbound.trans_eq hring

/-- **Exact input estimation error identity (zero-padded measurement block)**: for
`G₀ = _root_.Matrix.fromRows B (0 : Matrix p m ℝ)` with `B` having injective column action,
`w_hat k - w k = (PaperLib.Matrix.leftMoorePenrose B) (e (k + 1) - A e k)`. -/
theorem observerInputEstimate_zero_row_sub_eq
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {x : ℕ → EuclideanSpace ℝ n} {w : ℕ → EuclideanSpace ℝ m}
    (hx : ∀ j, x (j + 1) = A.toEuclideanLin (x j) + B.toEuclideanLin (w j))
    (hB : Function.Injective B.toEuclideanLin)
    (xhat : ℕ → EuclideanSpace ℝ n) (y : ℕ → EuclideanSpace ℝ p) (k : ℕ) :
    let G₀ : Matrix (n ⊕ p) m ℝ := _root_.Matrix.fromRows B (0 : Matrix p m ℝ)
    observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k =
      (PaperLib.Matrix.leftMoorePenrose B).toEuclideanLin
        ((xhat (k + 1) - x (k + 1)) - A.toEuclideanLin (xhat k - x k)) := by
  intro G₀
  have hpinv : PaperLib.Matrix.leftMoorePenrose G₀ =
      _root_.Matrix.fromCols (PaperLib.Matrix.leftMoorePenrose B) (0 : Matrix m p ℝ) :=
    PaperLib.Matrix.leftMoorePenrose_fromRows_zero hB
  rw [observerInputEstimate_def, hpinv, fromCols_zero_toEuclideanLin_apply]
  have hBw : B.toEuclideanLin (w k) = x (k + 1) - A.toEuclideanLin (x k) :=
    eq_sub_of_add_eq' (hx k).symm
  have hleft :
      (PaperLib.Matrix.leftMoorePenrose B).toEuclideanLin
        (x (k + 1) - A.toEuclideanLin (x k)) = w k := by
    have hmul : PaperLib.Matrix.leftMoorePenrose B * B = 1 :=
      PaperLib.Matrix.leftMoorePenrose_mul_self hB
    calc (PaperLib.Matrix.leftMoorePenrose B).toEuclideanLin (x (k + 1) - A.toEuclideanLin (x k))
        = (PaperLib.Matrix.leftMoorePenrose B).toEuclideanLin (B.toEuclideanLin (w k)) := by
            rw [hBw]
      _ = (PaperLib.Matrix.leftMoorePenrose B * B).toEuclideanLin (w k) := by
            simp only [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_mul_same,
              LinearMap.comp_apply]
      _ = (1 : Matrix m m ℝ).toEuclideanLin (w k) := by rw [hmul]
      _ = w k := by simp [_root_.Matrix.toEuclideanLin]
  rw [← hleft, ← map_sub]
  congr 1
  simp only [map_sub]
  abel

/-- **Asymptotic unknown input reconstruction error bound (zero-padded measurement block)**:
`limsup_{k → ∞} ‖w_hat k - w k‖ ≤ ‖PaperLib.Matrix.leftMoorePenrose G₀‖ * (1 + ‖A‖) * √μ * ‖w‖_∞`.
-/
theorem observer_limsup_input_error_zero_row_le
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D (1 : Matrix n n ℝ) P Z μ)
    {x : ℕ → EuclideanSpace ℝ n} {y : ℕ → EuclideanSpace ℝ p}
    {w : ℕ → EuclideanSpace ℝ m} {xhat : ℕ → EuclideanSpace ℝ n}
    (hx : ∀ j, x (j + 1) = A.toEuclideanLin (x j) + B.toEuclideanLin (w j))
    (hy : ∀ j, y j = C.toEuclideanLin (x j) + D.toEuclideanLin (w j))
    (hxhat : ∀ j, xhat (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (xhat j) +
      (P⁻¹ * Z).toEuclideanLin (y j))
    (hw : SeqLinfBounded w)
    (hB : Function.Injective B.toEuclideanLin) :
    let G₀ : Matrix (n ⊕ p) m ℝ := _root_.Matrix.fromRows B (0 : Matrix p m ℝ)
    Filter.limsup
        (fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖)
        Filter.atTop ≤
      ‖PaperLib.Matrix.leftMoorePenrose G₀‖ * (1 + ‖A‖) * Real.sqrt μ * seqLinfNorm w := by
  intro G₀
  let e : ℕ → EuclideanSpace ℝ n := fun j ↦ xhat j - x j
  have he : ∀ j, e (j + 1) = (A - P⁻¹ * Z * C).toEuclideanLin (e j) +
      (P⁻¹ * Z * D - B).toEuclideanLin (w j) :=
    error_dynamics_of_plant_observer hx hy hxhat
  obtain ⟨hlim_e, hbdd_e⟩ := limsup_error_norm_le_and_bounded hα₀ hα₁ hsol he hw
  obtain ⟨hlim_inner, hbdd_inner⟩ :=
    limsup_shift_add_const_mul_norm_le e (norm_nonneg A) hlim_e hbdd_e
  have hB_le_G₀ : ∀ u : EuclideanSpace ℝ n,
      ‖(PaperLib.Matrix.leftMoorePenrose B).toEuclideanLin u‖ ≤
        ‖PaperLib.Matrix.leftMoorePenrose G₀‖ * ‖u‖ := by
    intro u
    let v : EuclideanSpace ℝ (n ⊕ p) := WithLp.toLp 2 (Sum.elim u.ofLp (0 : p → ℝ))
    have hv_norm : ‖v‖ = ‖u‖ := by
      have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq]
        simp [v]
      exact le_antisymm
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg u) hsq.le)
        (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg v) hsq.symm.le)
    have hact :
        (PaperLib.Matrix.leftMoorePenrose G₀).toEuclideanLin v =
          (PaperLib.Matrix.leftMoorePenrose B).toEuclideanLin u := by
      rw [PaperLib.Matrix.leftMoorePenrose_fromRows_zero hB]
      exact fromCols_zero_toEuclideanLin_apply (PaperLib.Matrix.leftMoorePenrose B) u 0
    rw [← hact, ← hv_norm]
    exact norm_toEuclideanLin_le_l2 (PaperLib.Matrix.leftMoorePenrose G₀) v
  let err : ℕ → ℝ :=
    fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖
  let innerSum : ℕ → ℝ := fun k ↦ ‖e (k + 1)‖ + ‖A‖ * ‖e k‖
  have hpt : ∀ k, err k ≤ ‖PaperLib.Matrix.leftMoorePenrose G₀‖ * innerSum k := by
    intro k
    change ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖ ≤ _
    rw [observerInputEstimate_zero_row_sub_eq hx hB xhat y k]
    have h1 := hB_le_G₀ (e (k + 1) - A.toEuclideanLin (e k))
    have h2 : ‖e (k + 1) - A.toEuclideanLin (e k)‖ ≤ innerSum k := by
      have hA := norm_toEuclideanLin_le_l2 A (e k)
      have hsub := norm_sub_le (e (k + 1)) (A.toEuclideanLin (e k))
      simp only [innerSum]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have hbound := limsup_le_const_mul_of_pointwise
    (norm_nonneg (PaperLib.Matrix.leftMoorePenrose G₀))
    (fun k ↦ norm_nonneg _) hpt hlim_inner hbdd_inner
  have hring :
      ‖PaperLib.Matrix.leftMoorePenrose G₀‖ * ((1 + ‖A‖) * (Real.sqrt μ * seqLinfNorm w)) =
        ‖PaperLib.Matrix.leftMoorePenrose G₀‖ * (1 + ‖A‖) * Real.sqrt μ * seqLinfNorm w := by
    ring
  exact hbound.trans_eq hring

end InputReconstruction

/-! ### 5. Planar Observer Example and Pseudoinverse Scaling Sharpness -/

section PlanarSharpness

/-- Inverse of a nonzero scalar multiple `c • 1` of the identity matrix. -/
theorem smul_one_inv {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  refine _root_.Matrix.inv_eq_left_inv ?_
  rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- Sufficient scalar Schur-complement criterion for `(p • 1, z • 1, μ)` to be an
$\ell_\infty$-gain observer LMI solution when `(A, B, C, D, H) = (a • 1, b • 1, c • 1, d • 1, 1)`.
-/
theorem isObserverLmiSolution_smul_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {α a b c d p z μ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hp : 0 < p) (hμ : 0 < μ)
    (hperf_le : 1 / p ≤ μ)
    (hobs_le : (p * a - z * c) ^ 2 / ((1 - α) * p) + (z * d - p * b) ^ 2 / α ≤ p) :
    IsObserverLmiSolution α
      (a • (1 : Matrix n n ℝ)) (b • (1 : Matrix n n ℝ))
      (c • (1 : Matrix n n ℝ)) (d • (1 : Matrix n n ℝ))
      (1 : Matrix n n ℝ) (p • (1 : Matrix n n ℝ)) (z • (1 : Matrix n n ℝ)) μ := by
  let A : Matrix n n ℝ := a • 1
  let B : Matrix n n ℝ := b • 1
  let C : Matrix n n ℝ := c • 1
  let D : Matrix n n ℝ := d • 1
  let H : Matrix n n ℝ := 1
  let P : Matrix n n ℝ := p • 1
  let Z : Matrix n n ℝ := z • 1
  have hP_herm : P.IsHermitian :=
    IsSelfAdjoint.smul (star_trivial p : IsSelfAdjoint p) _root_.Matrix.isHermitian_one
  have hP_pos : P.PosDef := by
    refine _root_.Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hP_herm, fun v hv ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hsum_pos : 0 < ∑ i : n, v i * v i :=
      lt_of_lt_of_le (mul_self_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ i₀))
    have hdot : star v ⬝ᵥ (P *ᵥ v) = p * ∑ i : n, v i * v i := by
      simp only [P, dotProduct, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec, star_trivial,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    rw [hdot]
    exact mul_pos hp hsum_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h1αp : 0 < (1 - α) * p := mul_pos h1α hp
  have hPAZC : P * A - Z * C = (p * a - z * c) • (1 : Matrix n n ℝ) := by
    simp only [P, A, Z, C, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul,
      smul_smul, ← sub_smul, mul_comm a p, mul_comm c z]
  have hZDPB : Z * D - P * B = (z * d - p * b) • (1 : Matrix n n ℝ) := by
    simp only [Z, D, P, B, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul,
      smul_smul, ← sub_smul, mul_comm d z, mul_comm b p]
  have hobs : (-observerLmiMatrix α A B C D P Z).PosSemidef := by
    refine _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_observerLmiMatrix hP_pos.isHermitian).neg, fun v ↦ ?_⟩
    set x : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inl ∘ Sum.inl)
    set w : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inl ∘ Sum.inr)
    set z' : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inr)
    have hv_eq : WithLp.toLp 2 v =
        WithLp.toLp 2 (Sum.elim (Sum.elim x.ofLp w.ofLp) z'.ofLp) := by
      ext ((i | j) | k) <;> rfl
    have hdot : star v ⬝ᵥ ((-observerLmiMatrix α A B C D P Z) *ᵥ v) =
        -⟪WithLp.toLp 2 v, (observerLmiMatrix α A B C D P Z).toEuclideanLin
          (WithLp.toLp 2 v)⟫_ℝ := by
      rw [_root_.Matrix.neg_mulVec, dotProduct_neg, dotProduct_mulVec_eq_inner_euclid]
    rw [hdot, hv_eq, inner_toEuclideanLin_observerLmiMatrix, hPAZC, hZDPB]
    have hxPx : ⟪x, P.toEuclideanLin x⟫_ℝ = p * ‖x‖ ^ 2 := by
      simp [P, _root_.Matrix.toEuclideanLin, real_inner_smul_right]
    have hzPz : ⟪z', P.toEuclideanLin z'⟫_ℝ = p * ‖z'‖ ^ 2 := by
      simp [P, _root_.Matrix.toEuclideanLin, real_inner_smul_right]
    have hcross : ⟪z', ((p * a - z * c) • (1 : Matrix n n ℝ)).toEuclideanLin x +
        ((z * d - p * b) • (1 : Matrix n n ℝ)).toEuclideanLin w⟫_ℝ =
        (p * a - z * c) * ⟪z', x⟫_ℝ + (z * d - p * b) * ⟪z', w⟫_ℝ := by
      simp [_root_.Matrix.toEuclideanLin, inner_add_right, real_inner_smul_right]
    rw [hxPx, hzPz, hcross]
    let r : ℝ := p * a - z * c
    let s : ℝ := z * d - p * b
    let k₁ : ℝ := r / ((1 - α) * p)
    let k₂ : ℝ := s / α
    have hsq₁ : ‖x - k₁ • z'‖ ^ 2 = ‖x‖ ^ 2 - 2 * k₁ * ⟪z', x⟫_ℝ + k₁ ^ 2 * ‖z'‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm x z']
      ring
    have hsq₂ : ‖w - k₂ • z'‖ ^ 2 = ‖w‖ ^ 2 - 2 * k₂ * ⟪z', w⟫_ℝ + k₂ ^ 2 * ‖z'‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm w z']
      ring
    have hid : -((α - 1) * (p * ‖x‖ ^ 2) - α * ‖w‖ ^ 2 +
        2 * (r * ⟪z', x⟫_ℝ + s * ⟪z', w⟫_ℝ) - p * ‖z'‖ ^ 2) =
        (1 - α) * p * ‖x - k₁ • z'‖ ^ 2 + α * ‖w - k₂ • z'‖ ^ 2 +
          (p - r ^ 2 / ((1 - α) * p) - s ^ 2 / α) * ‖z'‖ ^ 2 := by
      rw [hsq₁, hsq₂]
      simp only [k₁, k₂]
      field_simp [h1αp.ne', hα₀.ne']
      ring
    rw [hid]
    have hrem : 0 ≤ p - r ^ 2 / ((1 - α) * p) - s ^ 2 / α := sub_nonneg.mpr (by linarith)
    positivity
  have hperf : (perfLmiMatrix P H μ).PosSemidef := by
    refine _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_perfLmiMatrix hP_pos.isHermitian H μ, fun v ↦ ?_⟩
    set x : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inl)
    set y : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inr)
    have hv_eq : WithLp.toLp 2 v = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by
      ext (i | j) <;> rfl
    have hdot : star v ⬝ᵥ ((perfLmiMatrix P H μ) *ᵥ v) =
        ⟪WithLp.toLp 2 v, (perfLmiMatrix P H μ).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ :=
      dotProduct_mulVec_eq_inner_euclid (perfLmiMatrix P H μ) v
    rw [hdot, hv_eq, inner_toEuclideanLin_perfLmiMatrix]
    have hxPx : ⟪x, P.toEuclideanLin x⟫_ℝ = p * ‖x‖ ^ 2 := by
      simp [P, _root_.Matrix.toEuclideanLin, real_inner_smul_right]
    have hyHx : ⟪y, H.toEuclideanLin x⟫_ℝ = ⟪y, x⟫_ℝ := by
      simp [H, _root_.Matrix.toEuclideanLin]
    rw [hxPx, hyHx]
    have hsq : ‖x + (1 / p) • y‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * (1 / p) * ⟪y, x⟫_ℝ + (1 / p) ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm x y]
      ring
    have hid : p * ‖x‖ ^ 2 + 2 * ⟪y, x⟫_ℝ + μ * ‖y‖ ^ 2 =
        p * ‖x + (1 / p) • y‖ ^ 2 + (μ - 1 / p) * ‖y‖ ^ 2 := by
      rw [hsq]
      field_simp [hp.ne']
      ring
    rw [hid]
    exact add_nonneg (mul_nonneg hp.le (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hperf_le) (sq_nonneg _))
  exact ⟨hP_pos, hμ, hobs, hperf⟩

-- Planar observer LMI feasibility example on `Fin 2`: for `α = 1 / 2`, `A = 1`,
-- `B = (3 / 20) • 1`, `C = 1`, `D = (1 / 2) • 1`, `H = 1`, the triple
-- `(P, Z, μ) = (25 • 1, (39 / 4) • 1, 441 / 10000)` is an `ℓ_∞`-gain observer LMI solution
-- with `P⁻¹ * Z = (39 / 100) • 1`, `A - (P⁻¹ * Z) * C = (61 / 100) • 1`, and `√μ = 21 / 100`.
example :
    let α : ℝ := 1 / 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (3 / 20 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (25 : ℝ) • 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := (39 / 4 : ℝ) • 1
    let μ : ℝ := 441 / 10000
    IsObserverLmiSolution α A B C D H P Z μ ∧
      P⁻¹ * Z = (39 / 100 : ℝ) • 1 ∧
      A - (P⁻¹ * Z) * C = (61 / 100 : ℝ) • 1 ∧
      Real.sqrt μ = 21 / 100 := by
  dsimp only
  have hsol : IsObserverLmiSolution (1 / 2 : ℝ)
      ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((3 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((39 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (441 / 10000 : ℝ) :=
    isObserverLmiSolution_smul_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)] at hsol
  have hL : ((25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
      ((39 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (39 / 100 : ℝ) • 1 := by
    rw [smul_one_inv (by norm_num), _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
      _root_.Matrix.one_mul, smul_smul]
    norm_num
  have hQ : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (((25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
        ((39 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) * 1 = (61 / 100 : ℝ) • 1 := by
    rw [hL, _root_.Matrix.mul_one,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (39 / 100 : ℝ) • 1 =
        (1 - 39 / 100 : ℝ) • 1 by rw [sub_smul, one_smul]]
    norm_num
  have hsqrt : Real.sqrt (441 / 10000 : ℝ) = 21 / 100 := by
    rw [show (441 / 10000 : ℝ) = (21 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hsol, hL, hQ, hsqrt⟩

/-- **Planar pseudoinverse scaling sharpness theorem on `Fin 2`**: for the same plant with
`P = (184 / 25) • 1`, `Z = (4 / 5) • P`, `μ = 25 / 184`, `w k = (-1)^k e₀`, and zero initial
states, `(P, Z, μ)` is an $\ell_\infty$-gain observer LMI solution with `‖w‖_∞ = 1`, while the
zero-padded pseudoinverse input estimator has asymptotic error `25 / 9 > 3 √μ ‖w‖_∞`. -/
theorem planar_input_scaling_sharpness :
    let α : ℝ := 1 / 2
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (3 / 20 : ℝ) • 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (184 / 25 : ℝ) • 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := (4 / 5 : ℝ) • P
    let μ : ℝ := 25 / 184
    let L : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹ * Z
    let Q : Matrix (Fin 2) (Fin 2) ℝ := A - L * C
    let G₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
      _root_.Matrix.fromRows B (0 : Matrix (Fin 2) (Fin 2) ℝ)
    let w : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ ((-1 : ℝ) ^ k) • EuclideanSpace.single 0 1
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec 0 fun j xj ↦ A.toEuclideanLin xj + B.toEuclideanLin (w j)
    let y : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ C.toEuclideanLin (x j) + D.toEuclideanLin (w j)
    let xhat : ℕ → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec 0 fun j xhatj ↦ Q.toEuclideanLin xhatj + L.toEuclideanLin (y j)
    IsObserverLmiSolution α A B C D H P Z μ ∧
      SeqLinfBounded w ∧
      seqLinfNorm w = 1 ∧
      Filter.limsup
        (fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖)
        Filter.atTop = 25 / 9 ∧
      3 * Real.sqrt μ * seqLinfNorm w <
        Filter.limsup
          (fun k ↦
            ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖)
          Filter.atTop := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set B : Matrix (Fin 2) (Fin 2) ℝ := (3 / 20 : ℝ) • 1
  set C : Matrix (Fin 2) (Fin 2) ℝ := 1
  set D : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  set P : Matrix (Fin 2) (Fin 2) ℝ := (184 / 25 : ℝ) • 1
  set Z : Matrix (Fin 2) (Fin 2) ℝ := (4 / 5 : ℝ) • P
  set μ : ℝ := 25 / 184
  set L : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹ * Z
  set Q : Matrix (Fin 2) (Fin 2) ℝ := A - L * C
  set G₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ :=
    _root_.Matrix.fromRows B (0 : Matrix (Fin 2) (Fin 2) ℝ)
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set w : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ ((-1 : ℝ) ^ k) • e₀
  set x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 fun j xj ↦ A.toEuclideanLin xj + B.toEuclideanLin (w j)
  set y : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ C.toEuclideanLin (x j) + D.toEuclideanLin (w j)
  set xhat : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 fun j xhatj ↦ Q.toEuclideanLin xhatj + L.toEuclideanLin (y j)
  have hZ_eq : Z = (736 / 125 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [Z, P, smul_smul]
    norm_num
  have hsol : IsObserverLmiSolution (1 / 2 : ℝ) A B C D (1 : Matrix (Fin 2) (Fin 2) ℝ) P Z μ := by
    have hraw := isObserverLmiSolution_smul_one (n := Fin 2) (α := 1 / 2)
      (a := 1) (b := 3 / 20) (c := 1) (d := 1 / 2) (p := 184 / 25) (z := 736 / 125) (μ := 25 / 184)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), ← hZ_eq] at hraw
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hw_norm : ∀ k, ‖w k‖ = 1 := fun k ↦ by
    simp [w, norm_smul, he₀_norm]
  have hw_bdd : SeqLinfBounded w := by
    rw [seqLinfBounded_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [hw_norm k]
  have hw_linf : seqLinfNorm w = 1 := by
    refine le_antisymm (seqLinfNorm_le fun k ↦ (hw_norm k).le) ?_
    simpa [hw_norm 0] using norm_le_seqLinfNorm hw_bdd 0
  have hL : L = (4 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show L = P⁻¹ * Z from rfl, hZ_eq, show P = (184 / 25 : ℝ) • 1 from rfl,
      smul_one_inv (by norm_num), _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
      _root_.Matrix.one_mul, smul_smul]
    norm_num
  have hQ : Q = (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show Q = A - L * C from rfl, hL, show A = 1 from rfl, show C = 1 from rfl,
      _root_.Matrix.mul_one,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) - (4 / 5 : ℝ) • 1 =
        (1 - 4 / 5 : ℝ) • 1 by rw [sub_smul, one_smul]]
    norm_num
  have hLDB : L * D - B = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hL, show D = (1 / 2 : ℝ) • 1 from rfl, show B = (3 / 20 : ℝ) • 1 from rfl,
      _root_.Matrix.smul_mul, _root_.Matrix.mul_smul, _root_.Matrix.one_mul, smul_smul, ← sub_smul]
    norm_num
  have hx_rec : ∀ j, x (j + 1) = A.toEuclideanLin (x j) + B.toEuclideanLin (w j) := fun _ ↦ rfl
  have hy_rec : ∀ j, y j = C.toEuclideanLin (x j) + D.toEuclideanLin (w j) := fun _ ↦ rfl
  have hxhat_rec : ∀ j, xhat (j + 1) = Q.toEuclideanLin (xhat j) + L.toEuclideanLin (y j) :=
    fun _ ↦ rfl
  let e : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ xhat j - x j
  have he_rec : ∀ j, e (j + 1) = (1 / 5 : ℝ) • e j + (1 / 4 : ℝ) • w j := by
    intro j
    have herr := error_dynamics_of_plant_observer hx_rec hy_rec
      (fun m ↦ by simpa only [L, Q] using hxhat_rec m) j
    change e (j + 1) = Q.toEuclideanLin (e j) + (L * D - B).toEuclideanLin (w j) at herr
    rw [herr, hQ, hLDB]
    simp [_root_.Matrix.toEuclideanLin]
  have he_closed : ∀ k : ℕ,
      e k = ((5 / 24 : ℝ) * ((1 / 5 : ℝ) ^ k - (-1 : ℝ) ^ k)) • e₀ := by
    intro k
    induction k with
    | zero =>
      simp [e, xhat, x]
    | succ k ih =>
      rw [he_rec k, ih, smul_smul, smul_smul, ← add_smul]
      congr 1
      rw [pow_succ, pow_succ]
      ring
  have hB_inj : Function.Injective B.toEuclideanLin := by
    intro u v huv
    have huv' : (3 / 20 : ℝ) • u = (3 / 20 : ℝ) • v := by
      simpa [B, _root_.Matrix.toEuclideanLin] using huv
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num) huv'
  have hB_pinv :
      PaperLib.Matrix.leftMoorePenrose B = (20 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [PaperLib.Matrix.leftMoorePenrose_def]
    have hBT : Bᵀ = (3 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [B]
    have hBTB : Bᵀ * B = (9 / 400 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hBT, show B = (3 / 20 : ℝ) • 1 from rfl, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
        _root_.Matrix.one_mul, smul_smul]
      norm_num
    rw [hBTB, smul_one_inv (by norm_num), hBT, _root_.Matrix.smul_mul, _root_.Matrix.mul_smul,
      _root_.Matrix.one_mul, smul_smul]
    norm_num
  have herr_norm : ∀ k : ℕ,
      ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖ =
        |(25 / 9 : ℝ) - (10 / 9 : ℝ) * (-1 / 5 : ℝ) ^ k| := by
    intro k
    rw [observerInputEstimate_zero_row_sub_eq hx_rec hB_inj xhat y k, hB_pinv]
    have hAek : A.toEuclideanLin (e k) = e k := by
      simp [A, _root_.Matrix.toEuclideanLin]
    change ‖((20 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
      (e (k + 1) - A.toEuclideanLin (e k))‖ = _
    rw [hAek, he_closed (k + 1), he_closed k, ← sub_smul]
    have hact : (((20 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
        (((5 / 24 : ℝ) * ((1 / 5 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) -
          (5 / 24 : ℝ) * ((1 / 5 : ℝ) ^ k - (-1 : ℝ) ^ k)) • e₀)) =
        (((-1 : ℝ) ^ k) * ((25 / 9 : ℝ) - (10 / 9 : ℝ) * (-1 / 5 : ℝ) ^ k)) • e₀ := by
      rw [_root_.Matrix.toEuclideanLin.map_smul, LinearMap.smul_apply, map_smul,
        _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_one, LinearMap.id_apply, smul_smul]
      congr 1
      have hpow_neg : (-1 : ℝ) ^ k * (-1 / 5 : ℝ) ^ k = (1 / 5 : ℝ) ^ k := by
        rw [← mul_pow]
        norm_num
      calc (20 / 3 : ℝ) * ((5 / 24 : ℝ) * ((1 / 5 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) -
            (5 / 24 : ℝ) * ((1 / 5 : ℝ) ^ k - (-1 : ℝ) ^ k))
          = (25 / 9 : ℝ) * (-1 : ℝ) ^ k - (10 / 9 : ℝ) * (1 / 5 : ℝ) ^ k := by
              rw [pow_succ, pow_succ]
              ring
        _ = (-1 : ℝ) ^ k * ((25 / 9 : ℝ) - (10 / 9 : ℝ) * (-1 / 5 : ℝ) ^ k) := by
              rw [← hpow_neg]
              ring
    rw [hact, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have hlim : Filter.limsup
      (fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖)
      Filter.atTop = 25 / 9 := by
    simp_rw [herr_norm]
    have hpow : Filter.Tendsto (fun k : ℕ ↦ (-1 / 5 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    have hsub : Filter.Tendsto (fun k : ℕ ↦ (25 / 9 : ℝ) - (10 / 9 : ℝ) * (-1 / 5 : ℝ) ^ k)
        Filter.atTop (nhds (25 / 9 - (10 / 9) * 0)) :=
      tendsto_const_nhds.sub (hpow.const_mul (10 / 9))
    have habs : Filter.Tendsto (fun k : ℕ ↦ |(25 / 9 : ℝ) - (10 / 9 : ℝ) * (-1 / 5 : ℝ) ^ k|)
        Filter.atTop (nhds |(25 / 9 : ℝ) - (10 / 9) * 0|) :=
      hsub.abs
    have hlim_val : |(25 / 9 : ℝ) - (10 / 9) * 0| = 25 / 9 := by norm_num
    rw [hlim_val] at habs
    exact habs.limsup_eq
  have hlt : 3 * Real.sqrt μ * seqLinfNorm w <
      Filter.limsup
        (fun k ↦ ‖observerInputEstimate (PaperLib.Matrix.leftMoorePenrose G₀) A C xhat y k - w k‖)
        Filter.atTop := by
    rw [hw_linf, hlim]
    have hsq : (3 * Real.sqrt μ * 1) ^ 2 < (25 / 9 : ℝ) ^ 2 := by
      rw [mul_one, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num [μ]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  exact ⟨hsol, hw_bdd, hw_linf, hlim, hlt⟩

end PlanarSharpness

end PaperLib.Dynamics
