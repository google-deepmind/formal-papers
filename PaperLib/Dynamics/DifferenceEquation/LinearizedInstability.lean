module

public import PaperLib.Dynamics.DifferenceEquation.Stability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Nonlinear Linearized Instability and Reducible Nonnegative Cone Repulsion

This module complements `PaperLib.Dynamics.DifferenceEquation.Stability` with discrete-time
Lyapunov instability criteria for autonomous difference equations $x_{n+1} = f(x_n)$ at fixed
points whose linearization admits a supercritical mode, formalized under standard Lean axioms:

1. **Reducible nonnegative cone instability**: if an entrywise nonnegative matrix $A$ admits a
   nonzero entrywise nonnegative left eigenvector $A^{\mathsf{T}} u = r u$ or right eigenvector
   $A v = r v$ with $r > 0$, and $\theta (A x)_i \le f(x)_i$ near $0$ on the nonnegative orthant
   for some $\theta > r^{-1}$, then $0$ is not Lyapunov stable relative to $\{x \mid \forall i,
   0 \le x_i\}$ (`Dynamics.not_isDiscreteLyapunovStableIn_nonneg_of_left_mul_ge`,
   `Dynamics.not_isDiscreteLyapunovStableIn_nonneg_of_mulVec_ge`, and projection-matrix
   corollaries `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_left_eig` and
   `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_nonneg_eig`).
2. **Invariant-cone Fr\'echet linearized instability**: on real seminormed spaces, if
   $f(x^*) = x^*$ has Fr\'echet derivative $L$ with continuous linear maps $\pi_u, \pi_s$ obeying
   $\|y\| \le C \max(\|\pi_u y\|, \|\pi_s y\|)$, $\gamma \|\pi_u y\| \le \|\pi_u(L y)\|$, and
   $\|\pi_s(L y)\| \le \beta \|\pi_s y\|$ ($0 \le \beta < \gamma$, $1 < \gamma$), then every cone
   perturbation $x^* + c v \in s$ forces $\neg \mathrm{IsDiscreteLyapunovStableIn}(f, s, x^*)$
   (`Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting` and
   `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_splitting`).
3. **Dominant real eigenpair and symmetric $\{\pm \mu\}$ criteria**: Ostrowski multi-step norms on
   deflated complements yield instability for dominant real semisimple eigenpairs
   (`Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_dominant_eigenpair`) and symmetric
   supercritical pairs $\{\mu, -\mu\}$ with $\mu > 1$
   (`Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_eigenpair` and
   `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero`).
4. **Witnesses**: reducible, nonlinear saddle, nonlinear bipartite, and unit-circle sharpness
   witnesses on `Fin 2 → ℝ` and `Fin 3 → ℝ`.

## Main declarations

- `Dynamics.not_isDiscreteLyapunovStableIn_nonneg_of_left_mul_ge`,
  `Dynamics.not_isDiscreteLyapunovStableIn_nonneg_of_mulVec_ge`,
  `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_left_eig`,
  `Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_nonneg_eig`.
- `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting`,
  `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_splitting`.
- `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_dominant_eigenpair`,
  `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_eigenpair`,
  `Dynamics.not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero`.
- `Dynamics.not_isDiscreteLyapunovStableIn_upperTriangular_finTwo`,
  `Dynamics.not_isDiscreteLyapunovStable_nonlinearSaddle_finTwo`,
  `Dynamics.not_isDiscreteLyapunovStableIn_nonlinearBipartite_finThree`,
  `Dynamics.isDiscreteLyapunovStable_quarterTurn_finTwo`.

## References

* Yogesh Trivedi, Ram Singh, Anushaya Mohapatra, *The evolutionary stability of partial
  migration with Allee effects*, arXiv:2203.00321 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology

namespace Dynamics

/-! ### 1. Reducible nonnegative cone instability -/

section NonnegConeInstability

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma exists_pos_coord_of_nonneg_ne_zero {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0) :
    ∃ i₀ : ι, 0 < w i₀ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  exact ⟨i₀, (hw i₀).lt_of_ne' hi₀⟩

private lemma dotProduct_mulVec_of_transpose_eig {J : Matrix ι ι ℝ} {u : ι → ℝ} {μ : ℝ}
    (hJu : Jᵀ *ᵥ u = μ • u) (y : ι → ℝ) : u ⬝ᵥ (J *ᵥ y) = μ * (u ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJu, smul_dotProduct, smul_eq_mul]

private lemma eventually_mul_le_of_tendsto_nhdsWithin
    {P : (ι → ℝ) → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto P (𝓝[{x : ι → ℝ | ∀ k, 0 ≤ x k}] 0) (𝓝 A))
    (hP_zero : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, A i j = 0 → 0 ≤ P x i j) :
    ∃ θ > r⁻¹, ∃ ε₀ > 0, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ →
      ∀ i, θ * (A *ᵥ x) i ≤ (P x *ᵥ x) i := by
  let s : Set (ι → ℝ) := {x : ι → ℝ | ∀ k, 0 ≤ x k}
  have hinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let θ : ℝ := (r⁻¹ + 1) / 2
  have hev_pair : ∀ p : ι × ι, ∀ᶠ x in 𝓝[s] 0, θ * A p.1 p.2 ≤ P x p.1 p.2 := fun ⟨i, j⟩ ↦ by
    rcases eq_or_lt_of_le (hA i j) with hzero | hpos
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa [← hzero] using hP_zero x hx i j hzero.symm
    · exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hlim) i)) j).eventually
        (Ici_mem_nhds (by dsimp only [θ]; nlinarith : θ * A i j < A i j))
  obtain ⟨ε₀, hε₀, hball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (eventually_all.mpr hev_pair))
  refine ⟨θ, by dsimp only [θ]; linarith, ε₀, hε₀, fun x hx hxε i ↦ ?_⟩
  have hentry := hball (by rwa [dist_zero_right]) hx
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hentry (i, j)) (hx j)

/-- **Reducible nonnegative left-eigenvector instability**: if `A : Matrix ι ι ℝ` is entrywise
nonnegative and admits a nonzero nonnegative left eigenvector `Aᵀ *ᵥ u = r • u` (`0 < r`), and
`θ * (A *ᵥ x) i ≤ f x i` on `{x | ∀ i, 0 ≤ x i} ∩ {x | ‖x‖ < ε₀}` (`r⁻¹ < θ`, `0 < ε₀`), then `0`
is not discrete-time Lyapunov stable relative to `{x | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_nonneg_of_left_mul_ge
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0) {r : ℝ} (hr : 0 < r) (hAu : Aᵀ *ᵥ u = r • u)
    {θ ε₀ : ℝ} (hθ : r⁻¹ < θ) (hε₀ : 0 < ε₀)
    (hcone : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ → ∀ i, θ * (A *ᵥ x) i ≤ f x i) :
    ¬ IsDiscreteLyapunovStableIn f {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  intro hstab
  obtain ⟨i₀, hui₀⟩ := exists_pos_coord_of_nonneg_ne_zero hu hu_ne
  have hθ_pos : 0 < θ := (inv_pos.mpr hr).trans hθ
  let q : ℝ := θ * r
  have hq_gt_one : 1 < q := by
    simpa [q, inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_right hθ hr
  have hu_norm_pos : 0 < ‖u‖ := hui₀.trans_le
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i₀))
  have huu_pos : 0 < u ⬝ᵥ u := (mul_pos hui₀ hui₀).trans_le
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hu i) (hu i)) (Finset.mem_univ i₀))
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStableIn_iff_norm.mp hstab) ε₀ hε₀
  let c : ℝ := min δ ε₀ / (2 * ‖u‖)
  have hc_pos : 0 < c := div_pos (lt_min hδ_pos hε₀) (by positivity)
  let x₀ : ι → ℝ := c • u
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ mul_nonneg hc_pos.le (hu i)
  have hx₀_norm : ‖x₀‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have h1 : c * ‖u‖ = min δ ε₀ / 2 := by dsimp only [c]; field_simp [hu_norm_pos.ne']
    linarith [min_le_left δ ε₀]
  have horbit_lt : ∀ n : ℕ, ‖f^[n] x₀‖ < ε₀ := fun n ↦ by
    simpa using hδ x₀ hx₀_nn (by simpa using hx₀_norm) n
  have horbit_step : ∀ n : ℕ, (∀ i, 0 ≤ f^[n] x₀ i) ∧ q ^ n * (u ⬝ᵥ x₀) ≤ u ⬝ᵥ f^[n] x₀ := by
    intro n; induction n with
    | zero => exact ⟨hx₀_nn, by simp⟩
    | succ n ih =>
      have hstep := hcone (f^[n] x₀) ih.1 (horbit_lt n)
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [Function.iterate_succ_apply']
        exact (mul_nonneg hθ_pos.le (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hA i j) (ih.1 j))).trans (hstep i)
      · rw [Function.iterate_succ_apply']
        have hsum_le : θ * (u ⬝ᵥ (A *ᵥ f^[n] x₀)) ≤ u ⬝ᵥ f (f^[n] x₀) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ ↦ by
            linarith [mul_le_mul_of_nonneg_left (hstep i) (hu i)]
        calc q ^ (n + 1) * (u ⬝ᵥ x₀) = q * (q ^ n * (u ⬝ᵥ x₀)) := by rw [pow_succ']; ring
          _ ≤ q * (u ⬝ᵥ f^[n] x₀) := mul_le_mul_of_nonneg_left ih.2 (by positivity)
          _ = θ * (u ⬝ᵥ (A *ᵥ f^[n] x₀)) := by
              dsimp only [q]; rw [dotProduct_mulVec_of_transpose_eig hAu]; ring
          _ ≤ u ⬝ᵥ f (f^[n] x₀) := hsum_le
  let S : ℝ := ∑ i : ι, u i
  have hS_pos : 0 < S :=
    hui₀.trans_le (Finset.single_le_sum (fun i _ ↦ hu i) (Finset.mem_univ i₀))
  have hux₀_pos : 0 < u ⬝ᵥ x₀ := by
    simpa [x₀, dotProduct_smul, smul_eq_mul] using mul_pos hc_pos huu_pos
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
    ((S * ε₀) / (u ⬝ᵥ x₀))).exists
  have hle : u ⬝ᵥ f^[N] x₀ ≤ S * ε₀ := by
    calc u ⬝ᵥ f^[N] x₀ ≤ ∑ i : ι, u i * ‖f^[N] x₀‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f^[N] x₀) i)) (hu i)
      _ = S * ‖f^[N] x₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ S * ε₀ := mul_le_mul_of_nonneg_left (horbit_lt N).le hS_pos.le
  linarith [((div_lt_iff₀ hux₀_pos).mp hN).trans_le (horbit_step N).2]

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_nonneg_of_left_mul_ge`. -/
theorem not_isDiscreteLyapunovStable_of_nonneg_left_mul_ge
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0) {r : ℝ} (hr : 0 < r) (hAu : Aᵀ *ᵥ u = r • u)
    {θ ε₀ : ℝ} (hθ : r⁻¹ < θ) (hε₀ : 0 < ε₀)
    (hcone : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ → ∀ i, θ * (A *ᵥ x) i ≤ f x i) :
    ¬ IsDiscreteLyapunovStable f 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_nonneg_of_left_mul_ge hA hu hu_ne hr hAu hθ hε₀ hcone
    (h.isDiscreteLyapunovStableIn _)

/-- **Reducible nonnegative right-eigenvector instability**: if `A : Matrix ι ι ℝ` is entrywise
nonnegative and admits a nonzero nonnegative right eigenvector `A *ᵥ v = r • v` (`0 < r`), and
`θ * (A *ᵥ x) i ≤ f x i` on `{x | ∀ i, 0 ≤ x i} ∩ {x | ‖x‖ < ε₀}` (`r⁻¹ < θ`, `0 < ε₀`), then `0`
is not discrete-time Lyapunov stable relative to `{x | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_nonneg_of_mulVec_ge
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_ne : v ≠ 0) {r : ℝ} (hr : 0 < r) (hAv : A *ᵥ v = r • v)
    {θ ε₀ : ℝ} (hθ : r⁻¹ < θ) (hε₀ : 0 < ε₀)
    (hcone : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ → ∀ i, θ * (A *ᵥ x) i ≤ f x i) :
    ¬ IsDiscreteLyapunovStableIn f {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  intro hstab
  obtain ⟨i₀, hvi₀⟩ := exists_pos_coord_of_nonneg_ne_zero hv hv_ne
  have hθ_pos : 0 < θ := (inv_pos.mpr hr).trans hθ
  let q : ℝ := θ * r
  have hq_gt_one : 1 < q := by
    simpa [q, inv_mul_cancel₀ hr.ne'] using mul_lt_mul_of_pos_right hθ hr
  have hv_norm_pos : 0 < ‖v‖ := hvi₀.trans_le
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i₀))
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStableIn_iff_norm.mp hstab) ε₀ hε₀
  let c : ℝ := min δ ε₀ / (2 * ‖v‖)
  have hc_pos : 0 < c := div_pos (lt_min hδ_pos hε₀) (by positivity)
  let x₀ : ι → ℝ := c • v
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ mul_nonneg hc_pos.le (hv i)
  have hx₀_norm : ‖x₀‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have h1 : c * ‖v‖ = min δ ε₀ / 2 := by dsimp only [c]; field_simp [hv_norm_pos.ne']
    linarith [min_le_left δ ε₀]
  have horbit_lt : ∀ n : ℕ, ‖f^[n] x₀‖ < ε₀ := fun n ↦ by
    simpa using hδ x₀ hx₀_nn (by simpa using hx₀_norm) n
  have horbit_ge : ∀ n : ℕ, ∀ i : ι, q ^ n * x₀ i ≤ f^[n] x₀ i := by
    intro n; induction n with
    | zero => intro i; simp
    | succ n ih =>
      have hfn_nn : ∀ j, 0 ≤ f^[n] x₀ j := fun j ↦
        (mul_nonneg (pow_nonneg (zero_lt_one.trans hq_gt_one).le n) (hx₀_nn j)).trans (ih j)
      intro i; rw [Function.iterate_succ_apply']
      calc q ^ (n + 1) * x₀ i = θ * (q ^ n * c * (r * v i)) := by
            dsimp only [q, x₀]; simp only [Pi.smul_apply, smul_eq_mul]; rw [pow_succ']; ring
        _ = θ * ∑ j : ι, A i j * (q ^ n * x₀ j) := by
            have hAvi : r * v i = (A *ᵥ v) i := (congr_fun hAv i).symm
            rw [hAvi]
            simp only [Matrix.mulVec, dotProduct, x₀, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            congr 1; ext j; ring
        _ ≤ θ * ∑ j : ι, A i j * f^[n] x₀ j := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hA i j)) hθ_pos.le
        _ ≤ f (f^[n] x₀) i := hcone (f^[n] x₀) hfn_nn (horbit_lt n) i
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
    (ε₀ / x₀ i₀)).exists
  have hgt_ε : ε₀ < f^[N] x₀ i₀ :=
    ((div_lt_iff₀ (mul_pos hc_pos hvi₀)).mp hN).trans_le (horbit_ge N i₀)
  have hle_norm : f^[N] x₀ i₀ ≤ ‖f^[N] x₀‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (f^[N] x₀) i₀)
  linarith [horbit_lt N]

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_nonneg_of_mulVec_ge`. -/
theorem not_isDiscreteLyapunovStable_of_nonneg_mulVec_ge
    {f : (ι → ℝ) → (ι → ℝ)} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_ne : v ≠ 0) {r : ℝ} (hr : 0 < r) (hAv : A *ᵥ v = r • v)
    {θ ε₀ : ℝ} (hθ : r⁻¹ < θ) (hε₀ : 0 < ε₀)
    (hcone : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ‖x‖ < ε₀ → ∀ i, θ * (A *ᵥ x) i ≤ f x i) :
    ¬ IsDiscreteLyapunovStable f 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_nonneg_of_mulVec_ge hA hv hv_ne hr hAv hθ hε₀ hcone
    (h.isDiscreteLyapunovStableIn _)

/-- State-dependent projection matrix instability along `𝓝[{x | ∀ k, 0 ≤ x k}] 0` for a reducible
nonnegative limit matrix `A` admitting a nonzero nonnegative left eigenvector with `1 < r`. -/
theorem not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_left_eig
    {P : (ι → ℝ) → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0) {r : ℝ} (hr : 1 < r) (hAu : Aᵀ *ᵥ u = r • u)
    (hlim : Tendsto P (𝓝[{x : ι → ℝ | ∀ k, 0 ≤ x k}] 0) (𝓝 A))
    (hP_zero : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, A i j = 0 → 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStableIn (fun x ↦ P x *ᵥ x) {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  obtain ⟨θ, hθ, ε₀, hε₀, hcone⟩ := eventually_mul_le_of_tendsto_nhdsWithin hA hr hlim hP_zero
  exact not_isDiscreteLyapunovStableIn_nonneg_of_left_mul_ge hA hu hu_ne (zero_lt_one.trans hr)
    hAu hθ hε₀ hcone

/-- `ContinuousAt` instability criterion on `{x | ∀ i, 0 ≤ x i}` for `x ↦ P x *ᵥ x` when `P 0`
admits a nonzero nonnegative left eigenvector with eigenvalue `r > 1`. -/
theorem not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_left_eig
    {P : (ι → ℝ) → Matrix ι ι ℝ} (hcont : ContinuousAt P 0)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hu_ne : u ≠ 0) {r : ℝ} (hr : 1 < r)
    (hP0u : (P 0)ᵀ *ᵥ u = r • u) (hP_nonneg : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStableIn (fun x ↦ P x *ᵥ x) {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 :=
  not_isDiscreteLyapunovStableIn_mulVec_of_tendsto_left_eig (hP_nonneg 0 fun _ ↦ le_rfl) hu hu_ne
    hr hP0u hcont.continuousWithinAt (fun x hx i j _ ↦ hP_nonneg x hx i j)

/-- `ContinuousAt` instability criterion on `{x | ∀ i, 0 ≤ x i}` for `x ↦ P x *ᵥ x` when `P 0`
admits a nonzero nonnegative right eigenvector with eigenvalue `r > 1`. -/
theorem not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_nonneg_eig
    {P : (ι → ℝ) → Matrix ι ι ℝ} (hcont : ContinuousAt P 0)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_ne : v ≠ 0) {r : ℝ} (hr : 1 < r)
    (hP0v : P 0 *ᵥ v = r • v) (hP_nonneg : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStableIn (fun x ↦ P x *ᵥ x) {x : ι → ℝ | ∀ i, 0 ≤ x i} 0 := by
  obtain ⟨θ, hθ, ε₀, hε₀, hcone⟩ := eventually_mul_le_of_tendsto_nhdsWithin
    (hP_nonneg 0 fun _ ↦ le_rfl) hr hcont.continuousWithinAt (fun x hx i j _ ↦ hP_nonneg x hx i j)
  exact not_isDiscreteLyapunovStableIn_nonneg_of_mulVec_ge (hP_nonneg 0 fun _ ↦ le_rfl) hv hv_ne
    (zero_lt_one.trans hr) hP0v hθ hε₀ hcone

/-- Unconditional `ContinuousAt` Lyapunov instability corollary for `x ↦ P x *ᵥ x` when `P 0`
admits a nonzero nonnegative right eigenvector with eigenvalue `r > 1`. -/
theorem not_isDiscreteLyapunovStable_mulVec_of_continuousAt_nonneg_eig
    {P : (ι → ℝ) → Matrix ι ι ℝ} (hcont : ContinuousAt P 0)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv_ne : v ≠ 0) {r : ℝ} (hr : 1 < r)
    (hP0v : P 0 *ᵥ v = r • v) (hP_nonneg : ∀ x : ι → ℝ, (∀ k, 0 ≤ x k) → ∀ i j, 0 ≤ P x i j) :
    ¬ IsDiscreteLyapunovStable (fun x ↦ P x *ᵥ x) 0 :=
  fun h ↦ not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_nonneg_eig hcont hv hv_ne hr hP0v
    hP_nonneg (h.isDiscreteLyapunovStableIn _)

end NonnegConeInstability

/-! ### 2. Invariant-cone Fréchet linearized instability on normed spaces -/

section ConeSplitting

variable {E F_u F_s : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F_u] [NormedSpace ℝ F_u]
  [SeminormedAddCommGroup F_s] [NormedSpace ℝ F_s]

/-- **Invariant-cone Fréchet linearized instability**: if `xstar` is a fixed point of `f : E → E`
with Fréchet derivative `L : E →L[ℝ] E` and continuous linear maps `π_u : E →L[ℝ] F_u` and
`π_s : E →L[ℝ] F_s` satisfy `‖y‖ ≤ C * max ‖π_u y‖ ‖π_s y‖`, `γ * ‖π_u y‖ ≤ ‖π_u (L y)‖`, and
`‖π_s (L y)‖ ≤ β * ‖π_s y‖` (`0 ≤ β < γ`, `1 < γ`, `0 < C`), then every `v : E` with
`‖π_s v‖ ≤ ‖π_u v‖` and `0 < ‖π_u v‖` such that `xstar + c • v ∈ s` for small `c > 0` forces
`¬ IsDiscreteLyapunovStableIn f s xstar`. -/
theorem not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting
    {f : E → E} {xstar : E} {L : E →L[ℝ] E} (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (π_u : E →L[ℝ] F_u) (π_s : E →L[ℝ] F_s)
    {β γ C : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : 1 < γ) (hC : 0 < C)
    (hnorm : ∀ y : E, ‖y‖ ≤ C * max ‖π_u y‖ ‖π_s y‖)
    (hexp : ∀ y : E, γ * ‖π_u y‖ ≤ ‖π_u (L y)‖) (hcon : ∀ y : E, ‖π_s (L y)‖ ≤ β * ‖π_s y‖)
    {v : E} (hv_cone : ‖π_s v‖ ≤ ‖π_u v‖) (hv_pos : 0 < ‖π_u v‖)
    {s : Set E} (hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), xstar + c • v ∈ s) :
    ¬ IsDiscreteLyapunovStableIn f s xstar := by
  intro hstab
  let q : ℝ := (max 1 β + γ) / 2
  have hq_gt_one : 1 < q := by dsimp only [q]; linarith [le_max_left 1 β, max_lt hγ hβγ]
  have hβ_lt_q : β < q := by dsimp only [q]; linarith [le_max_right 1 β, max_lt hγ hβγ]
  have hq_lt_γ : q < γ := by dsimp only [q]; linarith [max_lt hγ hβγ]
  let Δ : ℝ := min (γ - q) (q - β)
  have hΔ_pos : 0 < Δ := lt_min (sub_pos.mpr hq_lt_γ) (sub_pos.mpr hβ_lt_q)
  let M : ℝ := 1 + max ‖π_u‖ ‖π_s‖
  have hM_pos : 0 < M := by
    dsimp only [M]; linarith [(norm_nonneg π_u).trans (le_max_left ‖π_u‖ ‖π_s‖)]
  have hπu_le : ‖π_u‖ ≤ M := by dsimp only [M]; linarith [le_max_left ‖π_u‖ ‖π_s‖]
  have hπs_le : ‖π_s‖ ≤ M := by dsimp only [M]; linarith [le_max_right ‖π_u‖ ‖π_s‖]
  let η : ℝ := Δ / (2 * M * C)
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε₀, hε₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hη_pos)
  have hcone_step : ∀ x : E, ‖x - xstar‖ < ε₀ → ‖π_s (x - xstar)‖ ≤ ‖π_u (x - xstar)‖ →
      q * ‖π_u (x - xstar)‖ ≤ ‖π_u (f x - xstar)‖ ∧
        ‖π_s (f x - xstar)‖ ≤ ‖π_u (f x - xstar)‖ := by
    intro x hx hy_cone
    let y : E := x - xstar
    let r : E := f x - f xstar - L y
    have hy' : f x - xstar = L y + r := by dsimp only [r, y]; rw [hfix]; abel
    have hy_le : ‖y‖ ≤ C * ‖π_u y‖ := by
      have h := hnorm y
      rwa [max_eq_left hy_cone] at h
    have hr_le : ‖r‖ ≤ η * (C * ‖π_u y‖) := (hrem (by rwa [dist_eq_norm])).trans
      (mul_le_mul_of_nonneg_left hy_le hη_pos.le)
    have hMCη : M * (η * (C * ‖π_u y‖)) = (Δ / 2) * ‖π_u y‖ := by
      dsimp only [η]; field_simp [hM_pos.ne', hC.ne']
    have hπur : ‖π_u r‖ ≤ (Δ / 2) * ‖π_u y‖ :=
      (π_u.le_opNorm r).trans ((mul_le_mul hπu_le hr_le (norm_nonneg r) hM_pos.le).trans_eq hMCη)
    have hπsr : ‖π_s r‖ ≤ (Δ / 2) * ‖π_u y‖ :=
      (π_s.le_opNorm r).trans ((mul_le_mul hπs_le hr_le (norm_nonneg r) hM_pos.le).trans_eq hMCη)
    have htri_u : ‖π_u (L y)‖ ≤ ‖π_u (f x - xstar)‖ + ‖π_u r‖ := by
      have heq : π_u (L y) = π_u (f x - xstar) - π_u r := by
        rw [hy', map_add, add_sub_cancel_right]
      rw [heq]; exact norm_sub_le _ _
    have hexp_step : q * ‖π_u y‖ ≤ ‖π_u (f x - xstar)‖ := by
      have h1 : q * ‖π_u y‖ ≤ (γ - Δ / 2) * ‖π_u y‖ :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left (γ - q) (q - β)]) (norm_nonneg _)
      linarith [hexp y]
    have hcon_step : ‖π_s (f x - xstar)‖ ≤ q * ‖π_u y‖ := by
      have htri_s : ‖π_s (f x - xstar)‖ ≤ ‖π_s (L y)‖ + ‖π_s r‖ := by
        rw [hy', map_add]; exact norm_add_le _ _
      have h2 : (β + Δ / 2) * ‖π_u y‖ ≤ q * ‖π_u y‖ :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_right (γ - q) (q - β)]) (norm_nonneg _)
      linarith [hcon y, mul_le_mul_of_nonneg_left hy_cone hβ]
    exact ⟨hexp_step, hcon_step.trans hexp_step⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStableIn_iff_norm.mp hstab) ε₀ hε₀_pos
  have hIoo : Set.Ioo (0 : ℝ) (δ / (‖v‖ + 1)) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (δ / (‖v‖ + 1)), isOpen_Iio, div_pos hδ_pos (by positivity),
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨c, hcs, hc_pos, hc_lt⟩ := (hs.and hIoo).exists
  let x₀ : E := xstar + c • v
  have hx₀_sub : x₀ - xstar = c • v := add_sub_cancel_left xstar (c • v)
  have hx₀_norm : ‖x₀ - xstar‖ < δ := by
    rw [hx₀_sub, norm_smul, Real.norm_of_nonneg hc_pos.le]
    nlinarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)).mp hc_lt, norm_nonneg v]
  have horbit_cone : ∀ n : ℕ,
      q ^ n * (c * ‖π_u v‖) ≤ ‖π_u (f^[n] x₀ - xstar)‖ ∧
        ‖π_s (f^[n] x₀ - xstar)‖ ≤ ‖π_u (f^[n] x₀ - xstar)‖ := by
    intro n; induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, one_mul, hx₀_sub, map_smul, norm_smul,
        Real.norm_of_nonneg hc_pos.le]
      exact ⟨le_rfl, mul_le_mul_of_nonneg_left hv_cone hc_pos.le⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hu, hs'⟩ := hcone_step (f^[n] x₀) (hδ x₀ hcs hx₀_norm n) ih.2
      refine ⟨?_, hs'⟩
      calc q ^ (n + 1) * (c * ‖π_u v‖) = q * (q ^ n * (c * ‖π_u v‖)) := by rw [pow_succ']; ring
        _ ≤ q * ‖π_u (f^[n] x₀ - xstar)‖ := mul_le_mul_of_nonneg_left ih.1 (by positivity)
        _ ≤ ‖π_u (f (f^[n] x₀) - xstar)‖ := hu
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop
    ((M * ε₀) / (c * ‖π_u v‖))).exists
  have hle : ‖π_u (f^[N] x₀ - xstar)‖ ≤ M * ε₀ := (π_u.le_opNorm _).trans
    (mul_le_mul hπu_le (hδ x₀ hcs hx₀_norm N).le (norm_nonneg _) hM_pos.le)
  linarith [((div_lt_iff₀ (mul_pos hc_pos hv_pos)).mp hN).trans_le (horbit_cone N).1]

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_cone_splitting
    {f : E → E} {xstar : E} {L : E →L[ℝ] E} (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar)
    (π_u : E →L[ℝ] F_u) (π_s : E →L[ℝ] F_s)
    {β γ C : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : 1 < γ) (hC : 0 < C)
    (hnorm : ∀ y : E, ‖y‖ ≤ C * max ‖π_u y‖ ‖π_s y‖)
    (hexp : ∀ y : E, γ * ‖π_u y‖ ≤ ‖π_u (L y)‖) (hcon : ∀ y : E, ‖π_s (L y)‖ ≤ β * ‖π_s y‖)
    {v : E} (hv_cone : ‖π_s v‖ ≤ ‖π_u v‖) (hv_pos : 0 < ‖π_u v‖) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting hfix hf π_u π_s hβ hβγ hγ
    hC hnorm hexp hcon hv_cone hv_pos (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h

/-- Finite coordinate matrix specialization of
`not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting` on `ι → ℝ`. -/
theorem not_isDiscreteLyapunovStableIn_of_hasFDerivAt_splitting
    {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    (π_u : (ι → ℝ) →L[ℝ] F_u) (π_s : (ι → ℝ) →L[ℝ] F_s)
    {β γ C : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : 1 < γ) (hC : 0 < C)
    (hnorm : ∀ y : ι → ℝ, ‖y‖ ≤ C * max ‖π_u y‖ ‖π_s y‖)
    (hexp : ∀ y : ι → ℝ, γ * ‖π_u y‖ ≤ ‖π_u (J *ᵥ y)‖)
    (hcon : ∀ y : ι → ℝ, ‖π_s (J *ᵥ y)‖ ≤ β * ‖π_s y‖)
    {v : ι → ℝ} (hv_cone : ‖π_s v‖ ≤ ‖π_u v‖) (hv_pos : 0 < ‖π_u v‖)
    {s : Set (ι → ℝ)} (hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), xstar + c • v ∈ s) :
    ¬ IsDiscreteLyapunovStableIn f s xstar :=
  not_isDiscreteLyapunovStableIn_of_hasFDerivAt_cone_splitting hfix hf π_u π_s hβ hβγ hγ hC hnorm
    (fun y ↦ by rw [hLJ y]; exact hexp y) (fun y ↦ by rw [hLJ y]; exact hcon y) hv_cone hv_pos hs

/-- Unconditional matrix cone-splitting instability on `ι → ℝ`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_splitting
    {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    (π_u : (ι → ℝ) →L[ℝ] F_u) (π_s : (ι → ℝ) →L[ℝ] F_s)
    {β γ C : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : 1 < γ) (hC : 0 < C)
    (hnorm : ∀ y : ι → ℝ, ‖y‖ ≤ C * max ‖π_u y‖ ‖π_s y‖)
    (hexp : ∀ y : ι → ℝ, γ * ‖π_u y‖ ≤ ‖π_u (J *ᵥ y)‖)
    (hcon : ∀ y : ι → ℝ, ‖π_s (J *ᵥ y)‖ ≤ β * ‖π_s y‖)
    {v : ι → ℝ} (hv_cone : ‖π_s v‖ ≤ ‖π_u v‖) (hv_pos : 0 < ‖π_u v‖) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStableIn_of_hasFDerivAt_splitting hfix hf hLJ π_u π_s hβ hβγ hγ hC
    hnorm hexp hcon hv_cone hv_pos (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h

end ConeSplitting

/-! ### 3. Dominant real eigenpair and symmetric `{+μ, -μ}` eigenpair criteria -/

section EigenpairCriteria

variable {ι : Type*} [Fintype ι]

private def dotProductCLM (u : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, u i • ContinuousLinearMap.proj i

private lemma dotProductCLM_apply (u y : ι → ℝ) : dotProductCLM u y = u ⬝ᵥ y := by
  simp [dotProductCLM, dotProduct]

private def mulVecCLM (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : ι, M i j • ContinuousLinearMap.proj j

private lemma mulVecCLM_apply (M : Matrix ι ι ℝ) (y : ι → ℝ) : mulVecCLM M y = M *ᵥ y := by
  ext i; simp [mulVecCLM, Matrix.mulVec, dotProduct]

private lemma vecMulVec_mulVec_eq_smul (v u y : ι → ℝ) :
    Matrix.vecMulVec v u *ᵥ y = (u ⬝ᵥ y) • v := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma exists_clm_contraction_of_perronRoot_lt
    {B : Matrix ι ι ℝ} {γ : ℝ} (hB : Matrix.perronRoot B < γ) :
    ∃ (K : ℕ) (Ψ : (ι → ℝ) →L[ℝ] (Fin (K + 1) → ι → ℝ)) (β : ℝ),
      0 ≤ β ∧ β < γ ∧ (∀ z : ι → ℝ, ‖z‖ ≤ ‖Ψ z‖) ∧
        ∀ z : ι → ℝ, ‖Ψ (B *ᵥ z)‖ ≤ β * ‖Ψ z‖ := by
  classical
  obtain ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hB
  let β : ℝ := (ρ + γ) / 2
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hρ_β : ρ < β := by dsimp only [β]; linarith
  let A₀ : ℝ := (Fintype.card ι : ℝ) * C
  have hlim : Tendsto (fun m : ℕ ↦ A₀ * (ρ / β) ^ (m + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using Tendsto.const_mul A₀
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ_pos.le hβ_pos.le)
        ((div_lt_one hβ_pos).mpr hρ_β)).comp (tendsto_add_atTop_nat 1))
  obtain ⟨K, hK⟩ := (hlim.eventually (Iic_mem_nhds zero_lt_one)).exists
  have hA₀_pow : A₀ * ρ ^ (K + 1) ≤ β ^ (K + 1) := by
    have hmul := mul_le_mul_of_nonneg_right (hK : A₀ * (ρ / β) ^ (K + 1) ≤ 1)
      (pow_nonneg hβ_pos.le (K + 1))
    have hcancel : (ρ / β) ^ (K + 1) * β ^ (K + 1) = ρ ^ (K + 1) := by
      rw [← mul_pow, div_mul_cancel₀ _ hβ_pos.ne']
    simpa [mul_assoc, hcancel] using hmul
  have hBpow_norm : ∀ (m : ℕ) (z : ι → ℝ), ‖(B ^ m) *ᵥ z‖ ≤ A₀ * ρ ^ m * ‖z‖ := fun m z ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      calc |((B ^ m) *ᵥ z) i| ≤ ∑ j : ι, |(B ^ m) i j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : ι, (C * ρ ^ m) * ‖z‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hpow m i j)
              (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j) (abs_nonneg _)
              (by positivity)
        _ = A₀ * ρ ^ m * ‖z‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A₀]; ring
  let Ψ : (ι → ℝ) →L[ℝ] (Fin (K + 1) → ι → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin (K + 1) ↦ (β⁻¹) ^ (k : ℕ) • mulVecCLM (B ^ (k : ℕ))
  have hΨ_lo : ∀ z : ι → ℝ, ‖z‖ ≤ ‖Ψ z‖ := fun z ↦ by
    simpa [Ψ, mulVecCLM_apply] using norm_le_pi_norm (Ψ z) 0
  refine ⟨K, Ψ, β, hβ_pos.le, by dsimp only [β]; linarith, hΨ_lo, fun z ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hβ_pos.le (norm_nonneg (Ψ z)))).mpr fun k ↦ ?_
  have hpow_mul : (B ^ (k : ℕ)) *ᵥ (B *ᵥ z) = (B ^ ((k : ℕ) + 1)) *ᵥ z := by
    rw [Matrix.mulVec_mulVec, ← pow_succ]
  simp only [Ψ, ContinuousLinearMap.pi_apply, smul_apply, mulVecCLM_apply,
    hpow_mul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (β⁻¹) ^ (k : ℕ))]
  by_cases hk : (k : ℕ) + 1 < K + 1
  · let k' : Fin (K + 1) := ⟨(k : ℕ) + 1, hk⟩
    have hk' : ‖Ψ z k'‖ = (β⁻¹) ^ ((k : ℕ) + 1) * ‖(B ^ ((k : ℕ) + 1)) *ᵥ z‖ := by
      simp [Ψ, k', mulVecCLM_apply, norm_smul, abs_of_pos hβ_pos]
    have hβ_pow : (β⁻¹) ^ (k : ℕ) = β * (β⁻¹) ^ ((k : ℕ) + 1) := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul]
    rw [hβ_pow, mul_assoc, ← hk']
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (Ψ z) k') hβ_pos.le
  · have hk_eq : (k : ℕ) = K := by omega
    rw [hk_eq]
    have hK_bound : ‖(B ^ (K + 1)) *ᵥ z‖ ≤ β ^ (K + 1) * ‖z‖ :=
      (hBpow_norm (K + 1) z).trans (mul_le_mul_of_nonneg_right hA₀_pow (norm_nonneg z))
    have hcancel : (β⁻¹) ^ K * β ^ (K + 1) = β := by
      rw [pow_succ, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero K hβ_pos.ne'), one_mul]
    calc (β⁻¹) ^ K * ‖(B ^ (K + 1)) *ᵥ z‖ ≤ (β⁻¹) ^ K * (β ^ (K + 1) * ‖z‖) :=
          mul_le_mul_of_nonneg_left hK_bound (by positivity)
      _ = β * ‖z‖ := by rw [← mul_assoc, hcancel]
      _ ≤ β * ‖Ψ z‖ := mul_le_mul_of_nonneg_left (hΨ_lo z) hβ_pos.le

/-- **Dominant real eigenpair linearized instability**: if `f xstar = xstar`,
`HasFDerivAt f L xstar` (`L y = J *ᵥ y`), and `J` admits a real eigenpair `J *ᵥ v = μ • v`,
`Jᵀ *ᵥ u = μ • u` with `u ⬝ᵥ v = 1`, `1 < |μ|`, and
`Matrix.perronRoot (J - μ • Matrix.vecMulVec v u) < |μ|`, then `xstar` is not discrete-time
Lyapunov stable relative to any `s` containing `xstar + c • v` for small `c > 0`. -/
theorem not_isDiscreteLyapunovStableIn_of_hasFDerivAt_dominant_eigenpair
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    {u v : ι → ℝ} {μ : ℝ} (hμ : 1 < |μ|)
    (hJv : J *ᵥ v = μ • v) (hJu : Jᵀ *ᵥ u = μ • u) (huv : u ⬝ᵥ v = 1)
    (hdom : Matrix.perronRoot (J - μ • Matrix.vecMulVec v u) < |μ|)
    {s : Set (ι → ℝ)} (hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), xstar + c • v ∈ s) :
    ¬ IsDiscreteLyapunovStableIn f s xstar := by
  let B : Matrix ι ι ℝ := J - μ • Matrix.vecMulVec v u
  obtain ⟨K, Ψ, β, hβ_nn, hβ_lt, hΨ_lo, hΨ_con⟩ := exists_clm_contraction_of_perronRoot_lt hdom
  let π_u : (ι → ℝ) →L[ℝ] ℝ := dotProductCLM u
  let Q_s : (ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.id ℝ (ι → ℝ) - π_u.smulRight v
  let π_s : (ι → ℝ) →L[ℝ] (Fin (K + 1) → ι → ℝ) := Ψ.comp Q_s
  have hQs_J : ∀ y : ι → ℝ, Q_s (J *ᵥ y) = B *ᵥ Q_s y := fun y ↦ by
    have hBv : B *ᵥ v = 0 := by
      simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq_smul, hJv, huv]
    simp only [Q_s, π_u, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, dotProductCLM_apply,
      dotProduct_mulVec_of_transpose_eig hJu y]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBv, smul_zero, sub_zero]
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq_smul, smul_smul]
  refine not_isDiscreteLyapunovStableIn_of_hasFDerivAt_splitting hfix hf hLJ π_u π_s
    hβ_nn hβ_lt hμ (by positivity : 0 < ‖v‖ + 1) ?_ ?_ ?_ ?_ ?_ hs
  · intro y
    have hsplit : y = (u ⬝ᵥ y) • v + Q_s y := by simp [Q_s, π_u, dotProductCLM_apply]
    calc ‖y‖ = ‖(u ⬝ᵥ y) • v + Q_s y‖ := congr_arg norm hsplit
      _ ≤ ‖(u ⬝ᵥ y) • v‖ + ‖Q_s y‖ := norm_add_le _ _
      _ ≤ ‖π_u y‖ * ‖v‖ + ‖π_s y‖ := by
          rw [norm_smul]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (by simp [π_u, dotProductCLM_apply]) (norm_nonneg v))
            (hΨ_lo (Q_s y))
      _ ≤ (‖v‖ + 1) * max ‖π_u y‖ ‖π_s y‖ := by
          nlinarith [le_max_left ‖π_u y‖ ‖π_s y‖, le_max_right ‖π_u y‖ ‖π_s y‖, norm_nonneg v]
  · intro y
    simp [π_u, dotProductCLM_apply, dotProduct_mulVec_of_transpose_eig hJu y]
  · intro y; simpa [π_s, hQs_J y] using hΨ_con (Q_s y)
  · simp [π_s, Q_s, π_u, dotProductCLM_apply, huv]
  · simp [π_u, dotProductCLM_apply, huv]

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_of_hasFDerivAt_dominant_eigenpair`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_dominant_eigenpair
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    {u v : ι → ℝ} {μ : ℝ} (hμ : 1 < |μ|)
    (hJv : J *ᵥ v = μ • v) (hJu : Jᵀ *ᵥ u = μ • u) (huv : u ⬝ᵥ v = 1)
    (hdom : Matrix.perronRoot (J - μ • Matrix.vecMulVec v u) < |μ|) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStableIn_of_hasFDerivAt_dominant_eigenpair hfix hf hLJ hμ hJv hJu
    huv hdom (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h

/-- **Symmetric supercritical `{+μ, -μ}` eigenpair linearized instability**: if `f xstar = xstar`,
`HasFDerivAt f L xstar` (`L y = J *ᵥ y`), and `J` admits eigenpairs `(vp, up)` for `μ > 1` and
`(vm, um)` for `-μ` with `up ⬝ᵥ vp ≠ 0`, `um ⬝ᵥ vm ≠ 0`, and deflated spectral radius `< μ`, then
`xstar` is not Lyapunov stable relative to any `s` containing `xstar + c • vp` for small `c > 0`.
-/
theorem not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_eigenpair
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    {up vp um vm : ι → ℝ} {μ : ℝ} (hμ : 1 < μ)
    (hJvp : J *ᵥ vp = μ • vp) (hJup : Jᵀ *ᵥ up = μ • up) (huvp : up ⬝ᵥ vp ≠ 0)
    (hJvm : J *ᵥ vm = (-μ) • vm) (hJum : Jᵀ *ᵥ um = (-μ) • um) (huvm : um ⬝ᵥ vm ≠ 0)
    (hdom : Matrix.perronRoot
      (J - (μ * (up ⬝ᵥ vp)⁻¹) • Matrix.vecMulVec vp up +
        (μ * (um ⬝ᵥ vm)⁻¹) • Matrix.vecMulVec vm um) < μ)
    {s : Set (ι → ℝ)} (hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), xstar + c • vp ∈ s) :
    ¬ IsDiscreteLyapunovStableIn f s xstar := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let u₁ : ι → ℝ := (up ⬝ᵥ vp)⁻¹ • up
  let u₂ : ι → ℝ := (um ⬝ᵥ vm)⁻¹ • um
  have hu₁vp : u₁ ⬝ᵥ vp = 1 := by simp [u₁, smul_dotProduct, inv_mul_cancel₀ huvp]
  have hu₂vm : u₂ ⬝ᵥ vm = 1 := by simp [u₂, smul_dotProduct, inv_mul_cancel₀ huvm]
  have hu₁J : ∀ y, u₁ ⬝ᵥ (J *ᵥ y) = μ * (u₁ ⬝ᵥ y) := fun y ↦ by
    simp only [u₁, smul_dotProduct, dotProduct_mulVec_of_transpose_eig hJup y, smul_eq_mul]; ring
  have hu₂J : ∀ y, u₂ ⬝ᵥ (J *ᵥ y) = -μ * (u₂ ⬝ᵥ y) := fun y ↦ by
    simp only [u₂, smul_dotProduct, dotProduct_mulVec_of_transpose_eig hJum y, smul_eq_mul]; ring
  have hu₁vm : u₁ ⬝ᵥ vm = 0 := by
    have h := hu₁J vm; rw [hJvm, dotProduct_smul, smul_eq_mul] at h; nlinarith
  have hu₂vp : u₂ ⬝ᵥ vp = 0 := by
    have h := hu₂J vp; rw [hJvp, dotProduct_smul, smul_eq_mul] at h; nlinarith
  let B : Matrix ι ι ℝ :=
    J - (μ * (up ⬝ᵥ vp)⁻¹) • Matrix.vecMulVec vp up +
      (μ * (um ⬝ᵥ vm)⁻¹) • Matrix.vecMulVec vm um
  obtain ⟨K, Ψ, β, hβ_nn, hβ_lt, hΨ_lo, hΨ_con⟩ := exists_clm_contraction_of_perronRoot_lt hdom
  let π_u : (ι → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![dotProductCLM u₁, dotProductCLM u₂]
  let Q_s : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.id ℝ (ι → ℝ) - (dotProductCLM u₁).smulRight vp -
      (dotProductCLM u₂).smulRight vm
  let π_s : (ι → ℝ) →L[ℝ] (Fin (K + 1) → ι → ℝ) := Ψ.comp Q_s
  have hBy : ∀ y : ι → ℝ, B *ᵥ y = J *ᵥ y - (μ * (u₁ ⬝ᵥ y)) • vp + (μ * (u₂ ⬝ᵥ y)) • vm := by
    intro y; ext i
    simp only [B, u₁, u₂, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      vecMulVec_mulVec_eq_smul, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply]
    ring
  have hBvp : B *ᵥ vp = 0 := by simp [hBy vp, hJvp, hu₁vp, hu₂vp]
  have hBvm : B *ᵥ vm = 0 := by simp [hBy vm, hJvm, hu₁vm, hu₂vm, neg_smul]
  have hQs_J : ∀ y : ι → ℝ, Q_s (J *ᵥ y) = B *ᵥ Q_s y := fun y ↦ by
    simp only [Q_s, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, dotProductCLM_apply, hu₁J y, hu₂J y]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hBvp, hBvm, smul_zero, smul_zero, sub_zero, sub_zero, hBy y]
    ext i; simp
  refine not_isDiscreteLyapunovStableIn_of_hasFDerivAt_splitting hfix hf hLJ π_u π_s
    hβ_nn hβ_lt hμ (by positivity : 0 < ‖vp‖ + ‖vm‖ + 1) ?_ ?_ ?_ ?_ ?_ hs
  · intro y
    have hsplit : y = (u₁ ⬝ᵥ y) • vp + (u₂ ⬝ᵥ y) • vm + Q_s y := by
      simp [Q_s, dotProductCLM_apply]
    have h0 : |u₁ ⬝ᵥ y| ≤ ‖π_u y‖ := by
      simpa [π_u, dotProductCLM_apply] using norm_le_pi_norm (π_u y) 0
    have h1 : |u₂ ⬝ᵥ y| ≤ ‖π_u y‖ := by
      simpa [π_u, dotProductCLM_apply] using norm_le_pi_norm (π_u y) 1
    calc ‖y‖ = ‖(u₁ ⬝ᵥ y) • vp + (u₂ ⬝ᵥ y) • vm + Q_s y‖ := congr_arg norm hsplit
      _ ≤ ‖(u₁ ⬝ᵥ y) • vp‖ + ‖(u₂ ⬝ᵥ y) • vm‖ + ‖Q_s y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖π_u y‖ * ‖vp‖ + ‖π_u y‖ * ‖vm‖ + ‖π_s y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h0 (norm_nonneg vp))
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg vm))) (hΨ_lo (Q_s y))
      _ ≤ (‖vp‖ + ‖vm‖ + 1) * max ‖π_u y‖ ‖π_s y‖ := by
          nlinarith [le_max_left ‖π_u y‖ ‖π_s y‖, le_max_right ‖π_u y‖ ‖π_s y‖,
            norm_nonneg vp, norm_nonneg vm]
  · intro y
    have hle : ‖π_u y‖ ≤ μ⁻¹ * ‖π_u (J *ᵥ y)‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · have hJ0 : ‖π_u (J *ᵥ y) 0‖ = μ * ‖π_u y 0‖ := by
          simp [π_u, dotProductCLM_apply, hu₁J y, abs_of_pos hμ_pos]
        have h0 := norm_le_pi_norm (π_u (J *ᵥ y)) 0; rw [hJ0] at h0
        exact (le_inv_mul_iff₀ hμ_pos).mpr h0
      · have hJ1 : ‖π_u (J *ᵥ y) 1‖ = μ * ‖π_u y 1‖ := by
          simp [π_u, dotProductCLM_apply, hu₂J y, abs_of_pos hμ_pos]
        have h1 := norm_le_pi_norm (π_u (J *ᵥ y)) 1; rw [hJ1] at h1
        exact (le_inv_mul_iff₀ hμ_pos).mpr h1
    exact (le_inv_mul_iff₀ hμ_pos).mp hle
  · intro y; simpa [π_s, hQs_J y] using hΨ_con (Q_s y)
  · have hQvp : Q_s vp = 0 := by simp [Q_s, dotProductCLM_apply, hu₁vp, hu₂vp]
    simp [π_s, hQvp]
  · have h0 : (1 : ℝ) ≤ ‖π_u vp‖ := by
      simpa [π_u, dotProductCLM_apply, hu₁vp] using norm_le_pi_norm (π_u vp) 0
    linarith

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_eigenpair`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_symm_eigenpair
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    {up vp um vm : ι → ℝ} {μ : ℝ} (hμ : 1 < μ)
    (hJvp : J *ᵥ vp = μ • vp) (hJup : Jᵀ *ᵥ up = μ • up) (huvp : up ⬝ᵥ vp ≠ 0)
    (hJvm : J *ᵥ vm = (-μ) • vm) (hJum : Jᵀ *ᵥ um = (-μ) • um) (huvm : um ⬝ᵥ vm ≠ 0)
    (hdom : Matrix.perronRoot
      (J - (μ * (up ⬝ᵥ vp)⁻¹) • Matrix.vecMulVec vp up +
        (μ * (um ⬝ᵥ vm)⁻¹) • Matrix.vecMulVec vm um) < μ) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_eigenpair hfix hf hLJ hμ
    hJvp hJup huvp hJvm hJum huvm hdom (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h

/-- **Bipartite / zero-complement symmetric `{+μ, -μ}` eigenpair criterion**: if `J` admits
eigenpairs `(vp, up)` for `μ > 1` and `(vm, um)` for `-μ` with `up ⬝ᵥ vp ≠ 0`, `um ⬝ᵥ vm ≠ 0`, and
`J *ᵥ w = 0` whenever `up ⬝ᵥ w = 0` and `um ⬝ᵥ w = 0`, then `xstar` is not Lyapunov stable
relative to `s` whenever `xstar + c • vp ∈ s` for small `c > 0`. -/
theorem not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    {up vp um vm : ι → ℝ} {μ : ℝ} (hμ : 1 < μ)
    (hJvp : J *ᵥ vp = μ • vp) (hJup : Jᵀ *ᵥ up = μ • up) (huvp : up ⬝ᵥ vp ≠ 0)
    (hJvm : J *ᵥ vm = (-μ) • vm) (hJum : Jᵀ *ᵥ um = (-μ) • um) (huvm : um ⬝ᵥ vm ≠ 0)
    (hker : ∀ w : ι → ℝ, up ⬝ᵥ w = 0 → um ⬝ᵥ w = 0 → J *ᵥ w = 0)
    {s : Set (ι → ℝ)} (hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), xstar + c • vp ∈ s) :
    ¬ IsDiscreteLyapunovStableIn f s xstar := by
  classical
  have hB_zero : J - (μ * (up ⬝ᵥ vp)⁻¹) • Matrix.vecMulVec vp up +
      (μ * (um ⬝ᵥ vm)⁻¹) • Matrix.vecMulVec vm um = 0 := by
    have hupvm : up ⬝ᵥ vm = 0 := by
      have h := dotProduct_mulVec_of_transpose_eig hJup vm
      rw [hJvm, dotProduct_smul, smul_eq_mul] at h; nlinarith
    have humvp : um ⬝ᵥ vp = 0 := by
      have h := dotProduct_mulVec_of_transpose_eig hJum vp
      rw [hJvp, dotProduct_smul, smul_eq_mul] at h; nlinarith
    ext i j
    let e : ι → ℝ := fun k ↦ if k = j then 1 else 0
    have he_dot : ∀ z : ι → ℝ, z ⬝ᵥ e = z j := fun z ↦ by simp [e, dotProduct, mul_ite]
    let w : ι → ℝ := e - ((up ⬝ᵥ vp)⁻¹ * up j) • vp - ((um ⬝ᵥ vm)⁻¹ * um j) • vm
    have hJw : (J *ᵥ w) i = 0 := congr_fun (hker w
      (by simp only [w, dotProduct_sub, dotProduct_smul, he_dot, smul_eq_mul, hupvm, mul_zero,
            sub_zero]
          rw [mul_comm _ (up ⬝ᵥ vp), ← mul_assoc, mul_inv_cancel₀ huvp, one_mul, sub_self])
      (by simp only [w, dotProduct_sub, dotProduct_smul, he_dot, smul_eq_mul, humvp, mul_zero,
            sub_zero]
          rw [mul_comm _ (um ⬝ᵥ vm), ← mul_assoc, mul_inv_cancel₀ huvm, one_mul, sub_self])) i
    dsimp only [w] at hJw
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hJvp, hJvm] at hJw
    have hJe : (J *ᵥ e) i = J i j := by simp [e, Matrix.mulVec, dotProduct, mul_ite]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hJe] at hJw
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.zero_apply, smul_eq_mul]
    calc J i j - μ * (up ⬝ᵥ vp)⁻¹ * (vp i * up j) + μ * (um ⬝ᵥ vm)⁻¹ * (vm i * um j)
        = J i j - (up ⬝ᵥ vp)⁻¹ * up j * (μ * vp i) - (um ⬝ᵥ vm)⁻¹ * um j * (-μ * vm i) := by ring
      _ = 0 := hJw
  refine not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_eigenpair hfix hf hLJ hμ
    hJvp hJup huvp hJvm hJum huvm ?_ hs
  rw [hB_zero]
  have h0 : Matrix.perronRoot (0 : Matrix ι ι ℝ) = 0 := by simp [Matrix.perronRoot_def]
  linarith

/-- Unconditional Lyapunov instability corollary of
`not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_symm_pair_ker_zero
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ y, L y = J *ᵥ y)
    {up vp um vm : ι → ℝ} {μ : ℝ} (hμ : 1 < μ)
    (hJvp : J *ᵥ vp = μ • vp) (hJup : Jᵀ *ᵥ up = μ • up) (huvp : up ⬝ᵥ vp ≠ 0)
    (hJvm : J *ᵥ vm = (-μ) • vm) (hJum : Jᵀ *ᵥ um = (-μ) • um) (huvm : um ⬝ᵥ vm ≠ 0)
    (hker : ∀ w : ι → ℝ, up ⬝ᵥ w = 0 → um ⬝ᵥ w = 0 → J *ᵥ w = 0) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  fun h ↦ not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero hfix hf hLJ hμ
    hJvp hJup huvp hJvm hJum huvm hker (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) h

end EigenpairCriteria

/-! ### 4. Reducible, nonlinear, bipartite, and unit-circle sharpness witnesses -/

section Witnesses

private lemma hasFDerivAt_zero_of_norm_sub_le_sq {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {L : E →L[ℝ] E}
    (hf0 : f 0 = 0) (hbound : ∀ h : E, ‖f h - L h‖ ≤ ‖h‖ ^ 2) : HasFDerivAt f L 0 := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds 0 hε] with h hh
  have hh_lt : ‖h‖ < ε := by simpa using hh
  simpa [hf0] using (hbound h).trans
    ((sq ‖h‖).trans_le (mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)))

/-- Reducible upper-triangular witness on `Fin 2 → ℝ`: `A = ![![2, 1], ![0, 0]]` is not
irreducible, yet `0` is not Lyapunov stable in `{x | ∀ i, 0 ≤ x i}` under `x ↦ A *ᵥ x`. -/
theorem not_isDiscreteLyapunovStableIn_upperTriangular_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 0]]
    ¬ A.IsIrreducible ∧
      ¬ IsDiscreteLyapunovStableIn (fun x ↦ A *ᵥ x) {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 := by
  intro A
  refine ⟨fun hirr ↦ ?_, not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt_nonneg_eig
    continuousAt_const (v := ![(1 : ℝ), 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (fun h ↦ by have := congr_fun h 0; norm_num at this) (r := 2) (by norm_num)
    (by ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A])⟩
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hirr.exists_mulVec_eq_smul
  have h1 : (A *ᵥ v) 1 = r * v 1 := congr_fun hAv 1
  have h0 : (A *ᵥ v) 1 = 0 := by simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [hv_pos 1]

/-- Coupled nonlinear planar saddle witness:
`f x = ![2 * x 0 + (x 1) ^ 2, (1 / 2) * x 1 + (x 0) ^ 2]` is not Lyapunov stable at `0`. -/
theorem not_isDiscreteLyapunovStable_nonlinearSaddle_finTwo :
    ¬ IsDiscreteLyapunovStable
      (fun x : Fin 2 → ℝ ↦ ![(2 : ℝ) * x 0 + (x 1) ^ 2, (1 / 2 : ℝ) * x 1 + (x 0) ^ 2]) 0 := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ ![(2 : ℝ) * x 0 + (x 1) ^ 2, (1 / 2 : ℝ) * x 1 + (x 0) ^ 2]
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 0], ![0, 1 / 2]]
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> norm_num [f]
  have hf : HasFDerivAt f (mulVecCLM J) 0 := hasFDerivAt_zero_of_norm_sub_le_sq hf0 fun h ↦
    (pi_norm_le_iff_of_nonneg (sq_nonneg ‖h‖)).mpr (Fin.forall_fin_two.mpr
      ⟨by have h1 : |h 1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 1
          simpa [f, J, mulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            abs_of_nonneg (sq_nonneg (h 1))] using
              sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg h)]),
       by have h0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
          simpa [f, J, mulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            abs_of_nonneg (sq_nonneg (h 0))] using
              sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg h)])⟩)
  let u : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hB : Matrix.perronRoot (J - (2 : ℝ) • Matrix.vecMulVec u u) < |(2 : ℝ)| := by
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1 / 2]]
    have hBeq : J - (2 : ℝ) • Matrix.vecMulVec u u = B₀ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> norm_num [J, B₀, u]
    rw [hBeq]
    have hB_nn : ∀ i j, 0 ≤ B₀ i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [B₀]
    have hrow : ∀ i, ∑ j, (B₀ ^ 1) i j < (1 : ℝ) := fun i ↦ by
      fin_cases i <;> norm_num [B₀, Fin.sum_univ_two]
    have hlt1 := Matrix.perronRoot_lt_of_pow_rowSum_lt hB_nn one_pos hrow
    rw [pow_one] at hlt1
    exact hlt1.trans (by norm_num : (1 : ℝ) < |(2 : ℝ)|)
  exact not_isDiscreteLyapunovStable_of_hasFDerivAt_dominant_eigenpair hf0 hf (mulVecCLM_apply J)
    (by norm_num : (1 : ℝ) < |2|)
    (by ext i; fin_cases i <;> simp [J, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by ext i; fin_cases i <;> simp [J, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by simp [u, dotProduct, Fin.sum_univ_two]) hB

/-- Nonlinear bipartite `Fin 3 → ℝ` witness with symmetric dominant eigenvalues `{+2, -2}` and
kernel eigenvalue `0`: `f x = ![2 * x 1 + 2 * x 2 + (x 0) ^ 2, x 0, x 0]` is not Lyapunov stable
at `0` relative to `{x | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_nonlinearBipartite_finThree :
    ¬ IsDiscreteLyapunovStableIn
      (fun x : Fin 3 → ℝ ↦ ![(2 : ℝ) * x 1 + 2 * x 2 + (x 0) ^ 2, x 0, x 0])
      {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} 0 := by
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![(2 : ℝ) * x 1 + 2 * x 2 + (x 0) ^ 2, x 0, x 0]
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), 2, 2], ![1, 0, 0], ![1, 0, 0]]
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> norm_num [f]
  have hf : HasFDerivAt f (mulVecCLM J) 0 := hasFDerivAt_zero_of_norm_sub_le_sq hf0 fun h ↦
    (pi_norm_le_iff_of_nonneg (sq_nonneg ‖h‖)).mpr (Fin.forall_fin_succ.mpr
      ⟨by have h0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
          simpa [f, J, mulVecCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            abs_of_nonneg (sq_nonneg (h 0))] using
              sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg h)]),
       Fin.forall_fin_two.mpr
        ⟨by simp [f, J, mulVecCLM_apply, dotProduct, Fin.sum_univ_three],
         by simp [f, J, mulVecCLM_apply, dotProduct, Fin.sum_univ_three]⟩⟩)
  refine not_isDiscreteLyapunovStableIn_of_hasFDerivAt_symm_pair_ker_zero hf0 hf
    (mulVecCLM_apply J) (up := ![(1 : ℝ), 1, 1]) (vp := ![(2 : ℝ), 1, 1])
    (um := ![(-1 : ℝ), 1, 1]) (vm := ![(-2 : ℝ), 1, 1]) (μ := 2) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext i; fin_cases i <;> norm_num [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> norm_num [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · norm_num [dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> norm_num [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> norm_num [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · norm_num [dotProduct, Fin.sum_univ_three]
  · intro w hwp hwm
    have hw1 : w 0 + w 1 + w 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, add_assoc] using hwp
    have hw2 : -w 0 + w 1 + w 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, add_assoc] using hwm
    have hw0 : w 0 = 0 := by linarith
    have hw2_eq : w 2 = -w 1 := by linarith
    ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw2_eq]
  · filter_upwards [self_mem_nhdsWithin] with c hc i
    have hc_pos : 0 < c := hc
    fin_cases i <;> dsimp <;> positivity

/-- Unit-circle sharpness witness on `Fin 2 → ℝ`: the quarter-turn linear map `x ↦ ![-x 1, x 0]`
is norm-preserving on `Fin 2 → ℝ` and therefore discrete-time Lyapunov stable at `0`, showing that
strict supercriticality `1 < |μ|` cannot be relaxed to `1 ≤ |μ|`. -/
private theorem isDiscreteLyapunovStable_quarterTurn_finTwo :
    IsDiscreteLyapunovStable (fun x : Fin 2 → ℝ ↦ ![-x 1, x 0]) 0 := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![-x 1, x 0]
  have hnorm_step : ∀ x : Fin 2 → ℝ, ‖g x‖ = ‖x‖ := fun x ↦ le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (Fin.forall_fin_two.mpr
      ⟨by simpa [g, Real.norm_eq_abs] using norm_le_pi_norm x 1,
       by simpa [g, Real.norm_eq_abs] using norm_le_pi_norm x 0⟩))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (g x))).mpr (Fin.forall_fin_two.mpr
      ⟨by simpa [g, Real.norm_eq_abs] using norm_le_pi_norm (g x) 1,
       by simpa [g, Real.norm_eq_abs] using norm_le_pi_norm (g x) 0⟩))
  have hnorm_iter : ∀ (n : ℕ) (x : Fin 2 → ℝ), ‖g^[n] x‖ = ‖x‖ := fun n x ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hnorm_step, ih]
  rw [isDiscreteLyapunovStable_iff_norm]
  refine fun ε hε ↦ ⟨ε, hε, fun x hx n ↦ ?_⟩
  have hx' : ‖x‖ < ε := by simpa using hx
  simpa [sub_zero] using (hnorm_iter n x).trans_lt hx'

end Witnesses

end Dynamics
