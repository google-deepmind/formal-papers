module

public import PaperLib.Analysis.Polynomial.BernsteinFactors.EntireLimit

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Iterated Euler Asymptotics for Ultraflat Polynomial Sequences

This module establishes the microscopic rescaling asymptotic for iterated Euler derivatives of
ultraflat polynomial sequences of bounded degree: for any ultraflat sequence $(P_n)_{n \ge 0}$ in
$\mathbb{C}[X]$ with $(P_n)_k = 0$ for all $k > n$ and any $m \in \mathbb{N}$,
$\sup_{|z|=1} \left|\frac{(D^m P_n)(z)}{n^m \|P_n\|_2} -
\left(\frac{|P_n'(z)|}{n \|P_n\|_2}\right)^m \frac{P_n(z)}{\|P_n\|_2}\right| \to 0$ as
$n \to \infty$. The proof rescales $P_{n_k}$ at the microscopic angular scale $1/n_k$, applies the
Bernstein–Walsh radial growth bound and Montel's normal-family selection theorem, and identifies
every entire limit via `Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type`.

## Main declarations

- `Polynomial.tendsto_circleSupNorm_iterate_eulerDerivation_sub_norm_deriv_pow`.

## References

* Tamás Erdélyi, *The sequence of partial sums of a unimodular power series is not ultraflat*,
  arXiv:2504.19336 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real Topology

namespace Polynomial

section EulerAsymptotics

private lemma hasDerivAt_eval_poly (Q : ℂ[X]) (w₀ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Q.eval w) (Q.derivative.eval w₀) w₀ := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa [eval_add, derivative_add] using ihp.fun_add ihq
  | monomial n a =>
    simp only [eval_monomial, derivative_monomial]
    simpa [mul_assoc] using ((hasDerivAt_pow n w₀).const_mul a)

private lemma hasDerivAt_eval_exp_mul_add_div (Q : ℂ[X]) (t : ℝ) (N : ℕ) (ζ : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ Q.eval (Complex.exp (Complex.I * ((t : ℂ) + w / (N : ℂ)))))
      ((Complex.I / (N : ℂ)) *
        (eulerDerivation ℂ Q).eval (Complex.exp (Complex.I * ((t : ℂ) + ζ / (N : ℂ))))) ζ := by
  have h1 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) + w / (N : ℂ)) (1 / (N : ℂ)) ζ := by
    simpa using ((hasDerivAt_id ζ).div_const (N : ℂ)).const_add (t : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.I * ((t : ℂ) + w / (N : ℂ)))
      (Complex.I * (1 / (N : ℂ))) ζ :=
    h1.const_mul Complex.I
  have h3 : HasDerivAt
      (fun w : ℂ ↦ Complex.exp (Complex.I * ((t : ℂ) + w / (N : ℂ))))
      (Complex.exp (Complex.I * ((t : ℂ) + ζ / (N : ℂ))) * (Complex.I * (1 / (N : ℂ)))) ζ :=
    h2.cexp
  have h4 := (hasDerivAt_eval_poly Q _).comp ζ h3
  convert h4 using 1
  · rfl
  rw [eval_eulerDerivation]
  ring

private lemma differentiable_iterate_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (r : ℕ) : Differentiable ℂ ((deriv^[r]) f) := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv

private lemma iterate_deriv_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (r : ℕ) :
    (deriv^[r]) (fun ζ : ℂ ↦ c * f ζ) = fun ζ : ℂ ↦ c * (deriv^[r]) f ζ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext ζ
    exact deriv_const_mul c (differentiable_iterate_deriv_of_differentiable hf r ζ)

private lemma iterate_deriv_eval_exp_mul_add_div (Q : ℂ[X]) (t : ℝ) (N r : ℕ) :
    (deriv^[r])
        (fun w : ℂ ↦ Q.eval (Complex.exp (Complex.I * ((t : ℂ) + w / (N : ℂ))))) =
      fun ζ : ℂ ↦ (Complex.I / (N : ℂ)) ^ r *
        ((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[r] Q).eval
          (Complex.exp (Complex.I * ((t : ℂ) + ζ / (N : ℂ)))) := by
  induction r with
  | zero =>
    ext ζ
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext ζ
    have hd : HasDerivAt
        (fun w : ℂ ↦
          ((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[r] Q).eval
            (Complex.exp (Complex.I * ((t : ℂ) + w / (N : ℂ)))))
        ((Complex.I / (N : ℂ)) *
          (eulerDerivation ℂ (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[r]) Q)).eval
            (Complex.exp (Complex.I * ((t : ℂ) + ζ / (N : ℂ))))) ζ :=
      hasDerivAt_eval_exp_mul_add_div (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[r]) Q) t N ζ
    rw [(hd.const_mul ((Complex.I / (N : ℂ)) ^ r)).deriv]
    ring

private lemma iterate_deriv_exp_I_mul_zero (c : ℝ) (r : ℕ) :
    (deriv^[r]) (fun ζ : ℂ ↦ Complex.exp (Complex.I * (c : ℂ) * ζ)) 0 =
      (Complex.I * (c : ℂ)) ^ r := by
  have hiter : ∀ k : ℕ,
      (deriv^[k]) (fun ζ : ℂ ↦ Complex.exp (Complex.I * (c : ℂ) * ζ)) =
        fun ζ : ℂ ↦ (Complex.I * (c : ℂ)) ^ k * Complex.exp (Complex.I * (c : ℂ) * ζ) := by
    intro k
    induction k with
    | zero => ext ζ; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext ζ
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * (c : ℂ) * w))
          (Complex.exp (Complex.I * (c : ℂ) * ζ) * (Complex.I * (c : ℂ))) ζ := by
        have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * (c : ℂ) * w) (Complex.I * (c : ℂ)) ζ := by
          simpa using (hasDerivAt_id ζ).const_mul (Complex.I * (c : ℂ))
        exact hlin.cexp
      rw [(hd.const_mul ((Complex.I * (c : ℂ)) ^ k)).deriv]
      ring
  rw [hiter r]
  simp

private lemma tendsto_iterate_deriv_zero_of_tendstoLocallyUniformlyOn {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hF : ∀ k : ℕ, Differentiable ℂ (F k))
    (hconv : TendstoLocallyUniformlyOn F g Filter.atTop Set.univ) (r : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ (deriv^[r]) (F k) 0) Filter.atTop
      (nhds ((deriv^[r]) g 0)) := by
  have hiter : ∀ m : ℕ,
      TendstoLocallyUniformlyOn (fun k : ℕ ↦ (deriv^[m]) (F k)) ((deriv^[m]) g)
        Filter.atTop Set.univ := by
    intro m
    induction m with
    | zero => simpa using hconv
    | succ m ih =>
      have hderiv := ih.deriv (Filter.Eventually.of_forall fun k ↦
        (differentiable_iterate_deriv_of_differentiable (hF k) m).differentiableOn) isOpen_univ
      simpa only [Function.iterate_succ_apply', Function.comp_def] using hderiv
  exact (hiter r).tendsto_at (Set.mem_univ (0 : ℂ))

private def eulerAsympErr (P : ℕ → ℂ[X]) (m n : ℕ) (z : ℂ) : ℝ :=
  ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval z / ((n : ℂ) ^ m * ((P n).l2Norm : ℂ)) -
    ((‖(P n).derivative.eval z‖ / ((n : ℝ) * (P n).l2Norm)) ^ m : ℂ) *
      ((P n).eval z / ((P n).l2Norm : ℂ))‖

private lemma exists_arg_sphere_eq {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) = z := by
  refine ⟨z.arg, ?_⟩
  have h1 : ‖z‖ = 1 := by simpa using hz
  have h2 := Complex.norm_mul_exp_arg_mul_I z
  rw [h1, Complex.ofReal_one, one_mul, mul_comm] at h2
  exact h2

/-- **Iterated Euler asymptotics for ultraflat polynomial sequences**: if $(P_n)_{n \ge 0}$ is
ultraflat in $\mathbb{C}[X]$ with $(P_n)_k = 0$ for all $k > n$, then for every $m \in \mathbb{N}$,
$\sup_{|z|=1} \left|\frac{(D^m P_n)(z)}{n^m \|P_n\|_2} -
\left(\frac{|P_n'(z)|}{n \|P_n\|_2}\right)^m \frac{P_n(z)}{\|P_n\|_2}\right| \to 0$ as
$n \to \infty$. -/
theorem tendsto_circleSupNorm_iterate_eulerDerivation_sub_norm_deriv_pow {P : ℕ → ℂ[X]}
    (hU : IsUltraflat P) (hdeg : ∀ n k : ℕ, k > n → (P n).coeff k = 0) (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        sSup ((fun z : ℂ ↦
          ‖((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P n)).eval z /
              ((n : ℂ) ^ m * ((P n).l2Norm : ℂ)) -
            ((‖(P n).derivative.eval z‖ / ((n : ℝ) * (P n).l2Norm)) ^ m : ℂ) *
              ((P n).eval z / ((P n).l2Norm : ℂ))‖) '' Metric.sphere 0 1))
      Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun n : ℕ ↦ sSup (eulerAsympErr P m n '' Metric.sphere 0 1))
    Filter.atTop (nhds 0)
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : (fun n : ℕ ↦ sSup (eulerAsympErr P 0 n '' Metric.sphere 0 1)) = fun _ ↦ 0 := by
      ext n
      have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨(1 : ℂ), by simp⟩
      have himg : eulerAsympErr P 0 n '' Metric.sphere (0 : ℂ) 1 = {0} := by
        calc
          eulerAsympErr P 0 n '' Metric.sphere (0 : ℂ) 1
            = (fun _ : ℂ ↦ (0 : ℝ)) '' Metric.sphere (0 : ℂ) 1 :=
                Set.image_congr fun z _ ↦ by simp [eulerAsympErr]
          _ = {0} := hne.image_const 0
      rw [himg, csSup_singleton]
    rw [hzero]
    exact tendsto_const_nhds
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη_pos, hfreq⟩ := hnot
  rw [isUltraflat_def] at hU
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hU.1
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hU.2 (1 / 2 : ℝ) (by norm_num)
  let N₀ : ℕ := max 1 (max N₁ N₂)
  have hN₀_props : ∀ n ≥ N₀, P n ≠ 0 ∧ (P n).circleFlatDeviation ≤ 1 / 2 := by
    intro n hn
    refine ⟨hN₁ n (le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 1 _)) hn), ?_⟩
    have hd := hN₂ n (le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 1 _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (P n).circleFlatDeviation_nonneg] at hd
    exact hd.le
  have hex_step : ∀ B : ℕ, ∃ n ≥ max B N₀, η ≤ sSup (eulerAsympErr P m n '' Metric.sphere 0 1) := by
    intro B
    obtain ⟨n, hnB, hn_ge⟩ := hfreq (max B N₀)
    have hnonneg : 0 ≤ sSup (eulerAsympErr P m n '' Metric.sphere 0 1) := by
      refine Real.sSup_nonneg ?_
      rintro _ ⟨z, _, rfl⟩
      exact norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hn_ge
    exact ⟨n, hnB, hn_ge⟩
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hex_step 0))
    (fun _ prev ↦ Classical.choose (hex_step (prev + 1)))
  have hφ_ge_N₀ : ∀ k : ℕ, N₀ ≤ φ k := by
    intro k
    cases k with
    | zero => exact (le_max_right 0 N₀).trans (Classical.choose_spec (hex_step 0)).1
    | succ k => exact (le_max_right _ N₀).trans (Classical.choose_spec (hex_step (φ k + 1))).1
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hk := (Classical.choose_spec (hex_step (φ k + 1))).1
    exact Nat.lt_of_succ_le ((le_max_left (φ k + 1) N₀).trans hk)
  have hφ_eta : ∀ k : ℕ, η ≤ sSup (eulerAsympErr P m (φ k) '' Metric.sphere 0 1) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hex_step 0)).2
    | succ k => exact (Classical.choose_spec (hex_step (φ k + 1))).2
  have hex_zk : ∀ k : ℕ, ∃ z ∈ Metric.sphere (0 : ℂ) 1, η / 2 ≤ eulerAsympErr P m (φ k) z := by
    intro k
    by_contra! hlt
    have hle : sSup (eulerAsympErr P m (φ k) '' Metric.sphere 0 1) ≤ η / 2 := by
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨z, hz, rfl⟩
      exact (hlt z hz).le
    linarith [hφ_eta k]
  let z : ℕ → ℂ := fun k ↦ Classical.choose (hex_zk k)
  have hz_mem : ∀ k : ℕ, z k ∈ Metric.sphere (0 : ℂ) 1 :=
    fun k ↦ (Classical.choose_spec (hex_zk k)).1
  have hz_err : ∀ k : ℕ, η / 2 ≤ eulerAsympErr P m (φ k) (z k) :=
    fun k ↦ (Classical.choose_spec (hex_zk k)).2
  let t : ℕ → ℝ := fun k ↦ Classical.choose (exists_arg_sphere_eq (hz_mem k))
  have ht_eq : ∀ k : ℕ, Complex.exp (Complex.I * (t k : ℂ)) = z k :=
    fun k ↦ Classical.choose_spec (exists_arg_sphere_eq (hz_mem k))
  let L : ℕ → ℝ := fun k ↦ (P (φ k)).l2Norm
  let δ : ℕ → ℝ := fun k ↦ (P (φ k)).circleFlatDeviation
  have hL_pos : ∀ k : ℕ, 0 < L k := fun k ↦ by
    have hp0 := (hN₀_props (φ k) (hφ_ge_N₀ k)).1
    exact lt_of_le_of_ne (P (φ k)).l2Norm_nonneg (Ne.symm (mt l2Norm_eq_zero_iff.mp hp0))
  have hδ_le_half : ∀ k : ℕ, δ k ≤ 1 / 2 := fun k ↦ (hN₀_props (φ k) (hφ_ge_N₀ k)).2
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := hU.2.comp hφ_mono.tendsto_atTop
  have hsup_le : ∀ k : ℕ, (P (φ k)).circleSupNorm ≤ (1 + δ k) * L k := by
    intro k
    refine circleSupNorm_le_iff.mpr fun w hw ↦ ?_
    have habs := abs_norm_eval_div_l2Norm_sub_one_le (p := P (φ k)) (by simpa using hw)
    have hdiv : ‖(P (φ k)).eval w‖ / L k ≤ 1 + δ k := by linarith [(abs_le.mp habs).2]
    exact (div_le_iff₀ (hL_pos k)).mp hdiv
  have hzk_lower : ∀ k : ℕ, 1 / 2 ≤ ‖(P (φ k)).eval (z k)‖ / L k := by
    intro k
    have habs := abs_norm_eval_div_l2Norm_sub_one_le (p := P (φ k)) (by simpa using hz_mem k)
    linarith [(abs_le.mp habs).1, hδ_le_half k]
  have hzk_ne0 : ∀ k : ℕ, (P (φ k)).eval (z k) ≠ 0 := by
    intro k h0
    have h1 := hzk_lower k
    rw [h0, norm_zero, zero_div] at h1
    linarith
  let u : ℕ → ℂ := fun k ↦ (P (φ k)).eval (z k) / (‖(P (φ k)).eval (z k)‖ : ℂ)
  have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k ↦ by
    simp [u, div_self (norm_ne_zero_iff.mpr (hzk_ne0 k))]
  let G : ℕ → ℂ → ℂ := fun k ζ ↦
    (P (φ k)).eval (Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ)))) /
      (u k * (L k : ℂ))
  have hG_diff : ∀ k : ℕ, Differentiable ℂ (G k) := fun k ζ ↦
    (hasDerivAt_eval_exp_mul_add_div (P (φ k)) (t k) (φ k) ζ).differentiableAt.div_const _
  have hG_zero : ∀ k : ℕ, G k 0 = ((‖(P (φ k)).eval (z k)‖ / L k : ℝ) : ℂ) := fun k ↦ by
    dsimp [G, u]
    rw [zero_div, add_zero, ht_eq k]
    have h1 : (‖(P (φ k)).eval (z k)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hzk_ne0 k))
    have h2 : (L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL_pos k).ne'
    have h3 : (P (φ k)).eval (z k) ≠ 0 := hzk_ne0 k
    push_cast
    field_simp [h1, h2, h3]
  have hG_zero_tendsto : Filter.Tendsto (fun k : ℕ ↦ G k 0) Filter.atTop (nhds 1) := by
    have hreal_t : Filter.Tendsto (fun k : ℕ ↦ ‖(P (φ k)).eval (z k)‖ / L k)
        Filter.atTop (nhds 1) := by
      rw [Metric.tendsto_atTop] at hδ_tendsto ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hδ_tendsto ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hd := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (P (φ k)).circleFlatDeviation_nonneg] at hd
      rw [Real.dist_eq]
      exact (abs_norm_eval_div_l2Norm_sub_one_le (p := P (φ k)) (by simpa using hz_mem k)).trans_lt
        hd
    simpa only [hG_zero, Complex.ofReal_one, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 1).comp hreal_t
  have hw_norm : ∀ (k : ℕ) (ζ : ℂ),
      ‖Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ)))‖ =
        Real.exp (-ζ.im / (Nat.cast (φ k) : ℝ)) := by
    intro k ζ
    rw [Complex.norm_exp, ← Complex.ofReal_natCast (φ k)]
    congr 1
    simp only [Complex.I_mul_re, Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.div_ofReal_im]
    ring
  have hG_real : ∀ (k : ℕ) (x : ℝ), |‖G k x‖ - 1| ≤ δ k := by
    intro k x
    have hw1 : ‖Complex.exp (Complex.I * ((t k : ℂ) + (x : ℂ) / (Nat.cast (φ k) : ℂ)))‖ = 1 := by
      rw [hw_norm k x]; simp
    have hnorm : ‖G k x‖ =
        ‖(P (φ k)).eval (Complex.exp (Complex.I * ((t k : ℂ) + (x : ℂ) / (Nat.cast (φ k) : ℂ))))‖ /
          L k := by
      simp [G, hu_norm k, abs_of_pos (hL_pos k)]
    rw [hnorm]
    exact abs_norm_eval_div_l2Norm_sub_one_le (p := P (φ k)) (by simpa using hw1)
  have hG_upper : ∀ (k : ℕ) (ζ : ℂ), 0 ≤ ζ.im → ‖G k ζ‖ ≤ 1 + δ k := by
    intro k ζ hζ
    have hw1 : ‖Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ)))‖ ≤ 1 := by
      rw [hw_norm k ζ, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    have hnorm : ‖G k ζ‖ =
        ‖(P (φ k)).eval
          (Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ))))‖ / L k := by
      simp [G, hu_norm k, abs_of_pos (hL_pos k)]
    rw [hnorm, div_le_iff₀ (hL_pos k)]
    exact (norm_eval_le_circleSupNorm_of_norm_le_one hw1).trans (hsup_le k)
  have hG_lower : ∀ (k : ℕ) (ζ : ℂ), ζ.im ≤ 0 → ‖G k ζ‖ ≤ (1 + δ k) * Real.exp (-ζ.im) := by
    intro k ζ hζ
    have hφ_pos : (0 : ℝ) < (Nat.cast (φ k) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans (hφ_ge_N₀ k)))
    have hw1 : 1 ≤ ‖Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ)))‖ := by
      rw [hw_norm k ζ, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonneg (by linarith) hφ_pos.le)
    have hnorm : ‖G k ζ‖ =
        ‖(P (φ k)).eval
          (Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ))))‖ / L k := by
      simp [G, hu_norm k, abs_of_pos (hL_pos k)]
    rw [hnorm, div_le_iff₀ (hL_pos k)]
    have hbw := (norm_eval_le_max_one_norm_pow_mul_circleSupNorm (hdeg (φ k))
      (Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ))))).trans
      (mul_le_mul_of_nonneg_left (hsup_le k) (by positivity))
    rw [max_eq_right hw1, hw_norm k ζ, ← Real.exp_natCast_mul,
      mul_div_cancel₀ (-ζ.im) hφ_pos.ne'] at hbw
    linarith
  have hb : TauCeti.IsLocallyBoundedOn G Set.univ := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K _ hK ↦ ?_
    obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_norm.continuousOn
    refine ⟨(3 / 2 : ℝ) * Real.exp M, fun k ζ hζ ↦ ?_⟩
    have hζM : ‖ζ‖ ≤ M := hM ⟨ζ, hζ, rfl⟩
    have hδk : 1 + δ k ≤ 3 / 2 := by linarith [hδ_le_half k]
    rcases le_total 0 ζ.im with him | him
    · calc
        ‖G k ζ‖ ≤ 1 + δ k := hG_upper k ζ him
        _ ≤ 3 / 2 := hδk
        _ ≤ (3 / 2 : ℝ) * Real.exp M :=
            le_mul_of_one_le_right (by norm_num)
              (Real.one_le_exp ((norm_nonneg ζ).trans hζM))
    · calc
        ‖G k ζ‖ ≤ (1 + δ k) * Real.exp (-ζ.im) := hG_lower k ζ him
        _ ≤ (3 / 2 : ℝ) * Real.exp M := by
            refine mul_le_mul hδk (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by norm_num)
            exact (neg_le_abs ζ.im).trans ((Complex.abs_im_le_norm ζ).trans hζM)
  obtain ⟨ψ, g, hψ, hg_holo, hconv⟩ :=
    TauCeti.montel isOpen_univ (fun k ↦ (hG_diff k).differentiableOn) hb
  have hg_entire : Differentiable ℂ g := differentiableOn_univ.mp hg_holo
  have hg0 : g 0 = 1 := tendsto_nhds_unique (hconv.tendsto_at (Set.mem_univ (0 : ℂ)))
    (hG_zero_tendsto.comp hψ.tendsto_atTop)
  have hg_real : ∀ x : ℝ, ‖g x‖ = 1 := fun x ↦ by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖G (ψ k) x‖) Filter.atTop (nhds ‖g x‖) :=
      (hconv.tendsto_at (Set.mem_univ (x : ℂ))).norm
    have hlim1 : Filter.Tendsto (fun k : ℕ ↦ ‖G (ψ k) x‖) Filter.atTop (nhds 1) := by
      rw [Metric.tendsto_atTop] at hδ_tendsto ⊢
      intro ε hε
      obtain ⟨K, hK⟩ := hδ_tendsto ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have hd := hK (ψ k) (hk.trans (hψ.id_le k))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (P (φ (ψ k))).circleFlatDeviation_nonneg] at hd
      rw [Real.dist_eq]
      exact (hG_real (ψ k) x).trans_lt hd
    exact tendsto_nhds_unique hlim hlim1
  have hg_upper : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖G (ψ k) ζ‖) Filter.atTop (nhds ‖g ζ‖) :=
      (hconv.tendsto_at (Set.mem_univ ζ)).norm
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 + δ (ψ k)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hδ_tendsto.comp hψ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hlim h1 (Filter.Eventually.of_forall fun k ↦ hG_upper (ψ k) ζ hζ)
  have hg_lower : ∀ ζ : ℂ, ζ.im ≤ 0 → ‖g ζ‖ ≤ Real.exp (-ζ.im) := fun ζ hζ ↦ by
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖G (ψ k) ζ‖) Filter.atTop (nhds ‖g ζ‖) :=
      (hconv.tendsto_at (Set.mem_univ ζ)).norm
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 + δ (ψ k)) * Real.exp (-ζ.im))
        Filter.atTop (nhds (Real.exp (-ζ.im))) := by
      have h10 : Filter.Tendsto (fun k : ℕ ↦ 1 + δ (ψ k)) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add (hδ_tendsto.comp hψ.tendsto_atTop)
      simpa using h10.mul_const (Real.exp (-ζ.im))
    exact le_of_tendsto_of_tendsto hlim h1 (Filter.Eventually.of_forall fun k ↦ hG_lower (ψ k) ζ hζ)
  obtain ⟨c, hc, hg_eq⟩ :=
    Complex.eq_exp_I_mul_of_unimodular_real_of_exp_type hg_entire hg0 hg_real hg_upper hg_lower
  have hg_fun : g = fun ζ : ℂ ↦ Complex.exp (Complex.I * (c : ℂ) * ζ) := _root_.funext hg_eq
  have hderiv_at_zero : ∀ r : ℕ,
      Filter.Tendsto (fun k : ℕ ↦ (deriv^[r]) (G (ψ k)) 0) Filter.atTop
        (nhds ((Complex.I * (c : ℂ)) ^ r)) := fun r ↦ by
    have ht := tendsto_iterate_deriv_zero_of_tendstoLocallyUniformlyOn
      (fun k ↦ hG_diff (ψ k)) hconv r
    rwa [hg_fun, iterate_deriv_exp_I_mul_zero c r] at ht
  have hG_iter_zero : ∀ (k r : ℕ),
      (deriv^[r]) (G k) 0 =
        (Complex.I ^ r / u k) *
          (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[r] (P (φ k))).eval (z k) /
            ((Nat.cast (φ k) : ℂ) ^ r * (L k : ℂ))) := by
    intro k r
    have hdiv : G k = fun ζ : ℂ ↦ (u k * (L k : ℂ))⁻¹ *
        (P (φ k)).eval (Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ)))) := by
      ext ζ
      dsimp [G]
      ring
    have hdiff_inner : Differentiable ℂ
        (fun ζ : ℂ ↦ (P (φ k)).eval
          (Complex.exp (Complex.I * ((t k : ℂ) + ζ / (Nat.cast (φ k) : ℂ))))) :=
      fun ζ ↦ (hasDerivAt_eval_exp_mul_add_div (P (φ k)) (t k) (φ k) ζ).differentiableAt
    rw [hdiv, iterate_deriv_const_mul hdiff_inner, iterate_deriv_eval_exp_mul_add_div]
    simp only [zero_div, add_zero, ht_eq k, div_pow]
    ring
  have hnorm_deriv_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ ‖(P (φ (ψ k))).derivative.eval (z (ψ k))‖ /
          ((Nat.cast (φ (ψ k)) : ℝ) * L (ψ k)))
        Filter.atTop (nhds c) := by
    have h1 := (hderiv_at_zero 1).norm
    have hIc : ‖Complex.I * (c : ℂ)‖ = c := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hc.1]
    rw [pow_one, hIc] at h1
    refine h1.congr fun k ↦ ?_
    rw [hG_iter_zero (ψ k) 1]
    simp only [pow_one, Function.iterate_one, eval_eulerDerivation]
    have hzk1 : ‖z (ψ k)‖ = 1 := by simpa using hz_mem (ψ k)
    rw [norm_mul, norm_div, Complex.norm_I, hu_norm (ψ k), div_one, one_mul,
      norm_div, norm_mul, hzk1, one_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_of_nonneg (hL_pos (ψ k)).le]
  have hDm_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ (u (ψ k))⁻¹ *
          (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P (φ (ψ k)))).eval (z (ψ k)) /
            ((Nat.cast (φ (ψ k)) : ℂ) ^ m * (L (ψ k) : ℂ))))
        Filter.atTop (nhds ((c : ℂ) ^ m)) := by
    have hIm_ne : (Complex.I : ℂ) ^ m ≠ 0 := pow_ne_zero m Complex.I_ne_zero
    have hmul := (hderiv_at_zero m).const_mul ((Complex.I ^ m)⁻¹)
    have hlim_c : (Complex.I ^ m)⁻¹ * (Complex.I * (c : ℂ)) ^ m = (c : ℂ) ^ m := by
      rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ hIm_ne, one_mul]
    rw [hlim_c] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [hG_iter_zero (ψ k) m]
    have hassoc : (Complex.I ^ m)⁻¹ * (Complex.I ^ m / u (ψ k)) = (u (ψ k))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hIm_ne, one_mul]
    rw [← mul_assoc, hassoc]
  have hP0_tendsto :
      Filter.Tendsto
        (fun k : ℕ ↦ (u (ψ k))⁻¹ * ((P (φ (ψ k))).eval (z (ψ k)) / (L (ψ k) : ℂ)))
        Filter.atTop (nhds 1) := by
    refine (hG_zero_tendsto.comp hψ.tendsto_atTop).congr fun k ↦ ?_
    have h0 := hG_iter_zero (ψ k) 0
    simp only [Function.iterate_zero, id_eq, pow_zero, one_div, one_mul] at h0
    exact h0
  have herr_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ eulerAsympErr P m (φ (ψ k)) (z (ψ k)))
        Filter.atTop (nhds 0) := by
    have hpow_c :
        Filter.Tendsto
          (fun k : ℕ ↦
            (((‖(P (φ (ψ k))).derivative.eval (z (ψ k))‖ /
              ((Nat.cast (φ (ψ k)) : ℝ) * L (ψ k))) ^ m : ℝ) : ℂ))
          Filter.atTop (nhds ((c : ℂ) ^ m)) := by
      simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_natCast] using
        (Complex.continuous_ofReal.tendsto (c ^ m)).comp (hnorm_deriv_tendsto.pow m)
    have hsub := hDm_tendsto.sub (hpow_c.mul hP0_tendsto)
    rw [mul_one, sub_self] at hsub
    have hsub_norm := hsub.norm
    rw [norm_zero] at hsub_norm
    refine hsub_norm.congr fun k ↦ ?_
    unfold eulerAsympErr
    have hu1 : ‖u (ψ k)‖ = 1 := hu_norm (ψ k)
    have heq_mul :
        (u (ψ k))⁻¹ *
          (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P (φ (ψ k)))).eval (z (ψ k)) /
              ((Nat.cast (φ (ψ k)) : ℂ) ^ m * (L (ψ k) : ℂ)) -
            ((‖(P (φ (ψ k))).derivative.eval (z (ψ k))‖ /
              ((Nat.cast (φ (ψ k)) : ℝ) * L (ψ k))) ^ m : ℂ) *
              ((P (φ (ψ k))).eval (z (ψ k)) / (L (ψ k) : ℂ))) =
        (u (ψ k))⁻¹ *
          (((eulerDerivation ℂ : ℂ[X] → ℂ[X])^[m] (P (φ (ψ k)))).eval (z (ψ k)) /
            ((Nat.cast (φ (ψ k)) : ℂ) ^ m * (L (ψ k) : ℂ))) -
        (((‖(P (φ (ψ k))).derivative.eval (z (ψ k))‖ /
          ((Nat.cast (φ (ψ k)) : ℝ) * L (ψ k))) ^ m : ℝ) : ℂ) *
          ((u (ψ k))⁻¹ * ((P (φ (ψ k))).eval (z (ψ k)) / (L (ψ k) : ℂ))) := by
      push_cast; ring
    rw [← heq_mul, norm_mul, norm_inv, hu1, inv_one, one_mul]
  have hcontra := le_of_tendsto_of_tendsto tendsto_const_nhds herr_tendsto
    (Filter.Eventually.of_forall fun k ↦ hz_err (ψ k))
  linarith

end EulerAsymptotics

end Polynomial

end
