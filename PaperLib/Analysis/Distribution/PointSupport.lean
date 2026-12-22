module

public import Mathlib.Analysis.Distribution.Support

import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.Order
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Jet Vanishing and Schwartz Structure Theorem for Point-Supported Distributions

This module establishes the jet-vanishing principle for finite-order distributions at a point and
Laurent Schwartz's structure theorem characterizing classical distributions on an open subset
`Ω ⊆ ℝ` supported in a singleton `{a}` as unique finite linear combinations of derivatives of the
Dirac point mass `δ_a`.

1. **Jet decay and rescaled cutoff estimates**: if a `C^N` map `φ : E → G` between real normed
   spaces has vanishing iterated Fréchet derivatives up to order `N` at `a`, the segment mean-value
   inequality yields `‖D^i φ(x)‖ ≤ ε ‖x - a‖ ^ (N - i)` near `a`. Rescaling a smooth compactly
   supported bump function around `a` approximates any test function `φ ∈ 𝓓(Ω, ℝ)` with vanishing
   `N`-jet at `a` by test functions agreeing with `φ` near `a`, supported in `closedBall a r₀`, and
   having uniformly small `C^N` seminorms. Consequently, any distribution `T ∈ 𝓓'(Ω, F)` supported
   in `{a}` vanishes on test functions whose `N`-jet at `a` vanishes for sufficiently large `N`.
2. **One-dimensional Dirac derivatives and Taylor jet decomposition**: on `Ω : Opens ℝ`, we define
   the `k`-th Dirac derivative `Distribution.deltaDeriv a k = ∂_1^[k] δ_a`, its vector-valued
   tensor multiple `Distribution.deltaDerivSMul a k c`, the normalized cutoff Taylor monomials
   `TestFunction.taylorBasis a χ k`, and the order-`N` Taylor jet remainder
   `TestFunction.taylorJetRemainder a χ N φ`.
3. **Biorthogonality and linear independence**: when `χ` equals `1` near `a`, the derivatives of
   `taylorBasis a χ k` at `a` are Kronecker-biorthogonal, the jet remainder has vanishing `N`-jet
   at `a`, and the Dirac derivative family `{δ_a^{(k)}}_{k ∈ ℕ}` is linearly independent when
   `a ∈ Ω`.
4. **Schwartz structure theorem**: any normed-space-valued distribution `T ∈ 𝓓'(Ω, F)` satisfies
   `dsupport T ⊆ {a}` if and only if `T` is a finite sum `∑ k ∈ range (N + 1), δ_a^{(k)} ⊗ c_k`,
   with coefficients uniquely given for any local unit cutoff `χ` near `a` by
   `c_k = (-1)^k • T (taylorBasis a χ k)`.

## Main declarations

* `ContDiff.exists_norm_iteratedFDeriv_le_of_eq_zero`: Taylor jet decay
  `‖D^i φ(x)‖ ≤ ε * ‖x - a‖ ^ (N - i)` on a small ball when `D^i φ(a) = 0` for all `i ≤ N`.
* `TestFunction.exists_norm_iteratedFDeriv_le_of_eq_zero`: jet decay for test functions in
  `𝓓(Ω, G)` with vanishing `N`-jet at `a`.
* `TestFunction.exists_eventuallyEq_and_norm_iteratedFDeriv_le`: rescaled bump cutoff producing a
  test function supported in `closedBall a r₀`, equal to `φ` near `a`, with `C^N` norm at most `ε`.
* `Distribution.apply_eq_zero_of_norm_apply_le_of_eventuallyEq`: an order-`N` distribution on a
  compact ball preserving germ equality at `a` vanishes on test functions with vanishing `N`-jet.
* `Distribution.apply_eq_zero_of_iteratedFDeriv_eq_zero`: vanishing of a point-supported
  distribution of order `N` on test functions with vanishing `N`-jet at `a`.
* `Distribution.exists_apply_eq_zero_of_iteratedFDeriv_eq_zero`: every point-supported distribution
  on a finite-dimensional open domain annihilates test functions with vanishing `N`-jet for some
  `N`.
* `Distribution.apply_eq_zero_of_iteratedDeriv_eq_zero` and
  `Distribution.exists_apply_eq_zero_of_iteratedDeriv_eq_zero`: one-dimensional `iteratedDeriv`
  specializations.
* `Distribution.deltaDeriv`: the `k`-th derivative `(∂_1)^[k] δ_a` in `𝓓'(Ω, ℝ)`.
* `Distribution.deltaDerivSMul`: the `F`-valued Dirac derivative term `δ_a^{(k)} ⊗ c` in
  `𝓓'(Ω, F)`.
* `TestFunction.taylorBasis`: the cutoff Taylor basis test function
  `x ↦ (x - a)^k * (k!)⁻¹ * χ(x)`.
* `TestFunction.taylorJetRemainder`: the order-`N` Taylor jet remainder test function at `a`.
* `TestFunction.iteratedDeriv_taylorBasis_eq` and `Distribution.deltaDeriv_taylorBasis_eq`:
  biorthogonality of `taylorBasis` and `deltaDeriv`.
* `TestFunction.iteratedDeriv_taylorJetRemainder_eq_zero` and
  `TestFunction.iteratedFDeriv_taylorJetRemainder_eq_zero`: vanishing of the `N`-jet of
  `taylorJetRemainder` at `a`.
* `Distribution.eq_zero_of_sum_deltaDerivSMul_eq_zero` and
  `Distribution.linearIndependent_deltaDeriv`: coefficient extraction and linear independence of
  Dirac derivatives.
* `Distribution.coeff_eq_of_eq_sum_deltaDerivSMul`: uniqueness of coefficients in a finite Dirac
  derivative expansion.
* `Distribution.exists_eq_sum_deltaDerivSMul_of_dsupport_subset_singleton`: explicit stabilizing
  Taylor jet expansion of a point-supported distribution.
* `Distribution.dsupport_subset_singleton_iff`: Schwartz structure theorem characterizing
  `dsupport T ⊆ {a}`.

## References

* Alexander Rothkopf, Jan Nordström, *The crucial role of Lagrange multipliers in a space-time
  symmetry preserving discretization scheme for IVPs*, arXiv:2312.09772 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter LineDeriv Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### Jet decay and rescaled bump cutoffs -/

namespace ContDiff

/-- If `φ : E → G` is `C^N` between real normed spaces and all iterated Fréchet derivatives of `φ`
of order at most `N` vanish at `a`, then for every `ε > 0` and `r > 0` there exists `δ ∈ (0, r)`
such that `‖iteratedFDeriv ℝ i φ x‖ ≤ ε * ‖x - a‖ ^ (N - i)` for all `x ∈ ball a δ` and `i ≤ N`. -/
theorem exists_norm_iteratedFDeriv_le_of_eq_zero
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → G} {a : E} {N : ℕ} (hφ : ContDiff ℝ N φ)
    (ha : ∀ i ≤ N, iteratedFDeriv ℝ i φ a = 0)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ x ∈ ball a δ, ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i φ x‖ ≤ ε * ‖x - a‖ ^ (N - i) := by
  have hcont : ContinuousAt (iteratedFDeriv ℝ N φ) a :=
    hφ.continuous_iteratedFDeriv'.continuousAt
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min δ₀ (r / 2),
    ⟨lt_min hδ₀ (half_pos hr), (min_le_right _ _).trans_lt (half_lt_self hr)⟩, ?_⟩
  set δ := min δ₀ (r / 2)
  suffices hstep : ∀ k : ℕ, ∀ i : ℕ, i + k = N → ∀ x ∈ ball a δ,
      ‖iteratedFDeriv ℝ i φ x‖ ≤ ε * ‖x - a‖ ^ k by
    intro x hx i hi
    exact hstep (N - i) i (Nat.add_sub_of_le hi) x hx
  intro k
  induction k with
  | zero =>
    intro i hi x hx
    obtain rfl : i = N := by omega
    have hx₀ : Dist.dist x a < δ₀ := (mem_ball.mp hx).trans_le (min_le_left _ _)
    have hN := hball₀ hx₀
    rw [ha i le_rfl, dist_zero_right] at hN
    simpa using hN.le
  | succ k ih =>
    intro i hik x hx
    have hiN : i < N := by omega
    have hdiff : ∀ y ∈ segment ℝ a x, DifferentiableAt ℝ (iteratedFDeriv ℝ i φ) y := fun y _ ↦
      hφ.contDiffAt.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hiN)
    have hseg_norm : ∀ y ∈ segment ℝ a x, ‖y - a‖ ≤ ‖x - a‖ := by
      rintro y ⟨u, v, hu, hv, huv, rfl⟩
      have heq : u • a + v • x - a = v • (x - a) := by
        calc u • a + v • x - a = u • a + v • x - (u + v) • a := by rw [huv, one_smul]
          _ = v • (x - a) := by rw [add_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hv]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hbound : ∀ y ∈ segment ℝ a x,
        ‖fderiv ℝ (iteratedFDeriv ℝ i φ) y‖ ≤ ε * ‖x - a‖ ^ k := by
      intro y hy
      have hy_ball : y ∈ ball a δ := by
        rw [mem_ball, dist_eq_norm]
        exact (hseg_norm y hy).trans_lt (by simpa [dist_eq_norm] using mem_ball.mp hx)
      rw [norm_fderiv_iteratedFDeriv]
      exact (ih (i + 1) (by omega) y hy_ball).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hseg_norm y hy) k) hε.le)
    have hmvt := (convex_segment a x).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
      (left_mem_segment ℝ a x) (right_mem_segment ℝ a x)
    rw [ha i hiN.le, sub_zero] at hmvt
    calc ‖iteratedFDeriv ℝ i φ x‖ ≤ (ε * ‖x - a‖ ^ k) * ‖x - a‖ := hmvt
      _ = ε * ‖x - a‖ ^ (k + 1) := by ring

end ContDiff

namespace TestFunction

section JetDecay

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {Ω : Opens E}

/-- If a smooth test function `φ ∈ 𝓓(Ω, G)` satisfies `iteratedFDeriv ℝ i φ a = 0` for all `i ≤ N`,
then for every `ε > 0` and `r > 0` there exists `δ ∈ (0, r)` such that
`‖iteratedFDeriv ℝ i φ x‖ ≤ ε * ‖x - a‖ ^ (N - i)` on `ball a δ` for all `i ≤ N`. -/
theorem exists_norm_iteratedFDeriv_le_of_eq_zero {a : E} {N : ℕ} (φ : 𝓓(Ω, G))
    (ha : ∀ i ≤ N, iteratedFDeriv ℝ i (φ : E → G) a = 0)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ x ∈ ball a δ, ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i (φ : E → G) x‖ ≤ ε * ‖x - a‖ ^ (N - i) :=
  (φ.contDiff.of_le (mod_cast le_top)).exists_norm_iteratedFDeriv_le_of_eq_zero ha hε hr

/-- On a finite-dimensional real normed space `E`, if `φ ∈ 𝓓(Ω, ℝ)` has vanishing `N`-jet at `a`,
then for every `r₀ > 0` and `ε > 0` there exists a test function `ψ ∈ 𝓓(Ω, ℝ)` supported in
`closedBall a r₀` that agrees with `φ` on a neighborhood of `a` and satisfies
`‖iteratedFDeriv ℝ i ψ x‖ ≤ ε` for all `i ≤ N` and `x ∈ E`. -/
theorem exists_eventuallyEq_and_norm_iteratedFDeriv_le [FiniteDimensional ℝ E]
    {a : E} {r₀ : ℝ} (hr₀ : 0 < r₀) {N : ℕ}
    {φ : 𝓓(Ω, ℝ)} (ha : ∀ i ≤ N, iteratedFDeriv ℝ i (φ : E → ℝ) a = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(Ω, ℝ), tsupport (ψ : E → ℝ) ⊆ closedBall a r₀ ∧
      (ψ : E → ℝ) =ᶠ[𝓝 a] φ ∧
      ∀ i ≤ N, ∀ x : E, ‖iteratedFDeriv ℝ i (ψ : E → ℝ) x‖ ≤ ε := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_bound : ∀ m : ℕ, ∃ B : ℝ, ∀ y : E, ‖iteratedFDeriv ℝ m b y‖ ≤ B := fun m ↦ by
    obtain ⟨B, hB⟩ := ((b.contDiff (n := ⊤)).continuous_iteratedFDeriv
      (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
      ((b.hasCompactSupport.iteratedFDeriv m).comp_left norm_zero)
    exact ⟨B, fun y ↦ hB (mem_range_self y)⟩
  choose Bm hBm using hb_bound
  let B : ℝ := max 1 (∑ m ∈ Finset.range (N + 1), |Bm m|)
  have hB_one : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_one
  have hBm_le : ∀ m ≤ N, ∀ y : E, ‖iteratedFDeriv ℝ m b y‖ ≤ B := fun m hm y ↦ by
    refine (hBm m y).trans ((le_abs_self _).trans ?_)
    exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (Bm k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right _ _)
  have h2N : (0 : ℝ) < 2 ^ N * B := by positivity
  let η : ℝ := ε / (2 ^ N * B)
  have hη : 0 < η := div_pos hε h2N
  obtain ⟨δ₁, hδ₁, hjet⟩ := φ.exists_norm_iteratedFDeriv_le_of_eq_zero ha hη
    (lt_min hr₀ zero_lt_one)
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁.1
  have hδ_lt_δ₁ : δ < δ₁ := half_lt_self hδ₁.1
  have hδ_le_r₀ : δ ≤ r₀ := hδ_lt_δ₁.le.trans (hδ₁.2.le.trans (min_le_left _ _))
  have hδ_le_one : δ ≤ 1 := hδ_lt_δ₁.le.trans (hδ₁.2.le.trans (min_le_right _ _))
  let χ : E → ℝ := fun x ↦ b (δ⁻¹ • (x - a))
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (b.contDiff (n := ⊤)).comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hχ_supp : Function.support χ ⊆ ball a δ := by
    intro x hx
    rw [mem_ball, dist_eq_norm]
    by_contra hge
    apply hx
    refine b.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    change 1 ≤ δ⁻¹ * ‖x - a‖
    exact (le_inv_mul_iff₀ hδ_pos).mpr (by linarith [not_lt.mp hge])
  have hχ_tsupp : tsupport χ ⊆ closedBall a δ :=
    closure_minimal (hχ_supp.trans ball_subset_closedBall) isClosed_closedBall
  have hχ_one : χ =ᶠ[𝓝 a] 1 := by
    filter_upwards [ball_mem_nhds a (half_pos hδ_pos)] with x hx
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
    change δ⁻¹ * ‖x - a‖ ≤ 1 / 2
    rw [inv_mul_le_iff₀ hδ_pos]
    have hx' : ‖x - a‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hx
    linarith
  let ψ : 𝓓(Ω, ℝ) := smulLeftCLM Ω ℝ ⊤ χ φ
  have hψ_tsupp : tsupport (ψ : E → ℝ) ⊆ closedBall a δ :=
    (tsupport_smulLeftCLM_subset χ φ).trans (inter_subset_left.trans hχ_tsupp)
  refine ⟨ψ, hψ_tsupp.trans (closedBall_subset_closedBall hδ_le_r₀), ?_, ?_⟩
  · filter_upwards [hχ_one] with x hx
    have hx1 : χ x = 1 := hx
    change smulLeftCLM Ω ℝ ⊤ χ φ x = φ x
    simp [smulLeftCLM_apply hχ_smooth, hx1]
  · intro i hi x
    by_cases hx : x ∈ closedBall a δ
    · have hx_ball : x ∈ ball a δ₁ := by
        rw [mem_ball]
        exact (mem_closedBall.mp hx).trans_lt hδ_lt_δ₁
      have hx_norm : ‖x - a‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hx
      have hψ_coe : (ψ : E → ℝ) = fun y ↦ χ y * φ y := by
        ext y
        change smulLeftCLM Ω ℝ ⊤ χ φ y = χ y * φ y
        simp [smulLeftCLM_apply hχ_smooth]
      rw [hψ_coe]
      refine (norm_iteratedFDeriv_mul_le hχ_smooth φ.contDiff x (n := i)
        (mod_cast le_top)).trans ?_
      have hterm : ∀ k ∈ Finset.range (i + 1),
          (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ x‖ *
              ‖iteratedFDeriv ℝ (i - k) (φ : E → ℝ) x‖ ≤
            (i.choose k : ℝ) * (B * η) := by
        intro k hk
        have hki : k ≤ i := Finset.mem_range_succ_iff.mp hk
        have hχk : ‖iteratedFDeriv ℝ k χ x‖ ≤ B * (δ⁻¹) ^ k := by
          let g : E → ℝ := fun z ↦ b (δ⁻¹ • z)
          have hχ_eq : iteratedFDeriv ℝ k χ x = iteratedFDeriv ℝ k g (x - a) :=
            iteratedFDeriv_comp_sub (f := g) k a x
          have hg_eq : iteratedFDeriv ℝ k g (x - a) =
              (δ⁻¹) ^ k • iteratedFDeriv ℝ k b (δ⁻¹ • (x - a)) :=
            congrFun (iteratedFDeriv_comp_const_smul δ⁻¹
              ((b.contDiff (n := ⊤)).of_le (mod_cast le_top))) (x - a)
          rw [hχ_eq, hg_eq, norm_smul,
            Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hδ_pos.le) k), mul_comm]
          exact mul_le_mul_of_nonneg_right (hBm_le k (hki.trans hi) _)
            (pow_nonneg (inv_nonneg.mpr hδ_pos.le) k)
        have hφk : ‖iteratedFDeriv ℝ (i - k) (φ : E → ℝ) x‖ ≤ η * δ ^ (N - (i - k)) :=
          (hjet x hx_ball (i - k) ((Nat.sub_le i k).trans hi)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx_norm _) hη.le)
        calc (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ x‖ *
              ‖iteratedFDeriv ℝ (i - k) (φ : E → ℝ) x‖
            ≤ (i.choose k : ℝ) * (B * (δ⁻¹) ^ k) * (η * δ ^ (N - (i - k))) := by
              gcongr
          _ = (i.choose k : ℝ) * (B * η) * ((δ⁻¹) ^ k * δ ^ (k + (N - i))) := by
              have hexp : N - (i - k) = k + (N - i) := by omega
              rw [hexp]
              ring
          _ = (i.choose k : ℝ) * (B * η) * δ ^ (N - i) := by
              rw [pow_add, ← mul_assoc ((δ⁻¹) ^ k), ← mul_pow, inv_mul_cancel₀ hδ_pos.ne',
                one_pow, one_mul]
          _ ≤ (i.choose k : ℝ) * (B * η) * 1 := by
              gcongr
              exact pow_le_one₀ hδ_pos.le hδ_le_one
          _ = (i.choose k : ℝ) * (B * η) := mul_one _
      calc ∑ k ∈ Finset.range (i + 1),
            (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ x‖ *
              ‖iteratedFDeriv ℝ (i - k) (φ : E → ℝ) x‖
          ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * (B * η) :=
            Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ i * (B * η) := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
              Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ N * (B * η) := by
            gcongr
            exact one_le_two
        _ = ε := by
            simp only [η]
            field_simp [hB_pos.ne']
    · have hx_not : x ∉ tsupport (iteratedFDeriv ℝ i (ψ : E → ℝ)) :=
        fun h ↦ hx (hψ_tsupp (tsupport_iteratedFDeriv_subset i h))
      rw [image_eq_zero_of_notMem_tsupport hx_not, norm_zero]
      exact hε.le

end JetDecay

end TestFunction

/-! ### Vanishing of finite-order point-supported distributions on vanishing jets -/

namespace Distribution

section JetVanishing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}

/-- If `T : 𝓓'(Ω, F)` satisfies an order-`N` seminorm bound on a compact closed ball
`closedBall a r₀` (`r₀ > 0`) and depends at `φ` only on the germ at `a`, then `T φ = 0` whenever
all iterated Fréchet derivatives of `φ` of order at most `N` vanish at `a`. -/
theorem apply_eq_zero_of_norm_apply_le_of_eventuallyEq (T : 𝓓'(Ω, F))
    {a : E} {r₀ C : ℝ} {N : ℕ} (hr₀ : 0 < r₀) (hcpt : IsCompact (closedBall a r₀))
    (hT : ∀ ψ : 𝓓(Ω, ℝ), tsupport (ψ : E → ℝ) ⊆ closedBall a r₀ → ∀ M, 0 ≤ M →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (ψ : E → ℝ) x‖ ≤ M) → ‖T ψ‖ ≤ C * M)
    {φ : 𝓓(Ω, ℝ)} (hgerm : ∀ ψ : 𝓓(Ω, ℝ), (ψ : E → ℝ) =ᶠ[𝓝 a] φ → T ψ = T φ)
    (hφ : ∀ i ≤ N, iteratedFDeriv ℝ i (φ : E → ℝ) a = 0) :
    T φ = 0 := by
  have : FiniteDimensional ℝ E := .of_isCompact_closedBall ℝ hr₀ hcpt
  have hC0 : 0 ≤ C := by
    have h := hT 0 (by simp) 1 zero_le_one fun i _ x ↦ by simp
    simpa using h
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  rw [zero_add]
  have hε : 0 < δ / (C + 1) := div_pos hδ (by linarith)
  obtain ⟨ψ, hψ_supp, hψ_germ, hψ_bound⟩ :=
    TestFunction.exists_eventuallyEq_and_norm_iteratedFDeriv_le hr₀ hφ hε
  rw [← hgerm ψ hψ_germ]
  calc ‖T ψ‖ ≤ C * (δ / (C + 1)) := hT ψ hψ_supp (δ / (C + 1)) hε.le hψ_bound
    _ = C / (C + 1) * δ := by ring
    _ ≤ 1 * δ := by
        gcongr
        exact (div_le_one (by linarith)).mpr (by linarith)
    _ = δ := one_mul δ

/-- If `T : 𝓓'(Ω, F)` has distributional support contained in `{a}` and satisfies an order-`N`
seminorm bound on a compact closed ball `closedBall a r₀` (`r₀ > 0`), then `T φ = 0` for every
test function `φ ∈ 𝓓(Ω, ℝ)` whose iterated Fréchet derivatives of order at most `N` vanish at
`a`. -/
theorem apply_eq_zero_of_iteratedFDeriv_eq_zero (T : 𝓓'(Ω, F)) {a : E}
    (hsupp : dsupport T ⊆ {a}) {r₀ C : ℝ} {N : ℕ} (hr₀ : 0 < r₀)
    (hcpt : IsCompact (closedBall a r₀))
    (hT : ∀ ψ : 𝓓(Ω, ℝ), tsupport (ψ : E → ℝ) ⊆ closedBall a r₀ → ∀ M, 0 ≤ M →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (ψ : E → ℝ) x‖ ≤ M) → ‖T ψ‖ ≤ C * M)
    {φ : 𝓓(Ω, ℝ)} (hφ : ∀ i ≤ N, iteratedFDeriv ℝ i (φ : E → ℝ) a = 0) :
    T φ = 0 := by
  have : FiniteDimensional ℝ E := .of_isCompact_closedBall ℝ hr₀ hcpt
  refine apply_eq_zero_of_norm_apply_le_of_eventuallyEq T hr₀ hcpt hT (fun ψ hψ ↦ ?_) hφ
  exact map_eq_map_of_eventuallyEq T
    (hψ.filter_mono ((nhdsSet_mono hsupp).trans_eq nhdsSet_singleton))

/-- On a finite-dimensional real normed space `E`, if `a ∈ Ω` and `T : 𝓓'(Ω, F)` satisfies
`dsupport T ⊆ {a}`, then there exists an order `N : ℕ` such that `T φ = 0` whenever
`iteratedFDeriv ℝ i φ a = 0` for all `i ≤ N`. -/
theorem exists_apply_eq_zero_of_iteratedFDeriv_eq_zero [FiniteDimensional ℝ E] (T : 𝓓'(Ω, F))
    {a : E} (ha : a ∈ Ω) (hsupp : dsupport T ⊆ {a}) :
    ∃ N : ℕ, ∀ φ : 𝓓(Ω, ℝ), (∀ i ≤ N, iteratedFDeriv ℝ i (φ : E → ℝ) a = 0) → T φ = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds ha)
  let K : Compacts E := ⟨closedBall a r₀, isCompact_closedBall a r₀⟩
  obtain ⟨N, C, -, -, hT⟩ := T.exists_norm_apply_le (K := K) hball
  exact ⟨N, fun φ hφ ↦
    apply_eq_zero_of_iteratedFDeriv_eq_zero T hsupp hr₀ K.isCompact hT hφ⟩

/-- On a finite-dimensional real normed space `E`, a distribution on `Ω` supported in `{a}` with
`a ∉ Ω` is identically zero. -/
theorem eq_zero_of_dsupport_subset_singleton_of_notMem [FiniteDimensional ℝ E] (T : 𝓓'(Ω, F))
    {a : E} (hsupp : dsupport T ⊆ {a}) (ha : a ∉ Ω) : T = 0 := by
  ext φ
  refine map_eq_zero_of_disjoint_dsupport T (Disjoint.mono_right hsupp ?_)
  rw [disjoint_singleton_right]
  exact fun hmem ↦ ha (φ.tsupport_subset hmem)

end JetVanishing

section RealLineJetVanishing

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens ℝ}

/-- On an open subset `Ω ⊆ ℝ`, if `T : 𝓓'(Ω, F)` has `dsupport T ⊆ {a}` and satisfies an order-`N`
seminorm bound on `closedBall a r₀` (`r₀ > 0`), then `T φ = 0` whenever `iteratedDeriv i φ a = 0`
for all `i ≤ N`. -/
theorem apply_eq_zero_of_iteratedDeriv_eq_zero (T : 𝓓'(Ω, F)) {a : ℝ}
    (hsupp : dsupport T ⊆ {a}) {r₀ C : ℝ} {N : ℕ} (hr₀ : 0 < r₀)
    (hT : ∀ ψ : 𝓓(Ω, ℝ), tsupport (ψ : ℝ → ℝ) ⊆ closedBall a r₀ → ∀ M, 0 ≤ M →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i (ψ : ℝ → ℝ) x‖ ≤ M) → ‖T ψ‖ ≤ C * M)
    {φ : 𝓓(Ω, ℝ)} (hφ : ∀ i ≤ N, iteratedDeriv i (φ : ℝ → ℝ) a = 0) :
    T φ = 0 := by
  refine apply_eq_zero_of_iteratedFDeriv_eq_zero T hsupp hr₀ (isCompact_closedBall a r₀) hT
    fun i hi ↦ ?_
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hφ i hi, norm_zero]

/-- On an open subset `Ω ⊆ ℝ`, if `a ∈ Ω` and `T : 𝓓'(Ω, F)` satisfies `dsupport T ⊆ {a}`, then
there exists `N : ℕ` such that `T φ = 0` whenever `iteratedDeriv i φ a = 0` for all `i ≤ N`. -/
theorem exists_apply_eq_zero_of_iteratedDeriv_eq_zero (T : 𝓓'(Ω, F)) {a : ℝ} (ha : a ∈ Ω)
    (hsupp : dsupport T ⊆ {a}) :
    ∃ N : ℕ, ∀ φ : 𝓓(Ω, ℝ), (∀ i ≤ N, iteratedDeriv i (φ : ℝ → ℝ) a = 0) → T φ = 0 := by
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_iteratedFDeriv_eq_zero T ha hsupp
  refine ⟨N, fun φ hφ ↦ hN φ fun i hi ↦ ?_⟩
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hφ i hi, norm_zero]

end RealLineJetVanishing

/-! ### One-dimensional Dirac derivatives and vector-valued coefficients -/

section DeltaDeriv

variable {Ω : Opens ℝ}

/-- The `k`-th distributional derivative `(∂_1)^[k] δ_a` of the Dirac delta distribution at `a ∈ ℝ`
on an open subset `Ω ⊆ ℝ`. When `a ∉ Ω`, it vanishes identically. -/
noncomputable def deltaDeriv (a : ℝ) (k : ℕ) : 𝓓'(Ω, ℝ) :=
  (lineDerivOp (1 : ℝ))^[k] (delta a)

/-- Definitional unfolding of `Distribution.deltaDeriv` as an iterated directional derivative of
`delta a`. -/
theorem deltaDeriv_def (a : ℝ) (k : ℕ) :
    (deltaDeriv a k : 𝓓'(Ω, ℝ)) = (lineDerivOp (1 : ℝ))^[k] (delta a) :=
  rfl

/-- The zeroth Dirac derivative `deltaDeriv a 0` is the Dirac delta distribution `delta a`. -/
@[simp, grind =]
theorem deltaDeriv_zero (a : ℝ) : (deltaDeriv a 0 : 𝓓'(Ω, ℝ)) = delta a :=
  rfl

/-- Stepping the order of `deltaDeriv` applies one directional derivative along `1 : ℝ`. -/
theorem deltaDeriv_succ (a : ℝ) (k : ℕ) :
    (deltaDeriv a (k + 1) : 𝓓'(Ω, ℝ)) = ∂_{(1 : ℝ)} (deltaDeriv a k) :=
  Function.iterate_succ_apply' (lineDerivOp (1 : ℝ)) k (delta a)

/-- Differentiating `deltaDeriv a k` along `1 : ℝ` produces `deltaDeriv a (k + 1)`. -/
@[simp]
theorem lineDerivOp_one_deltaDeriv (a : ℝ) (k : ℕ) :
    ∂_{(1 : ℝ)} (deltaDeriv a k : 𝓓'(Ω, ℝ)) = deltaDeriv a (k + 1) :=
  (deltaDeriv_succ a k).symm

/-- Pairing of `deltaDeriv a k` with a test function `φ`:
`deltaDeriv a k φ = (-1)^k * iteratedDeriv k φ a`. -/
@[simp, grind =]
theorem deltaDeriv_apply (a : ℝ) (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    deltaDeriv a k φ = (-1 : ℝ) ^ k * iteratedDeriv k (φ : ℝ → ℝ) a := by
  rw [deltaDeriv_def, iterate_lineDerivOp_apply_apply, delta_apply,
    TestFunction.coe_iterate_lineDerivOp_one, ← iteratedDeriv_eq_iterate, smul_eq_mul]

/-- When `a ∉ Ω`, every Dirac derivative `deltaDeriv a k` on `Ω` is zero. -/
@[simp]
theorem deltaDeriv_eq_zero_of_notMem {a : ℝ} (ha : a ∉ Ω) (k : ℕ) :
    (deltaDeriv a k : 𝓓'(Ω, ℝ)) = 0 := by
  induction k with
  | zero => exact delta_eq_zero_of_notMem a ha
  | succ k ih => rw [deltaDeriv_succ, ih, lineDerivOp_zero]

/-- The distributional support of `deltaDeriv a k` is contained in `{a}`. -/
theorem dsupport_deltaDeriv_subset (a : ℝ) (k : ℕ) :
    dsupport (deltaDeriv a k : 𝓓'(Ω, ℝ)) ⊆ {a} := by
  induction k with
  | zero =>
    intro x hx
    rw [deltaDeriv_zero, mem_dsupport_iff] at hx
    exact hx {a} (isVanishingOn_delta a) isClosed_singleton
  | succ k ih =>
    rw [deltaDeriv_succ]
    exact (dsupport_lineDerivOp_subset (1 : ℝ)).trans ih

end DeltaDeriv

section DeltaDerivSMul

variable {Ω : Opens ℝ} {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- The `F`-valued `k`-th Dirac derivative distribution `δ_a^{(k)} ⊗ c` on `Ω ⊆ ℝ`, acting on
`φ ∈ 𝓓(Ω, ℝ)` by `φ ↦ ((-1)^k * φ^{(k)}(a)) • c`. -/
noncomputable def deltaDerivSMul (a : ℝ) (k : ℕ) (c : F) : 𝓓'(Ω, F) :=
  mapCLM (ContinuousLinearMap.toSpanSingleton ℝ c) (deltaDeriv a k)

/-- Definitional unfolding of `Distribution.deltaDerivSMul` as postcomposition of `deltaDeriv a k`
with scalar multiplication onto `c`. -/
theorem deltaDerivSMul_def (a : ℝ) (k : ℕ) (c : F) :
    (deltaDerivSMul a k c : 𝓓'(Ω, F)) =
      mapCLM (ContinuousLinearMap.toSpanSingleton ℝ c) (deltaDeriv a k) :=
  rfl

/-- Pairing of `deltaDerivSMul a k c` with a test function `φ`:
`deltaDerivSMul a k c φ = ((-1)^k * iteratedDeriv k φ a) • c`. -/
@[simp, grind =]
theorem deltaDerivSMul_apply (a : ℝ) (k : ℕ) (c : F) (φ : 𝓓(Ω, ℝ)) :
    deltaDerivSMul a k c φ = ((-1 : ℝ) ^ k * iteratedDeriv k (φ : ℝ → ℝ) a) • c := by
  rw [deltaDerivSMul_def, mapCLM_apply, ContinuousLinearMap.toSpanSingleton_apply,
    deltaDeriv_apply]

/-- Evaluating `deltaDerivSMul a k c` on `φ` scales `c` by `deltaDeriv a k φ`. -/
theorem deltaDerivSMul_apply_eq_deltaDeriv_smul (a : ℝ) (k : ℕ) (c : F) (φ : 𝓓(Ω, ℝ)) :
    deltaDerivSMul a k c φ = deltaDeriv a k φ • c := by
  rw [deltaDerivSMul_apply, deltaDeriv_apply]

/-- With zero coefficient vector, `deltaDerivSMul a k 0` is the zero distribution. -/
@[simp, grind =]
theorem deltaDerivSMul_zero (a : ℝ) (k : ℕ) :
    (deltaDerivSMul a k (0 : F) : 𝓓'(Ω, F)) = 0 := by
  ext φ
  simp

/-- `deltaDerivSMul a k` is additive in the coefficient vector. -/
theorem deltaDerivSMul_add (a : ℝ) (k : ℕ) (c d : F) :
    (deltaDerivSMul a k (c + d) : 𝓓'(Ω, F)) = deltaDerivSMul a k c + deltaDerivSMul a k d := by
  ext φ
  simp [smul_add]

/-- `deltaDerivSMul a k` commutes with negation of the coefficient vector. -/
theorem deltaDerivSMul_neg (a : ℝ) (k : ℕ) (c : F) :
    (deltaDerivSMul a k (-c) : 𝓓'(Ω, F)) = -deltaDerivSMul a k c := by
  ext φ
  simp

/-- `deltaDerivSMul a k` commutes with subtraction of coefficient vectors. -/
theorem deltaDerivSMul_sub (a : ℝ) (k : ℕ) (c d : F) :
    (deltaDerivSMul a k (c - d) : 𝓓'(Ω, F)) = deltaDerivSMul a k c - deltaDerivSMul a k d := by
  ext φ
  simp [smul_sub]

/-- `deltaDerivSMul a k` is `ℝ`-homogeneous in the coefficient vector. -/
theorem deltaDerivSMul_smul (a : ℝ) (k : ℕ) (r : ℝ) (c : F) :
    (deltaDerivSMul a k (r • c) : 𝓓'(Ω, F)) = r • deltaDerivSMul a k c := by
  ext φ
  simp [smul_smul, mul_comm r]

/-- With unit scalar coefficient `1 : ℝ`, `deltaDerivSMul a k 1` equals `deltaDeriv a k`. -/
@[simp]
theorem deltaDerivSMul_one (a : ℝ) (k : ℕ) :
    (deltaDerivSMul a k (1 : ℝ) : 𝓓'(Ω, ℝ)) = deltaDeriv a k := by
  ext φ
  simp

/-- When `a ∉ Ω`, `deltaDerivSMul a k c` vanishes identically on `Ω`. -/
@[simp]
theorem deltaDerivSMul_eq_zero_of_notMem {a : ℝ} (ha : a ∉ Ω) (k : ℕ) (c : F) :
    (deltaDerivSMul a k c : 𝓓'(Ω, F)) = 0 := by
  rw [deltaDerivSMul_def, deltaDeriv_eq_zero_of_notMem ha, map_zero]

/-- The distributional support of `deltaDerivSMul a k c` is contained in `{a}`. -/
theorem dsupport_deltaDerivSMul_subset (a : ℝ) (k : ℕ) (c : F) :
    dsupport (deltaDerivSMul a k c : 𝓓'(Ω, F)) ⊆ {a} := by
  intro x hx
  by_contra hxa
  have hxnot : x ∉ dsupport (deltaDeriv a k : 𝓓'(Ω, ℝ)) :=
    fun h ↦ hxa (dsupport_deltaDeriv_subset a k h)
  obtain ⟨s, hs_van, hs_open, hxs⟩ := (notMem_dsupport_iff x).mp hxnot
  exact (notMem_dsupport_iff x).mpr
    ⟨s, fun φ hφ ↦ by rw [deltaDerivSMul_def, mapCLM_apply, hs_van φ hφ, map_zero], hs_open, hxs⟩ <|
    hx

/-- Any finite sum of `deltaDerivSMul a k (c k)` terms has distributional support in `{a}`. -/
theorem dsupport_sum_deltaDerivSMul_subset {ι : Type*} (s : Finset ι) (a : ℝ)
    (k : ι → ℕ) (c : ι → F) :
    dsupport (∑ i ∈ s, deltaDerivSMul a (k i) (c i) : 𝓓'(Ω, F)) ⊆ {a} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro x hx
    rw [mem_dsupport_iff] at hx
    exact hx {a} (fun _ _ ↦ rfl) isClosed_singleton
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    have hcoe : ⇑(deltaDerivSMul a (k i) (c i) +
        ∑ j ∈ t, deltaDerivSMul a (k j) (c j) : 𝓓'(Ω, F)) =
        ⇑(deltaDerivSMul a (k i) (c i) : 𝓓'(Ω, F)) +
        ⇑(∑ j ∈ t, deltaDerivSMul a (k j) (c j) : 𝓓'(Ω, F)) := rfl
    rw [hcoe]
    exact (dsupport_add_subset _ _).trans
      (union_subset (dsupport_deltaDerivSMul_subset a (k i) (c i)) ih)

end DeltaDerivSMul

end Distribution

/-! ### Normalized Taylor basis functions and jet remainder -/

namespace TestFunction

section TaylorJet

variable {Ω : Opens ℝ}

/-- Given `a ∈ ℝ` and a cutoff test function `χ ∈ 𝓓(Ω, ℝ)`, the `k`-th normalized Taylor basis test
function is `x ↦ (x - a) ^ k * (k!)⁻¹ * χ x`. -/
noncomputable def taylorBasis (a : ℝ) (χ : 𝓓(Ω, ℝ)) (k : ℕ) : 𝓓(Ω, ℝ) :=
  smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ k * (k.factorial : ℝ)⁻¹) χ

/-- Definitional unfolding of `TestFunction.taylorBasis`. -/
theorem taylorBasis_def (a : ℝ) (χ : 𝓓(Ω, ℝ)) (k : ℕ) :
    taylorBasis a χ k = smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ k * (k.factorial : ℝ)⁻¹) χ :=
  rfl

/-- Pointwise evaluation of `TestFunction.taylorBasis a χ k`:
`taylorBasis a χ k x = (x - a) ^ k * (k!)⁻¹ * χ x`. -/
@[simp, grind =]
theorem taylorBasis_apply (a : ℝ) (χ : 𝓓(Ω, ℝ)) (k : ℕ) (x : ℝ) :
    taylorBasis a χ k x = (x - a) ^ k * (k.factorial : ℝ)⁻¹ * χ x := by
  have hg : ContDiff ℝ ∞ (fun y : ℝ ↦ (y - a) ^ k * (k.factorial : ℝ)⁻¹) :=
    ((contDiff_id.sub contDiff_const).pow k).mul contDiff_const
  rw [taylorBasis_def]
  simp [smulLeftCLM_apply hg]

/-- The degree-zero Taylor basis test function associated to `χ` is `χ` itself. -/
@[simp]
theorem taylorBasis_zero (a : ℝ) (χ : 𝓓(Ω, ℝ)) : taylorBasis a χ 0 = χ := by
  ext x
  simp

/-- The topological support of `taylorBasis a χ k` is contained in that of `χ`. -/
theorem tsupport_taylorBasis_subset (a : ℝ) (χ : 𝓓(Ω, ℝ)) (k : ℕ) :
    tsupport (taylorBasis a χ k : ℝ → ℝ) ⊆ tsupport (χ : ℝ → ℝ) :=
  (tsupport_smulLeftCLM_subset _ χ).trans inter_subset_right

/-- The order-`N` Taylor jet remainder of `φ ∈ 𝓓(Ω, ℝ)` at `a` relative to a cutoff `χ ∈ 𝓓(Ω, ℝ)`:
`φ - ∑ k ∈ Finset.range (N + 1), φ^{(k)}(a) • taylorBasis a χ k`. -/
noncomputable def taylorJetRemainder (a : ℝ) (χ : 𝓓(Ω, ℝ)) (N : ℕ) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  φ - ∑ k ∈ Finset.range (N + 1), iteratedDeriv k (φ : ℝ → ℝ) a • taylorBasis a χ k

/-- Definitional unfolding of `TestFunction.taylorJetRemainder`. -/
theorem taylorJetRemainder_def (a : ℝ) (χ : 𝓓(Ω, ℝ)) (N : ℕ) (φ : 𝓓(Ω, ℝ)) :
    taylorJetRemainder a χ N φ =
      φ - ∑ k ∈ Finset.range (N + 1), iteratedDeriv k (φ : ℝ → ℝ) a • taylorBasis a χ k :=
  rfl

/-- Pointwise evaluation of `TestFunction.taylorJetRemainder a χ N φ`. -/
@[simp, grind =]
theorem taylorJetRemainder_apply (a : ℝ) (χ : 𝓓(Ω, ℝ)) (N : ℕ) (φ : 𝓓(Ω, ℝ)) (x : ℝ) :
    taylorJetRemainder a χ N φ x =
      φ x - ∑ k ∈ Finset.range (N + 1), iteratedDeriv k (φ : ℝ → ℝ) a * taylorBasis a χ k x := by
  simp [taylorJetRemainder_def, sum_apply]

/-- Biorthogonality of the derivatives of `taylorBasis a χ k` at `a` when `χ = 1` on a neighborhood
of `a`: `iteratedDeriv j (taylorBasis a χ k) a = if j = k then 1 else 0`. -/
theorem iteratedDeriv_taylorBasis_eq {a : ℝ} {χ : 𝓓(Ω, ℝ)} (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1)
    (j k : ℕ) :
    iteratedDeriv j (taylorBasis a χ k : ℝ → ℝ) a = if j = k then 1 else 0 := by
  have heq : (taylorBasis a χ k : ℝ → ℝ) =ᶠ[𝓝 a]
      fun x : ℝ ↦ (x - a) ^ k * (k.factorial : ℝ)⁻¹ := by
    filter_upwards [hχ] with x hx
    have hx1 : χ x = 1 := hx
    rw [taylorBasis_apply, hx1, mul_one]
  rw [heq.iteratedDeriv_eq j, iteratedDeriv_mul_const_field]
  have hshift := congrFun (iteratedDeriv_comp_sub_const j (fun y : ℝ ↦ y ^ k) a) a
  rw [hshift, sub_self, iteratedDeriv_fun_pow_zero]
  split_ifs
  · exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  · simp

end TaylorJet

end TestFunction

/-! ### Taylor duality, remainder jet vanishing, and linear independence -/

namespace Distribution

private theorem exists_testFunction_eventuallyEq_one {Ω : Opens ℝ} {a : ℝ} (ha : a ∈ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1 := by
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    (isCompact_singleton (x := a)) (singleton_subset_iff.mpr ha)
  exact ⟨χ, (nhdsSet_singleton (x := a) ▸ hχ).mono fun _ hx ↦ hx⟩

section Duality

variable {Ω : Opens ℝ}

/-- Biorthogonality pairing between `deltaDeriv a j` and `TestFunction.taylorBasis a χ k` when
`χ = 1` near `a`: `deltaDeriv a j (taylorBasis a χ k) = if j = k then (-1)^j else 0`. -/
theorem deltaDeriv_taylorBasis_eq {a : ℝ} {χ : 𝓓(Ω, ℝ)} (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1)
    (j k : ℕ) :
    deltaDeriv a j (TestFunction.taylorBasis a χ k) = if j = k then (-1 : ℝ) ^ j else 0 := by
  rw [deltaDeriv_apply, TestFunction.iteratedDeriv_taylorBasis_eq hχ]
  split_ifs <;> simp

/-- For `a ∈ Ω` and every `k ∈ ℕ`, the distributional support of `deltaDeriv a k` is `{a}`. -/
theorem dsupport_deltaDeriv_eq {a : ℝ} (ha : a ∈ Ω) (k : ℕ) :
    dsupport (deltaDeriv a k : 𝓓'(Ω, ℝ)) = {a} := by
  refine Subset.antisymm (dsupport_deltaDeriv_subset a k) ?_
  rw [singleton_subset_iff, mem_dsupport_iff_forall_exists_ne]
  intro s has hs
  obtain ⟨χ, -, hχ1, hχs⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (isCompact_singleton (x := a)) (hs.mem_nhdsSet.mpr (singleton_subset_iff.mpr has))
    (singleton_subset_iff.mpr ha)
  have hχ' : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1 :=
    (nhdsSet_singleton (x := a) ▸ hχ1).mono fun x hx ↦ hx
  refine ⟨TestFunction.taylorBasis a χ k,
    (TestFunction.tsupport_taylorBasis_subset a χ k).trans hχs, ?_⟩
  rw [deltaDeriv_taylorBasis_eq hχ', ite_eq_left rfl]
  exact pow_ne_zero k (by norm_num)

end Duality

end Distribution

namespace TestFunction

section RemainderVanishing

variable {Ω : Opens ℝ}

/-- When `χ = 1` near `a`, all iterated derivatives of `taylorJetRemainder a χ N φ` of order
`j ≤ N` vanish at `a`. -/
theorem iteratedDeriv_taylorJetRemainder_eq_zero {a : ℝ} {χ : 𝓓(Ω, ℝ)}
    (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1) {N : ℕ} (φ : 𝓓(Ω, ℝ)) {j : ℕ} (hj : j ≤ N) :
    iteratedDeriv j (taylorJetRemainder a χ N φ : ℝ → ℝ) a = 0 := by
  have heval : Distribution.deltaDeriv a j (taylorJetRemainder a χ N φ) = 0 := by
    rw [taylorJetRemainder_def, map_sub, map_sum]
    have hsum : (∑ k ∈ Finset.range (N + 1),
        (Distribution.deltaDeriv a j) (iteratedDeriv k (φ : ℝ → ℝ) a • taylorBasis a χ k)) =
        (-1 : ℝ) ^ j * iteratedDeriv j (φ : ℝ → ℝ) a := by
      calc _ = ∑ k ∈ Finset.range (N + 1),
            iteratedDeriv k (φ : ℝ → ℝ) a *
              (if j = k then (-1 : ℝ) ^ j else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_smul, smul_eq_mul, Distribution.deltaDeriv_taylorBasis_eq hχ]
        _ = iteratedDeriv j (φ : ℝ → ℝ) a * (-1 : ℝ) ^ j := by
            simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hj)]
        _ = (-1 : ℝ) ^ j * iteratedDeriv j (φ : ℝ → ℝ) a := mul_comm _ _
    rw [hsum, Distribution.deltaDeriv_apply, sub_self]
  rw [Distribution.deltaDeriv_apply, mul_eq_zero] at heval
  exact heval.resolve_left (pow_ne_zero j (by norm_num))

/-- When `χ = 1` near `a`, all iterated Fréchet derivatives of `taylorJetRemainder a χ N φ` of
order `j ≤ N` vanish at `a`. -/
theorem iteratedFDeriv_taylorJetRemainder_eq_zero {a : ℝ} {χ : 𝓓(Ω, ℝ)}
    (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1) {N : ℕ} (φ : 𝓓(Ω, ℝ)) {j : ℕ} (hj : j ≤ N) :
    iteratedFDeriv ℝ j (taylorJetRemainder a χ N φ : ℝ → ℝ) a = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_taylorJetRemainder_eq_zero hχ φ hj, norm_zero]

end RemainderVanishing

end TestFunction

namespace Distribution

section LinearIndependence

variable {Ω : Opens ℝ} {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- Evaluation of `deltaDerivSMul a j c` on `TestFunction.taylorBasis a χ k` when `χ = 1` near
`a`. -/
theorem deltaDerivSMul_taylorBasis_eq {a : ℝ} {χ : 𝓓(Ω, ℝ)} (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1)
    (j k : ℕ) (c : F) :
    deltaDerivSMul a j c (TestFunction.taylorBasis a χ k) =
      if j = k then (-1 : ℝ) ^ j • c else 0 := by
  rw [deltaDerivSMul_apply_eq_deltaDeriv_smul, deltaDeriv_taylorBasis_eq hχ]
  split_ifs <;> simp

/-- For `a ∈ Ω` and `c ≠ 0`, the distributional support of `deltaDerivSMul a k c` is `{a}`. -/
theorem dsupport_deltaDerivSMul_eq {a : ℝ} (ha : a ∈ Ω) (k : ℕ) {c : F} (hc : c ≠ 0) :
    dsupport (deltaDerivSMul a k c : 𝓓'(Ω, F)) = {a} := by
  refine Subset.antisymm (dsupport_deltaDerivSMul_subset a k c) ?_
  rw [singleton_subset_iff, mem_dsupport_iff_forall_exists_ne]
  intro s has hs
  obtain ⟨χ, -, hχ1, hχs⟩ := TestFunction.exists_cutoff_tsupport_subset (n := ⊤)
    (isCompact_singleton (x := a)) (hs.mem_nhdsSet.mpr (singleton_subset_iff.mpr has))
    (singleton_subset_iff.mpr ha)
  have hχ' : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1 :=
    (nhdsSet_singleton (x := a) ▸ hχ1).mono fun x hx ↦ hx
  refine ⟨TestFunction.taylorBasis a χ k,
    (TestFunction.tsupport_taylorBasis_subset a χ k).trans hχs, ?_⟩
  rw [deltaDerivSMul_taylorBasis_eq hχ', ite_eq_left rfl]
  intro hzero
  have h1 : ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) • c = 0 := by
    rw [mul_smul, hzero, smul_zero]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsign, one_smul] at h1
  exact hc h1

/-- If `T = ∑ k ∈ Finset.range (N + 1), deltaDerivSMul a k (c k)` and `χ ∈ 𝓓(Ω, ℝ)` equals `1`
near `a`, then for every `k ≤ N` the `k`-th coefficient is uniquely recovered by
`c k = (-1)^k • T (taylorBasis a χ k)`. -/
theorem coeff_eq_of_eq_sum_deltaDerivSMul {a : ℝ} {χ : 𝓓(Ω, ℝ)}
    (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1) {N : ℕ} {c : ℕ → F} {T : 𝓓'(Ω, F)}
    (hT : T = ∑ k ∈ Finset.range (N + 1), deltaDerivSMul a k (c k)) {k : ℕ} (hk : k ≤ N) :
    c k = (-1 : ℝ) ^ k • T (TestFunction.taylorBasis a χ k) := by
  have heval : T (TestFunction.taylorBasis a χ k) = (-1 : ℝ) ^ k • c k := by
    rw [hT]
    calc (∑ j ∈ Finset.range (N + 1), deltaDerivSMul a j (c j))
            (TestFunction.taylorBasis a χ k)
        = ∑ j ∈ Finset.range (N + 1),
            deltaDerivSMul a j (c j) (TestFunction.taylorBasis a χ k) := by
          simp
      _ = ∑ j ∈ Finset.range (N + 1), (if j = k then (-1 : ℝ) ^ j • c j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [deltaDerivSMul_taylorBasis_eq hχ]
      _ = (-1 : ℝ) ^ k • c k := by
          simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  rw [heval, smul_smul, ← mul_pow]
  norm_num

/-- If `T = ∑ j ∈ Finset.range (N + 1), deltaDerivSMul a j (c j)` and `χ ∈ 𝓓(Ω, ℝ)` equals `1`
near `a`, then `T (taylorBasis a χ k) = 0` for all `k > N`. -/
theorem apply_taylorBasis_eq_zero_of_eq_sum_deltaDerivSMul {a : ℝ} {χ : 𝓓(Ω, ℝ)}
    (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1) {N : ℕ} {c : ℕ → F} {T : 𝓓'(Ω, F)}
    (hT : T = ∑ j ∈ Finset.range (N + 1), deltaDerivSMul a j (c j)) {k : ℕ} (hk : N < k) :
    T (TestFunction.taylorBasis a χ k) = 0 := by
  rw [hT]
  calc (∑ j ∈ Finset.range (N + 1), deltaDerivSMul a j (c j))
          (TestFunction.taylorBasis a χ k)
      = ∑ j ∈ Finset.range (N + 1),
          deltaDerivSMul a j (c j) (TestFunction.taylorBasis a χ k) := by
        simp
    _ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjk : j ≠ k := by
          have hjN : j < N + 1 := Finset.mem_range.mp hj
          omega
        rw [deltaDerivSMul_taylorBasis_eq hχ, ite_eq_right hjk]

/-- If `a ∈ Ω` and `∑ k ∈ Finset.range (N + 1), deltaDerivSMul a k (c k) = 0` in `𝓓'(Ω, F)`, then
`c k = 0` for all `k ≤ N`. -/
theorem eq_zero_of_sum_deltaDerivSMul_eq_zero {a : ℝ} (ha : a ∈ Ω) {N : ℕ} {c : ℕ → F}
    (hsum : ∑ k ∈ Finset.range (N + 1), (deltaDerivSMul a k (c k) : 𝓓'(Ω, F)) = 0)
    {k : ℕ} (hk : k ≤ N) : c k = 0 := by
  obtain ⟨χ, hχ'⟩ := exists_testFunction_eventuallyEq_one ha
  have hc := coeff_eq_of_eq_sum_deltaDerivSMul hχ' hsum.symm hk
  simpa using hc

/-- When `a ∈ Ω`, the Dirac derivative family `k ↦ deltaDeriv a k` is `ℝ`-linearly independent in
`𝓓'(Ω, ℝ)`. -/
theorem linearIndependent_deltaDeriv {a : ℝ} (ha : a ∈ Ω) :
    LinearIndependent ℝ (fun k : ℕ ↦ (deltaDeriv a k : 𝓓'(Ω, ℝ))) := by
  obtain ⟨χ, hχ'⟩ := exists_testFunction_eventuallyEq_one ha
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have heval : (∑ k ∈ s, g k • (deltaDeriv a k : 𝓓'(Ω, ℝ))) (TestFunction.taylorBasis a χ i) =
      0 := by
    rw [hsum]
    rfl
  have hcalc : (∑ k ∈ s, g k • (deltaDeriv a k : 𝓓'(Ω, ℝ))) (TestFunction.taylorBasis a χ i) =
      g i * (-1 : ℝ) ^ i := by
    calc _ = ∑ k ∈ s, g k * deltaDeriv a k (TestFunction.taylorBasis a χ i) := by
          simp
      _ = ∑ k ∈ s, g k * (if k = i then (-1 : ℝ) ^ k else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [deltaDeriv_taylorBasis_eq hχ']
      _ = g i * (-1 : ℝ) ^ i := by simp [hi]
  rw [hcalc, mul_eq_zero] at heval
  exact heval.resolve_right (pow_ne_zero i (by norm_num))

end LinearIndependence

/-! ### Schwartz structure theorem for point-supported distributions -/

section StructureTheorem

variable {Ω : Opens ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Explicit Taylor jet expansion of a point-supported distribution.** Given any `T ∈ 𝓓'(Ω, F)`
with `dsupport T ⊆ {a}` and any cutoff test function `χ ∈ 𝓓(Ω, ℝ)` equal to `1` near `a`, there
exists an order `N : ℕ` such that `T (taylorBasis a χ k) = 0` for all `k > N`, and for every
`M ≥ N`:
`T = ∑ k ∈ Finset.range (M + 1), deltaDerivSMul a k ((-1)^k • T (taylorBasis a χ k))`. -/
theorem exists_eq_sum_deltaDerivSMul_of_dsupport_subset_singleton {a : ℝ} {χ : 𝓓(Ω, ℝ)}
    (hχ : (χ : ℝ → ℝ) =ᶠ[𝓝 a] 1) {T : 𝓓'(Ω, F)} (hsupp : dsupport T ⊆ {a}) :
    ∃ N : ℕ,
      (∀ M ≥ N, T = ∑ k ∈ Finset.range (M + 1),
        deltaDerivSMul a k ((-1 : ℝ) ^ k • T (TestFunction.taylorBasis a χ k))) ∧
      ∀ k > N, T (TestFunction.taylorBasis a χ k) = 0 := by
  have ha : a ∈ Ω := by
    have hχa : χ a = 1 := hχ.eq_of_nhds
    exact χ.tsupport_subset (subset_tsupport (χ : ℝ → ℝ) (by simp [hχa]))
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_iteratedDeriv_eq_zero T ha hsupp
  have hvanish : ∀ k > N, T (TestFunction.taylorBasis a χ k) = 0 := by
    intro k hk
    refine hN (TestFunction.taylorBasis a χ k) fun i hi ↦ ?_
    have hik : i ≠ k := by omega
    rw [TestFunction.iteratedDeriv_taylorBasis_eq hχ, ite_eq_right hik]
  have hbase : T = ∑ k ∈ Finset.range (N + 1),
      deltaDerivSMul a k ((-1 : ℝ) ^ k • T (TestFunction.taylorBasis a χ k)) := by
    ext φ
    have hrem : T (TestFunction.taylorJetRemainder a χ N φ) = 0 :=
      hN (TestFunction.taylorJetRemainder a χ N φ) fun i hi ↦
        TestFunction.iteratedDeriv_taylorJetRemainder_eq_zero hχ φ hi
    rw [TestFunction.taylorJetRemainder_def, map_sub, sub_eq_zero, map_sum] at hrem
    rw [hrem]
    calc ∑ k ∈ Finset.range (N + 1),
            T (iteratedDeriv k (φ : ℝ → ℝ) a • TestFunction.taylorBasis a χ k)
        = ∑ k ∈ Finset.range (N + 1),
            deltaDerivSMul a k ((-1 : ℝ) ^ k • T (TestFunction.taylorBasis a χ k)) φ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsign : ((-1 : ℝ) ^ k * iteratedDeriv k (φ : ℝ → ℝ) a) * (-1 : ℝ) ^ k =
              iteratedDeriv k (φ : ℝ → ℝ) a := by
            calc ((-1 : ℝ) ^ k * iteratedDeriv k (φ : ℝ → ℝ) a) * (-1 : ℝ) ^ k
                = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * iteratedDeriv k (φ : ℝ → ℝ) a := by ring
              _ = 1 * iteratedDeriv k (φ : ℝ → ℝ) a := by
                  rw [← mul_pow]
                  norm_num
              _ = iteratedDeriv k (φ : ℝ → ℝ) a := one_mul _
          rw [map_smul, deltaDerivSMul_apply, smul_smul, hsign]
      _ = (∑ k ∈ Finset.range (N + 1),
            deltaDerivSMul a k ((-1 : ℝ) ^ k • T (TestFunction.taylorBasis a χ k))) φ := by
          simp
  refine ⟨N, fun M hMN ↦ ?_, hvanish⟩
  induction M, hMN using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ← ih, hvanish (m + 1) (by omega), smul_zero, deltaDerivSMul_zero,
      add_zero]

/-- **Schwartz structure theorem for distributions supported at a single point.** For any open
subset `Ω ⊆ ℝ`, real normed vector space `F`, point `a ∈ ℝ`, and distribution `T ∈ 𝓓'(Ω, F)`, the
distributional support of `T` is contained in `{a}` if and only if `T` is a finite linear
combination of vector-valued Dirac derivatives `deltaDerivSMul a k (c k)` at `a`. -/
theorem dsupport_subset_singleton_iff {a : ℝ} {T : 𝓓'(Ω, F)} :
    dsupport T ⊆ {a} ↔
      ∃ (N : ℕ) (c : ℕ → F), T = ∑ k ∈ Finset.range (N + 1), deltaDerivSMul a k (c k) := by
  constructor
  · intro hsupp
    by_cases ha : a ∈ Ω
    · obtain ⟨χ, hχ'⟩ := exists_testFunction_eventuallyEq_one ha
      obtain ⟨N, hM, -⟩ := exists_eq_sum_deltaDerivSMul_of_dsupport_subset_singleton hχ' hsupp
      exact ⟨N, fun k ↦ (-1 : ℝ) ^ k • T (TestFunction.taylorBasis a χ k), hM N le_rfl⟩
    · refine ⟨0, fun _ ↦ 0, ?_⟩
      rw [eq_zero_of_dsupport_subset_singleton_of_notMem T hsupp ha]
      simp
  · rintro ⟨N, c, rfl⟩
    exact dsupport_sum_deltaDerivSMul_subset (Finset.range (N + 1)) a id c

/-- Characterization of exact singleton support `dsupport T = {a}` for `T ∈ 𝓓'(Ω, F)`. -/
theorem dsupport_eq_singleton_iff {a : ℝ} {T : 𝓓'(Ω, F)} :
    dsupport T = {a} ↔
      T ≠ 0 ∧ ∃ (N : ℕ) (c : ℕ → F), T = ∑ k ∈ Finset.range (N + 1), deltaDerivSMul a k (c k) := by
  constructor
  · intro h
    refine ⟨?_, dsupport_subset_singleton_iff.mp h.le⟩
    rintro rfl
    have hempty : dsupport (0 : 𝓓'(Ω, F)) = ∅ := (dsupport_eq_empty_iff 0).mpr rfl
    rw [hempty] at h
    exact (singleton_nonempty a).ne_empty h.symm
  · rintro ⟨hT0, hexp⟩
    have hsub : dsupport T ⊆ {a} := dsupport_subset_singleton_iff.mpr hexp
    refine hsub.antisymm ?_
    by_contra hnot
    rw [singleton_subset_iff] at hnot
    have hempty : dsupport T = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain rfl : x = a := mem_singleton_iff.mp (hsub hx)
      exact hnot hx
    have hzero : ⇑T = 0 := (dsupport_eq_empty_iff T).mp hempty
    exact hT0 (DFunLike.ext' hzero)

end StructureTheorem

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: `deltaDeriv 0 1` on `⊤ : Opens ℝ` has distributional support `{0}`, is
nonzero, and does not vanish on all test functions vanishing at `0` (witnessing genuine positive
order). -/
theorem exists_dsupport_eq_singleton_and_apply_ne_zero :
    ∃ T : 𝓓'((⊤ : Opens ℝ), ℝ),
      dsupport T = {(0 : ℝ)} ∧ T ≠ 0 ∧ ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ), φ 0 = 0 ∧ T φ ≠ 0 := by
  refine ⟨deltaDeriv 0 1, dsupport_deltaDeriv_eq trivial 1, ?_, ?_⟩
  · intro h0
    have hsupp := dsupport_deltaDeriv_eq (Ω := (⊤ : Opens ℝ)) (a := 0) trivial 1
    rw [h0, (dsupport_eq_empty_iff (0 : 𝓓'((⊤ : Opens ℝ), ℝ))).mpr rfl] at hsupp
    exact (singleton_nonempty (0 : ℝ)).ne_empty hsupp.symm
  · obtain ⟨χ, hχ'⟩ := exists_testFunction_eventuallyEq_one (Ω := (⊤ : Opens ℝ)) (a := 0) trivial
    refine ⟨TestFunction.taylorBasis 0 χ 1, by simp, ?_⟩
    rw [deltaDeriv_taylorBasis_eq hχ', ite_eq_left rfl]
    norm_num

/-- Non-tautology witness: `delta 1` on `⊤ : Opens ℝ` is a distribution whose support is not
contained in `{0}`. -/
theorem exists_not_dsupport_subset_singleton :
    ∃ T : 𝓓'((⊤ : Opens ℝ), ℝ), ¬ dsupport T ⊆ {(0 : ℝ)} := by
  refine ⟨delta 1, ?_⟩
  rw [dsupport_delta (1 : ℝ) trivial, singleton_subset_iff, mem_singleton_iff]
  exact one_ne_zero

end Witnesses

end Distribution
