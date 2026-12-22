module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.RingTheory.Algebraic.Integral

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import PaperLib.NumberTheory.Transcendental.Baker
import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Niven
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

/-!
# Derivative of Dirichlet L-Functions at Zero and Algebraic Linear Independence of Log-Sines

This module evaluates the first derivative at $s = 0$ of congruence and Dirichlet $L$-functions,
establishes exact non-vanishing criteria for $L'(0, \chi)$ when $\chi$ is an even Dirichlet
character, and deduces linear independence over $\overline{\mathbb{Q}}$ of $\pi$, $\log 2$, and
the cyclotomic log-sines $\log(2\sin(\pi a / p^n))$.

## Main declarations

- `Complex.hasDerivAt_gammaℝ_inv_zero`: `HasDerivAt (fun s ↦ (Gammaℝ s)⁻¹) (1 / 2) 0`.
- `ZMod.hasDerivAt_LFunction_zero`, `ZMod.deriv_LFunction_zero`,
  `ZMod.deriv_LFunction_zero_of_even`, `ZMod.deriv_LFunction_zero_of_even_apply_zero_eq_zero`,
  `ZMod.deriv_LFunction_zero_of_even_dirichletType`: derivative of `ZMod.LFunction Φ` at $s = 0$
  in general and for even functions.
- `DirichletCharacter.hasDerivAt_LFunction_zero`, `DirichletCharacter.deriv_LFunction_zero_of_even`,
  `DirichletCharacter.deriv_LFunction_zero_eq_completed_div_two`,
  `DirichletCharacter.deriv_LFunction_zero_ne_zero_of_even_isPrimitive`,
  `DirichletCharacter.deriv_LFunction_zero_changeLevel`,
  `DirichletCharacter.deriv_LFunction_zero_trivChar`,
  `DirichletCharacter.deriv_LFunction_zero_trivChar_prime_pow`,
  `DirichletCharacter.deriv_LFunction_zero_trivChar_of_two_le_primeFactors`,
  `DirichletCharacter.deriv_LFunction_zero_ne_zero_iff_of_even`: derivative of Dirichlet
  $L$-functions at $s = 0$, primitive non-vanishing, level-change factor, trivial character
  evaluation, and complete non-vanishing equivalence for even characters.
- `Real.linearIndependent_rat_log_two_mul_sin_prime_pow`,
  `Real.linearIndependent_algebraic_log_two_mul_sin_prime_pow`,
  `Real.linearIndependent_algebraic_pi_log_two_mul_sin_prime_pow`,
  `Real.linearIndependent_rat_log_two_log_two_mul_sin_odd_prime_pow`,
  `Real.linearIndependent_algebraic_pi_log_two_log_two_mul_sin_odd_prime_pow`: $\mathbb{Q}$- and
  $\overline{\mathbb{Q}}$-linear independence of cyclotomic log-sines, $\log 2$, and $\pi$.

## References

* Tapas Chatterjee, Sonika Dhillon, *Special values of derivatives of certain $L$-functions*,
  arXiv:2408.13737 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

/-! ### 1. Derivative of `(Complex.Gammaℝ)⁻¹` at Zero -/

namespace Complex

/-- The reciprocal of Deligne's real Gamma factor `s ↦ (Complex.Gammaℝ s)⁻¹` has complex
derivative `1 / 2` at `s = 0`. -/
theorem hasDerivAt_gammaℝ_inv_zero :
    HasDerivAt (fun s ↦ (Gammaℝ s)⁻¹) (1 / 2 : ℂ) 0 := by
  have hγ0 : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  have hinv : Filter.Tendsto (fun s ↦ (s * Gammaℝ s)⁻¹) (𝓝[≠] 0) (𝓝 (2⁻¹ : ℂ)) :=
    Gammaℝ_residue_zero.inv₀ two_ne_zero
  rw [hasDerivAt_iff_tendsto_slope, one_div]
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [slope_def_field, hγ0, inv_zero, sub_zero, mul_inv_rev, div_eq_mul_inv]

end Complex

/-! ### 2. Derivative of `ZMod.LFunction` at Zero -/

namespace ZMod

private lemma sum_zmod_eq_sum_Icc {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (g : ZMod N → M) :
    ∑ j : ZMod N, g j = ∑ a ∈ Finset.Icc 1 N, g (a : ZMod N) := by
  have hN : 0 < N := NeZero.pos N
  symm
  refine Finset.sum_bij (fun a _ ↦ (a : ZMod N)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb heq
    simp only [Finset.mem_Icc] at ha hb
    have hmod : a % N = b % N := by
      simpa [← ZMod.natCast_eq_natCast_iff'] using heq
    rcases eq_or_lt_of_le ha.2 with rfl | ha_lt <;>
      rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hmod; omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hmod; omega
    · rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  · intro j _
    by_cases hj : j = 0
    · refine ⟨N, Finset.mem_Icc.mpr ⟨hN, le_rfl⟩, ?_⟩
      simp [hj]
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj <| by
        rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero]
      exact ⟨j.val, Finset.mem_Icc.mpr ⟨hj_pos, (ZMod.val_lt j).le⟩, ZMod.natCast_zmod_val j⟩
  · intro _ _; rfl

private lemma mem_Ioc_div_of_mem_Icc {N a : ℕ} (hN : 0 < N) (ha : a ∈ Finset.Icc 1 N) :
    (a : ℝ) / N ∈ Set.Ioc (0 : ℝ) 1 := by
  simp only [Finset.mem_Icc] at ha
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ⟨div_pos (Nat.cast_pos.mpr ha.1) hN_pos, (div_le_one hN_pos).mpr (Nat.cast_le.mpr ha.2)⟩

private lemma hasDerivAt_LFunction_zero_aux {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    HasDerivAt (LFunction Φ)
      (-Real.log N * ∑ a ∈ Finset.Icc 1 N, Φ a * (1 / 2 - (a : ℂ) / N) +
        ∑ a ∈ Finset.Icc 1 N,
          Φ a * deriv (HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N))) 0)
      0 := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hfun : LFunction Φ = fun s : ℂ ↦
      (N : ℂ) ^ (-s) *
        ∑ a ∈ Finset.Icc 1 N, Φ a * HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N)) s := by
    ext s; simp only [LFunction, sum_zmod_eq_sum_Icc]
  rw [hfun]
  have hpow : HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s)) (-(Real.log N : ℂ)) 0 := by
    have hd := (hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl hN_ne)
    refine hd.congr_deriv ?_
    have hlog : Complex.log (N : ℂ) = (Real.log N : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg N)]
    change (N : ℂ) ^ (-(0 : ℂ)) * Complex.log (N : ℂ) * (-1) = -(Real.log N : ℂ)
    rw [neg_zero, Complex.cpow_zero, one_mul, hlog, mul_neg, mul_one]
  have hsum_val :
      ∑ a ∈ Finset.Icc 1 N, Φ a * HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N)) 0 =
        ∑ a ∈ Finset.Icc 1 N, Φ a * (1 / 2 - (a : ℂ) / N) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [ZMod.toAddCircle_natCast,
      HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioc (mem_Ioc_div_of_mem_Icc hN_pos ha)]
    push_cast; rfl
  have hsum_deriv : HasDerivAt
      (fun s : ℂ ↦
        ∑ a ∈ Finset.Icc 1 N, Φ a * HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N)) s)
      (∑ a ∈ Finset.Icc 1 N,
        Φ a * deriv (HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N))) 0) 0 := by
    refine HasDerivAt.fun_sum fun a ha ↦ ?_
    have hd := HurwitzZeta.hasDerivAt_hurwitzZeta_zero_of_mem_Ioc
      (mem_Ioc_div_of_mem_Icc hN_pos ha)
    rw [← ZMod.toAddCircle_natCast] at hd
    rw [hd.deriv]
    exact hd.const_mul (Φ a)
  have hmul := hpow.mul hsum_deriv
  refine hmul.congr_deriv ?_
  rw [hsum_val]
  simp

/-- Complex differentiability and derivative evaluation of `ZMod.LFunction Φ` at `s = 0` for
any `Φ : ZMod N → ℂ`. -/
theorem hasDerivAt_LFunction_zero {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    HasDerivAt (LFunction Φ)
      (-Real.log N * ∑ a ∈ Finset.Icc 1 N, Φ a * (1 / 2 - (a : ℂ) / N) +
        ∑ a ∈ Finset.Icc 1 N,
          Φ a * (((Real.log (Real.Gamma ((a : ℝ) / N)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)))
      0 := by
  have hN_pos : 0 < N := NeZero.pos N
  refine (hasDerivAt_LFunction_zero_aux Φ).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [ZMod.toAddCircle_natCast,
    HurwitzZeta.deriv_hurwitzZeta_zero_of_mem_Ioc (mem_Ioc_div_of_mem_Icc hN_pos ha)]

/-- Explicit formula for the derivative of `ZMod.LFunction Φ` at `s = 0`. -/
theorem deriv_LFunction_zero {N : ℕ} [NeZero N] (Φ : ZMod N → ℂ) :
    deriv (LFunction Φ) 0 =
      -Real.log N * ∑ a ∈ Finset.Icc 1 N, Φ a * (1 / 2 - (a : ℂ) / N) +
        ∑ a ∈ Finset.Icc 1 N,
          Φ a * (((Real.log (Real.Gamma ((a : ℝ) / N)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) :=
  (hasDerivAt_LFunction_zero Φ).deriv

private lemma sum_Ico_one_eq_half {N : ℕ} (hN : 2 ≤ N) (g : ℕ → ℂ) :
    ∑ a ∈ Finset.Ico 1 N, g a =
      (∑ a ∈ Finset.Ico 1 ((N + 1) / 2), (g a + g (N - a))) +
        if Even N then g (N / 2) else 0 := by
  classical
  let L : Finset ℕ := Finset.Ico 1 ((N + 1) / 2)
  have hdisj : Disjoint L (L.image (fun a ↦ N - a)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
    simp only [L, Finset.mem_Ico] at hx1 ha
    omega
  have hinj : Set.InjOn (fun a ↦ N - a) (L : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    simp only [L, Finset.coe_Ico, Set.mem_Ico] at ha₁ ha₂
    dsimp only at heq
    omega
  have hpair : ∑ a ∈ L, (g a + g (N - a)) =
      ∑ a ∈ L ∪ L.image (fun a ↦ N - a), g a := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hinj ha₁ ha₂ h),
      Finset.sum_add_distrib]
  rw [hpair]
  by_cases hEven : Even N
  · simp only [hEven, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hEven
    have hnot : k ∉ L ∪ L.image (fun a ↦ (k + k) - a) := by
      simp only [L, Finset.mem_union, Finset.mem_Ico, Finset.mem_image]
      omega
    have hunion : Finset.Ico 1 (k + k) = insert k (L ∪ L.image (fun a ↦ (k + k) - a)) := by
      ext x
      simp only [L, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro hx
        by_cases hxk : x = k
        · exact Or.inl hxk
        · right
          by_cases hlt : x < (k + k + 1) / 2
          · exact Or.inl ⟨hx.1, hlt⟩
          · exact Or.inr ⟨k + k - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨hx1, hx2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
    rw [hunion, Finset.sum_insert hnot, show (k + k) / 2 = k by omega, add_comm]
  · simp only [hEven, ↓reduceIte, add_zero]
    have hunion : Finset.Ico 1 N = L ∪ L.image (fun a ↦ N - a) := by
      ext x
      simp only [L, Finset.mem_union, Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro hx
        by_cases hlt : x < (N + 1) / 2
        · exact Or.inl ⟨hx.1, hlt⟩
        · right
          have h2x : 2 * x ≠ N := fun h ↦ hEven ⟨x, by omega⟩
          exact ⟨N - x, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨hx1, hx2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
    rw [hunion]

/-- Evaluation of the derivative of `ZMod.LFunction Φ` at `s = 0` for an even function
`Φ : ZMod N → ℂ` with `N ≥ 2`. -/
theorem deriv_LFunction_zero_of_even {N : ℕ} [NeZero N] (hN : 2 ≤ N) {Φ : ZMod N → ℂ}
    (hΦ : Φ.Even) :
    deriv (LFunction Φ) 0 =
      Φ 0 * (Real.log N - Real.log (2 * Real.pi)) / 2 -
        ∑ a ∈ Finset.Ico 1 ((N + 1) / 2), Φ a * Real.log (2 * Real.sin (a * Real.pi / N)) -
        if Even N then (Φ (N / 2 : ℕ) * Real.log 2) / 2 else 0 := by
  have hN_pos : 0 < N := NeZero.pos N
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hΦ_sub : ∀ a : ℕ, a ≤ N → Φ ((N - a : ℕ) : ZMod N) = Φ (a : ZMod N) := by
    intro a ha
    have hneg : ((N - a : ℕ) : ZMod N) = -(a : ZMod N) := by
      rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]
    rw [hneg, hΦ (a : ZMod N)]
  have hIcc_split : ∀ g : ℕ → ℂ,
      ∑ a ∈ Finset.Icc 1 N, g a = (∑ a ∈ Finset.Ico 1 N, g a) + g N := fun g ↦ by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega)]
  have hsum1 :
      ∑ a ∈ Finset.Icc 1 N, Φ a * (1 / 2 - (a : ℂ) / N) = -Φ 0 / 2 := by
    rw [hIcc_split, sum_Ico_one_eq_half hN]
    have hpair : ∑ a ∈ Finset.Ico 1 ((N + 1) / 2),
        (Φ a * (1 / 2 - (a : ℂ) / N) +
          Φ ((N - a : ℕ) : ZMod N) * (1 / 2 - ((N - a : ℕ) : ℂ) / N)) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_Ico] at ha
      have haN : a ≤ N := by omega
      rw [hΦ_sub a haN, Nat.cast_sub haN]
      field_simp [hN_ne]
      ring
    have hmid :
        (if Even N then Φ (N / 2 : ℕ) * (1 / 2 - ((N / 2 : ℕ) : ℂ) / N) else 0) = 0 := by
      split_ifs with hEven
      · rcases hEven with ⟨k, rfl⟩
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : (1 / 2 : ℂ) - (((k + k) / 2 : ℕ) : ℂ) / (k + k : ℕ) = 0 := by
          rw [show (k + k) / 2 = k by omega]
          push_cast; field_simp [hk0]; ring
        rw [heq, mul_zero]
      · rfl
    have htop : Φ (N : ZMod N) * (1 / 2 - (N : ℂ) / N) = -Φ 0 / 2 := by
      rw [ZMod.natCast_self, div_self hN_ne]; ring
    rw [hpair, hmid, htop]; ring
  have hsum2 :
      ∑ a ∈ Finset.Icc 1 N,
          Φ a * deriv (HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N))) 0 =
        -(Φ 0 * ((Real.log (2 * Real.pi) : ℝ) : ℂ) / 2) -
          ∑ a ∈ Finset.Ico 1 ((N + 1) / 2), Φ a * Real.log (2 * Real.sin (a * Real.pi / N)) -
          if Even N then (Φ (N / 2 : ℕ) * Real.log 2) / 2 else 0 := by
    rw [hIcc_split, sum_Ico_one_eq_half hN]
    have hpair : ∑ a ∈ Finset.Ico 1 ((N + 1) / 2),
        (Φ a * deriv (HurwitzZeta.hurwitzZeta (toAddCircle (a : ZMod N))) 0 +
          Φ ((N - a : ℕ) : ZMod N) *
            deriv (HurwitzZeta.hurwitzZeta (toAddCircle ((N - a : ℕ) : ZMod N))) 0) =
          -∑ a ∈ Finset.Ico 1 ((N + 1) / 2),
            Φ a * Real.log (2 * Real.sin (a * Real.pi / N)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [Finset.mem_Ico] at ha
      have haN : a ≤ N := by omega
      have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hx_Ioo : (a : ℝ) / N ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos (Nat.cast_pos.mpr ha.1) hN_real, (div_lt_one hN_real).mpr ?_⟩
        exact_mod_cast (by omega : a < N)
      have hsub_real : ((N - a : ℕ) : ℝ) / N = 1 - (a : ℝ) / N := by
        rw [Nat.cast_sub haN]; field_simp [hN_real.ne']
      rw [hΦ_sub a haN, ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast, hsub_real, ← mul_add,
        HurwitzZeta.deriv_hurwitzZeta_zero_add_one_sub hx_Ioo, Complex.ofReal_neg, mul_neg]
      congr 2
      have harg : Real.pi * ((a : ℝ) / N) = (a : ℝ) * Real.pi / N := by ring
      rw [harg]
    have hmid :
        (if Even N then
            Φ (N / 2 : ℕ) * deriv (HurwitzZeta.hurwitzZeta (toAddCircle ((N / 2 : ℕ) : ZMod N))) 0
          else 0) =
          -(if Even N then (Φ (N / 2 : ℕ) * Real.log 2) / 2 else 0) := by
      split_ifs with hEven
      · rcases hEven with ⟨k, rfl⟩
        have hhalf : (((k + k) / 2 : ℕ) : ℝ) / (k + k : ℕ) = 1 / 2 := by
          rw [show (k + k) / 2 = k by omega]
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hk0]; ring
        rw [ZMod.toAddCircle_natCast, hhalf, HurwitzZeta.deriv_hurwitzZeta_zero_one_half,
          show (k + k) / 2 = k by omega]
        push_cast; ring
      · rw [neg_zero]
    have htop :
        Φ (N : ZMod N) * deriv (HurwitzZeta.hurwitzZeta (toAddCircle (N : ZMod N))) 0 =
          -(Φ 0 * ((Real.log (2 * Real.pi) : ℝ) : ℂ) / 2) := by
      rw [ZMod.toAddCircle_natCast, div_self (Nat.cast_ne_zero.mpr hN_pos.ne'),
        HurwitzZeta.deriv_hurwitzZeta_zero_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩,
        Real.Gamma_one, Real.log_one, zero_sub, ZMod.natCast_self]
      push_cast; ring
    rw [hpair, hmid, htop]; ring
  rw [(hasDerivAt_LFunction_zero_aux Φ).deriv, hsum1, hsum2]
  push_cast; ring

/-- Derivative of `ZMod.LFunction Φ` at `s = 0` for an even function `Φ` vanishing at `0`. -/
theorem deriv_LFunction_zero_of_even_apply_zero_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Φ : ZMod N → ℂ} (hΦ : Φ.Even) (hΦ0 : Φ 0 = 0) :
    deriv (LFunction Φ) 0 =
      -∑ a ∈ Finset.Ico 1 ((N + 1) / 2), Φ a * Real.log (2 * Real.sin (a * Real.pi / N)) -
        if Even N then (Φ (N / 2 : ℕ) * Real.log 2) / 2 else 0 := by
  rw [deriv_LFunction_zero_of_even hN hΦ, hΦ0, zero_mul, zero_div, zero_sub]

private lemma coprime_half_Icc_eq_Ico {q : ℕ} (hq : 3 ≤ q) :
    (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q) =
      (Finset.Ico 1 ((q + 1) / 2)).filter (Nat.Coprime · q) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ha1, ha2⟩, hcop⟩
    refine ⟨⟨ha1, ?_⟩, hcop⟩
    by_contra hlt
    have ha_eq : a = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩
    omega
  · rintro ⟨⟨ha1, ha2⟩, hcop⟩
    exact ⟨⟨ha1, by omega⟩, hcop⟩

/-- Derivative of `ZMod.LFunction Φ` at `s = 0` for an even Dirichlet-type function `Φ` of modulus
`N ≥ 3` that vanishes on integers not coprime to `N`. -/
theorem deriv_LFunction_zero_of_even_dirichletType {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {Φ : ZMod N → ℂ} (hΦ : Φ.Even) (hdir : ∀ a : ℕ, ¬a.Coprime N → Φ a = 0) :
    deriv (LFunction Φ) 0 =
      -∑ a ∈ (Finset.Icc 1 (N / 2)).filter (Nat.Coprime · N),
        Φ a * Real.log (2 * Real.sin (a * Real.pi / N)) := by
  have h0 : Φ 0 = 0 := by
    have hnot : ¬Nat.Coprime 0 N := by simp [Nat.coprime_zero_left]; omega
    simpa using hdir 0 hnot
  have hmid : (if Even N then (Φ (N / 2 : ℕ) * Real.log 2) / 2 else 0) = 0 := by
    split_ifs with hEven
    · rcases hEven with ⟨k, rfl⟩
      have hnot : ¬Nat.Coprime ((k + k) / 2) (k + k) := by
        rw [show (k + k) / 2 = k by omega]
        intro hc
        have hd : k ∣ k + k := ⟨2, by omega⟩
        have hk1 : k = 1 := Nat.eq_one_of_dvd_coprimes hc dvd_rfl hd
        omega
      rw [hdir ((k + k) / 2) hnot, zero_mul, zero_div]
    · rfl
  rw [deriv_LFunction_zero_of_even_apply_zero_eq_zero (by omega) hΦ h0, hmid, sub_zero,
    coprime_half_Icc_eq_Ico hN]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with hcop
  · rfl
  · rw [hdir a hcop, zero_mul]

end ZMod

/-! ### 3. Derivative of `DirichletCharacter.LFunction` at Zero and Non-Vanishing Criteria -/

namespace DirichletCharacter

/-- Complex differentiability and derivative evaluation of `DirichletCharacter.LFunction χ` at
`s = 0`. -/
theorem hasDerivAt_LFunction_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    HasDerivAt (LFunction χ)
      (-Real.log N * ∑ a ∈ Finset.Icc 1 N, χ a * (1 / 2 - (a : ℂ) / N) +
        ∑ a ∈ Finset.Icc 1 N,
          χ a * (((Real.log (Real.Gamma ((a : ℝ) / N)) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)))
      0 :=
  ZMod.hasDerivAt_LFunction_zero χ

/-- For an even Dirichlet character `χ` of modulus `N ≥ 3`,
`L'(0, χ) = -∑_{1 ≤ a ≤ N/2, gcd(a,N)=1} χ(a) log(2 sin(π a / N))`. -/
theorem deriv_LFunction_zero_of_even {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {χ : DirichletCharacter ℂ N} (heven : χ.Even) :
    deriv (LFunction χ) 0 =
      -∑ a ∈ (Finset.Icc 1 (N / 2)).filter (Nat.Coprime · N),
        χ a * Real.log (2 * Real.sin (a * Real.pi / N)) :=
  ZMod.deriv_LFunction_zero_of_even_dirichletType hN heven.to_fun fun a hnot ↦ by
    simpa using (χ.apply_eq_zero_iff (a : ℤ)).mpr (mt Nat.isCoprime_iff_coprime.mp hnot)

/-- For an even Dirichlet character `χ` of modulus `N ≠ 1`, `L'(0, χ) = Λ(0, χ) / 2`. -/
theorem deriv_LFunction_zero_eq_completed_div_two {N : ℕ} [NeZero N] (hN : N ≠ 1)
    {χ : DirichletCharacter ℂ N} (hχ : χ.Even) :
    deriv (LFunction χ) 0 = completedLFunction χ 0 / 2 := by
  have hfun : LFunction χ = fun s ↦ completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    ext s
    rw [LFunction_eq_completed_div_gammaFactor χ s (.inr hN), hχ.gammaFactor_def, div_eq_mul_inv]
  have hcomp : HasDerivAt (completedLFunction χ) (deriv (completedLFunction χ) 0) 0 :=
    (differentiableAt_completedLFunction χ 0 (.inr hN) (.inl zero_ne_one)).hasDerivAt
  have hmul := (hcomp.mul Complex.hasDerivAt_gammaℝ_inv_zero).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrFun hfun s)
  rw [hmul.deriv, Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, inv_zero, mul_zero, zero_add,
    mul_one_div]

private lemma neg_complex_log_two_pi_div_two_ne_zero :
    (-Complex.log (2 * Real.pi) / 2 : ℂ) ≠ 0 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hpi_ge_two : 2 ≤ Real.pi := by
    have hsin := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    rw [Real.sin_pi_div_two] at hsin
    linarith
  have h2pi_gt : 1 < 2 * Real.pi := by linarith
  have hlog : Complex.log (2 * Real.pi : ℂ) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log h2pi_pos.le]
  rw [hlog]
  intro h0
  have hre : Real.log (2 * Real.pi) = 0 := by
    have := congr_arg Complex.re h0
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  exact (Real.log_pos h2pi_gt).ne' hre

/-- For every even primitive Dirichlet character `χ`, `L'(0, χ) ≠ 0`. -/
theorem deriv_LFunction_zero_ne_zero_of_even_isPrimitive {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (heven : χ.Even) :
    deriv (LFunction χ) 0 ≠ 0 := by
  rcases eq_or_ne N 1 with rfl | hN
  · rw [LFunction_modOne_eq, deriv_riemannZeta_zero]
    exact neg_complex_log_two_pi_div_two_ne_zero
  · rw [deriv_LFunction_zero_eq_completed_div_two hN heven]
    have hχ1 : χ ≠ 1 := by
      intro h1
      have hcond : χ.conductor = 1 := h1 ▸ conductor_one
      rw [(isPrimitive_def χ).mp hχ] at hcond
      exact hN hcond
    have hfe := hχ.completedLFunction_one_sub 1
    rw [sub_self] at hfe
    rw [hfe]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ (rootNumber_ne_zero hχ)) ?_) two_ne_zero
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    · exact completedLFunction_ne_zero_of_one_le_re χ⁻¹ (.inl (inv_ne_one.mpr hχ1)) (by simp)

private lemma differentiableAt_eulerProd_char {M : ℕ} (χ : DirichletCharacter ℂ M)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∏ p ∈ S, (1 - χ p * (p : ℂ) ^ (-s))) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [differentiableAt_const]
  | @insert p S hpS ih =>
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p (Finset.mem_insert_self p S))
    have hS' : ∀ q ∈ S, q ≠ 0 := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hfp : DifferentiableAt ℂ (fun s : ℂ ↦ 1 - χ p * (p : ℂ) ^ (-s)) 0 :=
      (differentiableAt_const _).sub
        ((differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hp0)))
    have hfun : (fun s : ℂ ↦ ∏ q ∈ insert p S, (1 - χ q * (q : ℂ) ^ (-s))) =
        fun s : ℂ ↦ (1 - χ p * (p : ℂ) ^ (-s)) * ∏ q ∈ S, (1 - χ q * (q : ℂ) ^ (-s)) := by
      ext s; exact Finset.prod_insert hpS
    rw [hfun]
    exact hfp.mul (ih hS')

/-- Level-change formula for the derivative at `s = 0` of a nontrivial even Dirichlet
character: `L'(0, χ_N) = L'(0, χ_M) ∏_{p | N} (1 - χ_M(p))`. -/
theorem deriv_LFunction_zero_changeLevel {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    {χ : DirichletCharacter ℂ M} (hχ1 : χ ≠ 1) (heven : χ.Even) :
    deriv (LFunction (changeLevel hMN χ)) 0 =
      deriv (LFunction χ) 0 * ∏ p ∈ N.primeFactors, (1 - χ p) := by
  have hfun : LFunction (changeLevel hMN χ) =
      fun s ↦ LFunction χ s * ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) := by
    ext s; exact LFunction_changeLevel hMN χ (.inl hχ1)
  have hdiff_χ : HasDerivAt (LFunction χ) (deriv (LFunction χ) 0) 0 :=
    (differentiableAt_LFunction χ 0 (.inr hχ1)).hasDerivAt
  have hdiff_prod : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∏ p ∈ N.primeFactors, (1 - χ p * (p : ℂ) ^ (-s))) 0 :=
    differentiableAt_eulerProd_char χ N.primeFactors fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hmul := (hdiff_χ.mul hdiff_prod.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrFun hfun s)
  have hM1 : M ≠ 1 := fun hM ↦ hχ1 (level_one' χ hM)
  have hL0 : LFunction χ 0 = 0 := by
    rw [LFunction, ZMod.LFunction_apply_zero_of_even heven.to_fun, χ.map_zero' hM1, neg_zero,
      zero_div]
  rw [hmul.deriv, hL0, zero_mul, add_zero]
  simp

private lemma hasDerivAt_eulerProd_zero (S : Finset ℕ) (hS : ∀ p ∈ S, p ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ ∏ p ∈ S, (1 - (p : ℂ) ^ (-s)))
      (∑ p ∈ S, (Real.log p : ℂ) * ∏ _q ∈ S.erase p, (0 : ℂ)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | @insert p S hpS ih =>
    have hp0 : p ≠ 0 := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q ≠ 0 := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hfp : HasDerivAt (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) (Real.log p : ℂ) 0 := by
      have hd := (hasDerivAt_id (0 : ℂ)).neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr hp0))
      have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
      have hd_neg : HasDerivAt (fun s : ℂ ↦ (p : ℂ) ^ (-s)) (-(Real.log p : ℂ)) 0 :=
        hd.congr_deriv (by
          change (p : ℂ) ^ (-(0 : ℂ)) * Complex.log (p : ℂ) * (-1) = -(Real.log p : ℂ)
          rw [neg_zero, Complex.cpow_zero, one_mul, hlog, mul_neg, mul_one])
      have hd' : HasDerivAt (fun s : ℂ ↦ 1 - (p : ℂ) ^ (-s)) (0 - (-(Real.log p : ℂ))) 0 :=
        (hasDerivAt_const 0 (1 : ℂ)).sub hd_neg
      refine hd'.congr_deriv ?_
      ring
    have hmul := hfp.mul (ih hS')
    have hfun : (fun s : ℂ ↦ ∏ q ∈ insert p S, (1 - (q : ℂ) ^ (-s))) =
        fun s : ℂ ↦ (1 - (p : ℂ) ^ (-s)) * ∏ q ∈ S, (1 - (q : ℂ) ^ (-s)) := by
      ext s; exact Finset.prod_insert hpS
    rw [hfun]
    refine hmul.congr_deriv ?_
    have h0p : (1 - (p : ℂ) ^ (-(0 : ℂ))) = 0 := by simp
    have hprod0 : (∏ q ∈ S, (1 - (q : ℂ) ^ (-(0 : ℂ)))) = ∏ _q ∈ S, (0 : ℂ) :=
      Finset.prod_congr rfl fun q _ ↦ by simp
    have hsum_ins :
        ∑ q ∈ insert p S, (Real.log q : ℂ) * ∏ r ∈ (insert p S).erase q, (0 : ℂ) =
          (Real.log p : ℂ) * ∏ _q ∈ S, (0 : ℂ) := by
      rw [Finset.sum_insert hpS, Finset.erase_insert hpS]
      have hrest : ∑ q ∈ S, (Real.log q : ℂ) * ∏ r ∈ (insert p S).erase q, (0 : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hqp : p ∈ (insert p S).erase q :=
          Finset.mem_erase.mpr ⟨fun h ↦ hpS (h ▸ hq), Finset.mem_insert_self p S⟩
        rw [Finset.prod_eq_zero hqp rfl, mul_zero]
      rw [hrest, add_zero]
    rw [h0p, hprod0, hsum_ins, zero_mul, add_zero]

/-- Derivative at `s = 0` of the L-function of the trivial Dirichlet character modulo `N`:
`-log(2π)/2` for `N = 1`, `-log(p)/2` if `N` has a unique prime factor `p`, and `0` if `N` has
at least two distinct prime factors. -/
theorem deriv_LFunction_zero_trivChar {N : ℕ} [NeZero N] :
    deriv (LFunction (1 : DirichletCharacter ℂ N)) 0 =
      if N = 1 then -Complex.log (2 * Real.pi) / 2
      else if N.primeFactors.card = 1 then -∑ p ∈ N.primeFactors, (Real.log p : ℂ) / 2
      else 0 := by
  classical
  rcases eq_or_ne N 1 with rfl | hN1
  · simp [LFunction_modOne_eq, deriv_riemannZeta_zero]
  · simp only [hN1, ↓reduceIte]
    have hfeq : LFunction (1 : DirichletCharacter ℂ N) =ᶠ[𝓝 (0 : ℂ)]
        fun s : ℂ ↦ (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{s : ℂ | s ≠ 1}, isOpen_ne.mem_nhds zero_ne_one,
          fun s hs ↦ LFunctionTrivChar_eq_mul_riemannZeta hs⟩
    have hprod_d := hasDerivAt_eulerProd_zero N.primeFactors fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hzeta_d : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
      (differentiableAt_riemannZeta zero_ne_one).hasDerivAt
    have hmul := (hprod_d.mul hzeta_d).congr_of_eventuallyEq hfeq
    have hpf_ne : N.primeFactors.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hN0 : N ≠ 0 := NeZero.ne N
      exact hN1 ((Nat.primeFactors_eq_empty.mp hemp).resolve_left hN0)
    rcases hpf_ne with ⟨p₀, hp₀⟩
    have hprod0 : ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-(0 : ℂ))) = 0 :=
      Finset.prod_eq_zero hp₀ (by simp)
    rw [hmul.deriv, hprod0, zero_mul, add_zero, riemannZeta_zero]
    split_ifs with hcard
    · have hsing : ∀ p ∈ N.primeFactors, N.primeFactors.erase p = ∅ := fun p hp ↦ by
        rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hp, hcard]
      rw [← Finset.sum_neg_distrib]
      calc (∑ p ∈ N.primeFactors, (Real.log p : ℂ) * ∏ q ∈ N.primeFactors.erase p, (0 : ℂ)) *
            (-1 / 2 : ℂ)
        _ = (∑ p ∈ N.primeFactors, (Real.log p : ℂ)) * (-1 / 2 : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [hsing p hp, Finset.prod_empty, mul_one]
        _ = ∑ p ∈ N.primeFactors, -((Real.log p : ℂ) / 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
    · have hzero : ∀ p ∈ N.primeFactors, (N.primeFactors.erase p).Nonempty := fun p hp ↦ by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
        have hpos := Finset.card_pos.mpr ⟨p₀, hp₀⟩
        omega
      have hsum0 :
          ∑ p ∈ N.primeFactors, (Real.log p : ℂ) * ∏ q ∈ N.primeFactors.erase p, (0 : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        obtain ⟨q, hq⟩ := hzero p hp
        rw [Finset.prod_eq_zero hq rfl, mul_zero]
      rw [hsum0, zero_mul]

/-- Derivative at `s = 0` of the L-function of the trivial Dirichlet character modulo a prime
power `p ^ k` (`k ≥ 1`): `L'(0, 1_{p^k}) = -log p / 2`. -/
theorem deriv_LFunction_zero_trivChar_prime_pow {p k : ℕ} [NeZero (p ^ k)] (hp : p.Prime)
    (hk : 1 ≤ k) :
    deriv (LFunction (1 : DirichletCharacter ℂ (p ^ k))) 0 = -Real.log p / 2 := by
  have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hne : p ^ k ≠ 1 := hgt.ne'
  have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  rw [deriv_LFunction_zero_trivChar]
  simp only [hne, ↓reduceIte, hpf, Finset.card_singleton, Finset.sum_singleton]
  push_cast; ring

/-- For any modulus `N` with at least two distinct prime factors, the derivative at `s = 0` of the
trivial character L-function vanishes: `L'(0, 1_N) = 0`. -/
theorem deriv_LFunction_zero_trivChar_of_two_le_primeFactors {N : ℕ} [NeZero N]
    (hN : 2 ≤ N.primeFactors.card) :
    deriv (LFunction (1 : DirichletCharacter ℂ N)) 0 = 0 := by
  have hne1 : N ≠ 1 := by rintro rfl; simp at hN
  have hcard : N.primeFactors.card ≠ 1 := by omega
  rw [deriv_LFunction_zero_trivChar]
  simp only [hne1, ↓reduceIte, hcard]

/-- Exact characterization of non-vanishing of `L'(0, χ)` for an even Dirichlet character `χ`
of modulus `N ≥ 2`. -/
theorem deriv_LFunction_zero_ne_zero_iff_of_even {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (heven : χ.Even) :
    deriv (LFunction χ) 0 ≠ 0 ↔
      (χ = 1 ∧ IsPrimePow N) ∨ (χ ≠ 1 ∧ ∀ p ∈ N.primeFactors, χ.primitiveCharacter p ≠ 1) := by
  have hN0 : N ≠ 0 := by omega
  have hN1 : N ≠ 1 := by omega
  by_cases hχ1 : χ = 1
  · subst hχ1
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    constructor
    · intro hne
      by_contra hnp
      have hcard_ne : N.primeFactors.card ≠ 1 :=
        mt isPrimePow_iff_card_primeFactors_eq_one.mpr hnp
      have hpf_ne : N.primeFactors.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        exact hN1 ((Nat.primeFactors_eq_empty.mp hemp).resolve_left hN0)
      have h2 : 2 ≤ N.primeFactors.card := by
        have := Finset.card_pos.mpr hpf_ne
        omega
      exact hne (deriv_LFunction_zero_trivChar_of_two_le_primeFactors h2)
    · rintro ⟨p, k, hp_prime, hk_pos, rfl⟩
      have hp : p.Prime := Nat.prime_iff.mpr hp_prime
      rw [deriv_LFunction_zero_trivChar_prime_pow hp hk_pos]
      have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
      intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
  · simp only [hχ1, false_and, ne_eq, false_or]
    let M : ℕ := χ.conductor
    have : NeZero M := ⟨χ.conductor_ne_zero⟩
    let χ₀ : DirichletCharacter ℂ M := χ.primitiveCharacter
    have hMN : M ∣ N := χ.conductor_dvd_level
    have hχ_eq : changeLevel hMN χ₀ = χ := χ.changeLevel_primitiveCharacter
    have hχ₀1 : χ₀ ≠ 1 := fun h1 ↦ hχ1 (by rw [← hχ_eq, h1, changeLevel_one])
    have hχ₀_even : χ₀.Even := by
      rw [DirichletCharacter.Even] at heven ⊢
      have hcop : IsCoprime (-1 : ℤ) (N : ℤ) := isCoprime_one_left.neg_left
      have happ := χ.primitiveCharacter_apply_of_isCoprime hcop
      have heven' : χ ((-1 : ℤ) : ZMod N) = 1 := by simpa using heven
      simpa using happ.trans heven'
    have hcl := deriv_LFunction_zero_changeLevel hMN hχ₀1 hχ₀_even
    rw [hχ_eq] at hcl
    have hprim_ne : deriv (LFunction χ₀) 0 ≠ 0 :=
      deriv_LFunction_zero_ne_zero_of_even_isPrimitive χ.primitiveCharacter_isPrimitive hχ₀_even
    rw [hcl]
    simp only [not_false_eq_true, true_and, mul_eq_zero, not_or, Finset.prod_eq_zero_iff,
      not_exists, not_and, sub_eq_zero]
    exact ⟨fun h p hp ↦ Ne.symm (h.2 p hp), fun h ↦ ⟨hprim_ne, fun p hp ↦ Ne.symm (h p hp)⟩⟩

end DirichletCharacter

/-! ### 4. Algebraic Linear Independence of Cyclotomic Log-Sines, `log 2`, and `π` -/

namespace Real

private lemma prime_pow_ge_two {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) : 2 ≤ p ^ n := by
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn

private noncomputable def zmodSymmHalfLift {N : ℕ}
    (f : {a ∈ Finset.Icc 1 (N / 2) | a.Coprime N} → ℚ) (x : ZMod N) : ℚ :=
  let S := (Finset.Icc 1 (N / 2)).filter (Nat.Coprime · N)
  let k := min x.val (N - x.val)
  if hk : k ∈ S then f ⟨k, hk⟩ else 0

private lemma zmodSymmHalfLift_even {N : ℕ} [NeZero N]
    (f : {a ∈ Finset.Icc 1 (N / 2) | a.Coprime N} → ℚ) (x : ZMod N) :
    zmodSymmHalfLift f (-x) = zmodSymmHalfLift f x := by
  have hk_eq : min (-x).val (N - (-x).val) = min x.val (N - x.val) := by
    by_cases hx : x = 0
    · subst hx; simp
    · have hval_lt : x.val < N := ZMod.val_lt x
      rw [ZMod.neg_val]
      simp only [hx, ↓reduceIte]
      rw [Nat.sub_sub_self hval_lt.le, min_comm]
  dsimp only [zmodSymmHalfLift]
  rw [hk_eq]

private lemma zmodSymmHalfLift_apply_mem {N : ℕ}
    (f : {a ∈ Finset.Icc 1 (N / 2) | a.Coprime N} → ℚ)
    {a : ℕ} (ha : a ∈ (Finset.Icc 1 (N / 2)).filter (Nat.Coprime · N)) :
    zmodSymmHalfLift f (a : ZMod N) = f ⟨a, ha⟩ := by
  have ha_mem := Finset.mem_filter.mp ha
  have ha_icc := Finset.mem_Icc.mp ha_mem.1
  have ha_lt : a < N := by omega
  have ha_le_sub : a ≤ N - a := by omega
  have hk_eq : min (a : ZMod N).val (N - (a : ZMod N).val) = a := by
    rw [ZMod.val_natCast_of_lt ha_lt, min_eq_left ha_le_sub]
  dsimp only [zmodSymmHalfLift]
  split_ifs with hk
  · congr 1; exact Subtype.ext hk_eq
  · exfalso; rw [hk_eq] at hk; exact hk ha

private lemma deriv_LFunction_zero_ne_zero_of_even_prime_pow {p n : ℕ} [NeZero (p ^ n)]
    (hp : p.Prime) (hn : 1 ≤ n) (hq : 3 ≤ p ^ n) {χ : DirichletCharacter ℂ (p ^ n)}
    (heven : χ.Even) :
    deriv (DirichletCharacter.LFunction χ) 0 ≠ 0 := by
  rw [DirichletCharacter.deriv_LFunction_zero_ne_zero_iff_of_even (by omega) heven]
  by_cases hχ1 : χ = 1
  · left
    exact ⟨hχ1, p, n, Nat.prime_iff.mp hp, hn, rfl⟩
  · right
    refine ⟨hχ1, fun q hq_mem ↦ ?_⟩
    have hq_eq : q = p := by
      rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.mem_singleton] at hq_mem
      exact hq_mem
    subst q
    have hdvd : χ.conductor ∣ p ^ n := χ.conductor_dvd_level
    obtain ⟨k, hk_le, hcond⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hk_ne : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hcond
      exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond)
    have hp_dvd : p ∣ χ.conductor := by
      rw [hcond]
      exact dvd_pow_self p hk_ne
    have hnot_cop : ¬IsCoprime (p : ℤ) (χ.conductor : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      intro hc
      exact hp.not_dvd_one (hc.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hp_dvd 1))
    have hzero : χ.primitiveCharacter (p : ZMod χ.conductor) = 0 := by
      have h := (χ.primitiveCharacter.apply_eq_zero_iff (p : ℤ)).mpr hnot_cop
      simpa using h
    rw [hzero]
    exact zero_ne_one

private lemma sum_units_char_mul_eq_zero {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime) (hn : 1 ≤ n)
    (hq : 3 ≤ p ^ n) (c₀ : ℚ) (m : ZMod (p ^ n) → ℚ)
    (hm_even : ∀ x : ZMod (p ^ n), m (-x) = m x)
    (hsum : (c₀ : ℝ) * log 2 +
      ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
        (m a : ℝ) * log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) = 0)
    (χ : DirichletCharacter ℂ (p ^ n)) (hcase : c₀ = 0 ∨ χ ≠ 1) :
    ∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ) = 0 := by
  rcases χ.even_or_odd with hEven | hOdd
  · have hshift : ∀ b : (ZMod (p ^ n))ˣ,
        ((c₀ : ℂ) * (log 2 : ℂ)) +
          ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
            (m ((b : ZMod (p ^ n)) * a) : ℂ) *
              (log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) : ℂ) =
          0 := fun b ↦ by
      have hb := sum_rat_mul_log_two_mul_sin_galois_shift hq c₀ m hm_even hsum b
      have hC := congr_arg Complex.ofReal hb
      simpa [Complex.ofReal_sum] using hC
    have hweighted :
        ((c₀ : ℂ) * (log 2 : ℂ)) * (∑ b : (ZMod (p ^ n))ˣ, χ b) +
          ∑ b : (ZMod (p ^ n))ˣ,
            ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
              χ b * (m ((b : ZMod (p ^ n)) * a) : ℂ) *
                (log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) : ℂ) = 0 := by
      have h0 : ∑ b : (ZMod (p ^ n))ˣ, χ b *
          (((c₀ : ℂ) * (log 2 : ℂ)) +
            ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
              (m ((b : ZMod (p ^ n)) * a) : ℂ) *
                (log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) : ℂ)) =
          0 := Finset.sum_eq_zero fun b _ ↦ by rw [hshift b, mul_zero]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum] at h0
      convert h0 using 2
      · ring
      · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hfirst : ((c₀ : ℂ) * (log 2 : ℂ)) * (∑ b : (ZMod (p ^ n))ˣ, χ b) = 0 := by
      rcases hcase with rfl | hχ1
      · simp
      · have hsum_unit : ∑ b : (ZMod (p ^ n))ˣ, χ b = ∑ x : ZMod (p ^ n), χ x := by
          classical
          symm
          calc ∑ x : ZMod (p ^ n), χ x
            _ = ∑ x ∈ Finset.univ.filter IsUnit, χ x := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                split_ifs with hx
                · rfl
                · exact χ.map_nonunit hx
            _ = ∑ b : (ZMod (p ^ n))ˣ, χ b := by
                refine Finset.sum_bij (fun x hx ↦ (Finset.mem_filter.mp hx).2.unit)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun x₁ _ x₂ _ h ↦ by
                    have h' := congr_arg Units.val h
                    simpa using h')
                  (fun b _ ↦ ⟨(b : ZMod (p ^ n)),
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isUnit⟩, by simp⟩)
                  (fun _ _ ↦ rfl)
        rw [hsum_unit, χ.sum_eq_zero_of_ne_one hχ1, mul_zero]
    rw [hfirst, zero_add, Finset.sum_comm] at hweighted
    have hfactor :
        ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
            ∑ b : (ZMod (p ^ n))ˣ,
              χ b * (m ((b : ZMod (p ^ n)) * a) : ℂ) *
                (log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) : ℂ) =
          (∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ)) *
            ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
              χ⁻¹ a * (log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_cop : a.Coprime (p ^ n) := (Finset.mem_filter.mp ha).2
      let aᵤ : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime a ha_cop
      have hinner : ∑ b : (ZMod (p ^ n))ˣ, χ b * (m ((b : ZMod (p ^ n)) * a) : ℂ) =
          χ⁻¹ a * ∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.mulRight aᵤ) _ _ fun b ↦ ?_
        have haᵤ_val : (aᵤ : ZMod (p ^ n)) = (a : ZMod (p ^ n)) := ZMod.coe_unitOfCoprime a ha_cop
        have hmul_b : (b : ZMod (p ^ n)) * a = ((b * aᵤ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) := by
          rw [Units.val_mul, haᵤ_val]
        have hχ_eq : χ b = χ⁻¹ a * χ ((b : ZMod (p ^ n)) * (aᵤ : ZMod (p ^ n))) := by
          rw [← haᵤ_val, map_mul, mul_left_comm, ← MulChar.mul_apply,
            inv_mul_cancel, MulChar.one_apply aᵤ.isUnit, mul_one]
        rw [hmul_b, hχ_eq, Equiv.coe_mulRight, Units.val_mul]
        ring
      rw [← Finset.sum_mul, hinner]
      ring
    rw [hfactor] at hweighted
    have hL_eq :
        ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
            χ⁻¹ a * (log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) : ℂ) =
          -deriv (DirichletCharacter.LFunction χ⁻¹) 0 := by
      have heven' : χ⁻¹.Even := (DirichletCharacter.even_inv_iff χ).mpr hEven
      rw [DirichletCharacter.deriv_LFunction_zero_of_even hq heven', neg_neg]
    rw [hL_eq] at hweighted
    have hL_ne : -deriv (DirichletCharacter.LFunction χ⁻¹) 0 ≠ 0 :=
      neg_ne_zero.mpr (deriv_LFunction_zero_ne_zero_of_even_prime_pow hp hn hq
        ((DirichletCharacter.even_inv_iff χ).mpr hEven))
    exact (mul_eq_zero.mp hweighted).resolve_right hL_ne
  · have hneg :
        ∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ) =
          -∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg (ZMod (p ^ n))ˣ) _ _ fun u ↦ ?_
      change χ u * (m u : ℂ) = -(χ ((-u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
        (m ((-u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) : ℂ))
      rw [Units.val_neg, hOdd.eval_neg, hm_even, neg_mul, neg_neg]
    exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hneg)

private lemma eq_zero_of_forall_char_sum_eq_zero {N : ℕ} [NeZero N] (m : ZMod N → ℚ)
    (hchar : ∀ χ : DirichletCharacter ℂ N, ∑ u : (ZMod N)ˣ, χ u * (m u : ℂ) = 0)
    {a : ℕ} (ha : a.Coprime N) :
    m a = 0 := by
  classical
  let aᵤ : (ZMod N)ˣ := ZMod.unitOfCoprime a ha
  have hchar_zmod : ∀ χ : DirichletCharacter ℂ N, ∑ x : ZMod N, χ x * (m x : ℂ) = 0 := by
    intro χ
    have hsub : ∑ x : ZMod N, χ x * (m x : ℂ) = ∑ u : (ZMod N)ˣ, χ u * (m u : ℂ) := by
      calc ∑ x : ZMod N, χ x * (m x : ℂ)
        _ = ∑ x ∈ Finset.univ.filter IsUnit, χ x * (m x : ℂ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs with hx
            · rfl
            · rw [χ.map_nonunit hx, zero_mul]
        _ = ∑ u : (ZMod N)ˣ, χ u * (m u : ℂ) := by
            refine Finset.sum_bij (fun x hx ↦ (Finset.mem_filter.mp hx).2.unit)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun x₁ _ x₂ _ h ↦ by
                have h' := congr_arg Units.val h
                simpa using h')
              (fun u _ ↦ ⟨(u : ZMod N),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by simp⟩)
              (fun _ _ ↦ rfl)
    rw [hsub, hchar χ]
  have hsum :
      ∑ χ : DirichletCharacter ℂ N,
        χ (aᵤ : ZMod N)⁻¹ * ∑ x : ZMod N, χ x * (m x : ℂ) = 0 :=
    Finset.sum_eq_zero fun χ _ ↦ by rw [hchar_zmod χ, mul_zero]
  simp_rw [Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have hsimp :
      ∑ x : ZMod N, ∑ χ : DirichletCharacter ℂ N, χ (aᵤ : ZMod N)⁻¹ * (χ x * (m x : ℂ)) =
        (m (a : ZMod N) : ℂ) * (N.totient : ℂ) := by
    have hinner : ∀ x : ZMod N,
        ∑ χ : DirichletCharacter ℂ N, χ (aᵤ : ZMod N)⁻¹ * (χ x * (m x : ℂ)) =
          (if (aᵤ : ZMod N) = x then (N.totient : ℂ) else 0) * (m x : ℂ) := fun x ↦ by
      calc ∑ χ : DirichletCharacter ℂ N, χ (aᵤ : ZMod N)⁻¹ * (χ x * (m x : ℂ))
        _ = (∑ χ : DirichletCharacter ℂ N, χ (aᵤ : ZMod N)⁻¹ * χ x) * (m x : ℂ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun χ _ ↦ by ring
        _ = (if (aᵤ : ZMod N) = x then (N.totient : ℂ) else 0) * (m x : ℂ) := by
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ aᵤ.isUnit x]
    simp only [hinner, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    dsimp only [aᵤ]
    rw [ZMod.coe_unitOfCoprime]
    ring
  rw [hsimp] at hsum
  have htot_ne : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right htot_ne)

/-- For any prime `p` and `n ≥ 1`, the logarithms `log(2 sin(π a / p^n))` (`1 ≤ a ≤ p^n / 2`,
`gcd(a, p^n) = 1`) are linearly independent over `ℚ`. -/
theorem linearIndependent_rat_log_two_mul_sin_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    LinearIndependent ℚ
      (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
        log (2 * sin (a.val * Real.pi / (p ^ n)))) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun f hf a ↦ ?_
  have hpow2 : 2 ≤ p ^ n := prime_pow_ge_two hp hn
  by_cases hpow3 : 3 ≤ p ^ n
  · have : NeZero (p ^ n) := ⟨by omega⟩
    let m : ZMod (p ^ n) → ℚ := zmodSymmHalfLift f
    have hm_even : ∀ x : ZMod (p ^ n), m (-x) = m x := zmodSymmHalfLift_even f
    have hsum : (0 : ℚ) * log 2 +
        ∑ x ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
          (m x : ℝ) * log (2 * sin (x * Real.pi / ((p ^ n : ℕ) : ℝ))) = 0 := by
      rw [Rat.cast_zero, zero_mul, zero_add]
      have hf' : ∑ x : {x ∈ Finset.Icc 1 (p ^ n / 2) | x.Coprime (p ^ n)},
          (f x : ℝ) * log (2 * sin (x.val * Real.pi / (p ^ n))) = 0 := by
        simpa [Rat.smul_def] using hf
      rw [← hf', ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [m]
      rw [zmodSymmHalfLift_apply_mem f x.property, Nat.cast_pow]
    have hchar : ∀ χ : DirichletCharacter ℂ (p ^ n),
        ∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ) = 0 :=
      fun χ ↦ sum_units_char_mul_eq_zero hp hn hpow3 0 m hm_even hsum χ (Or.inl rfl)
    have ha_cop : a.val.Coprime (p ^ n) := (Finset.mem_filter.mp a.property).2
    have hma := eq_zero_of_forall_char_sum_eq_zero m hchar ha_cop
    dsimp only [m] at hma
    rwa [zmodSymmHalfLift_apply_mem f a.property] at hma
  · have hpow_eq : p ^ n = 2 := by omega
    have ha_icc : a.val ∈ Finset.Icc 1 (p ^ n / 2) := (Finset.mem_filter.mp a.property).1
    have ha_eq : a.val = 1 := by
      simp only [hpow_eq, Finset.mem_Icc] at ha_icc
      omega
    have hf' : (f a : ℝ) * log 2 = 0 := by
      have ha_univ : ∀ b : {x ∈ Finset.Icc 1 (p ^ n / 2) | x.Coprime (p ^ n)}, b = a := fun b ↦ by
        have hb_icc := (Finset.mem_filter.mp b.property).1
        simp only [hpow_eq, Finset.mem_Icc] at hb_icc
        exact Subtype.ext (by omega)
      have hsum_eq : ∑ b : {x ∈ Finset.Icc 1 (p ^ n / 2) | x.Coprime (p ^ n)},
            (f b : ℝ) * log (2 * sin (b.val * Real.pi / (p ^ n))) =
          (f a : ℝ) * log 2 := by
        rw [Finset.sum_eq_single a (fun b _ hba ↦ absurd (ha_univ b) hba) (by simp)]
        have hp2' : (p : ℝ) ^ n = 2 := by exact_mod_cast hpow_eq
        rw [ha_eq, hp2']
        norm_num [sin_pi_div_two]
      simp only [Rat.smul_def] at hf
      rw [← hsum_eq]
      exact hf
    have hlog2 : log 2 ≠ 0 := (log_pos one_lt_two).ne'
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hf').resolve_right hlog2)

private lemma log_two_mul_sin_mem_algebraicLogs (q a : ℕ) :
    (log (2 * sin (a * Real.pi / q)) : ℂ) ∈ TauCeti.algebraicLogs := by
  have hrat : (2 * sin (a * Real.pi / q) : ℝ) =
      2 * sin ((((a : ℚ) / (q : ℚ) : ℚ) : ℝ) * Real.pi) := by
    push_cast; ring_nf
  have hint : IsIntegral ℤ (2 * sin (a * Real.pi / q)) := by
    rw [hrat]
    exact isIntegral_two_mul_sin_rat_mul_pi ((a : ℚ) / (q : ℚ))
  have halg : IsAlgebraic ℚ (2 * sin (a * Real.pi / q)) :=
    (IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ) hint).isAlgebraic
  exact TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr halg

private lemma linearIndependent_rat_ofReal_comp {ι : Type*} {f : ι → ℝ}
    (hf : LinearIndependent ℚ f) :
    LinearIndependent ℚ (fun i ↦ (f i : ℂ)) :=
  hf.map' (IsScalarTower.toAlgHom ℚ ℝ ℂ).toLinearMap
    (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)

private lemma linearIndependent_algebraic_option_pi_of_rat {ι : Type*} [Finite ι] {g : ι → ℝ}
    (hg_mem : ∀ i, (g i : ℂ) ∈ TauCeti.algebraicLogs) (hli : LinearIndependent ℚ g) :
    LinearIndependent (integralClosure ℚ ℂ)
      (fun o ↦ Option.elim o (Real.pi : ℂ) (fun i ↦ (g i : ℂ))) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let l' : Option ι → ℂ :=
    fun o ↦ Option.elim o ((Real.pi : ℂ) * Complex.I) (fun i ↦ (g i : ℂ))
  have hl'_mem : ∀ o, l' o ∈ TauCeti.algebraicLogs := fun o ↦ by
    cases o with
    | none => exact TauCeti.pi_mul_I_mem_algebraicLogs
    | some i => exact hg_mem i
  have hl'_li : LinearIndependent ℚ l' := by
    refine Fintype.linearIndependent_iff.mpr fun q hq o ↦ ?_
    rw [Fintype.sum_option] at hq
    dsimp only [l'] at hq
    simp only [Option.elim_none, Option.elim_some, Rat.smul_def] at hq
    have him : (q none : ℝ) * Real.pi = 0 := by
      simpa [Complex.im_sum] using congr_arg Complex.im hq
    have hq_none : q none = 0 :=
      Rat.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right Real.pi_ne_zero)
    have hre : ∑ i : ι, (q (some i) : ℝ) * g i = 0 := by
      simpa [Complex.re_sum] using congr_arg Complex.re hq
    cases o with
    | none => exact hq_none
    | some i =>
      have hre' : ∑ j : ι, q (some j) • g j = 0 := by
        simpa [Rat.smul_def] using hre
      exact Fintype.linearIndependent_iff.mp hli (fun j ↦ q (some j)) hre' i
  have hl'_alg : LinearIndependent (integralClosure ℚ ℂ) l' :=
    (TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs hl'_mem).mpr hl'_li
  refine Fintype.linearIndependent_iff.mpr fun c hc o ↦ ?_
  let Ibar : integralClosure ℚ ℂ := ⟨Complex.I, Complex.isIntegral_I ℚ⟩
  let c' : Option ι → integralClosure ℚ ℂ :=
    fun o' ↦ Option.elim o' (-Ibar * c none) (fun i ↦ c (some i))
  have hrel : ∑ o' : Option ι, c' o' • l' o' = 0 := by
    rw [Fintype.sum_option] at hc ⊢
    dsimp only [c', l'] at hc ⊢
    simp only [Option.elim_none, Option.elim_some, Subalgebra.smul_def, smul_eq_mul] at hc ⊢
    have hpi : (-((Ibar : ℂ) * (c none : ℂ))) * ((Real.pi : ℂ) * Complex.I) =
        (c none : ℂ) * (Real.pi : ℂ) := by
      change (-(Complex.I * (c none : ℂ))) * ((Real.pi : ℂ) * Complex.I) =
        (c none : ℂ) * (Real.pi : ℂ)
      calc (-(Complex.I * (c none : ℂ))) * ((Real.pi : ℂ) * Complex.I)
        _ = -(c none : ℂ) * (Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (c none : ℂ) * (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
    simpa [Ibar, hpi] using hc
  have hc' := Fintype.linearIndependent_iff.mp hl'_alg c' hrel
  cases o with
  | none =>
    have h0 : -Ibar * c none = 0 := hc' none
    have hmul : Ibar * (-Ibar * c none) = 0 := by rw [h0, mul_zero]
    have hI : Ibar * -Ibar = 1 := Subtype.ext (by change Complex.I * -Complex.I = 1; simp)
    rwa [← mul_assoc, hI, one_mul] at hmul
  | some i =>
    exact hc' (some i)

/-- For any prime `p` and `n ≥ 1`, the numbers `log(2 sin(π a / p^n))` (`1 ≤ a ≤ p^n / 2`,
`gcd(a, p^n) = 1`) are linearly independent over `ℚ̄ = integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_log_two_mul_sin_prime_pow {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    LinearIndependent (integralClosure ℚ ℂ)
      (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
        (log (2 * sin (a.val * Real.pi / (p ^ n))) : ℂ)) := by
  have hl : ∀ a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)},
      (log (2 * sin (a.val * Real.pi / (p ^ n))) : ℂ) ∈ TauCeti.algebraicLogs := fun a ↦ by
    have hpow : (a.val : ℝ) * Real.pi / (p ^ n) =
        (a.val : ℝ) * Real.pi / ((p ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow]
    rw [hpow]
    exact log_two_mul_sin_mem_algebraicLogs (p ^ n) a.val
  have hli :=
    linearIndependent_rat_ofReal_comp (linearIndependent_rat_log_two_mul_sin_prime_pow hp hn)
  exact (TauCeti.linearIndependent_algebraic_iff_rat_of_algebraicLogs hl).mpr hli

/-- For any prime `p` and `n ≥ 1`, `π` together with the logarithms `log(2 sin(π a / p^n))`
(`1 ≤ a ≤ p^n / 2`, `gcd(a, p^n) = 1`) is linearly independent over `ℚ̄ = integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_pi_log_two_mul_sin_prime_pow {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) :
    LinearIndependent (integralClosure ℚ ℂ)
      (Option.elim · (Real.pi : ℂ)
        (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
          (log (2 * sin (a.val * Real.pi / (p ^ n))) : ℂ))) :=
  linearIndependent_algebraic_option_pi_of_rat
    (fun a ↦ by
      have hpow : (a.val : ℝ) * Real.pi / (p ^ n) =
          (a.val : ℝ) * Real.pi / ((p ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow]
      rw [hpow]
      exact log_two_mul_sin_mem_algebraicLogs (p ^ n) a.val)
    (linearIndependent_rat_log_two_mul_sin_prime_pow hp hn)

/-- For an odd prime `p ≠ 2` and `n ≥ 1`, `log 2` together with the logarithms
`log(2 sin(π a / p^n))` (`1 ≤ a ≤ p^n / 2`, `gcd(a, p^n) = 1`) is linearly independent over `ℚ`. -/
theorem linearIndependent_rat_log_two_log_two_mul_sin_odd_prime_pow {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    LinearIndependent ℚ
      (Option.elim · (log 2)
        (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
          log (2 * sin (a.val * Real.pi / (p ^ n))))) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow3 : 3 ≤ p ^ n := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have : NeZero (p ^ n) := ⟨by omega⟩
  refine Fintype.linearIndependent_iff.mpr fun q hq o ↦ ?_
  rw [Fintype.sum_option] at hq
  simp only [Option.elim_none, Option.elim_some, Rat.smul_def] at hq
  let c₀ : ℚ := q none
  let f : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} → ℚ := fun a ↦ q (some a)
  let m : ZMod (p ^ n) → ℚ := zmodSymmHalfLift f
  have hm_even : ∀ x : ZMod (p ^ n), m (-x) = m x := zmodSymmHalfLift_even f
  have hsum : (c₀ : ℝ) * log 2 +
      ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
        (m a : ℝ) * log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) = 0 := by
    rw [← Finset.sum_coe_sort]
    have hsum_f : ∑ a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)},
        (m a.val : ℝ) * log (2 * sin (a.val * Real.pi / ((p ^ n : ℕ) : ℝ))) =
        ∑ a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)},
          (f a : ℝ) * log (2 * sin (a.val * Real.pi / (p ^ n))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only [m]
      rw [zmodSymmHalfLift_apply_mem f a.property, Nat.cast_pow]
    rw [hsum_f]
    exact hq
  have htriv_sum :
      ((c₀ * ((p ^ n).totient : ℚ) : ℚ) : ℝ) * log 2 +
        (((∑ v : (ZMod (p ^ n))ˣ, m v) / 2 : ℚ) : ℝ) * log p = 0 := by
    have hshift : ∀ b : (ZMod (p ^ n))ˣ,
        (c₀ : ℝ) * log 2 +
          ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
            (m ((b : ZMod (p ^ n)) * a) : ℝ) *
              log (2 * sin (a * Real.pi / ((p ^ n : ℕ) : ℝ))) = 0 :=
      fun b ↦ sum_rat_mul_log_two_mul_sin_galois_shift hpow3 c₀ m hm_even hsum b
    have htot := Finset.sum_eq_zero fun b (_ : b ∈ (Finset.univ : Finset (ZMod (p ^ n))ˣ)) ↦
      hshift b
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, Finset.sum_comm] at htot
    simp_rw [Nat.cast_pow] at htot
    have hinner :
        ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
          ∑ b : (ZMod (p ^ n))ˣ,
            (m ((b : ZMod (p ^ n)) * a) : ℝ) * log (2 * sin (a * Real.pi / (p ^ n))) =
          ((∑ v : (ZMod (p ^ n))ˣ, m v : ℚ) : ℝ) *
            ∑ a ∈ (Finset.Icc 1 (p ^ n / 2)).filter (Nat.Coprime · (p ^ n)),
              log (2 * sin (a * Real.pi / (p ^ n))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_cop : a.Coprime (p ^ n) := (Finset.mem_filter.mp ha).2
      let aᵤ : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime a ha_cop
      have hbi : ∑ b : (ZMod (p ^ n))ˣ, (m ((b : ZMod (p ^ n)) * a) : ℝ) =
          ((∑ v : (ZMod (p ^ n))ˣ, m v : ℚ) : ℝ) := by
        rw [Rat.cast_sum]
        refine Fintype.sum_equiv (Equiv.mulRight aᵤ) _ _ fun b ↦ ?_
        rw [Equiv.coe_mulRight, Units.val_mul, ZMod.coe_unitOfCoprime]
      rw [← Finset.sum_mul, hbi]
    rw [hinner, sum_log_two_mul_sin_coprime_half_prime_pow hp hn hpow3] at htot
    push_cast at htot ⊢
    linarith
  have hp_li : LinearIndependent ℚ (fun i : Fin 2 ↦ log (![2, p] i)) :=
    Real.linearIndependent_rat_log_of_prime
      (fun i ↦ by
        fin_cases i
        · exact Nat.prime_two
        · exact hp)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij.symm hp2
        · exact absurd hij hp2
        · rfl)
  let c_vec : Fin 2 → ℚ := ![c₀ * ((p ^ n).totient : ℚ), (∑ v : (ZMod (p ^ n))ˣ, m v) / 2]
  have hrel : ∑ i : Fin 2, c_vec i • log (![2, p] i) = 0 := by
    simpa [Fin.sum_univ_two, c_vec, Rat.smul_def] using htriv_sum
  have hc_vec0 := Fintype.linearIndependent_iff.mp hp_li c_vec hrel
  have hc₀_zero : c₀ = 0 := by
    have h0 : c₀ * ((p ^ n).totient : ℚ) = 0 := hc_vec0 0
    have htot_ne : ((p ^ n).totient : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos (p ^ n))).ne'
    exact (mul_eq_zero.mp h0).resolve_right htot_ne
  have hsum_m1 : ∑ v : (ZMod (p ^ n))ˣ, (1 : DirichletCharacter ℂ (p ^ n)) v * (m v : ℂ) = 0 := by
    have h1 : (∑ v : (ZMod (p ^ n))ˣ, m v) / 2 = 0 := hc_vec0 1
    have h1' : ∑ v : (ZMod (p ^ n))ˣ, m v = 0 := by linarith
    have h1C := congr_arg (Rat.cast (K := ℂ)) h1'
    rw [Rat.cast_sum, Rat.cast_zero] at h1C
    simpa using h1C
  have hchar : ∀ χ : DirichletCharacter ℂ (p ^ n),
      ∑ u : (ZMod (p ^ n))ˣ, χ u * (m u : ℂ) = 0 := fun χ ↦ by
    by_cases hχ1 : χ = 1
    · subst hχ1; exact hsum_m1
    · exact sum_units_char_mul_eq_zero hp hn hpow3 c₀ m hm_even hsum χ (Or.inr hχ1)
  cases o with
  | none => exact hc₀_zero
  | some a =>
    have ha_cop : a.val.Coprime (p ^ n) := (Finset.mem_filter.mp a.property).2
    have hma := eq_zero_of_forall_char_sum_eq_zero m hchar ha_cop
    dsimp only [m] at hma
    rwa [zmodSymmHalfLift_apply_mem f a.property] at hma

/-- For an odd prime `p ≠ 2` and `n ≥ 1`, `π`, `log 2`, and the logarithms
`log(2 sin(π a / p^n))` (`1 ≤ a ≤ p^n / 2`, `gcd(a, p^n) = 1`) are linearly independent over
`ℚ̄ = integralClosure ℚ ℂ`. -/
theorem linearIndependent_algebraic_pi_log_two_log_two_mul_sin_odd_prime_pow {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    LinearIndependent (integralClosure ℚ ℂ)
      (Sum.elim ![(Real.pi : ℂ), (log 2 : ℂ)]
        (fun a : {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)} ↦
          (log (2 * sin (a.val * Real.pi / (p ^ n))) : ℂ))) := by
  let S := {a ∈ Finset.Icc 1 (p ^ n / 2) | a.Coprime (p ^ n)}
  let g : Option S → ℝ := fun o ↦ Option.elim o (log 2)
    (fun a : S ↦ log (2 * sin (a.val * Real.pi / (p ^ n))))
  have hg_mem : ∀ o : Option S, (g o : ℂ) ∈ TauCeti.algebraicLogs := fun o ↦ by
    cases o with
    | none =>
      simpa [g] using
        TauCeti.ofReal_log_mem_algebraicLogs_iff.mpr (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
    | some a =>
      have hpow : (a.val : ℝ) * Real.pi / (p ^ n) =
          (a.val : ℝ) * Real.pi / ((p ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow]
      dsimp only [g]
      rw [Option.elim_some, hpow]
      exact log_two_mul_sin_mem_algebraicLogs (p ^ n) a.val
  have hli_g : LinearIndependent ℚ g :=
    linearIndependent_rat_log_two_log_two_mul_sin_odd_prime_pow hp hp2 hn
  have hopt := linearIndependent_algebraic_option_pi_of_rat hg_mem hli_g
  let e : Fin 2 ⊕ S ≃ Option (Option S) :=
    { toFun := Sum.elim (Fin.cases none (fun _ ↦ some none)) (fun a ↦ some (some a))
      invFun := fun o ↦ Option.elim o (Sum.inl 0) (fun o' ↦ Option.elim o' (Sum.inl 1) Sum.inr)
      left_inv := fun x ↦ by
        rcases x with i | a
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun o ↦ by
        rcases o with _ | (_ | a) <;> rfl }
  have hcomp :
      (fun o ↦ Option.elim o (Real.pi : ℂ) (fun o' ↦ (g o' : ℂ))) ∘ e =
        Sum.elim ![(Real.pi : ℂ), (log 2 : ℂ)]
          (fun a : S ↦ (log (2 * sin (a.val * Real.pi / (p ^ n))) : ℂ)) := by
    ext x
    rcases x with i | a
    · fin_cases i <;> rfl
    · rfl
  rw [← hcomp]
  exact hopt.comp e e.injective

end Real
