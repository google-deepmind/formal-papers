module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
import Mathlib.Basic.Real.Sign

/-!
# Exact $\ell_p$--$\ell_{p^*}$ Dual-Norm Attainment over Finite-Dimensional Unit Balls

Attainment of the $\ell_{p^*}$ dual norm over the closed $\ell_p$ unit ball in $\mathbb{R}^\iota$
across all Hölder conjugate exponent pairs $p, q \in [1, \infty]$ ($p^{-1} + q^{-1} = 1$), the
greatest-element and scaled worst-case linear inequality characterizations under standard Lean
axioms, and sharpness of the nonnegativity hypothesis $\gamma \ge 0$.

## Main declarations

- `ChanceConstrained.exists_dualNorm_attainment`: existence of $z^* \in \mathbb{R}^\iota$ with
  $\|z^*\|_p \le 1$ and $\langle c, z^* \rangle = \|c\|_q$.
- `ChanceConstrained.isGreatest_dotProduct_unitBall`: $\|c\|_q$ as the greatest element of
  $\{\langle c, z \rangle : \|z\|_p \le 1\}$.
- `ChanceConstrained.forall_unitBall_mul_dotProduct_le_iff`: equivalence
  $(\forall z,\; \|z\|_p \le 1 \Rightarrow \gamma \langle c, z \rangle \le \tau) \iff
  \gamma \|c\|_q \le \tau$ for $\gamma \ge 0$.
- `ChanceConstrained.forall_unitBall_dotProduct_le_iff`: unscaled equivalence
  $(\forall z,\; \|z\|_p \le 1 \Rightarrow \langle c, z \rangle \le \tau) \iff \|c\|_q \le \tau$.
- `ChanceConstrained.not_forall_unitBall_mul_dotProduct_le_of_neg`: sharpness of $\gamma \ge 0$
  in `ChanceConstrained.forall_unitBall_mul_dotProduct_le_iff` for arbitrary $\gamma < 0$ and
  nonzero $c$.

## References

* Martina Mammarella, Victor Mirasierra, Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene,
  *Chance constrained sets approximation: A probabilistic scaling approach -- EXTENDED VERSION*,
  arXiv:2101.06052 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Real
open scoped BigOperators ENNReal

namespace ChanceConstrained

private lemma abs_sign_le_one' (r : ℝ) : |Real.sign r| ≤ 1 := by
  obtain h | h | h := Real.sign_apply_eq r <;> simp [h]

private lemma sign_mul_self' (r : ℝ) : Real.sign r * r = |r| := by
  obtain h | rfl | h := lt_trichotomy r 0
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- **Exact $\ell_p$--$\ell_{p^*}$ dual-norm attainment over unit balls**: for any finite index set
`ι`, Hölder conjugate exponents `p, q : ℝ≥0∞` (`p⁻¹ + q⁻¹ = 1`), and vector `c : ι → ℝ`, there
exists `z : ι → ℝ` with `‖WithLp.toLp p z‖ ≤ 1` and `dotProduct c z = ‖WithLp.toLp q c‖`. -/
theorem exists_dualNorm_attainment {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] (c : ι → ℝ) :
    ∃ z : ι → ℝ, ‖WithLp.toLp p z‖ ≤ 1 ∧ dotProduct c z = ‖WithLp.toLp q c‖ := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  by_cases hc : c = 0
  · subst hc
    exact ⟨0, by simp, by simp⟩
  have hne : Nonempty ι := by
    by_contra h
    exact hc (funext fun i ↦ (not_nonempty_iff.mp h).elim i)
  have hq_pos : 0 < ‖WithLp.toLp q c‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hc (funext fun i ↦ congrArg (fun v : PiLp q (fun _ : ι ↦ ℝ) ↦ v i) h0)
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ⊤ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_max_image (fun k ↦ |c k|) Finset.univ_nonempty
    let z : ι → ℝ := fun k ↦ if k = k₀ then Real.sign (c k₀) else 0
    refine ⟨z, ?_, ?_⟩
    · rw [PiLp.norm_eq_of_L1]
      simp only [z, Real.norm_eq_abs]
      rw [Finset.sum_eq_single k₀]
      · simp [abs_sign_le_one']
      · intro k _ hk
        simp [hk]
      · intro hk₀
        exact (hk₀ (Finset.mem_univ k₀)).elim
    · have hdot : dotProduct c z = |c k₀| := by
        rw [dotProduct, Finset.sum_eq_single k₀]
        · simp only [z, ↓reduceIte]
          rw [mul_comm]
          exact sign_mul_self' (c k₀)
        · intro k _ hk
          simp [z, hk]
        · intro hk₀
          exact (hk₀ (Finset.mem_univ k₀)).elim
      have hnorm : ‖WithLp.toLp ⊤ c‖ = |c k₀| := by
        refine le_antisymm ?_ ?_
        · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
          intro k
          simpa [Real.norm_eq_abs] using hk₀ k (Finset.mem_univ k)
        · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ c) k₀
      rw [hdot, hnorm]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ q).mp rfl
    let z : ι → ℝ := fun k ↦ Real.sign (c k)
    refine ⟨z, ?_, ?_⟩
    · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      simpa [z, Real.norm_eq_abs] using abs_sign_le_one' (c k)
    · rw [PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, mul_comm]
      exact sign_mul_self' (c k)
  have hq_top : q ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp1
  have hpqR : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  set M : ℝ := ‖WithLp.toLp q c‖
  have hq_gt1 : 1 < q.toReal := hpqR.symm.lt
  have hq_sub_pos : 0 < q.toReal - 1 := sub_pos.mpr hq_gt1
  have hpq_exp : (q.toReal - 1) * p.toReal = q.toReal := by
    have hconj := hpqR.inv_add_inv_eq_one
    have hp0 : p.toReal ≠ 0 := hpqR.pos.ne'
    have hq0 : q.toReal ≠ 0 := hpqR.symm.pos.ne'
    field_simp at hconj ⊢
    linarith
  let z : ι → ℝ := fun k ↦ Real.sign (c k) * (|c k| / M) ^ (q.toReal - 1)
  have habs_z : ∀ k, |z k| = (|c k| / M) ^ (q.toReal - 1) := fun k ↦ by
    rcases eq_or_ne (c k) 0 with hck | hck
    · simp [z, hck, Real.zero_rpow hq_sub_pos.ne']
    · have hs : |Real.sign (c k)| = 1 := by
        rcases lt_or_gt_of_ne hck with hneg | hpos
        · simp [Real.sign_of_neg hneg]
        · simp [Real.sign_of_pos hpos]
      rw [abs_mul, hs, one_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _)
        hq_pos.le) _)]
  have hsum_q : ∑ k : ι, |c k| ^ q.toReal = M ^ q.toReal := by
    have hnorm_q : M = (∑ k : ι, |c k| ^ q.toReal) ^ (1 / q.toReal) := by
      dsimp [M]
      rw [PiLp.norm_eq_sum hpqR.symm.pos]
      simp [Real.norm_eq_abs]
    rw [hnorm_q, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hpqR.symm.pos.ne', Real.rpow_one]
  refine ⟨z, ?_, ?_⟩
  · rw [PiLp.norm_eq_sum hpqR.pos]
    have hsum_p : ∑ k : ι, ‖z k‖ ^ p.toReal = 1 := by
      calc
        ∑ k : ι, ‖z k‖ ^ p.toReal
            = ∑ k : ι, ((|c k| / M) ^ (q.toReal - 1)) ^ p.toReal := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Real.norm_eq_abs, habs_z k]
        _ = ∑ k : ι, (|c k| / M) ^ q.toReal := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hq_pos.le), hpq_exp]
        _ = ∑ k : ι, |c k| ^ q.toReal / M ^ q.toReal := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              exact Real.div_rpow (abs_nonneg _) hq_pos.le q.toReal
        _ = (∑ k : ι, |c k| ^ q.toReal) / M ^ q.toReal := (Finset.sum_div _ _ _).symm
        _ = 1 := by rw [hsum_q, div_self (Real.rpow_pos_of_pos hq_pos _).ne']
    rw [hsum_p, Real.one_rpow]
  · calc
      dotProduct c z
          = ∑ k : ι, c k * (Real.sign (c k) * (|c k| / M) ^ (q.toReal - 1)) := rfl
      _ = ∑ k : ι, |c k| * (|c k| / M) ^ (q.toReal - 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, mul_comm (c k), sign_mul_self' (c k)]
      _ = ∑ k : ι, |c k| ^ q.toReal / M ^ (q.toReal - 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.div_rpow (abs_nonneg _) hq_pos.le, ← mul_div_assoc]
            congr 1
            rcases eq_or_ne (c k) 0 with hck | hck
            · simp [hck, Real.zero_rpow hpqR.symm.pos.ne', Real.zero_rpow hq_sub_pos.ne']
            · have hpos : 0 < |c k| := abs_pos.mpr hck
              nth_rw 1 [← Real.rpow_one |c k|]
              rw [← Real.rpow_add hpos, add_sub_cancel]
      _ = (∑ k : ι, |c k| ^ q.toReal) / M ^ (q.toReal - 1) := (Finset.sum_div _ _ _).symm
      _ = M ^ q.toReal / M ^ (q.toReal - 1) := by rw [hsum_q]
      _ = M := by
            rw [← Real.rpow_sub hq_pos, sub_sub_cancel, Real.rpow_one]

/-- **Greatest-element characterization of the dual norm**: `‖WithLp.toLp q c‖` is the maximum of
`dotProduct c z` over the closed `ℓ_p` unit ball. -/
theorem isGreatest_dotProduct_unitBall {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] (c : ι → ℝ) :
    IsGreatest {t : ℝ | ∃ z : ι → ℝ, ‖WithLp.toLp p z‖ ≤ 1 ∧ dotProduct c z = t}
      ‖WithLp.toLp q c‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz1, hzc⟩ := exists_dualNorm_attainment p q c
    exact ⟨z, hz1, hzc⟩
  · rintro t ⟨z, hz1, rfl⟩
    calc
      dotProduct c z ≤ |dotProduct c z| := le_abs_self _
      _ ≤ ‖WithLp.toLp q c‖ * ‖WithLp.toLp p z‖ :=
          abs_dotProduct_le_piLp_norm_mul q p c z
      _ ≤ ‖WithLp.toLp q c‖ * 1 :=
          mul_le_mul_of_nonneg_left hz1 (PiLp.norm_nonneg' _)
      _ = ‖WithLp.toLp q c‖ := mul_one _

/-- **Scaled dual-norm inequality equivalence**: for `γ ≥ 0` and `τ : ℝ`,
`(∀ z, ‖WithLp.toLp p z‖ ≤ 1 → γ * dotProduct c z ≤ τ) ↔ γ * ‖WithLp.toLp q c‖ ≤ τ`. -/
theorem forall_unitBall_mul_dotProduct_le_iff {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] (c : ι → ℝ) {γ τ : ℝ} (hγ : 0 ≤ γ) :
    (∀ z : ι → ℝ, ‖WithLp.toLp p z‖ ≤ 1 → γ * dotProduct c z ≤ τ) ↔
      γ * ‖WithLp.toLp q c‖ ≤ τ := by
  constructor
  · intro h
    obtain ⟨z, hz1, hzc⟩ := exists_dualNorm_attainment p q c
    simpa [hzc] using h z hz1
  · intro h z hz1
    have hcz : dotProduct c z ≤ ‖WithLp.toLp q c‖ :=
      (isGreatest_dotProduct_unitBall p q c).2 ⟨z, hz1, rfl⟩
    exact (mul_le_mul_of_nonneg_left hcz hγ).trans h

/-- **Unscaled dual-norm inequality equivalence**: for `τ : ℝ`,
`(∀ z, ‖WithLp.toLp p z‖ ≤ 1 → dotProduct c z ≤ τ) ↔ ‖WithLp.toLp q c‖ ≤ τ`. -/
theorem forall_unitBall_dotProduct_le_iff {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] (c : ι → ℝ) (τ : ℝ) :
    (∀ z : ι → ℝ, ‖WithLp.toLp p z‖ ≤ 1 → dotProduct c z ≤ τ) ↔
      ‖WithLp.toLp q c‖ ≤ τ := by
  simpa using forall_unitBall_mul_dotProduct_le_iff p q c (γ := 1) (τ := τ) zero_le_one

/-- Sharpness of the hypothesis `0 ≤ γ` in `forall_unitBall_mul_dotProduct_le_iff`: for any
nonzero `c : ι → ℝ` and `γ < 0`, the bound `γ * ‖WithLp.toLp q c‖` fails to dominate
`γ * dotProduct c z` over the closed `ℓ_p` unit ball. -/
theorem not_forall_unitBall_mul_dotProduct_le_of_neg {ι : Type*} [Fintype ι] (p q : ℝ≥0∞)
    [p.HolderConjugate q] {c : ι → ℝ} (hc : c ≠ 0) {γ : ℝ} (hγ : γ < 0) :
    ¬ (∀ z : ι → ℝ, ‖WithLp.toLp p z‖ ≤ 1 →
      γ * dotProduct c z ≤ γ * ‖WithLp.toLp q c‖) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_pos : 0 < ‖WithLp.toLp q c‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hc (funext fun i ↦ congrArg (fun v : PiLp q (fun _ : ι ↦ ℝ) ↦ v i) h0)
  intro h
  have h0 : γ * dotProduct c 0 ≤ γ * ‖WithLp.toLp q c‖ := h 0 (by simp)
  have hdot0 : dotProduct c 0 = 0 := by
    rw [dotProduct]
    simp
  rw [hdot0, mul_zero] at h0
  linarith [mul_neg_of_neg_of_pos hγ hq_pos]

end ChanceConstrained
