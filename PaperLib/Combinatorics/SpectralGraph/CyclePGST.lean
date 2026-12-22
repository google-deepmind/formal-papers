/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.PathPGST
import PaperLib.NumberTheory.Cyclotomic.CosineAlgebraic

/-!
# Pretty Good State Transfer on Cycle Graphs

This module establishes the complete characterization of pretty good state transfer (PGST) on finite
cycle graphs `SimpleGraph.cycleGraph n` (`3 ≤ n`) under standard Lean axioms, proving universal
antipodal PGST on dyadic cycles `n = 2 ^ k` (`k ≥ 2`) and ruling out non-antipodal pairs and
non-dyadic cycle lengths via automorphism rigidity, spectral projection parity, and cosine-shift
cancellation.

## Main declarations

- **Universal dyadic cycle PGST**: `SimpleGraph.exists_universal_pgst_seq_cycleGraph_two_pow`.
- **Cycle PGST classification**: `SimpleGraph.hasPrettyGoodStateTransfer_cycleGraph_iff`.
- **Concrete witnesses**: `SimpleGraph.hasPrettyGoodStateTransfer_cycleGraph_eight_zero_four`,
  `SimpleGraph.not_hasPrettyGoodStateTransfer_cycleGraph_six`.

## References

* Hiranmoy Pal, Sarojini Mohapatra, *Quantum pair state transfer on isomorphic branches*,
  arXiv:2402.07078 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Topology

namespace SimpleGraph

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hmul : (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have hsq : (-1 : ℂ) ^ b * (-1 : ℂ) ^ b = 1 := by simp [← pow_add, ← two_mul]
  exact mul_right_cancel₀ (pow_ne_zero b (by norm_num)) (hmul.trans hsq.symm)

private lemma pow_eq_one_of_tendsto_cos_shift {t : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q) {θ₀ : ℝ}
    {ξ : ℂ}
    (ht : ∀ s ∈ Finset.range q, Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
      (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ))) Filter.atTop (𝓝 ξ)) :
    ξ ^ q = 1 := by
  have hprod : Filter.Tendsto (fun m ↦ ∏ s ∈ Finset.range q,
      Complex.exp (Complex.I * (t m : ℂ) *
        (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ)))
      Filter.atTop (𝓝 (ξ ^ q)) := by
    simpa using tendsto_finsetProd (Finset.range q) ht
  have h1 (m : ℕ) : (∏ s ∈ Finset.range q, Complex.exp (Complex.I * (t m : ℂ) *
      (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ))) = 1 := by
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    have hsum0 : ∑ s ∈ Finset.range q,
        (2 * Real.cos (θ₀ + 2 * Real.pi * (s : ℝ) / (q : ℝ)) : ℂ) = 0 := by
      have h0 := Real.sum_two_mul_cos_add_two_pi_mul_div hq θ₀
      have hC := congrArg Complex.ofReal h0
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_zero] using hC
    rw [hsum0, mul_zero, Complex.exp_zero]
  exact tendsto_nhds_unique hprod (by simp_rw [h1]; exact tendsto_const_nhds)

private lemma exp_I_mul_nat_pi (r : ℕ) :
    Complex.exp (Complex.I * (((r : ℝ) * Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ r := by
  rw [show Complex.I * (((r : ℝ) * Real.pi : ℝ) : ℂ) = (r : ℂ) * ((Real.pi : ℂ) * Complex.I) by
    push_cast; ring, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

private lemma tendsto_exp_neg_of_tendsto {t : ℕ → ℝ} {θ : ℝ} {z : ℂ} (hz : z ≠ 0)
    (ht : Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * (θ : ℂ)))
      Filter.atTop (𝓝 z)) :
    Filter.Tendsto (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) * ((-θ : ℝ) : ℂ)))
      Filter.atTop (𝓝 z⁻¹) := by
  have heq (m : ℕ) : Complex.exp (Complex.I * (t m : ℂ) * ((-θ : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (t m : ℂ) * (θ : ℂ)))⁻¹ := by
    push_cast; rw [mul_neg, Complex.exp_neg]
  simp_rw [heq]; exact ht.inv₀ hz

private lemma quantumWalk_mulVec_of_adjMatrix_mulVec' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ} {v : V → ℝ}
    (hv : G.adjMatrix ℝ *ᵥ v = θ • v) (t : ℝ) :
    G.quantumWalk t *ᵥ (fun u ↦ (v u : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) • (fun u ↦ (v u : ℂ)) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [show (fun u : V ↦ (((0 : V → ℝ) u : ℝ) : ℂ)) = 0 by funext; simp]
    simp
  · have hmem : θ ∈ G.spectrumMultiset.toFinset := by
      rw [spectrumMultiset_def]
      by_contra hnot
      have hbot := (G.adjEuclideanEigenspace_eq_bot_iff θ).mpr hnot
      have hx : WithLp.toLp 2 v ∈ G.adjEuclideanEigenspace θ :=
        (G.mem_adjEuclideanEigenspace_iff θ _).mpr hv
      rw [hbot, Submodule.mem_bot] at hx
      exact hv0 (funext fun u ↦ congrArg (fun y : EuclideanSpace ℝ V ↦ y u) hx)
    have hmap_mulVec (μ : ℝ) :
        (G.spectralProj μ).map Complex.ofRealHom *ᵥ (fun u ↦ (v u : ℂ)) =
          fun u ↦ ((G.spectralProj μ *ᵥ v) u : ℂ) := by
      funext u; simp [Matrix.mulVec, dotProduct]
    rw [G.quantumWalk_eq_sum_spectralProj, Matrix.sum_mulVec, Finset.sum_eq_single θ]
    · rw [Matrix.smul_mulVec, hmap_mulVec, G.spectralProj_mulVec_eq_self hv]
    · intro μ _ hne
      rw [Matrix.smul_mulVec, hmap_mulVec, ← G.spectralProj_mulVec_eq_self hv,
        Matrix.mulVec_mulVec, G.spectralProj_mul_spectralProj_of_ne hne, Matrix.zero_mulVec,
        show (fun u : V ↦ (((0 : V → ℝ) u : ℝ) : ℂ)) = 0 by funext; simp, smul_zero]
    · exact fun hnot ↦ absurd hmem hnot

private lemma cycleFourierVec_antipodal {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (r u : Fin n) :
    cycleFourierVec n r ⟨(u.val + n / 2) % n, Nat.mod_lt _ (by omega)⟩ =
      (-1 : ℝ) ^ cycleFourierFreq n r * cycleFourierVec n r u := by
  obtain ⟨m, hm⟩ := heven
  have h2m : n = 2 * m := by omega
  have hm_div : n / 2 = m := by rw [h2m]; omega
  have hnR : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast h2m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift_arg (j : ℕ) : ∃ q : ℤ,
      2 * Real.pi * (j : ℝ) * (((u.val + m) % n : ℕ) : ℝ) / (n : ℝ) =
        (2 * Real.pi * (j : ℝ) * (u.val : ℝ) / (n : ℝ) + (j : ℝ) * Real.pi) +
          (q : ℝ) * (2 * Real.pi) := by
    by_cases hlt : u.val + m < n
    · refine ⟨0, ?_⟩
      rw [Nat.mod_eq_of_lt hlt, hnR]; push_cast; field_simp [hm_ne]; ring
    · refine ⟨-(j : ℤ), ?_⟩
      have hmod : (u.val + m) % n = u.val + m - n := by
        have : u.val + m < 2 * n := by have := u.isLt; omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.cast_sub (by omega), hnR]; push_cast; field_simp [hm_ne]; ring
  rw [cycleFourierVec_apply, cycleFourierVec_apply, cycleFourierFreq_apply, hm_div]
  split_ifs with hr
  · obtain ⟨q, hq⟩ := hshift_arg r.val
    rw [cycleCosVec_apply, cycleCosVec_apply, hq, Real.cos_add_int_mul_two_pi,
      Real.cos_add_nat_mul_pi, mul_comm]
  · obtain ⟨q, hq⟩ := hshift_arg (n - r.val)
    rw [cycleSinVec_apply, cycleSinVec_apply, hq, Real.sin_add_int_mul_two_pi,
      Real.sin_add_nat_mul_pi, mul_comm]

private lemma tendsto_quantumWalk_cycleGraph_of_mode {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    {γ : ℂ} {t : ℕ → ℝ}
    (hmode : ∀ r : Fin n, Filter.Tendsto
      (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
        ((2 * Real.cos (2 * Real.pi * (cycleFourierFreq n r : ℝ) / (n : ℝ)) : ℝ) : ℂ)))
      Filter.atTop (𝓝 (γ * (-1 : ℂ) ^ cycleFourierFreq n r))) :
    Filter.Tendsto (fun m ↦ (cycleGraph n).quantumWalk (t m)) Filter.atTop
      (𝓝 (γ • Matrix.of fun u v : Fin n ↦ if (u.val + n / 2) % n = v.val then 1 else 0)) := by
  let bR : Fin n → Fin n → ℝ := fun r u ↦ cycleFourierBasis n r u
  let bC : Fin n → Fin n → ℂ := fun r u ↦ (bR r u : ℂ)
  have hev_basis (r : Fin n) :
      (cycleGraph n).adjMatrix ℝ *ᵥ bR r =
        (2 * Real.cos (2 * Real.pi * (cycleFourierFreq n r : ℝ) / (n : ℝ))) • bR r := by
    have hvec : ⇑(cycleFourierBasis n r) = bR r := funext fun _ ↦ rfl
    rw [← hvec]
    let sc : ℝ := if r.val = 0 ∨ 2 * r.val = n then
      1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))
    have hbas : ⇑(cycleFourierBasis n r) = sc • ⇑(cycleFourierVec n r) := by
      have h := congrArg WithLp.ofLp (cycleFourierBasis_apply n r)
      simpa only [WithLp.ofLp_smul] using h
    rw [hbas, Matrix.mulVec_smul, adjMatrix_mulVec_cycleFourierVec hn r, smul_comm]
  have hsingle (v w : Fin n) : (if w = v then (1 : ℝ) else 0) = ∑ r : Fin n, bR r v * bR r w := by
    let ev : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single v (1 : ℝ))
    let ew : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single w (1 : ℝ))
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x ew)
      ((cycleFourierBasis n).sum_repr' ev).symm
    rw [sum_inner] at h
    have hlhs : inner ℝ ev ew = if w = v then (1 : ℝ) else 0 := by
      simp only [ev, ew, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct]
      rw [Finset.sum_eq_single w]
      · by_cases hwv : w = v <;> simp [hwv]
      · intro x _ hxw; simp [Pi.single_eq_of_ne hxw]
      · exact fun h0 ↦ absurd (Finset.mem_univ w) h0
    rw [← hlhs, h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_smul_left]
    have hrv : inner ℝ (cycleFourierBasis n r) ev = bR r v := by
      change inner ℝ (WithLp.toLp 2 (bR r)) (WithLp.toLp 2 (Pi.single v 1)) = bR r v
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct, Pi.single_apply]
    have hrw : inner ℝ (cycleFourierBasis n r) ew = bR r w := by
      change inner ℝ (WithLp.toLp 2 (bR r)) (WithLp.toLp 2 (Pi.single w 1)) = bR r w
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct, Pi.single_apply]
    rw [hrv, hrw]
  refine tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ ?_
  let u' : Fin n := ⟨(u.val + n / 2) % n, Nat.mod_lt _ (by omega)⟩
  have hwalk (m : ℕ) : (cycleGraph n).quantumWalk (t m) u v =
      ∑ r : Fin n, Complex.exp (Complex.I * (t m : ℂ) *
        ((2 * Real.cos (2 * Real.pi * (cycleFourierFreq n r : ℝ) / (n : ℝ)) : ℝ) : ℂ)) *
        bC r v * bC r u := by
    have hcol : (Pi.single v (1 : ℂ) : Fin n → ℂ) = ∑ r : Fin n, bC r v • bC r := by
      funext w
      have hw := congrArg Complex.ofReal (hsingle v w)
      rw [Complex.ofReal_sum] at hw
      have hsum_apply : (∑ r : Fin n, bC r v • bC r) w =
          ∑ r : Fin n, ((bR r v * bR r w : ℝ) : ℂ) := by
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ by simp [bC, Pi.smul_apply]
      have hlhs : (Pi.single v (1 : ℂ) : Fin n → ℂ) w =
          (((if w = v then (1 : ℝ) else 0) : ℝ) : ℂ) := by
        by_cases hwv : w = v <;> simp [hwv]
      rw [hlhs, hsum_apply, ← hw]
    rw [show (cycleGraph n).quantumWalk (t m) u v =
        ((cycleGraph n).quantumWalk (t m) *ᵥ Pi.single v 1) u by simp,
      hcol, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mulVec_smul, quantumWalk_mulVec_of_adjMatrix_mulVec' (cycleGraph n) (hev_basis r)]
    simp only [bC, Pi.smul_apply, smul_eq_mul]; ring
  have hantip : (γ • Matrix.of fun x y : Fin n ↦
        if (x.val + n / 2) % n = y.val then (1 : ℂ) else 0) u v =
      ∑ r : Fin n, (γ * (-1 : ℂ) ^ cycleFourierFreq n r) * bC r v * bC r u := by
    have hbu' (r : Fin n) : bR r u' = (-1 : ℝ) ^ cycleFourierFreq n r * bR r u := by
      change cycleFourierBasis n r u' = (-1 : ℝ) ^ cycleFourierFreq n r * cycleFourierBasis n r u
      rw [cycleFourierBasis_apply]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [cycleFourierVec_antipodal hn heven r u]; ring
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      show ((u.val + n / 2) % n = v.val) ↔ u' = v by simp [u', Fin.ext_iff]]
    have h1 := congrArg (fun x : ℝ ↦ γ * (x : ℂ)) (hsingle v u')
    have hlhs : γ * (if u' = v then (1 : ℂ) else 0) =
        γ * (((if u' = v then (1 : ℝ) else 0) : ℝ) : ℂ) := by split_ifs <;> simp
    rw [hlhs, h1, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hbu' r]; dsimp [bC]; push_cast; ring
  rw [funext hwalk, hantip]
  exact tendsto_finsetSum _ fun r _ ↦ ((hmode r).mul_const _).mul_const _

/-- **Universal antipodal pretty good state transfer on dyadic cycle graphs**: for every `k ≥ 2`,
there exist a phase `γ : ℂ` (`‖γ‖ = 1`) and a time sequence `t : ℕ → ℝ` tending to `+∞` along
which the transition matrix `(cycleGraph (2 ^ k)).quantumWalk (t m)` converges to `γ` times the
antipodal permutation matrix. -/
theorem exists_universal_pgst_seq_cycleGraph_two_pow {k : ℕ} (hk : 2 ≤ k) :
    ∃ γ : ℂ, ∃ t : ℕ → ℝ, ‖γ‖ = 1 ∧ Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun m ↦ (cycleGraph (2 ^ k)).quantumWalk (t m)) Filter.atTop
        (𝓝 (γ • Matrix.of fun u v : Fin (2 ^ k) ↦
          if (u.val + 2 ^ k / 2) % 2 ^ k = v.val then 1 else 0)) := by
  have hn3 : 3 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
  have heven : Even (2 ^ k) := ⟨2 ^ (k - 1), by
    cases k with | zero => omega | succ k' => simp [pow_succ']; ring⟩
  rcases eq_or_lt_of_le hk with rfl | hk3
  · refine ⟨-1, fun m : ℕ ↦ Real.pi / 2 + 2 * Real.pi * (m : ℝ), by simp,
      tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)),
      tendsto_quantumWalk_cycleGraph_of_mode hn3 heven fun r ↦ ?_⟩
    have hf_le : cycleFourierFreq (2 ^ 2) r ≤ 2 := by
      have := two_mul_cycleFourierFreq_le r; omega
    have hf_cases : cycleFourierFreq (2 ^ 2) r = 0 ∨ cycleFourierFreq (2 ^ 2) r = 1 ∨
        cycleFourierFreq (2 ^ 2) r = 2 := by omega
    rcases hf_cases with hf | hf | hf <;> rw [hf]
    · simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one, pow_zero]
      have hconst (m : ℕ) :
          Complex.exp (Complex.I * ((Real.pi / 2 + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
            ((2 : ℝ) : ℂ)) = -1 := by
        rw [show Complex.I * ((Real.pi / 2 + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * ((2 : ℝ) : ℂ) =
            (Real.pi : ℂ) * Complex.I + ((2 * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp_rw [hconst]
      exact tendsto_const_nhds
    · have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 ^ 2 : ℕ) : ℝ) = Real.pi / 2 := by
        push_cast; ring
      simp only [harg, Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
        pow_one, mul_neg_one, neg_neg]
      exact tendsto_const_nhds
    · have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / ((2 ^ 2 : ℕ) : ℝ) = Real.pi := by
        push_cast; ring
      rw [harg, Real.cos_pi, mul_neg_one, show (-1 : ℂ) * (-1 : ℂ) ^ 2 = -1 by norm_num]
      have hconst (m : ℕ) :
          Complex.exp (Complex.I * ((Real.pi / 2 + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
            ((-2 : ℝ) : ℂ)) = -1 := by
        rw [show Complex.I * ((Real.pi / 2 + 2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * ((-2 : ℝ) : ℂ) =
            -((Real.pi : ℂ) * Complex.I) + ((-(2 * m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I,
          Complex.exp_int_mul_two_pi_mul_I, inv_neg, inv_one, mul_one]
      simp_rw [hconst]
      exact tendsto_const_nhds
  · obtain ⟨t, ht_top, ht⟩ := Real.exists_seq_tendsto_exp_of_linearIndependent
      (Real.linearIndependent_two_mul_cos_pi_div_two_pow_fin (k := k - 1) (by omega))
      (fun j ↦ (j.val : ℝ) * Real.pi)
    refine ⟨1, t, by simp, ht_top, tendsto_quantumWalk_cycleGraph_of_mode hn3 heven fun r ↦ ?_⟩
    rw [one_mul]
    set f : ℕ := cycleFourierFreq (2 ^ k) r
    have hf_le : f ≤ 2 ^ (k - 1) := by
      have h2f := two_mul_cycleFourierFreq_le r
      have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
        cases k with | zero => omega | succ k' => simp [pow_succ']
      omega
    have hcos_eq : 2 * Real.cos (2 * Real.pi * (f : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
        2 * Real.cos ((f : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ)) := by
      congr 2
      have hpow : ((2 ^ k : ℕ) : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
        cases k with | zero => omega | succ k' => simp [pow_succ']
      rw [hpow]; field_simp [pow_ne_zero (k - 1) (two_ne_zero' ℝ)]
    rw [hcos_eq]
    have hmid_eq : k - 1 - 1 = k - 2 := by omega
    rcases lt_trichotomy f (2 ^ (k - 2)) with hlt | heq | hgt
    · have hj := ht ⟨f, hmid_eq ▸ hlt⟩
      dsimp only at hj
      rwa [exp_I_mul_nat_pi f] at hj
    · rw [heq]
      have h0 : 2 * Real.cos (((2 ^ (k - 2) : ℕ) : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ)) = 0 := by
        have hpow : (2 ^ (k - 1) : ℝ) = 2 * (2 ^ (k - 2) : ℝ) := by
          have hk1 : k - 1 = (k - 2) + 1 := by omega
          rw [hk1, pow_succ']
        have harg : ((2 ^ (k - 2) : ℕ) : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ) = Real.pi / 2 := by
          push_cast; rw [hpow]; field_simp [pow_ne_zero (k - 2) (two_ne_zero' ℝ)]
        rw [harg, Real.cos_pi_div_two, mul_zero]
      have hev : Even (2 ^ (k - 2)) := ⟨2 ^ (k - 3), by
        have hk2 : k - 2 = (k - 3) + 1 := by omega
        rw [hk2, pow_succ']; ring⟩
      rw [h0, hev.neg_one_pow]; simp
    · let f' : ℕ := 2 ^ (k - 1) - f
      have hf'_lt : f' < 2 ^ (k - 2) := by
        have h2 : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
          have hk1 : k - 1 = (k - 2) + 1 := by omega
          rw [hk1, pow_succ']
        omega
      have hneg : 2 * Real.cos ((f : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ)) =
          -(2 * Real.cos ((f' : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ))) := by
        have hfR : (f : ℝ) = (2 ^ (k - 1) : ℝ) - (f' : ℝ) := by
          rw [show f = 2 ^ (k - 1) - f' by omega, Nat.cast_sub (by omega), Nat.cast_pow,
            Nat.cast_ofNat]
        rw [hfR, show ((2 ^ (k - 1) : ℝ) - (f' : ℝ)) * Real.pi / (2 ^ (k - 1) : ℝ) =
            Real.pi - (f' : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ) by
          field_simp [pow_ne_zero (k - 1) (two_ne_zero' ℝ)], Real.cos_pi_sub]; ring
      have ht_f' : Filter.Tendsto
          (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
            ((2 * Real.cos ((f' : ℝ) * Real.pi / (2 ^ (k - 1) : ℝ)) : ℝ) : ℂ)))
          Filter.atTop (𝓝 ((-1 : ℂ) ^ f')) := by
        have hj := ht ⟨f', hmid_eq ▸ hf'_lt⟩
        dsimp only at hj
        rwa [exp_I_mul_nat_pi f'] at hj
      have ht_neg := tendsto_exp_neg_of_tendsto (pow_ne_zero f' (by norm_num)) ht_f'
      have hinv : ((-1 : ℂ) ^ f')⁻¹ = (-1 : ℂ) ^ f := by
        have hsq : ((-1 : ℂ) ^ f') * ((-1 : ℂ) ^ f') = 1 := by simp [← pow_add, ← two_mul]
        rw [inv_eq_of_mul_eq_one_right hsq]
        refine neg_one_pow_eq_of_even_add ⟨2 ^ (k - 2), ?_⟩
        have hk1 : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ']; ring
        omega
      rwa [hneg, ← hinv]

private def cycleReflIso {n : ℕ} [NeZero n] (u : Fin n) : cycleGraph n ≃g cycleGraph n :=
  { toEquiv := { toFun := fun x ↦ u + u - x
                 invFun := fun x ↦ u + u - x
                 left_inv := fun x ↦ sub_sub_cancel (u + u) x
                 right_inv := fun x ↦ sub_sub_cancel (u + u) x }
    map_rel_iff' := by
      intro x y; simp only [Equiv.coe_fn_mk, cycleGraph_adj']
      rw [show u + u - x - (u + u - y) = y - x by abel,
        show u + u - y - (u + u - x) = x - y by abel, or_comm] }

private lemma cycleReflIso_apply {n : ℕ} [NeZero n] (u x : Fin n) :
    cycleReflIso u x = u + u - x := rfl

private def cycleShiftAddIso {n : ℕ} [NeZero n] (s : Fin n) : cycleGraph n ≃g cycleGraph n :=
  { toEquiv := { toFun := fun x ↦ x + s
                 invFun := fun x ↦ x - s
                 left_inv := fun x ↦ by simp
                 right_inv := fun x ↦ by simp }
    map_rel_iff' := by
      intro x y; simp only [Equiv.coe_fn_mk, cycleGraph_adj']
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] }

private lemma cycleShiftAddIso_apply {n : ℕ} [NeZero n] (s x : Fin n) :
    cycleShiftAddIso s x = x + s := rfl

private lemma tendsto_exp_nat_cos_of_hasPGSTWith_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) {u v : Fin n} (hv : (u.val + n / 2) % n = v.val) {γ : ℂ} {t : ℕ → ℝ}
    (h : (cycleGraph n).HasPGSTWith u v γ t) (j : ℕ) :
    Filter.Tendsto
      (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
        ((2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) : ℝ) : ℂ)))
      Filter.atTop (𝓝 (if Even j then γ else -γ)) := by
  have hsuff : ∀ r : ℕ, 2 * r ≤ n →
      Filter.Tendsto
        (fun m ↦ Complex.exp (Complex.I * (t m : ℂ) *
          ((2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) : ℝ) : ℂ)))
        Filter.atTop (𝓝 (if Even r then γ else -γ)) := by
    intro r hr
    set θ : ℝ := 2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ))
    have hθ_mem : θ ∈ (cycleGraph n).eigenvalueSupport u := by
      rw [(cycleGraph n).mem_eigenvalueSupport_iff_spectralProj_diag_pos]
      have : NeZero n := ⟨by omega⟩
      have hconst_diag : ∀ w : Fin n,
          (cycleGraph n).spectralProj θ w w = (cycleGraph n).spectralProj θ 0 0 := fun w ↦ by
        have hiso := (cycleShiftAddIso w).spectralProj_apply θ 0 0
        rw [cycleShiftAddIso_apply, zero_add] at hiso
        exact hiso
      have htr : ((cycleGraph n).spectralProj θ).trace =
          (n : ℝ) * (cycleGraph n).spectralProj θ u u := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, hconst_diag, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hroots : θ ∈ ((cycleGraph n).adjMatrix ℝ).charpoly.roots :=
        (mem_roots_charpoly_cycleGraph_iff hn θ).mpr ⟨r, hr, rfl⟩
      have hcnt_pos : (0 : ℝ) < (((cycleGraph n).adjMatrix ℝ).charpoly.roots.count θ : ℝ) := by
        exact_mod_cast Multiset.count_pos.mpr hroots
      rw [(cycleGraph n).trace_spectralProj_eq_count_roots] at htr
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    have hproj_antip :
        (cycleGraph n).spectralProj θ u v = (-1 : ℝ) ^ r * (cycleGraph n).spectralProj θ u u := by
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 ((cycleGraph n).spectralProj θ *ᵥ Pi.single u 1)
      have hw_mem : w ∈ (cycleGraph n).adjEuclideanEigenspace θ :=
        ((cycleGraph n).mem_adjEuclideanEigenspace_iff θ w).mpr
          ((cycleGraph n).spectralProj_mulVec_eq_smul θ _)
      rw [adjEuclideanEigenspace_cycleGraph_eq_span hn θ] at hw_mem
      have hv_eq : v = ⟨(u.val + n / 2) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hv.symm
      have hspan_prop : ∀ x ∈ Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) | ∃ k : Fin n,
          2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) = θ ∧
            cycleFourierVec n k = x},
          x v = (-1 : ℝ) ^ r * x u := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
          simp only [WithLp.ofLp_add, Pi.add_apply, ha, hb]; ring)
          (fun c a _ ha ↦ by
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ha]; ring) hx
        rintro _ ⟨k, hk_θ, rfl⟩
        have hfreq_eq : cycleFourierFreq n k = r := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hmem_Icc : ∀ m : ℕ, 2 * m ≤ n →
              2 * Real.pi * (m : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun m hm ↦
            ⟨by positivity, (div_le_iff₀ hn_pos).mpr (by
              have : (2 : ℝ) * (m : ℝ) ≤ n := by exact_mod_cast hm
              nlinarith [Real.pi_pos])⟩
          have hcos_eq_k : Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) =
              Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) := by
            have hk_θ' : 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) =
                2 * Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) := hk_θ
            linarith
          have hinj := Real.strictAntiOn_cos.injOn
            (hmem_Icc _ (two_mul_cycleFourierFreq_le k)) (hmem_Icc r hr) hcos_eq_k
          have hmul := congrArg (· * (n : ℝ)) hinj
          rw [div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at hmul
          exact Nat.cast_injective (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hmul)
        rw [hv_eq, cycleFourierVec_antipodal hn heven k u, hfreq_eq]
      have hw_rel := hspan_prop w hw_mem
      have hwu : w u = (cycleGraph n).spectralProj θ u u := by simp [w]
      have hwv : w v = (cycleGraph n).spectralProj θ u v := by
        simp only [w, Matrix.mulVec_single_one, Matrix.col_apply]
        exact ((cycleGraph n).spectralProj_isSymm θ).apply u v
      rw [hwu, hwv] at hw_rel; exact hw_rel
    by_cases hev_r : Even r
    · simp only [hev_r, ↓reduceIte]
      refine h.tendsto_exp_of_spectralProj_apply_eq hθ_mem ?_
      rw [hproj_antip, hev_r.neg_one_pow, one_mul]
    · simp only [hev_r, ↓reduceIte]
      refine h.tendsto_exp_of_spectralProj_apply_eq_neg hθ_mem ?_
      rw [hproj_antip, (Nat.not_even_iff_odd.mp hev_r).neg_one_pow, neg_one_mul]
  let q₀ : ℕ := j / n
  let r₀ : ℕ := j % n
  have hr₀_lt : r₀ < n := Nat.mod_lt j (by omega)
  have hdiv : j = r₀ + n * q₀ := (Nat.mod_add_div j n).symm
  have hcos₀ : Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (r₀ : ℝ) / (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjR : (j : ℝ) = (r₀ : ℝ) + (n : ℝ) * (q₀ : ℝ) := by
      (conv_lhs => rw [hdiv]); push_cast; ring
    rw [show 2 * Real.pi * (j : ℝ) / (n : ℝ) =
        2 * Real.pi * (r₀ : ℝ) / (n : ℝ) + (q₀ : ℤ) * (2 * Real.pi) by
      rw [hjR]; push_cast; field_simp [hn_ne], Real.cos_add_int_mul_two_pi]
  have hev₀ : Even j ↔ Even r₀ := by
    (conv_lhs => rw [hdiv]); rw [Nat.even_add]; simp [heven.mul_right q₀]
  rw [hcos₀, show (if Even j then γ else -γ) = (if Even r₀ then γ else -γ) by simp [hev₀]]
  by_cases hr₀_le : 2 * r₀ ≤ n
  · exact hsuff r₀ hr₀_le
  · let r₁ : ℕ := n - r₀
    have hcos₁ : Real.cos (2 * Real.pi * (r₀ : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi * (r₁ : ℝ) / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrR : (r₀ : ℝ) = (n : ℝ) - (r₁ : ℝ) := by
        rw [show r₀ = n - r₁ by omega, Nat.cast_sub (by omega)]
      rw [show 2 * Real.pi * (r₀ : ℝ) / (n : ℝ) =
          -(2 * Real.pi * (r₁ : ℝ) / (n : ℝ)) + (1 : ℤ) * (2 * Real.pi) by
        rw [hrR]; push_cast; field_simp [hn_ne]; ring, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hev₁ : Even r₀ ↔ Even r₁ := by
      obtain ⟨m, hm⟩ := heven
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨m - a, by omega⟩, fun ⟨a, ha⟩ ↦ ⟨m - a, by omega⟩⟩
    rw [hcos₁, show (if Even r₀ then γ else -γ) = (if Even r₁ then γ else -γ) by simp [hev₁]]
    exact hsuff r₁ (by omega)

/-- **Pal–Bhattacharjya characterization of pretty good state transfer on cycle graphs**:
for `n ≥ 3`, `SimpleGraph.cycleGraph n` exhibits pretty good state transfer between vertices `u`
and `v` if and only if `n = 2 ^ k` for some `k ≥ 2` and `v` is the antipodal vertex
`(u + n / 2) % n`. -/
theorem hasPrettyGoodStateTransfer_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).HasPrettyGoodStateTransfer u v ↔
      ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k ∧ (u.val + n / 2) % n = v.val := by
  constructor
  · intro h
    have : NeZero n := ⟨by omega⟩
    have hrefl_v : cycleReflIso u v = v :=
      h.aut_eq_of_eq (cycleReflIso u) (by rw [cycleReflIso_apply]; abel)
    rw [cycleReflIso_apply] at hrefl_v
    rw [hasPrettyGoodStateTransfer_def] at h
    obtain ⟨γ, t, hpgst⟩ := h
    have huv : u ≠ v := (hasPGSTWith_def _ _ _ _ _).mp hpgst |>.1
    let d : Fin n := v - u
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr huv.symm
    have hd_pos : 1 ≤ d.val := Nat.pos_of_ne_zero fun h0 ↦ hd_ne (Fin.ext h0)
    have h2d_zero : d + d = 0 := by
      have hv_eq : u + u = v + v := eq_add_of_sub_eq hrefl_v
      dsimp [d]
      calc (v - u) + (v - u) = (v + v) - (u + u) := by abel
        _ = (u + u) - (u + u) := by rw [hv_eq]
        _ = 0 := sub_self _
    have h2d_val : (d.val + d.val) % n = 0 := by
      simpa [Fin.val_add] using congrArg Fin.val h2d_zero
    have h2d_eq_n : d.val + d.val = n := by
      have hd_lt := d.isLt
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h2d_val
      have hc1 : c = 1 := by nlinarith
      rw [hc, hc1, mul_one]
    have heven : Even n := ⟨d.val, h2d_eq_n.symm⟩
    have hv_antip : (u.val + n / 2) % n = v.val := by
      have hud : u + d = v := by dsimp [d]; abel
      have hd_half : d.val = n / 2 := by omega
      simpa [Fin.val_add, hd_half] using congrArg Fin.val hud
    obtain ⟨k, m, hm_odd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
    by_cases hm1 : m = 1
    · rw [hm1, mul_one] at hnm
      have hk2 : 2 ≤ k := by
        have hn4 : 4 ≤ n := by obtain ⟨r, hr⟩ := heven; omega
        rw [hnm] at hn4
        by_contra hlt2; have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> omega
      exact ⟨k, hk2, hnm, hv_antip⟩
    · exfalso
      let p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hp_dvd_m : p ∣ m := m.minFac_dvd
      have hp_odd : Odd p := hm_odd.of_dvd_nat hp_dvd_m
      have hp_dvd_n : p ∣ n := hnm ▸ dvd_mul_of_dvd_right hp_dvd_m (2 ^ k)
      let M : ℕ := n / p
      have hpM : p * M = n := Nat.mul_div_cancel' hp_dvd_n
      have hM_even : Even M :=
        (Nat.even_mul.mp (hpM.symm ▸ heven)).resolve_left (Nat.not_even_iff_odd.mpr hp_odd)
      have hpow_eq : ∀ r : ℕ, (if Even r then γ else -γ) ^ p = 1 := fun r ↦ by
        refine pow_eq_one_of_tendsto_cos_shift hp.two_le (t := t)
          (θ₀ := 2 * Real.pi * (r : ℝ) / (n : ℝ)) fun s _ ↦ ?_
        have hM_ne : (M : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd_n) hp.pos).ne'
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
        have hnR : (n : ℝ) = (p : ℝ) * (M : ℝ) := by exact_mod_cast hpM.symm
        have harg : 2 * Real.pi * (r : ℝ) / (n : ℝ) + 2 * Real.pi * (s : ℝ) / (p : ℝ) =
            2 * Real.pi * ((r + M * s : ℕ) : ℝ) / (n : ℝ) := by
          rw [hnR]; push_cast; field_simp [hp_ne, hM_ne]
        have hev_s : Even (r + M * s) ↔ Even r := by
          rw [Nat.even_add]; simp [hM_even.mul_right s]
        have ht_s :=
          tendsto_exp_nat_cos_of_hasPGSTWith_cycleGraph hn heven hv_antip hpgst (r + M * s)
        simp only [hev_s] at ht_s
        simpa only [harg, Complex.ofReal_mul, Complex.ofReal_ofNat] using ht_s
      have h0 := hpow_eq 0
      have h1 := hpow_eq 1
      simp only [Even.zero, ↓reduceIte] at h0
      have hnot_ev1 : ¬ Even (1 : ℕ) := by decide
      simp only [hnot_ev1, ↓reduceIte, hp_odd.neg_pow, h0] at h1
      norm_num at h1
  · rintro ⟨k, hk2, hnk, hv⟩
    subst hnk
    obtain ⟨γ, t, hγ, _, htend⟩ := exists_universal_pgst_seq_cycleGraph_two_pow hk2
    have h4 : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk2)
    have huv : u ≠ v := fun heq ↦ by
      subst heq
      have hpos : 0 < 2 ^ k / 2 := by omega
      have hlt : 2 ^ k / 2 < 2 ^ k := Nat.div_lt_self (by omega) (by omega)
      have hu_lt := u.isLt
      by_cases hsum : u.val + 2 ^ k / 2 < 2 ^ k
      · rw [Nat.mod_eq_of_lt hsum] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hentry := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp htend) u)) v
    simp only [Matrix.smul_apply, Matrix.of_apply, hv, ↓reduceIte, smul_eq_mul, mul_one] at hentry
    rw [hasPrettyGoodStateTransfer_def]
    exact ⟨γ, t, (hasPGSTWith_def _ _ _ _ _).mpr ⟨huv, hγ, hentry⟩⟩

/-- Antipodal vertices `0` and `4` of `SimpleGraph.cycleGraph 8` (`n = 2 ^ 3`) exhibit pretty good
state transfer. -/
theorem hasPrettyGoodStateTransfer_cycleGraph_eight_zero_four :
    (cycleGraph 8).HasPrettyGoodStateTransfer 0 4 := by
  rw [hasPrettyGoodStateTransfer_cycleGraph_iff (by omega)]
  exact ⟨3, by omega, by norm_num, by decide⟩

/-- `SimpleGraph.cycleGraph 6` admits no pretty good state transfer between any pair of vertices.
-/
theorem not_hasPrettyGoodStateTransfer_cycleGraph_six (u v : Fin 6) :
    ¬ (cycleGraph 6).HasPrettyGoodStateTransfer u v := by
  rw [hasPrettyGoodStateTransfer_cycleGraph_iff (by omega)]
  rintro ⟨k, hk2, h6, _⟩
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · norm_num at h6
  · have h8 : 8 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk3)
    omega

end SimpleGraph
