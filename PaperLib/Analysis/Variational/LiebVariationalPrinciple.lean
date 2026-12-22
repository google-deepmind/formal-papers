/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LiebThirring.AtomicHamiltonian
public import PaperLib.Analysis.LiebThirring.HartreeFockMuller

import PaperLib.Analysis.LiebThirring.CoulombExchange
import PaperLib.Analysis.LiebThirring.DensityMatrix
import PaperLib.Analysis.Variational.FiniteRankEnergy
import PaperLib.Analysis.Variational.SlaterCondon
import PaperLib.Analysis.Variational.SmoothOrbitalApproximation
import PaperLib.Analysis.Variational.SpatialOrbitalPadding
import PaperLib.Analysis.LiebThirring.SpinDensityMatrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lieb's Variational Principle for Neutral Atoms

This module proves **Lieb's Variational Principle (1981)** unconditionally under standard Lean
axioms: for every spin multiplicity $q \ge 1$ and nuclear charge $Z \in \mathbb{N}$, the neutral
atomic quantum ground state energy is bounded above by the neutral Hartree–Fock ground state energy
over the full convex set $\mathfrak{Q}_Z$ of admissible one-body density matrices with
$0 \le \gamma \le 1$ and $\mathrm{tr}(\gamma) \le Z$:
$$E_{\mathrm{Q}}(q, Z) \le E_{\mathrm{HF}}(q, Z).$$

## Proof architecture

1. **Finite-rank spectral truncation**: every $\gamma \in \mathfrak{Q}_Z$ with spectral
   decomposition $\gamma = \sum_{n=0}^{\infty} \lambda_n |\xi_n\rangle\langle\xi_n|$ is
   approximated in $\mathcal{E}_Z^{\mathrm{HF}}$ from above by its finite-rank truncations
   $\gamma_M = \sum_{n < M} \lambda_n |\xi_n\rangle\langle\xi_n|$, using monotone bounds for
   kinetic and direct Coulomb energies, dominated convergence for nuclear attraction, and monotone
   convergence of ball-localized spectral sums (`exchangeEnergyENorm_eq_ballIndicator_lintegral`)
   for exchange energy.
2. **Lieb's concavity / pure-projection reduction** (`exists_finset_quadratic_le`): for any
   finite-rank $\gamma_M$ with $0 \le \lambda_i \le 1$ and $\sum_i \lambda_i \le Z$, the
   Hartree–Fock functional is quadratic in the occupation numbers $\lambda_i$ with vanishing
   diagonal $Q_{i,i} = 0$ and nonnegative off-diagonal $Q_{i,j} = \frac{1}{2}(J_{i,j} - K_{i,j})
   \ge 0$, so strong induction on the number of fractional occupations produces a projection of
   rank $k \le Z$ with no larger Hartree–Fock energy.
3. **Smooth $W^{1,2}$ approximation**: `exists_smooth_orthonormal_approx_hartreeFockEnergy`
   approximates the rank-$k$ projection by smooth compactly supported orthonormal orbitals.
4. **Spatial-infinity bump padding**: `exists_padded_smooth_orthonormal_hartreeFockEnergy` appends
   $Z - k$ localized bumps at spatial infinity to reach rank $Z$ with arbitrarily small energy
   increase.
5. **Slater–Condon Rayleigh–Ritz upper bound**:
   `atomicGroundStateEnergy_le_hartreeFockEnergy_of_smooth_orthonormal` bounds
   $E_{\mathrm{Q}}(q, Z)$ above by the Hartree–Fock energy of the rank-$Z$ smooth orthonormal
   Slater determinant.

## Main declarations

* `PaperLib.LiebThirring.atomicGroundStateEnergy_le_hartreeFockGroundStateEnergy`:
  Lieb's variational principle $E_{\mathrm{Q}}(q, Z) \le E_{\mathrm{HF}}(q, Z)$ for all $q \ge 1$
  and $Z \in \mathbb{N}$.

## References

* E. H. Lieb, *Variational principle for many-fermion systems*, Phys. Rev. Lett. **46** (1981),
  457–459.
* V. Bach, *Accuracy of mean field approximations for atoms and molecules*, Comm. Math. Phys.
  **155** (1993), 295–310.
* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.LiebThirring

open _root_.LiebThirring

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev W12 : Type := TauCeti.W12Complex (volume : Measure R3) ⊤

/-! ### 1. Lieb's Concavity / Pure-Projection Reduction on Finite Occupation Vectors -/

section ConcavityReduction

private def hfQuad {M : ℕ} (L : Fin M → ℝ) (Q : Fin M → Fin M → ℝ) (a : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, L i * a i) + ∑ i : Fin M, ∑ j : Fin M, Q i j * a i * a j

private lemma hfQuad_update_affine {M : ℕ} (L : Fin M → ℝ) (Q : Fin M → Fin M → ℝ)
    (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_diag : ∀ i, Q i i = 0)
    (a : Fin M → ℝ) (i₀ : Fin M) (t : ℝ) :
    hfQuad L Q (Function.update a i₀ t) =
      (1 - t) * hfQuad L Q (Function.update a i₀ 0) +
        t * hfQuad L Q (Function.update a i₀ 1) := by
  let a0 := Function.update a i₀ 0
  let a1 := Function.update a i₀ 1
  let at_ := Function.update a i₀ t
  have hlin : (∑ i : Fin M, L i * at_ i) =
      (1 - t) * (∑ i : Fin M, L i * a0 i) + t * (∑ i : Fin M, L i * a1 i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp only [at_, a0, a1, Function.update_self]; ring
    · simp only [at_, a0, a1, Function.update_of_ne hi]; ring
  have hquad : (∑ i : Fin M, ∑ j : Fin M, Q i j * at_ i * at_ j) =
      (1 - t) * (∑ i : Fin M, ∑ j : Fin M, Q i j * a0 i * a0 j) +
        t * (∑ i : Fin M, ∑ j : Fin M, Q i j * a1 i * a1 j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : i = i₀
    · by_cases hj : j = i₀
      · subst hi; subst hj; simp [hQ_diag]
      · subst hi; simp only [at_, a0, a1, Function.update_self, Function.update_of_ne hj]; ring
    · by_cases hj : j = i₀
      · subst hj; simp only [at_, a0, a1, Function.update_self, Function.update_of_ne hi]; ring
      · simp only [at_, a0, a1, Function.update_of_ne hi, Function.update_of_ne hj]; ring
  have _ := hQ_symm
  dsimp only [hfQuad]
  linarith

private lemma hfQuad_two_move {M : ℕ} (L : Fin M → ℝ) (Q : Fin M → Fin M → ℝ)
    (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_diag : ∀ i, Q i i = 0)
    (a : Fin M → ℝ) {i₀ j₀ : Fin M} (hij : i₀ ≠ j₀) (t : ℝ) :
    let b : Fin M → ℝ := fun k ↦ if k = i₀ then a i₀ + t else if k = j₀ then a j₀ - t else a k
    hfQuad L Q b =
      hfQuad L Q a +
        t * (L i₀ - L j₀ + 2 * ∑ k : Fin M, (Q i₀ k - Q j₀ k) * a k) -
        2 * Q i₀ j₀ * t ^ 2 := by
  intro b
  let δ : Fin M → ℝ := fun k ↦ if k = i₀ then t else if k = j₀ then -t else 0
  have hb_eq (k : Fin M) : b k = a k + δ k := by
    dsimp only [b, δ]
    by_cases h1 : k = i₀
    · subst h1; simp
    · by_cases h2 : k = j₀
      · subst h2; simp [h1]; ring
      · simp [h1, h2]
  have hL_sum : (∑ k : Fin M, L k * b k) = (∑ k : Fin M, L k * a k) + t * (L i₀ - L j₀) := by
    have h1 : (∑ k : Fin M, L k * b k) = (∑ k : Fin M, L k * a k) + ∑ k : Fin M, L k * δ k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hb_eq k]; ring
    have h2 : (∑ k : Fin M, L k * δ k) = t * (L i₀ - L j₀) := by
      have hsplit (k : Fin M) : L k * δ k =
          (if k = i₀ then L i₀ * t else 0) + (if k = j₀ then -(L j₀ * t) else 0) := by
        dsimp only [δ]
        by_cases hi : k = i₀
        · subst hi; simp [hij]
        · by_cases hj : k = j₀
          · subst hj; simp [hi]
          · simp [hi, hj]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [h1, h2]
  have hQ_exp : (∑ i : Fin M, ∑ j : Fin M, Q i j * b i * b j) =
      (∑ i : Fin M, ∑ j : Fin M, Q i j * a i * a j) +
        (∑ i : Fin M, ∑ j : Fin M, Q i j * δ i * a j) +
        (∑ i : Fin M, ∑ j : Fin M, Q i j * a i * δ j) +
        (∑ i : Fin M, ∑ j : Fin M, Q i j * δ i * δ j) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_eq i, hb_eq j]; ring
  have hQ_cross1 : (∑ i : Fin M, ∑ j : Fin M, Q i j * δ i * a j) =
      t * ∑ k : Fin M, (Q i₀ k - Q j₀ k) * a k := by
    have h1 (i : Fin M) : (∑ j : Fin M, Q i j * δ i * a j) =
        (if i = i₀ then t * ∑ j : Fin M, Q i₀ j * a j else 0) +
          (if i = j₀ then -(t * ∑ j : Fin M, Q j₀ j * a j) else 0) := by
      by_cases hi : i = i₀
      · subst hi
        simp only [hij, ↓reduceIte, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [δ, ↓reduceIte]; ring
      · by_cases hj : i = j₀
        · subst hj
          simp only [hi, ↓reduceIte, zero_add, ← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [δ, hi, ↓reduceIte]; ring
        · simp only [hi, hj, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [δ, hi, hj]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hQ_cross2 : (∑ i : Fin M, ∑ j : Fin M, Q i j * a i * δ j) =
      t * ∑ k : Fin M, (Q i₀ k - Q j₀ k) * a k := by
    rw [Finset.sum_comm]
    have hsw : (∑ j : Fin M, ∑ i : Fin M, Q i j * a i * δ j) =
        ∑ i : Fin M, ∑ j : Fin M, Q i j * δ i * a j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hQ_symm j i]; ring
    rw [hsw, hQ_cross1]
  have hQ_dd : (∑ i : Fin M, ∑ j : Fin M, Q i j * δ i * δ j) = -(2 * Q i₀ j₀ * t ^ 2) := by
    have h1 (i : Fin M) : (∑ j : Fin M, Q i j * δ i * δ j) =
        (if i = i₀ then Q i₀ j₀ * t * (-t) else 0) +
          (if i = j₀ then Q j₀ i₀ * (-t) * t else 0) := by
      have hinner (j : Fin M) : Q i j * δ i * δ j =
          (if j = i₀ then Q i i₀ * δ i * t else 0) +
            (if j = j₀ then Q i j₀ * δ i * (-t) else 0) := by
        dsimp only [δ]
        by_cases hj1 : j = i₀
        · subst hj1; simp [hij]
        · by_cases hj2 : j = j₀
          · subst hj2; simp [hj1]
          · simp [hj1, hj2]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hi1 : i = i₀
      · subst hi1; simp [δ, hij, hQ_diag]
      · by_cases hi2 : i = j₀
        · subst hi2; simp [δ, hi1, hQ_diag]
        · simp [δ, hi1, hi2]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hQ_symm j₀ i₀]; ring
  dsimp only [hfQuad]
  rw [hL_sum, hQ_exp, hQ_cross1, hQ_cross2, hQ_dd]
  ring

private lemma exists_finset_quadratic_le {M Z : ℕ}
    (L : Fin M → ℝ) (Q : Fin M → Fin M → ℝ)
    (hQ_symm : ∀ i j, Q i j = Q j i) (hQ_diag : ∀ i, Q i i = 0) (hQ_nn : ∀ i j, 0 ≤ Q i j)
    (a : Fin M → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hsum : (∑ i : Fin M, a i) ≤ (Z : ℝ)) :
    ∃ S : Finset (Fin M), S.card ≤ Z ∧
      hfQuad L Q (fun i ↦ if i ∈ S then (1 : ℝ) else 0) ≤ hfQuad L Q a := by
  let frac (x : Fin M → ℝ) : Finset (Fin M) := Finset.univ.filter fun i ↦ 0 < x i ∧ x i < 1
  suffices hmain : ∀ n : ℕ, ∀ x : Fin M → ℝ, (frac x).card = n →
      (∀ i, 0 ≤ x i) → (∀ i, x i ≤ 1) → (∑ i : Fin M, x i) ≤ (Z : ℝ) →
      ∃ S : Finset (Fin M), S.card ≤ Z ∧
        hfQuad L Q (fun i ↦ if i ∈ S then (1 : ℝ) else 0) ≤ hfQuad L Q x from
    hmain (frac a).card a rfl ha0 ha1 hsum
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hcard hx0 hx1 hxsum
    by_cases hn0 : n = 0
    · have hempty : frac x = ∅ := Finset.card_eq_zero.mp (hcard.trans hn0)
      let S : Finset (Fin M) := Finset.univ.filter fun i ↦ x i = 1
      have hx_ind : x = fun i ↦ if i ∈ S then (1 : ℝ) else 0 := by
        ext i
        have hnot : ¬ (0 < x i ∧ x i < 1) := by
          intro hmem
          have : i ∈ frac x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩
          rw [hempty] at this; exact Finset.notMem_empty i this
        by_cases h1 : x i = 1
        · simp [S, h1]
        · have h0 : x i = 0 := by
            have hlt : x i < 1 := lt_of_le_of_ne (hx1 i) h1
            by_contra hne0
            exact hnot ⟨lt_of_le_of_ne (hx0 i) (Ne.symm hne0), hlt⟩
          simp [S, h0]
      have hScard : S.card ≤ Z := by
        have hsum_eq : (∑ i : Fin M, x i) = (S.card : ℝ) := by
          rw [hx_ind]; simp
        have hle : (S.card : ℝ) ≤ (Z : ℝ) := hsum_eq ▸ hxsum
        exact_mod_cast hle
      exact ⟨S, hScard, by rw [← hx_ind]⟩
    · by_cases hn1 : n = 1
      · obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
        have hi₀_mem : i₀ ∈ frac x := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
        have ⟨hi₀_pos, hi₀_lt1⟩ := (Finset.mem_filter.mp hi₀_mem).2
        let S' : Finset (Fin M) := Finset.univ.filter fun k ↦ k ≠ i₀ ∧ x k = 1
        have hx_ne (k : Fin M) (hk : k ≠ i₀) : x k = if k ∈ S' then 1 else 0 := by
          have hnot : ¬ (0 < x k ∧ x k < 1) := by
            intro hmem
            have : k ∈ frac x := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩
            rw [hi₀_eq, Finset.mem_singleton] at this
            exact hk this
          by_cases h1 : x k = 1
          · simp [S', hk, h1]
          · have h0 : x k = 0 := by
              have hlt : x k < 1 := lt_of_le_of_ne (hx1 k) h1
              by_contra hne0
              exact hnot ⟨lt_of_le_of_ne (hx0 k) (Ne.symm hne0), hlt⟩
            simp [S', h0]
        have hS'_card : S'.card + 1 ≤ Z := by
          have hsum_split : (∑ k : Fin M, x k) = x i₀ + (S'.card : ℝ) := by
            have h1 : (∑ k : Fin M, x k) = x i₀ + ∑ k ∈ Finset.univ.erase i₀, x k :=
              (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)).symm
            have h2 : (∑ k ∈ Finset.univ.erase i₀, x k) = (S'.card : ℝ) := by
              have hcongr : (∑ k ∈ Finset.univ.erase i₀, x k) =
                  ∑ k ∈ Finset.univ.erase i₀, if k ∈ S' then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun k hk ↦ hx_ne k (Finset.mem_erase.mp hk).1
              rw [hcongr, Finset.sum_boole]
              have hfilt : (Finset.univ.erase i₀).filter (· ∈ S') = S' := by
                ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                  and_iff_right_iff_imp]
                intro hkS; exact (Finset.mem_filter.mp hkS).2.1
              rw [hfilt]
            rw [h1, h2]
          have hlt : (S'.card : ℝ) < (Z : ℝ) := by linarith
          have hltN : S'.card < Z := by exact_mod_cast hlt
          omega
        have haff := hfQuad_update_affine L Q hQ_symm hQ_diag x i₀ (x i₀)
        rw [Function.update_eq_self] at haff
        have hmin : hfQuad L Q (Function.update x i₀ 0) ≤ hfQuad L Q x ∨
            hfQuad L Q (Function.update x i₀ 1) ≤ hfQuad L Q x := by
          by_contra hboth; push Not at hboth
          have h1 : (1 - x i₀) * hfQuad L Q x <
              (1 - x i₀) * hfQuad L Q (Function.update x i₀ 0) :=
            mul_lt_mul_of_pos_left hboth.1 (sub_pos.mpr hi₀_lt1)
          have h2 : x i₀ * hfQuad L Q x < x i₀ * hfQuad L Q (Function.update x i₀ 1) :=
            mul_lt_mul_of_pos_left hboth.2 hi₀_pos
          linarith
        rcases hmin with h0 | h1
        · refine ⟨S', by omega, ?_⟩
          have heq : Function.update x i₀ 0 = fun k ↦ if k ∈ S' then (1 : ℝ) else 0 := by
            ext k
            by_cases hk : k = i₀
            · subst hk; simp [S']
            · rw [Function.update_of_ne hk]; exact hx_ne k hk
          rwa [heq] at h0
        · refine ⟨insert i₀ S', ?_, ?_⟩
          · have hnot : i₀ ∉ S' := fun h ↦ (Finset.mem_filter.mp h).2.1 rfl
            rw [Finset.card_insert_of_notMem hnot]; exact hS'_card
          · have heq : Function.update x i₀ 1 =
                fun k ↦ if k ∈ insert i₀ S' then (1 : ℝ) else 0 := by
              ext k
              by_cases hk : k = i₀
              · subst hk; simp
              · rw [Function.update_of_ne hk, hx_ne k hk]
                simp [Finset.mem_insert, hk]
            rwa [heq] at h1
      · have hgt1 : 1 < (frac x).card := by omega
        obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Finset.one_lt_card.mp hgt1
        have ⟨hi₀_pos, hi₀_lt1⟩ := (Finset.mem_filter.mp hi₀).2
        have ⟨hj₀_pos, hj₀_lt1⟩ := (Finset.mem_filter.mp hj₀).2
        let tNeg : ℝ := -min (x i₀) (1 - x j₀)
        let tPos : ℝ := min (1 - x i₀) (x j₀)
        have htNeg_neg : tNeg < 0 := by
          dsimp only [tNeg]; linarith [lt_min hi₀_pos (sub_pos.mpr hj₀_lt1)]
        have htPos_pos : 0 < tPos := lt_min (sub_pos.mpr hi₀_lt1) hj₀_pos
        let move (t : ℝ) : Fin M → ℝ :=
          fun k ↦ if k = i₀ then x i₀ + t else if k = j₀ then x j₀ - t else x k
        have hmove_sum (t : ℝ) : (∑ k : Fin M, move t k) = ∑ k : Fin M, x k := by
          have hdiff : (∑ k : Fin M, (move t k - x k)) = 0 := by
            have hpt (k : Fin M) : move t k - x k =
                (if k = i₀ then t else 0) + (if k = j₀ then -t else 0) := by
              dsimp only [move]
              by_cases hk1 : k = i₀
              · subst hk1; simp [hij]
              · by_cases hk2 : k = j₀
                · subst hk2; simp [hk1]
                · simp [hk1, hk2]
            simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
          rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
          exact hdiff
        have hmove_bounds {t : ℝ} (ht1 : tNeg ≤ t) (ht2 : t ≤ tPos) :
            (∀ k, 0 ≤ move t k) ∧ (∀ k, move t k ≤ 1) := by
          have hneg1 : -x i₀ ≤ tNeg := neg_le_neg (min_le_left _ _)
          have hneg2 : -(1 - x j₀) ≤ tNeg := neg_le_neg (min_le_right _ _)
          have hpos1 : tPos ≤ 1 - x i₀ := min_le_left _ _
          have hpos2 : tPos ≤ x j₀ := min_le_right _ _
          refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> dsimp only [move] <;> split_ifs <;>
            first | linarith | exact hx0 k | exact hx1 k
        have hmove_frac_sub {t : ℝ} (hkill : move t i₀ = 0 ∨ move t i₀ = 1 ∨
            move t j₀ = 0 ∨ move t j₀ = 1) : (frac (move t)).card < n := by
          rw [← hcard]
          have hsub : frac (move t) ⊆ frac x := by
            intro k hk
            have ⟨hk0, hk1⟩ := (Finset.mem_filter.mp hk).2
            by_cases hk1' : k = i₀
            · subst hk1'; exact hi₀
            · by_cases hk2' : k = j₀
              · subst hk2'; exact hj₀
              · simp only [move, hk1', hk2', ↓reduceIte] at hk0 hk1
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hk1⟩
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩)
          rcases hkill with h | h | h | h
          · have := (Finset.mem_filter.mp (heq ▸ hi₀)).2.1; linarith
          · have := (Finset.mem_filter.mp (heq ▸ hi₀)).2.2; linarith
          · have := (Finset.mem_filter.mp (heq ▸ hj₀)).2.1; linarith
          · have := (Finset.mem_filter.mp (heq ▸ hj₀)).2.2; linarith
        have hkill_neg : move tNeg i₀ = 0 ∨ move tNeg i₀ = 1 ∨
            move tNeg j₀ = 0 ∨ move tNeg j₀ = 1 := by
          rcases le_total (x i₀) (1 - x j₀) with hle | hle
          · left; dsimp only [move, tNeg]; simp only [↓reduceIte, min_eq_left hle]; ring
          · right; right; right
            dsimp only [move, tNeg]; simp only [hij.symm, ↓reduceIte, min_eq_right hle]; ring
        have hkill_pos : move tPos i₀ = 0 ∨ move tPos i₀ = 1 ∨
            move tPos j₀ = 0 ∨ move tPos j₀ = 1 := by
          rcases le_total (1 - x i₀) (x j₀) with hle | hle
          · right; left; dsimp only [move, tPos]; simp only [↓reduceIte, min_eq_left hle]; ring
          · right; right; left
            dsimp only [move, tPos]; simp only [hij.symm, ↓reduceIte, min_eq_right hle]; ring
        have hconc : hfQuad L Q (move tNeg) ≤ hfQuad L Q x ∨
            hfQuad L Q (move tPos) ≤ hfQuad L Q x := by
          have heNeg := hfQuad_two_move L Q hQ_symm hQ_diag x hij tNeg
          have hePos := hfQuad_two_move L Q hQ_symm hQ_diag x hij tPos
          have hQij : 0 ≤ Q i₀ j₀ := hQ_nn i₀ j₀
          by_contra hboth; push Not at hboth
          have h1 : tPos * hfQuad L Q x < tPos * hfQuad L Q (move tNeg) :=
            mul_lt_mul_of_pos_left hboth.1 htPos_pos
          have h2 : (-tNeg) * hfQuad L Q x < (-tNeg) * hfQuad L Q (move tPos) :=
            mul_lt_mul_of_pos_left hboth.2 (neg_pos.mpr htNeg_neg)
          have hcomb : (tPos + (-tNeg)) * hfQuad L Q x <
              tPos * hfQuad L Q (move tNeg) + (-tNeg) * hfQuad L Q (move tPos) := by linarith
          have hcalc : tPos * hfQuad L Q (move tNeg) + (-tNeg) * hfQuad L Q (move tPos) =
              (tPos + (-tNeg)) * hfQuad L Q x -
                2 * Q i₀ j₀ * (tPos * (-tNeg) * (tPos + (-tNeg))) := by
            rw [heNeg, hePos]; ring
          have hnonneg : 0 ≤ 2 * Q i₀ j₀ * (tPos * (-tNeg) * (tPos + (-tNeg))) := by
            have h1' : 0 ≤ -tNeg := (neg_pos.mpr htNeg_neg).le
            positivity
          linarith
        rcases hconc with hle | hle
        · have hb := hmove_bounds le_rfl (htNeg_neg.trans htPos_pos).le
          obtain ⟨S, hSZ, hSQ⟩ := ih (frac (move tNeg)).card (hmove_frac_sub hkill_neg)
            (move tNeg) rfl hb.1 hb.2 ((hmove_sum tNeg).trans_le hxsum)
          exact ⟨S, hSZ, hSQ.trans hle⟩
        · have hb := hmove_bounds (htNeg_neg.trans htPos_pos).le le_rfl
          obtain ⟨S, hSZ, hSQ⟩ := ih (frac (move tPos)).card (hmove_frac_sub hkill_pos)
            (move tPos) rfl hb.1 hb.2 ((hmove_sum tPos).trans_le hxsum)
          exact ⟨S, hSZ, hSQ.trans hle⟩

private lemma coulomb_direct_symm {q : ℕ}
    (φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)) :
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
      ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) =
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
      ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) := by
  let μq := spinMeasure R3 q
  have hmap : Measure.map Prod.swap (μq.prod μq) = μq.prod μq := Measure.prod_swap
  have h1 := integral_map_equiv (MeasurableEquiv.prodComm (α := SpinSpace R3 q)
    (β := SpinSpace R3 q))
    (fun p : SpinSpace R3 q × SpinSpace R3 q ↦ (‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖)
    (μ := μq.prod μq)
  change (∫ p, (‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
      ∂Measure.map Prod.swap (μq.prod μq)) =
    ∫ p, (‖φ₂ p.2‖ ^ 2 * ‖φ₁ p.1‖ ^ 2) / ‖p.2.1 - p.1.1‖ ∂(μq.prod μq) at h1
  rw [hmap] at h1
  rw [h1]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [mul_comm, norm_sub_rev p.2.1 p.1.1]

private lemma coulomb_exchange_symm {q : ℕ}
    (φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)) :
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re =
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ₂ p.1) * φ₁ p.1 * starRingEnd ℂ (φ₁ p.2) * φ₂ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re := by
  let μq := spinMeasure R3 q
  have hmap : Measure.map Prod.swap (μq.prod μq) = μq.prod μq := Measure.prod_swap
  have h1 := integral_map_equiv (MeasurableEquiv.prodComm (α := SpinSpace R3 q)
    (β := SpinSpace R3 q))
    (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (starRingEnd ℂ (φ₂ p.1) * φ₁ p.1 * starRingEnd ℂ (φ₁ p.2) * φ₂ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ))
    (μ := μq.prod μq)
  change (∫ p, (starRingEnd ℂ (φ₂ p.1) * φ₁ p.1 * starRingEnd ℂ (φ₁ p.2) * φ₂ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂Measure.map Prod.swap (μq.prod μq)) =
    ∫ p, (starRingEnd ℂ (φ₂ p.2) * φ₁ p.2 * starRingEnd ℂ (φ₁ p.1) * φ₂ p.1) /
        (‖p.2.1 - p.1.1‖ : ℂ) ∂(μq.prod μq) at h1
  rw [hmap] at h1
  rw [h1]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [norm_sub_rev p.2.1 p.1.1]; ring

private lemma coulomb_exchange_self_eq_direct {q : ℕ}
    (φ : Lp ℂ 2 (spinMeasure R3 q)) :
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ p.1) * φ p.1 * starRingEnd ℂ (φ p.2) * φ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re =
    ∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖φ p.1‖ ^ 2 * ‖φ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
      ∂((spinMeasure R3 q).prod (spinMeasure R3 q)) := by
  have heq : (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (starRingEnd ℂ (φ p.1) * φ p.1 * starRingEnd ℂ (φ p.2) * φ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ)) =
      fun p ↦ (((‖φ p.1‖ ^ 2 * ‖φ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ) := by
    ext p
    rw [show starRingEnd ℂ (φ p.1) * φ p.1 * starRingEnd ℂ (φ p.2) * φ p.2 =
      (starRingEnd ℂ (φ p.1) * φ p.1) * (starRingEnd ℂ (φ p.2) * φ p.2) by ring,
      Complex.conj_mul', Complex.conj_mul']
    push_cast; rfl
  have hint : (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (((‖φ p.1‖ ^ 2 * ‖φ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ : ℝ) : ℂ)
      ∂((spinMeasure R3 q).prod (spinMeasure R3 q))) =
      ((∫ p : SpinSpace R3 q × SpinSpace R3 q,
        (‖φ p.1‖ ^ 2 * ‖φ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
        ∂((spinMeasure R3 q).prod (spinMeasure R3 q)) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [heq, hint, Complex.ofReal_re]

private lemma coulomb_exchange_le_direct {q : ℕ}
    {φ₁ φ₂ : Lp ℂ 2 (spinMeasure R3 q)}
    {w₁ w₂ : Fin q → W12}
    (hw₁ : ∀ σ, w12ToL2 (w₁ σ) = spinSliceCLM σ φ₁)
    (hw₂ : ∀ σ, w12ToL2 (w₂ σ) = spinSliceCLM σ φ₂) :
    (∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ) ∂((spinMeasure R3 q).prod (spinMeasure R3 q))).re ≤
    ∫ p : SpinSpace R3 q × SpinSpace R3 q,
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖
      ∂((spinMeasure R3 q).prod (spinMeasure R3 q)) := by
  let μq := spinMeasure R3 q
  let ν := μq.prod μq
  have hint12 : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) ν :=
    integrable_coulomb_pair_w12 hw₁ (φ₂ := φ₂)
  have hint21 : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) ν :=
    integrable_coulomb_pair_w12 hw₂ (φ₂ := φ₁)
  have hint_ex : Integrable (fun p : SpinSpace R3 q × SpinSpace R3 q ↦
      (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
        (‖p.1.1 - p.2.1‖ : ℂ)) ν :=
    integrable_exchange_pair_w12 hw₁ hw₂
  have hpt (p : SpinSpace R3 q × SpinSpace R3 q) :
      ‖(starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ)‖ ≤
        (1 / 2 : ℝ) * ((‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) +
          (1 / 2 : ℝ) * ((‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have ham : (‖φ₁ p.1‖ * ‖φ₂ p.2‖) * (‖φ₂ p.1‖ * ‖φ₁ p.2‖) ≤
        (1 / 2 : ℝ) * (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2 + ‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖φ₁ p.1‖ * ‖φ₂ p.2‖ - ‖φ₂ p.1‖ * ‖φ₁ p.2‖)]
    have hnum : ‖φ₁ p.1‖ * ‖φ₂ p.1‖ * ‖φ₂ p.2‖ * ‖φ₁ p.2‖ ≤
        (1 / 2 : ℝ) * (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2 + ‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) := by
      linarith
    calc (‖φ₁ p.1‖ * ‖φ₂ p.1‖ * ‖φ₂ p.2‖ * ‖φ₁ p.2‖) / ‖p.1.1 - p.2.1‖
        ≤ ((1 / 2 : ℝ) * (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2 + ‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2)) /
            ‖p.1.1 - p.2.1‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ((‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) +
            (1 / 2 : ℝ) * ((‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) := by ring
  calc (∫ p, (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re
      ≤ ‖∫ p, (starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ) ∂ν‖ := Complex.re_le_norm _
    _ ≤ ∫ p, ‖(starRingEnd ℂ (φ₁ p.1) * φ₂ p.1 * starRingEnd ℂ (φ₂ p.2) * φ₁ p.2) /
          (‖p.1.1 - p.2.1‖ : ℂ)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ p, ((1 / 2 : ℝ) * ((‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖) +
          (1 / 2 : ℝ) * ((‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖)) ∂ν :=
        integral_mono hint_ex.norm ((hint12.const_mul _).add (hint21.const_mul _)) hpt
    _ = (1 / 2 : ℝ) * (∫ p, (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) +
          (1 / 2 : ℝ) * (∫ p, (‖φ₂ p.1‖ ^ 2 * ‖φ₁ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) := by
        rw [integral_add (hint12.const_mul _) (hint21.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = ∫ p, (‖φ₁ p.1‖ ^ 2 * ‖φ₂ p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν := by
        rw [coulomb_direct_symm φ₂ φ₁]; ring

private lemma sum_equivFin_eq_sum_ite_smul {M : ℕ} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (S : Finset (Fin M)) (f : Fin M → E) :
    (∑ i : Fin S.card, f (S.equivFin.symm i).val) =
      ∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0 : ℝ) : ℂ) • f i := by
  have h1 : (∑ i : Fin S.card, f (S.equivFin.symm i).val) = ∑ s ∈ S, f s :=
    (Fintype.sum_equiv S.equivFin.symm (fun i ↦ f (S.equivFin.symm i).val) (fun s ↦ f s.val)
      fun _ ↦ rfl).trans (Finset.sum_coe_sort S f)
  have h2 : (∑ i : Fin M, ((if i ∈ S then (1 : ℝ) else 0 : ℝ) : ℂ) • f i) =
      ∑ i : Fin M, if i ∈ S then f i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have h3 : (∑ i : Fin M, if i ∈ S then f i else 0) = ∑ s ∈ S, f s := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [h1, h2, h3]

private lemma projection_subset_energy_le {M q Z : ℕ}
    {φ : Fin M → Lp ℂ 2 (spinMeasure R3 q)} (hφ_orth : Orthonormal ℂ φ)
    {w : Fin M → Fin q → W12} (hw : ∀ i σ, w12ToL2 (w i σ) = spinSliceCLM σ (φ i))
    {a : Fin M → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hsum : (∑ i : Fin M, a i) ≤ (Z : ℝ)) :
    ∃ S : Finset (Fin M), S.card ≤ Z ∧
      hartreeFockEnergy (Z : ℝ) (∑ i : Fin S.card,
        rankOne ℂ (φ (S.equivFin.symm i).val) (φ (S.equivFin.symm i).val)) ≤
      hartreeFockEnergy (Z : ℝ) (∑ i : Fin M, (a i : ℂ) • rankOne ℂ (φ i) (φ i)) := by
  let μq := spinMeasure R3 q
  let ν := μq.prod μq
  let L : Fin M → ℝ := fun i ↦
    (1 / 2 : ℝ) * (∑ σ : Fin q, dirichletEnergy (w i σ)) -
      (Z : ℝ) * (∑ σ : Fin q, ∫ x : R3, ‖w12ToL2 (w i σ) x‖ ^ 2 / ‖x‖)
  let Q : Fin M → Fin M → ℝ := fun i j ↦
    (1 / 2 : ℝ) *
      ((∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) -
        (∫ p : SpinSpace R3 q × SpinSpace R3 q,
          (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
            (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re)
  have hQ_symm (i j : Fin M) : Q i j = Q j i := by
    dsimp only [Q]; rw [coulomb_direct_symm (φ i) (φ j), coulomb_exchange_symm (φ i) (φ j)]
  have hQ_diag (i : Fin M) : Q i i = 0 := by
    dsimp only [Q]; rw [coulomb_exchange_self_eq_direct (φ i), sub_self, mul_zero]
  have hQ_nn (i j : Fin M) : 0 ≤ Q i j := by
    dsimp only [Q]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (coulomb_exchange_le_direct (hw i) (hw j)))
  have hhf_any (b : Fin M → ℝ) (hb0 : ∀ i, 0 ≤ b i) :
      hartreeFockEnergy (Z : ℝ) (∑ i : Fin M, (b i : ℂ) • rankOne ℂ (φ i) (φ i)) =
        hfQuad L Q b := by
    have h := hartreeFockEnergy_sum_rankOne (M := M) (Z : ℝ) hφ_orth hw hb0
    refine h.trans ?_
    dsimp only [hfQuad, L, Q]
    have hlin : (∑ i : Fin M,
          ((1 / 2 : ℝ) * (∑ σ : Fin q, dirichletEnergy (w i σ)) -
            (Z : ℝ) * (∑ σ : Fin q, ∫ x : R3, ‖w12ToL2 (w i σ) x‖ ^ 2 / ‖x‖)) * b i) =
        (1 / 2 : ℝ) * (∑ i : Fin M, b i * ∑ σ : Fin q, dirichletEnergy (w i σ)) -
          (Z : ℝ) * (∑ i : Fin M, b i * ∑ σ : Fin q, ∫ x : R3, ‖w12ToL2 (w i σ) x‖ ^ 2 / ‖x‖) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hquad : (∑ i : Fin M, ∑ j : Fin M,
          (1 / 2 : ℝ) *
            ((∫ p : SpinSpace R3 q × SpinSpace R3 q,
                (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) -
              (∫ p : SpinSpace R3 q × SpinSpace R3 q,
                (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
                  (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re) * b i * b j) =
        (1 / 2 : ℝ) * (∑ i : Fin M, ∑ j : Fin M, b i * b j *
            ∫ p : SpinSpace R3 q × SpinSpace R3 q,
              (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) -
          (1 / 2 : ℝ) * (∑ i : Fin M, ∑ j : Fin M, b i * b j *
            (∫ p : SpinSpace R3 q × SpinSpace R3 q,
              (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
                (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re) := by
      have hterm (i j : Fin M) :
          (1 / 2 : ℝ) *
            ((∫ p : SpinSpace R3 q × SpinSpace R3 q,
                (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) -
              (∫ p : SpinSpace R3 q × SpinSpace R3 q,
                (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
                  (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re) * b i * b j =
          (1 / 2 : ℝ) * (b i * b j *
              ∫ p : SpinSpace R3 q × SpinSpace R3 q,
                (‖φ i p.1‖ ^ 2 * ‖φ j p.2‖ ^ 2) / ‖p.1.1 - p.2.1‖ ∂ν) -
            (1 / 2 : ℝ) * (b i * b j *
              (∫ p : SpinSpace R3 q × SpinSpace R3 q,
                (starRingEnd ℂ (φ i p.1) * φ j p.1 * starRingEnd ℂ (φ j p.2) * φ i p.2) /
                  (‖p.1.1 - p.2.1‖ : ℂ) ∂ν).re) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hlin, hquad]; ring
  have hex := exists_finset_quadratic_le L Q hQ_symm hQ_diag hQ_nn a ha0 ha1 hsum
  have hS_eq : hartreeFockEnergy (Z : ℝ) (∑ i : Fin hex.choose.card,
        rankOne ℂ (φ (hex.choose.equivFin.symm i).val) (φ (hex.choose.equivFin.symm i).val)) =
      hfQuad L Q (fun i ↦ if i ∈ hex.choose then (1 : ℝ) else 0) :=
    (congrArg (hartreeFockEnergy (Z : ℝ))
      (sum_equivFin_eq_sum_ite_smul hex.choose (fun i ↦ rankOne ℂ (φ i) (φ i)))).trans
      (hhf_any (fun i ↦ if i ∈ hex.choose then (1 : ℝ) else 0) fun i ↦ by split_ifs <;> norm_num)
  exact ⟨hex.choose, hex.choose_spec.1,
    hS_eq.trans_le (hex.choose_spec.2.trans_eq (hhf_any a ha0).symm)⟩

end ConcavityReduction

/-! ### 2. Finite-Rank Spectral Truncation of Admissible Density Matrices -/

section SpectralTruncation

private lemma iSup_range_double_sum_ennreal (f : ℕ → ℕ → ℝ≥0∞) :
    (⨆ M : ℕ, ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, f m n) =
      ∑' m : ℕ, ∑' n : ℕ, f m n := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun M ↦ ?_
    calc (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, f m n)
        ≤ ∑ m ∈ Finset.range M, ∑' n : ℕ, f m n :=
          Finset.sum_le_sum fun m _ ↦ sum_le_tsum (Finset.range M)
      _ ≤ ∑' m : ℕ, ∑' n : ℕ, f m n := sum_le_tsum (Finset.range M)
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M₁ ↦ ?_
    have hrow : (∑ m ∈ Finset.range M₁, ∑' n : ℕ, f m n) =
        ∑ m ∈ Finset.range M₁, ⨆ M₂ : ℕ, ∑ n ∈ Finset.range M₂, f m n :=
      Finset.sum_congr rfl fun m _ ↦ ENNReal.tsum_eq_iSup_nat
    rw [hrow]
    have hdir : ∀ t : Finset ℕ,
        (∑ m ∈ t, ⨆ M₂ : ℕ, ∑ n ∈ Finset.range M₂, f m n) =
          ⨆ M₂ : ℕ, ∑ m ∈ t, ∑ n ∈ Finset.range M₂, f m n := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha iht =>
        rw [Finset.sum_insert ha, iht]
        have hmono1 : Monotone (fun M₂ : ℕ ↦ ∑ n ∈ Finset.range M₂, f a n) :=
          fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
        have hmono2 : Monotone (fun M₂ : ℕ ↦ ∑ m ∈ t, ∑ n ∈ Finset.range M₂, f m n) :=
          fun _ _ h ↦ Finset.sum_le_sum fun m _ ↦
            Finset.sum_le_sum_of_subset (Finset.range_mono h)
        rw [ENNReal.iSup_add_iSup_of_monotone hmono1 hmono2]
        exact iSup_congr fun M₂ ↦
          (Finset.sum_insert (f := fun m ↦ ∑ n ∈ Finset.range M₂, f m n) ha).symm
    rw [hdir (Finset.range M₁)]
    refine iSup_le fun M₂ ↦ ?_
    let M := max M₁ M₂
    refine le_iSup_of_le M ?_
    calc (∑ m ∈ Finset.range M₁, ∑ n ∈ Finset.range M₂, f m n)
        ≤ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M₂, f m n :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left M₁ M₂))
      _ ≤ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, f m n :=
          Finset.sum_le_sum fun m _ ↦
            Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right M₁ M₂))

private lemma directCoulombEnergy_mono_of_ae_le {q : ℕ}
    {γ₁ γ₂ : Lp ℂ 2 (spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (spinMeasure R3 q)}
    (hγ₂ : IsAdmissibleDensityMatrix γ₂)
    (hae : spinOneBodyDensity γ₁ ≤ᵐ[volume] spinOneBodyDensity γ₂) :
    directCoulombEnergy (spinOneBodyDensity γ₁) ≤ directCoulombEnergy (spinOneBodyDensity γ₂) := by
  obtain ⟨hγ₂_pos, _, hγ₂_tr, _⟩ := (isAdmissibleDensityMatrix_iff γ₂).mp hγ₂
  have hrho₂_int := integrable_spinOneBodyDensity hγ₂_pos hγ₂_tr
  have hM_bound (x : R3) :
      Integrable (fun y : R3 ↦ spinOneBodyDensity γ₂ y / ‖y - x‖) volume ∧
        ∫ y : R3, spinOneBodyDensity γ₂ y / ‖y - x‖ ≤
          8 * 1 * spinKineticEnergy γ₂ + (1 / (4 * 1)) * γ₂.nuclearENorm.toReal :=
    integrable_and_integral_spinOneBodyDensity_div_norm_sub x zero_lt_one hγ₂
  let M : ℝ := 8 * 1 * spinKineticEnergy γ₂ + (1 / (4 * 1)) * γ₂.nuclearENorm.toReal
  have hinner_le : ∀ᵐ x : R3 ∂volume,
      (∫ y : R3, (spinOneBodyDensity γ₁ x * spinOneBodyDensity γ₁ y) / ‖x - y‖) ≤
        ∫ y : R3, (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖ := by
    filter_upwards [hae] with x hx
    have hint2 : Integrable (fun y : R3 ↦
        (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖) volume := by
      have heq : (fun y : R3 ↦ (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖) =
          fun y ↦ spinOneBodyDensity γ₂ x * (spinOneBodyDensity γ₂ y / ‖y - x‖) := by
        ext y; rw [norm_sub_rev, mul_div_assoc]
      rw [heq]; exact (hM_bound x).1.const_mul _
    have hpt : (fun y : R3 ↦ (spinOneBodyDensity γ₁ x * spinOneBodyDensity γ₁ y) / ‖x - y‖) ≤ᵐ[
        volume] fun y : R3 ↦ (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖ := by
      filter_upwards [hae] with y hy
      exact div_le_div_of_nonneg_right
        (mul_le_mul hx hy (spinOneBodyDensity_nonneg γ₁ y) (spinOneBodyDensity_nonneg γ₂ x))
        (norm_nonneg _)
    by_cases hint1 : Integrable (fun y : R3 ↦
        (spinOneBodyDensity γ₁ x * spinOneBodyDensity γ₁ y) / ‖x - y‖) volume
    · exact integral_mono_ae hint1 hint2 hpt
    · rw [integral_undef hint1]
      exact integral_nonneg fun y ↦
        div_nonneg (mul_nonneg (spinOneBodyDensity_nonneg γ₂ x) (spinOneBodyDensity_nonneg γ₂ y))
          (norm_nonneg _)
  have houter_int2 : Integrable (fun x : R3 ↦
      ∫ y : R3, (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖) volume := by
    have hmeas : AEStronglyMeasurable (fun x : R3 ↦
        ∫ y : R3, (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖) volume := by
      have hker : AEStronglyMeasurable (fun p : R3 × R3 ↦
          (spinOneBodyDensity γ₂ p.1 * spinOneBodyDensity γ₂ p.2) / ‖p.1 - p.2‖)
          (volume.prod volume) :=
        (((hrho₂_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).aemeasurable.mul
          (hrho₂_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).aemeasurable).div
          ((continuous_fst.sub continuous_snd).norm).measurable.aemeasurable).aestronglyMeasurable
      exact hker.integral_prod_right'
    refine (hrho₂_int.const_mul M).mono' hmeas (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ ∫ y : R3, (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖ :=
      integral_nonneg fun y ↦ div_nonneg
        (mul_nonneg (spinOneBodyDensity_nonneg γ₂ x) (spinOneBodyDensity_nonneg γ₂ y))
        (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have heq : (fun y : R3 ↦ (spinOneBodyDensity γ₂ x * spinOneBodyDensity γ₂ y) / ‖x - y‖) =
        fun y ↦ spinOneBodyDensity γ₂ x * (spinOneBodyDensity γ₂ y / ‖y - x‖) := by
      ext y; rw [norm_sub_rev, mul_div_assoc]
    rw [heq, integral_const_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM_bound x).2 (spinOneBodyDensity_nonneg γ₂ x)
  rw [directCoulombEnergy_def, directCoulombEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases houter_int1 : Integrable (fun x : R3 ↦
      ∫ y : R3, (spinOneBodyDensity γ₁ x * spinOneBodyDensity γ₁ y) / ‖x - y‖) volume
  · exact integral_mono_ae houter_int1 houter_int2 hinner_le
  · rw [integral_undef houter_int1]
    exact integral_nonneg fun x ↦ integral_nonneg fun y ↦
      div_nonneg (mul_nonneg (spinOneBodyDensity_nonneg γ₂ x) (spinOneBodyDensity_nonneg γ₂ y))
        (norm_nonneg _)

private lemma exists_finiteRank_approx_hartreeFockEnergy {q Z : ℕ}
    {γ : Lp ℂ 2 (spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (spinMeasure R3 q)}
    (hγ : IsParticleBoundedDensityMatrix (Z : ℝ) γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (φ : Fin M → Lp ℂ 2 (spinMeasure R3 q)) (w : Fin M → Fin q → W12) (a : Fin M → ℝ),
      Orthonormal ℂ φ ∧
      (∀ i σ, w12ToL2 (w i σ) = spinSliceCLM σ (φ i)) ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧
      (∑ i : Fin M, a i) ≤ (Z : ℝ) ∧
      hartreeFockEnergy (Z : ℝ) (∑ i : Fin M, (a i : ℂ) • rankOne ℂ (φ i) (φ i)) ≤
        hartreeFockEnergy (Z : ℝ) γ + ε := by
  let μq := spinMeasure R3 q
  let ν := μq.prod μq
  have hγ_adm : IsAdmissibleDensityMatrix γ := (isParticleBoundedDensityMatrix_iff _ _).mp hγ |>.1
  have hγ_trZ : γ.nuclearENorm.toReal ≤ (Z : ℝ) :=
    ((isParticleBoundedDensityMatrix_iff _ _).mp hγ).2
  have hspec_adm := (isAdmissibleDensityMatrix_iff γ).mp hγ_adm
  have hγ_pos : 0 ≤ γ := hspec_adm.1
  have hγ_le : γ ≤ 1 := hspec_adm.2.1
  have hγ_tr : γ.nuclearENorm ≠ ∞ := hspec_adm.2.2.1
  have hγ_kin : spinKineticEnergyENorm γ ≠ ∞ := hspec_adm.2.2.2
  have hsd := exists_spectral_decomposition_of_isPositive_traceClass hγ_pos hγ_tr
  let ξ := hsd.choose
  let lam := hsd.choose_spec.choose
  have hsd_p := hsd.choose_spec.choose_spec
  have hlam_nn : ∀ n, 0 ≤ lam n := hsd_p.1
  have hξ_norm : ∀ n, lam n ≠ 0 → ‖ξ n‖ = 1 := hsd_p.2.1
  have hξ_zero : ∀ n, lam n = 0 → ξ n = 0 := hsd_p.2.2.1
  have hξ_orth : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℂ = 0 := hsd_p.2.2.2.1
  have hlam_sum : Summable lam := hsd_p.2.2.2.2.1
  have hlam_tsum : (∑' n, lam n) = γ.nuclearENorm.toReal := hsd_p.2.2.2.2.2.1
  have hξ_eig : ∀ n, γ (ξ n) = (lam n : ℂ) • ξ n := hsd_p.2.2.2.2.2.2.1
  have hquad : ∀ ψ, HasSum (fun n ↦ lam n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γ ψ⟫_ℂ).re :=
    hsd_p.2.2.2.2.2.2.2
  have hlam_le1 (n : ℕ) : lam n ≤ 1 := eigenvalue_le_one_of_le_one hγ_le hξ_norm hξ_eig n
  have hw_ex := exists_w12_spin_spectral_decomposition hγ_pos hγ_tr hγ_kin
    hlam_nn hξ_norm hξ_zero hξ_orth hquad
  let u := hw_ex.choose
  have hu_slice : ∀ n σ, w12ToL2 (u n σ) = spinSliceCLM σ (ξ n) := hw_ex.choose_spec.1
  have hu_summable : Summable (fun n ↦ lam n * ∑ σ : Fin q, dirichletEnergy (u n σ)) :=
    hw_ex.choose_spec.2.1
  have hkin_γ : spinKineticEnergy γ =
      (1 / 2 : ℝ) * ∑' n : ℕ, lam n * ∑ σ : Fin q, dirichletEnergy (u n σ) :=
    hw_ex.choose_spec.2.2
  let s (M : ℕ) : Finset ℕ := (Finset.range M).filter fun n ↦ lam n ≠ 0
  let φM (M : ℕ) : Fin (s M).card → Lp ℂ 2 μq := fun i ↦ ξ ((s M).equivFin.symm i).val
  let wM (M : ℕ) : Fin (s M).card → Fin q → W12 := fun i σ ↦ u ((s M).equivFin.symm i).val σ
  let aM (M : ℕ) : Fin (s M).card → ℝ := fun i ↦ lam ((s M).equivFin.symm i).val
  let γM (M : ℕ) : Lp ℂ 2 μq →L[ℂ] Lp ℂ 2 μq :=
    ∑ i : Fin (s M).card, (aM M i : ℂ) • rankOne ℂ (φM M i) (φM M i)
  have hφM_orth (M : ℕ) : Orthonormal ℂ (φM M) :=
    ⟨fun i ↦ hξ_norm _ (Finset.mem_filter.mp ((s M).equivFin.symm i).property).2,
      fun {i j} hij ↦ hξ_orth _ _ fun h ↦
        hij ((s M).equivFin.symm.injective (Subtype.ext h))⟩
  have hwM (M : ℕ) (i : Fin (s M).card) (σ : Fin q) :
      w12ToL2 (wM M i σ) = spinSliceCLM σ (φM M i) := hu_slice _ σ
  have haM_bounds (M : ℕ) (i : Fin (s M).card) : 0 ≤ aM M i ∧ aM M i ≤ 1 :=
    ⟨hlam_nn _, hlam_le1 _⟩
  have hsum_sM (M : ℕ) (f : ℕ → ℝ) (hf0 : ∀ n, lam n = 0 → f n = 0) :
      (∑ i : Fin (s M).card, f ((s M).equivFin.symm i).val) = ∑ n ∈ Finset.range M, f n := by
    have h1 : (∑ i : Fin (s M).card, f ((s M).equivFin.symm i).val) = ∑ n ∈ s M, f n :=
      (Fintype.sum_equiv (s M).equivFin.symm (fun i ↦ f ((s M).equivFin.symm i).val)
        (fun x ↦ f x.val) fun _ ↦ rfl).trans (Finset.sum_coe_sort (s M) f)
    rw [h1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hns ↦ ?_
    have h0 : lam n = 0 := by
      by_contra hne; exact hns (Finset.mem_filter.mpr ⟨hn, hne⟩)
    exact hf0 n h0
  have haM_sum (M : ℕ) : (∑ i : Fin (s M).card, aM M i) ≤ (Z : ℝ) := by
    rw [hsum_sM M lam fun _ h ↦ h]
    exact (hlam_sum.sum_le_tsum (Finset.range M) fun n _ ↦ hlam_nn n).trans
      (hlam_tsum.trans_le hγ_trZ)
  have hkin_le (M : ℕ) : spinKineticEnergy (γM M) ≤ spinKineticEnergy γ := by
    have h := (spinKineticEnergy_sum_rankOne (hwM M) (fun i ↦ (haM_bounds M i).1)).2
    rw [h, hkin_γ]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [hsum_sM M (fun n ↦ lam n * ∑ σ : Fin q, dirichletEnergy (u n σ))
      (fun n h0 ↦ by simp [h0])]
    exact hu_summable.sum_le_tsum (Finset.range M) fun n _ ↦
      mul_nonneg (hlam_nn n) (Finset.sum_nonneg fun _ _ ↦ dirichletEnergy_nonneg _)
  have hrho_γ :=
    spinOneBodyDensity_ae_eq_tsum_of_spectral hγ_pos hγ_tr hlam_nn hξ_norm hξ_orth hquad
  let cM (M : ℕ) (n : ℕ) : ℝ := if n < M then lam n else 0
  have hγM_pos (M : ℕ) : 0 ≤ γM M := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine Finset.sum_induction (fun i ↦ (aM M i : ℂ) • rankOne ℂ (φM M i) (φM M i))
      (fun T ↦ T.IsPositive) (fun _ _ ha hb ↦ ha.add hb) isPositive_zero fun i _ ↦ ?_
    exact (isPositive_rankOne_self (φM M i)).smul_of_nonneg
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (haM_bounds M i).1)
  have hγM_tr (M : ℕ) : (γM M).nuclearENorm ≠ ∞ := by
    have hle := nuclearENorm_sum_le Finset.univ
      (fun i : Fin (s M).card ↦ (aM M i : ℂ) • rankOne ℂ (φM M i) (φM M i))
    have hfin : (∑ i : Fin (s M).card,
        ((aM M i : ℂ) • rankOne ℂ (φM M i) (φM M i)).nuclearENorm) < ∞ := by
      refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
      rw [nuclearENorm_smul, nuclearENorm_rankOne]
      exact ENNReal.mul_lt_top eNorm_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top)
    exact (hle.trans_lt hfin).ne
  have hγM_sum (M : ℕ) (ψ : Lp ℂ 2 μq) :
      HasSum (fun n ↦ ((cM M n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) (γM M ψ) := by
    have hfin : (∑ n ∈ Finset.range M, ((cM M n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) = γM M ψ := by
      dsimp only [γM]
      rw [FunLike.coe_sum, Finset.sum_apply]
      have h1 : (∑ i : Fin (s M).card, ((aM M i : ℂ) • rankOne ℂ (φM M i) (φM M i)) ψ) =
          ∑ n ∈ s M, ((lam n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n := by
        refine (Fintype.sum_equiv (s M).equivFin.symm _
          (fun x : s M ↦ ((lam x.val : ℂ) * ⟪ξ x.val, ψ⟫_ℂ) • ξ x.val) fun i ↦ ?_).trans
          (Finset.sum_coe_sort (s M) (fun n ↦ ((lam n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n))
        simp only [smul_apply, rankOne_apply, smul_smul, aM, φM]
      rw [h1]
      symm
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hns ↦ ?_).trans ?_
      · have h0 : lam n = 0 := by
          by_contra hne; exact hns (Finset.mem_filter.mpr ⟨hn, hne⟩)
        simp [h0]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp [cM, Finset.mem_range.mp hn]
    rw [← hfin]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp [cM, Finset.mem_range.not.mp hn]
  have hγM_quad (M : ℕ) (ψ : Lp ℂ 2 μq) :
      HasSum (fun n ↦ cM M n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2) (⟪ψ, γM M ψ⟫_ℂ).re := by
    have hfin : (∑ n ∈ Finset.range M, ((cM M n : ℂ) * ⟪ξ n, ψ⟫_ℂ) • ξ n) = γM M ψ :=
      (hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        simp [cM, Finset.mem_range.not.mp hn]).unique (hγM_sum M ψ)
    have hval : (⟪ψ, γM M ψ⟫_ℂ).re = ∑ n ∈ Finset.range M, cM M n * ‖⟪ξ n, ψ⟫_ℂ‖ ^ 2 := by
      rw [← hfin, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [inner_smul_right, mul_assoc, ← inner_conj_symm ψ (ξ n), mul_comm ⟪ξ n, ψ⟫_ℂ,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hval]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [cM, Finset.mem_range.not.mp hn]
  have hrhoM_ae (M : ℕ) : spinOneBodyDensity (γM M) =ᵐ[volume]
      fun x : R3 ↦ ∑ n ∈ Finset.range M, ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2 := by
    have hspecM := spinOneBodyDensity_ae_eq_tsum_of_spectral (hγM_pos M) (hγM_tr M)
      (fun n ↦ by dsimp only [cM]; split_ifs <;> [exact hlam_nn n; exact le_rfl])
      (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [cM, h0]))
      hξ_orth (hγM_quad M)
    filter_upwards [hspecM] with x hx
    rw [hx, tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
      simp [cM, Finset.mem_range.not.mp hn]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [cM, Finset.mem_range.mp hn]
  have hrho_summable : ∀ᵐ x : R3 ∂volume,
      Summable (fun n : ℕ ↦ ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2) := by
    have hint_rho := integrable_spinOneBodyDensity hγ_pos hγ_tr
    have hmeas_sum (n : ℕ) : AEStronglyMeasurable (fun x : R3 ↦
        ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun σ _ ↦
        (((Lp.aestronglyMeasurable (spinSliceCLM σ (ξ n))).norm.pow 2).const_mul (lam n)).congr
          ((coeFn_spinSliceCLM σ (ξ n)).mono fun x hx ↦ by simp only [Pi.pow_apply]; rw [hx])
    have htsum_lt : (∫⁻ x : R3, ∑' n : ℕ, ENNReal.ofReal
        (∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2)) ≠ ∞ := by
      have hlint : ∀ n : ℕ, (∫⁻ x : R3, ENNReal.ofReal (∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2)) =
          ENNReal.ofReal (lam n * (if lam n = 0 then 0 else 1)) := by
        intro n
        by_cases h0 : lam n = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, mul_one]
          have hnorm1 : ‖ξ n‖ = 1 := hξ_norm n h0
          have hint_n : Integrable (fun x : R3 ↦ ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2) volume :=
            integrable_finsetSum Finset.univ fun σ _ ↦
              ((Lp.memLp (spinSliceCLM σ (ξ n))).norm.integrable_sq.const_mul (lam n)).congr
                ((coeFn_spinSliceCLM σ (ξ n)).mono fun x hx ↦ by dsimp only; rw [hx])
          rw [← ofReal_integral_eq_lintegral_ofReal hint_n (.of_forall fun x ↦
            Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hlam_nn n) (sq_nonneg _))]
          congr 1
          rw [integral_finsetSum Finset.univ fun σ _ ↦
            ((Lp.memLp (spinSliceCLM σ (ξ n))).norm.integrable_sq.const_mul (lam n)).congr
              ((coeFn_spinSliceCLM σ (ξ n)).mono fun x hx ↦ by dsimp only; rw [hx])]
          simp_rw [integral_const_mul, ← Finset.mul_sum]
          have hsq1 : (∑ σ : Fin q, ∫ x : R3, ‖ξ n (x, σ)‖ ^ 2) = 1 := by
            have h1 := integral_spinMeasure (fun z : SpinSpace R3 q ↦ ‖ξ n z‖ ^ 2)
              (Lp.memLp (ξ n)).norm.integrable_sq
            have h2 : (∫ z : SpinSpace R3 q, ‖ξ n z‖ ^ 2 ∂μq) = ‖ξ n‖ ^ 2 := by
              have hre := congrArg Complex.re (L2.inner_def (ξ n) (ξ n))
              have hlhs : (⟪ξ n, ξ n⟫_ℂ).re = ‖ξ n‖ ^ 2 := by
                rw [inner_self_eq_norm_sq_to_K]; simp [sq]
              have hrhs : (∫ z : SpinSpace R3 q, ⟪ξ n z, ξ n z⟫_ℂ ∂μq) =
                  ((∫ z : SpinSpace R3 q, ‖ξ n z‖ ^ 2 ∂μq : ℝ) : ℂ) := by
                refine (integral_congr_ae (.of_forall fun z ↦ ?_)).trans (integral_ofReal (𝕜 := ℂ))
                rw [RCLike.inner_apply', Complex.conj_mul']; norm_cast
              rw [hlhs, hrhs, Complex.ofReal_re] at hre; exact hre.symm
            rw [← h1, h2, hnorm1, one_pow]
          rw [hsq1, mul_one]
      rw [lintegral_tsum fun n ↦ (hmeas_sum n).aemeasurable.ennreal_ofReal]
      simp_rw [hlint]
      have hterm_le (n : ℕ) : ENNReal.ofReal (lam n * (if lam n = 0 then 0 else 1)) =
          ENNReal.ofReal (lam n) := by
        by_cases h0 : lam n = 0 <;> simp [h0]
      simp_rw [hterm_le, ← ENNReal.ofReal_tsum_of_nonneg hlam_nn hlam_sum]
      exact ENNReal.ofReal_ne_top
    have hm_tot : AEMeasurable (fun x : R3 ↦
        ∑' n : ℕ, ENNReal.ofReal (∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2)) volume :=
      AEMeasurable.tsum fun n ↦ (hmeas_sum n).aemeasurable.ennreal_ofReal
    filter_upwards [ae_lt_top' hm_tot htsum_lt] with x hx
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun σ _ ↦
      mul_nonneg (hlam_nn _) (sq_nonneg _))] using ENNReal.summable_toReal hx.ne
  have hrhoM_le (M : ℕ) : spinOneBodyDensity (γM M) ≤ᵐ[volume] spinOneBodyDensity γ := by
    filter_upwards [hrhoM_ae M, hrho_γ, hrho_summable] with x hM hγx hsum
    rw [hM, hγx]
    exact hsum.sum_le_tsum (Finset.range M) fun n _ ↦
      Finset.sum_nonneg fun σ _ ↦ mul_nonneg (hlam_nn n) (sq_nonneg _)
  have hdir_le (M : ℕ) :
      directCoulombEnergy (spinOneBodyDensity (γM M)) ≤
        directCoulombEnergy (spinOneBodyDensity γ) :=
    directCoulombEnergy_mono_of_ae_le hγ_adm (hrhoM_le M)
  have hnuc_lim : Tendsto (fun M ↦ ∫ x : R3, spinOneBodyDensity (γM M) x / ‖x‖) atTop
      (𝓝 (∫ x : R3, spinOneBodyDensity γ x / ‖x‖)) := by
    have hdom : Integrable (fun x : R3 ↦ spinOneBodyDensity γ x / ‖x‖) volume := by
      simpa only [sub_zero] using
        (integrable_and_integral_spinOneBodyDensity_div_norm_sub (0 : R3) zero_lt_one hγ_adm).1
    have hmeas (M : ℕ) : AEStronglyMeasurable
        (fun x : R3 ↦ spinOneBodyDensity (γM M) x / ‖x‖) volume := by
      have h : (fun x : R3 ↦
          (∑ n ∈ Finset.range M, ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2) * ‖x‖⁻¹) =ᵐ[volume]
          fun x : R3 ↦ spinOneBodyDensity (γM M) x / ‖x‖ :=
        (hrhoM_ae M).mono fun x hx ↦ by dsimp only; rw [hx, div_eq_mul_inv]
      refine AEStronglyMeasurable.congr ?_ h
      exact (Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun σ _ ↦
          (((Lp.aestronglyMeasurable (spinSliceCLM σ (ξ n))).norm.pow 2).const_mul (lam n)).congr
            ((coeFn_spinSliceCLM σ (ξ n)).mono fun x hx ↦ by simp only [Pi.pow_apply]; rw [hx])).mul
        continuous_norm.measurable.inv.aestronglyMeasurable
    have hbound (M : ℕ) : ∀ᵐ x : R3 ∂volume,
        ‖spinOneBodyDensity (γM M) x / ‖x‖‖ ≤ spinOneBodyDensity γ x / ‖x‖ := by
      filter_upwards [hrhoM_le M] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (spinOneBodyDensity_nonneg _ x) (norm_nonneg _))]
      exact div_le_div_of_nonneg_right hx (norm_nonneg _)
    have hpt : ∀ᵐ x : R3 ∂volume,
        Tendsto (fun M ↦ spinOneBodyDensity (γM M) x / ‖x‖) atTop
          (𝓝 (spinOneBodyDensity γ x / ‖x‖)) := by
      filter_upwards [ae_all_iff.mpr hrhoM_ae, hrho_γ, hrho_summable] with x hM hγx hsum
      have h1 : Tendsto (fun M ↦ (∑ n ∈ Finset.range M, ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2) /
            ‖x‖) atTop (𝓝 ((∑' n : ℕ, ∑ σ : Fin q, lam n * ‖ξ n (x, σ)‖ ^ 2) / ‖x‖)) :=
        hsum.hasSum.tendsto_sum_nat.div_const ‖x‖
      rw [hγx]
      exact h1.congr fun M ↦ by rw [hM M]
    exact tendsto_integral_of_dominated_convergence (fun x ↦ spinOneBodyDensity γ x / ‖x‖)
      hmeas hdom hbound hpt
  have hex_lim : Tendsto (fun M ↦ exchangeEnergy (γM M)) atTop (𝓝 (exchangeEnergy γ)) := by
    have hγ_hs : γ.IsHilbertSchmidt := isHilbertSchmidt_of_nonneg_traceClass hγ_pos hγ_tr
    have hγ_sum := hasSum_spectral_apply hγ_pos hlam_nn hξ_norm hξ_orth hquad
    have hγM_hs (M : ℕ) : (γM M).IsHilbertSchmidt :=
      isHilbertSchmidt_of_nonneg_traceClass (hγM_pos M) (hγM_tr M)
    have hball_eq (M : ℕ) (r : ℝ) (z : R3) :
        (∫⁻ p, ENNReal.ofReal
            (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel (γM M) p‖ ^ 2 *
              ballIndicator r z p.2.1) ∂ν) =
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, ENNReal.ofReal (lam m * lam n *
            ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2) := by
      rw [lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum (hγM_hs M)
        (fun n ↦ by dsimp only [cM]; split_ifs <;> [exact hlam_nn n; exact le_rfl])
        (fun n hn ↦ hξ_norm n fun h0 ↦ hn (by simp [cM, h0]))
        hξ_orth (hγM_sum M) r z]
      rw [tsum_eq_sum (s := Finset.range M) fun m hm ↦ by
        simp [cM, Finset.mem_range.not.mp hm]]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [tsum_eq_sum (s := Finset.range M) fun n hn ↦ by
        simp [cM, Finset.mem_range.not.mp hn]]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [cM, Finset.mem_range.mp hm, Finset.mem_range.mp hn]; rfl
    have hball_γ (r : ℝ) (z : R3) :
        (∫⁻ p, ENNReal.ofReal
            (ballIndicator r z p.1.1 * ‖hilbertSchmidtKernel γ p‖ ^ 2 *
              ballIndicator r z p.2.1) ∂ν) =
          ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal (lam m * lam n *
            ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2) :=
      lintegral_ballIndicator_hilbertSchmidtKernel_sq_eq_tsum hγ_hs hlam_nn hξ_norm hξ_orth hγ_sum
        r z
    have hball_aem (M : ℕ) (r : ℝ) :
        AEMeasurable (fun z : R3 ↦ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
          ENNReal.ofReal (lam m * lam n *
            ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2)) volume := by
      refine Finset.aemeasurable_fun_sum _ fun m _ ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ ?_
      have hprod_m : AEStronglyMeasurable (fun p : R3 × SpinSpace R3 q ↦
          (ballIndicator r p.1 p.2.1 : ℂ) * (ξ m p.2 * star (ξ n p.2)))
          (volume.prod μq) := by
        have hb : Measurable (fun p : R3 × SpinSpace R3 q ↦ (ballIndicator r p.1 p.2.1 : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_ballIndicator_uncurry.comp
              (measurable_const.prodMk (measurable_fst.prodMk measurable_snd.fst)))
        have hξ1 := (Lp.aestronglyMeasurable (ξ m)).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure R3)) (ν := μq))
        have hξ2 := (Lp.aestronglyMeasurable (ξ n)).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure R3)) (ν := μq))
        exact hb.aestronglyMeasurable.mul (hξ1.mul hξ2.star)
      exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (aemeasurable_const.mul ((continuous_norm.pow 2).measurable.comp_aemeasurable
          hprod_m.integral_prod_right'.aemeasurable))
    have houter_aem (M : ℕ) :
        AEMeasurable (fun r : ℝ ↦ ENNReal.ofReal (1 / r ^ 5) *
          ∫⁻ z : R3, ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
            ENNReal.ofReal (lam m * lam n *
              ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2))
          (volume.restrict (Set.Ioi 0)) := by
      refine (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.div (measurable_id.pow_const 5))).aemeasurable.mul ?_
      have hrz : AEMeasurable (fun p : ℝ × R3 ↦ ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
          ENNReal.ofReal (lam m * lam n *
            ‖∫ x, (ballIndicator p.1 p.2 x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2))
          ((volume.restrict (Set.Ioi 0)).prod volume) := by
        refine Finset.aemeasurable_fun_sum _ fun m _ ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ ?_
        have hprod_m : AEStronglyMeasurable (fun q0 : (ℝ × R3) × SpinSpace R3 q ↦
            (ballIndicator q0.1.1 q0.1.2 q0.2.1 : ℂ) * (ξ m q0.2 * star (ξ n q0.2)))
            (((volume.restrict (Set.Ioi 0)).prod volume).prod μq) := by
          have hb : Measurable (fun q0 : (ℝ × R3) × SpinSpace R3 q ↦
              (ballIndicator q0.1.1 q0.1.2 q0.2.1 : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp
              (measurable_ballIndicator_uncurry.comp
                (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.fst)))
          have hξ1 := (Lp.aestronglyMeasurable (ξ m)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd
              (μ := ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure R3))
              (ν := μq))
          have hξ2 := (Lp.aestronglyMeasurable (ξ n)).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd
              (μ := ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure R3))
              (ν := μq))
          exact hb.aestronglyMeasurable.mul (hξ1.mul hξ2.star)
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (aemeasurable_const.mul ((continuous_norm.pow 2).measurable.comp_aemeasurable
            hprod_m.integral_prod_right'.aemeasurable))
      exact hrz.lintegral_prod_right'
    have hmono_z (r : ℝ) : Monotone (fun M (z : R3) ↦
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
          ENNReal.ofReal (lam m * lam n *
            ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2)) :=
      fun _ _ h z ↦
        (Finset.sum_le_sum_of_subset (Finset.range_mono h)).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h))
    have hmono_r : Monotone (fun M (r : ℝ) ↦ ENNReal.ofReal (1 / r ^ 5) *
        ∫⁻ z : R3, ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
          ENNReal.ofReal (lam m * lam n *
            ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2)) :=
      fun _ _ h r ↦ mul_le_mul_of_nonneg_left (lintegral_mono (hmono_z r h)) zero_le
    have hex_γM_eq (M : ℕ) : exchangeEnergyENorm (γM M) =
        ENNReal.ofReal (1 / (2 * Real.pi)) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
            ∫⁻ z : R3, ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M,
              ENNReal.ofReal (lam m * lam n *
                ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2) := by
      rw [exchangeEnergyENorm_eq_ballIndicator_lintegral (γM M)]
      congr 1; refine lintegral_congr fun r ↦ ?_
      congr 1; refine lintegral_congr fun z ↦ hball_eq M r z
    have hex_γ_eq : exchangeEnergyENorm γ =
        ENNReal.ofReal (1 / (2 * Real.pi)) *
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / r ^ 5) *
            ∫⁻ z : R3, ∑' m : ℕ, ∑' n : ℕ,
              ENNReal.ofReal (lam m * lam n *
                ‖∫ x, (ballIndicator r z x.1 : ℂ) * (ξ m x * star (ξ n x)) ∂μq‖ ^ 2) := by
      rw [exchangeEnergyENorm_eq_ballIndicator_lintegral γ]
      congr 1; refine lintegral_congr fun r ↦ ?_
      congr 1; refine lintegral_congr fun z ↦ hball_γ r z
    have hiSup_eq : (⨆ M : ℕ, exchangeEnergyENorm (γM M)) = exchangeEnergyENorm γ := by
      simp_rw [hex_γM_eq]; rw [hex_γ_eq]
      rw [← ENNReal.mul_iSup, ← lintegral_iSup' houter_aem (.of_forall fun r M₁ M₂ h ↦ hmono_r h r)]
      congr 1; refine lintegral_congr fun r ↦ ?_
      rw [← ENNReal.mul_iSup,
        ← lintegral_iSup' (fun M ↦ hball_aem M r) (.of_forall fun z M₁ M₂ h ↦ hmono_z r h z)]
      congr 1; refine lintegral_congr fun z ↦ ?_
      exact iSup_range_double_sum_ennreal _
    have hmono_ex : Monotone (fun M : ℕ ↦ exchangeEnergyENorm (γM M)) := by
      intro M₁ M₂ h
      dsimp only
      rw [hex_γM_eq M₁, hex_γM_eq M₂]
      exact mul_le_mul_of_nonneg_left (setLIntegral_mono_ae' measurableSet_Ioi
        (.of_forall fun r _ ↦ hmono_r h r)) zero_le
    have htend_enn : Tendsto (fun M ↦ exchangeEnergyENorm (γM M)) atTop
        (𝓝 (exchangeEnergyENorm γ)) := by
      rw [← hiSup_eq]
      exact tendsto_atTop_iSup hmono_ex
    simp_rw [exchangeEnergy_def]
    exact (ENNReal.continuousAt_toReal (exchangeEnergyENorm_self_ne_top hγ_adm)).tendsto.comp
      htend_enn
  have hlim_sub : Tendsto (fun M ↦
      (Z : ℝ) * (∫ x : R3, spinOneBodyDensity (γM M) x / ‖x‖) + exchangeEnergy (γM M)) atTop
      (𝓝 ((Z : ℝ) * (∫ x : R3, spinOneBodyDensity γ x / ‖x‖) + exchangeEnergy γ)) :=
    (tendsto_const_nhds.mul hnuc_lim).add hex_lim
  have hev := hlim_sub.eventually (Ioi_mem_nhds (sub_lt_self
    ((Z : ℝ) * (∫ x : R3, spinOneBodyDensity γ x / ‖x‖) + exchangeEnergy γ) hε))
  have hexM := hev.exists
  let M := hexM.choose
  have hM_gt : (Z : ℝ) * (∫ x : R3, spinOneBodyDensity γ x / ‖x‖) + exchangeEnergy γ - ε <
      (Z : ℝ) * (∫ x : R3, spinOneBodyDensity (γM M) x / ‖x‖) + exchangeEnergy (γM M) :=
    hexM.choose_spec
  have hE_le : hartreeFockEnergy (Z : ℝ) (γM M) ≤ hartreeFockEnergy (Z : ℝ) γ + ε := by
    rw [hartreeFockEnergy_def, hartreeFockEnergy_def, spinNuclearAttraction_def,
      spinNuclearAttraction_def]
    have hk := hkin_le M
    have hd := hdir_le M
    linarith
  exact ⟨(s M).card, φM M, wM M, aM M, hφM_orth M, hwM M, haM_bounds M, haM_sum M, hE_le⟩

end SpectralTruncation

/-! ### 3. Lieb's Variational Principle -/

section MainTheorem

private lemma atomicGroundStateEnergy_le_hartreeFockEnergy_add {q Z : ℕ} (hq : 1 ≤ q)
    {γ : Lp ℂ 2 (spinMeasure R3 q) →L[ℂ] Lp ℂ 2 (spinMeasure R3 q)}
    (hγ : IsParticleBoundedDensityMatrix (Z : ℝ) γ) {ε : ℝ} (hε : 0 < ε) :
    LiebThirring.atomicGroundStateEnergy q Z ≤ hartreeFockEnergy (Z : ℝ) γ + ε := by
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨M, φ, w, a, hφ_orth, hw, ha_bounds, ha_sum, hstep1⟩ :=
    exists_finiteRank_approx_hartreeFockEnergy hγ hε3
  obtain ⟨S, hSZ, hstep2⟩ :=
    projection_subset_energy_le hφ_orth hw (fun i ↦ (ha_bounds i).1) (fun i ↦ (ha_bounds i).2)
      ha_sum
  let e : Fin S.card ≃ S := S.equivFin.symm
  let ψ0 : Fin S.card → Lp ℂ 2 (spinMeasure R3 q) := fun i ↦ φ (e i).val
  let w0 : Fin S.card → Fin q → W12 := fun i σ ↦ w (e i).val σ
  have hψ0_orth : Orthonormal ℂ ψ0 :=
    ⟨fun i ↦ hφ_orth.1 (e i).val, fun {i j} hij ↦
      hφ_orth.2 (fun h ↦ hij (e.injective (Subtype.ext h)))⟩
  have hw0 (i : Fin S.card) (σ : Fin q) : w12ToL2 (w0 i σ) = spinSliceCLM σ (ψ0 i) :=
    hw (e i).val σ
  obtain ⟨u1, ψ1, hu1_cd, hu1_cpt, hψ1_ae, hψ1_orth, hstep3⟩ :=
    exists_smooth_orthonormal_approx_hartreeFockEnergy (Z : ℝ) hψ0_orth hw0 hε3
  obtain ⟨v2, ψ2, hv2_cd, hv2_cpt, hψ2_ae, hψ2_orth, hstep4⟩ :=
    exists_padded_smooth_orthonormal_hartreeFockEnergy hq hSZ hu1_cd hu1_cpt hψ1_ae hψ1_orth hε3
  have hstep5 := atomicGroundStateEnergy_le_hartreeFockEnergy_of_smooth_orthonormal
    hq Z hv2_cd hv2_cpt hψ2_ae hψ2_orth
  linarith

/-- **Lieb's Variational Principle (1981, Phys. Rev. Lett. 46, 457–459)**: for every spin
multiplicity $q \ge 1$ and nuclear charge $Z \in \mathbb{N}$, the neutral atomic quantum ground
state energy is bounded above by the neutral Hartree–Fock ground state energy over all admissible
fermionic one-body density matrices with $\mathrm{tr}(\gamma) \le Z$:
$$E_{\mathrm{Q}}(q, Z) \le E_{\mathrm{HF}}(q, Z).$$ -/
theorem atomicGroundStateEnergy_le_hartreeFockGroundStateEnergy
    {q : ℕ} (hq : 1 ≤ q) (Z : ℕ) :
    LiebThirring.atomicGroundStateEnergy q Z ≤
      LiebThirring.hartreeFockGroundStateEnergy q Z := by
  rcases Nat.eq_zero_or_pos Z with rfl | _
  · rw [atomicGroundStateEnergy_zero, hartreeFockGroundStateEnergy_zero]
  · rw [hartreeFockGroundStateEnergy_def]
    refine le_csInf ⟨_, 0, isParticleBoundedDensityMatrix_zero (Nat.cast_nonneg Z), rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact le_of_forall_pos_le_add fun ε hε ↦
      atomicGroundStateEnergy_le_hartreeFockEnergy_add hq hγ hε

end MainTheorem

end PaperLib.LiebThirring

end
