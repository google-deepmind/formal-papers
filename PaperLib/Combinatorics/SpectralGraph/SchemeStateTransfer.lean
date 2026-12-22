/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.AssociationScheme.Eigenmatrix
public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Combinatorics.SimpleGraph.Transitive

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Integrality, Monogamy, Complement Transfer, and State Transfer in Association Schemes

This module develops structural obstructions and characterizations for continuous-time quantum walk
periodicity and perfect state transfer (PST) on finite simple graphs, culminating in the
Coutinho–Godsil–Guo–Vanhove theory of PST in symmetric association schemes:

1. **Integrality & Godsil's periodicity criterion**: adjacency eigenvalues are integral over `ℤ`;
   integer eigenvalue support or spectrum implies `U_G(2π) = 1` and graph periodicity.
2. **Kay's monogamy, stabilizer rigidity & complete graphs**: PST from `u` targets at most one
   vertex; automorphisms fixing `u` fix its PST partner; `⊤` admits PST iff `u ≠ v ∧ |V| = 2`.
3. **Complement & vertex-transitive PST**: on `d`-regular `G`, `τ * |V| = m * (2π)` yields
   `(Gᶜ).quantumWalk τ = exp (-i τ) • G.quantumWalk (-τ)`; vertex-transitive PST forces a
   fixed-point-free involution permutation matrix, zero trace, and `Even |V|`.
4. **Coutinho–Godsil–Guo–Vanhove theorems**: for `X` with `X.adjMatrix ℂ ∈ boseMesnerSubmodule`:
   `E j x x = m_j / |V| ≠ 0`, regularity, full vertex eigenvalue support, class-of-scheme involution
   permutation matrix `A t = σ.permMatrix ℂ` (`valency A t = 1`), integer eigenvalues, and the
   `2`-adic valuation (`emultiplicity 2`) partition on `{j | A t * E j = ± E j}`.

## Main declarations

- **Integrality & periodicity**: `SimpleGraph.isIntegral_of_mem_spectrumMultiset`,
  `SimpleGraph.mem_range_ratCast_iff_mem_range_intCast_of_mem_spectrumMultiset`,
  `SimpleGraph.quantumWalk_two_pi_apply_diag_of_eigenvalueSupport_subset_int`,
  `SimpleGraph.quantumWalk_two_pi_mulVec_single_of_eigenvalueSupport_subset_int`,
  `SimpleGraph.isPeriodicAt_two_pi_of_eigenvalueSupport_subset_int`,
  `SimpleGraph.quantumWalk_two_pi_eq_one_of_spectrum_subset_int`,
  `SimpleGraph.isPeriodicGraph_of_spectrum_subset_int`.
- **Monogamy & complete graphs**: `SimpleGraph.HasPerfectStateTransferAt.eq_of_left`,
  `SimpleGraph.HasPerfectStateTransfer.eq_of_left`,
  `SimpleGraph.HasPerfectStateTransfer.eq_of_right`,
  `SimpleGraph.HasPerfectStateTransfer.aut_eq_of_eq`,
  `SimpleGraph.not_hasPrettyGoodStateTransfer_top_of_three_le_card`,
  `SimpleGraph.not_hasPerfectStateTransfer_top_of_three_le_card`,
  `SimpleGraph.hasPerfectStateTransferAt_top_of_card_eq_two`,
  `SimpleGraph.hasPerfectStateTransfer_top_iff`.
- **Complement & vertex-transitive PST**: `SimpleGraph.IsRegularOfDegree.quantumWalk_compl`,
  `SimpleGraph.HasPerfectStateTransferAt.compl_of_isRegularOfDegree`,
  `SimpleGraph.HasPerfectStateTransferAt.compl_of_isRegularOfDegree_of_eq_mul_div`,
  `SimpleGraph.IsVertexTransitive.exists_permMatrix_of_hasPerfectStateTransferAt`,
  `SimpleGraph.IsVertexTransitive.trace_quantumWalk_eq_zero_of_hasPerfectStateTransferAt`,
  `SimpleGraph.IsVertexTransitive.even_card_of_hasPerfectStateTransfer`.
- **Association scheme PST**: `IsAssociationScheme.IsPrimitiveIdempotentBasis.diag_apply_eq`,
  `IsAssociationScheme.IsPrimitiveIdempotentBasis.diag_apply_ne_zero`,
  `IsSymmAssociationScheme.exists_isRegularOfDegree_of_adjMatrix_mem_boseMesner`,
  `IsSymmAssociationScheme.isRegularOfDegree_of_adjMatrix_mem_boseMesner`,
  `IsSymmAssociationScheme.existsUnique_real_eigenvalue_of_adjMatrix_mem_boseMesner`,
  `IsSymmAssociationScheme.spectralProj_eq_sum_of_adjMatrix_mem_boseMesner`,
  `IsSymmAssociationScheme.eigenvalueSupport_eq_spectrum_of_adjMatrix_mem_boseMesner`,
  `IsSymmAssociationScheme.quantumWalk_eq_sum_idempotent_of_adjMatrix_mem_boseMesner`,
  `IsSymmAssociationScheme.quantumWalk_mem_boseMesnerSubmodule`,
  `IsSymmAssociationScheme.exists_permMatrix_of_hasPerfectStateTransferAt`,
  `IsSymmAssociationScheme.even_card_of_hasPerfectStateTransfer_boseMesner`,
  `IsSymmAssociationScheme.spectrum_subset_int_of_hasPerfectStateTransfer`,
  `IsSymmAssociationScheme.existsUnique_int_eigenvalue_of_hasPerfectStateTransfer`,
  `IsSymmAssociationScheme.emultiplicity_two_sub_of_hasPerfectStateTransferAt`,
  `IsSymmAssociationScheme.exists_scheme_pst_decomposition`,
  `IsSymmAssociationScheme.toSimpleGraph_exists_scheme_pst_decomposition`.
- **Concrete witnesses**: `SimpleGraph.toSimpleGraph_completeSchemeAdj_fin_two_eq_pathGraph_two`,
  `SimpleGraph.hasPerfectStateTransferAt_completeSchemeAdj_fin_two`,
  `SimpleGraph.not_hasPerfectStateTransfer_top_fin_three`,
  `SimpleGraph.spectrum_cycleGraph_four_subset_int`,
  `SimpleGraph.quantumWalk_cycleGraph_four_two_pi`, `SimpleGraph.isPeriodicGraph_cycleGraph_four`.

## References

* Bahman Ahmadi, M. H. Shirdareh Haghighi, Ahmad Mokhtar, *Perfect quantum state transfer on the
  Johnson scheme*, arXiv:1710.09096 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### Shared Exponential, Phase-Parity, and Fixed-Point-Free Involution Helpers -/

section SharedHelpers

private lemma eq_of_smul_eq_smul_of_ne_zero {V : Type*} {M : Matrix V V ℂ} (hM : M ≠ 0)
    {a b : ℂ} (h : a • M = b • M) : a = b :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right hM)

private lemma adjMatrix_mul_allOnes_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℂ * AssociationScheme.allOnes V ℂ = (d : ℂ) • AssociationScheme.allOnes V ℂ := by
  classical
  ext x y
  have hdeg : (∑ z : V, if G.Adj x z then (1 : ℂ) else 0) = (G.degree x : ℂ) := by
    rw [← Finset.sum_filter, show Finset.univ.filter (G.Adj x) = G.neighborFinset x by
      ext z; simp [SimpleGraph.mem_neighborFinset], Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  simp [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, hdeg, hreg x]

private lemma exp_sum_smul_of_orthogonal_idempotents {V J : Type*} [Fintype V] [DecidableEq V]
    [Fintype J] [DecidableEq J] {E : J → Matrix V V ℂ}
    (hmul : ∀ j l, E j * E l = if j = l then E j else 0) (hsum : ∑ j, E j = 1) (c : J → ℂ) :
    NormedSpace.exp (∑ j, c j • E j) = ∑ j, Complex.exp (c j) • E j := by
  have hpow (k : ℕ) : (∑ j, c j • E j) ^ k = ∑ j, (c j) ^ k • E j := by
    induction k with
    | zero => simpa using hsum.symm
    | succ k ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; simp_rw [Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul]
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj]) (by simp)]; simp [pow_succ]
  rw [NormedSpace.exp_eq_tsum_rat]
  have hterm (k : ℕ) : (k.factorial : ℚ)⁻¹ • (∑ j, c j • E j) ^ k =
      ∑ j, ((k.factorial : ℚ)⁻¹ • (c j) ^ k) • E j := by
    rw [hpow k, Finset.smul_sum]; simp_rw [smul_assoc]
  simp_rw [hterm]
  refine (hasSum_sum fun j _ ↦ ?_).tsum_eq
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (c j) ^ k) (Complex.exp (c j)) := by
    simpa [Complex.exp_eq_exp_ℂ, Rat.smul_def, div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (c j)
  exact hexp.smul_const (E j)

private lemma exists_int_mul_pi_of_exp_eq_sign {x : ℝ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hexp : Complex.exp (Complex.I * (x : ℂ)) = (s : ℂ)) :
    ∃ m : ℤ, x = (m : ℝ) * Real.pi ∧ (Even m ↔ s = 1) := by
  rcases hs with rfl | rfl
  · obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by simpa using hexp)
    have hI : Complex.I * (x : ℂ) = Complex.I * ((((2 * k : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by
      rw [hk]; push_cast; ring
    exact ⟨2 * k, Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI), by simp⟩
  · have hexp1 : Complex.exp (Complex.I * ((x - Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, hexp,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
      norm_num
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hI : Complex.I * ((x - Real.pi : ℝ) : ℂ) =
        Complex.I * ((((2 * k : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) := by rw [hk]; push_cast; ring
    have hsub : x - Real.pi = ((2 * k : ℤ) : ℝ) * Real.pi :=
      Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI)
    refine ⟨2 * k + 1, by push_cast at hsub ⊢; linarith, ?_⟩
    simp only [show ((-1 : ℤ) = 1) ↔ False by decide, iff_false]
    rintro ⟨r, hr⟩; omega

private lemma fixedPointFree_involutive_perm_props {V : Type*} [Fintype V] [DecidableEq V]
    {f : V → V} (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {u v : V} (hfuv : f u = v) :
    let σ : Equiv.Perm V := ⟨f, f, hinv, hinv⟩
    orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧ σ u = v ∧
      (σ.permMatrix ℂ).trace = 0 ∧ Even (Fintype.card V) := by
  let σ : Equiv.Perm V := ⟨f, f, hinv, hinv⟩
  have hσ (x : V) : σ x = f x := rfl
  have hσ_sq : σ ^ 2 = 1 := by ext x; exact hinv x
  have hord : orderOf σ = 2 :=
    orderOf_eq_prime hσ_sq (fun h1 ↦ hne u (Equiv.Perm.ext_iff.mp h1 u))
  have hfix : Function.fixedPoints σ = ∅ := by ext x; simp [Function.IsFixedPt, hσ, hne x]
  have htr : (σ.permMatrix ℂ).trace = 0 := by simp [Matrix.trace_permutation, hfix]
  have heven : Even (Fintype.card V) := by
    let e := Fintype.equivFin V
    let τ : Equiv.Perm (Fin (Fintype.card V)) := e.symm.trans (σ.trans e)
    have hτ_inv (i : Fin (Fintype.card V)) : τ (τ i) = i := by simp [τ, hσ, hinv (e.symm i)]
    have hτ_ne (i : Fin (Fintype.card V)) : τ i ≠ i := fun h ↦
      hne (e.symm i) (by simpa [τ, hσ] using congrArg e.symm h)
    let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ i < τ i
    let T : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ τ i < i
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : S ∪ T = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S, T]
      exact lt_or_gt_of_ne (hτ_ne i).symm
    have hT_eq : T = S.image τ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S, T]
      exact ⟨fun hi ↦ ⟨τ i, by rwa [hτ_inv i], hτ_inv i⟩,
        fun ⟨j, hj, hij⟩ ↦ by subst hij; rwa [hτ_inv j]⟩
    have hcard : (Finset.univ : Finset (Fin (Fintype.card V))).card = Fintype.card V := by simp
    rw [← hcard, ← hunion, Finset.card_union_of_disjoint hdisj, hT_eq,
      Finset.card_image_of_injective _ τ.injective]
    exact ⟨S.card, rfl⟩
  exact ⟨hord, hfix, hfuv, htr, heven⟩

private lemma even_card_of_orderOf_eq_two_of_fixedPoints_empty {V : Type*} [Fintype V]
    (u : V) {σ : Equiv.Perm V} (hord : orderOf σ = 2)
    (hfix : Function.fixedPoints σ = ∅) : Even (Fintype.card V) := by
  classical
  have hinv : Function.Involutive (σ : V → V) := fun x ↦ by
    have hsq : σ ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
    simpa [sq, Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp hsq x
  have hne (x : V) : σ x ≠ x := fun hx ↦ by
    have hmem : x ∈ Function.fixedPoints σ := hx
    rw [hfix] at hmem; exact hmem
  exact (fixedPointFree_involutive_perm_props hinv hne (rfl : σ u = σ u)).2.2.2.2

end SharedHelpers

namespace SimpleGraph

/-! ### 1. Eigenvalue Integrality and Godsil's Periodicity Criterion -/

section IntegralityAndPeriodicity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every real adjacency eigenvalue of a finite simple graph `G` is integral over `ℤ`. -/
theorem isIntegral_of_mem_spectrumMultiset {θ : ℝ} (hθ : θ ∈ G.spectrumMultiset) :
    IsIntegral ℤ θ := by
  have heval := (G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero θ).mp hθ
  have hmap : G.adjMatrix ℝ = (G.adjMatrix ℤ).map (algebraMap ℤ ℝ) := by
    ext x y; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
  rwa [← Polynomial.eval_map, ← Matrix.charpoly_map, ← hmap]

/-- An adjacency eigenvalue `θ ∈ G.spectrumMultiset` is rational if and only if it is an integer. -/
theorem mem_range_ratCast_iff_mem_range_intCast_of_mem_spectrumMultiset {θ : ℝ}
    (hθ : θ ∈ G.spectrumMultiset) :
    θ ∈ Set.range ((↑) : ℚ → ℝ) ↔ θ ∈ Set.range ((↑) : ℤ → ℝ) :=
  (G.isIntegral_of_mem_spectrumMultiset hθ).mem_range_ratCast_iff

/-- **Godsil's integrality criterion (vertex-local diagonal)**: if every eigenvalue in
`G.eigenvalueSupport u` is an integer, then `G.quantumWalk (2 * Real.pi) u u = 1`. -/
theorem quantumWalk_two_pi_apply_diag_of_eigenvalueSupport_subset_int {u : V}
    (hint : ∀ θ ∈ G.eigenvalueSupport u, θ ∈ Set.range ((↑) : ℤ → ℝ)) :
    G.quantumWalk (2 * Real.pi) u u = 1 := by
  rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport]
  have hterm : ∀ θ ∈ G.eigenvalueSupport u,
      Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
        (G.spectralProj θ u u : ℂ) := fun θ hθ ↦ by
    obtain ⟨k, rfl⟩ := hint θ hθ
    rw [Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
  have hdiag : ∑ θ ∈ G.eigenvalueSupport u, G.spectralProj θ u u = 1 := by
    simpa using G.sum_pow_mul_spectralProj_eigenvalueSupport_diag u 0
  simp [hdiag]

/-- **Godsil's integrality criterion (vertex-local vector)**: if every eigenvalue in
`G.eigenvalueSupport u` is an integer, then `G.quantumWalk (2 * Real.pi) *ᵥ e_u = e_u`. -/
theorem quantumWalk_two_pi_mulVec_single_of_eigenvalueSupport_subset_int {u : V}
    (hint : ∀ θ ∈ G.eigenvalueSupport u, θ ∈ Set.range ((↑) : ℤ → ℝ)) :
    G.quantumWalk (2 * Real.pi) *ᵥ Pi.single u 1 = Pi.single u 1 := by
  simpa using (G.quantumWalk_mulVec_single_eq_smul_iff (2 * Real.pi) u u 1).mpr
    ⟨G.quantumWalk_two_pi_apply_diag_of_eigenvalueSupport_subset_int hint, norm_one⟩

/-- **Godsil's integrality criterion (vertex-local periodicity)**: if every eigenvalue in
`G.eigenvalueSupport u` is an integer, then `G` is periodic at `u` with period `2 * Real.pi`. -/
theorem isPeriodicAt_two_pi_of_eigenvalueSupport_subset_int {u : V}
    (hint : ∀ θ ∈ G.eigenvalueSupport u, θ ∈ Set.range ((↑) : ℤ → ℝ)) :
    G.IsPeriodicAt u (2 * Real.pi) :=
  (G.isPeriodicAt_iff_norm_eq_one u (2 * Real.pi)).mpr ⟨by positivity,
    by rw [G.quantumWalk_two_pi_apply_diag_of_eigenvalueSupport_subset_int hint, norm_one]⟩

/-- **Godsil's integrality criterion (matrix form)**: if every adjacency eigenvalue
`θ ∈ G.spectrumMultiset.toFinset` is an integer, then `G.quantumWalk (2 * Real.pi) = 1`. -/
theorem quantumWalk_two_pi_eq_one_of_spectrum_subset_int
    (hint : ∀ θ ∈ G.spectrumMultiset.toFinset, θ ∈ Set.range ((↑) : ℤ → ℝ)) :
    G.quantumWalk (2 * Real.pi) = 1 := by
  rw [G.quantumWalk_eq_sum_spectralProj]
  have hterm : ∀ θ ∈ G.spectrumMultiset.toFinset,
      Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (θ : ℂ)) •
        (G.spectralProj θ).map Complex.ofRealHom =
        (G.spectralProj θ).map Complex.ofRealHom := fun θ hθ ↦ by
    obtain ⟨k, rfl⟩ := hint θ hθ
    rw [Complex.exp_eq_one_iff.mpr ⟨k, by push_cast; ring⟩, one_smul]
  rw [Finset.sum_congr rfl hterm, G.spectrumMultiset_def]
  ext x y
  have hsum := congrArg (fun M : Matrix V V ℝ ↦ M x y) G.sum_spectralProj_eq_one
  simp only [Matrix.sum_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe] at hsum ⊢
  rw [← Complex.ofReal_sum, hsum]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-- **Godsil's integrality criterion for graph periodicity**: if every adjacency eigenvalue
`θ ∈ G.spectrumMultiset.toFinset` is an integer, then `G` is a periodic graph. -/
theorem isPeriodicGraph_of_spectrum_subset_int
    (hint : ∀ θ ∈ G.spectrumMultiset.toFinset, θ ∈ Set.range ((↑) : ℤ → ℝ)) :
    G.IsPeriodicGraph :=
  G.isPeriodicGraph_def.mpr ⟨2 * Real.pi, fun u ↦ (G.isPeriodicAt_iff_norm_eq_one u _).mpr
    ⟨by positivity, by simp [G.quantumWalk_two_pi_eq_one_of_spectrum_subset_int hint]⟩⟩

end IntegralityAndPeriodicity

/-! ### 2. Kay's Monogamy Theorem, Automorphism Stabilizer Rigidity, and Complete Graphs -/

section MonogamyAndCompleteGraphs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma exists_phase_multiples_of_pstAt {u v : V} {τ θ₀ : ℝ}
    (hpst : G.HasPerfectStateTransferAt u v τ) (hθ₀ : θ₀ ∈ G.eigenvalueSupport u) :
    ∃ (ε : ℝ → ℤ) (M : ℝ → ℤ),
      G.eigenvalueSupport v = G.eigenvalueSupport u ∧
      (∀ θ, ε θ = 1 ∨ ε θ = -1) ∧
      (∀ θ, G.spectralProj θ *ᵥ Pi.single v 1 = (ε θ : ℝ) • (G.spectralProj θ *ᵥ Pi.single u 1)) ∧
      (∀ θ ∈ G.eigenvalueSupport u,
        τ * (θ₀ - θ) = (M θ : ℝ) * Real.pi ∧ (Even (M θ) ↔ ε θ₀ = ε θ)) ∧
      (∃ θ₁ ∈ G.eigenvalueSupport u, ¬ Even (M θ₁)) := by
  have hpst_ex : G.HasPerfectStateTransfer u v := (G.hasPerfectStateTransfer_def u v).mpr ⟨τ, hpst⟩
  have hpgst := hpst_ex.hasPrettyGoodStateTransfer
  have hsupp_v : G.eigenvalueSupport v = G.eigenvalueSupport u := hpgst.eigenvalueSupport_eq.symm
  obtain ⟨huv_ne, _, γ, hγ, hmul⟩ := (G.hasPerfectStateTransferAt_def u v τ).mp hpst
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
  have hex_sign (θ : ℝ) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      G.spectralProj θ *ᵥ Pi.single v 1 = (s : ℝ) • (G.spectralProj θ *ᵥ Pi.single u 1) := by
    rcases (G.areStronglyCospectral_def u v).mp hpgst.areStronglyCospectral θ with heq | hneg
    · exact ⟨1, Or.inl rfl, by simpa using heq.symm⟩
    · exact ⟨-1, Or.inr rfl, by simpa using neg_eq_iff_eq_neg.mp hneg.symm⟩
  choose ε hε_sign hε_vec using hex_sign
  have hε_exp : ∀ θ ∈ G.eigenvalueSupport u,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = γ * (ε θ : ℂ) := fun θ hθ ↦ by
    have hproj := congrArg (fun x : V → ℂ ↦ ((G.spectralProj θ).map Complex.ofRealHom *ᵥ x) u) hmul
    have hlhs :
        ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (G.quantumWalk τ *ᵥ Pi.single u 1)) u =
          Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) := by
      rw [Matrix.mulVec_mulVec, G.spectralProj_map_mul_quantumWalk, Matrix.smul_mulVec]
      simp
    have huv_entry : G.spectralProj θ u v = (ε θ : ℝ) * G.spectralProj θ u u := by
      simpa [Matrix.mulVec_single_one] using congrFun (hε_vec θ) u
    have hrhs :
        ((G.spectralProj θ).map Complex.ofRealHom *ᵥ (γ • Pi.single v (1 : ℂ))) u =
          (γ * (ε θ : ℂ)) * (G.spectralProj θ u u : ℂ) := by
      rw [Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        Matrix.map_apply, Complex.ofRealHom_eq_coe, huv_entry]; push_cast; ring
    rw [hlhs, hrhs] at hproj
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr
      ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hθ)) hproj
  have hex_M (θ : ℝ) : ∃ m : ℤ, θ ∈ G.eigenvalueSupport u →
      τ * (θ₀ - θ) = (m : ℝ) * Real.pi ∧ (Even m ↔ ε θ₀ = ε θ) := by
    by_cases hθ : θ ∈ G.eigenvalueSupport u
    · have hsign : (ε θ₀ * ε θ = 1 ∨ ε θ₀ * ε θ = -1) ∧
          ((ε θ₀ : ℂ) / (ε θ : ℂ) = ((ε θ₀ * ε θ : ℤ) : ℂ)) ∧
          (ε θ₀ * ε θ = 1 ↔ ε θ₀ = ε θ) := by
        rcases hε_sign θ₀ with h0 | h0 <;> rcases hε_sign θ with h1 | h1 <;> simp [h0, h1]
      have hexp : Complex.exp (Complex.I * ((τ * (θ₀ - θ) : ℝ) : ℂ)) =
          ((ε θ₀ * ε θ : ℤ) : ℂ) := by
        rw [show Complex.I * ((τ * (θ₀ - θ) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (θ₀ : ℂ) - Complex.I * (τ : ℂ) * (θ : ℂ) by push_cast; ring,
          Complex.exp_sub, hε_exp θ₀ hθ₀, hε_exp θ hθ, mul_div_mul_left _ _ hγ_ne, hsign.2.1]
      obtain ⟨m, hm, hev⟩ := exists_int_mul_pi_of_exp_eq_sign hsign.1 hexp
      exact ⟨m, fun _ ↦ ⟨hm, hev.trans hsign.2.2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hθ⟩
  choose M hM using hex_M
  have hex_odd : ∃ θ₁ ∈ G.eigenvalueSupport u, ¬ Even (M θ₁) := by
    by_contra! hall
    have heq_vec : Pi.single v (1 : ℝ) = (ε θ₀ : ℝ) • Pi.single u (1 : ℝ) := by
      rw [← G.sum_spectralProj_eigenvalueSupport_mulVec_single v, hsupp_v,
        ← G.sum_spectralProj_eigenvalueSupport_mulVec_single u, Finset.smul_sum]
      exact Finset.sum_congr rfl fun θ hθ ↦ by rw [hε_vec θ, ← (hM θ hθ).2.mp (hall θ hθ)]
    have heval := congrFun heq_vec v
    simp [Pi.single_eq_of_ne huv_ne.symm] at heval
  exact ⟨ε, M, hsupp_v, hε_sign, hε_vec, hM, hex_odd⟩

/-- **Kay's monogamy theorem (at fixed transfer times)**: if `G` admits PST from `u` to `v` at `τ₁`
and from `u` to `w` at `τ₂`, then `v = w`. -/
theorem HasPerfectStateTransferAt.eq_of_left {u v w : V} {τ₁ τ₂ : ℝ}
    (huv : G.HasPerfectStateTransferAt u v τ₁) (huw : G.HasPerfectStateTransferAt u w τ₂) :
    v = w := by
  obtain ⟨θ₀, hθ₀⟩ := G.eigenvalueSupport_nonempty u
  obtain ⟨ε₁, M₁, hsupp_v, hε₁_sign, hε₁_vec, hM₁, θ₁, hθ₁, hodd₁⟩ :=
    exists_phase_multiples_of_pstAt huv hθ₀
  obtain ⟨ε₂, M₂, hsupp_w, hε₂_sign, hε₂_vec, hM₂, θ₂, hθ₂, hodd₂⟩ :=
    exists_phase_multiples_of_pstAt huw hθ₀
  have hcross : ∀ θ ∈ G.eigenvalueSupport u, ∀ θ' ∈ G.eigenvalueSupport u,
      M₁ θ * M₂ θ' = M₂ θ * M₁ θ' := fun θ hθ θ' hθ' ↦ by
    have hreal : ((M₁ θ * M₂ θ' : ℤ) : ℝ) * (Real.pi * Real.pi) =
        ((M₂ θ * M₁ θ' : ℤ) : ℝ) * (Real.pi * Real.pi) := by
      calc ((M₁ θ * M₂ θ' : ℤ) : ℝ) * (Real.pi * Real.pi)
          = (τ₁ * (θ₀ - θ)) * (τ₂ * (θ₀ - θ')) := by
              rw [(hM₁ θ hθ).1, (hM₂ θ' hθ').1]; push_cast; ring
        _ = (τ₂ * (θ₀ - θ)) * (τ₁ * (θ₀ - θ')) := by ring
        _ = ((M₂ θ * M₁ θ' : ℤ) : ℝ) * (Real.pi * Real.pi) := by
              rw [(hM₂ θ hθ).1, (hM₁ θ' hθ').1]; push_cast; ring
    exact Int.cast_injective (mul_right_cancel₀ (mul_ne_zero Real.pi_ne_zero Real.pi_ne_zero) hreal)
  have hodd_M₂_θ₁ : ¬ Even (M₂ θ₁) := fun hev ↦ by
    have hprod_ev : Even (M₂ θ₂ * M₁ θ₁) := by
      rw [← hcross θ₂ hθ₂ θ₁ hθ₁, Int.even_mul]; exact Or.inr hev
    exact (Int.even_mul.mp hprod_ev).elim hodd₂ hodd₁
  have hparity_eq : ∀ θ ∈ G.eigenvalueSupport u, (ε₁ θ₀ = ε₁ θ) ↔ (ε₂ θ₀ = ε₂ θ) := fun θ hθ ↦ by
    rw [← (hM₁ θ hθ).2, ← (hM₂ θ hθ).2]
    calc Even (M₁ θ) ↔ Even (M₁ θ * M₂ θ₁) := by
          rw [Int.even_mul]; exact ⟨Or.inl, fun h ↦ h.resolve_right hodd_M₂_θ₁⟩
      _ ↔ Even (M₂ θ * M₁ θ₁) := by rw [hcross θ hθ θ₁ hθ₁]
      _ ↔ Even (M₂ θ) := by rw [Int.even_mul]; exact ⟨fun h ↦ h.resolve_right hodd₁, Or.inl⟩
  let s : ℤ := ε₁ θ₀ * ε₂ θ₀
  have hs_rel : ∀ θ ∈ G.eigenvalueSupport u, ε₂ θ = s * ε₁ θ := fun θ hθ ↦ by
    have hp := hparity_eq θ hθ
    rcases hε₁_sign θ₀ with h10 | h10 <;> rcases hε₁_sign θ with h1 | h1 <;>
      rcases hε₂_sign θ₀ with h20 | h20 <;> rcases hε₂_sign θ with h2 | h2 <;> simp_all [s]
  have hwv_vec : Pi.single w (1 : ℝ) = (s : ℝ) • Pi.single v (1 : ℝ) := by
    rw [← G.sum_spectralProj_eigenvalueSupport_mulVec_single w, hsupp_w,
      ← G.sum_spectralProj_eigenvalueSupport_mulVec_single v, hsupp_v, Finset.smul_sum]
    exact Finset.sum_congr rfl fun θ hθ ↦ by
      rw [hε₂_vec θ, hε₁_vec θ, hs_rel θ hθ, Int.cast_mul, mul_smul]
  by_contra hvw
  have heval := congrFun hwv_vec w
  simp [Pi.single_eq_of_ne (Ne.symm hvw)] at heval

/-- **Kay's monogamy theorem (left)**: a vertex `u` can have PST to at most one target vertex. -/
theorem HasPerfectStateTransfer.eq_of_left {u v w : V}
    (huv : G.HasPerfectStateTransfer u v) (huw : G.HasPerfectStateTransfer u w) : v = w := by
  obtain ⟨τ₁, h₁⟩ := (G.hasPerfectStateTransfer_def u v).mp huv
  obtain ⟨τ₂, h₂⟩ := (G.hasPerfectStateTransfer_def u w).mp huw
  exact h₁.eq_of_left h₂

/-- **Kay's monogamy theorem (right)**: at most one source vertex can have PST to `v`. -/
theorem HasPerfectStateTransfer.eq_of_right {u v w : V}
    (huv : G.HasPerfectStateTransfer u v) (hwv : G.HasPerfectStateTransfer w v) : u = w :=
  huv.symm.eq_of_left hwv.symm

/-- **Automorphism stabilizer rigidity for PST**: if `G` admits PST from `u` to `v` and an
automorphism `φ : G ≃g G` fixes `u`, then `φ` fixes `v`. -/
theorem HasPerfectStateTransfer.aut_eq_of_eq {u v : V} (h : G.HasPerfectStateTransfer u v)
    (φ : G ≃g G) (hφu : φ u = u) : φ v = v :=
  h.hasPrettyGoodStateTransfer.aut_eq_of_eq φ hφu

/-- On `|V| ≥ 3` vertices, `⊤ : SimpleGraph V` admits no PGST between any pair of vertices. -/
theorem not_hasPrettyGoodStateTransfer_top_of_three_le_card
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hcard : 3 ≤ Fintype.card V) (u v : V) :
    ¬ (⊤ : SimpleGraph V).HasPrettyGoodStateTransfer u v := fun h ↦ by
  have huv : u ≠ v :=
    (((⊤ : SimpleGraph V).hasPrettyGoodStateTransfer_iff_forall_lt_norm u v).mp h).1
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair huv, Finset.card_univ]; omega
  obtain ⟨w, _, hnotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotMem
  obtain ⟨hwu, hwv⟩ := hnotMem
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := Equiv.swap v w, map_rel_iff' := by simp }
  exact hwv (by simpa [φ] using h.aut_eq_of_eq φ (Equiv.swap_apply_of_ne_of_ne huv (Ne.symm hwu)))

/-- **Complete-graph PST obstruction**: on `|V| ≥ 3` vertices, `⊤ : SimpleGraph V` admits no PST
between any pair of vertices. -/
theorem not_hasPerfectStateTransfer_top_of_three_le_card
    [DecidableRel (⊤ : SimpleGraph V).Adj] (hcard : 3 ≤ Fintype.card V) (u v : V) :
    ¬ (⊤ : SimpleGraph V).HasPerfectStateTransfer u v :=
  fun h ↦ not_hasPrettyGoodStateTransfer_top_of_three_le_card hcard u v h.hasPrettyGoodStateTransfer

/-- On any `2`-element vertex type `V`, `⊤ : SimpleGraph V` admits PST between distinct vertices
`u` and `v` at time `π / 2`. -/
theorem hasPerfectStateTransferAt_top_of_card_eq_two [DecidableRel (⊤ : SimpleGraph V).Adj]
    {u v : V} (huv : u ≠ v) (hcard : Fintype.card V = 2) :
    (⊤ : SimpleGraph V).HasPerfectStateTransferAt u v (Real.pi / 2) := by
  have huniv : ({u, v} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ ((Finset.card_pair huv).trans hcard.symm)
  have hmem (x : V) : x = u ∨ x = v := by
    have hx : x ∈ ({u, v} : Finset V) := by rw [huniv]; exact Finset.mem_univ x
    simpa using hx
  let eEquiv : Fin 2 ≃ V :=
    { toFun := fun i ↦ if i = 0 then u else v
      invFun := fun x ↦ if x = u then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [huv.symm]
      right_inv := fun x ↦ by rcases hmem x with rfl | rfl <;> simp [huv.symm] }
  let iso : pathGraph 2 ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp [eEquiv, pathGraph_adj, huv, huv.symm] }
  exact (iso.hasPerfectStateTransferAt_iff 0 1 (Real.pi / 2)).mpr
    hasPerfectStateTransferAt_pathGraph_two

/-- **Complete-graph PST characterization**: `(⊤ : SimpleGraph V)` admits PST between `u` and `v`
if and only if `u ≠ v` and `Fintype.card V = 2`. -/
theorem hasPerfectStateTransfer_top_iff [DecidableRel (⊤ : SimpleGraph V).Adj] (u v : V) :
    (⊤ : SimpleGraph V).HasPerfectStateTransfer u v ↔ u ≠ v ∧ Fintype.card V = 2 := by
  refine ⟨fun h ↦ ?_, fun ⟨huv, hcard⟩ ↦
    ((⊤ : SimpleGraph V).hasPerfectStateTransfer_def u v).mpr
      ⟨Real.pi / 2, hasPerfectStateTransferAt_top_of_card_eq_two huv hcard⟩⟩
  obtain ⟨τ, hτ⟩ := ((⊤ : SimpleGraph V).hasPerfectStateTransfer_def u v).mp h
  obtain ⟨huv, _⟩ := ((⊤ : SimpleGraph V).hasPerfectStateTransferAt_def u v τ).mp hτ
  have hge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  have hlt3 : Fintype.card V < 3 := by
    by_contra! hge3; exact not_hasPerfectStateTransfer_top_of_three_le_card hge3 u v h
  exact ⟨huv, by omega⟩

end MonogamyAndCompleteGraphs

/-! ### 3. Godsil's Complement State Transfer Proposition -/

section ComplementStateTransfer

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exp_smul_one_matrix (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix V V ℂ)) = Complex.exp z • (1 : Matrix V V ℂ) := by
  simpa using exp_sum_smul_of_orthogonal_idempotents (J := Unit) (E := fun _ ↦ 1)
    (fun _ _ ↦ by simp) (by simp) (fun _ ↦ z)

private lemma exp_smul_allOnes {z : ℂ} [Nonempty V] :
    NormedSpace.exp (z • AssociationScheme.allOnes V ℂ) =
      1 + (Complex.exp (z * (Fintype.card V : ℂ)) - 1) •
        (((Fintype.card V : ℂ)⁻¹) • AssociationScheme.allOnes V ℂ) := by
  let n : ℂ := (Fintype.card V : ℂ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr inferInstance).ne'
  let P : Matrix V V ℂ := n⁻¹ • AssociationScheme.allOnes V ℂ
  have hPP : P * P = P := by
    ext x y
    simp only [P, n, Matrix.smul_apply, Matrix.mul_apply, AssociationScheme.allOnes_apply, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
    field_simp [hn]
  let E : Fin 2 → Matrix V V ℂ := fun j ↦ if j = 0 then P else 1 - P
  have hmul (j l : Fin 2) : E j * E l = if j = l then E j else 0 := by
    fin_cases j <;> fin_cases l <;> simp [E, Matrix.mul_sub, Matrix.sub_mul, hPP, sub_self]
  have hsum : ∑ j : Fin 2, E j = 1 := by simp [Fin.sum_univ_two, E]
  let c : Fin 2 → ℂ := fun j ↦ if j = 0 then z * n else 0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlin : z • AssociationScheme.allOnes V ℂ = ∑ j : Fin 2, c j • E j := by
    simp [Fin.sum_univ_two, c, E, h10, P, smul_smul, mul_assoc, mul_inv_cancel₀ hn]
  rw [hlin, exp_sum_smul_of_orthogonal_idempotents hmul hsum]
  simp only [Fin.sum_univ_two, c, E, ↓reduceIte, h10, Complex.exp_zero, one_smul, P]
  ext x y; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Godsil's complement quantum-walk identity**: on a `d`-regular finite simple graph `G`, if
`τ * Fintype.card V = m * (2 * Real.pi)` for some `m : ℤ`, then
`(Gᶜ).quantumWalk τ = exp (-i τ) • G.quantumWalk (-τ)`. -/
theorem IsRegularOfDegree.quantumWalk_compl {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) {τ : ℝ}
    (hτ : ∃ m : ℤ, τ * (Fintype.card V : ℝ) = (m : ℝ) * (2 * Real.pi)) :
    (Gᶜ).quantumWalk τ = Complex.exp (-(Complex.I * (τ : ℂ))) • G.quantumWalk (-τ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · ext x; exact IsEmpty.elim hV x
  · obtain ⟨m, hm⟩ := hτ
    let J : Matrix V V ℂ := AssociationScheme.allOnes V ℂ
    have hadj_compl : (Gᶜ).adjMatrix ℂ = J - 1 - G.adjMatrix ℂ := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [J]
      · simp only [Matrix.sub_apply, J, AssociationScheme.allOnes_apply, Matrix.one_apply_ne hxy,
          sub_zero, adjMatrix_apply, compl_adj, ne_eq, hxy, not_false_eq_true, true_and]
        by_cases hadj : G.Adj x y <;> simp [hadj]
    have hAJ : G.adjMatrix ℂ * J = (d : ℂ) • J := adjMatrix_mul_allOnes_of_isRegularOfDegree hreg
    have hJA : J * G.adjMatrix ℂ = (d : ℂ) • J := by
      simpa [Matrix.transpose_mul, Matrix.transpose_smul, J] using congrArg Matrix.transpose hAJ
    let M₁ : Matrix V V ℂ := (Complex.I * (τ : ℂ)) • J
    let M₂ : Matrix V V ℂ := (-(Complex.I * (τ : ℂ))) • (1 : Matrix V V ℂ)
    let M₃ : Matrix V V ℂ := (Complex.I * ((-τ : ℝ) : ℂ)) • G.adjMatrix ℂ
    have hsplit : (Complex.I * (τ : ℂ)) • (Gᶜ).adjMatrix ℂ = M₁ + M₂ + M₃ := by
      rw [hadj_compl]; ext x y
      simp only [M₁, M₂, M₃, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Complex.ofReal_neg, smul_eq_mul]; ring
    have hcomm₁₂ : Commute M₁ M₂ := by simp [M₁, M₂, Commute, SemiconjBy]
    have hcomm₁₃ : Commute M₁ M₃ := by
      rw [Commute, SemiconjBy]
      simp only [M₁, M₃, Matrix.smul_mul, Matrix.mul_smul, hJA, hAJ, smul_smul]; congr 1; ring
    have hcomm₂₃ : Commute M₂ M₃ := by simp [M₂, M₃, Commute, SemiconjBy]
    have hexp_M₁ : NormedSpace.exp M₁ = 1 := by
      dsimp [M₁]; rw [exp_smul_allOnes]
      have hexp1 : Complex.exp (Complex.I * (τ : ℂ) * (Fintype.card V : ℂ)) = 1 := by
        rw [show Complex.I * (τ : ℂ) * (Fintype.card V : ℂ) =
          Complex.I * ((τ * (Fintype.card V : ℝ) : ℝ) : ℂ) by push_cast; ring, hm]
        exact Complex.exp_eq_one_iff.mpr ⟨m, by push_cast; ring⟩
      simp [hexp1]
    rw [quantumWalk_def, hsplit, Matrix.exp_add_of_commute (M₁ + M₂) M₃ (hcomm₁₃.add_left hcomm₂₃),
      Matrix.exp_add_of_commute M₁ M₂ hcomm₁₂, hexp_M₁, exp_smul_one_matrix, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul, ← quantumWalk_def]

/-- **Godsil's complement PST proposition**: if a `d`-regular graph `G` admits PST from `u` to `v`
at time `τ` and `τ * Fintype.card V = m * (2 * Real.pi)` for some `m : ℤ`, then `Gᶜ` also admits
PST from `u` to `v` at time `τ`. -/
theorem HasPerfectStateTransferAt.compl_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {u v : V} {τ : ℝ} {d : ℕ}
    (h : G.HasPerfectStateTransferAt u v τ) (hreg : G.IsRegularOfDegree d)
    (hτ : ∃ m : ℤ, τ * (Fintype.card V : ℝ) = (m : ℝ) * (2 * Real.pi)) :
    (Gᶜ).HasPerfectStateTransferAt u v τ := by
  rw [hasPerfectStateTransferAt_iff_norm_eq_one] at h ⊢
  obtain ⟨huv, hτ_pos, hnorm⟩ := h
  refine ⟨huv, hτ_pos, ?_⟩
  have hneg : G.quantumWalk (-τ) u v = star (G.quantumWalk τ u v) := by
    have hconj := congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_conjTranspose τ).symm
    simpa [Matrix.conjTranspose_apply, G.quantumWalk_apply_comm τ v u] using hconj
  have hnorm_exp : ‖Complex.exp (-(Complex.I * (τ : ℂ)))‖ = 1 := by
    simpa [neg_mul, mul_comm] using Complex.norm_exp_ofReal_mul_I (-τ)
  rw [hreg.quantumWalk_compl hτ, Matrix.smul_apply, smul_eq_mul, norm_mul, hnorm_exp, one_mul,
    hneg, norm_star, hnorm]

/-- Ratio-time formulation of `HasPerfectStateTransferAt.compl_of_isRegularOfDegree`. -/
theorem HasPerfectStateTransferAt.compl_of_isRegularOfDegree_of_eq_mul_div {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {u v : V} {τ : ℝ} {d : ℕ}
    (h : G.HasPerfectStateTransferAt u v τ) (hreg : G.IsRegularOfDegree d)
    (hτ : ∃ m : ℤ, τ = (m : ℝ) * (2 * Real.pi / (Fintype.card V : ℝ))) :
    (Gᶜ).HasPerfectStateTransferAt u v τ := by
  have hne : (Fintype.card V : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨u⟩).ne'
  obtain ⟨m, rfl⟩ := hτ
  exact h.compl_of_isRegularOfDegree hreg ⟨m, by field_simp [hne]⟩

end ComplementStateTransfer

/-! ### 4. Godsil's Vertex-Transitive PST Theorem -/

section VertexTransitivePST

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Godsil's vertex-transitive PST theorem**: if a vertex-transitive finite simple graph `G`
admits PST from `u` to `v` at time `τ`, then there exist a fixed-point-free involution
`σ : Equiv.Perm V` (`orderOf σ = 2`, `Function.fixedPoints σ = ∅`, `σ u = v`) and `γ : ℂ`
(`‖γ‖ = 1`) such that `G.quantumWalk τ = γ • σ.permMatrix ℂ` and `(σ.permMatrix ℂ).trace = 0`. -/
theorem IsVertexTransitive.exists_permMatrix_of_hasPerfectStateTransferAt
    (hvt : G.IsVertexTransitive) {u v : V} {τ : ℝ} (hpst : G.HasPerfectStateTransferAt u v τ) :
    ∃ (σ : Equiv.Perm V) (γ : ℂ),
      orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧ σ u = v ∧ ‖γ‖ = 1 ∧
      G.quantumWalk τ = γ • σ.permMatrix ℂ ∧ (σ.permMatrix ℂ).trace = 0 := by
  obtain ⟨huv, _, hγ_norm⟩ := (G.hasPerfectStateTransferAt_iff_norm_eq_one u v τ).mp hpst
  let γ : ℂ := G.quantumWalk τ u v
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by dsimp [γ] at h0; simp [h0] at hγ_norm
  have hex_partner (x : V) : ∃ y : V, y ≠ x ∧ G.quantumWalk τ x y = γ := by
    obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt u x
    refine ⟨φ v, fun h ↦ huv (φ.injective (hφ.trans h.symm)), ?_⟩
    dsimp [γ]; rw [← hφ]; exact φ.quantumWalk_apply τ u v
  have hrow_eq (x y z : V) (hxy : G.quantumWalk τ x y = γ) :
      G.quantumWalk τ x z = (γ • Pi.single y (1 : ℂ)) z := by
    have hcol := (G.quantumWalk_mulVec_single_eq_smul_iff τ x y γ).mpr ⟨hxy, hγ_norm⟩
    rw [G.quantumWalk_apply_comm τ x z]
    simpa [Matrix.mulVec_single_one] using congrFun hcol z
  have hrow_unique (x : V) : ∃! y : V, G.quantumWalk τ x y ≠ 0 := by
    obtain ⟨y, _, hxy⟩ := hex_partner x
    have hxy_ne : G.quantumWalk τ x y ≠ 0 := hxy ▸ hγ_ne
    refine ⟨y, hxy_ne, fun z hz ↦ ?_⟩
    by_contra hzy
    exact hz (by simpa [Pi.single_eq_of_ne hzy] using hrow_eq x y z hxy)
  let f : V → V := fun x ↦ (hrow_unique x).choose
  have hf_entry (x : V) : G.quantumWalk τ x (f x) = γ := by
    obtain ⟨y, _, hxy⟩ := hex_partner x
    have hy_ne0 : G.quantumWalk τ x y ≠ 0 := by rw [hxy]; exact hγ_ne
    have heq : y = f x := (hrow_unique x).choose_spec.2 y hy_ne0
    rwa [← heq]
  have hf_ne (x : V) : f x ≠ x := by
    obtain ⟨y, hy_ne, hxy⟩ := hex_partner x
    have hy_ne0 : G.quantumWalk τ x y ≠ 0 := by rw [hxy]; exact hγ_ne
    have heq : y = f x := (hrow_unique x).choose_spec.2 y hy_ne0
    rwa [← heq]
  have hf_uv : f u = v := ((hrow_unique u).choose_spec.2 v hγ_ne).symm
  have hf_inv : Function.Involutive f := fun x ↦ by
    have hsym : G.quantumWalk τ (f x) x ≠ 0 := by
      rw [G.quantumWalk_apply_comm, hf_entry x]; exact hγ_ne
    exact ((hrow_unique (f x)).choose_spec.2 x hsym).symm
  obtain ⟨hord, hfix, hσ_uv, htr, _⟩ := fixedPointFree_involutive_perm_props hf_inv hf_ne hf_uv
  let σ : Equiv.Perm V := ⟨f, f, hf_inv, hf_inv⟩
  have hσ (x : V) : σ x = f x := rfl
  refine ⟨σ, γ, hord, hfix, hσ_uv, hγ_norm, ?_, htr⟩
  ext x z
  rw [hrow_eq x (f x) z (hf_entry x)]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, hσ]
  by_cases hzx : z = f x
  · subst hzx; simp
  · simp [hzx, Ne.symm hzx]

/-- Under `IsVertexTransitive.exists_permMatrix_of_hasPerfectStateTransferAt`,
`(G.quantumWalk τ).trace = 0`. -/
theorem IsVertexTransitive.trace_quantumWalk_eq_zero_of_hasPerfectStateTransferAt
    (hvt : G.IsVertexTransitive) {u v : V} {τ : ℝ} (hpst : G.HasPerfectStateTransferAt u v τ) :
    (G.quantumWalk τ).trace = 0 := by
  obtain ⟨σ, γ, _, _, _, _, hwalk, htr⟩ := hvt.exists_permMatrix_of_hasPerfectStateTransferAt hpst
  rw [hwalk, Matrix.trace_smul, htr, smul_zero]

/-- Any vertex-transitive finite simple graph admitting PST has an even number of vertices. -/
theorem IsVertexTransitive.even_card_of_hasPerfectStateTransfer
    (hvt : G.IsVertexTransitive) {u v : V} (hpst : G.HasPerfectStateTransfer u v) :
    Even (Fintype.card V) := by
  obtain ⟨τ, hτ⟩ := (G.hasPerfectStateTransfer_def u v).mp hpst
  obtain ⟨σ, _, hord, hfix, _, _, _, _⟩ := hvt.exists_permMatrix_of_hasPerfectStateTransferAt hτ
  exact even_card_of_orderOf_eq_two_of_fixedPoints_empty u hord hfix

end VertexTransitivePST

end SimpleGraph

/-! ### 5. State Transfer in Symmetric Association Schemes (Coutinho–Godsil–Guo–Vanhove) -/

section AssociationSchemeStateTransfer

open AssociationScheme SimpleGraph

section PrimitiveIdempotentDiagonal

variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix V V ℂ}
  {hA : IsAssociationScheme i₀ A} {j₀ : J} {E : J → Matrix V V ℂ}

/-- Every diagonal entry of a primitive idempotent `E j` equals
`multiplicity (E j) / Fintype.card V`. -/
theorem IsAssociationScheme.IsPrimitiveIdempotentBasis.diag_apply_eq
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) (x : V) :
    E j x x = (AssociationScheme.multiplicity (E j) : ℂ) / (Fintype.card V : ℂ) := by
  classical
  conv_lhs => rw [hE.idempotent_eq_sum_secondEigenmatrix j]
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp_rw [Matrix.smul_apply, smul_eq_mul, hA.diag_apply_eq]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (by simp), hE.secondEigenmatrix_i₀ j]
  simp [div_eq_inv_mul]

/-- Every diagonal entry `E j x x` of a primitive idempotent `E j` is nonzero. -/
theorem IsAssociationScheme.IsPrimitiveIdempotentBasis.diag_apply_ne_zero
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (j : J) (x : V) :
    E j x x ≠ 0 := by
  rw [hE.diag_apply_eq j x]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (hE.multiplicity_pos j).ne')
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hA.nonempty_vertex).ne')

end PrimitiveIdempotentDiagonal

namespace IsSymmAssociationScheme

section BoseMesnerGraphStructure

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {i₀ : I} {A : I → Matrix V V ℂ}

/-- Every simple graph `X` whose complex adjacency matrix belongs to the Bose–Mesner algebra of a
symmetric association scheme is regular. -/
theorem exists_isRegularOfDegree_of_adjMatrix_mem_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule) :
    ∃ d : ℕ, X.IsRegularOfDegree d := by
  have hA := hsym.isAssociationScheme
  obtain ⟨x₀⟩ := hA.nonempty_vertex
  refine ⟨X.degree x₀, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hA.mem_boseMesnerSubmodule_iff.mp hX
  have hdeg_vec (y : V) : (X.adjMatrix ℂ *ᵥ fun _ ↦ (1 : ℂ)) y = (X.degree y : ℂ) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [adjMatrix_apply, mul_one, ← Finset.sum_filter,
      show Finset.univ.filter (X.Adj y) = X.neighborFinset y by ext z; simp [mem_neighborFinset],
      Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hbm_vec (y : V) :
      (X.adjMatrix ℂ *ᵥ fun _ ↦ (1 : ℂ)) y = ∑ i : I, c i * (valency A i : ℂ) := by
    rw [hc, Matrix.sum_mulVec, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.smul_mulVec, Pi.smul_apply, hA.mulVec_ones, smul_eq_mul]
  exact Nat.cast_injective (R := ℂ)
    ((hdeg_vec x).symm.trans ((hbm_vec x).trans ((hbm_vec x₀).symm.trans (hdeg_vec x₀))))

/-- If `X.adjMatrix ℂ ∈ boseMesnerSubmodule`, then `X` is regular of degree `X.degree u`. -/
theorem isRegularOfDegree_of_adjMatrix_mem_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule) (u : V) :
    X.IsRegularOfDegree (X.degree u) := by
  obtain ⟨d, hd⟩ := hsym.exists_isRegularOfDegree_of_adjMatrix_mem_boseMesner hX
  exact hd u ▸ hd

section WithBasis

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- For any simple graph `X` in the Bose–Mesner algebra of a symmetric association scheme with
primitive idempotent basis `E`, there exists a unique real family `μ : J → ℝ` such that
`X.adjMatrix ℂ * E j = (μ j : ℂ) • E j` for all `j : J` (equivalently
`X.adjMatrix ℂ = ∑ j, (μ j : ℂ) • E j`), and `μ j₀ = X.degree u` for every `u : V`. -/
theorem existsUnique_real_eigenvalue_of_adjMatrix_mem_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule) :
    (∃! μ : J → ℝ, ∀ j : J, X.adjMatrix ℂ * E j = (μ j : ℂ) • E j) ∧
      ∀ (μ : J → ℝ), (∀ j : J, X.adjMatrix ℂ * E j = (μ j : ℂ) • E j) →
        X.adjMatrix ℂ = ∑ j : J, (μ j : ℂ) • E j ∧ ∀ u : V, μ j₀ = (X.degree u : ℝ) := by
  have hX_span : X.adjMatrix ℂ ∈ Submodule.span ℂ (Set.range E) := hE.span_eq.symm ▸ hX
  rw [Submodule.mem_span_range_iff_exists_fun] at hX_span
  obtain ⟨μC, hμC⟩ := hX_span
  have hmul_E (j : J) : X.adjMatrix ℂ * E j = μC j • E j := by
    rw [← hμC, Finset.sum_mul]; simp_rw [Matrix.smul_mul, hE.mul_eq]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]; simp
  have hEmul (j : J) : E j * X.adjMatrix ℂ = μC j • E j := by
    rw [← hμC, Finset.mul_sum]; simp_rw [Matrix.mul_smul, hE.mul_eq]
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Ne.symm hlj]) (by simp)]; simp
  have hXherm : (X.adjMatrix ℂ).IsHermitian := by
    ext x y; simp [Matrix.conjTranspose_apply, adjMatrix_apply, adj_comm]
  have hμC_im (j : J) : (μC j).im = 0 := by
    have hconj := congrArg Matrix.conjTranspose (hmul_E j)
    rw [Matrix.conjTranspose_mul, hXherm.eq, (hE.isHermitian j).eq, Matrix.conjTranspose_smul,
      (hE.isHermitian j).eq] at hconj
    exact Complex.conj_eq_iff_im.mp
      (eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero j) (hconj.symm.trans (hEmul j)))
  let μ : J → ℝ := fun j ↦ (μC j).re
  have hμ_cast (j : J) : (μ j : ℂ) = μC j := Complex.ext rfl (by simp [hμC_im j])
  have hμ_eig (j : J) : X.adjMatrix ℂ * E j = (μ j : ℂ) • E j := hμ_cast j ▸ hmul_E j
  have huniq (μ' : J → ℝ) (hμ' : ∀ j : J, X.adjMatrix ℂ * E j = (μ' j : ℂ) • E j) : μ' = μ :=
    funext fun j ↦ Complex.ofReal_injective
      (eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero j) ((hμ' j).symm.trans (hμ_eig j)))
  refine ⟨⟨μ, hμ_eig, huniq⟩, fun μ' hμ' ↦ ?_⟩
  obtain rfl := huniq μ' hμ'
  refine ⟨by rw [← hμC]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hμ_cast j], fun u ↦ ?_⟩
  have hAJ := adjMatrix_mul_allOnes_of_isRegularOfDegree
    (hsym.isRegularOfDegree_of_adjMatrix_mem_boseMesner hX u)
  have hEj₀ : X.adjMatrix ℂ * E j₀ = (X.degree u : ℂ) • E j₀ := by
    rw [hE.apply_j₀, Matrix.mul_smul, hAJ, smul_comm]
  exact Complex.ofReal_injective ((eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero j₀)
    ((hμ_eig j₀).symm.trans hEj₀)).trans (Complex.ofReal_natCast (X.degree u)).symm)

private lemma map_re_idempotent_eq (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J}
    {E : J → Matrix V V ℂ} (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) (j : J) :
    ((E j).map Complex.re).map Complex.ofRealHom = E j := by
  ext x y; simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe]
  exact Complex.ext rfl (hsym.im_apply_eq_zero_of_isIdempotentElem (hE.mem_boseMesner j)
    (hE.mul_self j) x y).symm

/-- Spectral projection decomposition for any simple graph `X` in the Bose–Mesner algebra of a
symmetric association scheme: `X.spectralProj θ` equals the sum of `(E j).map Complex.re` over
indices `j : J` with `μ j = θ`. -/
theorem spectralProj_eq_sum_of_adjMatrix_mem_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj] {μ : J → ℝ}
    (hμ : ∀ j : J, X.adjMatrix ℂ * E j = (μ j : ℂ) • E j) (θ : ℝ) :
    X.spectralProj θ =
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ μ j = θ), (E j).map Complex.re := by
  let ER : J → Matrix V V ℝ := fun j ↦ (E j).map Complex.re
  have hER_map : ∀ j : J, (ER j).map Complex.ofRealHom = E j := hsym.map_re_idempotent_eq hE
  have hX_map : (X.adjMatrix ℝ).map Complex.ofRealHom = X.adjMatrix ℂ := by
    ext x y; simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, adjMatrix_apply]
    split_ifs <;> simp
  have hER_eig (j : J) : X.adjMatrix ℝ * ER j = μ j • ER j := by
    apply Matrix.ext; intro x y; apply Complex.ofReal_injective
    have h := congrArg (fun M : Matrix V V ℂ ↦ M x y) (hμ j)
    rw [← hX_map, ← hER_map j, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      ← map_mul (Complex.ofRealHom.mapMatrix)] at h
    simpa [Matrix.smul_apply, smul_eq_mul] using h
  have hER_sum : ∑ j : J, ER j = 1 := by
    apply Matrix.ext; intro x y; apply Complex.ofReal_injective
    have h := congrArg (fun M : Matrix V V ℂ ↦ M x y) hE.sum_eq_one
    simp only [Matrix.sum_apply] at h ⊢; rw [Complex.ofReal_sum]
    have h2 : ∑ j : J, (ER j x y : ℂ) = ∑ j : J, E j x y :=
      Finset.sum_congr rfl fun j _ ↦ by
        simpa [Complex.ofRealHom_eq_coe] using congrArg (fun M : Matrix V V ℂ ↦ M x y) (hER_map j)
    rw [h2, h]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  have hmul_proj (j : J) : X.spectralProj θ * ER j = if μ j = θ then ER j else 0 := by
    by_cases hμj : μ j = θ
    · subst hμj; simp only [↓reduceIte]; ext x y
      have hcol : X.adjMatrix ℝ *ᵥ (ER j *ᵥ Pi.single y 1) = μ j • (ER j *ᵥ Pi.single y 1) := by
        rw [Matrix.mulVec_mulVec, hER_eig j, Matrix.smul_mulVec]
      have hfix := X.spectralProj_mulVec_eq_self hcol
      rw [Matrix.mulVec_mulVec] at hfix
      simpa [Matrix.mulVec_single_one] using congrFun hfix x
    · simp only [hμj, ↓reduceIte]
      have h1 : (X.spectralProj θ * X.adjMatrix ℝ) * ER j = θ • (X.spectralProj θ * ER j) := by
        rw [X.spectralProj_mul_adjMatrix θ, Matrix.smul_mul]
      have h2 : X.spectralProj θ * (X.adjMatrix ℝ * ER j) = μ j • (X.spectralProj θ * ER j) := by
        rw [hER_eig j, Matrix.mul_smul]
      have hsub : (θ - μ j) • (X.spectralProj θ * ER j) = 0 := by
        rw [sub_smul, sub_eq_zero]; exact h1.symm.trans ((Matrix.mul_assoc ..).trans h2)
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hμj))
  calc X.spectralProj θ = X.spectralProj θ * ∑ j : J, ER j := by rw [hER_sum, Matrix.mul_one]
    _ = ∑ j : J, X.spectralProj θ * ER j := Matrix.mul_sum _ _ _
    _ = ∑ j : J, if μ j = θ then ER j else 0 := Finset.sum_congr rfl fun j _ ↦ hmul_proj j
    _ = ∑ j ∈ Finset.univ.filter (fun j : J ↦ μ j = θ), ER j := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Full vertex eigenvalue support: for any simple graph `X` in the Bose–Mesner algebra of a
symmetric association scheme, every vertex `u : V` satisfies
`X.eigenvalueSupport u = X.spectrumMultiset.toFinset = Finset.univ.image μ`. -/
theorem eigenvalueSupport_eq_spectrum_of_adjMatrix_mem_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj] {μ : J → ℝ}
    (hμ : ∀ j : J, X.adjMatrix ℂ * E j = (μ j : ℂ) • E j) (u : V) :
    X.eigenvalueSupport u = Finset.univ.image μ ∧
      X.spectrumMultiset.toFinset = Finset.univ.image μ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hsym.isAssociationScheme.nonempty_vertex)
  have hER_diag_pos (j : J) : 0 < ((E j).map Complex.re) u u := by
    simp only [Matrix.map_apply]; rw [hE.diag_apply_eq j u]
    have hdiv : (((AssociationScheme.multiplicity (E j) : ℂ) / (Fintype.card V : ℂ)).re) =
        (AssociationScheme.multiplicity (E j) : ℝ) / (Fintype.card V : ℝ) := by
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
    rw [hdiv]; exact div_pos (Nat.cast_pos.mpr (hE.multiplicity_pos j)) hcard_pos
  have hsupp_iff (θ : ℝ) : θ ∈ X.eigenvalueSupport u ↔ θ ∈ Finset.univ.image μ := by
    rw [X.mem_eigenvalueSupport_iff_spectralProj_diag_pos,
      hsym.spectralProj_eq_sum_of_adjMatrix_mem_boseMesner hE hμ θ, Matrix.sum_apply]
    refine ⟨fun hpos ↦ ?_, fun hmem ↦ ?_⟩
    · by_contra hemp
      have hfilt : Finset.univ.filter (fun j : J ↦ μ j = θ) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ hj ↦
          hemp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
      simp [hfilt] at hpos
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
      exact Finset.sum_pos (fun l _ ↦ hER_diag_pos l)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
  have hsupp : X.eigenvalueSupport u = Finset.univ.image μ := Finset.ext hsupp_iff
  refine ⟨hsupp, le_antisymm ?_ ?_⟩
  · intro θ hθ
    by_contra hemp
    have hfilt : Finset.univ.filter (fun j : J ↦ μ j = θ) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ hj ↦
        hemp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have hproj_zero : X.spectralProj θ = 0 := by
      rw [hsym.spectralProj_eq_sum_of_adjMatrix_mem_boseMesner hE hμ θ, hfilt]; simp
    exact ((X.spectralProj_eq_zero_iff θ).mp hproj_zero) (X.spectrumMultiset_def ▸ hθ)
  · intro θ hθ
    rw [Multiset.mem_toFinset, X.spectrumMultiset_def, ← Multiset.mem_toFinset]
    exact X.eigenvalueSupport_subset_roots u (hsupp ▸ hθ)

/-- Quantum walk expansion over primitive idempotents: for any simple graph `X` in the Bose–Mesner
algebra with `X.adjMatrix ℂ * E j = (μ j : ℂ) • E j`,
`X.quantumWalk t = ∑ j : J, exp (i t μ_j) • E j`. -/
theorem quantumWalk_eq_sum_idempotent_of_adjMatrix_mem_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule) {μ : J → ℝ}
    (hμ : ∀ j : J, X.adjMatrix ℂ * E j = (μ j : ℂ) • E j) (t : ℝ) :
    X.quantumWalk t = ∑ j : J, Complex.exp (Complex.I * (t : ℂ) * (μ j : ℂ)) • E j := by
  have hsum_adj := ((hsym.existsUnique_real_eigenvalue_of_adjMatrix_mem_boseMesner hE hX).2 μ hμ).1
  rw [quantumWalk_def, hsum_adj, Finset.smul_sum]; simp_rw [smul_smul]
  exact exp_sum_smul_of_orthogonal_idempotents hE.mul_eq hE.sum_eq_one _

end WithBasis

/-- For any simple graph `X` whose adjacency matrix lies in `boseMesnerSubmodule`, its quantum walk
matrix `X.quantumWalk t` lies in `boseMesnerSubmodule` for every `t : ℝ`. -/
theorem quantumWalk_mem_boseMesnerSubmodule
    (hsym : IsSymmAssociationScheme i₀ A) {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule) (t : ℝ) :
    X.quantumWalk t ∈ hsym.isAssociationScheme.boseMesnerSubmodule := by
  classical
  obtain ⟨E, hE⟩ := hsym.isCommAssociationScheme.exists_primitiveIdempotentBasis
  obtain ⟨⟨μ, hμ, _⟩, _⟩ := hsym.existsUnique_real_eigenvalue_of_adjMatrix_mem_boseMesner hE hX
  rw [hsym.quantumWalk_eq_sum_idempotent_of_adjMatrix_mem_boseMesner hE hX hμ t]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hE.mem_boseMesner j)

end BoseMesnerGraphStructure

section CGGVTheorems

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {i₀ : I} {A : I → Matrix V V ℂ}

/-- **Coutinho–Godsil–Guo–Vanhove Theorem (a) (Class-of-scheme permutation matrix)**: if `X` is a
simple graph in the Bose–Mesner algebra of a symmetric association scheme `(A_i)_{i ∈ I}` and `X`
admits PST from `u` to `v` at time `τ`, then there exist a unique relation index `t : I` (with
`X.quantumWalk τ = γ' • A t` for some `γ'`) together with `σ : Equiv.Perm V` and `γ : ℂ` such that
`t ≠ i₀`, `valency A t = 1`, `orderOf σ = 2`, `Function.fixedPoints σ = ∅`, `σ u = v`, `‖γ‖ = 1`,
`A t = σ.permMatrix ℂ`, and `X.quantumWalk τ = γ • A t`. -/
theorem exists_permMatrix_of_hasPerfectStateTransferAt
    (hsym : IsSymmAssociationScheme i₀ A) {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} {τ : ℝ} (hpst : X.HasPerfectStateTransferAt u v τ) :
    (∃! t : I, ∃ γ : ℂ, X.quantumWalk τ = γ • A t) ∧
      ∃ (t : I) (σ : Equiv.Perm V) (γ : ℂ),
        t ≠ i₀ ∧ valency A t = 1 ∧ orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧
        σ u = v ∧ ‖γ‖ = 1 ∧ A t = σ.permMatrix ℂ ∧ X.quantumWalk τ = γ • A t := by
  classical
  have hA := hsym.isAssociationScheme
  obtain ⟨huv, _, hγ_norm⟩ := (X.hasPerfectStateTransferAt_iff_norm_eq_one u v τ).mp hpst
  let γ : ℂ := X.quantumWalk τ u v
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by dsimp [γ] at h0; simp [h0] at hγ_norm
  obtain ⟨c, hc⟩ :=
    hA.mem_boseMesnerSubmodule_iff.mp (hsym.quantumWalk_mem_boseMesnerSubmodule hX τ)
  have hval_on_class (i : I) (x y : V) (hxy : A i x y = 1) : X.quantumWalk τ x y = c i := by
    rw [hc, Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [hxy]
    · intro k _ hki
      simp [AssociationScheme.apply_eq_zero_of_ne_of_sum_allOnes hA.isZeroOneMatrix
        hA.sum_eq_allOnes hxy hki]
    · simp
  obtain ⟨t, ht_uv, ht_uniq_uv⟩ := hA.existsUnique_apply_eq_one u v
  have ht_ne_i₀ : t ≠ i₀ := fun h0 ↦ by
    subst h0; rw [hA.apply_i₀, Matrix.one_apply_ne huv] at ht_uv; exact zero_ne_one ht_uv
  have hct : c t = γ := (hval_on_class t u v ht_uv).symm
  obtain ⟨u₀⟩ := hA.nonempty_vertex
  have hval_t : valency A t = 1 := by
    let S : Finset V := Finset.univ.filter fun y : V ↦ A t u₀ y = 1
    have hle : (S.card : ℝ) ≤ 1 := by
      calc (S.card : ℝ) = ∑ y ∈ S, (1 : ℝ) := by simp
        _ = ∑ y ∈ S, ‖X.quantumWalk τ u₀ y‖ ^ 2 :=
            Finset.sum_congr rfl fun y hy ↦ by
              rw [hval_on_class t u₀ y (Finset.mem_filter.mp hy).2, hct, hγ_norm, one_pow]
        _ ≤ ∑ y : V, ‖X.quantumWalk τ u₀ y‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ ↦ sq_nonneg _)
        _ = 1 := X.sum_norm_sq_quantumWalk_eq_one τ u₀
    exact le_antisymm (hA.card_row_eq_valency t u₀ ▸ by exact_mod_cast hle) (hA.valency_pos t)
  have hci_zero (i : I) (hit : i ≠ t) : c i = 0 := by
    obtain ⟨x, y, hxy⟩ := AssociationScheme.exists_apply_eq_one_of_ne_zero
      (hA.isZeroOneMatrix i) (hA.ne_zero i)
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp ((hA.card_row_eq_valency t x).trans hval_t)
    have hz₀_in : z₀ ∈ Finset.univ.filter (fun z : V ↦ A t x z = 1) :=
      hz₀ ▸ Finset.mem_singleton_self z₀
    have hz₀_mem : A t x z₀ = 1 := (Finset.mem_filter.mp hz₀_in).2
    have hy_ne : y ≠ z₀ := fun hyz ↦ by
      subst hyz; obtain ⟨_, _, huniq⟩ := hA.existsUnique_apply_eq_one x y
      exact hit ((huniq i hxy).trans (huniq t hz₀_mem).symm)
    have hcol := (X.quantumWalk_mulVec_single_eq_smul_iff τ x z₀ γ).mpr
      ⟨(hval_on_class t x z₀ hz₀_mem).trans hct, hγ_norm⟩
    have hwalk_xy : X.quantumWalk τ x y = 0 := by
      rw [X.quantumWalk_apply_comm τ x y]
      simpa [Matrix.mulVec_single_one, Pi.single_eq_of_ne hy_ne] using congrFun hcol y
    exact (hval_on_class i x y hxy).symm.trans hwalk_xy
  have hwalk_eq : X.quantumWalk τ = γ • A t := by
    rw [hc, Finset.sum_eq_single t (fun i _ hit ↦ by simp [hci_zero i hit]) (by simp), hct]
  have ht_uniq_walk : ∀ t' : I, (∃ γ' : ℂ, X.quantumWalk τ = γ' • A t') → t' = t := by
    rintro t' ⟨γ', hwalk'⟩
    have heval := congrArg (fun M : Matrix V V ℂ ↦ M u v) hwalk'
    have hat'_ne : A t' u v ≠ 0 := fun h0 ↦ hγ_ne (by simpa [γ, h0] using heval)
    exact ht_uniq_uv t' ((hA.isZeroOneMatrix t' u v).resolve_left hat'_ne)
  have hrow_t (x : V) : ∃! y : V, A t x y = 1 := by
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp ((hA.card_row_eq_valency t x).trans hval_t)
    have hmem (z : V) : A t x z = 1 ↔ z = y₀ := by simpa using Finset.ext_iff.mp hy₀ z
    exact ⟨y₀, (hmem y₀).mpr rfl, fun z hz ↦ (hmem z).mp hz⟩
  let f : V → V := fun x ↦ (hrow_t x).choose
  have hf_spec (x : V) : A t x (f x) = 1 := (hrow_t x).choose_spec.1
  have hf_ne (x : V) : f x ≠ x := fun hx ↦ by
    have h1 := hf_spec x; rw [hx, hA.diag_apply_eq t x] at h1; simp [ht_ne_i₀] at h1
  have hf_uv : f u = v := ((hrow_t u).choose_spec.2 v ht_uv).symm
  have hf_inv : Function.Involutive f := fun x ↦ by
    have hsym_t : A t (f x) x = 1 := ((hsym.isSymm t).apply x (f x)).trans (hf_spec x)
    exact ((hrow_t (f x)).choose_spec.2 x hsym_t).symm
  obtain ⟨hord, hfix, hσ_uv, _, _⟩ := fixedPointFree_involutive_perm_props hf_inv hf_ne hf_uv
  let σ : Equiv.Perm V := ⟨f, f, hf_inv, hf_inv⟩
  have hσ (x : V) : σ x = f x := rfl
  have hAt_perm : A t = σ.permMatrix ℂ := by
    ext x y
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, hσ]
    by_cases hy : y = f x
    · subst hy; simp [hf_spec x]
    · simp only [Ne.symm hy, ↓reduceIte]
      exact (hA.isZeroOneMatrix t x y).resolve_right fun h1 ↦ hy ((hrow_t x).choose_spec.2 y h1)
  exact ⟨⟨t, ⟨γ, hwalk_eq⟩, ht_uniq_walk⟩,
    ⟨t, σ, γ, ht_ne_i₀, hval_t, hord, hfix, hσ_uv, hγ_norm, hAt_perm, hwalk_eq⟩⟩

/-- Any simple graph `X` in the Bose–Mesner algebra of a symmetric association scheme admitting PST
has an even number of vertices. -/
theorem even_card_of_hasPerfectStateTransfer_boseMesner
    (hsym : IsSymmAssociationScheme i₀ A) {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} (hpst : X.HasPerfectStateTransfer u v) :
    Even (Fintype.card V) := by
  obtain ⟨τ, hτ⟩ := (X.hasPerfectStateTransfer_def u v).mp hpst
  obtain ⟨_, ⟨_, σ, _, _, _, hord, hfix, _, _, _, _⟩⟩ :=
    hsym.exists_permMatrix_of_hasPerfectStateTransferAt hX hτ
  exact even_card_of_orderOf_eq_two_of_fixedPoints_empty u hord hfix

/-- **Coutinho–Godsil–Guo–Vanhove Theorem (b) (Eigenvalue integrality — spectrum form)**: if a
simple graph `X` in the Bose–Mesner algebra of a symmetric association scheme admits PST between
`u` and `v`, then every real adjacency eigenvalue `θ ∈ X.spectrumMultiset.toFinset` is in `ℤ`. -/
theorem spectrum_subset_int_of_hasPerfectStateTransfer
    (hsym : IsSymmAssociationScheme i₀ A) {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} (hpst : X.HasPerfectStateTransfer u v) :
    ∀ θ ∈ X.spectrumMultiset.toFinset, θ ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  obtain ⟨E, hE⟩ := hsym.isCommAssociationScheme.exists_primitiveIdempotentBasis
  obtain ⟨⟨μ, hμ, _⟩, hμ_prop⟩ :=
    hsym.existsUnique_real_eigenvalue_of_adjMatrix_mem_boseMesner hE hX
  obtain ⟨hX_sum, hμ_i₀⟩ := hμ_prop μ hμ
  obtain ⟨hsupp_u, hspec_eq⟩ :=
    hsym.eigenvalueSupport_eq_spectrum_of_adjMatrix_mem_boseMesner hE hμ u
  have hreg := hsym.isRegularOfDegree_of_adjMatrix_mem_boseMesner hX u
  let d : ℕ := X.degree u
  have hd_pos : 0 < d := by
    by_contra! hd0
    have hd_zero : d = 0 := Nat.le_zero.mp hd0
    have hX_zero : X.adjMatrix ℂ = 0 := by
      ext x y; simp only [adjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]; intro hxy
      have hpos : 0 < X.degree x := Finset.card_pos.mpr ⟨y, (X.mem_neighborFinset x y).mpr hxy⟩
      have hdx : X.degree x = d := hreg x
      omega
    obtain ⟨τ, hτ⟩ := (X.hasPerfectStateTransfer_def u v).mp hpst
    obtain ⟨huv, _, hnorm⟩ := (X.hasPerfectStateTransferAt_iff_norm_eq_one u v τ).mp hτ
    rw [quantumWalk_def, hX_zero, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_ne huv,
      norm_zero] at hnorm; norm_num at hnorm
  have htrace_zero : ∑ i : I, (AssociationScheme.multiplicity (E i) : ℝ) * μ i = 0 := by
    have htr := congrArg (fun M : Matrix V V ℂ ↦ (M.trace).re) hX_sum
    have hlhs : ((X.adjMatrix ℂ).trace).re = 0 := by
      simp [Matrix.trace, Matrix.diag_apply, adjMatrix_apply]
    rw [hlhs, Matrix.trace_sum] at htr
    have hrhs : (∑ i : I, ((μ i : ℂ) • E i).trace).re =
        ∑ i : I, (AssociationScheme.multiplicity (E i) : ℝ) * μ i := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.trace_smul, hE.trace_eq_multiplicity i, smul_eq_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    linarith
  have hex_neg : ∃ i₁ : I, μ i₁ < 0 := by
    by_contra! hall
    have hpos_i₀ : 0 < (AssociationScheme.multiplicity (E i₀) : ℝ) * μ i₀ := by
      rw [hE.multiplicity_j₀, Nat.cast_one, one_mul, hμ_i₀ u]; exact Nat.cast_pos.mpr hd_pos
    have hpos_sum : 0 < ∑ i : I, (AssociationScheme.multiplicity (E i) : ℝ) * μ i :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hall i))
        ⟨i₀, Finset.mem_univ i₀, hpos_i₀⟩
    linarith
  obtain ⟨i₁, hi₁_neg⟩ := hex_neg
  let δ : ℝ := μ i₀ - μ i₁
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [hμ_i₀ u]; linarith [show (0 : ℝ) < (d : ℝ) from Nat.cast_pos.mpr hd_pos]
  have hmem_supp (i : I) : μ i ∈ X.eigenvalueSupport u :=
    hsupp_u ▸ Finset.mem_image_of_mem μ (Finset.mem_univ i)
  choose r hr using fun i : I ↦
    hpst.ratio_mem_range_ratCast (hmem_supp i₀) (hmem_supp i) (hmem_supp i₀) (hmem_supp i₁)
      (sub_ne_zero.mp hδ_pos.ne')
  have hμ_expr (i : I) : μ i = (d : ℝ) - (r i : ℝ) * δ := by
    have h1 := congrArg (· * δ) (hr i)
    rw [div_mul_cancel₀ _ hδ_pos.ne', hμ_i₀ u] at h1; linarith
  let R : ℚ := ∑ i : I, (AssociationScheme.multiplicity (E i) : ℚ) * r i
  have hsum_mult : (∑ i : I, (AssociationScheme.multiplicity (E i) : ℝ)) =
      (Fintype.card V : ℝ) := by exact_mod_cast hE.sum_multiplicity
  have hR_mul : (R : ℝ) * δ = (Fintype.card V * d : ℝ) := by
    have hcalc : ∑ i : I, (AssociationScheme.multiplicity (E i) : ℝ) * μ i =
        (Fintype.card V * d : ℝ) - (R : ℝ) * δ := by
      simp_rw [hμ_expr, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_mult]
      congr 1; dsimp [R]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hVd_pos : (0 : ℝ) < (Fintype.card V * d : ℝ) := by
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    positivity
  have hR_ne : (R : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hR_mul; linarith
  have hδ_rat : δ = (((Fintype.card V * d : ℚ) / R : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff hR_ne]; linarith
  intro θ hθ
  rw [← X.mem_range_ratCast_iff_mem_range_intCast_of_mem_spectrumMultiset
    (Multiset.mem_toFinset.mp hθ)]
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hspec_eq ▸ hθ)
  exact ⟨(d : ℚ) - r i * ((Fintype.card V * d : ℚ) / R),
    by rw [hμ_expr i, hδ_rat]; push_cast; ring⟩

section WithIdempotentBasis

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Coutinho–Godsil–Guo–Vanhove Theorem (b) (Eigenvalue integrality — idempotent form)**: if `X`
in the Bose–Mesner algebra admits PST between `u` and `v`, then there exists a unique integer
family `lam : J → ℤ` such that `X.adjMatrix ℂ * E j = (lam j : ℂ) • E j` for all `j : J`, and
`lam j₀ = (X.degree u : ℤ)`. -/
theorem existsUnique_int_eigenvalue_of_hasPerfectStateTransfer
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} (hpst : X.HasPerfectStateTransfer u v) :
    (∃! lam : J → ℤ, ∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) ∧
      ∀ lam : J → ℤ, (∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) →
        lam j₀ = (X.degree u : ℤ) := by
  obtain ⟨⟨μ, hμ, hμ_uniq⟩, hμ_prop⟩ :=
    hsym.existsUnique_real_eigenvalue_of_adjMatrix_mem_boseMesner hE hX
  obtain ⟨_, hspec⟩ := hsym.eigenvalueSupport_eq_spectrum_of_adjMatrix_mem_boseMesner hE hμ u
  have hint := hsym.spectrum_subset_int_of_hasPerfectStateTransfer hX hpst
  choose lam hlam_real using fun j : J ↦
    hint (μ j) (hspec ▸ Finset.mem_image_of_mem μ (Finset.mem_univ j))
  have hlam_eig (j : J) : X.adjMatrix ℂ * E j = (lam j : ℂ) • E j := by
    have hcast : (lam j : ℂ) = (μ j : ℂ) := by exact_mod_cast hlam_real j
    rw [hcast]; exact hμ j
  have huniq (lam' : J → ℤ) (hlam' : ∀ j : J, X.adjMatrix ℂ * E j = (lam' j : ℂ) • E j) :
      lam' = lam := by
    have hreal_eq : (fun j ↦ (lam' j : ℝ)) = μ := hμ_uniq _ fun j ↦ by simpa using hlam' j
    funext j; exact Int.cast_injective (α := ℝ) ((congrFun hreal_eq j).trans (hlam_real j).symm)
  refine ⟨⟨lam, hlam_eig, huniq⟩, fun lam' hlam' ↦ ?_⟩
  obtain rfl := huniq lam' hlam'
  exact Int.cast_injective (α := ℝ) ((hlam_real j₀).trans ((hμ_prop μ hμ).2 u))

/-- **Coutinho–Godsil–Guo–Vanhove Theorem (c) (2-adic valuation partition)**: if `X` in the
Bose–Mesner algebra of a symmetric association scheme admits PST from `u` to `v` at time `τ`, with
`X.quantumWalk τ = γ • A t` and integer eigenvalue family `lam : J → ℤ`
(`X.adjMatrix ℂ * E j = (lam j : ℂ) • E j`), then `J` partitions into `{j | A t * E j = E j}`
(containing `j₀`) and `{l | A t * E l = -E l}` (nonempty), `α_X := gcd_j (lam j₀ - lam j) > 0`,
`emultiplicity 2 α_X < emultiplicity 2 (lam j₀ - lam j)` on the `+1` class, and
`emultiplicity 2 (lam j₀ - lam l) = emultiplicity 2 α_X` on the `-1` class. -/
theorem emultiplicity_two_sub_of_hasPerfectStateTransferAt
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} {τ : ℝ} (hpst : X.HasPerfectStateTransferAt u v τ)
    {t : I} {γ : ℂ} (hwalk : X.quantumWalk τ = γ • A t)
    {lam : J → ℤ} (hlam : ∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) :
    (∀ j : J, A t * E j = E j ∨ A t * E j = -E j) ∧
    (∀ j : J, ¬ (A t * E j = E j ∧ A t * E j = -E j)) ∧
    A t * E j₀ = E j₀ ∧
    (∃ l : J, A t * E l = -E l) ∧
    0 < Finset.univ.gcd (fun j : J ↦ lam j₀ - lam j) ∧
    (∀ j : J, A t * E j = E j →
      emultiplicity (2 : ℤ) (Finset.univ.gcd fun k : J ↦ lam j₀ - lam k) <
        emultiplicity (2 : ℤ) (lam j₀ - lam j)) ∧
    (∀ l : J, A t * E l = -E l →
      emultiplicity (2 : ℤ) (lam j₀ - lam l) =
        emultiplicity (2 : ℤ) (Finset.univ.gcd fun k : J ↦ lam j₀ - lam k)) := by
  have hA := hsym.isAssociationScheme
  obtain ⟨⟨t₀, _, ht₀_uniq⟩, ⟨t₁, σ, γ₁, ht₁_ne, hval₁, hord₁, _, _, hγ₁_norm, hAt₁_perm,
    hwalk₁⟩⟩ := hsym.exists_permMatrix_of_hasPerfectStateTransferAt hX hpst
  have ht_eq_t₁ : t = t₁ := (ht₀_uniq t ⟨γ, hwalk⟩).trans (ht₀_uniq t₁ ⟨γ₁, hwalk₁⟩).symm
  subst ht_eq_t₁
  have hγ_eq : γ = γ₁ := eq_of_smul_eq_smul_of_ne_zero (hA.ne_zero t) (hwalk.symm.trans hwalk₁)
  subst hγ_eq
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ₁_norm
  have hT_sq : A t * A t = 1 := by
    have hσ_sq : σ ^ 2 = 1 := by rw [← hord₁]; exact pow_orderOf_eq_one σ
    rw [hAt₁_perm, ← Matrix.permMatrix_mul, ← sq, hσ_sq, Matrix.permMatrix_one]
  have hpart (j : J) : A t * E j = E j ∨ A t * E j = -E j := by
    let p : ℂ := firstEigenmatrix A E j t
    have hp : A t * E j = p • E j := hE.adj_mul_idempotent t j
    have hmul2 : (p * p) • E j = (1 : ℂ) • E j := by
      rw [one_smul, ← smul_smul, ← hp, ← Matrix.mul_smul, ← hp, ← Matrix.mul_assoc, hT_sq,
        Matrix.one_mul]
    have hp2 : p * p = 1 := eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero j) hmul2
    rcases mul_eq_zero.mp (by linear_combination hp2 : (p - 1) * (p + 1) = 0) with h1 | hneg1
    · left; rw [hp, sub_eq_zero.mp h1, one_smul]
    · right; rw [hp, eq_neg_of_add_eq_zero_left hneg1, neg_one_smul]
  have hdisj (j : J) : ¬ (A t * E j = E j ∧ A t * E j = -E j) := fun ⟨h1, h2⟩ ↦ by
    have h2E : (2 : ℂ) • E j = 0 := by rw [two_smul, add_eq_zero_iff_eq_neg]; exact h1.symm.trans h2
    exact hE.ne_zero j ((smul_eq_zero.mp h2E).resolve_left two_ne_zero)
  have hj₀_pos : A t * E j₀ = E j₀ := by
    rw [hE.adj_mul_idempotent t j₀, hE.firstEigenmatrix_j₀ t, hval₁, Nat.cast_one, one_smul]
  have hex_neg_class : ∃ l : J, A t * E l = -E l := by
    by_contra! hall
    have hAt_one : A t = A i₀ := by
      calc A t = A t * ∑ j : J, E j := by rw [hE.sum_eq_one, Matrix.mul_one]
        _ = ∑ j : J, A t * E j := Matrix.mul_sum _ _ _
        _ = ∑ j : J, E j := Finset.sum_congr rfl fun j _ ↦ (hpart j).resolve_right (hall j)
        _ = A i₀ := hE.sum_eq_one.trans hA.apply_i₀.symm
    exact ht₁_ne (hA.injective hAt_one)
  have hwalk_sum := hsym.quantumWalk_eq_sum_idempotent_of_adjMatrix_mem_boseMesner hE hX
    (μ := fun j ↦ (lam j : ℝ)) (fun j ↦ by rw [Complex.ofReal_intCast]; exact hlam j) τ
  have hexp_on_E (j : J) :
      Complex.exp (Complex.I * (τ : ℂ) * (lam j : ℂ)) • E j = γ • (A t * E j) := by
    have hlhs : X.quantumWalk τ * E j = Complex.exp (Complex.I * (τ : ℂ) * (lam j : ℂ)) • E j := by
      rw [hwalk_sum, Finset.sum_mul]; simp_rw [Matrix.smul_mul, hE.mul_eq]
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj]) (by simp)]
      simp [Complex.ofReal_intCast]
    exact hlhs.symm.trans (by rw [hwalk, Matrix.smul_mul])
  have hexp_pos (j : J) (hj : A t * E j = E j) :
      Complex.exp (Complex.I * (τ : ℂ) * (lam j : ℂ)) = γ :=
    eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero j) (by simpa [hj] using hexp_on_E j)
  have hexp_neg (l : J) (hl : A t * E l = -E l) :
      Complex.exp (Complex.I * (τ : ℂ) * (lam l : ℂ)) = -γ :=
    eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero l)
      (by simpa [hl, smul_neg, neg_smul] using hexp_on_E l)
  have hexp_j₀ : Complex.exp (Complex.I * (τ : ℂ) * (lam j₀ : ℂ)) = γ := hexp_pos j₀ hj₀_pos
  have hex_M (j : J) : ∃ m : ℤ,
      τ * ((lam j₀ - lam j : ℤ) : ℝ) = (m : ℝ) * Real.pi ∧ (Even m ↔ A t * E j = E j) := by
    rcases hpart j with hj_pos | hj_neg
    · have hdiv : Complex.exp (Complex.I * ((τ * ((lam j₀ - lam j : ℤ) : ℝ) : ℝ) : ℂ)) =
          ((1 : ℤ) : ℂ) := by
        rw [show Complex.I * ((τ * ((lam j₀ - lam j : ℤ) : ℝ) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (lam j₀ : ℂ) - Complex.I * (τ : ℂ) * (lam j : ℂ) by
            push_cast; ring,
          Complex.exp_sub, hexp_j₀, hexp_pos j hj_pos, div_self hγ_ne, Int.cast_one]
      obtain ⟨m, hm, hev⟩ := exists_int_mul_pi_of_exp_eq_sign (Or.inl rfl) hdiv
      exact ⟨m, hm, by simp [hj_pos, hev]⟩
    · have hdiv : Complex.exp (Complex.I * ((τ * ((lam j₀ - lam j : ℤ) : ℝ) : ℝ) : ℂ)) =
          ((-1 : ℤ) : ℂ) := by
        rw [show Complex.I * ((τ * ((lam j₀ - lam j : ℤ) : ℝ) : ℝ) : ℂ) =
          Complex.I * (τ : ℂ) * (lam j₀ : ℂ) - Complex.I * (τ : ℂ) * (lam j : ℂ) by
            push_cast; ring,
          Complex.exp_sub, hexp_j₀, hexp_neg j hj_neg, div_neg, div_self hγ_ne, Int.cast_neg,
          Int.cast_one]
      obtain ⟨m, hm, hev⟩ := exists_int_mul_pi_of_exp_eq_sign (Or.inr rfl) hdiv
      have hnot_pos : ¬ A t * E j = E j := fun hpos ↦ hdisj j ⟨hpos, hj_neg⟩
      exact ⟨m, hm, by simp [hnot_pos, show ¬ Even m from fun hm_ev ↦ absurd (hev.mp hm_ev)
        (by decide)]⟩
  choose M hM_eq hM_ev using hex_M
  let α : ℤ := Finset.univ.gcd fun j : J ↦ lam j₀ - lam j
  obtain ⟨l₀, hl₀⟩ := hex_neg_class
  have hMl₀_odd : ¬ Even (M l₀) := fun hev ↦ hdisj l₀ ⟨(hM_ev l₀).mp hev, hl₀⟩
  have hdiff_l₀_ne : lam j₀ - lam l₀ ≠ 0 := fun h0 ↦ by
    have hM0 : (M l₀ : ℝ) * Real.pi = 0 := by simpa [h0] using (hM_eq l₀).symm
    exact hMl₀_odd (by simp [Int.cast_eq_zero.mp ((mul_eq_zero.mp hM0).resolve_right
      Real.pi_ne_zero)])
  have hα_ne_zero : α ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨l₀, Finset.mem_univ l₀, hdiff_l₀_ne⟩
  have hα_pos : 0 < α :=
    lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) hα_ne_zero.symm
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun j : J ↦ lam j₀ - lam j)
  let K : ℤ := ∑ j : J, M j * g j
  have hτα : τ * (α : ℝ) = (K : ℝ) * Real.pi := by
    calc τ * (α : ℝ) = τ * ((∑ j : J, (lam j₀ - lam j) * g j : ℤ) : ℝ) := by rw [← hg]
      _ = ∑ j : J, (τ * ((lam j₀ - lam j : ℤ) : ℝ)) * (g j : ℝ) := by
          push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : J, ((M j : ℝ) * Real.pi) * (g j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hM_eq j]
      _ = (K : ℝ) * Real.pi := by
          dsimp [K]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  choose q hq using fun j : J ↦ Finset.gcd_dvd (Finset.mem_univ j) (f := fun k ↦ lam j₀ - lam k)
  have hM_fac (j : J) : M j = K * q j := by
    have hreal : (M j : ℝ) * Real.pi = ((K * q j : ℤ) : ℝ) * Real.pi := by
      calc (M j : ℝ) * Real.pi = τ * ((lam j₀ - lam j : ℤ) : ℝ) := (hM_eq j).symm
        _ = (τ * (α : ℝ)) * (q j : ℝ) := by rw [hq j]; push_cast; ring
        _ = ((K * q j : ℤ) : ℝ) * Real.pi := by rw [hτα]; push_cast; ring
    exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hreal)
  have hK_not_dvd : ¬ (2 : ℤ) ∣ K := fun ⟨r, hr⟩ ↦
    hMl₀_odd ⟨r * q l₀, by rw [hM_fac l₀, hr]; ring⟩
  have hfin_α : FiniteMultiplicity (2 : ℤ) α :=
    Int.finiteMultiplicity_iff.mpr ⟨by decide, hα_ne_zero⟩
  refine ⟨hpart, hdisj, hj₀_pos, ⟨l₀, hl₀⟩, hα_pos, ?_, ?_⟩
  · intro j hj
    obtain ⟨s, hs⟩ := (hM_ev j).mpr hj
    have h2_dvd_prod : (2 : ℤ) ∣ K * q j := ⟨s, by rw [← hM_fac j, hs]; ring⟩
    obtain ⟨r, hr⟩ := (Int.prime_two.dvd_or_dvd h2_dvd_prod).resolve_left hK_not_dvd
    rw [hq j, hr, emultiplicity_mul Int.prime_two, emultiplicity_mul Int.prime_two,
      show emultiplicity (2 : ℤ) 2 = 1 from by
        simpa using emultiplicity_pow_self_of_prime Int.prime_two 1,
      hfin_α.emultiplicity_eq_multiplicity]
    let mα : ℕ := _root_.multiplicity (2 : ℤ) α
    change (mα : ℕ∞) < (mα : ℕ∞) + (1 + emultiplicity (2 : ℤ) r)
    calc (mα : ℕ∞) < ((mα + 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self mα)
      _ = (mα : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (mα : ℕ∞) + 1 + emultiplicity (2 : ℤ) r := le_self_add
      _ = (mα : ℕ∞) + (1 + emultiplicity (2 : ℤ) r) := add_assoc _ _ _
  · intro l hl
    have hMl_odd : ¬ Even (M l) := fun hev ↦ hdisj l ⟨(hM_ev l).mp hev, hl⟩
    have h2_not_dvd_q : ¬ (2 : ℤ) ∣ q l := fun ⟨r, hr⟩ ↦
      hMl_odd ⟨K * r, by rw [hM_fac l, hr]; ring⟩
    rw [hq l, emultiplicity_mul Int.prime_two, emultiplicity_eq_zero.mpr h2_not_dvd_q, add_zero]

/-- Combined Coutinho–Godsil–Guo–Vanhove PST package for any simple graph `X` in the Bose–Mesner
algebra of a symmetric association scheme. -/
theorem exists_scheme_pst_decomposition
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} {τ : ℝ} (hpst : X.HasPerfectStateTransferAt u v τ) :
    ∃ (t : I) (σ : Equiv.Perm V) (γ : ℂ) (lam : J → ℤ),
      t ≠ i₀ ∧ valency A t = 1 ∧ orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧
      σ u = v ∧ ‖γ‖ = 1 ∧ A t = σ.permMatrix ℂ ∧ X.quantumWalk τ = γ • A t ∧
      (∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) ∧ lam j₀ = (X.degree u : ℤ) ∧
      0 < Finset.univ.gcd (fun j : J ↦ lam j₀ - lam j) ∧
      (∀ j : J, A t * E j = E j ∨ A t * E j = -E j) ∧
      (∀ j : J, A t * E j = E j →
        emultiplicity (2 : ℤ) (Finset.univ.gcd fun k : J ↦ lam j₀ - lam k) <
          emultiplicity (2 : ℤ) (lam j₀ - lam j)) ∧
      (∀ l : J, A t * E l = -E l →
        emultiplicity (2 : ℤ) (lam j₀ - lam l) =
          emultiplicity (2 : ℤ) (Finset.univ.gcd fun k : J ↦ lam j₀ - lam k)) := by
  obtain ⟨_, ⟨t, σ, γ, ht_ne, hval, hord, hfix, hσ_uv, hγ, hAt, hwalk⟩⟩ :=
    hsym.exists_permMatrix_of_hasPerfectStateTransferAt hX hpst
  have hpst_ex : X.HasPerfectStateTransfer u v := (X.hasPerfectStateTransfer_def u v).mpr ⟨τ, hpst⟩
  obtain ⟨⟨lam, hlam, _⟩, hlam_j₀⟩ :=
    hsym.existsUnique_int_eigenvalue_of_hasPerfectStateTransfer hE hX hpst_ex
  obtain ⟨hpart, _, _, _, hα_pos, hpos_ord, hneg_ord⟩ :=
    hsym.emultiplicity_two_sub_of_hasPerfectStateTransferAt hE hX hpst hwalk hlam
  exact ⟨t, σ, γ, lam, ht_ne, hval, hord, hfix, hσ_uv, hγ, hAt, hwalk, hlam, hlam_j₀ lam hlam,
    hα_pos, hpart, hpos_ord, hneg_ord⟩

/-- **Single-relation corollary**: if the simple graph `toSimpleGraph` of a single non-diagonal
relation `A i₁` (`i₁ ≠ i₀`) in a symmetric association scheme admits PST from `u` to `v` at `τ`,
then column `i₁` of the first eigenmatrix consists of integers `lam : J → ℤ`
(`firstEigenmatrix A E j i₁ = lam j`, `lam j₀ = valency A i₁`) satisfying the CGGV permutation
and 2-adic valuation laws. -/
theorem toSimpleGraph_exists_scheme_pst_decomposition
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) {i₁ : I} (hi₁ : i₁ ≠ i₀)
    [DecidableRel (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).Adj]
    {u v : V} {τ : ℝ}
    (hpst : (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).HasPerfectStateTransferAt
      u v τ) :
    ∃ (t : I) (σ : Equiv.Perm V) (γ : ℂ) (lam : J → ℤ),
      t ≠ i₀ ∧ valency A t = 1 ∧ orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧
      σ u = v ∧ ‖γ‖ = 1 ∧ A t = σ.permMatrix ℂ ∧
      (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).quantumWalk τ = γ • A t ∧
      (∀ j : J, firstEigenmatrix A E j i₁ = (lam j : ℂ)) ∧ lam j₀ = (valency A i₁ : ℤ) ∧
      0 < Finset.univ.gcd (fun j : J ↦ lam j₀ - lam j) ∧
      (∀ j : J, A t * E j = E j ∨ A t * E j = -E j) ∧
      (∀ j : J, A t * E j = E j →
        emultiplicity (2 : ℤ) (Finset.univ.gcd fun k : J ↦ lam j₀ - lam k) <
          emultiplicity (2 : ℤ) (lam j₀ - lam j)) ∧
      (∀ l : J, A t * E l = -E l →
        emultiplicity (2 : ℤ) (lam j₀ - lam l) =
          emultiplicity (2 : ℤ) (Finset.univ.gcd fun k : J ↦ lam j₀ - lam k)) := by
  let X := hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)
  have hX_adj : X.adjMatrix ℂ = A i₁ :=
    hsym.isAssociationScheme.adjMatrix_toSimpleGraph hi₁ (hsym.isSymm i₁)
  have hX_mem : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule :=
    hX_adj ▸ hsym.isAssociationScheme.apply_mem_boseMesnerSubmodule i₁
  obtain ⟨t, σ, γ, lam, ht_ne, hval, hord, hfix, hσ_uv, hγ, hAt, hwalk, hlam, hlam_j₀,
    hα_pos, hpart, hpos_ord, hneg_ord⟩ :=
    hsym.exists_scheme_pst_decomposition hE hX_mem hpst
  have hP_eq (j : J) : firstEigenmatrix A E j i₁ = (lam j : ℂ) :=
    eq_of_smul_eq_smul_of_ne_zero (hE.ne_zero j)
      ((hE.adj_mul_idempotent i₁ j).symm.trans (hX_adj ▸ hlam j))
  have hdeg : X.degree u = valency A i₁ :=
    hsym.isAssociationScheme.isRegularOfDegree_toSimpleGraph hi₁ (hsym.isSymm i₁) u
  exact ⟨t, σ, γ, lam, ht_ne, hval, hord, hfix, hσ_uv, hγ, hAt, hwalk, hP_eq,
    hdeg ▸ hlam_j₀, hα_pos, hpart, hpos_ord, hneg_ord⟩

end WithIdempotentBasis

end CGGVTheorems

end IsSymmAssociationScheme

end AssociationSchemeStateTransfer

/-! ### 6. Concrete Positive and Negative State Transfer and Periodicity Witnesses -/

namespace SimpleGraph

section ConcreteWitnesses

open AssociationScheme

/-- On `Fin 2`, the relation graph of `completeSchemeAdj (Fin 2) 1` coincides with `pathGraph 2`. -/
theorem toSimpleGraph_completeSchemeAdj_fin_two_eq_pathGraph_two :
    (isSymmAssociationScheme_completeSchemeAdj (Fin 2)).isAssociationScheme.toSimpleGraph
      (by decide : (1 : Fin 2) ≠ 0) ((isSymmAssociationScheme_completeSchemeAdj (Fin 2)).isSymm 1) =
      pathGraph 2 := by
  ext a b; rw [IsAssociationScheme.toSimpleGraph_adj]
  fin_cases a <;> fin_cases b <;> simp [completeSchemeAdj_one, pathGraph_adj]

/-- Positive scheme PST witness: `pathGraph 2` belongs to the Bose--Mesner algebra of
`completeSchemeAdj (Fin 2)` and exhibits PST between `0` and `1` at `π / 2`. -/
theorem hasPerfectStateTransferAt_completeSchemeAdj_fin_two :
    (pathGraph 2).adjMatrix ℂ ∈
        (isSymmAssociationScheme_completeSchemeAdj (Fin 2)
          ).isAssociationScheme.boseMesnerSubmodule ∧
      (pathGraph 2).HasPerfectStateTransferAt 0 1 (Real.pi / 2) := by
  refine ⟨?_, hasPerfectStateTransferAt_pathGraph_two⟩
  have hadj : (pathGraph 2).adjMatrix ℂ = completeSchemeAdj (Fin 2) 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [adjMatrix_apply, pathGraph_adj, completeSchemeAdj_one]
  rw [hadj]
  exact (isSymmAssociationScheme_completeSchemeAdj (Fin 2)
    ).isAssociationScheme.apply_mem_boseMesnerSubmodule 1

/-- Negative PST witness: `K₃` (`⊤ : SimpleGraph (Fin 3)`) admits no PST between any pair of
vertices. -/
theorem not_hasPerfectStateTransfer_top_fin_three (u v : Fin 3) :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasPerfectStateTransfer u v :=
  not_hasPerfectStateTransfer_top_of_three_le_card (by simp) u v

/-- Positive integrality witness: every real adjacency eigenvalue of `cycleGraph 4` is an integer
(`∈ {2, 0, -2}`). -/
theorem spectrum_cycleGraph_four_subset_int :
    ∀ θ ∈ (cycleGraph 4).spectrumMultiset.toFinset, θ ∈ Set.range ((↑) : ℤ → ℝ) := by
  intro θ hθ
  obtain ⟨v, hv_ne, hv_eig⟩ :=
    ((cycleGraph 4).mem_spectrumMultiset_iff_exists_eigenvector θ).mp (Multiset.mem_toFinset.mp hθ)
  have hrow (i : Fin 4) := congrFun (((cycleGraph 4).mem_eigenspace_iff θ v).mp hv_eig) i
  have hm2 : (-2 : Fin 4) ≠ 1 := by decide
  have hm3 : (-3 : Fin 4) = 1 := by decide
  have e0 : v 1 + v 3 = θ * v 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, cycleGraph_adj,
      hm2, hm3] using hrow 0
  have e1 : v 0 + v 2 = θ * v 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, cycleGraph_adj] using
      hrow 1
  have e2 : v 1 + v 3 = θ * v 2 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, cycleGraph_adj,
      hm2] using hrow 2
  have e3 : v 0 + v 2 = θ * v 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, cycleGraph_adj,
      hm3] using hrow 3
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  have h0 : (θ ^ 3 - 4 * θ) * v i₀ = 0 := by
    fin_cases i₀ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination -(θ ^ 2 - 4) * e0 - θ * (e1 + e3) - 2 * (e0 + e2)
    · linear_combination -(θ ^ 2 - 4) * e1 - θ * (e0 + e2) - 2 * (e1 + e3)
    · linear_combination -(θ ^ 2 - 4) * e2 - θ * (e1 + e3) - 2 * (e0 + e2)
    · linear_combination -(θ ^ 2 - 4) * e3 - θ * (e0 + e2) - 2 * (e1 + e3)
  have hpoly : θ * ((θ - 2) * (θ + 2)) = 0 := by
    linear_combination (mul_eq_zero.mp h0).resolve_right hi₀
  rcases mul_eq_zero.mp hpoly with h0 | hpm
  · exact ⟨0, by simp [h0]⟩
  · rcases mul_eq_zero.mp hpm with hm | hp
    · exact ⟨2, by norm_num; linarith⟩
    · exact ⟨-2, by norm_num; linarith⟩

/-- Positive periodicity witness: `(cycleGraph 4).quantumWalk (2 * Real.pi) = 1`. -/
theorem quantumWalk_cycleGraph_four_two_pi :
    (cycleGraph 4).quantumWalk (2 * Real.pi) = 1 :=
  (cycleGraph 4).quantumWalk_two_pi_eq_one_of_spectrum_subset_int
    spectrum_cycleGraph_four_subset_int

/-- Positive periodicity witness: `cycleGraph 4` is a periodic graph. -/
theorem isPeriodicGraph_cycleGraph_four : (cycleGraph 4).IsPeriodicGraph :=
  (cycleGraph 4).isPeriodicGraph_of_spectrum_subset_int spectrum_cycleGraph_four_subset_int

end ConcreteWitnesses

end SimpleGraph
