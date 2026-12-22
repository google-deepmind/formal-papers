/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import TauCeti.NumberTheory.Pisot.Basic

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Pisot $\beta$-Orbits, Eventual Periodicity, and Parry $\beta$-Numbers

This module establishes the finiteness and eventual periodicity of orbits of the Rényi–Parry
$\beta$-transformation $T_\beta(x) = \mathrm{fract}(\beta x)$ at points in $\mathbb{Q}(\beta)$
when $\beta$ is a Pisot number (Schmidt 1980), together with Bertrand's theorem (1977) that every
Pisot number is a Parry $\beta$-number and hence admits a finite Markov refinement of its branch
partition. All proofs use standard Lean axioms.

## Main results

- `PaperLib.Dynamics.finite_range_betaMap_iterate_of_isPisot`: for a Pisot number $\beta$ and any
  $x \in \mathbb{Q}[\beta]$, the forward orbit $\{T_\beta^{[n]}(x) : n \in \mathbb{N}\}$ is finite.
- `PaperLib.Dynamics.eventually_periodic_betaMap_of_isPisot`: for a Pisot number $\beta$ and any
  $x \in \mathbb{Q}[\beta]$, the orbit $n \mapsto T_\beta^{[n]}(x)$ is eventually periodic.
- `PaperLib.Dynamics.isBetaNumber_of_isPisot`: every Pisot number is a Parry $\beta$-number.
- `PaperLib.Dynamics.exists_finite_markov_refinement_of_isPisot`: every Pisot number admits a
  finite pairwise disjoint half-open Markov refinement of its $\beta$-branch partition on $[0, 1)$.

## References

- K. Schmidt, "On Periodic Expansions of Pisot Numbers and Salem Numbers",
  *Bull. London Math. Soc.* **12** (1980), no. 4, 269–278, `doi:10.1112/blms/12.4.269`.
- A. Bertrand, "Développements en base de Pisot et répartition modulo 1",
  *C. R. Acad. Sci. Paris Sér. A-B* **285** (1977), A419–A421.
- A. Bertrand-Mathis, "Développement en base $\theta$, répartition modulo un de la suite
  $(x\theta^n)$, langages codés et $\theta$-shift", *Bull. Soc. Math. France* **114** (1986),
  271–323, `doi:10.24033/bsmf.2058`.
- W. Parry, "On the $\beta$-expansions of real numbers", *Acta Math. Acad. Sci. Hungar.* **11**
  (1960), 401–416, `doi:10.1007/bf02020954`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications **90**, Cambridge University Press, 2002, `doi:10.1017/cbo9781107326019`.
* I. Dey, I. Cherkaoui, *Deterministic Johnson--Lindenstrauss Projections from Pisot
  $β$-Transformations for Zero-Knowledge Private Routing*, arXiv:2608.13078 (2026) (source
  licensed under CC BY 4.0).

## Tags

Pisot number, beta-transformation, Parry number, Markov partition, symbolic dynamics
-/

public section

namespace PaperLib.Dynamics

open Polynomial Set
open _root_.Dynamics

private lemma clear_denom_adjoin_rat {β x : ℝ} (hx : x ∈ Algebra.adjoin ℚ ({β} : Set ℝ)) :
    ∃ (q : ℕ) (f₀ : ℤ[X]), 0 < q ∧ aeval β f₀ = (q : ℝ) * x := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨g, rfl⟩ := hx
  let q : ℕ := ∏ i ∈ g.support, (g.coeff i).den
  have hq : 0 < q := Finset.prod_pos fun i _ ↦ (g.coeff i).pos
  let f₀ : ℤ[X] :=
    ∑ i ∈ g.support, monomial i ((g.coeff i).num * ((q / (g.coeff i).den : ℕ) : ℤ))
  refine ⟨q, f₀, hq, ?_⟩
  have hg : g = ∑ i ∈ g.support, monomial i (g.coeff i) := g.as_sum_support
  conv_rhs => rw [hg]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_monomial, eq_intCast, eq_ratCast]
  rw [← mul_assoc]
  congr 1
  have hdvd : (g.coeff i).den ∣ q := Finset.dvd_prod_of_mem _ hi
  have hq_rat :
      (((g.coeff i).num * ((q / (g.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) =
        (q : ℚ) * g.coeff i := by
    have hmul : ((g.coeff i).den : ℚ) * ((q / (g.coeff i).den : ℕ) : ℚ) = (q : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [Int.cast_mul, Int.cast_natCast, ← hmul, mul_comm ((g.coeff i).den : ℚ), mul_assoc,
      Rat.den_mul_eq_num, mul_comm]
  have hq_real := congrArg (fun r : ℚ ↦ (r : ℝ)) hq_rat
  simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hq_real

private lemma exists_distinct_roots_minpoly_int {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ∃ roots : Fin (minpoly ℤ β).natDegree → ℂ,
      Function.Injective roots ∧ ∀ j, roots j ∈ (minpoly ℤ β).aroots ℂ := by
  let P : ℤ[X] := minpoly ℤ β
  have hint : IsIntegral ℤ β := hβ.isIntegral
  have hP_monic : P.Monic := minpoly.monic hint
  have hPq : minpoly ℚ β = P.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  let Pℂ : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hPℂ_eq : Pℂ = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
    rw [hPq, Polynomial.map_map]
    congr 1
  have hsep : Pℂ.Separable := by
    rw [hPℂ_eq]
    exact (minpoly.irreducible hint.tower_top).separable.map
  have hnodup : Pℂ.roots.Nodup := Polynomial.nodup_roots hsep
  have hsplits : Pℂ.Splits := IsAlgClosed.splits Pℂ
  have hcard : Pℂ.roots.card = P.natDegree := by
    rw [← hsplits.natDegree_eq_card_roots, hP_monic.natDegree_map]
  let L : List ℂ := Pℂ.roots.toList
  have hL_len : L.length = P.natDegree := by
    rw [Multiset.length_toList, hcard]
  have hL_nodup : L.Nodup := Multiset.coe_nodup.mp (by rwa [Multiset.coe_toList])
  refine ⟨fun j ↦ L.get (j.cast hL_len.symm), fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · have hcast := (List.nodup_iff_injective_get.mp hL_nodup) hij
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  · have hmem : L.get (j.cast hL_len.symm) ∈ L := List.get_mem _ _
    exact Multiset.mem_toList.mp hmem

private lemma norm_bound_affine_contraction {γ : ℂ} {M C : ℝ} (hγ : ‖γ‖ < 1)
    {z w : ℕ → ℂ} (hrec : ∀ n, z (n + 1) = γ * z n - w n) (hw : ∀ n, ‖w n‖ ≤ C)
    (hz0 : ‖z 0‖ ≤ M) (hM : C / (1 - ‖γ‖) ≤ M) (n : ℕ) : ‖z n‖ ≤ M := by
  induction n with
  | zero => exact hz0
  | succ n ih =>
    rw [hrec n]
    have h1 : 0 < 1 - ‖γ‖ := sub_pos.mpr hγ
    have h2 : C ≤ M * (1 - ‖γ‖) := (div_le_iff₀ h1).mp hM
    calc ‖γ * z n - w n‖ ≤ ‖γ * z n‖ + ‖w n‖ := norm_sub_le _ _
      _ = ‖γ‖ * ‖z n‖ + ‖w n‖ := by rw [norm_mul]
      _ ≤ ‖γ‖ * M + C := add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg γ)) (hw n)
      _ ≤ M := by linarith

private lemma aeval_eq_sum_fin_of_natDegree_lt {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {p : R[X]} {r : ℕ} (hp : p.natDegree < r) (a : A) :
    aeval a p = ∑ i : Fin r, algebraMap R A (p.coeff i.val) * a ^ i.val := by
  rw [Polynomial.aeval_eq_sum_range' hp,
    Fin.sum_univ_eq_sum_range (fun i ↦ algebraMap R A (p.coeff i) * a ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def]

private lemma finite_range_of_isPisot_bounded_affine {β : ℝ} (hβ : TauCeti.IsPisot β)
    {x : ℕ → ℝ} (hx0 : x 0 ∈ Algebra.adjoin ℚ ({β} : Set ℝ))
    {B : ℝ} (hB : ∀ n, |x n| ≤ B) (hstep : ∀ n, ∃ d : ℤ, x (n + 1) = β * x n - (d : ℝ)) :
    (Set.range x).Finite := by
  classical
  -- Step 1: Clear denominators in `x 0` and lift the recurrence to `ℤ[X]`.
  have hB0 : 0 ≤ B := (abs_nonneg (x 0)).trans (hB 0)
  have hβ0 : 0 < β := zero_lt_one.trans hβ.one_lt
  obtain ⟨q, f₀, hq, hf₀⟩ := clear_denom_adjoin_rat hx0
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let d : ℕ → ℤ := fun n ↦ Classical.choose (hstep n)
  have hd_eq : ∀ n, x (n + 1) = β * x n - (d n : ℝ) := fun n ↦ Classical.choose_spec (hstep n)
  let D : ℝ := (β + 1) * B
  have hd_le : ∀ n, |(d n : ℝ)| ≤ D := fun n ↦ by
    have hdeq : (d n : ℝ) = β * x n - x (n + 1) := by linarith [hd_eq n]
    rw [hdeq]
    calc |β * x n - x (n + 1)| ≤ |β * x n| + |x (n + 1)| := abs_sub _ _
      _ = β * |x n| + |x (n + 1)| := by rw [abs_mul, abs_of_pos hβ0]
      _ ≤ β * B + B := add_le_add (mul_le_mul_of_nonneg_left (hB n) hβ0.le) (hB (n + 1))
      _ = D := by ring
  let f : ℕ → ℤ[X] := fun n ↦ Nat.rec f₀ (fun k fk ↦ X * fk - C ((q : ℤ) * d k)) n
  have hf_real : ∀ n, aeval β (f n) = (q : ℝ) * x n := fun n ↦ by
    induction n with
    | zero => exact hf₀
    | succ n ih =>
      change aeval β (X * f n - C ((q : ℤ) * d n)) = (q : ℝ) * x (n + 1)
      rw [map_sub, map_mul, aeval_X, aeval_C, eq_intCast, Int.cast_mul, Int.cast_natCast, ih,
        hd_eq n]
      ring
  have hf_rec : ∀ (γ : ℂ) (n : ℕ),
      aeval γ (f (n + 1)) = γ * aeval γ (f n) - (((q : ℤ) * d n : ℤ) : ℂ) := fun γ n ↦ by
    change aeval γ (X * f n - C ((q : ℤ) * d n)) = _
    rw [map_sub, map_mul, aeval_X, aeval_C, eq_intCast]
  -- Step 2: Reduce `f n` modulo the minimal polynomial `P = minpoly ℤ β`.
  let P : ℤ[X] := minpoly ℤ β
  have hP_monic : P.Monic := minpoly.monic hβ.isIntegral
  have hP_aeval : aeval β P = 0 := minpoly.aeval ℤ β
  have hP_deg_pos : 0 < P.natDegree := minpoly.natDegree_pos hβ.isIntegral
  have hP_ne_one : P ≠ 1 := fun h ↦ by simp [h] at hP_deg_pos
  let r : ℕ := P.natDegree
  let R : ℕ → ℤ[X] := fun n ↦ f n %ₘ P
  have hR_deg : ∀ n, (R n).natDegree < r :=
    fun n ↦ Polynomial.natDegree_modByMonic_lt (f n) hP_monic hP_ne_one
  let c : ℕ → Fin r → ℤ := fun n i ↦ (R n).coeff i.val
  have hR_aeval_real : ∀ n, aeval β (R n) = (q : ℝ) * x n := fun n ↦ by
    have hdiv := Polynomial.modByMonic_add_div (f n) P
    have h := congrArg (aeval β) hdiv
    simp only [map_add, map_mul, hP_aeval, zero_mul, add_zero] at h
    exact h.trans (hf_real n)
  -- Step 3: Uniformly bound `f n` at all complex Galois conjugates of `β`.
  obtain ⟨roots, hroots_inj, hroots_mem⟩ := exists_distinct_roots_minpoly_int hβ
  have hroots_aeval : ∀ j, aeval (roots j) P = 0 := fun j ↦ by
    have hmem : roots j ∈ (P.map (algebraMap ℤ ℂ)).roots := hroots_mem j
    have hroot := (Polynomial.mem_roots (hP_monic.map _).ne_zero).mp hmem
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hroot
  have hR_aeval_root : ∀ j n, aeval (roots j) (R n) = aeval (roots j) (f n) := fun j n ↦ by
    have hdiv := Polynomial.modByMonic_add_div (f n) P
    have h := congrArg (aeval (roots j)) hdiv
    simp only [map_add, map_mul, hroots_aeval j, zero_mul, add_zero] at h
    exact h
  have hbound_root : ∀ j : Fin r, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖aeval (roots j) (f n)‖ ≤ M := fun j ↦ by
    by_cases hjb : roots j = (β : ℂ)
    · refine ⟨(q : ℝ) * B, mul_nonneg hq0.le hB0, fun n ↦ ?_⟩
      rw [hjb]
      have hcast : aeval (β : ℂ) (f n) = ((aeval β (f n) : ℝ) : ℂ) := by
        simpa using (Polynomial.aeval_algebraMap_apply ℂ β (f n))
      rw [hcast, hf_real n, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left (hB n) hq0.le
    · have hγ : ‖roots j‖ < 1 := hβ.norm_lt_one (hroots_mem j) hjb
      let M : ℝ := max ‖aeval (roots j) (f 0)‖ ((q : ℝ) * D / (1 - ‖roots j‖))
      refine ⟨M, (norm_nonneg _).trans (le_max_left _ _), fun n ↦ ?_⟩
      refine norm_bound_affine_contraction hγ
        (z := fun k ↦ aeval (roots j) (f k))
        (w := fun k ↦ (((q : ℤ) * d k : ℤ) : ℂ))
        (hf_rec (roots j)) (fun k ↦ ?_)
        (le_max_left _ _) (le_max_right _ _) n
      rw [Int.cast_mul, Int.cast_natCast, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left (hd_le k) hq0.le
  let M : Fin r → ℝ := fun j ↦ Classical.choose (hbound_root j)
  have hM0 : ∀ j, 0 ≤ M j := fun j ↦ (Classical.choose_spec (hbound_root j)).1
  have hM_le : ∀ j n, ‖aeval (roots j) (f n)‖ ≤ M j :=
    fun j n ↦ (Classical.choose_spec (hbound_root j)).2 n
  let K : ℝ := ∑ j : Fin r, M j
  have hK_le : ∀ j n, ‖aeval (roots j) (f n)‖ ≤ K := fun j n ↦
    (hM_le j n).trans (Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_univ j))
  -- Step 4: Invert the Vandermonde system to bound the integer coefficients `c n i`.
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde roots
  have hV_unit : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hroots_inj)
  have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV_unit
  let C_bound : ℝ := ∑ i : Fin r, ∑ j : Fin r, ‖V⁻¹ i j‖ * K
  let N_bound : ℤ := ⌈C_bound⌉
  have hc_bound : ∀ n i, c n i ∈ Finset.Icc (-N_bound) N_bound := fun n i ↦ by
    let v : Fin r → ℂ := fun k ↦ (c n k : ℂ)
    have hVv : ∀ j, V.mulVec v j = aeval (roots j) (f n) := fun j ↦ by
      rw [← hR_aeval_root j n, aeval_eq_sum_fin_of_natDegree_lt (hR_deg n)]
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, v, eq_intCast]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hinv_v : V⁻¹.mulVec (V.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hV_inv, Matrix.one_mulVec]
    have hnorm : |(c n i : ℝ)| ≤ C_bound := by
      have hci : (c n i : ℂ) = ∑ j : Fin r, V⁻¹ i j * aeval (roots j) (f n) := by
        have h := congrFun hinv_v i
        rw [Matrix.mulVec, dotProduct] at h
        simpa only [v, hVv] using h.symm
      have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ hM0 j
      calc |(c n i : ℝ)| = ‖(c n i : ℂ)‖ := by rw [Complex.norm_intCast]
        _ = ‖∑ j : Fin r, V⁻¹ i j * aeval (roots j) (f n)‖ := by rw [hci]
        _ ≤ ∑ j : Fin r, ‖V⁻¹ i j * aeval (roots j) (f n)‖ := norm_sum_le _ _
        _ = ∑ j : Fin r, ‖V⁻¹ i j‖ * ‖aeval (roots j) (f n)‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
        _ ≤ ∑ j : Fin r, ‖V⁻¹ i j‖ * K :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hK_le j n) (norm_nonneg _)
        _ ≤ C_bound := Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) hK0)
          (Finset.mem_univ i)
    have hle : |(c n i : ℝ)| ≤ (N_bound : ℝ) := hnorm.trans (Int.le_ceil C_bound)
    rw [abs_le] at hle
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  -- Step 5: Conclude finiteness of `Set.range x` as the image of a finite integer box.
  have hc_fin : (Set.range c).Finite := by
    let box : Finset (Fin r → ℤ) := Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-N_bound) N_bound
    refine box.finite_toSet.subset ?_
    rintro _ ⟨n, rfl⟩
    simp only [box, Finset.mem_coe, Fintype.mem_piFinset]
    exact hc_bound n
  let evalCoeff : (Fin r → ℤ) → ℝ := fun u ↦ (∑ i : Fin r, (u i : ℝ) * β ^ i.val) / (q : ℝ)
  refine (hc_fin.image evalCoeff).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨c n, ⟨n, rfl⟩, ?_⟩
  dsimp only [evalCoeff]
  have hsum : ∑ i : Fin r, (c n i : ℝ) * β ^ i.val = (q : ℝ) * x n := by
    rw [← hR_aeval_real n, aeval_eq_sum_fin_of_natDegree_lt (hR_deg n)]
    simp only [c, eq_intCast]
  rw [hsum, mul_div_cancel_left₀ _ hq0.ne']

/-- For a Pisot number $\beta$ and any $x \in \mathbb{Q}[\beta]$, the forward orbit of $x$ under
`betaMap β` is finite. -/
theorem finite_range_betaMap_iterate_of_isPisot {β x : ℝ} (hβ : TauCeti.IsPisot β)
    (hx : x ∈ Algebra.adjoin ℚ ({β} : Set ℝ)) :
    (Set.range fun n : ℕ ↦ (betaMap β)^[n] x).Finite := by
  refine finite_range_of_isPisot_bounded_affine hβ hx
    (B := max |x| 1) (fun n ↦ ?_) (fun n ↦ ?_)
  · cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply']
      have hm := betaMap_mem_Ico β ((betaMap β)^[n] x)
      exact (abs_le.mpr ⟨by linarith [hm.1], hm.2.le⟩).trans (le_max_right |x| 1)
  · refine ⟨⌊β * (betaMap β)^[n] x⌋, ?_⟩
    rw [Function.iterate_succ_apply', betaMap_apply, Int.fract]

/-- For a Pisot number $\beta$ and any $x \in \mathbb{Q}[\beta]$, the orbit of $x$ under
`betaMap β` is eventually periodic. -/
theorem eventually_periodic_betaMap_of_isPisot {β x : ℝ} (hβ : TauCeti.IsPisot β)
    (hx : x ∈ Algebra.adjoin ℚ ({β} : Set ℝ)) :
    ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, (betaMap β)^[n + p] x = (betaMap β)^[n] x := by
  have hfin := finite_range_betaMap_iterate_of_isPisot hβ hx
  have hnotinj : ¬ Function.Injective (fun n : ℕ ↦ (betaMap β)^[n] x) :=
    fun hinj ↦ Set.infinite_range_of_injective hinj hfin
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  suffices h : ∃ N p : ℕ, 0 < p ∧ (betaMap β)^[N + p] x = (betaMap β)^[N] x by
    obtain ⟨N, p, hp, hper⟩ := h
    refine ⟨N, p, hp, fun n hn ↦ ?_⟩
    have h1 : n + p = (n - N) + (N + p) := by omega
    have h2 : n = (n - N) + N := by omega
    rw [h1, Function.iterate_add_apply, hper, ← Function.iterate_add_apply, ← h2]
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact ⟨i, j - i, Nat.sub_pos_of_lt hlt, by rw [Nat.add_sub_of_le hlt.le, hij_eq.symm]⟩
  · exact ⟨j, i - j, Nat.sub_pos_of_lt hgt, by rw [Nat.add_sub_of_le hgt.le, hij_eq]⟩

/-- Every Pisot number is a Parry $\beta$-number (Bertrand's theorem). -/
theorem isBetaNumber_of_isPisot {β : ℝ} (hβ : TauCeti.IsPisot β) : IsBetaNumber β := by
  refine ⟨hβ.one_lt, ?_⟩
  have hβ0 : 0 < β := zero_lt_one.trans hβ.one_lt
  refine finite_range_of_isPisot_bounded_affine hβ
    (by rw [upperBetaOrbit_zero]; exact one_mem _)
    (B := 1) (fun n ↦ ?_) (fun n ↦ ?_)
  · have hm := upperBetaOrbit_mem_Ioc hβ0 n
    exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
  · refine ⟨((Nat.ceil (β * upperBetaOrbit β n) - 1 : ℕ) : ℤ), ?_⟩
    rw [upperBetaOrbit_succ, upperBetaMap_apply, Int.cast_natCast]

/-- Every Pisot number admits a finite pairwise disjoint half-open Markov refinement of
`betaBranch β` partitioning $[0, 1)$. -/
theorem exists_finite_markov_refinement_of_isPisot {β : ℝ} (hβ : TauCeti.IsPisot β) :
    ∃ (M : ℕ) (J : Fin M → Set ℝ), 1 ≤ M ∧ (∀ i : Fin M, ∃ a b : ℝ, a < b ∧ J i = Ico a b) ∧
      Pairwise (Function.onFun Disjoint J) ∧ (⋃ i : Fin M, J i) = Ico 0 1 ∧
      (∀ i : Fin M, ∃ k < Nat.ceil β, J i ⊆ betaBranch β k) ∧
      (∀ i : Fin M, ∃ S : Finset (Fin M), betaMap β '' J i = ⋃ j ∈ S, J j) :=
  exists_finite_markov_refinement_of_isBetaNumber (isBetaNumber_of_isPisot hβ)

end PaperLib.Dynamics
