/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.FiniteKantorovich

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Sym.Basic

/-!
# Fractional Marginals, Empirical Measures, and Integrality of Optimal Transport

Building on `OptimalTransport.FiniteProbMeasure` and its $1$-Wasserstein duality and coupling
calculus from `PaperLib.MeasureTheory.OptimalTransport.FiniteKantorovich`, this module develops the
following results unconditionally under standard Lean axioms:

1. **$K$-fractional probability measures (`IsFractional`, `IsFractional.natMul`)**: finitely
   supported probability measures whose point masses are integer multiples of $1 / K$, together with
   their canonical finitely supported integer multiplicity counts summing to $K$.
2. **Empirical measures and permutation couplings (`empiricalOfFn`, `empiricalCouplingOfPerm`)**:
   empirical measures of $K$-tuples, exact characterization of $K$-fractional measures via
   `Sym.ofFn_surjective`, and permutation-induced empirical couplings.
3. **Birkhoff--von Neumann matching reduction and fractional optimal couplings**: reduction of
   empirical optimal transport to minimum-weight symmetric-group matching
   (`exists_perm_cost_le_of_mem_couplings`, `exists_optimal_perm_empiricalOfFn`) and existence of
   $K$-fractional optimal couplings (`exists_optimal_fractional_coupling`).
4. **Sharpness witnesses on $\mathbb{N}$**: non-integrality of interior optimal couplings
   (`exists_optimal_nonfractional_coupling_four`) and necessity of a common fractional denominator
   (`exists_mismatched_fractional_marginals_no_coupling`).

## Main definitions

- `OptimalTransport.FiniteProbMeasure.IsFractional`: predicate for a finitely supported probability
  measure whose point masses are integer multiples of `1 / K`.
- `OptimalTransport.FiniteProbMeasure.IsFractional.natMul`: finitely supported `ℕ`-valued
  multiplicity function `x ↦ K * μ(x)` associated with a `K`-fractional probability measure.
- `OptimalTransport.FiniteProbMeasure.empiricalOfFn`: empirical probability measure of a `K`-tuple
  `u : Fin K → X`.
- `OptimalTransport.FiniteProbMeasure.empiricalCouplingOfPerm`: permutation-induced empirical
  coupling of two `K`-tuples.

## Main results

- `OptimalTransport.FiniteProbMeasure.exists_fn_of_isFractional`,
  `OptimalTransport.FiniteProbMeasure.isFractional_iff_exists_empiricalOfFn`: exact
  characterization of `K`-fractional probability measures as `K`-tuple empirical measures.
- `OptimalTransport.FiniteProbMeasure.empiricalCouplingOfPerm_mem_couplings`,
  `OptimalTransport.FiniteProbMeasure.isFractional_empiricalCouplingOfPerm`,
  `OptimalTransport.FiniteProbMeasure.integral_empiricalCouplingOfPerm`: marginal, fractionality,
  and expectation calculus for permutation couplings.
- `OptimalTransport.FiniteProbMeasure.exists_perm_cost_le_of_mem_couplings`,
  `OptimalTransport.FiniteProbMeasure.exists_optimal_perm_empiricalOfFn`,
  `OptimalTransport.FiniteProbMeasure.exists_optimal_fractional_coupling`: Birkhoff--von Neumann
  optimal matching reduction and existence of `K`-fractional optimal couplings.
- `OptimalTransport.FiniteProbMeasure.exists_optimal_nonfractional_coupling_four`,
  `OptimalTransport.FiniteProbMeasure.exists_mismatched_fractional_marginals_no_coupling`:
  sharpness witnesses for interior optimal couplings and mismatched fractional denominators.

## References

* [G. Peyré and M. Cuturi, *Computational Optimal Transport*][peyre_cuturi_2019] (2019),
  Foundations and Trends in Machine Learning 11 (5–6), 355–607, DOI 10.1561/9781680835519,
  ISBN 978-1-68083-550-2.
* [F. Santambrogio, *Optimal Transport for Applied Mathematicians*][santambrogio_2015] (2015),
  Progress in Nonlinear Differential Equations and Their Applications 87, Birkhäuser,
  DOI 10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.
* [C. Villani, *Topics in Optimal Transportation*][villani_2003] (2003), Graduate Studies in
  Mathematics 58, American Mathematical Society, DOI 10.1090/gsm/058, ISBN 0-8218-3312-X.
* Bart Jacobs, *Drawing with Distance*, arXiv:2405.18182 (2025) (source licensed under CC BY 4.0).

## Tags

optimal transport, fractional marginals, empirical measure, Birkhoff-von Neumann
-/

public section

open scoped BigOperators Matrix

namespace OptimalTransport

namespace FiniteProbMeasure

/-! ### 1. Fractional Marginals and Integer Multiplicities -/

section FractionalMarginals

variable {X Y : Type*}

/-- A finitely supported probability measure `μ` on `X` is `K`-fractional (`K : ℕ`) if `0 < K` and
every point mass `μ.toFun x` is a nonnegative integer multiple of `1 / K`. -/
@[expose] def IsFractional (K : ℕ) (μ : FiniteProbMeasure X) : Prop :=
  0 < K ∧ ∀ x : X, ∃ m : ℕ, μ.toFun x = (m : ℝ) / K

/-- Definitional unfolding of `FiniteProbMeasure.IsFractional`. -/
lemma isFractional_def (K : ℕ) (μ : FiniteProbMeasure X) :
    IsFractional K μ = (0 < K ∧ ∀ x : X, ∃ m : ℕ, μ.toFun x = (m : ℝ) / K) := by
  rfl

/-- Characterization of `FiniteProbMeasure.IsFractional K μ`. -/
@[simp, grind =]
lemma isFractional_iff (K : ℕ) (μ : FiniteProbMeasure X) :
    μ.IsFractional K ↔ 0 < K ∧ ∀ x : X, ∃ m : ℕ, μ.toFun x = (m : ℝ) / K := by
  rfl

/-- Every `K`-fractional probability measure has strictly positive denominator `0 < K`. -/
theorem IsFractional.pos {K : ℕ} {μ : FiniteProbMeasure X} (h : μ.IsFractional K) : 0 < K :=
  h.1

/-- The finitely supported `ℕ`-valued multiplicity function `x ↦ K * μ(x)` associated with a
`K`-fractional probability measure `μ`. -/
noncomputable def IsFractional.natMul {K : ℕ} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) : X →₀ ℕ :=
  Finsupp.onFinset μ.support (fun x ↦ (h.2 x).choose) fun x hx ↦
    (μ.mem_support_iff x).2 <| by
      rw [(h.2 x).choose_spec]
      exact div_ne_zero (Nat.cast_ne_zero.2 hx) (Nat.cast_ne_zero.2 h.pos.ne')

/-- Every point mass `μ.toFun x` equals `(h.natMul x : ℝ) / K`. -/
theorem IsFractional.apply_eq_natMul_div {K : ℕ} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) (x : X) :
    μ.toFun x = (h.natMul x : ℝ) / K := by
  rw [IsFractional.natMul, Finsupp.onFinset_apply]
  exact (h.2 x).choose_spec

/-- Real-cast evaluation of `IsFractional.natMul` as `(K : ℝ) * μ.toFun x`. -/
@[simp, grind =]
theorem IsFractional.natMul_apply {K : ℕ} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) (x : X) :
    (h.natMul x : ℝ) = (K : ℝ) * μ.toFun x := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  rw [h.apply_eq_natMul_div x, mul_div_cancel₀ _ hK]

/-- The support of `h.natMul` coincides with `μ.support`. -/
theorem IsFractional.support_natMul {K : ℕ} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) :
    h.natMul.support = μ.support := by
  ext x
  rw [Finsupp.mem_support_iff, μ.mem_support_iff, h.apply_eq_natMul_div x,
    div_ne_zero_iff, Nat.cast_ne_zero]
  exact ⟨fun hx ↦ ⟨hx, Nat.cast_ne_zero.2 h.pos.ne'⟩, fun hx ↦ hx.1⟩

/-- The integer multiplicities `h.natMul` sum to `K`. -/
theorem IsFractional.sum_natMul_eq {K : ℕ} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) :
    h.natMul.sum (fun _ n ↦ n) = K := by
  apply Nat.cast_injective (R := ℝ)
  rw [Finsupp.sum, Nat.cast_sum, h.support_natMul]
  simp_rw [h.natMul_apply, ← Finset.mul_sum, μ.sum_support_eq_one, mul_one]

/-- Uniqueness of the finitely supported integer multiplicity representation `h.natMul`. -/
theorem IsFractional.natMul_unique {K : ℕ} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) {M : X →₀ ℕ} (hM : ∀ x, μ.toFun x = (M x : ℝ) / K) :
    M = h.natMul := by
  ext x
  apply Nat.cast_injective (R := ℝ)
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  rw [h.natMul_apply, hM x, mul_div_cancel₀ _ hK]

/-- Every Dirac point mass `dirac x` is `K`-fractional for every `0 < K`. -/
theorem isFractional_dirac {K : ℕ} (hK : 0 < K) (x : X) : (dirac x).IsFractional K := by
  classical
  refine isFractional_iff _ _ |>.2 ⟨hK, fun y ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx
    exact ⟨K, by rw [dirac_apply_same, div_self (Nat.cast_ne_zero.2 hK.ne')]⟩
  · exact ⟨0, by rw [dirac_apply_of_ne (Ne.symm hyx), Nat.cast_zero, zero_div]⟩

/-- Pushforward along any map `f : X → Y` preserves `K`-fractionality. -/
theorem IsFractional.map {K : ℕ} {μ : FiniteProbMeasure X} (h : μ.IsFractional K) (f : X → Y) :
    (μ.map f).IsFractional K := by
  classical
  refine (isFractional_iff _ _).2 ⟨h.pos, fun y ↦ ⟨∑ x ∈ μ.support with f x = y, h.natMul x, ?_⟩⟩
  rw [map_apply, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ h.apply_eq_natMul_div x

/-- Every `K`-fractional measure is `L`-fractional for any positive multiple `L` of `K`. -/
theorem IsFractional.of_dvd {K L : ℕ} {μ : FiniteProbMeasure X} (h : μ.IsFractional K)
    (hdvd : K ∣ L) (hL : 0 < L) :
    μ.IsFractional L := by
  rcases hdvd with ⟨d, rfl⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_left hL
  refine (isFractional_iff _ _).2 ⟨hL, fun x ↦ ⟨d * h.natMul x, ?_⟩⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [h.apply_eq_natMul_div x, Nat.cast_mul, Nat.cast_mul, mul_comm (K : ℝ) (d : ℝ),
    mul_div_mul_left _ _ hdR]

end FractionalMarginals

/-! ### 2. Empirical Measures and Symmetric-Group Characterization -/

section EmpiricalDistributions

/-- The empirical probability measure `(1 / K) ∑_{i < K} δ_{u i}` of a `K`-tuple `u : Fin K → X`. -/
@[expose] noncomputable def empiricalOfFn {K : ℕ} [NeZero K] {X : Type*} (u : Fin K → X) :
    FiniteProbMeasure X :=
  (uniformOfFinset (Finset.univ : Finset (Fin K)) Finset.univ_nonempty).map u

/-- Definitional unfolding of `FiniteProbMeasure.empiricalOfFn`. -/
lemma empiricalOfFn_def {K : ℕ} [NeZero K] {X : Type*} (u : Fin K → X) :
    empiricalOfFn u =
      (uniformOfFinset (Finset.univ : Finset (Fin K)) Finset.univ_nonempty).map u := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.empiricalOfFn u` at `x : X`. -/
@[simp, grind =]
lemma empiricalOfFn_apply {K : ℕ} [NeZero K] {X : Type*} [DecidableEq X]
    (u : Fin K → X) (x : X) :
    (empiricalOfFn u).toFun x =
      ((Finset.univ.filter fun i : Fin K ↦ u i = x).card : ℝ) / K := by
  rw [empiricalOfFn_def, map_apply, support_uniformOfFinset]
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ u i = x),
        (uniformOfFinset (Finset.univ : Finset (Fin K)) Finset.univ_nonempty).toFun i) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin K ↦ u i = x), (K : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [uniformOfFinset_apply_of_mem Finset.univ_nonempty (Finset.mem_univ i)]
      simp only [Finset.card_univ, Fintype.card_fin]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Pushforward of `empiricalOfFn u` along `f` equals `empiricalOfFn (f ∘ u)`. -/
theorem map_empiricalOfFn {K : ℕ} [NeZero K] {X Y : Type*} (u : Fin K → X) (f : X → Y) :
    (empiricalOfFn u).map f = empiricalOfFn (f ∘ u) := by
  rw [empiricalOfFn_def, empiricalOfFn_def, map_comp]

/-- Reindexing a `K`-tuple by a permutation of `Fin K` preserves `empiricalOfFn`. -/
theorem empiricalOfFn_comp_perm {K : ℕ} [NeZero K] {X : Type*}
    (u : Fin K → X) (σ : Equiv.Perm (Fin K)) :
    empiricalOfFn (u ∘ σ) = empiricalOfFn u := by
  classical
  ext x
  rw [empiricalOfFn_apply, empiricalOfFn_apply]
  congr 2
  exact Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        (Finset.mem_filter.1 hj).2⟩, σ.apply_symm_apply j⟩)

/-- Integration against `empiricalOfFn u` is the sample average over `Fin K`. -/
theorem integral_empiricalOfFn {K : ℕ} [NeZero K] {X : Type*} (u : Fin K → X) (f : X → ℝ) :
    (empiricalOfFn u).integral f = (∑ i : Fin K, f (u i)) / K := by
  rw [empiricalOfFn_def, integral_map, integral_uniformOfFinset,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Every empirical measure `empiricalOfFn u` of a `K`-tuple is `K`-fractional. -/
theorem isFractional_empiricalOfFn {K : ℕ} [NeZero K] {X : Type*} (u : Fin K → X) :
    (empiricalOfFn u).IsFractional K := by
  classical
  exact (isFractional_iff _ _).2 ⟨Nat.pos_of_ne_zero (NeZero.ne K), fun x ↦
    ⟨(Finset.univ.filter fun i : Fin K ↦ u i = x).card, empiricalOfFn_apply u x⟩⟩

/-- Every `K`-fractional measure arises as `empiricalOfFn u` for some `K`-tuple `u : Fin K → X`. -/
theorem exists_fn_of_isFractional {K : ℕ} {X : Type*} {μ : FiniteProbMeasure X}
    (h : μ.IsFractional K) :
    ∃ u : Fin K → X, @empiricalOfFn K ⟨Nat.ne_of_gt h.pos⟩ X u = μ := by
  classical
  let inst : NeZero K := ⟨Nat.ne_of_gt h.pos⟩
  let s : Sym X K := ⟨h.natMul.toMultiset, by
    rw [Finsupp.card_toMultiset]
    exact h.sum_natMul_eq⟩
  obtain ⟨u, hu⟩ := Sym.ofFn_surjective s
  refine ⟨u, ?_⟩
  ext x
  rw [@empiricalOfFn_apply K inst X _ u x, h.apply_eq_natMul_div x]
  have hcount : (Finset.univ.filter fun i : Fin K ↦ u i = x).card = h.natMul x := by
    rw [← Sym.count_coe_ofFn u x, hu]
    exact Finsupp.count_toMultiset h.natMul x
  rw [hcount]

/-- For `K ≠ 0`, a measure `μ` is `K`-fractional if and only if `μ = empiricalOfFn u` for some
`u : Fin K → X`. -/
theorem isFractional_iff_exists_empiricalOfFn {K : ℕ} [NeZero K] {X : Type*}
    (μ : FiniteProbMeasure X) :
    μ.IsFractional K ↔ ∃ u : Fin K → X, empiricalOfFn u = μ :=
  ⟨fun h ↦ exists_fn_of_isFractional h, fun ⟨u, hu⟩ ↦ hu ▸ isFractional_empiricalOfFn u⟩

end EmpiricalDistributions

/-! ### 3. Birkhoff--von Neumann Matching and Fractional Optimal Couplings -/

section BirkhoffOptimalMatching

/-- The empirical coupling `(1 / K) ∑_{i < K} δ_{(u i, v (σ i))}` of two `K`-tuples
`u : Fin K → X` and `v : Fin K → Y` induced by a permutation `σ : Equiv.Perm (Fin K)`. -/
@[expose] noncomputable def empiricalCouplingOfPerm {K : ℕ} [NeZero K] {X Y : Type*}
    (u : Fin K → X) (v : Fin K → Y) (σ : Equiv.Perm (Fin K)) : FiniteProbMeasure (X × Y) :=
  empiricalOfFn fun i ↦ (u i, v (σ i))

/-- Definitional unfolding of `FiniteProbMeasure.empiricalCouplingOfPerm`. -/
lemma empiricalCouplingOfPerm_def {K : ℕ} [NeZero K] {X Y : Type*}
    (u : Fin K → X) (v : Fin K → Y) (σ : Equiv.Perm (Fin K)) :
    empiricalCouplingOfPerm u v σ = empiricalOfFn fun i ↦ (u i, v (σ i)) := by
  rfl

/-- Pointwise evaluation of `FiniteProbMeasure.empiricalCouplingOfPerm u v σ` at `p : X × Y`. -/
@[simp, grind =]
lemma empiricalCouplingOfPerm_apply {K : ℕ} [NeZero K] {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (u : Fin K → X) (v : Fin K → Y) (σ : Equiv.Perm (Fin K)) (p : X × Y) :
    (empiricalCouplingOfPerm u v σ).toFun p =
      ((Finset.univ.filter fun i : Fin K ↦ (u i, v (σ i)) = p).card : ℝ) / K := by
  rw [empiricalCouplingOfPerm_def]
  exact empiricalOfFn_apply _ p

/-- For every permutation `σ : Equiv.Perm (Fin K)`, `empiricalCouplingOfPerm u v σ` belongs to
`(empiricalOfFn u).couplings (empiricalOfFn v)`. -/
theorem empiricalCouplingOfPerm_mem_couplings {K : ℕ} [NeZero K] {X Y : Type*}
    (u : Fin K → X) (v : Fin K → Y) (σ : Equiv.Perm (Fin K)) :
    empiricalCouplingOfPerm u v σ ∈ (empiricalOfFn u).couplings (empiricalOfFn v) := by
  rw [mem_couplings_iff, empiricalCouplingOfPerm_def, map_empiricalOfFn, map_empiricalOfFn]
  exact ⟨rfl, empiricalOfFn_comp_perm v σ⟩

/-- Every permutation coupling `empiricalCouplingOfPerm u v σ` is `K`-fractional. -/
theorem isFractional_empiricalCouplingOfPerm {K : ℕ} [NeZero K] {X Y : Type*}
    (u : Fin K → X) (v : Fin K → Y) (σ : Equiv.Perm (Fin K)) :
    (empiricalCouplingOfPerm u v σ).IsFractional K := by
  rw [empiricalCouplingOfPerm_def]
  exact isFractional_empiricalOfFn _

/-- Integration against `empiricalCouplingOfPerm u v σ`. -/
theorem integral_empiricalCouplingOfPerm {K : ℕ} [NeZero K] {X Y : Type*}
    (u : Fin K → X) (v : Fin K → Y) (σ : Equiv.Perm (Fin K)) (f : X × Y → ℝ) :
    (empiricalCouplingOfPerm u v σ).integral f = (∑ i : Fin K, f (u i, v (σ i))) / K := by
  rw [empiricalCouplingOfPerm_def]
  exact integral_empiricalOfFn _ f

private lemma sum_div_fiber_card {K : ℕ} {Z : Type*} [DecidableEq Z]
    (w : Fin K → Z) (f : Z → ℝ) :
    ∑ i : Fin K, f (w i) / ((Finset.univ.filter fun i' : Fin K ↦ w i' = w i).card : ℝ) =
      ∑ z ∈ Finset.univ.image w, f z := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem w hi)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.1 hz
  let fib := Finset.univ.filter fun i' : Fin K ↦ w i' = w i₀
  have hmem : i₀ ∈ fib := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hcard : (fib.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i₀, hmem⟩)
  have hcongr : (∑ i ∈ fib, f (w i) / ((Finset.univ.filter fun i' : Fin K ↦
        w i' = w i).card : ℝ)) = ∑ _i ∈ fib, f (w i₀) / (fib.card : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hiw : w i = w i₀ := (Finset.mem_filter.1 hi).2
      simp only [hiw, fib]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]

private lemma support_empiricalOfFn_subset_image {K : ℕ} [NeZero K] {Z : Type*} [DecidableEq Z]
    (w : Fin K → Z) :
    (empiricalOfFn w).support ⊆ Finset.univ.image w := by
  intro z hz
  rw [mem_support_iff, empiricalOfFn_apply] at hz
  have hne : (Finset.univ.filter fun i : Fin K ↦ w i = z).Nonempty := by
    rw [← Finset.card_ne_zero]
    intro h0
    rw [h0, Nat.cast_zero, zero_div] at hz
    exact hz rfl
  obtain ⟨i, hi⟩ := hne
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, (Finset.mem_filter.1 hi).2⟩

private lemma sum_coupling_snd_of_support_subset {X Y : Type*}
    {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y} {π : FiniteProbMeasure (X × Y)}
    (hπ : π ∈ μ.couplings ν) {B : Finset Y} (hB : ν.support ⊆ B) (x : X) :
    ∑ y ∈ B, π.toFun (x, y) = μ.toFun x := by
  classical
  rcases mem_couplings_iff.1 hπ with ⟨hπ₁, -⟩
  let S : Finset X := insert x μ.support
  have hsub : π.support ⊆ S ×ˢ B :=
    (support_subset_prod_of_mem_couplings hπ).trans
      (Finset.product_subset_product (Finset.subset_insert x μ.support) hB)
  rw [← hπ₁, map_apply, Finset.sum_filter,
    Finset.sum_subset hsub (fun p _ hp ↦ by
      simp only [ite_eq_right_iff]
      intro _
      exact (π.notMem_support_iff p).1 hp),
    Finset.sum_product]
  have hinner : ∀ a ∈ S, (∑ b ∈ B, if a = x then π.toFun (a, b) else 0) =
      if a = x then ∑ b ∈ B, π.toFun (x, b) else 0 := fun a _ ↦ by
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte]
    · simp only [hax, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S x]
  simp only [S, Finset.mem_insert_self, ↓reduceIte]

private lemma sum_coupling_fst_of_support_subset {X Y : Type*}
    {μ : FiniteProbMeasure X} {ν : FiniteProbMeasure Y} {π : FiniteProbMeasure (X × Y)}
    (hπ : π ∈ μ.couplings ν) {A : Finset X} (hA : μ.support ⊆ A) (y : Y) :
    ∑ x ∈ A, π.toFun (x, y) = ν.toFun y := by
  classical
  rcases mem_couplings_iff.1 hπ with ⟨-, hπ₂⟩
  let T : Finset Y := insert y ν.support
  have hsub : π.support ⊆ A ×ˢ T :=
    (support_subset_prod_of_mem_couplings hπ).trans
      (Finset.product_subset_product hA (Finset.subset_insert y ν.support))
  rw [← hπ₂, map_apply, Finset.sum_filter,
    Finset.sum_subset hsub (fun p _ hp ↦ by
      simp only [ite_eq_right_iff]
      intro _
      exact (π.notMem_support_iff p).1 hp),
    Finset.sum_product, Finset.sum_comm]
  have hinner : ∀ b ∈ T, (∑ a ∈ A, if b = y then π.toFun (a, b) else 0) =
      if b = y then ∑ a ∈ A, π.toFun (a, y) else 0 := fun b _ ↦ by
    by_cases hby : b = y
    · subst hby
      simp only [↓reduceIte]
    · simp only [hby, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' T y]
  simp only [T, Finset.mem_insert_self, ↓reduceIte]

private noncomputable def couplingBirkhoffMatrix {K : ℕ} {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (u : Fin K → X) (v : Fin K → Y) (π : FiniteProbMeasure (X × Y)) :
    Matrix (Fin K) (Fin K) ℝ :=
  fun i j ↦
    (K : ℝ) * π.toFun (u i, v j) /
      (((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ) *
        ((Finset.univ.filter fun j' : Fin K ↦ v j' = v j).card : ℝ))

private lemma fiber_card_ne_zero {K : ℕ} {Z : Type*} [DecidableEq Z] (w : Fin K → Z) (i : Fin K) :
    ((Finset.univ.filter fun i' : Fin K ↦ w i' = w i).card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩⟩)

private lemma couplingBirkhoffMatrix_mem_doublyStochastic {K : ℕ} [NeZero K] {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (u : Fin K → X) (v : Fin K → Y) {π : FiniteProbMeasure (X × Y)}
    (hπ : π ∈ (empiricalOfFn u).couplings (empiricalOfFn v)) :
    couplingBirkhoffMatrix u v π ∈ doublyStochastic ℝ (Fin K) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hAu : (empiricalOfFn u).support ⊆ Finset.univ.image u := support_empiricalOfFn_subset_image u
  have hBv : (empiricalOfFn v).support ⊆ Finset.univ.image v := support_empiricalOfFn_subset_image v
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ div_nonneg (mul_nonneg hKpos.le (π.nonneg _)) (by positivity),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hrow : ∑ j : Fin K, couplingBirkhoffMatrix u v π i j =
        ∑ y ∈ Finset.univ.image v,
          (K : ℝ) * π.toFun (u i, y) /
            ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ) := by
      simp_rw [couplingBirkhoffMatrix, ← div_div]
      exact sum_div_fiber_card v fun y ↦
        (K : ℝ) * π.toFun (u i, y) /
          ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ)
    rw [hrow]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_coupling_snd_of_support_subset hπ hBv (u i), empiricalOfFn_apply,
      mul_div_cancel₀ _ hKpos.ne', mul_inv_cancel₀ (fiber_card_ne_zero u i)]
  · have hcol : ∑ i : Fin K, couplingBirkhoffMatrix u v π i j =
        ∑ x ∈ Finset.univ.image u,
          (K : ℝ) * π.toFun (x, v j) /
            ((Finset.univ.filter fun j' : Fin K ↦ v j' = v j).card : ℝ) := by
      have hrew : ∀ i : Fin K, couplingBirkhoffMatrix u v π i j =
          ((K : ℝ) * π.toFun (u i, v j) /
            ((Finset.univ.filter fun j' : Fin K ↦ v j' = v j).card : ℝ)) /
            ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ) := fun i ↦ by
        dsimp only [couplingBirkhoffMatrix]
        rw [mul_comm ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ), ← div_div]
      simp_rw [hrew]
      exact sum_div_fiber_card u fun x ↦
        (K : ℝ) * π.toFun (x, v j) /
          ((Finset.univ.filter fun j' : Fin K ↦ v j' = v j).card : ℝ)
    rw [hcol]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_coupling_fst_of_support_subset hπ hAu (v j), empiricalOfFn_apply,
      mul_div_cancel₀ _ hKpos.ne', mul_inv_cancel₀ (fiber_card_ne_zero v j)]

private lemma couplingBirkhoffMatrix_cost_eq {K : ℕ} [NeZero K] {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (u : Fin K → X) (v : Fin K → Y) (c : X × Y → ℝ) {π : FiniteProbMeasure (X × Y)}
    (hπ : π ∈ (empiricalOfFn u).couplings (empiricalOfFn v)) :
    (∑ i : Fin K, ∑ j : Fin K, couplingBirkhoffMatrix u v π i j * c (u i, v j)) =
      (K : ℝ) * π.integral c := by
  have hinner : ∀ i : Fin K,
      ∑ j : Fin K, couplingBirkhoffMatrix u v π i j * c (u i, v j) =
        ∑ y ∈ Finset.univ.image v, (K : ℝ) * π.toFun (u i, y) * c (u i, y) /
          ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ) := fun i ↦ by
    have hrew : ∀ j : Fin K, couplingBirkhoffMatrix u v π i j * c (u i, v j) =
        ((K : ℝ) * π.toFun (u i, v j) * c (u i, v j) /
          ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ)) /
          ((Finset.univ.filter fun j' : Fin K ↦ v j' = v j).card : ℝ) := fun j ↦ by
      dsimp only [couplingBirkhoffMatrix]
      ring
    simp_rw [hrew]
    exact sum_div_fiber_card v fun y ↦
      (K : ℝ) * π.toFun (u i, y) * c (u i, y) /
        ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have houter : ∀ y ∈ Finset.univ.image v,
      (∑ i : Fin K, (K : ℝ) * π.toFun (u i, y) * c (u i, y) /
        ((Finset.univ.filter fun i' : Fin K ↦ u i' = u i).card : ℝ)) =
        ∑ x ∈ Finset.univ.image u, (K : ℝ) * π.toFun (x, y) * c (x, y) := fun y _ ↦
    sum_div_fiber_card u fun x ↦ (K : ℝ) * π.toFun (x, y) * c (x, y)
  rw [Finset.sum_congr rfl houter, Finset.sum_comm, ← Finset.sum_product']
  have hsub : π.support ⊆ Finset.univ.image u ×ˢ Finset.univ.image v :=
    (support_subset_prod_of_mem_couplings hπ).trans
      (Finset.product_subset_product
        (support_empiricalOfFn_subset_image u) (support_empiricalOfFn_subset_image v))
  rw [π.integral_eq_sum_of_support_subset hsub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- For any coupling `π` of two `K`-tuple empirical measures and any cost function
`c : X × Y → ℝ`, Birkhoff's theorem yields a permutation `σ : Equiv.Perm (Fin K)` whose matching
cost is at most `π.integral c`. -/
theorem exists_perm_cost_le_of_mem_couplings {K : ℕ} [NeZero K] {X Y : Type*}
    (u : Fin K → X) (v : Fin K → Y) (c : X × Y → ℝ)
    {π : FiniteProbMeasure (X × Y)} (hπ : π ∈ (empiricalOfFn u).couplings (empiricalOfFn v)) :
    ∃ σ : Equiv.Perm (Fin K), (∑ i : Fin K, c (u i, v (σ i))) / K ≤ π.integral c := by
  classical
  -- Step 1: Normalize the coupling into a doubly stochastic `K × K` matrix.
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  let M : Matrix (Fin K) (Fin K) ℝ := couplingBirkhoffMatrix u v π
  have hM : M ∈ doublyStochastic ℝ (Fin K) :=
    couplingBirkhoffMatrix_mem_doublyStochastic u v hπ
  -- Step 2: Express expected coupling cost as a linear functional evaluated on `M`.
  let L : Matrix (Fin K) (Fin K) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ ∑ i : Fin K, ∑ j : Fin K, A i j * c (u i, v j)
      map_add' := fun A B ↦ by simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  have hLM : L M = (K : ℝ) * π.integral c := couplingBirkhoffMatrix_cost_eq u v c hπ
  -- Step 3: Apply Birkhoff's theorem and concavity of `L` to extract a permutation matrix.
  rw [← SetLike.mem_coe, doublyStochastic_eq_convexHull_permMatrix] at hM
  obtain ⟨_, ⟨σ, rfl⟩, hσ⟩ :=
    (L.concaveOn convex_univ).exists_le_of_mem_convexHull (fun _ _ ↦ Set.mem_univ _) hM
  have hperm : L (σ.permMatrix ℝ) = ∑ i : Fin K, c (u i, v (σ i)) := by
    change ∑ i : Fin K, ∑ j : Fin K, σ.permMatrix ℝ i j * c (u i, v j) = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  refine ⟨σ, (div_le_iff₀ hKpos).2 ?_⟩
  linarith

/-- **Birkhoff--von Neumann optimal matching**: the $1$-Wasserstein distance between two `K`-tuple
empirical measures `empiricalOfFn u` and `empiricalOfFn v` is attained by a permutation
`σ : Equiv.Perm (Fin K)`. -/
theorem exists_optimal_perm_empiricalOfFn {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    (u v : Fin K → X) :
    ∃ σ : Equiv.Perm (Fin K),
      dist (empiricalOfFn u) (empiricalOfFn v) = (∑ i : Fin K, dist (u i) (v (σ i))) / K := by
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_coupling (empiricalOfFn u) (empiricalOfFn v)
  obtain ⟨σ, hle⟩ :=
    exists_perm_cost_le_of_mem_couplings u v (fun p ↦ dist p.1 p.2) hπ
  refine ⟨σ, le_antisymm ?_ (hle.trans_eq hopt)⟩
  rw [← integral_empiricalCouplingOfPerm u v σ (fun p ↦ dist p.1 p.2)]
  exact dist_le_of_mem_couplings (empiricalCouplingOfPerm_mem_couplings u v σ)

/-- **Integrality of optimal transport for fractional marginals**: if `μ, ν : FiniteProbMeasure X`
are `K`-fractional on a metric space `X`, there exists a `K`-fractional coupling
`π ∈ μ.couplings ν` attaining `π.integral (fun p ↦ dist p.1 p.2) = dist μ ν`. -/
theorem exists_optimal_fractional_coupling {K : ℕ} {X : Type*} [MetricSpace X]
    {μ ν : FiniteProbMeasure X} (hμ : μ.IsFractional K) (hν : ν.IsFractional K) :
    ∃ π ∈ μ.couplings ν, π.IsFractional K ∧
      π.integral (fun p ↦ dist p.1 p.2) = dist μ ν := by
  let _ : NeZero K := ⟨Nat.ne_of_gt hμ.pos⟩
  obtain ⟨u, hu⟩ := exists_fn_of_isFractional hμ
  obtain ⟨v, hv⟩ := exists_fn_of_isFractional hν
  rw [← hu, ← hv]
  obtain ⟨σ, hσ⟩ := exists_optimal_perm_empiricalOfFn u v
  refine ⟨empiricalCouplingOfPerm u v σ, empiricalCouplingOfPerm_mem_couplings u v σ,
    isFractional_empiricalCouplingOfPerm u v σ, ?_⟩
  rw [integral_empiricalCouplingOfPerm, hσ]

end BirkhoffOptimalMatching

/-! ### 4. Sharpness Witnesses -/

section SharpnessWitnesses

private lemma lipschitzWith_one_natCast : LipschitzWith 1 (fun n : ℕ ↦ (n : ℝ)) :=
  LipschitzWith.mk_one fun a b ↦ by simp only [Real.dist_eq, Nat.dist_eq, le_refl]

private lemma not_isFractional_of_val {K : ℕ} {X : Type*} {μ : FiniteProbMeasure X}
    {x : X} {a b : ℕ} (hb : b ≠ 0) (hval : μ.toFun x = (a : ℝ) / b) (hnd : ¬ b ∣ K * a) :
    ¬ μ.IsFractional K := by
  intro hK
  obtain ⟨m, hm⟩ := hK.2 x
  rw [hval] at hm
  have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.pos.ne'
  have hbpos : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hmul : ((K * a : ℕ) : ℝ) = ((b * m : ℕ) : ℝ) := by
    push_cast
    have h1 := congr_arg (fun r ↦ (K : ℝ) * (b : ℝ) * r) hm
    rw [mul_assoc (K : ℝ) (b : ℝ), mul_div_cancel₀ _ hbpos,
      mul_comm (K : ℝ) (b : ℝ), mul_assoc (b : ℝ) (K : ℝ), mul_div_cancel₀ _ hKpos] at h1
    exact h1
  have hnat : K * a = b * m := Nat.cast_injective hmul
  exact hnd ⟨m, hnat⟩

/-- **Non-integrality of interior optimal couplings (`K = 4` sharpness on `ℕ`)**: there exist
`4`-fractional measures `μ, ν : FiniteProbMeasure ℕ` (`μ = (3/4) δ_1 + (1/4) δ_2` and
`ν = (1/2) δ_1 + (1/4) δ_2 + (1/4) δ_3`) with `dist μ ν = 1 / 2` and an optimal coupling
`σ ∈ μ.couplings ν` that is `8`-fractional yet not `4`-fractional, showing that
`exists_optimal_fractional_coupling` cannot be strengthened from `∃` to `∀` optimal couplings. -/
theorem exists_optimal_nonfractional_coupling_four :
    ∃ (μ ν : FiniteProbMeasure ℕ) (σ : FiniteProbMeasure (ℕ × ℕ)),
      μ.IsFractional 4 ∧ ν.IsFractional 4 ∧ σ ∈ μ.couplings ν ∧
        dist μ ν = 1 / 2 ∧ σ.integral (fun p ↦ dist p.1 p.2) = dist μ ν ∧
        σ.IsFractional 8 ∧ ¬ σ.IsFractional 4 := by
  let u : Fin 4 → ℕ := ![1, 1, 1, 2]
  let v : Fin 4 → ℕ := ![1, 1, 2, 3]
  let μ : FiniteProbMeasure ℕ := empiricalOfFn u
  let ν : FiniteProbMeasure ℕ := empiricalOfFn v
  let π₁ : FiniteProbMeasure (ℕ × ℕ) := empiricalCouplingOfPerm u v 1
  let π₂ : FiniteProbMeasure (ℕ × ℕ) :=
    empiricalCouplingOfPerm u v (Equiv.swap (2 : Fin 4) (3 : Fin 4))
  let σ : FiniteProbMeasure (ℕ × ℕ) :=
    π₁.convexComb π₂ (t := 1 / 2) (by norm_num) (by norm_num)
  have hπ₁_mem : π₁ ∈ μ.couplings ν := empiricalCouplingOfPerm_mem_couplings u v 1
  have hπ₂_mem : π₂ ∈ μ.couplings ν := empiricalCouplingOfPerm_mem_couplings u v _
  have hσ_mem : σ ∈ μ.couplings ν :=
    convexComb_mem_couplings hπ₁_mem hπ₂_mem (t := 1 / 2) (by norm_num) (by norm_num)
  have hπ₁_cost : π₁.integral (fun p ↦ dist p.1 p.2) = 1 / 2 := by
    rw [integral_empiricalCouplingOfPerm, Fin.sum_univ_four]
    simp only [u, v, Equiv.Perm.one_apply, Nat.dist_eq, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hπ₂_cost : π₂.integral (fun p ↦ dist p.1 p.2) = 1 / 2 := by
    rw [integral_empiricalCouplingOfPerm, Fin.sum_univ_four]
    simp only [u, v, Nat.dist_eq, Equiv.swap_apply_def, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hσ_cost : σ.integral (fun p ↦ dist p.1 p.2) = 1 / 2 := by
    rw [integral_convexComb, hπ₁_cost, hπ₂_cost]; norm_num
  have hdist_ge : (1 / 2 : ℝ) ≤ dist μ ν := by
    have h1 := abs_integral_sub_le_dist μ ν lipschitzWith_one_natCast
    have hμe : μ.integral (fun n : ℕ ↦ (n : ℝ)) = 5 / 4 := by
      rw [integral_empiricalOfFn, Fin.sum_univ_four]
      simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
    have hνe : ν.integral (fun n : ℕ ↦ (n : ℝ)) = 7 / 4 := by
      rw [integral_empiricalOfFn, Fin.sum_univ_four]
      simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num
    rw [hμe, hνe] at h1
    norm_num at h1; exact h1
  have hdist : dist μ ν = 1 / 2 :=
    le_antisymm ((dist_le_of_mem_couplings hσ_mem).trans_eq hσ_cost) hdist_ge
  have hσ8 : σ.IsFractional 8 := by
    refine (isFractional_iff _ _).2 ⟨by decide, fun p ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := ((isFractional_iff _ _).1 (isFractional_empiricalCouplingOfPerm u v 1)).2 p
    obtain ⟨m₂, hm₂⟩ := ((isFractional_iff _ _).1
      (isFractional_empiricalCouplingOfPerm u v (Equiv.swap (2 : Fin 4) (3 : Fin 4)))).2 p
    refine ⟨m₁ + m₂, ?_⟩
    change (π₁.convexComb π₂ (t := 1 / 2) _ _).toFun p = ((m₁ + m₂ : ℕ) : ℝ) / 8
    rw [convexComb_apply, hm₁, hm₂, Nat.cast_add]; ring
  have hσ_not4 : ¬ σ.IsFractional 4 := by
    have hπ₁_val : π₁.toFun (1, 2) = 1 / 4 := by
      rw [empiricalCouplingOfPerm_apply]
      have hcard : (Finset.univ.filter fun i : Fin 4 ↦
          (u i, v ((1 : Equiv.Perm (Fin 4)) i)) = (1, 2)).card = 1 := by decide
      rw [hcard]; norm_num
    have hπ₂_val : π₂.toFun (1, 2) = 0 := by
      rw [empiricalCouplingOfPerm_apply]
      have hcard : (Finset.univ.filter fun i : Fin 4 ↦
          (u i, v (Equiv.swap (2 : Fin 4) (3 : Fin 4) i)) = (1, 2)).card = 0 := by decide
      rw [hcard]; norm_num
    have hσ_val : σ.toFun (1, 2) = (1 : ℕ) / (8 : ℕ) := by
      change (π₁.convexComb π₂ (t := 1 / 2) _ _).toFun (1, 2) = (1 : ℕ) / (8 : ℕ)
      rw [convexComb_apply, hπ₁_val, hπ₂_val]; norm_num
    exact not_isFractional_of_val (by decide) hσ_val (by decide)
  exact ⟨μ, ν, σ, isFractional_empiricalOfFn u, isFractional_empiricalOfFn v, hσ_mem, hdist,
    hσ_cost.trans hdist.symm, hσ8, hσ_not4⟩

private lemma filter_card_eq_zero_of_forall_ne {K : ℕ} (w : Fin K → ℕ) {x : ℕ}
    (hx : ∀ i : Fin K, w i ≠ x) :
    (Finset.univ.filter fun i : Fin K ↦ w i = x).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ↦ hx i

private lemma empiricalOfFn_eq_of_binary {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    {u : Fin K₁ → ℕ} {v : Fin K₂ → ℕ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hv : ∀ j, v j = 0 ∨ v j = 1)
    (h0 : ((Finset.univ.filter fun i ↦ u i = 0).card : ℝ) / K₁ =
      ((Finset.univ.filter fun j ↦ v j = 0).card : ℝ) / K₂)
    (h1 : ((Finset.univ.filter fun i ↦ u i = 1).card : ℝ) / K₁ =
      ((Finset.univ.filter fun j ↦ v j = 1).card : ℝ) / K₂) :
    empiricalOfFn u = empiricalOfFn v := by
  ext x
  rw [empiricalOfFn_apply, empiricalOfFn_apply]
  rcases eq_or_ne x 0 with rfl | hx0
  · exact h0
  · rcases eq_or_ne x 1 with rfl | hx1
    · exact h1
    · rw [filter_card_eq_zero_of_forall_ne u (fun i hi ↦ by
          rcases hu i with h | h <;> [exact hx0 (hi ▸ h); exact hx1 (hi ▸ h)]),
        filter_card_eq_zero_of_forall_ne v (fun j hj ↦ by
          rcases hv j with h | h <;> [exact hx0 (hj ▸ h); exact hx1 (hj ▸ h)])]
      simp only [Nat.cast_zero, zero_div]

/-- **Sharpness of common fractional denominator (`K = 2` vs `K = 3` on `ℕ`)**: there exist
`μ, ν : FiniteProbMeasure ℕ` such that `μ` is `2`-fractional, `ν` is `3`-fractional,
`dist μ ν = 1 / 6`, no coupling `π ∈ μ.couplings ν` is `2`-fractional or `3`-fractional, while a
`6`-fractional optimal coupling exists attaining `dist μ ν = 1 / 6`. -/
theorem exists_mismatched_fractional_marginals_no_coupling :
    ∃ μ ν : FiniteProbMeasure ℕ,
      μ.IsFractional 2 ∧ ν.IsFractional 3 ∧ dist μ ν = 1 / 6 ∧
        (∀ π ∈ μ.couplings ν, ¬ π.IsFractional 2 ∧ ¬ π.IsFractional 3) ∧
        ∃ π ∈ μ.couplings ν, π.IsFractional 6 ∧
          π.integral (fun p ↦ dist p.1 p.2) = dist μ ν := by
  let u : Fin 2 → ℕ := ![0, 1]
  let v : Fin 3 → ℕ := ![0, 0, 1]
  let μ : FiniteProbMeasure ℕ := empiricalOfFn u
  let ν : FiniteProbMeasure ℕ := empiricalOfFn v
  have hμ2 : μ.IsFractional 2 := isFractional_empiricalOfFn u
  have hν3 : ν.IsFractional 3 := isFractional_empiricalOfFn v
  have hμ6 : μ.IsFractional 6 := hμ2.of_dvd ⟨3, rfl⟩ (by decide)
  have hν6 : ν.IsFractional 6 := hν3.of_dvd ⟨2, rfl⟩ (by decide)
  have hnot_ν2 : ¬ ν.IsFractional 2 := by
    have hν1 : ν.toFun 1 = (1 : ℕ) / (3 : ℕ) := by
      change (empiricalOfFn v).toFun 1 = (1 : ℕ) / (3 : ℕ); rw [empiricalOfFn_apply]
      have hcard : (Finset.univ.filter fun i : Fin 3 ↦ v i = 1).card = 1 := by decide
      rw [hcard, Nat.cast_one]
    exact not_isFractional_of_val (by decide) hν1 (by decide)
  have hnot_μ3 : ¬ μ.IsFractional 3 := by
    have hμ1 : μ.toFun 1 = (1 : ℕ) / (2 : ℕ) := by
      change (empiricalOfFn u).toFun 1 = (1 : ℕ) / (2 : ℕ); rw [empiricalOfFn_apply]
      have hcard : (Finset.univ.filter fun i : Fin 2 ↦ u i = 1).card = 1 := by decide
      rw [hcard, Nat.cast_one]
    exact not_isFractional_of_val (by decide) hμ1 (by decide)
  have hdist : dist μ ν = 1 / 6 := by
    refine le_antisymm ?_ ?_
    · let w₁ : Fin 6 → ℕ := ![0, 0, 0, 1, 1, 1]
      let w₂ : Fin 6 → ℕ := ![0, 0, 0, 0, 1, 1]
      have hw₁ : empiricalOfFn w₁ = μ := by
        refine empiricalOfFn_eq_of_binary (by decide) (by decide) ?_ ?_
        · have hc1 : (Finset.univ.filter fun i : Fin 6 ↦ w₁ i = 0).card = 3 := by decide
          have hc2 : (Finset.univ.filter fun i : Fin 2 ↦ u i = 0).card = 1 := by decide
          rw [hc1, hc2]; norm_num
        · have hc1 : (Finset.univ.filter fun i : Fin 6 ↦ w₁ i = 1).card = 3 := by decide
          have hc2 : (Finset.univ.filter fun i : Fin 2 ↦ u i = 1).card = 1 := by decide
          rw [hc1, hc2]; norm_num
      have hw₂ : empiricalOfFn w₂ = ν := by
        refine empiricalOfFn_eq_of_binary (by decide) (by decide) ?_ ?_
        · have hc1 : (Finset.univ.filter fun i : Fin 6 ↦ w₂ i = 0).card = 4 := by decide
          have hc2 : (Finset.univ.filter fun i : Fin 3 ↦ v i = 0).card = 2 := by decide
          rw [hc1, hc2]; norm_num
        · have hc1 : (Finset.univ.filter fun i : Fin 6 ↦ w₂ i = 1).card = 2 := by decide
          have hc2 : (Finset.univ.filter fun i : Fin 3 ↦ v i = 1).card = 1 := by decide
          rw [hc1, hc2]; norm_num
      rw [← hw₁, ← hw₂]
      refine (dist_le_of_mem_couplings
        (empiricalCouplingOfPerm_mem_couplings w₁ w₂ 1)).trans_eq ?_
      rw [integral_empiricalCouplingOfPerm, Fin.sum_univ_six]
      simp [w₁, w₂, Nat.dist_eq]
    · have h1 := abs_integral_sub_le_dist μ ν lipschitzWith_one_natCast
      have hμe : μ.integral (fun n : ℕ ↦ (n : ℝ)) = 1 / 2 := by
        rw [integral_empiricalOfFn, Fin.sum_univ_two]
        simp only [u, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      have hνe : ν.integral (fun n : ℕ ↦ (n : ℝ)) = 1 / 3 := by
        rw [integral_empiricalOfFn, Fin.sum_univ_three]
        simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        norm_num
      rw [hμe, hνe] at h1
      norm_num at h1; exact h1
  refine ⟨μ, ν, hμ2, hν3, hdist, fun π hπ ↦ ?_,
    exists_optimal_fractional_coupling hμ6 hν6⟩
  rcases mem_couplings_iff.1 hπ with ⟨hπ₁, hπ₂⟩
  exact ⟨fun h2 ↦ hnot_ν2 (hπ₂ ▸ h2.map Prod.snd),
    fun h3 ↦ hnot_μ3 (hπ₁ ▸ h3.map Prod.fst)⟩

end SharpnessWitnesses

end FiniteProbMeasure

end OptimalTransport

end
