/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Clopen Fermionic $q$-Evaluations, Continuity in $q$, and Teichmüller $q$-Bracket Contractions

For a prime $p$, an ultrametric normed field extension $K / \mathbb{Q}_p$, and a complete
ultrametric normed $K$-vector space $E$, this module provides reusable $p$-adic infrastructure
around Kim's fermionic $p$-adic $q$-integral (`PadicInt.fermionicQIntegral`), continuous Mahler
$q$-powers (`PadicInt.padicQPow`), continuous $q$-brackets (`PadicInt.padicQBracket`), and the
Teichmüller unit character (`PadicInt.teichmullerUnit`):

1. **Clopen cylinder evaluations**: for odd $p \ne 2$ and $\lVert q - 1 \rVert < 1$, the continuous
   indicator `PadicInt.clopenBallIndicator` of the residue ball $a + p^n \mathbb{Z}_p$
   ($0 \le a < p^n$) stabilizes in `fermionicQSum` from level $n$ onward and integrates under
   $I_{-q}$ to $(-q)^a \frac{1 + q}{1 + q^{p^n}}$, specializing at $q = 1$ to $(-1)^a$.
2. **Quantitative $q \to 1$ continuity and uniform $1$-Lipschitz bounds**: for odd $p \ne 2$,
   $\lVert I_{-q}(f) - I_{-1}(f) \rVert \le \lVert q - 1 \rVert \cdot \lVert f \rVert$ (yielding
   $I_{-q}(f) \to I_{-1}(f)$ as $q \to 1$), together with uniform $1$-Lipschitz dependence of
   $u^x$ and $[x]_u$ on the base $u \in \{v \in K : \lVert v - 1 \rVert < 1\}$.
3. **Teichmüller unit character and $q$-bracket contractions**: for every prime $p$, the
   multiplicative Teichmüller character `PadicInt.teichmullerUnit` ($\omega_p : \mathbb{Z}_p^\times
   \to \mathbb{Z}_p^\times$) satisfies $\omega_p(u)^{p - 1} = 1$, $\omega_p(u) \equiv u \pmod p$,
   $\lvert \omega_p(u)^{-1} u - 1 \rvert_p \le p^{-1}$, and $\lim_{n \to \infty} u^{p^n} =
   \omega_p(u)$; for $\lVert u - 1 \rVert < 1$ and $p \nmid a$, $\lVert [a]_u \rVert = 1$, the
   twisted $q$-angle bracket $\omega_p(a)^{-1} [a]_u$ lies in the open unit ball around $1$, and
   for $p \mid N$ the ratio $[N]_u / [a]_u$ satisfies
   $\lVert [N]_u / [a]_u \rVert \le \max(p^{-1}, \lVert u - 1 \rVert^{p - 1}) < 1$.

## Main declarations

* `PadicInt.clopenBallIndicator`, `PadicInt.fermionicQIntegral_clopenBallIndicator`,
  `PadicInt.fermionicIntegral_clopenBallIndicator`: continuous indicator of $a + p^n \mathbb{Z}_p$
  and its Kim $q$-integral and unweighted fermionic evaluations.
* `PadicInt.norm_fermionicQIntegral_sub_fermionicIntegral_le`,
  `PadicInt.tendsto_fermionicQIntegral_one`: quantitative $q \to 1$ continuity of $I_{-q}$.
* `PadicInt.norm_padicQPow_eq_one`, `PadicInt.norm_padicQPow_sub_one_le`,
  `PadicInt.norm_padicQPow_sub_padicQPow_le`, `PadicInt.norm_padicQBracket_le_one`,
  `PadicInt.norm_padicQBracket_sub_le`, `PadicInt.norm_padicQBracket_sub_padicQBracket_le`,
  `PadicInt.tendsto_padicQPow_one`, `PadicInt.tendsto_padicQBracket_one`: uniform $1$-Lipschitz
  estimates and $u \to 1$ limits for continuous $p$-adic $q$-powers and $q$-brackets.
* `PadicInt.teichmullerUnit`, `PadicInt.teichmullerUnit_eq_iff`,
  `PadicInt.norm_teichmullerUnit_inv_mul_sub_one_le`,
  `PadicInt.tendsto_pow_pow_prime_teichmullerUnit`, `PadicInt.natUnitOfNotDvd`: Teichmüller unit
  endomorphism on $\mathbb{Z}_p^\times$ and coprime natural units.
* `PadicInt.norm_qInt_eq_one_of_not_dvd`, `PadicInt.qInt_ne_zero_of_not_dvd`,
  `PadicInt.norm_teichmuller_inv_mul_qInt_sub_one_lt_one`, `PadicInt.norm_qInt_div_le_of_dvd`,
  `PadicInt.norm_qInt_div_lt_one_of_dvd`, `PadicInt.norm_padicQBracket_units_eq_one`,
  `PadicInt.norm_teichmullerUnit_inv_mul_padicQBracket_sub_one_lt_one`: $q$-integer unit-norm,
  Teichmüller $q$-angle-bracket contraction, and $p$-divisible ratio bounds.

## References

* Serkan Araci, Mehmet Acikgoz, Ayhan Esi, *A note on the q-Dedekind-type Daehee-Changhee sums
  with weight alpha arising from modified q-Genocchi polynomials with weight alpha*,
  arXiv:1211.2350 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology

namespace PadicInt

/-! ### 1. Clopen cylinder indicators and Kim $q$-integral evaluations -/

section ClopenBallIndicator

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ ξ ∈ Finset.range (m * n), g ξ =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 + a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

/-- Continuous indicator in `C(ℤ_[p], K)` of the clopen residue ball `a + p^n ℤ_[p]`, defined by
testing `PadicInt.toZModPow n x = (a : ZMod (p ^ n))`. -/
noncomputable def clopenBallIndicator (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    (a n : ℕ) : C(ℤ_[p], K) :=
  ⟨fun x ↦ if PadicInt.toZModPow n x = (a : ZMod (p ^ n)) then 1 else 0,
    (continuous_of_discreteTopology (f := fun z : ZMod (p ^ n) ↦
      if z = (a : ZMod (p ^ n)) then (1 : K) else 0)).comp (PadicInt.continuous_toZModPow n)⟩

/-- Definitional unfolding of `PadicInt.clopenBallIndicator`. -/
theorem clopenBallIndicator_def (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K] (a n : ℕ) :
    clopenBallIndicator p K a n =
      ⟨fun x ↦ if PadicInt.toZModPow n x = (a : ZMod (p ^ n)) then 1 else 0,
        (continuous_of_discreteTopology (f := fun z : ZMod (p ^ n) ↦
          if z = (a : ZMod (p ^ n)) then (1 : K) else 0)).comp
            (PadicInt.continuous_toZModPow n)⟩ := rfl

/-- Pointwise evaluation of `PadicInt.clopenBallIndicator`. -/
@[simp, grind =]
theorem clopenBallIndicator_apply {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K] (a n : ℕ)
    (x : ℤ_[p]) :
    clopenBallIndicator p K a n x =
      if PadicInt.toZModPow n x = (a : ZMod (p ^ n)) then 1 else 0 := rfl

/-- Supremum norm bound `‖clopenBallIndicator p K a n‖ ≤ 1`. -/
theorem norm_clopenBallIndicator_le_one {p : ℕ} [Fact p.Prime] (K : Type*) [NormedField K]
    (a n : ℕ) : ‖clopenBallIndicator p K a n‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    rw [clopenBallIndicator_apply]; split_ifs <;> simp

section CylinderEval
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

private lemma one_add_pow_ne_zero (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (m : ℕ) :
    1 + u ^ m ≠ 0 := by
  simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hu m

private lemma norm_div_one_add_pow_eq_one (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1) (m : ℕ) :
    ‖(1 + u) / (1 + u ^ m)‖ = 1 := by
  rw [norm_div, show ‖1 + u‖ = 1 by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ m‖ = 1 by simpa only [zpow_natCast] using norm_one_add_zpow_eq_one hp2 hu m,
    div_one]

/-- Finite-level stabilization: for `n ≤ N` and `a < p ^ n`, `fermionicQSum` of
`clopenBallIndicator p K a n` at level `N` equals `(-q) ^ a * ((1 + q) / (1 + q ^ (p ^ n)))`. -/
theorem fermionicQSum_clopenBallIndicator_of_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {a n N : ℕ} (ha : a < p ^ n) (hnN : n ≤ N) :
    fermionicQSum p q (clopenBallIndicator p K a n) N =
      (-q) ^ a * ((1 + q) / (1 + q ^ (p ^ n))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  have hodd_n : Odd (p ^ n) := (hp.out.odd_of_ne_two hp2).pow
  have hodd_k : Odd (p ^ k) := (hp.out.odd_of_ne_two hp2).pow
  have hmod : ∀ r j : ℕ,
      PadicInt.toZModPow n ((r + p ^ n * j : ℕ) : ℤ_[p]) = (r : ZMod (p ^ n)) := fun r j ↦ by
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [fermionicQSum_def, smul_eq_mul, pow_add p n k, sum_range_mul_split _ (p ^ n) (p ^ k)]
  have houter : ∑ r ∈ Finset.range (p ^ n), ∑ j ∈ Finset.range (p ^ k),
        (-q) ^ (r + p ^ n * j) • clopenBallIndicator p K a n ((r + p ^ n * j : ℕ) : ℤ_[p]) =
      (-q) ^ a * ∑ j ∈ Finset.range (p ^ k), (-(q ^ (p ^ n))) ^ j := by
    rw [Finset.sum_eq_single a]
    · simp only [clopenBallIndicator_apply, hmod, ↓reduceIte, smul_eq_mul, mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_mul, hodd_n.neg_pow]
    · intro r hr hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne_mod : (r : ZMod (p ^ n)) ≠ (a : ZMod (p ^ n)) := fun h ↦ hne <| by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr), ZMod.val_natCast_of_lt ha] at hv
      simp only [clopenBallIndicator_apply, hmod, hne_mod, ↓reduceIte, smul_zero]
    · intro ha'; exact absurd (Finset.mem_range.mpr ha) ha'
  have hgeom : ∑ j ∈ Finset.range (p ^ k), (-(q ^ (p ^ n))) ^ j =
      (1 + q ^ (p ^ n * p ^ k)) / (1 + q ^ (p ^ n)) :=
    (eq_div_iff (one_add_pow_ne_zero hp2 hq (p ^ n))).mpr <| by
      rw [mul_comm, sum_range_neg_pow_odd (q ^ (p ^ n)) hodd_k, ← pow_mul]
  rw [houter, hgeom]
  have hden : 1 + q ^ (p ^ n * p ^ k) ≠ 0 := one_add_pow_ne_zero hp2 hq _
  calc ((1 + q) / (1 + q ^ (p ^ n * p ^ k))) *
        ((-q) ^ a * ((1 + q ^ (p ^ n * p ^ k)) / (1 + q ^ (p ^ n))))
      = (-q) ^ a * (((1 + q) / (1 + q ^ (p ^ n * p ^ k))) *
          ((1 + q ^ (p ^ n * p ^ k)) / (1 + q ^ (p ^ n)))) := by ring
    _ = (-q) ^ a * ((1 + q) / (1 + q ^ (p ^ n))) := by rw [div_mul_div_cancel₀ hden]

variable [CompleteSpace K] in
/-- **Cylinder-set evaluation for Kim's fermionic $p$-adic $q$-integral**: for odd `p`,
`‖q - 1‖ < 1`, and `a < p ^ n`, the integral of `clopenBallIndicator p K a n` equals
`(-q) ^ a * ((1 + q) / (1 + q ^ (p ^ n)))`. -/
theorem fermionicQIntegral_clopenBallIndicator (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) {a n : ℕ} (ha : a < p ^ n) :
    fermionicQIntegral p hp2 q hq (clopenBallIndicator p K a n) =
      (-q) ^ a * ((1 + q) / (1 + q ^ (p ^ n))) :=
  tendsto_nhds_unique (tendsto_fermionicQSum hp2 hq (clopenBallIndicator p K a n))
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hnN ↦
      (fermionicQSum_clopenBallIndicator_of_le hp2 hq ha hnN).symm)

variable [CompleteSpace K] in
/-- Specialization of cylinder evaluation at `q = 1`: `I_{-1}(1_{a + p^n ℤ_p}) = (-1)^a` for
`a < p ^ n`. -/
theorem fermionicIntegral_clopenBallIndicator (hp2 : p ≠ 2) {a n : ℕ} (ha : a < p ^ n) :
    fermionicIntegral p hp2 (K := K) (clopenBallIndicator p K a n) = (-1 : K) ^ a := by
  have h2 : (1 + 1 : K) ≠ 0 := by
    simpa only [pow_zero] using one_add_pow_ne_zero (p := p) hp2 (u := (1 : K)) (by simp) 0
  rw [fermionicIntegral_def, fermionicQIntegral_clopenBallIndicator hp2 (q := (1 : K)) (by simp) ha,
    one_pow, div_self h2, mul_one]

end CylinderEval

end ClopenBallIndicator

/-! ### 2. Quantitative $q \to 1$ continuity and uniform $1$-Lipschitz bounds -/

section ContinuityInQ

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- **Quantitative $q \to 1$ continuity bound**: for odd `p`, `‖q - 1‖ < 1`, and
`f : C(ℤ_[p], E)`, `‖fermionicQIntegral p hp2 q hq f - fermionicIntegral p hp2 f‖ ≤ ‖q - 1‖ * ‖f‖`.
-/
theorem norm_fermionicQIntegral_sub_fermionicIntegral_le (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    ‖fermionicQIntegral p hp2 q hq f - fermionicIntegral p hp2 (K := K) f‖ ≤ ‖q - 1‖ * ‖f‖ := by
  have hlim := ((tendsto_fermionicQSum hp2 hq f).sub (tendsto_fermionicSum hp2 (K := K) f)).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  set M := p ^ N
  set Sq : E := ∑ ξ ∈ Finset.range M, (-q) ^ ξ • f (ξ : ℤ_[p])
  set S1 : E := ∑ ξ ∈ Finset.range M, (-1 : K) ^ ξ • f (ξ : ℤ_[p])
  have hq1 : ‖q‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one hq
  have hsplit : fermionicQSum p q f N - S1 =
      ((1 + q) / (1 + q ^ M)) • (Sq - S1) + (((1 + q) / (1 + q ^ M)) - 1) • S1 := by
    rw [fermionicQSum_def, smul_sub, sub_smul, one_smul]; abel
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_smul, norm_div_one_add_pow_eq_one hp2 hq M, one_mul,
      show Sq - S1 = ∑ ξ ∈ Finset.range M, ((-1 : K) ^ ξ * (q ^ ξ - 1)) • f (ξ : ℤ_[p]) by
        dsimp only [Sq, S1]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ξ _ ↦ by
          rw [← sub_smul, neg_eq_neg_one_mul q, mul_pow, mul_sub, mul_one]]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ξ _ ↦ ?_
    rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_mul (TauCeti.norm_pow_sub_one_le_norm_sub_one hq1.le ξ)
      (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · rw [norm_smul]
    have hpref : ‖((1 + q) / (1 + q ^ M)) - 1‖ ≤ ‖q - 1‖ := by
      have hden0 : 1 + q ^ M ≠ 0 := one_add_pow_ne_zero hp2 hq M
      have hden1 : ‖1 + q ^ M‖ = 1 := by
        simpa only [zpow_natCast] using norm_one_add_zpow_eq_one hp2 hq M
      rw [div_sub_one hden0, show 1 + q - (1 + q ^ M) = (q - 1) + -(q ^ M - 1) by ring,
        norm_div, hden1, div_one]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
      rw [norm_neg]
      exact TauCeti.norm_pow_sub_one_le_norm_sub_one hq1.le M
    have hS1 : ‖S1‖ ≤ ‖f‖ :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg f) fun ξ _ ↦ by
        rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact f.norm_coe_le_norm _
    exact mul_le_mul hpref hS1 (norm_nonneg _) (norm_nonneg _)

/-- As `q → 1` inside `{q : K // ‖q - 1‖ < 1}`, `fermionicQIntegral p hp2 q.1 q.2 f` converges to
`fermionicIntegral p hp2 f`. -/
theorem tendsto_fermionicQIntegral_one (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    Tendsto (fun q : {q : K // ‖q - 1‖ < 1} ↦ fermionicQIntegral p hp2 q.val q.property f)
      (𝓝 ⟨1, by simp⟩) (𝓝 (fermionicIntegral p hp2 (K := K) f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun q : {q : K // ‖q - 1‖ < 1} ↦ ‖q.val - 1‖) :=
    (continuous_subtypeVal.sub continuous_const).norm
  have h0 : Tendsto (fun q : {q : K // ‖q - 1‖ < 1} ↦ ‖q.val - 1‖ * ‖f‖)
      (𝓝 ⟨1, by simp⟩) (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul] using
      (hcont.tendsto (⟨1, by simp⟩ : {q : K // ‖q - 1‖ < 1})).mul_const ‖f‖
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ norm_nonneg _)
        (fun q ↦ norm_fermionicQIntegral_sub_fermionicIntegral_le hp2 q.property f)

end ContinuityInQ

section PadicQLipschitz

private lemma norm_pow_sub_pow_le_of_le_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u v : K} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ ‖u - v‖ := by
  simpa only [Finset.prod_const, Finset.card_range, one_pow, mul_one] using
    TauCeti.norm_prod_sub_prod_le (s := Finset.range n) (f := fun _ ↦ u) (g := fun _ ↦ v)
      (M := 1) (norm_nonneg (u - v)) (fun _ _ ↦ hu) (fun _ _ ↦ hv) (fun _ _ ↦ le_rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Uniform `1`-Lipschitz base dependence of `padicQPow`:
`‖padicQPow p u hu x - padicQPow p v hv x‖ ≤ ‖u - v‖` for all `x : ℤ_[p]`. -/
theorem norm_padicQPow_sub_padicQPow_le {u v : K} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1)
    (x : ℤ_[p]) :
    ‖padicQPow p u hu x - padicQPow p v hv x‖ ≤ ‖u - v‖ := by
  have hu1 : ‖u‖ ≤ 1 := (norm_eq_one_of_norm_sub_one_lt_one hu).le
  have hv1 : ‖v‖ ≤ 1 := (norm_eq_one_of_norm_sub_one_lt_one hv).le
  exact PadicInt.denseRange_natCast.induction_on x
    (isClosed_le (((padicQPow p u hu).continuous.sub (padicQPow p v hv).continuous).norm)
      continuous_const)
    fun n ↦ by simpa only [padicQPow_natCast] using norm_pow_sub_pow_le_of_le_one hu1 hv1 n

/-- Distance to `1` bound `‖padicQPow p u hu x - 1‖ ≤ ‖u - 1‖` for all `x : ℤ_[p]`. -/
theorem norm_padicQPow_sub_one_le {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    ‖padicQPow p u hu x - 1‖ ≤ ‖u - 1‖ := by
  have h := norm_padicQPow_sub_padicQPow_le (p := p) hu (v := (1 : K)) (by simp) x
  rwa [padicQPow_one_left] at h

/-- Every continuous $p$-adic $q$-power takes values on the unit sphere:
`‖padicQPow p u hu x‖ = 1` for all `x : ℤ_[p]`. -/
@[simp] theorem norm_padicQPow_eq_one {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    ‖padicQPow p u hu x‖ = 1 :=
  norm_eq_one_of_norm_sub_one_lt_one ((norm_padicQPow_sub_one_le hu x).trans_lt hu)

/-- Uniform `1`-Lipschitz base dependence of `padicQBracket`:
`‖padicQBracket p u hu x - padicQBracket p v hv x‖ ≤ ‖u - v‖` for all `x : ℤ_[p]`. -/
theorem norm_padicQBracket_sub_padicQBracket_le {u v : K} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1)
    (x : ℤ_[p]) :
    ‖padicQBracket p u hu x - padicQBracket p v hv x‖ ≤ ‖u - v‖ := by
  have hu1 : ‖u‖ ≤ 1 := (norm_eq_one_of_norm_sub_one_lt_one hu).le
  have hv1 : ‖v‖ ≤ 1 := (norm_eq_one_of_norm_sub_one_lt_one hv).le
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_le (((padicQBracket p u hu).continuous.sub (padicQBracket p v hv).continuous).norm)
      continuous_const)
    fun n ↦ ?_
  rw [padicQBracket_natCast, padicQBracket_natCast, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
    norm_pow_sub_pow_le_of_le_one hu1 hv1 i

/-- Perturbation bound from the `u = 1` limit:
`‖padicQBracket p u hu x - TauCeti.padicIntAlgebraMap p K x‖ ≤ ‖u - 1‖` for all `x : ℤ_[p]`. -/
theorem norm_padicQBracket_sub_le {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    ‖padicQBracket p u hu x - TauCeti.padicIntAlgebraMap p K x‖ ≤ ‖u - 1‖ := by
  have h := norm_padicQBracket_sub_padicQBracket_le (p := p) hu (v := (1 : K)) (by simp) x
  rwa [padicQBracket_one_left] at h

/-- Every continuous $p$-adic $q$-bracket takes values in the closed unit ball:
`‖padicQBracket p u hu x‖ ≤ 1` for all `x : ℤ_[p]`. -/
theorem norm_padicQBracket_le_one {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]) :
    ‖padicQBracket p u hu x‖ ≤ 1 := by
  rw [← sub_add_cancel (padicQBracket p u hu x) (TauCeti.padicIntAlgebraMap p K x)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((norm_padicQBracket_sub_le hu x).trans hu.le)
      (TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le x))

/-- Uniform convergence in `C(ℤ_[p], K)` of `padicQPow p u.1 u.2` to the constant `1` as `u → 1`. -/
theorem tendsto_padicQPow_one :
    Tendsto (fun u : {u : K // ‖u - 1‖ < 1} ↦ padicQPow p u.val u.property)
      (𝓝 ⟨1, by simp⟩) (𝓝 (ContinuousMap.const ℤ_[p] (1 : K))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun u : {u : K // ‖u - 1‖ < 1} ↦ ‖u.val - 1‖) :=
    (continuous_subtypeVal.sub continuous_const).norm
  have h0 : Tendsto (fun u : {u : K // ‖u - 1‖ < 1} ↦ ‖u.val - 1‖) (𝓝 ⟨1, by simp⟩) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hcont.tendsto (⟨1, by simp⟩ : {u : K // ‖u - 1‖ < 1})
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ norm_nonneg _)
    fun u ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  simpa only [sub_apply, ContinuousMap.const_apply] using
    norm_padicQPow_sub_one_le u.property x

/-- Uniform convergence in `C(ℤ_[p], K)` of `padicQBracket p u.1 u.2` to
`TauCeti.padicIntAlgebraMap p K` as `u → 1`. -/
theorem tendsto_padicQBracket_one :
    Tendsto (fun u : {u : K // ‖u - 1‖ < 1} ↦ padicQBracket p u.val u.property)
      (𝓝 ⟨1, by simp⟩)
      (𝓝 ⟨TauCeti.padicIntAlgebraMap p K,
        TauCeti.continuous_padicIntAlgebraMap (continuous_algebraMap ℚ_[p] K)⟩) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Continuous (fun u : {u : K // ‖u - 1‖ < 1} ↦ ‖u.val - 1‖) :=
    (continuous_subtypeVal.sub continuous_const).norm
  have h0 : Tendsto (fun u : {u : K // ‖u - 1‖ < 1} ↦ ‖u.val - 1‖) (𝓝 ⟨1, by simp⟩) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hcont.tendsto (⟨1, by simp⟩ : {u : K // ‖u - 1‖ < 1})
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ norm_nonneg _)
    fun u ↦ (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  simpa only [sub_apply, ContinuousMap.coe_mk] using
    norm_padicQBracket_sub_le u.property x

/-- Pointwise convergence `padicQPow p u.1 u.2 x → 1` as `u → 1`. -/
theorem tendsto_padicQPow_apply_one (x : ℤ_[p]) :
    Tendsto (fun u : {u : K // ‖u - 1‖ < 1} ↦ padicQPow p u.val u.property x)
      (𝓝 ⟨1, by simp⟩) (𝓝 1) :=
  ((ContinuousMap.evalCLM K x).continuous.tendsto _).comp tendsto_padicQPow_one

/-- Pointwise convergence `padicQBracket p u.1 u.2 x → TauCeti.padicIntAlgebraMap p K x` as
`u → 1`. -/
theorem tendsto_padicQBracket_apply_one (x : ℤ_[p]) :
    Tendsto (fun u : {u : K // ‖u - 1‖ < 1} ↦ padicQBracket p u.val u.property x)
      (𝓝 ⟨1, by simp⟩) (𝓝 (TauCeti.padicIntAlgebraMap p K x)) :=
  ((ContinuousMap.evalCLM K x).continuous.tendsto _).comp tendsto_padicQBracket_one

end PadicQLipschitz

/-! ### 3. Teichmüller unit character and $q$-bracket contraction bounds -/

section TeichmullerUnit

/-- **Teichmüller unit character** `ℤ_[p]ˣ →* ℤ_[p]ˣ`, sending each $p$-adic unit `u` to the
`(p - 1)`-st root-of-unity component `(TauCeti.padicIntUnitsEquivProd p u).1` of the Teichmüller
splitting `ℤ_[p]ˣ ≃ₜ* μ_{p-1}(ℤ_[p]) × (1 + p ℤ_[p])`. -/
noncomputable def teichmullerUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ →* ℤ_[p]ˣ where
  toFun u := ((TauCeti.padicIntUnitsEquivProd p u).1 : ℤ_[p]ˣ)
  map_one' := by simp
  map_mul' _ _ := by simp

/-- Definitional unfolding of `PadicInt.teichmullerUnit`. -/
theorem teichmullerUnit_def (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    teichmullerUnit p u = ((TauCeti.padicIntUnitsEquivProd p u).1 : ℤ_[p]ˣ) := rfl

section TeichmullerAPI
variable {p : ℕ} [hp : Fact p.Prime]

/-- Every Teichmüller unit representative is a `(p - 1)`-st root of unity. -/
@[simp, grind =]
theorem teichmullerUnit_pow (u : ℤ_[p]ˣ) : teichmullerUnit p u ^ (p - 1) = 1 :=
  (mem_rootsOfUnity (p - 1) _).mp (TauCeti.padicIntUnitsEquivProd p u).1.property

/-- Reducing `teichmullerUnit p u` modulo `p` recovers `toZMod (u : ℤ_[p])`. -/
@[simp, grind =]
theorem toZMod_teichmullerUnit (u : ℤ_[p]ˣ) :
    toZMod (teichmullerUnit p u : ℤ_[p]) = toZMod (u : ℤ_[p]) :=
  TauCeti.toZMod_padicIntUnitsEquivProd_apply_fst u

/-- Uniqueness characterization of `teichmullerUnit`: `teichmullerUnit p u = ζ` if and only if
`ζ ^ (p - 1) = 1` and `toZMod (ζ : ℤ_[p]) = toZMod (u : ℤ_[p])`. -/
theorem teichmullerUnit_eq_iff {u ζ : ℤ_[p]ˣ} :
    teichmullerUnit p u = ζ ↔
      ζ ^ (p - 1) = 1 ∧ toZMod (ζ : ℤ_[p]) = toZMod (u : ℤ_[p]) := by
  refine ⟨fun h ↦ h ▸ ⟨teichmullerUnit_pow u, toZMod_teichmullerUnit u⟩, fun ⟨hpow, hmod⟩ ↦ ?_⟩
  have hmem_roots : ζ⁻¹ * teichmullerUnit p u ∈ rootsOfUnity (p - 1) ℤ_[p] :=
    (rootsOfUnity (p - 1) ℤ_[p]).mul_mem
      ((rootsOfUnity (p - 1) ℤ_[p]).inv_mem ((mem_rootsOfUnity _ _).mpr hpow))
      ((mem_rootsOfUnity _ _).mpr (teichmullerUnit_pow u))
  have hmem_princ : ζ⁻¹ * teichmullerUnit p u ∈ TauCeti.unitsPrincipal p 1 := by
    rw [TauCeti.mem_unitsPrincipal_one_iff_toZMod, Units.val_mul, map_mul, toZMod_teichmullerUnit,
      ← hmod, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h1 : ζ⁻¹ * teichmullerUnit p u = 1 := Subgroup.mem_bot.mp <|
    (TauCeti.isComplement'_rootsOfUnity_unitsPrincipal_one p).disjoint.le_bot
      ⟨hmem_roots, hmem_princ⟩
  exact (inv_mul_eq_one.mp h1).symm

/-- The principal-unit factor `(teichmullerUnit p u)⁻¹ * u` lies in `1 + p ℤ_[p]`, hence satisfies
`‖((teichmullerUnit p u)⁻¹ * u : ℤ_[p]ˣ) - 1‖ ≤ (p : ℝ)⁻¹`. -/
theorem norm_teichmullerUnit_inv_mul_sub_one_le (u : ℤ_[p]ˣ) :
    ‖(((teichmullerUnit p u)⁻¹ * u : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hsnd : ((TauCeti.padicIntUnitsEquivProd p u).2 : ℤ_[p]ˣ) = (teichmullerUnit p u)⁻¹ * u := by
    rw [teichmullerUnit_def, TauCeti.coe_padicIntUnitsEquivProd_apply_fst,
      TauCeti.coe_padicIntUnitsEquivProd_apply_snd]
  have hmem : (teichmullerUnit p u)⁻¹ * u ∈ TauCeti.unitsPrincipal p 1 :=
    hsnd ▸ (TauCeti.padicIntUnitsEquivProd p u).2.property
  simpa only [Nat.cast_one, zpow_neg_one] using TauCeti.mem_unitsPrincipal_iff_norm.mp hmem

/-- Hensel prime-power limit formula: `(u : ℤ_[p]) ^ (p ^ n) → (teichmullerUnit p u : ℤ_[p])` as
`n → ∞`. -/
theorem tendsto_pow_pow_prime_teichmullerUnit (u : ℤ_[p]ˣ) :
    Tendsto (fun n : ℕ ↦ (u : ℤ_[p]) ^ (p ^ n)) atTop (𝓝 (teichmullerUnit p u : ℤ_[p])) := by
  set ω : ℤ_[p]ˣ := teichmullerUnit p u
  set v : ℤ_[p]ˣ := ω⁻¹ * u
  have hv_mem : v ∈ TauCeti.unitsPrincipal p 1 := by
    rw [TauCeti.mem_unitsPrincipal_one_iff_toZMod, show (v : ℤ_[p]) = (ω⁻¹ : ℤ_[p]ˣ) * u from rfl,
      map_mul, ← map_one toZMod, ← Units.val_one, ← mul_inv_cancel ω, Units.val_mul, map_mul,
      mul_comm (toZMod (ω : ℤ_[p])), toZMod_teichmullerUnit]
  have hω_pow : ∀ n : ℕ, (ω : ℤ_[p]) ^ (p ^ n) = (ω : ℤ_[p]) := fun n ↦ by
    obtain ⟨k, hk⟩ := Nat.sub_one_dvd_pow_sub_one p n
    have hpn : p ^ n = (p - 1) * k + 1 := by
      have hpos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
      omega
    rw [hpn, pow_add, pow_one, pow_mul, ← Units.val_pow_eq_pow_val, teichmullerUnit_pow,
      Units.val_one, one_pow, one_mul]
  have hv_lim : Tendsto (fun n : ℕ ↦ (v : ℤ_[p]) ^ (p ^ n)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hr0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
    have hp0 : (p : ℝ) ≠ 0 := mod_cast hp.out.ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (p : ℝ)⁻¹)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hvn := TauCeti.mem_unitsPrincipal_iff_norm.mp
      (TauCeti.pow_pow_mem_unitsPrincipal one_pos hv_mem n)
    rwa [Units.val_pow_eq_pow_val, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hp0,
      zpow_neg_one, zpow_neg, zpow_natCast, ← inv_pow] at hvn
  have hsplit : ∀ n : ℕ, (u : ℤ_[p]) ^ (p ^ n) = (ω : ℤ_[p]) * (v : ℤ_[p]) ^ (p ^ n) := fun n ↦ by
    have huv : u = ω * v := (mul_inv_cancel_left ω u).symm
    rw [huv, Units.val_mul, mul_pow, hω_pow]
  simpa only [mul_one] using (tendsto_const_nhds.mul hv_lim).congr fun n ↦ (hsplit n).symm

end TeichmullerAPI

/-- Canonical unit in `ℤ_[p]ˣ` associated to a natural number `a` with `¬ p ∣ a`. -/
noncomputable def natUnitOfNotDvd (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : ¬ p ∣ a) : ℤ_[p]ˣ :=
  (PadicInt.isUnit_natCast_iff.mpr ha).unit

/-- Definitional unfolding of `PadicInt.natUnitOfNotDvd`. -/
theorem natUnitOfNotDvd_def (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : ¬ p ∣ a) :
    natUnitOfNotDvd p a ha = (PadicInt.isUnit_natCast_iff.mpr ha).unit := rfl

/-- Coercing `PadicInt.natUnitOfNotDvd p a ha` to `ℤ_[p]` yields `(a : ℤ_[p])`. -/
@[simp, grind =]
theorem val_natUnitOfNotDvd {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : ¬ p ∣ a) :
    (natUnitOfNotDvd p a ha : ℤ_[p]) = (a : ℤ_[p]) :=
  IsUnit.unit_spec _

end TeichmullerUnit

section QIntContraction

private lemma sum_choose_succ_sub_one_pow {A : Type*} [CommRing A] (u : A) (n : ℕ) :
    ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * (u - 1) ^ k =
      ∑ i ∈ Finset.range n, u ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : A) * (u - 1) ^ k =
        ∑ k ∈ Finset.range n, (n.choose (k + 1) : A) * (u - 1) ^ k := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
        Nat.cast_zero, zero_mul, add_zero]
    have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : A) * (u - 1) ^ k = u ^ n := by
      rw [← sub_add_cancel u 1, add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm, sub_add_cancel]
    rw [Finset.sum_range_succ (f := fun i ↦ u ^ i), ← ih, ← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

private lemma norm_qInt_sub_natCast_le {u : K} (hu : ‖u - 1‖ < 1) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, u ^ i) - (n : K)‖ ≤ ‖u - 1‖ := by
  have hu1 : ‖u‖ ≤ 1 := (norm_eq_one_of_norm_sub_one_lt_one hu).le
  rw [show (n : K) = ∑ _i ∈ Finset.range n, (1 : K) by simp, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦
    TauCeti.norm_pow_sub_one_le_norm_sub_one hu1 i

private lemma norm_qInt_le_one_of_norm_le_one {v : K} (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, v ^ i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv

/-- For `‖u - 1‖ < 1` and `¬ p ∣ a`, the $q$-integer `[a]_u = ∑ i ∈ range a, u ^ i` has norm `1`
in `K`. -/
theorem norm_qInt_eq_one_of_not_dvd {u : K} (hu : ‖u - 1‖ < 1) {a : ℕ} (ha : ¬ p ∣ a) :
    ‖∑ i ∈ Finset.range a, u ^ i‖ = 1 := by
  have ha1 : ‖(a : K)‖ = 1 := by
    rw [← map_natCast (TauCeti.padicIntAlgebraMap p K) a, TauCeti.norm_padicIntAlgebraMap]
    exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr ha)
  have hlt : ‖(∑ i ∈ Finset.range a, u ^ i) - (a : K)‖ < ‖(a : K)‖ :=
    ((norm_qInt_sub_natCast_le hu a).trans_lt hu).trans_eq ha1.symm
  rw [show (∑ i ∈ Finset.range a, u ^ i) =
        (a : K) + ((∑ i ∈ Finset.range a, u ^ i) - (a : K)) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, ha1]

/-- For `‖u - 1‖ < 1` and `¬ p ∣ a`, the $q$-integer `[a]_u = ∑ i ∈ range a, u ^ i` is nonzero
in `K`. -/
theorem qInt_ne_zero_of_not_dvd {u : K} (hu : ‖u - 1‖ < 1) {a : ℕ} (ha : ¬ p ∣ a) :
    ∑ i ∈ Finset.range a, u ^ i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_qInt_eq_one_of_not_dvd (p := p) hu ha]; exact one_ne_zero)

/-- Quantitative Teichmüller $q$-angle-bracket bound: for `‖u - 1‖ < 1` and `¬ p ∣ a`,
`‖ω(a)⁻¹ * [a]_u - 1‖ ≤ max (p⁻¹) ‖u - 1‖`. -/
theorem norm_teichmuller_inv_mul_qInt_sub_one_le {u : K} (hu : ‖u - 1‖ < 1) {a : ℕ}
    (ha : ¬ p ∣ a) :
    ‖TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        (∑ i ∈ Finset.range a, u ^ i) - 1‖ ≤ max ((p : ℝ)⁻¹) ‖u - 1‖ := by
  set ζinv : K :=
    TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ)
  have hζ1 : ‖ζinv‖ ≤ 1 := TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le _
  have hsplit : ζinv * (∑ i ∈ Finset.range a, u ^ i) - 1 =
      (ζinv * (a : K) - 1) + ζinv * ((∑ i ∈ Finset.range a, u ^ i) - (a : K)) := by ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · have himg : ζinv * (a : K) - 1 = TauCeti.padicIntAlgebraMap p K
        ((((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ * natUnitOfNotDvd p a ha : ℤ_[p]ˣ) :
          ℤ_[p]) - 1) := by
      simp only [ζinv, map_sub, Units.val_mul, map_mul, val_natUnitOfNotDvd, map_natCast, map_one]
    rw [himg, TauCeti.norm_padicIntAlgebraMap]
    exact norm_teichmullerUnit_inv_mul_sub_one_le _
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hζ1).trans (norm_qInt_sub_natCast_le hu a)

/-- **Teichmüller $q$-angle-bracket contraction**: for `‖u - 1‖ < 1` and `¬ p ∣ a`, twisting
`[a]_u` by the inverse Teichmüller representative places it strictly inside the open unit ball
around `1`. -/
theorem norm_teichmuller_inv_mul_qInt_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1) {a : ℕ}
    (ha : ¬ p ∣ a) :
    ‖TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p (natUnitOfNotDvd p a ha))⁻¹ : ℤ_[p]ˣ) *
        (∑ i ∈ Finset.range a, u ^ i) - 1‖ < 1 :=
  (norm_teichmuller_inv_mul_qInt_sub_one_le hu ha).trans_lt
    (max_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)) hu)

/-- Sharp norm bound on the prime $q$-integer `[p]_u = ∑ i ∈ range p, u ^ i`:
`‖∑ i ∈ Finset.range p, u ^ i‖ ≤ max (p⁻¹) (‖u - 1‖ ^ (p - 1))` for `‖u - 1‖ < 1`. -/
theorem norm_qInt_prime_le {u : K} (hu : ‖u - 1‖ < 1) :
    ‖∑ i ∈ Finset.range p, u ^ i‖ ≤ max ((p : ℝ)⁻¹) (‖u - 1‖ ^ (p - 1)) := by
  have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
  rw [← sum_choose_succ_sub_one_pow u p, ← hp_eq, Finset.sum_range_succ, hp_eq, Nat.choose_self,
    Nat.cast_one, one_mul, add_comm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_pow]; exact le_max_right _ _
  · refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg p)) fun k hk ↦ ?_).trans (le_max_left _ _)
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k)
      (by have := Finset.mem_range.mp hk; omega)
    rw [hm, Nat.cast_mul, norm_mul, norm_mul, TauCeti.norm_natCast_eq_norm_padic (p := p),
      Padic.norm_p, norm_pow, mul_assoc]
    have hm1 : ‖(m : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K m
    have hu_pow : ‖u - 1‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hu.le
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      ((mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) k) hm1).trans hu_pow)

/-- **$p$-divisible $q$-integer ratio contraction**: for `‖u - 1‖ < 1`, `p ∣ N`, and `¬ p ∣ a`,
`‖[N]_u / [a]_u‖ ≤ max (p⁻¹) (‖u - 1‖ ^ (p - 1))`. -/
theorem norm_qInt_div_le_of_dvd {u : K} (hu : ‖u - 1‖ < 1) {N a : ℕ} (hN : p ∣ N) (ha : ¬ p ∣ a) :
    ‖(∑ i ∈ Finset.range N, u ^ i) / (∑ i ∈ Finset.range a, u ^ i)‖ ≤
      max ((p : ℝ)⁻¹) (‖u - 1‖ ^ (p - 1)) := by
  obtain ⟨k, rfl⟩ := hN
  have hup : ‖u ^ p‖ ≤ 1 := by
    rw [norm_pow, norm_eq_one_of_norm_sub_one_lt_one hu, one_pow]
  rw [norm_div, norm_qInt_eq_one_of_not_dvd (p := p) hu ha, div_one,
    TauCeti.geom_sum_range_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_qInt_le_one_of_norm_le_one hup k)).trans
    (norm_qInt_prime_le hu)

/-- Strict contraction corollary: for `‖u - 1‖ < 1`, `p ∣ N`, and `¬ p ∣ a`,
`‖[N]_u / [a]_u‖ < 1`. -/
theorem norm_qInt_div_lt_one_of_dvd {u : K} (hu : ‖u - 1‖ < 1) {N a : ℕ} (hN : p ∣ N)
    (ha : ¬ p ∣ a) :
    ‖(∑ i ∈ Finset.range N, u ^ i) / (∑ i ∈ Finset.range a, u ^ i)‖ < 1 :=
  (norm_qInt_div_le_of_dvd hu hN ha).trans_lt <| max_lt
    (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    (pow_lt_one₀ (norm_nonneg _) hu (Nat.sub_ne_zero_of_lt hp.out.one_lt))

section ContinuousUnitBracket
variable [CompleteSpace K]

/-- On `ℤ_[p]ˣ`, `padicQBracket p u hu` takes values of norm `1`. -/
@[simp] theorem norm_padicQBracket_units_eq_one {u : K} (hu : ‖u - 1‖ < 1) (x : ℤ_[p]ˣ) :
    ‖padicQBracket p u hu (x : ℤ_[p])‖ = 1 := by
  have hx1 : ‖TauCeti.padicIntAlgebraMap p K (x : ℤ_[p])‖ = 1 := by
    rw [TauCeti.norm_padicIntAlgebraMap]; exact PadicInt.isUnit_iff.mp x.isUnit
  have hlt : ‖padicQBracket p u hu (x : ℤ_[p]) - TauCeti.padicIntAlgebraMap p K (x : ℤ_[p])‖ <
      ‖TauCeti.padicIntAlgebraMap p K (x : ℤ_[p])‖ :=
    ((norm_padicQBracket_sub_le hu (x : ℤ_[p])).trans_lt hu).trans_eq hx1.symm
  rw [show padicQBracket p u hu (x : ℤ_[p]) = TauCeti.padicIntAlgebraMap p K (x : ℤ_[p]) +
        (padicQBracket p u hu (x : ℤ_[p]) - TauCeti.padicIntAlgebraMap p K (x : ℤ_[p])) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hx1]

/-- Continuous Teichmüller $q$-angle-bracket contraction across all of `ℤ_[p]ˣ`: for `‖u - 1‖ < 1`
and `x : ℤ_[p]ˣ`, `‖ω(x)⁻¹ * [x]_u - 1‖ < 1`. -/
theorem norm_teichmullerUnit_inv_mul_padicQBracket_sub_one_lt_one {u : K} (hu : ‖u - 1‖ < 1)
    (x : ℤ_[p]ˣ) :
    ‖TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p x)⁻¹ : ℤ_[p]ˣ) *
        padicQBracket p u hu (x : ℤ_[p]) - 1‖ < 1 := by
  set ζinv : K := TauCeti.padicIntAlgebraMap p K ((teichmullerUnit p x)⁻¹ : ℤ_[p]ˣ)
  have hζ1 : ‖ζinv‖ ≤ 1 := TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le _
  have hsplit : ζinv * padicQBracket p u hu (x : ℤ_[p]) - 1 =
      (ζinv * TauCeti.padicIntAlgebraMap p K (x : ℤ_[p]) - 1) +
        ζinv * (padicQBracket p u hu (x : ℤ_[p]) - TauCeti.padicIntAlgebraMap p K (x : ℤ_[p])) :=
    by ring
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · have himg : ζinv * TauCeti.padicIntAlgebraMap p K (x : ℤ_[p]) - 1 =
        TauCeti.padicIntAlgebraMap p K
          ((((teichmullerUnit p x)⁻¹ * x : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
      simp only [ζinv, map_sub, Units.val_mul, map_mul, map_one]
    rw [himg, TauCeti.norm_padicIntAlgebraMap]
    exact (norm_teichmullerUnit_inv_mul_sub_one_le x).trans_lt
      (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
  · rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hζ1).trans
      (norm_padicQBracket_sub_le hu (x : ℤ_[p]))).trans_lt hu

end ContinuousUnitBracket

end QIntContraction

/-! ### 4. Concrete $3$-adic witnesses on `ℚ_[3]` and `ℂ_[3]` -/

section Witnesses

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma norm_four_sub_one_padicComplex_three : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℂ_[3]) - 1 = ((3 : ℕ) : ℂ_[3]) by norm_num,
    TauCeti.norm_natCast_eq_norm_padic (p := 3), Padic.norm_p]
  norm_num

/-- Positive `ℚ_[3]` cylinder-measure witness at `q = 4` on `1 + 3 ℤ_[3]`:
`I_{-4}(1_{1 + 3 ℤ_3}) = -4 / 13 ≠ 0`. -/
theorem fermionicQIntegral_clopenBallIndicator_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (clopenBallIndicator 3 ℚ_[3] 1 1) =
        -4 / 13 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (clopenBallIndicator 3 ℚ_[3] 1 1) ≠ 0 := by
  have h := (fermionicQIntegral_clopenBallIndicator (p := 3) (by decide)
    norm_four_sub_one_padic_three (a := 1) (n := 1) (by decide)).trans
      (by norm_num : (-(4 : ℚ_[3])) ^ 1 * ((1 + 4) / (1 + 4 ^ (3 ^ 1))) = -4 / 13)
  exact ⟨norm_four_sub_one_padic_three, h, by rw [h]; norm_num⟩

/-- Positive `ℂ_[3]` cylinder-measure witness at `q = 4` on `2 + 3 ℤ_[3]`:
`I_{-4}(1_{2 + 3 ℤ_3}) = 16 / 13` in `ℂ_[3]`. -/
theorem fermionicQIntegral_clopenBallIndicator_padicComplex_three :
    ∃ hq : ‖(4 : ℂ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq (clopenBallIndicator 3 ℂ_[3] 2 1) =
        16 / 13 :=
  ⟨norm_four_sub_one_padicComplex_three,
    (fermionicQIntegral_clopenBallIndicator (p := 3) (by decide)
      norm_four_sub_one_padicComplex_three (a := 2) (n := 1) (by decide)).trans
        (by norm_num : (-(4 : ℂ_[3])) ^ 2 * ((1 + 4) / (1 + 4 ^ (3 ^ 1))) = 16 / 13)⟩

/-- Quantitative `q → 1` perturbation witness in `ℚ_[3]` at `q = 4` on `1_{1 + 3 ℤ_3}`:
`‖I_{-4}(1_{1 + 3 ℤ_3}) - I_{-1}(1_{1 + 3 ℤ_3})‖ ≤ 1 / 3`. -/
theorem norm_fermionicQIntegral_sub_fermionicIntegral_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      ‖fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (clopenBallIndicator 3 ℚ_[3] 1 1) -
          fermionicIntegral 3 (by decide) (K := ℚ_[3]) (clopenBallIndicator 3 ℚ_[3] 1 1)‖ ≤
        1 / 3 := by
  refine ⟨norm_four_sub_one_padic_three, ?_⟩
  have hq3 : ‖(4 : ℚ_[3]) - 1‖ = 1 / 3 := by
    rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  exact (norm_fermionicQIntegral_sub_fermionicIntegral_le (p := 3) (by decide)
    norm_four_sub_one_padic_three (clopenBallIndicator 3 ℚ_[3] 1 1)).trans <| by
    rw [hq3]; exact mul_le_of_le_one_right (by positivity) (norm_clopenBallIndicator_le_one _ _ _)

/-- Concrete `ℚ_[3]` Teichmüller and $q$-angle-bracket witness at `a = 2`, `u = 4`:
`teichmullerUnit 3 2 = -1`, the untwisted $q$-integer `[2]_4 = 5` satisfies `‖[2]_4 - 1‖ = 1`,
whereas twisting by `ω(2)⁻¹ = -1` contracts `‖ω(2)⁻¹ * [2]_4 - 1‖ = 1 / 3 < 1`. -/
theorem teichmullerUnit_two_padic_three :
    let u2 := natUnitOfNotDvd 3 2 (by decide)
    teichmullerUnit 3 u2 = -1 ∧
      ‖(∑ i ∈ Finset.range 2, (4 : ℚ_[3]) ^ i) - 1‖ = 1 ∧
      ‖TauCeti.padicIntAlgebraMap 3 ℚ_[3] ((teichmullerUnit 3 u2)⁻¹ : ℤ_[3]ˣ) *
          (∑ i ∈ Finset.range 2, (4 : ℚ_[3]) ^ i) - 1‖ < 1 := by
  have hω : teichmullerUnit 3 (natUnitOfNotDvd 3 2 (by decide)) = -1 := by
    rw [teichmullerUnit_eq_iff]
    refine ⟨by norm_num, ?_⟩
    rw [Units.val_neg, Units.val_one, val_natUnitOfNotDvd, map_neg, map_one, map_natCast]
    decide
  have hraw : ‖(∑ i ∈ Finset.range 2, (4 : ℚ_[3]) ^ i) - 1‖ = 1 := by
    have hq2 : (∑ i ∈ Finset.range 2, (4 : ℚ_[3]) ^ i) - 1 = (4 : ℕ) := by
      norm_num [Finset.sum_range_succ]
    rw [hq2]
    exact_mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 4)).mpr (by decide)
  exact ⟨hω, hraw, norm_teichmuller_inv_mul_qInt_sub_one_lt_one (p := 3)
    norm_four_sub_one_padic_three (by decide)⟩

/-- Concrete `ℂ_[3]` $q$-bracket and $q$-integer ratio contraction witness at `u = 4`, `N = 6`,
`a = 2`: `ω(2)⁻¹ * [2]_4` lies in the open unit ball around `1` in `ℂ_[3]` and
`‖[6]_4 / [2]_4‖ ≤ 1 / 3 < 1`. -/
theorem norm_qInt_div_six_two_padicComplex_three :
    let u2 := natUnitOfNotDvd 3 2 (by decide)
    ‖TauCeti.padicIntAlgebraMap 3 ℂ_[3] ((teichmullerUnit 3 u2)⁻¹ : ℤ_[3]ˣ) *
        (∑ i ∈ Finset.range 2, (4 : ℂ_[3]) ^ i) - 1‖ < 1 ∧
      ‖(∑ i ∈ Finset.range 6, (4 : ℂ_[3]) ^ i) /
          (∑ i ∈ Finset.range 2, (4 : ℂ_[3]) ^ i)‖ ≤ 1 / 3 ∧
      ‖(∑ i ∈ Finset.range 6, (4 : ℂ_[3]) ^ i) /
          (∑ i ∈ Finset.range 2, (4 : ℂ_[3]) ^ i)‖ < 1 := by
  have hq3 : ‖(4 : ℂ_[3]) - 1‖ = 1 / 3 := by
    rw [show (4 : ℂ_[3]) - 1 = ((3 : ℕ) : ℂ_[3]) by norm_num,
      TauCeti.norm_natCast_eq_norm_padic (p := 3), Padic.norm_p]
    norm_num
  have hdiv := norm_qInt_div_le_of_dvd (p := 3) norm_four_sub_one_padicComplex_three
    (N := 6) (a := 2) (by decide) (by decide)
  rw [hq3] at hdiv
  refine ⟨norm_teichmuller_inv_mul_qInt_sub_one_lt_one (p := 3)
    norm_four_sub_one_padicComplex_three (by decide), hdiv.trans (by norm_num),
    norm_qInt_div_lt_one_of_dvd (p := 3) norm_four_sub_one_padicComplex_three (by decide)
      (by decide)⟩

end Witnesses

end PadicInt
