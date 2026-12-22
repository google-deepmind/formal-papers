/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.QVolkenborn
public import Mathlib.NumberTheory.Padics.Complex

import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Odd-$d$ $q$-Fermionic $p$-adic Distribution Law and Analytic $q$-Power Scaling

For an odd prime $p \neq 2$, an ultrametric normed field extension $K / \mathbb{Q}_p$, and a
complete ultrametric normed $K$-vector space $E$, this module establishes the odd-$d$ distribution
law and $q$-weight base-change identity for Kim's fermionic $p$-adic $q$-integral
(`PadicInt.fermionicQIntegral`) on $C(\mathbb{Z}_p, E)$, together with analytic $q$-power and
$q$-bracket scaling inside the $p$-adic exponential convergence disc `Padic.expRadius p`:
1. For every odd $d \in \mathbb{N}$ (including $p \mid d$) and $\lVert q - 1 \rVert < 1$, the
   extended fermionic sums at scale $d p^N$ converge to `fermionicQIntegral p hp2 q hq f`, yielding
   $I_{-q}(f) = \frac{1 + q}{1 + q^d} \sum_{j=0}^{d-1} (-q)^j I_{-q^d}(f(j + d \cdot))$ and
   sharpness counterexamples for every even $d$ (in particular $d = 2$).
2. For any $w$ with $\lVert w - 1 \rVert < 1$ and $\lVert q w - 1 \rVert < 1$, multiplying the
   integrand by the Mahler $q$-power $x \mapsto w^x$ shifts the integral parameter via
   $I_{-q}(w^{\cdot} \cdot f) = \frac{1 + q}{1 + q w} I_{-qw}(f)$.
3. Inside $\lVert 1 - q \rVert < r_p = p^{-1/(p-1)}$ over a complete ultrametric extension
   $K / \mathbb{Q}_p$, whenever $\lVert \alpha \rVert \lVert 1 - q \rVert < r_p$ one has
   $\lVert 1 - q^\alpha \rVert = \lVert \alpha \rVert \lVert 1 - q \rVert < r_p$,
   $\log_p(q^\alpha) = \alpha \log_p(q)$, $(q^\alpha)^z = q^{\alpha z}$ unconditionally in $z$,
   $(q^a)^\alpha = (q^\alpha)^a$, the bracket scaling
   $[a z]_{q^\alpha} = [a]_{q^\alpha} [z]_{(q^a)^\alpha}$, the $p \mid a$-safe shifted-quotient
   radius bound for $\frac{x + j}{a} + y$ against $(q^a)^\alpha$, and $\lVert 1 + q^z \rVert = 1$
   for odd $p \neq 2$.

## Main declarations

* `PadicInt.tendsto_fermionicQSum_mul_odd`, `PadicInt.fermionicQIntegral_distribution_odd`:
  block-scale convergence at $d p^N$ and odd-modulus $q$-fermionic distribution law for all odd
  $d \in \mathbb{N}$ (including $p \mid d$).
* `PadicInt.not_fermionicQIntegral_distribution_even`,
  `PadicInt.not_fermionicQIntegral_distribution_two`: sharpness counterexamples on constant $1$
  for every even $d$ (evaluating the distribution right-hand side to $(1 - q^d)/(1 + q^d) \neq 1$).
* `PadicInt.fermionicQIntegral_padicQPow_mul`, `PadicInt.fermionicQIntegral_qPow_mul`: $q$-weight
  base-change identities shifting $I_{-q}(w^{\cdot} f)$ to $\frac{1+q}{1+qw} I_{-qw}(f)$.
* `Padic.norm_one_sub_qPow_eq`, `Padic.norm_one_sub_qPow_lt_expRadius`, `Padic.qLog_qPow`,
  `Padic.qPow_qPow`, `Padic.qPow_pow_eq_qPow_natCast`, `Padic.qPow_pow_comm`,
  `Padic.qBracket_natCast_mul_qPow`, `Padic.norm_div_natCast_add_padicInt_mul_lt`,
  `Padic.norm_one_add_qPow_eq_one`, `Padic.one_add_qPow_ne_zero`: analytic $q$-power and
  $q$-bracket scaling inside `Padic.expRadius p`.

## References

* E. Cetin, M. Acikgoz, I. N. Cangul, S. Araci, *A note on the (h,q)-Zeta type function with
  weight alpha*, arXiv:1206.5299 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Topology

namespace PadicInt

/-! ### 1. Odd-$d$ $q$-fermionic distribution law and $q$-weight base change -/

section Helpers

private lemma sum_range_neg_pow_odd {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Odd M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 + a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 + a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow, sub_neg_eq_add],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

private lemma sum_range_neg_pow_even {A : Type*} [CommRing A] (a : A) {M : ℕ} (hM : Even M) :
    (1 + a) * ∑ ξ ∈ Finset.range M, (-a) ^ ξ = 1 - a ^ M := by
  rw [← show ∑ ξ ∈ Finset.range M, ((-a) ^ ξ - (-a) ^ (ξ + 1)) = 1 - a ^ M by
      rw [Finset.sum_range_sub' (fun ξ ↦ (-a) ^ ξ) M, pow_zero, hM.neg_pow],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ ↦ by rw [pow_succ']; ring

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ ξ ∈ Finset.range (m * n), g ξ =
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range n, g (r + m * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

private lemma one_add_pow_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : 1 + u ^ n ≠ 0 := by
  simpa only [zpow_natCast] using one_add_zpow_ne_zero hp2 hu n

private lemma norm_div_one_add_pow_eq_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {u : K} (hu : ‖u - 1‖ < 1)
    (n : ℕ) : ‖(1 + u) / (1 + u ^ n)‖ = 1 := by
  rw [norm_div, show ‖1 + u‖ = 1 by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hu 1,
    show ‖1 + u ^ n‖ = 1 by simpa only [zpow_natCast] using norm_one_add_zpow_eq_one hp2 hu n,
    div_one]

end Helpers

section OddDistribution
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- For every odd natural number `d` (including `p ∣ d`), the normalized alternating `q`-sums
over `Finset.range (d * p ^ N)` converge to `PadicInt.fermionicQIntegral p hp2 q hq f`. -/
theorem tendsto_fermionicQSum_mul_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) (f : C(ℤ_[p], E)) :
    Tendsto (fun N ↦ ((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p]))
      atTop (𝓝 (fermionicQIntegral p hp2 q hq f)) := by
  have hdiff : Tendsto (fun N ↦
      (((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p])) -
        fermionicQSum p q f N) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
    refine ⟨N₀, fun N hN ↦ ?_⟩; set M := p ^ N
    have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
    have hsplit : ∑ ξ ∈ Finset.range (d * M), (-q) ^ ξ • f (ξ : ℤ_[p]) =
        ∑ r ∈ Finset.range M, ∑ l ∈ Finset.range d,
          (-q) ^ (r + M * l) • f ((r + M * l : ℕ) : ℤ_[p]) := by
      rw [mul_comm d M, sum_range_mul_split _ M d]
    have hinner : ∑ r ∈ Finset.range M, ∑ l ∈ Finset.range d, (-q) ^ (r + M * l) • f (r : ℤ_[p]) =
        (∑ l ∈ Finset.range d, (-(q ^ M)) ^ l) •
          ∑ r ∈ Finset.range M, (-q) ^ r • f (r : ℤ_[p]) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [pow_add, pow_mul, hoddM.neg_pow, mul_comm ((-q) ^ r), smul_smul]
    have hcoeff : ((1 + q) / (1 + q ^ (d * M))) * ∑ l ∈ Finset.range d, (-(q ^ M)) ^ l =
        (1 + q) / (1 + q ^ M) := by
      rw [show ∑ l ∈ Finset.range d, (-(q ^ M)) ^ l = (1 + q ^ (d * M)) / (1 + q ^ M) from
          (eq_div_iff (one_add_pow_ne_zero hp2 hq M)).mpr (by
            rw [mul_comm, sum_range_neg_pow_odd (q ^ M) hd, ← pow_mul, mul_comm M d]),
        div_mul_div_cancel₀ (one_add_pow_ne_zero hp2 hq (d * M))]
    have hsub : (((1 + q) / (1 + q ^ (d * M))) •
          ∑ ξ ∈ Finset.range (d * M), (-q) ^ ξ • f (ξ : ℤ_[p])) - fermionicQSum p q f N =
        ((1 + q) / (1 + q ^ (d * M))) • ∑ r ∈ Finset.range M, ∑ l ∈ Finset.range d,
          (-q) ^ (r + M * l) • (f ((r + M * l : ℕ) : ℤ_[p]) - f (r : ℤ_[p])) := by
      rw [fermionicQSum_def, ← hcoeff, ← smul_smul, ← hinner, hsplit, ← smul_sub,
        ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ (smul_sub _ _ _).symm
    rw [dist_zero_right, hsub, norm_smul, norm_div_one_add_pow_eq_one hp2 hq (d * M), one_mul]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun l _ ↦ ?_
      ).trans_lt (half_lt_self hε)
    rw [norm_smul, norm_pow, norm_neg, norm_eq_one_of_norm_sub_one_lt_one hq, one_pow, one_mul,
      ← dist_eq_norm]
    refine (hδf ?_).le
    rw [dist_eq_norm, show ((r + M * l : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
        (p : ℤ_[p]) ^ N * (l : ℤ_[p]) by push_cast [M]; ring, norm_mul, PadicInt.norm_p_pow]
    have hle : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(N₀ : ℤ)) :=
      zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega)
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _)
      (PadicInt.norm_le_one _)).trans hle).trans_lt hN₀
  simpa only [zero_add, sub_add_cancel] using hdiff.add (tendsto_fermionicQSum hp2 hq f)

/-- **Odd-$d$ $q$-fermionic distribution relation**: for every odd `d : ℕ` (including `p ∣ d`),
`I_{-q}(f) = ((1 + q) / (1 + q ^ d)) • ∑ j < d, (-q) ^ j • I_{-q^d}(f(j + d * ·))`. -/
theorem fermionicQIntegral_distribution_odd (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {d : ℕ}
    (hd : Odd d) {hqd : ‖q ^ d - 1‖ < 1} (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q hq f = ((1 + q) / (1 + q ^ d)) • ∑ j ∈ Finset.range d,
      (-q) ^ j • fermionicQIntegral p hp2 (q ^ d) hqd
        (f.comp ⟨fun x ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  let fj : ℕ → C(ℤ_[p], E) := fun j ↦
    f.comp ⟨fun x ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩
  have hterm : ∀ N : ℕ, ((1 + q) / (1 + q ^ (d * p ^ N))) •
        ∑ ξ ∈ Finset.range (d * p ^ N), (-q) ^ ξ • f (ξ : ℤ_[p]) =
      ((1 + q) / (1 + q ^ d)) • ∑ j ∈ Finset.range d,
        (-q) ^ j • fermionicQSum p (q ^ d) (fj j) N := fun N ↦ by
    have h1 : 1 + q ^ d ≠ 0 := one_add_pow_ne_zero hp2 hq d
    have hpref : ((1 + q) / (1 + q ^ d)) * ((1 + q ^ d) / (1 + (q ^ d) ^ (p ^ N))) =
        (1 + q) / (1 + q ^ (d * p ^ N)) := by
      rw [div_mul_div_cancel₀ h1, ← pow_mul]
    have hpull : ∀ j ∈ Finset.range d, ((1 + q) / (1 + q ^ d)) • ((-q) ^ j •
          fermionicQSum p (q ^ d) (fj j) N) =
        ((1 + q) / (1 + q ^ (d * p ^ N))) • ∑ k ∈ Finset.range (p ^ N),
          (-q) ^ j • ((-(q ^ d)) ^ k • fj j (k : ℤ_[p])) := fun j _ ↦ by
      rw [fermionicQSum_def, smul_comm ((-q) ^ j), smul_smul, hpref, Finset.smul_sum,
        Finset.smul_sum]
    conv_rhs => rw [Finset.smul_sum, Finset.sum_congr rfl hpull, ← Finset.smul_sum]
    congr 1; rw [sum_range_mul_split _ d (p ^ N)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [fj, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_mul]
    rw [pow_add, pow_mul, hd.neg_pow, smul_smul]
  exact tendsto_nhds_unique (tendsto_fermionicQSum_mul_odd hp2 hq hd f)
    (((tendsto_finsetSum (Finset.range d) fun j _ ↦
      (tendsto_fermionicQSum hp2 hqd (fj j)).const_smul ((-q) ^ j)).const_smul
      ((1 + q) / (1 + q ^ d))).congr fun N ↦ (hterm N).symm)

end OddDistribution

section EvenSharpness
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- On the constant function `1`, the even-`d` distribution right-hand side evaluates to
`(1 - q ^ d) / (1 + q ^ d)`. -/
theorem fermionicQIntegral_distribution_even_const (hp2 : p ≠ 2) {q : K}
    {d : ℕ} (hd : Even d) {hqd : ‖q ^ d - 1‖ < 1} :
    ((1 + q) / (1 + q ^ d)) • ∑ j ∈ Finset.range d, (-q) ^ j •
        fermionicQIntegral p hp2 (q ^ d) hqd
          ((ContinuousMap.const ℤ_[p] (1 : K)).comp
            ⟨fun x ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) =
      (1 - q ^ d) / (1 + q ^ d) := by
  have hcomp : ∀ j : ℕ, (ContinuousMap.const ℤ_[p] (1 : K)).comp
      ⟨fun x ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩ = ContinuousMap.const ℤ_[p] (1 : K) :=
    fun _ ↦ by ext; rfl
  simp only [hcomp, fermionicQIntegral_const, smul_eq_mul, mul_one, div_mul_eq_mul_div,
    sum_range_neg_pow_even q hd]

/-- Sharpness counterexample for every even `d`: on the constant `1 : C(ℤ_[p], K)`, the LHS of
the distribution formula equals `1` while the RHS equals `(1 - q ^ d) / (1 + q ^ d) ≠ 1`. -/
theorem not_fermionicQIntegral_distribution_even (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {d : ℕ} (hd : Even d) {hqd : ‖q ^ d - 1‖ < 1} :
    fermionicQIntegral p hp2 q hq (ContinuousMap.const ℤ_[p] (1 : K)) ≠
      ((1 + q) / (1 + q ^ d)) • ∑ j ∈ Finset.range d, (-q) ^ j •
        fermionicQIntegral p hp2 (q ^ d) hqd
          ((ContinuousMap.const ℤ_[p] (1 : K)).comp
            ⟨fun x ↦ (j : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  rw [fermionicQIntegral_const, fermionicQIntegral_distribution_even_const hp2 hd]
  intro heq
  have h1qd : 1 + q ^ d ≠ 0 := one_add_pow_ne_zero hp2 hq d
  have hmul : 1 + q ^ d = 1 - q ^ d := by simpa only [one_mul] using (eq_div_iff h1qd).mp heq
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hq0 : q ^ d ≠ 0 := pow_ne_zero d (ne_zero_of_norm_sub_one_lt_one hq)
  exact mul_ne_zero h2 hq0 (by linear_combination hmul)

/-- Sharpness counterexample at `d = 2`: on the constant `1`, the distribution formula fails
(`LHS = 1 ≠ (1 - q ^ 2) / (1 + q ^ 2) = RHS`). -/
theorem not_fermionicQIntegral_distribution_two (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {hq2 : ‖q ^ 2 - 1‖ < 1} :
    fermionicQIntegral p hp2 q hq (ContinuousMap.const ℤ_[p] (1 : K)) ≠
      ((1 + q) / (1 + q ^ 2)) • ∑ j ∈ Finset.range 2, (-q) ^ j •
        fermionicQIntegral p hp2 (q ^ 2) hq2
          ((ContinuousMap.const ℤ_[p] (1 : K)).comp
            ⟨fun x ↦ (j : ℤ_[p]) + (2 : ℤ_[p]) * x, by fun_prop⟩) := by
  simpa only [Nat.cast_ofNat] using
    not_fermionicQIntegral_distribution_even hp2 hq (d := 2) ⟨1, rfl⟩ (hqd := hq2)

end EvenSharpness

section WeightBaseChange
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- **$q$-weight base change**: multiplying `f : C(ℤ_[p], E)` by the Mahler $q$-power
`padicQPow p w hw` shifts the integral parameter from `q` to `q * w`:
`I_{-q}(w ^ · • f) = ((1 + q) / (1 + q * w)) • I_{-qw}(f)`. -/
theorem fermionicQIntegral_padicQPow_mul (hp2 : p ≠ 2) {q w : K} (hq : ‖q - 1‖ < 1)
    (hw : ‖w - 1‖ < 1) {hqw : ‖q * w - 1‖ < 1} (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q hq
        ⟨fun x ↦ padicQPow p w hw x • f x, (padicQPow p w hw).continuous.smul f.continuous⟩ =
      ((1 + q) / (1 + q * w)) • fermionicQIntegral p hp2 (q * w) hqw f := by
  let g : C(ℤ_[p], E) :=
    ⟨fun x ↦ padicQPow p w hw x • f x, (padicQPow p w hw).continuous.smul f.continuous⟩
  have htwo : (1 + 1 : K) ≠ 0 := by
    simpa only [one_add_one_eq_two] using
      norm_ne_zero_iff.mp (by rw [norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  have hrat0 : Tendsto (fun N ↦ (1 + (q * w) ^ (p ^ N)) / (1 + q ^ (p ^ N)))
      atTop (𝓝 ((1 + 1 : K) / (1 + 1))) :=
    (((tendsto_const_nhds (x := (1 : K))).add (tendsto_pow_pow_prime (p := p) hqw)).div
      ((tendsto_const_nhds (x := (1 : K))).add (tendsto_pow_pow_prime (p := p) hq)) htwo).congr
      fun _ ↦ rfl
  have hratio : Tendsto (fun N ↦ (1 + (q * w) ^ (p ^ N)) / (1 + q ^ (p ^ N))) atTop (𝓝 (1 : K)) :=
    by simpa only [div_self htwo] using hrat0
  have hprod : Tendsto (fun N ↦ ((1 + (q * w) ^ (p ^ N)) / (1 + q ^ (p ^ N))) •
        (((1 + q) / (1 + q * w)) • fermionicQSum p (q * w) f N))
      atTop (𝓝 (((1 + q) / (1 + q * w)) • fermionicQIntegral p hp2 (q * w) hqw f)) := by
    simpa only [one_smul] using
      hratio.smul ((tendsto_fermionicQSum hp2 hqw f).const_smul ((1 + q) / (1 + q * w)))
  refine tendsto_nhds_unique (tendsto_fermionicQSum hp2 hq g) (hprod.congr fun N ↦ ?_)
  have h1qw : 1 + q * w ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hqw 1
  have h1qwN : 1 + (q * w) ^ (p ^ N) ≠ 0 := one_add_pow_ne_zero hp2 hqw (p ^ N)
  simp only [g, fermionicQSum_def, ContinuousMap.coe_mk, smul_smul]
  rw [show (((1 + (q * w) ^ (p ^ N)) / (1 + q ^ (p ^ N))) *
      (((1 + q) / (1 + q * w)) * ((1 + q * w) / (1 + (q * w) ^ (p ^ N))))) =
      (1 + q) / (1 + q ^ (p ^ N)) by
    rw [div_mul_div_cancel₀ h1qw, mul_comm ((1 + (q * w) ^ (p ^ N)) / (1 + q ^ (p ^ N))),
      div_mul_div_cancel₀ h1qwN]]
  congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [padicQPow_natCast]; congr 2; rw [show -(q * w) = -q * w by ring, mul_pow]

end WeightBaseChange

end PadicInt

/-! ### 2. Analytic $q$-power and $q$-bracket weight scaling inside `expRadius p` -/

namespace Padic

section AnalyticQPowScaling
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Exact ultrametric distance `‖1 - qPow q α‖ = ‖α‖ * ‖1 - q‖` inside `expRadius p`. -/
theorem norm_one_sub_qPow_eq {q α : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) : ‖1 - qPow q α‖ = ‖α‖ * ‖1 - q‖ := by
  have hlog : ‖α * qLog q‖ < expRadius p := by rwa [norm_mul, norm_qLog_eq hq]
  rw [norm_sub_rev, qPow_def, norm_exp_sub_one_eq hlog, norm_mul, norm_qLog_eq hq]

/-- Closure of `‖1 - u‖ < expRadius p` under analytic powers `qPow q α`. -/
theorem norm_one_sub_qPow_lt_expRadius {q α : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) : ‖1 - qPow q α‖ < expRadius p := by
  rwa [norm_one_sub_qPow_eq hq hα]

/-- Logarithm power law `qLog (qPow q α) = α * qLog q` inside `expRadius p`. -/
theorem qLog_qPow {q α : K} (hq : ‖1 - q‖ < expRadius p) (hα : ‖α‖ * ‖1 - q‖ < expRadius p) :
    qLog (qPow q α) = α * qLog q := by
  have hqα : ‖1 - qPow q α‖ < expRadius p := norm_one_sub_qPow_lt_expRadius hq hα
  exact exp_injOn (p := p) ((norm_qLog_eq hqα).trans_lt hqα)
    (by rwa [norm_mul, norm_qLog_eq hq]) ((exp_qLog hqα).trans rfl)

/-- Unconditional exponent multiplication law `qPow (qPow q α) z = qPow q (α * z)` for all
`z : K`. -/
theorem qPow_qPow {q α : K} (hq : ‖1 - q‖ < expRadius p) (hα : ‖α‖ * ‖1 - q‖ < expRadius p)
    (z : K) : qPow (qPow q α) z = qPow q (α * z) := by
  rw [qPow_def (qPow q α) z, qLog_qPow hq hα, mul_left_comm, ← mul_assoc, ← qPow_def]

/-- Analytic commutation `qPow (q ^ a) α = qPow (qPow q α) (a : K)` for every `a : ℕ`. -/
theorem qPow_pow_eq_qPow_natCast {q α : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) (a : ℕ) : qPow (q ^ a) α = qPow (qPow q α) (a : K) := by
  rw [qPow_pow_left hq a α, mul_comm (a : K) α, qPow_qPow hq hα (a : K)]

/-- Power commutation `qPow (q ^ a) α = (qPow q α) ^ a` for every `a : ℕ`. -/
theorem qPow_pow_comm {q α : K} (hq : ‖1 - q‖ < expRadius p) (hα : ‖α‖ * ‖1 - q‖ < expRadius p)
    (a : ℕ) : qPow (q ^ a) α = (qPow q α) ^ a := by
  rw [qPow_pow_eq_qPow_natCast hq hα a, qPow_natCast (norm_one_sub_qPow_lt_expRadius hq hα) a]

/-- Unconditional $q$-bracket scaling identity at weight `qPow q α`:
`qBracket (qPow q α) ((a : K) * z) = QAnalogue.qInt (qPow q α) a * qBracket (qPow (q ^ a) α) z`. -/
theorem qBracket_natCast_mul_qPow {q α : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) (a : ℕ) (z : K) :
    qBracket (qPow q α) ((a : K) * z) =
      QAnalogue.qInt (qPow q α) a * qBracket (qPow (q ^ a) α) z := by
  rw [qBracket_natCast_mul (norm_one_sub_qPow_lt_expRadius hq hα) a z, qPow_pow_comm hq hα a]

/-- Exact ultrametric scaling `‖1 - qPow (q ^ a) α‖ = ‖(a : K)‖ * ‖1 - qPow q α‖` for `a : ℕ`. -/
theorem norm_one_sub_qPow_pow_eq {q α : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) (a : ℕ) :
    ‖1 - qPow (q ^ a) α‖ = ‖(a : K)‖ * ‖1 - qPow q α‖ := by
  have hqa : ‖1 - q ^ a‖ < expRadius p := norm_one_sub_pow_lt_expRadius hq a
  have hαqa : ‖α‖ * ‖1 - q ^ a‖ < expRadius p := by
    rw [norm_one_sub_pow_eq hq a, mul_left_comm]
    exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (IsUltrametricDist.norm_natCast_le_one K a)).trans_lt hα
  rw [norm_one_sub_qPow_eq hqa hαqa, norm_one_sub_pow_eq hq a, norm_one_sub_qPow_eq hq hα,
    mul_left_comm]

/-- Shifted-quotient convergence radius bound: for `1 ≤ a` (including `p ∣ a`),
`‖(x + j) / a + y‖ * ‖1 - qPow (q ^ a) α‖ < expRadius p` whenever
`‖x‖ * ‖1 - qPow q α‖ < expRadius p`, because `‖(a : K)‖` cancels division by `(a : K)`. -/
theorem norm_div_natCast_add_padicInt_mul_lt {q α x : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) (hx : ‖x‖ * ‖1 - qPow q α‖ < expRadius p)
    {a : ℕ} (ha : 1 ≤ a) (j : ℕ) (y : ℤ_[p]) :
    ‖(x + (j : K)) / (a : K) + algebraMap ℚ_[p] K (y : ℚ_[p])‖ * ‖1 - qPow (q ^ a) α‖ <
      expRadius p := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hna0 : ‖(a : K)‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  rw [norm_one_sub_qPow_pow_eq hq hα a, ← mul_assoc,
    show (x + (j : K)) / (a : K) + algebraMap ℚ_[p] K (y : ℚ_[p]) =
      (x + ((j : K) + (a : K) * algebraMap ℚ_[p] K (y : ℚ_[p]))) / (a : K) by
      field_simp [ha0]; ring,
    norm_div, div_mul_cancel₀ _ hna0]
  have hy_le : ‖algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap', PadicInt.norm_coe]; exact PadicInt.norm_le_one y
  have hw_le : ‖(j : K) + (a : K) * algebraMap ℚ_[p] K (y : ℚ_[p])‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (IsUltrametricDist.norm_natCast_le_one K j)
      (by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one K a)).trans hy_le))
  have hx_le : ‖x + ((j : K) + (a : K) * algebraMap ℚ_[p] K (y : ℚ_[p]))‖ ≤ max ‖x‖ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left _ _)
      (hw_le.trans (le_max_right _ _)))
  refine (mul_le_mul_of_nonneg_right hx_le (norm_nonneg _)).trans_lt ?_
  rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
  exact max_lt hx (norm_one_sub_qPow_lt_expRadius hq hα)

/-- Continuity of `y ↦ qPow q (α * algebraMap ℚ_[p] K (y : ℚ_[p]))` on `ℤ_[p]` whenever
`‖1 - q‖ < expRadius p` and `‖α‖ * ‖1 - q‖ < expRadius p`. -/
theorem continuous_qPow_mul_padicInt {q α : K} (hq : ‖1 - q‖ < expRadius p)
    (hα : ‖α‖ * ‖1 - q‖ < expRadius p) :
    Continuous fun y : ℤ_[p] ↦ qPow q (α * algebraMap ℚ_[p] K (y : ℚ_[p])) := by
  have hqα : ‖1 - qPow q α‖ < expRadius p := norm_one_sub_qPow_lt_expRadius hq hα
  have hrew : (fun y : ℤ_[p] ↦ qPow q (α * algebraMap ℚ_[p] K (y : ℚ_[p]))) =
      fun y : ℤ_[p] ↦ PadicInt.padicQPow p (qPow q α)
        (by rw [norm_sub_rev]; exact hqα.trans expRadius_lt_one) y := by
    ext y; rw [← qPow_qPow hq hα (algebraMap ℚ_[p] K (y : ℚ_[p])), qPow_eq_padicQPow hqα y]
  rw [hrew]; exact (PadicInt.padicQPow p (qPow q α) _).continuous

/-- For odd primes `p ≠ 2`, `‖1 + qPow q z‖ = 1` whenever `‖1 - q‖ < expRadius p` and
`‖z‖ * ‖1 - q‖ < expRadius p`. -/
theorem norm_one_add_qPow_eq_one (hp2 : p ≠ 2) {q z : K} (hq : ‖1 - q‖ < expRadius p)
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) : ‖1 + qPow q z‖ = 1 := by
  have hlt : ‖qPow q z - 1‖ < 1 := by
    rw [norm_sub_rev]; exact (norm_one_sub_qPow_lt_expRadius hq hz).trans expRadius_lt_one
  simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hlt 1

/-- For odd primes `p ≠ 2`, `1 + qPow q z ≠ 0` whenever `‖1 - q‖ < expRadius p` and
`‖z‖ * ‖1 - q‖ < expRadius p`. -/
theorem one_add_qPow_ne_zero (hp2 : p ≠ 2) {q z : K} (hq : ‖1 - q‖ < expRadius p)
    (hz : ‖z‖ * ‖1 - q‖ < expRadius p) : 1 + qPow q z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_one_add_qPow_eq_one hp2 hq hz]; exact one_ne_zero)

end AnalyticQPowScaling

end Padic

namespace PadicInt

section AnalyticWeightBridge
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Analytic $q$-power weight base change inside `Padic.expRadius p`:
`I_{-q}(w ^ (α ·) • f) = ((1 + q) / (1 + q * w ^ α)) • I_{-q w^α}(f)`. -/
theorem fermionicQIntegral_qPow_mul (hp2 : p ≠ 2) {q w α : K} (hq : ‖q - 1‖ < 1)
    (hw : ‖1 - w‖ < Padic.expRadius p) (hα : ‖α‖ * ‖1 - w‖ < Padic.expRadius p)
    {hqw : ‖q * Padic.qPow w α - 1‖ < 1} (f : C(ℤ_[p], E)) :
    fermionicQIntegral p hp2 q hq
        ⟨fun x ↦ Padic.qPow w (α * algebraMap ℚ_[p] K (x : ℚ_[p])) • f x,
          (Padic.continuous_qPow_mul_padicInt hw hα).smul f.continuous⟩ =
      ((1 + q) / (1 + q * Padic.qPow w α)) •
        fermionicQIntegral p hp2 (q * Padic.qPow w α) hqw f := by
  have hwα1 : ‖Padic.qPow w α - 1‖ < 1 := by
    rw [norm_sub_rev]
    exact (Padic.norm_one_sub_qPow_lt_expRadius hw hα).trans Padic.expRadius_lt_one
  have hcongr :
      (⟨fun x ↦ Padic.qPow w (α * algebraMap ℚ_[p] K (x : ℚ_[p])) • f x,
          (Padic.continuous_qPow_mul_padicInt hw hα).smul f.continuous⟩ : C(ℤ_[p], E)) =
        ⟨fun x ↦ padicQPow p (Padic.qPow w α) hwα1 x • f x,
          (padicQPow p (Padic.qPow w α) hwα1).continuous.smul f.continuous⟩ :=
    ContinuousMap.ext fun x ↦ by
      simp only [ContinuousMap.coe_mk]
      rw [← Padic.qPow_qPow hw hα (algebraMap ℚ_[p] K (x : ℚ_[p])),
        Padic.qPow_eq_padicQPow (Padic.norm_one_sub_qPow_lt_expRadius hw hα) x]
  rw [hcongr]
  exact fermionicQIntegral_padicQPow_mul hp2 hq hwα1 (hqw := hqw) f

end AnalyticWeightBridge

/-! ### 3. Concrete `ℚ_[3]` and `ℂ_[3]` witnesses -/

section Witnesses

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma norm_one_sub_four_padicComplex_three : ‖(1 : ℂ_[3]) - 4‖ < Padic.expRadius 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ :=
    (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
      (by simpa using Padic.norm_p (p := 3))
  rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, h3]
  exact Padic.inv_lt_expRadius (p := 3) (by decide)

/-- Positive `ℚ_[3]` distribution witness at `d = 3` (`p ∣ d`) and `q = 4`:
both sides of `fermionicQIntegral_distribution_odd` on `padicQPow 3 (4 : ℚ_[3])` evaluate to
`5 / 17`. -/
theorem fermionicQIntegral_distribution_three_padic_three :
    ∃ (hq : ‖(4 : ℚ_[3]) - 1‖ < 1) (hq3 : ‖(4 : ℚ_[3]) ^ 3 - 1‖ < 1),
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (padicQPow 3 (4 : ℚ_[3]) hq) = 5 / 17 ∧
      ((1 + (4 : ℚ_[3])) / (1 + 4 ^ 3)) • ∑ j ∈ Finset.range 3, (-4 : ℚ_[3]) ^ j •
        fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 3) hq3
          ((padicQPow 3 (4 : ℚ_[3]) hq).comp
            ⟨fun x ↦ (j : ℤ_[3]) + ((3 : ℕ) : ℤ_[3]) * x, by fun_prop⟩) = 5 / 17 := by
  have hq := norm_four_sub_one_padic_three
  have hq3 : ‖(4 : ℚ_[3]) ^ 3 - 1‖ < 1 := by
    simpa only [zpow_ofNat] using norm_zpow_sub_one_lt_one hq 3
  have hlhs : fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (padicQPow 3 (4 : ℚ_[3]) hq) =
      5 / 17 :=
    (fermionicQIntegral_padicQPow (p := 3) (by decide) hq hq).trans (by norm_num)
  have hrhs : ((1 + (4 : ℚ_[3])) / (1 + 4 ^ 3)) • ∑ j ∈ Finset.range 3, (-4 : ℚ_[3]) ^ j •
        fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 3) hq3
          ((padicQPow 3 (4 : ℚ_[3]) hq).comp
            ⟨fun x ↦ (j : ℤ_[3]) + ((3 : ℕ) : ℤ_[3]) * x, by fun_prop⟩) = 5 / 17 := by
    rw [← fermionicQIntegral_distribution_odd (p := 3) (by decide) hq (d := 3) (by decide)
      (hqd := hq3) (padicQPow 3 (4 : ℚ_[3]) hq), hlhs]
  exact ⟨hq, hq3, hlhs, hrhs⟩

/-- Positive `ℚ_[3]` $q$-weight base-change witness at `q = w = 4`:
`I_{-4}(4^· * [·]_4) = -16 / 221`. -/
theorem fermionicQIntegral_padicQPow_mul_padic_three :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
          ⟨fun x ↦ padicQPow 3 (4 : ℚ_[3]) hq x • padicQBracket 3 (4 : ℚ_[3]) hq x,
            (padicQPow 3 (4 : ℚ_[3]) hq).continuous.smul
              (padicQBracket 3 (4 : ℚ_[3]) hq).continuous⟩ = -16 / 221 := by
  have hq := norm_four_sub_one_padic_three
  have hq2 : ‖(4 : ℚ_[3]) * 4 - 1‖ < 1 := norm_mul_sub_one_lt_one hq hq
  refine ⟨hq, ?_⟩
  rw [fermionicQIntegral_padicQPow_mul (p := 3) (by decide) hq hq (hqw := hq2)
      (padicQBracket 3 (4 : ℚ_[3]) hq),
    fermionicQIntegral_padicQBracket (p := 3) (by decide) hq2 hq, smul_eq_mul]
  norm_num

/-- Sharpness witness in `ℚ_[3]` at `d = 2` and `q = 4`: on constant `1`, LHS equals `1` while
the distribution RHS equals `-15 / 17 ≠ 1`. -/
theorem not_fermionicQIntegral_distribution_two_padic_three :
    ∃ (hq : ‖(4 : ℚ_[3]) - 1‖ < 1) (hq2 : ‖(4 : ℚ_[3]) ^ 2 - 1‖ < 1),
      let c1 : C(ℤ_[3], ℚ_[3]) := ContinuousMap.const ℤ_[3] (1 : ℚ_[3])
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq c1 = 1 ∧
      ((1 + (4 : ℚ_[3])) / (1 + 4 ^ 2)) • ∑ j ∈ Finset.range 2, (-4 : ℚ_[3]) ^ j •
        fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) hq2
          (c1.comp ⟨fun x ↦ (j : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩) = -15 / 17 ∧
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq c1 ≠
        ((1 + (4 : ℚ_[3])) / (1 + 4 ^ 2)) • ∑ j ∈ Finset.range 2, (-4 : ℚ_[3]) ^ j •
          fermionicQIntegral 3 (by decide) ((4 : ℚ_[3]) ^ 2) hq2
            (c1.comp ⟨fun x ↦ (j : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩) := by
  have hq := norm_four_sub_one_padic_three
  have hq2 : ‖(4 : ℚ_[3]) ^ 2 - 1‖ < 1 := by
    simpa only [zpow_ofNat] using norm_zpow_sub_one_lt_one hq 2
  refine ⟨hq, hq2, fermionicQIntegral_const (p := 3) (by decide) hq 1, ?_,
    not_fermionicQIntegral_distribution_two (p := 3) (by decide) hq (hq2 := hq2)⟩
  simpa only [Nat.cast_ofNat] using (fermionicQIntegral_distribution_even_const (p := 3)
    (by decide) (d := 2) ⟨1, rfl⟩ (hqd := hq2)).trans (by norm_num)

/-- Positive `ℂ_[3]` distribution witness at `d = 3` (`p ∣ d`) and `q = 4`:
both sides evaluate to `5 / 17` over `ℂ_[3]`. -/
theorem fermionicQIntegral_distribution_three_padicComplex_three :
    ∃ (hq : ‖(4 : ℂ_[3]) - 1‖ < 1) (hq3 : ‖(4 : ℂ_[3]) ^ 3 - 1‖ < 1),
      fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq (padicQPow 3 (4 : ℂ_[3]) hq) = 5 / 17 ∧
      ((1 + (4 : ℂ_[3])) / (1 + 4 ^ 3)) • ∑ j ∈ Finset.range 3, (-4 : ℂ_[3]) ^ j •
        fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ 3) hq3
          ((padicQPow 3 (4 : ℂ_[3]) hq).comp
            ⟨fun x ↦ (j : ℤ_[3]) + ((3 : ℕ) : ℤ_[3]) * x, by fun_prop⟩) = 5 / 17 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hq : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
    rw [norm_sub_rev]; exact norm_one_sub_four_padicComplex_three.trans Padic.expRadius_lt_one
  have hq3 : ‖(4 : ℂ_[3]) ^ 3 - 1‖ < 1 := by
    simpa only [zpow_ofNat] using norm_zpow_sub_one_lt_one hq 3
  have hlhs : fermionicQIntegral 3 (by decide) (4 : ℂ_[3]) hq (padicQPow 3 (4 : ℂ_[3]) hq) =
      5 / 17 :=
    (fermionicQIntegral_padicQPow (p := 3) (by decide) hq hq).trans (by norm_num)
  have hrhs : ((1 + (4 : ℂ_[3])) / (1 + 4 ^ 3)) • ∑ j ∈ Finset.range 3, (-4 : ℂ_[3]) ^ j •
        fermionicQIntegral 3 (by decide) ((4 : ℂ_[3]) ^ 3) hq3
          ((padicQPow 3 (4 : ℂ_[3]) hq).comp
            ⟨fun x ↦ (j : ℤ_[3]) + ((3 : ℕ) : ℤ_[3]) * x, by fun_prop⟩) = 5 / 17 := by
    rw [← fermionicQIntegral_distribution_odd (p := 3) (by decide) hq (d := 3) (by decide)
      (hqd := hq3) (padicQPow 3 (4 : ℂ_[3]) hq), hlhs]
  exact ⟨hq, hq3, hlhs, hrhs⟩

end Witnesses

end PadicInt

namespace Padic

section Witnesses

/-- Concrete `ℂ_[3]` analytic $q$-power scaling witness at `q = 4`, `α = 1 / 2`, and `a = 3`
(`p ∣ a`): exact distance `‖1 - 4^(1/2)‖ = 1/3`, unit shifted norm `‖1 + 4^(1/2)‖ = 1`,
unconditional `qBracket` scaling at `3 * z`, and `p ∣ a`-safe radius bound even when
`‖(1 + 1) / 3‖ = 3 > 1`. -/
theorem qPow_scaling_padicComplex_three (z : ℂ_[3]) :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ‖1 - qPow (4 : ℂ_[3]) (1 / 2 : ℂ_[3])‖ = (3 : ℝ)⁻¹ ∧
      ‖1 + qPow (4 : ℂ_[3]) (1 / 2 : ℂ_[3])‖ = 1 ∧
      qBracket (qPow (4 : ℂ_[3]) (1 / 2 : ℂ_[3])) ((3 : ℂ_[3]) * z) =
        QAnalogue.qInt (qPow (4 : ℂ_[3]) (1 / 2 : ℂ_[3])) 3 *
          qBracket (qPow ((4 : ℂ_[3]) ^ 3) (1 / 2 : ℂ_[3])) z ∧
      ‖((1 : ℂ_[3]) + 1) / (3 : ℂ_[3])‖ = 3 ∧
      ‖((1 : ℂ_[3]) + 1) / (3 : ℂ_[3]) + algebraMap ℚ_[3] ℂ_[3] (0 : ℚ_[3])‖ *
        ‖1 - qPow ((4 : ℂ_[3]) ^ 3) (1 / 2 : ℂ_[3])‖ < expRadius 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3 : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ :=
    (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
      (by simpa using Padic.norm_p (p := 3))
  have h2 : ‖(2 : ℂ_[3])‖ = 1 := PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)
  have hq4 : ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
    rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, h3]
    exact inv_lt_expRadius (p := 3) (by decide)
  have hhalf : ‖(1 / 2 : ℂ_[3])‖ = 1 := by
    rw [one_div, norm_inv, h2, inv_one]
  have hα : ‖(1 / 2 : ℂ_[3])‖ * ‖(1 : ℂ_[3]) - 4‖ < expRadius 3 := by
    rwa [hhalf, one_mul]
  have hq4_norm : ‖(1 : ℂ_[3]) - 4‖ = (3 : ℝ)⁻¹ := by
    rw [show (1 : ℂ_[3]) - 4 = -(3 : ℂ_[3]) by norm_num, norm_neg, h3]
  have hx1 : ‖(1 : ℂ_[3])‖ * ‖1 - qPow (4 : ℂ_[3]) (1 / 2 : ℂ_[3])‖ < expRadius 3 := by
    rw [norm_one, one_mul]; exact norm_one_sub_qPow_lt_expRadius hq4 hα
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_one_sub_qPow_eq hq4 hα, hhalf, one_mul, hq4_norm]
  · exact norm_one_add_qPow_eq_one (p := 3) (by decide) hq4 hα
  · simpa only [Nat.cast_ofNat] using qBracket_natCast_mul_qPow (p := 3) hq4 hα 3 z
  · rw [one_add_one_eq_two, norm_div, h2, h3, one_div, inv_inv]
  · simpa only [Nat.cast_one, Nat.cast_ofNat, PadicInt.coe_zero] using
      norm_div_natCast_add_padicInt_mul_lt (p := 3) hq4 hα hx1 (a := 3) (by decide) 1 0

end Witnesses

end Padic
