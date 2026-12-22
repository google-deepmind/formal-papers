/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Probability.Concentration.ProductEfronStein

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Sort

/-!
# Variance Bounds and Spreading Factorization for $\ell_p$-Equivalent Norms

This module defines the `ℓ_p` norm `PaperLib.NormedSpace.lpNorm` on finitely supported sequences
`ℕ →₀ ℝ`, the finite-coordinate vector embedding `PaperLib.NormedSpace.finVec`, and the seminorm
class `PaperLib.NormedSpace.LpSpreadingNorm` of `1`-unconditional spreading seminorms equivalent
to `ℓ_p`. On finite heterogeneous product spaces equipped with
`PaperLib.Probability.Concentration.finExpect` and `finVar`, it establishes three main results
under standard Lean axioms:

## Main definitions

* `PaperLib.NormedSpace.lpNorm`: the `ℓ_p` norm `(∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)` on
  `ℕ →₀ ℝ`.
* `PaperLib.NormedSpace.finVec`: canonical embedding `Fin M → ℝ` into `ℕ →₀ ℝ` supported on
  `{0, ..., M - 1}`.
* `PaperLib.NormedSpace.LpSpreadingNorm`: bundled `Seminorm ℝ (ℕ →₀ ℝ)` of `1`-unconditional,
  spreading-invariant functionals equivalent to `lpNorm p` with distortion constant `K`,
  equipped with `FunLike`, `SeminormClass`, `@[ext]`, and `LpSpreadingNorm.of`.

## Main results

* `PaperLib.NormedSpace.finVar_mu_finVec_le`: unified variance bound
  `finVar w (fun ω ↦ μ (finVec fun i ↦ val i (ω i))) ≤ (if p < 2 then M else 1) * K ^ 2 * R ^ 2`
  for `p > 1` and `|val i x| ≤ R` (proved for `p ≥ 2` via Hahn--Banach and `ℓ_p`--`ℓ_{p'}` duality).
* `PaperLib.NormedSpace.finExpect_cond_factorization`: exact spreading factorization of
  `finExpect w (fun ω ↦ μ (finVec fun t ↦ g t (ω t)))` in terms of the i.i.d. active-coordinate
  expectation `fCond k`.
* `PaperLib.NormedSpace.abs_finExpect_iid_sub_le`: Lipschitz stability of `fCond k` in the active
  dimension `|fCond k₁ - fCond k₂| ≤ K * (|k₁ - k₂| * E_up) ^ (1 / p)`.

## References

* J.-L. Krivine, *Sous-espaces de dimension finie des espaces de Banach réticulés*, Ann. of Math.
  (2) **104**(1) (1976), 1--29, DOI `10.2307/1971054`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, DOI `10.1007/978-3-319-31557-7`.
* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib.Probability.Concentration Finset Real
open scoped BigOperators

namespace PaperLib.NormedSpace

section LpAndFinVec

/-- The `ℓ_p` norm `(∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)` on `ℕ →₀ ℝ`. -/
@[expose]
def lpNorm (p : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  (∑ k ∈ a.support, |a k| ^ p) ^ (1 / p)

/-- Nonnegativity of `lpNorm`. -/
lemma lpNorm_nonneg {p : ℝ} (a : ℕ →₀ ℝ) : 0 ≤ lpNorm p a :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

/-- `lpNorm p 0 = 0` for `p > 0`. -/
lemma lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p 0 = 0 := by
  unfold lpNorm
  simp only [Finsupp.support_zero, Finset.sum_empty, one_div]
  exact Real.zero_rpow (inv_ne_zero hp.ne')

/-- Evaluation of `lpNorm` on a single-coordinate Finsupp `Finsupp.single k c` for `p > 0`. -/
lemma lpNorm_single {p : ℝ} (hp : 0 < p) (k : ℕ) (c : ℝ) :
    lpNorm p (Finsupp.single k c) = |c| := by
  unfold lpNorm
  have hsum : ∑ j ∈ (Finsupp.single k c).support, |(Finsupp.single k c) j| ^ p = |c| ^ p := by
    rw [Finset.sum_subset Finsupp.support_single_subset (fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj, hp.ne']), Finset.sum_singleton,
      Finsupp.single_eq_same]
  rw [hsum, ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Computing `lpNorm p a` over any finite superset `S ⊇ a.support`. -/
lemma lpNorm_eq_sum_of_subset {p : ℝ} (hp : 0 < p) {a : ℕ →₀ ℝ} {S : Finset ℕ}
    (hS : a.support ⊆ S) :
    lpNorm p a = (∑ k ∈ S, |a k| ^ p) ^ (1 / p) := by
  unfold lpNorm
  congr 1
  refine Finset.sum_subset hS fun k _ hk ↦ ?_
  simp [Finsupp.notMem_support_iff.mp hk, hp.ne']

/-- Embedding `Fin M → ℝ` into `ℕ →₀ ℝ` supported on `{0, ..., M - 1}`. -/
@[expose]
def finVec {M : ℕ} (x : Fin M → ℝ) : ℕ →₀ ℝ :=
  Finsupp.onFinset (Finset.range M) (fun k ↦ if h : k < M then x ⟨k, h⟩ else 0) (by
    intro k hk
    by_contra hnot
    rw [Finset.mem_range] at hnot
    exact hk (dite_eq_right_iff.2 fun h ↦ absurd h hnot))

/-- Coordinate evaluation of `finVec x`. -/
lemma finVec_apply {M : ℕ} (x : Fin M → ℝ) (k : ℕ) :
    finVec x k = if h : k < M then x ⟨k, h⟩ else 0 :=
  rfl

/-- `finVec` on `Fin 0 → ℝ` vanishes identically. -/
@[simp]
lemma finVec_zero (x : Fin 0 → ℝ) : finVec x = 0 := by
  ext k
  simp [finVec_apply]

/-- Support inclusion `(finVec x).support ⊆ Finset.range M`. -/
lemma finVec_support_subset {M : ℕ} (x : Fin M → ℝ) :
    (finVec x).support ⊆ Finset.range M :=
  Finsupp.support_onFinset_subset

/-- Additivity of `finVec`. -/
lemma finVec_add {M : ℕ} (x y : Fin M → ℝ) :
    finVec (x + y) = finVec x + finVec y := by
  ext k
  simp only [add_apply, finVec_apply, Pi.add_apply]
  split_ifs <;> simp

/-- Scalar linearity of `finVec`. -/
lemma finVec_smul {M : ℕ} (c : ℝ) (x : Fin M → ℝ) :
    finVec (c • x) = c • finVec x := by
  ext k
  simp only [smul_apply, smul_eq_mul, finVec_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- Exact formula for `lpNorm p (finVec x)` (`p > 0`). -/
lemma lpNorm_finVec {M : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin M → ℝ) :
    lpNorm p (finVec x) = (∑ i : Fin M, |x i| ^ p) ^ (1 / p) := by
  rw [lpNorm_eq_sum_of_subset hp (finVec_support_subset x)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ |finVec x k| ^ p)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [finVec_apply, i.isLt]

end LpAndFinVec

section SpreadingNormDef

/-- A `1`-unconditional spreading seminorm on `ℕ →₀ ℝ` equivalent to `lpNorm p` with
distortion constant `K`. -/
structure LpSpreadingNorm (p K : ℝ) extends Seminorm ℝ (ℕ →₀ ℝ) where
  mono_abs' : ∀ a b : ℕ →₀ ℝ, (∀ k, |a k| ≤ |b k|) → toFun a ≤ toFun b
  spreading' : ∀ (a : ℕ →₀ ℝ) (φ : ℕ → ℕ), StrictMono φ → toFun (a.mapDomain φ) = toFun a
  lower' : ∀ a : ℕ →₀ ℝ, K⁻¹ * lpNorm p a ≤ toFun a
  upper' : ∀ a : ℕ →₀ ℝ, toFun a ≤ K * lpNorm p a

instance {p K : ℝ} : FunLike (LpSpreadingNorm p K) (ℕ →₀ ℝ) ℝ where
  coe μ := μ.toFun
  coe_injective μ ν h := by
    cases μ
    cases ν
    congr
    exact DFunLike.coe_injective h

instance {p K : ℝ} : SeminormClass (LpSpreadingNorm p K) ℝ (ℕ →₀ ℝ) where
  map_zero μ := μ.map_zero'
  map_add_le_add μ := μ.add_le'
  map_neg_eq_map μ := μ.neg'
  map_smul_eq_mul μ := μ.smul'

namespace LpSpreadingNorm

/-- Extensionality for `LpSpreadingNorm`. -/
@[ext]
lemma ext {p K : ℝ} {μ ν : LpSpreadingNorm p K} (h : ∀ a, μ a = ν a) : μ = ν :=
  DFunLike.ext μ ν h

/-- Smart constructor building an `LpSpreadingNorm p K` from a real-valued functional and its
seminorm, `1`-unconditional monotonicity, spreading invariance, and `ℓ_p` bounds. -/
def of {p K : ℝ} (f : (ℕ →₀ ℝ) → ℝ)
    (hsmul : ∀ (c : ℝ) (a : ℕ →₀ ℝ), f (c • a) = |c| * f a)
    (htri : ∀ a b : ℕ →₀ ℝ, f (a + b) ≤ f a + f b)
    (hmono : ∀ a b : ℕ →₀ ℝ, (∀ k, |a k| ≤ |b k|) → f a ≤ f b)
    (hspread : ∀ (a : ℕ →₀ ℝ) (φ : ℕ → ℕ), StrictMono φ → f (a.mapDomain φ) = f a)
    (hlow : ∀ a : ℕ →₀ ℝ, K⁻¹ * lpNorm p a ≤ f a)
    (hup : ∀ a : ℕ →₀ ℝ, f a ≤ K * lpNorm p a) : LpSpreadingNorm p K where
  toSeminorm := Seminorm.of f htri (fun c a ↦ by simpa only [Real.norm_eq_abs] using hsmul c a)
  mono_abs' := hmono
  spreading' := hspread
  lower' := hlow
  upper' := hup

/-- Evaluation of `LpSpreadingNorm.of` recovers the underlying function. -/
@[simp]
lemma of_apply {p K : ℝ} (f : (ℕ →₀ ℝ) → ℝ)
    (hsmul : ∀ (c : ℝ) (a : ℕ →₀ ℝ), f (c • a) = |c| * f a)
    (htri : ∀ a b : ℕ →₀ ℝ, f (a + b) ≤ f a + f b)
    (hmono : ∀ a b : ℕ →₀ ℝ, (∀ k, |a k| ≤ |b k|) → f a ≤ f b)
    (hspread : ∀ (a : ℕ →₀ ℝ) (φ : ℕ → ℕ), StrictMono φ → f (a.mapDomain φ) = f a)
    (hlow : ∀ a : ℕ →₀ ℝ, K⁻¹ * lpNorm p a ≤ f a)
    (hup : ∀ a : ℕ →₀ ℝ, f a ≤ K * lpNorm p a) (a : ℕ →₀ ℝ) :
    LpSpreadingNorm.of f hsmul htri hmono hspread hlow hup a = f a := by
  dsimp [LpSpreadingNorm.of]
  rfl

/-- Nonnegativity of `μ a` (from `SeminormClass` via `apply_nonneg`). -/
lemma nonneg {p K : ℝ} (μ : LpSpreadingNorm p K) (a : ℕ →₀ ℝ) : 0 ≤ μ a :=
  apply_nonneg μ a

/-- Vanishing of `μ 0`. -/
lemma map_zero {p K : ℝ} (μ : LpSpreadingNorm p K) : μ 0 = 0 :=
  _root_.map_zero μ

/-- Absolute homogeneity `μ (c • a) = |c| * μ a`. -/
lemma map_smul {p K : ℝ} (μ : LpSpreadingNorm p K) (c : ℝ) (a : ℕ →₀ ℝ) :
    μ (c • a) = |c| * μ a := by
  simpa only [Real.norm_eq_abs] using map_smul_eq_mul μ c a

/-- Triangle inequality `μ (a + b) ≤ μ a + μ b`. -/
lemma triangle {p K : ℝ} (μ : LpSpreadingNorm p K) (a b : ℕ →₀ ℝ) :
    μ (a + b) ≤ μ a + μ b :=
  map_add_le_add μ a b

/-- Reverse triangle inequality `|μ a - μ b| ≤ μ (a - b)`. -/
lemma abs_sub_le {p K : ℝ} (μ : LpSpreadingNorm p K) (a b : ℕ →₀ ℝ) :
    |μ a - μ b| ≤ μ (a - b) := by
  refine _root_.abs_sub_le_iff.2 ⟨?_, ?_⟩
  · have h : μ a ≤ μ (a - b) + μ b := by
      simpa only [sub_add_cancel] using μ.triangle (a - b) b
    linarith
  · have h1 : μ b ≤ μ (b - a) + μ a := by
      simpa only [sub_add_cancel] using μ.triangle (b - a) a
    have hneg : μ (b - a) = μ (a - b) := by
      calc
        μ (b - a) = μ ((-1 : ℝ) • (a - b)) := by
          congr 1; ext k; simp
        _ = |(-1 : ℝ)| * μ (a - b) := μ.map_smul (-1) (a - b)
        _ = μ (a - b) := by norm_num
    linarith

/-- `1`-unconditional monotonicity: `|a k| ≤ |b k|` for all `k` implies `μ a ≤ μ b`. -/
lemma mono_abs {p K : ℝ} (μ : LpSpreadingNorm p K) {a b : ℕ →₀ ℝ}
    (h : ∀ k, |a k| ≤ |b k|) : μ a ≤ μ b :=
  μ.mono_abs' a b h

/-- Spreading invariance under strictly monotone index reembeddings `φ : ℕ → ℕ`. -/
lemma spreading {p K : ℝ} (μ : LpSpreadingNorm p K) (a : ℕ →₀ ℝ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : μ (a.mapDomain φ) = μ a :=
  μ.spreading' a φ hφ

/-- Lower `ℓ_p`-equivalence bound `K⁻¹ * lpNorm p a ≤ μ a`. -/
lemma lower {p K : ℝ} (μ : LpSpreadingNorm p K) (a : ℕ →₀ ℝ) :
    K⁻¹ * lpNorm p a ≤ μ a :=
  μ.lower' a

/-- Upper `ℓ_p`-equivalence bound `μ a ≤ K * lpNorm p a`. -/
lemma upper {p K : ℝ} (μ : LpSpreadingNorm p K) (a : ℕ →₀ ℝ) :
    μ a ≤ K * lpNorm p a :=
  μ.upper' a

/-- When `p > 0`, the equivalence constant `K` is automatically nonnegative. -/
lemma zero_le_const {p K : ℝ} (hp : 0 < p) (μ : LpSpreadingNorm p K) : 0 ≤ K := by
  have h0 : 0 ≤ μ (Finsupp.single 0 (1 : ℝ)) := μ.nonneg _
  have h1 : μ (Finsupp.single 0 (1 : ℝ)) ≤ K := by
    simpa only [lpNorm_single hp 0 1, abs_one, mul_one] using μ.upper (Finsupp.single 0 1)
  exact h0.trans h1

end LpSpreadingNorm

end SpreadingNormDef

section VarianceBound

private lemma mu_finVec_abs {M : ℕ} {p K : ℝ} (μ : LpSpreadingNorm p K) (x : Fin M → ℝ) :
    μ (finVec x) = μ (finVec fun i ↦ |x i|) := by
  refine le_antisymm (μ.mono_abs fun k ↦ ?_) (μ.mono_abs fun k ↦ ?_)
  · simp only [finVec_apply]
    split_ifs <;> simp
  · simp only [finVec_apply]
    split_ifs <;> simp

private lemma finVec_sub_update_zero {M : ℕ} (x : Fin M → ℝ) (t : Fin M) :
    finVec x - finVec (Function.update x t 0) = Finsupp.single t.val (x t) := by
  ext k
  simp only [sub_apply, finVec_apply, Finsupp.single_apply]
  by_cases hk : k < M
  · simp only [hk, ↓reduceDIte]
    by_cases hkt : (⟨k, hk⟩ : Fin M) = t
    · subst hkt
      simp
    · have hkne : k ≠ t.val := fun heq ↦ hkt (Fin.ext heq)
      simp [Function.update_of_ne hkt, hkne]
  · have hkne : k ≠ t.val := fun heq ↦ hk (heq.symm ▸ t.isLt)
    simp [hk, hkne]

private lemma dual_lpp_le_of_le_lp {M : ℕ} {p K : ℝ} (hp2 : 2 ≤ p)
    (g : (Fin M → ℝ) →ₗ[ℝ] ℝ)
    (hg : ∀ z : Fin M → ℝ, g z ≤ K * (∑ i : Fin M, |z i| ^ p) ^ (1 / p)) :
    ∑ i : Fin M, |g (Pi.single i 1)| ^ 2 ≤ K ^ 2 := by
  have hp : 1 < p := lt_of_lt_of_le one_lt_two hp2
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q : ℝ := p / (p - 1)
  have hq1 : 1 < q := by
    rw [one_lt_div hp1]
    linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq2 : q ≤ 2 := by
    rw [div_le_iff₀ hp1]
    linarith
  have hqp : (q - 1) * p = q := by
    dsimp [q]
    field_simp [hp1.ne']
    ring
  have hinv_sum : 1 / p + 1 / q = 1 := by
    dsimp [q]
    field_simp [hp0.ne', hp1.ne']
    ring
  let a : Fin M → ℝ := fun i ↦ g (Pi.single i 1)
  let z : Fin M → ℝ := fun i ↦ (if 0 ≤ a i then (1 : ℝ) else -1) * |a i| ^ (q - 1)
  have hz_abs : ∀ i, |z i| = |a i| ^ (q - 1) := by
    intro i
    dsimp [z]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    split_ifs <;> simp
  have hgz : g z = ∑ i : Fin M, |a i| ^ q := by
    have hrep : z = ∑ i : Fin M, z i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hrep, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    change z i * a i = |a i| ^ q
    dsimp [z]
    by_cases hai : a i = 0
    · simp [hai, hq0.ne']
    · have hsign : (if 0 ≤ a i then (1 : ℝ) else -1) * a i = |a i| := by
        split_ifs with hs
        · simp [abs_of_nonneg hs]
        · rw [abs_of_neg (lt_of_not_ge hs)]; ring
      calc
        (if 0 ≤ a i then (1 : ℝ) else -1) * |a i| ^ (q - 1) * a i
          = ((if 0 ≤ a i then (1 : ℝ) else -1) * a i) * |a i| ^ (q - 1) := by ring
        _ = |a i| * |a i| ^ (q - 1) := by rw [hsign]
        _ = |a i| ^ (1 : ℝ) * |a i| ^ (q - 1) := by rw [Real.rpow_one]
        _ = |a i| ^ ((1 : ℝ) + (q - 1)) := by
              rw [← Real.rpow_add (abs_pos.mpr hai)]
        _ = |a i| ^ q := by ring_nf
  have hzp : ∑ i : Fin M, |z i| ^ p = ∑ i : Fin M, |a i| ^ q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz_abs i, ← Real.rpow_mul (abs_nonneg _), hqp]
  let S : ℝ := ∑ i : Fin M, |a i| ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  by_cases hSz : S = 0
  · have ha0 : ∀ i, a i = 0 := by
      intro i
      have hle : |a i| ^ q ≤ S :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (a j)) q) (Finset.mem_univ i)
      have heq0 : |a i| ^ q = 0 :=
        le_antisymm (hle.trans_eq hSz) (Real.rpow_nonneg (abs_nonneg _) _)
      have habs0 : |a i| = 0 := by
        by_contra hne
        have hpos : 0 < |a i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        have hposq : 0 < |a i| ^ q := Real.rpow_pos_of_pos hpos q
        linarith
      exact abs_eq_zero.mp habs0
    have hsum0 : ∑ i : Fin M, |a i| ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [ha0 i]
    rw [hsum0]
    exact sq_nonneg K
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
    have hbound := hg z
    rw [hgz, hzp] at hbound
    change S ≤ K * S ^ (1 / p) at hbound
    have hSp_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hSpos _
    have hSq_le_K : S ^ (1 / q) ≤ K := by
      have hexp : 1 - 1 / p = 1 / q := by linarith
      calc
        S ^ (1 / q) = S ^ ((1 : ℝ) - 1 / p) := by rw [hexp]
        _ = S ^ (1 : ℝ) / S ^ (1 / p) := Real.rpow_sub hSpos 1 (1 / p)
        _ = S / S ^ (1 / p) := by rw [Real.rpow_one]
        _ ≤ (K * S ^ (1 / p)) / S ^ (1 / p) := div_le_div_of_nonneg_right hbound hSp_pos.le
        _ = K := mul_div_cancel_right₀ K hSp_pos.ne'
    let normS : ℝ := S ^ (1 / q)
    have hnormS_pos : 0 < normS := Real.rpow_pos_of_pos hSpos _
    have hterm_le : ∀ i : Fin M, (|a i| / normS) ^ 2 ≤ (|a i| / normS) ^ q := by
      intro i
      have hq_le1 : (|a i| / normS) ^ q ≤ 1 := by
        rw [Real.div_rpow (abs_nonneg _) hnormS_pos.le]
        have hpow : normS ^ q = S := by
          dsimp [normS]
          rw [← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one]
        rw [hpow, div_le_one hSpos]
        exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
      have hu0 : 0 ≤ |a i| / normS := div_nonneg (abs_nonneg _) hnormS_pos.le
      have hu1 : |a i| / normS ≤ 1 := by
        by_contra hgt
        have hgt' : 1 < |a i| / normS := lt_of_not_ge hgt
        have h1lt : (1 : ℝ) < (|a i| / normS) ^ q := Real.one_lt_rpow hgt' hq0
        linarith
      by_cases hu0' : |a i| / normS = 0
      · simp [hu0', hq0.ne']
      · have hupos : 0 < |a i| / normS := lt_of_le_of_ne hu0 (Ne.symm hu0')
        have := Real.rpow_le_rpow_of_exponent_ge hupos hu1 hq2
        simpa only [Real.rpow_two] using this
    have hsum_div : ∑ i : Fin M, (|a i| / normS) ^ 2 ≤ 1 := by
      calc
        ∑ i : Fin M, (|a i| / normS) ^ 2
          ≤ ∑ i : Fin M, (|a i| / normS) ^ q := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = ∑ i : Fin M, |a i| ^ q / S := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Real.div_rpow (abs_nonneg _) hnormS_pos.le]
              have hpow : normS ^ q = S := by
                dsimp [normS]
                rw [← Real.rpow_mul hS0, one_div_mul_cancel hq0.ne', Real.rpow_one]
              rw [hpow]
        _ = (∑ i : Fin M, |a i| ^ q) / S := by rw [← Finset.sum_div]
        _ = 1 := div_self hSpos.ne'
    calc
      ∑ i : Fin M, |a i| ^ 2
        = normS ^ 2 * ∑ i : Fin M, (|a i| / normS) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hnormS_pos.ne')]
      _ ≤ normS ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_div (sq_nonneg _)
      _ = normS ^ 2 := mul_one _
      _ ≤ K ^ 2 := pow_le_pow_left₀ hnormS_pos.le hSq_le_K 2

private lemma sum_sq_drop_le_of_two_le {M : ℕ} {p K R : ℝ}
    (hp2 : 2 ≤ p) (μ : LpSpreadingNorm p K)
    (x : Fin M → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxR : ∀ i, x i ≤ R) :
    ∑ t : Fin M, (μ (finVec x) - μ (finVec (Function.update x t 0))) ^ 2 ≤ K ^ 2 * R ^ 2 := by
  have hp : 1 < p := lt_of_lt_of_le one_lt_two hp2
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hx_zero : x = 0
  · subst hx_zero
    have hsum0 :
        ∑ t : Fin M,
          (μ (finVec (0 : Fin M → ℝ)) - μ (finVec (Function.update (0 : Fin M → ℝ) t 0))) ^ 2 =
          0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hupd : Function.update (0 : Fin M → ℝ) t 0 = 0 := by
        ext i; by_cases hi : i = t <;> simp [hi]
      simp [hupd]
    rw [hsum0]
    exact mul_nonneg (sq_nonneg K) (sq_nonneg R)
  · have hnorm2_pos : 0 < ∑ i : Fin M, x i * x i := by
      have ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; apply hx_zero; ext i; by_contra hi; exact h ⟨i, hi⟩
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact mul_self_pos.mpr hi₀
    let S : Submodule ℝ (Fin M → ℝ) := Submodule.span ℝ ({x} : Set (Fin M → ℝ))
    let g0_full : (Fin M → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ (μ (finVec x) / ∑ i : Fin M, x i * x i) * ∑ i : Fin M, x i * z i
        map_add' := fun y z ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c z ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          calc
            (μ (finVec x) / ∑ i : Fin M, x i * x i) * ∑ i : Fin M, x i * (c * z i)
              = (μ (finVec x) / ∑ i : Fin M, x i * x i) *
                  (c * ∑ i : Fin M, x i * z i) := by
                    congr 1; rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = c * ((μ (finVec x) / ∑ i : Fin M, x i * x i) * ∑ i : Fin M, x i * z i) := by
                  ring }
    let g0 : (Fin M → ℝ) →ₗ.[ℝ] ℝ := ⟨S, g0_full.domRestrict S⟩
    have hsub_smul : ∀ (c : ℝ), 0 < c → ∀ z : Fin M → ℝ,
        μ (finVec (c • z)) = c * μ (finVec z) := by
      intro c hc z
      rw [finVec_smul, μ.map_smul, abs_of_pos hc]
    have hsub_add : ∀ y z : Fin M → ℝ, μ (finVec (y + z)) ≤ μ (finVec y) + μ (finVec z) := by
      intro y z
      rw [finVec_add]
      exact μ.triangle _ _
    have hdom : ∀ z : S, g0 z ≤ μ (finVec (z : Fin M → ℝ)) := by
      intro ⟨z, hz⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      change g0_full (c • x) ≤ μ (finVec (c • x))
      have hg0_cx : g0_full (c • x) = c * μ (finVec x) := by
        calc
          g0_full (c • x) = c * g0_full x := map_smul g0_full c x
          _ = c * ((μ (finVec x) / ∑ i : Fin M, x i * x i) * ∑ i : Fin M, x i * x i) := rfl
          _ = c * μ (finVec x) := by
                rw [div_mul_cancel₀ _ hnorm2_pos.ne']
      rw [hg0_cx, finVec_smul, μ.map_smul]
      exact mul_le_mul_of_nonneg_right (le_abs_self c) (μ.nonneg _)
    obtain ⟨g, hg_ext, hg_le⟩ :=
      exists_extension_of_le_sublinear g0 (fun z ↦ μ (finVec z)) hsub_smul hsub_add hdom
    have hgx : g x = μ (finVec x) := by
      have hxS : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
      have h1 := hg_ext ⟨x, hxS⟩
      change g x = g0_full x at h1
      rw [h1]
      change (μ (finVec x) / ∑ i : Fin M, x i * x i) * ∑ i : Fin M, x i * x i = μ (finVec x)
      exact div_mul_cancel₀ _ hnorm2_pos.ne'
    have hg_lp : ∀ z : Fin M → ℝ, g z ≤ K * (∑ i : Fin M, |z i| ^ p) ^ (1 / p) := by
      intro z
      calc
        g z ≤ μ (finVec z) := hg_le z
        _ ≤ K * lpNorm p (finVec z) := μ.upper _
        _ = K * (∑ i : Fin M, |z i| ^ p) ^ (1 / p) := by rw [lpNorm_finVec hp0]
    have hdual : ∑ t : Fin M, |g (Pi.single t 1)| ^ 2 ≤ K ^ 2 :=
      dual_lpp_le_of_le_lp hp2 g hg_lp
    have hdrop : ∀ t : Fin M,
        (μ (finVec x) - μ (finVec (Function.update x t 0))) ^ 2 ≤
          |g (Pi.single t 1)| ^ 2 * R ^ 2 := by
      intro t
      have hnonneg : 0 ≤ μ (finVec x) - μ (finVec (Function.update x t 0)) := by
        have hle : μ (finVec (Function.update x t 0)) ≤ μ (finVec x) := by
          refine μ.mono_abs fun k ↦ ?_
          simp only [finVec_apply]
          split_ifs with hk
          · by_cases hkt : (⟨k, hk⟩ : Fin M) = t
            · subst hkt; simp
            · simp [Function.update_of_ne hkt]
          · simp
        linarith
      have hup_le :
          μ (finVec x) - μ (finVec (Function.update x t 0)) ≤ |g (Pi.single t 1)| * R := by
        have hdiff : x - Function.update x t 0 = x t • Pi.single t (1 : ℝ) := by
          ext i
          by_cases hi : i = t
          · subst hi; simp
          · simp [hi]
        calc
          μ (finVec x) - μ (finVec (Function.update x t 0))
            = g x - μ (finVec (Function.update x t 0)) := by rw [hgx]
          _ ≤ g x - g (Function.update x t 0) :=
                sub_le_sub_left (hg_le (Function.update x t 0)) (g x)
          _ = g (x - Function.update x t 0) := (map_sub g _ _).symm
          _ = x t * g (Pi.single t 1) := by rw [hdiff, map_smul, smul_eq_mul]
          _ ≤ |x t * g (Pi.single t 1)| := le_abs_self _
          _ = x t * |g (Pi.single t 1)| := by rw [abs_mul, abs_of_nonneg (hx0 t)]
          _ ≤ R * |g (Pi.single t 1)| := mul_le_mul_of_nonneg_right (hxR t) (abs_nonneg _)
          _ = |g (Pi.single t 1)| * R := mul_comm _ _
      calc
        (μ (finVec x) - μ (finVec (Function.update x t 0))) ^ 2
          ≤ (|g (Pi.single t 1)| * R) ^ 2 := pow_le_pow_left₀ hnonneg hup_le 2
        _ = |g (Pi.single t 1)| ^ 2 * R ^ 2 := by ring
    calc
      ∑ t : Fin M, (μ (finVec x) - μ (finVec (Function.update x t 0))) ^ 2
        ≤ ∑ t : Fin M, |g (Pi.single t 1)| ^ 2 * R ^ 2 :=
            Finset.sum_le_sum fun t _ ↦ hdrop t
      _ = (∑ t : Fin M, |g (Pi.single t 1)| ^ 2) * R ^ 2 := by rw [Finset.sum_mul]
      _ ≤ K ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_right hdual (sq_nonneg R)

/-- **Unified variance bound** for `ω ↦ μ (finVec fun i ↦ val i (ω i))` on a heterogeneous finite
product space (`1 < p < ∞`, `|val i x| ≤ R`): bounded by `M * K ^ 2 * R ^ 2` when `1 < p < 2`
and by `K ^ 2 * R ^ 2` when `2 ≤ p`. -/
theorem finVar_mu_finVec_le {α : Type*} [Fintype α] {M : ℕ} {w : Fin M → α → ℝ}
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ i, ∑ x : α, w i x = 1)
    {p K R : ℝ} (hp : 1 < p) (μ : LpSpreadingNorm p K)
    (val : Fin M → α → ℝ) (hvalR : ∀ i x, |val i x| ≤ R) :
    finVar w (fun ω : Fin M → α ↦ μ (finVec fun i ↦ val i (ω i))) ≤
      (if p < 2 then (M : ℝ) else 1) * K ^ 2 * R ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK : 0 ≤ K := μ.zero_le_const hp0
  have hEq_abs :
      (fun ω : Fin M → α ↦ μ (finVec fun i ↦ val i (ω i))) =
        (fun ω : Fin M → α ↦ μ (finVec fun i ↦ |val i (ω i)|)) := by
    ext ω
    exact mu_finVec_abs μ (fun i ↦ val i (ω i))
  rw [hEq_abs]
  let F : (Fin M → α) → ℝ := fun ω ↦ μ (finVec fun i ↦ |val i (ω i)|)
  let F_t : Fin M → (Fin M → α) → ℝ :=
    fun t ω ↦ μ (finVec (Function.update (fun i ↦ |val i (ω i)|) t 0))
  have hind : ∀ (t : Fin M) (ω : Fin M → α) (x : α),
      F_t t (Function.update ω t x) = F_t t ω := by
    intro t ω x
    dsimp [F_t]
    congr 2
    ext i
    by_cases hi : i = t
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have hES := finVar_le_sum_asymmetric hw hsum F F_t hind
  rw [← finExpect_sum] at hES
  refine hES.trans ?_
  have hpt : ∀ ω : Fin M → α,
      ∑ t : Fin M, (F ω - F_t t ω) ^ 2 ≤ (if p < 2 then (M : ℝ) else 1) * K ^ 2 * R ^ 2 := by
    intro ω
    by_cases hp2 : p < 2
    · simp only [hp2, ↓reduceIte]
      have hterm : ∀ t : Fin M, (F ω - F_t t ω) ^ 2 ≤ K ^ 2 * R ^ 2 := by
        intro t
        have hdrop_nonneg : 0 ≤ F ω - F_t t ω := by
          have hle : F_t t ω ≤ F ω := by
            refine μ.mono_abs fun k ↦ ?_
            simp only [finVec_apply]
            split_ifs with hk
            · by_cases hkt : (⟨k, hk⟩ : Fin M) = t
              · subst hkt; simp
              · simp [Function.update_of_ne hkt]
            · simp
          linarith
        have hdrop_le : F ω - F_t t ω ≤ K * R := by
          calc
            F ω - F_t t ω ≤ |F ω - F_t t ω| := le_abs_self _
            _ ≤ μ (finVec (fun i ↦ |val i (ω i)|) -
                  finVec (Function.update (fun i ↦ |val i (ω i)|) t 0)) := μ.abs_sub_le _ _
            _ = μ (Finsupp.single t.val |val t (ω t)|) := by
                  rw [finVec_sub_update_zero (fun i ↦ |val i (ω i)|) t]
            _ ≤ K * lpNorm p (Finsupp.single t.val |val t (ω t)|) := μ.upper _
            _ = K * |val t (ω t)| := by
                  rw [lpNorm_single hp0 t.val |val t (ω t)|, abs_abs]
            _ ≤ K * R := mul_le_mul_of_nonneg_left (hvalR t (ω t)) hK
        calc
          (F ω - F_t t ω) ^ 2 ≤ (K * R) ^ 2 := pow_le_pow_left₀ hdrop_nonneg hdrop_le 2
          _ = K ^ 2 * R ^ 2 := by ring
      calc
        ∑ t : Fin M, (F ω - F_t t ω) ^ 2
          ≤ ∑ _t : Fin M, K ^ 2 * R ^ 2 := Finset.sum_le_sum fun t _ ↦ hterm t
        _ = (M : ℝ) * K ^ 2 * R ^ 2 := by simp [mul_assoc]
    · simp only [hp2, ↓reduceIte]
      have hp2_ge : 2 ≤ p := le_of_not_gt hp2
      simpa only [one_mul] using
        sum_sq_drop_le_of_two_le hp2_ge μ (fun i ↦ |val i (ω i)|)
          (fun i ↦ abs_nonneg _) (fun i ↦ hvalR i (ω i))
  refine (finExpect_le_finExpect hw hpt).trans_eq ?_
  exact finExpect_const hsum _

end VarianceBound

section FactorizationAndStability

private lemma finExpect_eq_sum_prod {α : Type*} [Fintype α] {M : ℕ}
    (w : Fin M → α → ℝ) (F : (Fin M → α) → ℝ) :
    finExpect w F = ∑ ω : Fin M → α, (∏ i : Fin M, w i (ω i)) * F ω :=
  rfl

private lemma strictMono_extend_orderEmb {M : ℕ} (I : Finset (Fin M)) :
    StrictMono (fun n : ℕ ↦
      if h : n < I.card then (I.orderEmbOfFin rfl ⟨n, h⟩).val else M + (n - I.card)) := by
  intro a b hab
  by_cases ha : a < I.card <;> by_cases hb : b < I.card
  · simp only [ha, hb, ↓reduceDIte]
    exact (I.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)
  · simp only [ha, hb, ↓reduceDIte]
    have hlt : (I.orderEmbOfFin rfl ⟨a, ha⟩).val < M := (I.orderEmbOfFin rfl ⟨a, ha⟩).isLt
    omega
  · exact absurd (hab.trans hb) ha
  · simp only [ha, hb, ↓reduceDIte]
    omega

private lemma finVec_mapDomain_orderEmb {α β : Type*} {M : ℕ}
    (g : Fin M → α → ℝ) (u : β → ℝ) (I : Finset (Fin M))
    (φ_t : (t : I) → β → α)
    (hφ_eq : ∀ (t : I) (y : β), g t.val (φ_t t y) = u y)
    (ω : Fin M → α) (hI : Finset.univ.filter (fun t : Fin M ↦ g t (ω t) ≠ 0) = I)
    (η : Fin I.card → β)
    (hω_on : ∀ (i : Fin I.card), ω (I.orderEmbOfFin rfl i) =
      φ_t ⟨I.orderEmbOfFin rfl i, I.orderEmbOfFin_mem rfl i⟩ (η i)) :
    let ψ : ℕ → ℕ :=
      fun n ↦ if h : n < I.card then (I.orderEmbOfFin rfl ⟨n, h⟩).val else M + (n - I.card)
    (finVec fun i : Fin I.card ↦ u (η i)).mapDomain ψ = finVec (fun t : Fin M ↦ g t (ω t)) := by
  intro ψ
  have hψ : StrictMono ψ := strictMono_extend_orderEmb I
  ext m
  by_cases hm : m < M
  · let t : Fin M := ⟨m, hm⟩
    have hrhs : finVec (fun t : Fin M ↦ g t (ω t)) m = g t (ω t) := by
      simp [finVec_apply, hm, t]
    rw [hrhs]
    by_cases htI : t ∈ I
    · have ht_mem : t ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact htI
      obtain ⟨i, hi⟩ := ht_mem
      have hψi : ψ i.val = m := by
        simp only [ψ, i.isLt, ↓reduceDIte, Fin.eta]
        exact congrArg Fin.val hi
      have hmap := Finsupp.mapDomain_apply_of_injective hψ.injective
        (finVec fun i : Fin I.card ↦ u (η i)) i.val
      rw [hψi] at hmap
      rw [hmap, finVec_apply, dite_eq_left i.isLt]
      have hω_t : ω t = φ_t ⟨t, htI⟩ (η i) := by
        have := hω_on i
        simp only [hi] at this
        exact this
      rw [hω_t, hφ_eq ⟨t, htI⟩ (η i)]
    · have hnot_range : m ∉ Set.range ψ := by
        rintro ⟨n, hn⟩
        by_cases hnlt : n < I.card
        · have hmem : I.orderEmbOfFin rfl ⟨n, hnlt⟩ ∈ I := I.orderEmbOfFin_mem rfl _
          dsimp [ψ] at hn
          simp only [hnlt, ↓reduceDIte] at hn
          have heq : I.orderEmbOfFin rfl ⟨n, hnlt⟩ = t := Fin.ext hn
          exact htI (heq ▸ hmem)
        · dsimp [ψ] at hn
          simp only [hnlt, ↓reduceDIte] at hn
          omega
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot_range]
      have hnot_filt : t ∉ Finset.univ.filter (fun s : Fin M ↦ g s (ω s) ≠ 0) := by
        rw [hI]; exact htI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot_filt
      exact hnot_filt.symm
  · have hrhs : finVec (fun t : Fin M ↦ g t (ω t)) m = 0 := by
      simp [finVec_apply, hm]
    rw [hrhs]
    have hnot_supp : m ∉ ((finVec fun i : Fin I.card ↦ u (η i)).mapDomain ψ).support := by
      intro hmem
      have hm_img := Finsupp.mapDomain_support hmem
      rw [Finset.mem_image] at hm_img
      obtain ⟨n, hn_supp, hn_eq⟩ := hm_img
      have hnlt : n < I.card := Finset.mem_range.mp (finVec_support_subset _ hn_supp)
      dsimp [ψ] at hn_eq
      simp only [hnlt, ↓reduceDIte] at hn_eq
      have hltM : (I.orderEmbOfFin rfl ⟨n, hnlt⟩).val < M :=
        (I.orderEmbOfFin rfl ⟨n, hnlt⟩).isLt
      omega
    exact Finsupp.notMem_support_iff.mp hnot_supp

/-- **Conditional spreading factorization** on heterogeneous finite products: if every coordinate
weight/observable pair `(w t, g t)` is either identically zero or has support matching an injective
image of a fixed profile `(ν, u)` with `w t (φ y) = c * ν y`, then
`finExpect w (fun ω ↦ μ (finVec fun t ↦ g t (ω t)))` equals
`finExpect w (fun ω ↦ fCond (Finset.univ.filter (fun t ↦ g t (ω t) ≠ 0)).card)`. -/
theorem finExpect_cond_factorization {α β : Type*} [Fintype α] [Fintype β]
    {M : ℕ} {w : Fin M → α → ℝ} (g : Fin M → α → ℝ)
    {p K : ℝ} (μ : LpSpreadingNorm p K)
    (ν : β → ℝ) (hν_sum : ∑ y : β, ν y = 1)
    (u : β → ℝ) (hu_ne : ∀ y : β, u y ≠ 0)
    (hcond : ∀ t : Fin M,
      (∀ x : α, g t x = 0) ∨
      ∃ (c : ℝ) (φ : β → α), Function.Injective φ ∧
        (∀ x : α, g t x ≠ 0 ↔ x ∈ Set.range φ) ∧
        (∀ y : β, g t (φ y) = u y) ∧
        (∀ y : β, w t (φ y) = c * ν y)) :
    let fCond : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ ν) (fun η ↦ μ (finVec fun i ↦ u (η i)))
    finExpect w (fun ω : Fin M → α ↦ μ (finVec fun t ↦ g t (ω t))) =
      finExpect w (fun ω : Fin M → α ↦
        fCond (Finset.univ.filter (fun t : Fin M ↦ g t (ω t) ≠ 0)).card) := by
  classical
  intro fCond
  let activeSet : (Fin M → α) → Finset (Fin M) :=
    fun ω ↦ Finset.univ.filter (fun t : Fin M ↦ g t (ω t) ≠ 0)
  have hpart :
      ∀ Φ : (Fin M → α) → ℝ,
        finExpect w Φ =
          ∑ I : Finset (Fin M),
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I),
              (∏ t : Fin M, w t (ω t)) * Φ ω := by
    intro Φ
    rw [finExpect_eq_sum_prod]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin M → α)) activeSet
      (fun ω ↦ (∏ t : Fin M, w t (ω t)) * Φ ω)]
  rw [hpart, hpart]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases hI_active : ∀ t ∈ I, ¬ ∀ x : α, g t x = 0
  · have hwitness :
        ∀ t : I, ∃ (c : ℝ) (φ : β → α), Function.Injective φ ∧
          (∀ x : α, g t.val x ≠ 0 ↔ x ∈ Set.range φ) ∧
          (∀ y : β, g t.val (φ y) = u y) ∧
          (∀ y : β, w t.val (φ y) = c * ν y) := by
      intro t
      rcases hcond t.val with hzero | hex
      · exact absurd hzero (hI_active t.val t.property)
      · exact hex
    choose c_t φ_t hφ_inj hφ_supp hφ_u hφ_w using hwitness
    let eI : Fin I.card ≃ I :=
      { toFun := fun i ↦ ⟨I.orderEmbOfFin rfl i, I.orderEmbOfFin_mem rfl i⟩
        invFun := fun t ↦
          let ht : t.val ∈ Set.range (I.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact t.property
          Classical.choose ht
        left_inv := fun i ↦ by
          apply (I.orderEmbOfFin rfl).injective
          exact Classical.choose_spec
            (show (I.orderEmbOfFin rfl i) ∈ Set.range (I.orderEmbOfFin rfl) from ⟨i, rfl⟩)
        right_inv := fun t ↦ by
          apply Subtype.ext
          exact Classical.choose_spec
            (show t.val ∈ Set.range (I.orderEmbOfFin rfl) from
              (I.range_orderEmbOfFin rfl).symm ▸ t.property) }
    let OffCoord := {t : Fin M // t ∉ I}
    let OffVal (t : OffCoord) := {x : α // g t.val x = 0}
    let Fiber := {ω : Fin M → α // activeSet ω = I}
    let toFiber : (Fin I.card → β) × (∀ t : OffCoord, OffVal t) → Fiber :=
      fun ⟨η, ζ⟩ ↦
        ⟨fun t ↦ if ht : t ∈ I then φ_t ⟨t, ht⟩ (η (eI.symm ⟨t, ht⟩)) else (ζ ⟨t, ht⟩).val,
         by
           ext t
           simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
           by_cases ht : t ∈ I
           · rw [dite_eq_left ht, hφ_u ⟨t, ht⟩]
             exact ⟨fun _ ↦ ht, fun _ ↦ hu_ne _⟩
           · rw [dite_eq_right ht]
             exact ⟨fun hne ↦ absurd (ζ ⟨t, ht⟩).property hne, fun hmem ↦ absurd hmem ht⟩⟩
    let invFiber : Fiber → (Fin I.card → β) × (∀ t : OffCoord, OffVal t) :=
      fun ⟨ω, hω⟩ ↦
        (fun i ↦
          let t := eI i
          have ht_ne : g t.val (ω t.val) ≠ 0 := by
            have ht_mem : t.val ∈ activeSet ω := hω.symm ▸ t.property
            exact (Finset.mem_filter.mp ht_mem).2
          Classical.choose ((hφ_supp t (ω t.val)).mp ht_ne),
         fun t ↦
          ⟨ω t.val, by
            by_contra hne
            have ht_mem : t.val ∈ activeSet ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [hω] at ht_mem
            exact t.property ht_mem⟩)
    let hbij : (Fin I.card → β) × (∀ t : OffCoord, OffVal t) ≃ Fiber :=
      { toFun := toFiber
        invFun := invFiber
        left_inv := fun ⟨η, ζ⟩ ↦ by
          refine Prod.ext (funext fun i ↦ ?_) (funext fun t ↦ Subtype.ext ?_)
          · apply hφ_inj (eI i)
            have ht_ne : g (eI i).val ((toFiber (η, ζ)).val (eI i).val) ≠ 0 := by
              have ht_mem : (eI i).val ∈ activeSet (toFiber (η, ζ)).val :=
                (toFiber (η, ζ)).property.symm ▸ (eI i).property
              exact (Finset.mem_filter.mp ht_mem).2
            have hspec :
                φ_t (eI i) ((invFiber (toFiber (η, ζ))).fst i) =
                  (toFiber (η, ζ)).val (eI i).val :=
              Classical.choose_spec ((hφ_supp (eI i) _).mp ht_ne)
            rw [hspec]
            dsimp only [toFiber]
            rw [dite_eq_left (eI i).property]
            rw [Subtype.coe_eta, eI.symm_apply_apply i]
          · change (toFiber (η, ζ)).val t.val = (ζ t).val
            dsimp only [toFiber]
            rw [dite_eq_right t.property]
        right_inv := fun ⟨ω, hω⟩ ↦ by
          apply Subtype.ext
          ext t
          dsimp [toFiber, invFiber]
          by_cases ht : t ∈ I
          · rw [dite_eq_left ht]
            have heq_t : eI (eI.symm ⟨t, ht⟩) = ⟨t, ht⟩ := eI.right_inv ⟨t, ht⟩
            have ht_ne : g (eI (eI.symm ⟨t, ht⟩)).val (ω (eI (eI.symm ⟨t, ht⟩)).val) ≠ 0 := by
              have ht_mem : (eI (eI.symm ⟨t, ht⟩)).val ∈ activeSet ω :=
                hω.symm ▸ (eI (eI.symm ⟨t, ht⟩)).property
              exact (Finset.mem_filter.mp ht_mem).2
            have hspec := Classical.choose_spec ((hφ_supp _ _).mp ht_ne)
            have hspec' : φ_t ⟨t, ht⟩ (Classical.choose ((hφ_supp _ _).mp ht_ne)) = ω t := by
              simpa only [heq_t] using hspec
            exact hspec'
          · rw [dite_eq_right ht] }
    have hmu_eq : ∀ (η : Fin I.card → β) (ζ : ∀ t : OffCoord, OffVal t),
        μ (finVec fun t : Fin M ↦ g t ((toFiber (η, ζ)).val t)) =
          μ (finVec fun i : Fin I.card ↦ u (η i)) := by
      intro η ζ
      have hω_on : ∀ i : Fin I.card, (toFiber (η, ζ)).val (I.orderEmbOfFin rfl i) =
          φ_t ⟨I.orderEmbOfFin rfl i, I.orderEmbOfFin_mem rfl i⟩ (η i) := by
        intro i
        dsimp [toFiber]
        have hmem : I.orderEmbOfFin rfl i ∈ I := I.orderEmbOfFin_mem rfl i
        rw [dite_eq_left hmem]
        have hsymm : eI.symm ⟨I.orderEmbOfFin rfl i, hmem⟩ = i := eI.left_inv i
        rw [hsymm]
      have hmap := finVec_mapDomain_orderEmb g u I φ_t hφ_u (toFiber (η, ζ)).val
        (toFiber (η, ζ)).property η hω_on
      rw [← hmap]
      exact μ.spreading _ (strictMono_extend_orderEmb I)
    have hweight_eq : ∀ (η : Fin I.card → β) (ζ : ∀ t : OffCoord, OffVal t),
        (∏ t : Fin M, w t ((toFiber (η, ζ)).val t)) =
          ((∏ i : Fin I.card, c_t (eI i)) * ∏ t : OffCoord, w t.val (ζ t).val) *
            ∏ i : Fin I.card, ν (η i) := by
      intro η ζ
      have hsplit : (∏ t : Fin M, w t ((toFiber (η, ζ)).val t)) =
          (∏ t : I, w t.val ((toFiber (η, ζ)).val t.val)) *
            (∏ t : OffCoord, w t.val ((toFiber (η, ζ)).val t.val)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin M ↦ t ∈ I)
          (fun t ↦ w t ((toFiber (η, ζ)).val t))]
        congr 1
        · rw [Finset.prod_subtype (Finset.univ.filter (fun t : Fin M ↦ t ∈ I))
            (p := fun t ↦ t ∈ I) (fun _ ↦ by simp)]
        · rw [Finset.prod_subtype (Finset.univ.filter (fun t : Fin M ↦ t ∉ I))
            (p := fun t ↦ t ∉ I) (fun _ ↦ by simp)]
      rw [hsplit]
      have hon : (∏ t : I, w t.val ((toFiber (η, ζ)).val t.val)) =
          (∏ i : Fin I.card, c_t (eI i)) * (∏ i : Fin I.card, ν (η i)) := by
        rw [← Fintype.prod_equiv eI (fun i ↦ w (eI i).val ((toFiber (η, ζ)).val (eI i).val))
          (fun t ↦ w t.val ((toFiber (η, ζ)).val t.val)) (fun _ ↦ rfl)]
        calc
          ∏ i : Fin I.card, w (eI i).val ((toFiber (η, ζ)).val (eI i).val)
            = ∏ i : Fin I.card, (c_t (eI i) * ν (η i)) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                dsimp [toFiber]
                have hmem : (eI i).val ∈ I := (eI i).property
                rw [dite_eq_left hmem]
                simp only [Equiv.symm_apply_apply]
                exact hφ_w (eI i) (η i)
          _ = (∏ i : Fin I.card, c_t (eI i)) * ∏ i : Fin I.card, ν (η i) := Finset.prod_mul_distrib
      have hoff : (∏ t : OffCoord, w t.val ((toFiber (η, ζ)).val t.val)) =
          ∏ t : OffCoord, w t.val (ζ t).val := by
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        dsimp [toFiber]
        rw [dite_eq_right t.property]
      rw [hon, hoff]
      ring
    have hsum_convert : ∀ Ψ : Fiber → ℝ,
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I),
          (if h : activeSet ω = I then Ψ ⟨ω, h⟩ else 0)) =
          ∑ f : Fiber, Ψ f := by
      intro Ψ
      rw [Finset.sum_subtype (Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I))
        (p := fun ω ↦ activeSet ω = I) (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [dite_eq_left f.property]
    have hL :
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I),
          (∏ t : Fin M, w t (ω t)) * μ (finVec fun t : Fin M ↦ g t (ω t))) =
          ((∏ i : Fin I.card, c_t (eI i)) *
            ∑ ζ : (∀ t : OffCoord, OffVal t), ∏ t : OffCoord, w t.val (ζ t).val) *
            fCond I.card := by
      have h1 :
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I),
            (∏ t : Fin M, w t (ω t)) * μ (finVec fun t : Fin M ↦ g t (ω t))) =
            ∑ f : Fiber,
              (∏ t : Fin M, w t (f.val t)) * μ (finVec fun t : Fin M ↦ g t (f.val t)) := by
        rw [← hsum_convert (fun f ↦ (∏ t : Fin M, w t (f.val t)) *
          μ (finVec fun t : Fin M ↦ g t (f.val t)))]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hmem : activeSet ω = I := (Finset.mem_filter.mp hω).2
        rw [dite_eq_left hmem]
      rw [h1, ← Fintype.sum_equiv hbij
        (fun p ↦ (∏ t : Fin M, w t ((toFiber p).val t)) *
          μ (finVec fun t : Fin M ↦ g t ((toFiber p).val t)))
        (fun f ↦ (∏ t : Fin M, w t (f.val t)) * μ (finVec fun t : Fin M ↦ g t (f.val t)))
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ ζ : (∀ t : OffCoord, OffVal t), ∑ η : Fin I.card → β,
            (∏ t : Fin M, w t ((toFiber (η, ζ)).val t)) *
              μ (finVec fun t : Fin M ↦ g t ((toFiber (η, ζ)).val t))
          = ∑ ζ : (∀ t : OffCoord, OffVal t), ∑ η : Fin I.card → β,
              ((∏ i : Fin I.card, c_t (eI i)) * ∏ t : OffCoord, w t.val (ζ t).val) *
                ((∏ i : Fin I.card, ν (η i)) * μ (finVec fun i : Fin I.card ↦ u (η i))) := by
              refine Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
              rw [hweight_eq η ζ, hmu_eq η ζ, mul_assoc]
        _ = ∑ ζ : (∀ t : OffCoord, OffVal t),
              ((∏ i : Fin I.card, c_t (eI i)) * ∏ t : OffCoord, w t.val (ζ t).val) *
                fCond I.card := by
              refine Finset.sum_congr rfl fun ζ _ ↦ ?_
              rw [← Finset.mul_sum]
              rfl
        _ = ((∏ i : Fin I.card, c_t (eI i)) *
              ∑ ζ : (∀ t : OffCoord, OffVal t), ∏ t : OffCoord, w t.val (ζ t).val) *
              fCond I.card := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hR :
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I),
          (∏ t : Fin M, w t (ω t)) * fCond (activeSet ω).card) =
          ((∏ i : Fin I.card, c_t (eI i)) *
            ∑ ζ : (∀ t : OffCoord, OffVal t), ∏ t : OffCoord, w t.val (ζ t).val) *
            fCond I.card := by
      have h1 :
          (∑ ω ∈ Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I),
            (∏ t : Fin M, w t (ω t)) * fCond (activeSet ω).card) =
            ∑ f : Fiber, (∏ t : Fin M, w t (f.val t)) * fCond I.card := by
        rw [← hsum_convert (fun f ↦ (∏ t : Fin M, w t (f.val t)) * fCond I.card)]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hmem : activeSet ω = I := (Finset.mem_filter.mp hω).2
        rw [dite_eq_left hmem, hmem]
      rw [h1, ← Fintype.sum_equiv hbij
        (fun p ↦ (∏ t : Fin M, w t ((toFiber p).val t)) * fCond I.card)
        (fun f ↦ (∏ t : Fin M, w t (f.val t)) * fCond I.card)
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ ζ : (∀ t : OffCoord, OffVal t), ∑ η : Fin I.card → β,
            (∏ t : Fin M, w t ((toFiber (η, ζ)).val t)) * fCond I.card
          = ∑ ζ : (∀ t : OffCoord, OffVal t), ∑ η : Fin I.card → β,
              ((∏ i : Fin I.card, c_t (eI i)) * ∏ t : OffCoord, w t.val (ζ t).val) *
                ((∏ i : Fin I.card, ν (η i)) * fCond I.card) := by
              refine Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
              rw [hweight_eq η ζ, mul_assoc]
        _ = ∑ ζ : (∀ t : OffCoord, OffVal t),
              ((∏ i : Fin I.card, c_t (eI i)) * ∏ t : OffCoord, w t.val (ζ t).val) *
                ((∑ η : Fin I.card → β, ∏ i : Fin I.card, ν (η i)) * fCond I.card) := by
              refine Finset.sum_congr rfl fun ζ _ ↦ ?_
              rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = ((∏ i : Fin I.card, c_t (eI i)) *
              ∑ ζ : (∀ t : OffCoord, OffVal t), ∏ t : OffCoord, w t.val (ζ t).val) *
              fCond I.card := by
              rw [sum_prod_weight (M := I.card) (w := fun _ ↦ ν) (fun _ ↦ hν_sum), one_mul]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact hL.trans hR.symm
  · push Not at hI_active
    obtain ⟨t₀, ht₀, hzero⟩ := hI_active
    have hempty : Finset.univ.filter (fun ω : Fin M → α ↦ activeSet ω = I) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ω hω
      have hact : activeSet ω = I := (Finset.mem_filter.mp hω).2
      have ht₀_mem : t₀ ∈ activeSet ω := hact.symm ▸ ht₀
      exact (Finset.mem_filter.mp ht₀_mem).2 (hzero (ω t₀))
    simp [hempty]

private lemma finVec_append_eq_add_mapDomain {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) :
    finVec (Fin.append x y) = finVec x + (finVec y).mapDomain (fun n ↦ a + n) := by
  have hadd : StrictMono (fun n : ℕ ↦ a + n) := fun m n hmn ↦ Nat.add_lt_add_left hmn a
  ext k
  rw [add_apply, finVec_apply, finVec_apply]
  by_cases hka : k < a
  · have hkab : k < a + b := lt_of_lt_of_le hka (Nat.le_add_right a b)
    have hnot : k ∉ Set.range (fun n : ℕ ↦ a + n) := by
      rintro ⟨n, hn⟩; dsimp at hn; omega
    rw [dite_eq_left hkab, dite_eq_left hka,
      Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero]
    have hk' : (⟨k, hkab⟩ : Fin (a + b)) = Fin.castAdd b ⟨k, hka⟩ := Fin.ext rfl
    rw [hk', Fin.append_left]
  · have hak : a ≤ k := Nat.le_of_not_lt hka
    have hsub : k = a + (k - a) := (Nat.add_sub_cancel' hak).symm
    have hmap : (finVec y).mapDomain (fun n ↦ a + n) k = finVec y (k - a) := by
      conv_lhs => rw [hsub]
      exact Finsupp.mapDomain_apply_of_injective hadd.injective (finVec y) (k - a)
    rw [dite_eq_right hka, zero_add, hmap, finVec_apply]
    by_cases hkab : k < a + b
    · have hkb : k - a < b := Nat.sub_lt_left_of_lt_add hak hkab
      rw [dite_eq_left hkab, dite_eq_left hkb]
      have hidx : (⟨k, hkab⟩ : Fin (a + b)) = Fin.natAdd a ⟨k - a, hkb⟩ := by
        ext; exact hsub
      rw [hidx, Fin.append_right]
    · have hkb : ¬ k - a < b := by omega
      rw [dite_eq_right hkab, dite_eq_right hkb]

private lemma fCond_mono_sub_le {β : Type*} [Fintype β] {p K : ℝ} (μ : LpSpreadingNorm p K)
    {ν : β → ℝ} (hν_nn : ∀ y, 0 ≤ ν y) (hν_sum : ∑ y : β, ν y = 1) (u : β → ℝ) (a b : ℕ) :
    let fCond : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ ν) (fun η ↦ μ (finVec fun i ↦ u (η i)))
    0 ≤ fCond (a + b) - fCond a ∧ fCond (a + b) - fCond a ≤ fCond b := by
  intro fCond
  let eProd : (Fin a → β) × (Fin b → β) ≃ (Fin (a + b) → β) :=
    { toFun := fun ⟨η₁, η₂⟩ ↦ Fin.append η₁ η₂
      invFun := fun η ↦ (fun i ↦ η (Fin.castAdd b i), fun j ↦ η (Fin.natAdd a j))
      left_inv := fun ⟨η₁, η₂⟩ ↦ by
        ext i
        · simp
        · simp
      right_inv := fun η ↦ by
        ext k
        dsimp only
        by_cases hk : k.val < a
        · have hk' : k = Fin.castAdd b ⟨k.val, hk⟩ := Fin.ext rfl
          conv_lhs => rw [hk']
          rw [Fin.append_left]
          exact congrArg η hk'.symm
        · have hk_ge : a ≤ k.val := Nat.le_of_not_lt hk
          have hkb : k.val - a < b := Nat.sub_lt_left_of_lt_add hk_ge k.isLt
          have hk' : k = Fin.natAdd a ⟨k.val - a, hkb⟩ := Fin.ext (Nat.add_sub_cancel' hk_ge).symm
          conv_lhs => rw [hk']
          rw [Fin.append_right]
          exact congrArg η hk'.symm }
  have hwt : ∀ (η₁ : Fin a → β) (η₂ : Fin b → β),
      ∏ i : Fin (a + b), ν (Fin.append η₁ η₂ i) =
        (∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) := by
    intro η₁ η₂
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_; simp [Fin.append_right]
  have hf_add :
      fCond (a + b) =
        ∑ η₁ : Fin a → β, ∑ η₂ : Fin b → β,
          (∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) := by
    dsimp only [fCond]
    rw [finExpect_eq_sum_prod]
    rw [← Fintype.sum_equiv eProd
      (fun p ↦ (∏ i : Fin (a + b), ν (eProd p i)) * μ (finVec fun i ↦ u (eProd p i)))
      (fun η ↦ (∏ i : Fin (a + b), ν (η i)) * μ (finVec fun i ↦ u (η i)))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η₁ _ ↦ Finset.sum_congr rfl fun η₂ _ ↦ ?_
    simp only [eProd, Equiv.coe_fn_mk]
    rw [hwt]
  have hf_a :
      fCond a =
        ∑ η₁ : Fin a → β, ∑ η₂ : Fin b → β,
          (∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun i : Fin a ↦ u (η₁ i)) := by
    dsimp only [fCond]
    rw [finExpect_eq_sum_prod]
    refine Finset.sum_congr rfl fun η₁ _ ↦ ?_
    calc
      (∏ i : Fin a, ν (η₁ i)) * μ (finVec fun i : Fin a ↦ u (η₁ i))
        = (∏ i : Fin a, ν (η₁ i)) * (∑ η₂ : Fin b → β, ∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun i : Fin a ↦ u (η₁ i)) := by
              rw [sum_prod_weight (M := b) (w := fun _ ↦ ν) (fun _ ↦ hν_sum), mul_one]
      _ = ∑ η₂ : Fin b → β, (∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun i : Fin a ↦ u (η₁ i)) := by
              rw [Finset.mul_sum, Finset.sum_mul]
  have hf_b :
      fCond b =
        ∑ η₁ : Fin a → β, ∑ η₂ : Fin b → β,
          (∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun j : Fin b ↦ u (η₂ j)) := by
    dsimp only [fCond]
    rw [finExpect_eq_sum_prod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η₂ _ ↦ ?_
    calc
      (∏ j : Fin b, ν (η₂ j)) * μ (finVec fun j : Fin b ↦ u (η₂ j))
        = (∑ η₁ : Fin a → β, ∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun j : Fin b ↦ u (η₂ j)) := by
              rw [sum_prod_weight (M := a) (w := fun _ ↦ ν) (fun _ ↦ hν_sum), one_mul]
      _ = ∑ η₁ : Fin a → β, (∏ i : Fin a, ν (η₁ i)) * (∏ j : Fin b, ν (η₂ j)) *
            μ (finVec fun j : Fin b ↦ u (η₂ j)) := by
              rw [Finset.sum_mul, Finset.sum_mul]
  have hpt : ∀ (η₁ : Fin a → β) (η₂ : Fin b → β),
      μ (finVec fun i : Fin a ↦ u (η₁ i)) ≤
        μ (finVec fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) ∧
      μ (finVec fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) -
        μ (finVec fun i : Fin a ↦ u (η₁ i)) ≤ μ (finVec fun j : Fin b ↦ u (η₂ j)) := by
    intro η₁ η₂
    have hcomp :
        (fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) =
          Fin.append (fun i : Fin a ↦ u (η₁ i)) (fun j : Fin b ↦ u (η₂ j)) := by
      ext i
      by_cases hi : i.val < a
      · have hi' : i = Fin.castAdd b ⟨i.val, hi⟩ := Fin.ext rfl
        rw [hi', Fin.append_left, Fin.append_left]
      · have hi_ge : a ≤ i.val := Nat.le_of_not_lt hi
        have hib : i.val - a < b := Nat.sub_lt_left_of_lt_add hi_ge i.isLt
        have hi' : i = Fin.natAdd a ⟨i.val - a, hib⟩ := Fin.ext (Nat.add_sub_cancel' hi_ge).symm
        rw [hi', Fin.append_right, Fin.append_right]
    have heq_vec :
        finVec (fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) =
          finVec (fun i : Fin a ↦ u (η₁ i)) +
            (finVec (fun j : Fin b ↦ u (η₂ j))).mapDomain (fun n ↦ a + n) := by
      rw [hcomp, finVec_append_eq_add_mapDomain]
    have hmono_le :
        μ (finVec fun i : Fin a ↦ u (η₁ i)) ≤
          μ (finVec fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) := by
      refine μ.mono_abs fun k ↦ ?_
      rw [hcomp]
      simp only [finVec_apply]
      by_cases hka : k < a
      · have hkab : k < a + b := lt_of_lt_of_le hka (Nat.le_add_right a b)
        rw [dite_eq_left hka, dite_eq_left hkab]
        have hk' : (⟨k, hkab⟩ : Fin (a + b)) = Fin.castAdd b ⟨k, hka⟩ := Fin.ext rfl
        rw [hk', Fin.append_left]
      · rw [dite_eq_right hka, abs_zero]
        exact abs_nonneg _
    have hsub_le :
        μ (finVec fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) -
          μ (finVec fun i : Fin a ↦ u (η₁ i)) ≤ μ (finVec fun j : Fin b ↦ u (η₂ j)) := by
      have htri :
          μ (finVec fun i : Fin (a + b) ↦ u (Fin.append η₁ η₂ i)) ≤
            μ (finVec fun i : Fin a ↦ u (η₁ i)) +
              μ ((finVec (fun j : Fin b ↦ u (η₂ j))).mapDomain (fun n ↦ a + n)) := by
        rw [heq_vec]
        exact μ.triangle _ _
      have hadd : StrictMono (fun n : ℕ ↦ a + n) := fun m n hmn ↦ Nat.add_lt_add_left hmn a
      rw [μ.spreading _ hadd] at htri
      linarith
    exact ⟨hmono_le, hsub_le⟩
  constructor
  · rw [hf_add, hf_a, sub_nonneg]
    refine Finset.sum_le_sum fun η₁ _ ↦ Finset.sum_le_sum fun η₂ _ ↦ ?_
    obtain ⟨hm1, _⟩ := hpt η₁ η₂
    refine mul_le_mul_of_nonneg_left hm1 ?_
    exact mul_nonneg (prod_weight_nonneg (fun _ ↦ hν_nn) η₁)
      (prod_weight_nonneg (fun _ ↦ hν_nn) η₂)
  · rw [hf_add, hf_a, hf_b]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_le_sum fun η₁ _ ↦ Finset.sum_le_sum fun η₂ _ ↦ ?_
    obtain ⟨_, hm2⟩ := hpt η₁ η₂
    refine mul_le_mul_of_nonneg_left hm2 ?_
    exact mul_nonneg (prod_weight_nonneg (fun _ ↦ hν_nn) η₁)
      (prod_weight_nonneg (fun _ ↦ hν_nn) η₂)

/-- **Stability of i.i.d. spreading expectations** in the active dimension:
`|fCond k₁ - fCond k₂| ≤ K * (|k₁ - k₂| * E_up) ^ (1 / p)` for `1 < p < ∞`. -/
theorem abs_finExpect_iid_sub_le {β : Type*} [Fintype β] {p K : ℝ} (hp : 1 < p)
    (μ : LpSpreadingNorm p K) {ν : β → ℝ} (hν_nn : ∀ y, 0 ≤ ν y) (hν_sum : ∑ y : β, ν y = 1)
    (u : β → ℝ) (k₁ k₂ : ℕ) :
    let fCond : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ ν) (fun η ↦ μ (finVec fun i ↦ u (η i)))
    let E_up : ℝ := ∑ y : β, ν y * |u y| ^ p
    |fCond k₁ - fCond k₂| ≤ K * (|(k₁ : ℝ) - (k₂ : ℝ)| * E_up) ^ (1 / p) := by
  intro fCond E_up
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK : 0 ≤ K := μ.zero_le_const hp0
  have hd_bound : ∀ d : ℕ, fCond d ≤ K * ((d : ℝ) * E_up) ^ (1 / p) := by
    intro d
    let G : (Fin d → β) → ℝ := fun η ↦ ∑ i : Fin d, |u (η i)| ^ p
    have hG_nn : ∀ η, 0 ≤ G η := fun η ↦
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hpt : ∀ η : Fin d → β, μ (finVec fun i ↦ u (η i)) ≤ K * (G η) ^ (1 / p) := by
      intro η
      calc
        μ (finVec fun i ↦ u (η i)) ≤ K * lpNorm p (finVec fun i ↦ u (η i)) := μ.upper _
        _ = K * (G η) ^ (1 / p) := by rw [lpNorm_finVec hp0]
    have hExp_le :
        fCond d ≤ K * finExpect (M := d) (fun _ ↦ ν) (fun η ↦ (G η) ^ (1 / p)) := by
      calc
        fCond d ≤ finExpect (M := d) (fun _ ↦ ν) (fun η ↦ K * (G η) ^ (1 / p)) :=
          finExpect_le_finExpect (fun _ ↦ hν_nn) hpt
        _ = K * finExpect (M := d) (fun _ ↦ ν) (fun η ↦ (G η) ^ (1 / p)) :=
          finExpect_mul_left _ _ _
    have hJ :
        finExpect (M := d) (fun _ ↦ ν) (fun η ↦ (G η) ^ (1 / p)) ≤
          (finExpect (M := d) (fun _ ↦ ν) G) ^ (1 / p) :=
      finExpect_rpow_inv_le (fun _ ↦ hν_nn) (fun _ ↦ hν_sum) hp.le hG_nn
    have hEG : finExpect (M := d) (fun _ ↦ ν) G = (d : ℝ) * E_up := by
      calc
        finExpect (M := d) (fun _ ↦ ν) G
          = ∑ i : Fin d, finExpect (M := d) (fun _ ↦ ν) (fun η ↦ |u (η i)| ^ p) :=
              finExpect_sum _ Finset.univ _
        _ = ∑ _i : Fin d, E_up := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact finExpect_coord (fun _ ↦ hν_sum) i (fun y ↦ |u y| ^ p)
        _ = (d : ℝ) * E_up := by simp
    calc
      fCond d ≤ K * (finExpect (M := d) (fun _ ↦ ν) G) ^ (1 / p) :=
        hExp_le.trans (mul_le_mul_of_nonneg_left hJ hK)
      _ = K * ((d : ℝ) * E_up) ^ (1 / p) := by rw [hEG]
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨hms1, hms2⟩ := fCond_mono_sub_le μ hν_nn hν_sum u k₁ d
    have habs : |fCond k₁ - fCond (k₁ + d)| = fCond (k₁ + d) - fCond k₁ := by
      rw [abs_sub_comm, abs_of_nonneg hms1]
    have hcast : |(k₁ : ℝ) - ((k₁ + d : ℕ) : ℝ)| = (d : ℝ) := by
      push_cast
      ring_nf
      rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
    rw [habs, hcast]
    exact hms2.trans (hd_bound d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨hms1, hms2⟩ := fCond_mono_sub_le μ hν_nn hν_sum u k₂ d
    have habs : |fCond (k₂ + d) - fCond k₂| = fCond (k₂ + d) - fCond k₂ :=
      abs_of_nonneg hms1
    have hcast : |((k₂ + d : ℕ) : ℝ) - (k₂ : ℝ)| = (d : ℝ) := by
      push_cast
      ring_nf
      exact abs_of_nonneg (Nat.cast_nonneg d)
    rw [habs, hcast]
    exact hms2.trans (hd_bound d)

end FactorizationAndStability

section Witness

private lemma lpNorm_triangle_of_one_le {p : ℝ} (hp : 1 ≤ p) (a b : ℕ →₀ ℝ) :
    lpNorm p (a + b) ≤ lpNorm p a + lpNorm p b := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let S : Finset ℕ := a.support ∪ b.support
  have haS : a.support ⊆ S := Finset.subset_union_left
  have hbS : b.support ⊆ S := Finset.subset_union_right
  have habS : (a + b).support ⊆ S := Finsupp.support_add
  let xA : PiLp (ENNReal.ofReal p) (fun _ : S ↦ ℝ) := WithLp.toLp _ (fun k : S ↦ a k.val)
  let xB : PiLp (ENNReal.ofReal p) (fun _ : S ↦ ℝ) := WithLp.toLp _ (fun k : S ↦ b k.val)
  have hfact : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hpi : ∀ c : ℕ →₀ ℝ, c.support ⊆ S →
      ‖WithLp.toLp (ENNReal.ofReal p) (fun k : S ↦ c k.val)‖ = lpNorm p c := by
    intro c hcS
    have hr0 : 0 < (ENNReal.ofReal p).toReal := by
      rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)]; exact hp0
    rw [PiLp.norm_eq_sum hr0]
    simp only [ENNReal.toReal_ofReal (zero_le_one.trans hp), Real.norm_eq_abs]
    rw [Finset.sum_coe_sort S (fun k ↦ |c k| ^ p)]
    exact (lpNorm_eq_sum_of_subset hp0 hcS).symm
  calc
    lpNorm p (a + b)
      = ‖WithLp.toLp (ENNReal.ofReal p) (fun k : S ↦ (a + b) k.val)‖ := (hpi (a + b) habS).symm
    _ = ‖xA + xB‖ := rfl
    _ ≤ ‖xA‖ + ‖xB‖ := norm_add_le xA xB
    _ = lpNorm p a + lpNorm p b := by rw [hpi a haS, hpi b hbS]

private def lpSpreadingNormOfLp {p : ℝ} (hp : 1 ≤ p) : LpSpreadingNorm p 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine LpSpreadingNorm.of (lpNorm p) ?_ (lpNorm_triangle_of_one_le hp) ?_ ?_ ?_ ?_
  · intro c a
    by_cases hc : c = 0
    · subst hc; simp [lpNorm_zero hp0]
    · have hsupp : (c • a).support = a.support := Finsupp.support_smul_eq hc
      unfold lpNorm
      rw [hsupp]
      have hsum :
          ∑ k ∈ a.support, |(c • a) k| ^ p = |c| ^ p * ∑ k ∈ a.support, |a k| ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [smul_apply, smul_eq_mul, abs_mul]
        rw [Real.mul_rpow (abs_nonneg c) (abs_nonneg (a k))]
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp0.ne', Real.rpow_one]
  · intro a b h
    rw [lpNorm_eq_sum_of_subset hp0 Finset.subset_union_left,
      lpNorm_eq_sum_of_subset hp0 Finset.subset_union_right]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow (abs_nonneg _) (h k) (zero_le_one.trans hp))
      (one_div_nonneg.mpr hp0.le)
  · intro a φ hφ
    have hsupp : (a.mapDomain φ).support = a.support.image φ := by
      refine Finset.Subset.antisymm Finsupp.mapDomain_support ?_
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective hφ.injective]
      exact Finsupp.mem_support_iff.mp hk
    unfold lpNorm
    rw [hsupp, Finset.sum_image (fun x _ y _ hxy ↦ hφ.injective hxy)]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.mapDomain_apply_of_injective hφ.injective]
  · intro a
    simp
  · intro a
    simp

example :
    let μ : LpSpreadingNorm 2 1 := lpSpreadingNormOfLp (p := 2) (by norm_num)
    let ν : Bool → ℝ := fun b ↦ if b then (1 : ℝ) / 3 else 2 / 3
    let u : Bool → ℝ := fun b ↦ if b then (2 : ℝ) else -1
    let w : Fin 2 → Fin 3 → ℝ :=
      fun t x ↦
        if t = 0 then (if x = 0 then (1 : ℝ) / 2 else if x = 1 then 1 / 6 else 1 / 3)
        else (if x = 0 then (1 : ℝ) / 4 else if x = 1 then 1 / 4 else 1 / 2)
    let g : Fin 2 → Fin 3 → ℝ :=
      fun _ x ↦ if x = 0 then (0 : ℝ) else if x = 1 then 2 else -1
    let fCond : ℕ → ℝ := fun k ↦
      finExpect (M := k) (fun _ ↦ ν) (fun η ↦ μ (finVec fun i ↦ u (η i)))
    let E_up : ℝ := ∑ y : Bool, ν y * |u y| ^ (2 : ℝ)
    0 < finVar w (fun ω : Fin 2 → Fin 3 ↦ μ (finVec fun t ↦ g t (ω t))) ∧
      finVar w (fun ω : Fin 2 → Fin 3 ↦ μ (finVec fun t ↦ g t (ω t))) ≤
        (if (2 : ℝ) < 2 then (2 : ℝ) else 1) * (1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 ∧
      finExpect w (fun ω : Fin 2 → Fin 3 ↦ μ (finVec fun t ↦ g t (ω t))) =
        finExpect w (fun ω : Fin 2 → Fin 3 ↦
          fCond (Finset.univ.filter (fun t : Fin 2 ↦ g t (ω t) ≠ 0)).card) ∧
      |fCond 1 - fCond 2| ≤ (1 : ℝ) * (|(1 : ℝ) - (2 : ℝ)| * E_up) ^ ((1 : ℝ) / 2) := by
  intro μ ν u w g fCond E_up
  have hw : ∀ i x, 0 ≤ w i x := by
    intro i x
    fin_cases i <;> fin_cases x <;> norm_num [w]
  have hsum : ∀ i, ∑ x : Fin 3, w i x = 1 := by
    intro i
    fin_cases i <;> simp [Fin.sum_univ_three, w] <;> norm_num
  have hν_nn : ∀ y, 0 ≤ ν y := by
    intro y; cases y <;> norm_num [ν]
  have hν_sum : ∑ y : Bool, ν y = 1 := by
    simp [ν]; norm_num
  have hu_ne : ∀ y : Bool, u y ≠ 0 := by
    intro y; cases y <;> norm_num [u]
  have hgR : ∀ i x, |g i x| ≤ (2 : ℝ) := by
    intro i x
    fin_cases x <;> norm_num [g]
  have hcond : ∀ t : Fin 2,
      (∀ x : Fin 3, g t x = 0) ∨
      ∃ (c : ℝ) (φ : Bool → Fin 3), Function.Injective φ ∧
        (∀ x : Fin 3, g t x ≠ 0 ↔ x ∈ Set.range φ) ∧
        (∀ y : Bool, g t (φ y) = u y) ∧
        (∀ y : Bool, w t (φ y) = c * ν y) := by
    intro t
    refine Or.inr ⟨if t = 0 then (1 : ℝ) / 2 else 3 / 4, fun b ↦ if b then 1 else 2, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      cases a <;> cases b <;> simp_all
    · intro x
      fin_cases x
      · simp [g]
      · simp only [g, ne_eq, Bool.exists_bool, Set.mem_range]; constructor <;> intro <;> simp
      · simp only [g, ne_eq, Bool.exists_bool, Set.mem_range]; constructor <;> intro <;> simp
    · intro y; cases y <;> simp [g, u]
    · intro y; fin_cases t <;> cases y <;> simp [w, ν] <;> norm_num
  have hstab := abs_finExpect_iid_sub_le (by norm_num) μ hν_nn hν_sum u 1 2
  simp only [Nat.cast_one, Nat.cast_ofNat] at hstab
  refine ⟨?_, finVar_mu_finVec_le hw hsum (by norm_num) μ g hgR,
    finExpect_cond_factorization g μ ν hν_sum u hu_ne hcond, hstab⟩
  · let F : (Fin 2 → Fin 3) → ℝ := fun ω ↦ μ (finVec fun t ↦ g t (ω t))
    let m : ℝ := finExpect w F
    let ω₀ : Fin 2 → Fin 3 := fun _ ↦ 0
    let ω₁ : Fin 2 → Fin 3 := fun _ ↦ 1
    have hF0 : F ω₀ = 0 := by
      have hvec0 : (finVec fun t : Fin 2 ↦ g t (ω₀ t)) = 0 := by
        ext k; simp [finVec_apply, ω₀, g]
      simp [F, hvec0, μ.map_zero]
    have hF1 : 2 ≤ F ω₁ := by
      have h1 : (2 : ℝ) ≤ lpNorm 2 (finVec fun t : Fin 2 ↦ g t (ω₁ t)) := by
        rw [lpNorm_finVec (by norm_num)]
        have hsum8 : ∑ i : Fin 2, |g i (ω₁ i)| ^ (2 : ℝ) = 8 := by
          simp [ω₁, g]; norm_num
        rw [hsum8]
        calc
          (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by norm_num
          _ ≤ (8 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      have hlow := μ.lower (finVec fun t : Fin 2 ↦ g t (ω₁ t))
      simp only [inv_one, one_mul] at hlow
      exact h1.trans hlow
    have hwt0 : 0 < ∏ t : Fin 2, w t (ω₀ t) := by
      simp [Fin.prod_univ_two, ω₀, w]
    have hwt1 : 0 < ∏ t : Fin 2, w t (ω₁ t) := by
      simp [Fin.prod_univ_two, ω₁, w]
    have hterm_le : ∀ ω : Fin 2 → Fin 3,
        (∏ t : Fin 2, w t (ω t)) * (F ω - m) ^ 2 ≤ finVar w F := by
      intro ω
      dsimp [m]
      rw [finVar_eq_sum]
      exact Finset.single_le_sum
        (f := fun ω' ↦ (∏ t : Fin 2, w t (ω' t)) * (F ω' - finExpect w F) ^ 2)
        (fun ω' _ ↦ mul_nonneg (prod_weight_nonneg hw ω') (sq_nonneg _))
        (Finset.mem_univ ω)
    by_cases hm : m = 0
    · have hpos1 : 0 < (∏ t : Fin 2, w t (ω₁ t)) * (F ω₁ - m) ^ 2 := by
        rw [hm, sub_zero]
        exact mul_pos hwt1 (sq_pos_of_pos (by linarith))
      exact hpos1.trans_le (hterm_le ω₁)
    · have hpos0 : 0 < (∏ t : Fin 2, w t (ω₀ t)) * (F ω₀ - m) ^ 2 := by
        rw [hF0, zero_sub, neg_sq]
        exact mul_pos hwt0 (sq_pos_of_ne_zero hm)
      exact hpos0.trans_le (hterm_le ω₀)

end Witness

end PaperLib.NormedSpace
