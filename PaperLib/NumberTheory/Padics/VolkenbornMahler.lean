/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral
public import TauCeti.NumberTheory.Padics.TranslationDifference.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Mahler Primitives, Mahler Binomial Exponentials, and Falling-Factorial Moments

For any prime $p$ (including $p = 2$) and any complete ultrametric normed $\mathbb{Q}_p$-vector
space $E$, this module proves the pointwise Mahler series and finite-sum evaluation identities
for the normalized discrete Mahler primitive `TauCeti.mahlerPrimitive E`, proves Schikhof's theorem
that for every $f \in C^1(\mathbb{Z}_p, E)$ the pointwise $p$-adic derivative of
`TauCeti.mahlerPrimitive E f` at $0$ equals the Volkenborn integral $\int_{\mathbb{Z}_p} f(x)\,dx$,
and deduces the alternating Mahler series formula
$$
  \int_{\mathbb{Z}_p} f(x)\,dx
  = \sum_{n=0}^{\infty} (-1)^n (n + 1)^{-1} \cdot \Delta^n f(0).
$$

Over any complete ultrametric normed field extension $K / \mathbb{Q}_p$ (such as $\mathbb{Q}_p$ or
$\mathbb{C}_p$) and any $v \in K$ in the open unit disc $\lVert v \rVert < 1$, we construct the
Mahler binomial exponential $(1 + v)^x = \sum_{n=0}^{\infty} \binom{x}{n} v^n$ on $\mathbb{Z}_p$,
prove its algebraic shift and base-multiplication laws, establish strict continuous
differentiability $(1 + v)^x \in C^1(\mathbb{Z}_p, K)$ across the entire disc $\lVert v \rVert < 1$
(even at the dyadic exponential radius boundary $\lvert 2 \rvert_2 = 1/2 = r_2$), and evaluate both
its $p$-adic derivative $\log_p(1 + v)\,(1 + v)^x$ and its Volkenborn integral
$\sum_{n=0}^{\infty} \frac{(-1)^n}{n + 1} v^n = \frac{\log_p(1 + v)}{v}$ ($v \neq 0$). Finally, we
prove the universal diagonal Chu--Vandermonde expansion for products of falling factorials over any
commutative ring and evaluate their Volkenborn moments.

## Main definitions

* `PaperLib.PadicInt.mahlerBinomialPow`: Mahler binomial exponential
  $(1 + v)^x = \sum_{n=0}^{\infty} \binom{x}{n} v^n$ on $\mathbb{Z}_p$ with values in a normed
  field extension $K / \mathbb{Q}_p$.

## Main results

* `PaperLib.PadicInt.mahlerPrimitive_apply`, `PaperLib.PadicInt.mahlerPrimitive_natCast`:
  pointwise Mahler series and natural-number partial-sum evaluation for
  `TauCeti.mahlerPrimitive E`.
* `PaperLib.PadicInt.ContDiffOne.hasPadicDerivAt_mahlerPrimitive`,
  `PaperLib.PadicInt.ContDiffOne.padicDeriv_mahlerPrimitive_zero`,
  `PaperLib.PadicInt.ContDiffOne.tendsto_inv_succ_smul_fwdDiff_zero`,
  `PaperLib.PadicInt.ContDiffOne.hasSum_volkenbornIntegral_mahler`,
  `PaperLib.PadicInt.ContDiffOne.volkenbornIntegral_eq_tsum_mahler`: Schikhof's discrete primitive
  derivative theorem at $0$ and Mahler series Volkenborn integral formula.
* `PaperLib.PadicInt.continuous_mahlerBinomialPow`, `PaperLib.PadicInt.mahlerBinomialPow_add`,
  `PaperLib.PadicInt.mahlerBinomialPow_add_one`, `PaperLib.PadicInt.mahlerBinomialPow_mul_right`,
  `PaperLib.PadicInt.contDiffOne_mahlerBinomialPow`: algebraic laws and $C^1(\mathbb{Z}_p, K)$
  strict differentiability of $(1 + v)^x$ on $\lVert v \rVert < 1$.
* `PaperLib.PadicInt.volkenbornIntegral_mahlerBinomialPow`,
  `PaperLib.PadicInt.volkenbornIntegral_mahlerBinomialPow_eq_degLog_div`,
  `PaperLib.PadicInt.volkenbornIntegral_mahlerBinomialPow_padic_eq_div`,
  `PaperLib.PadicInt.padicDeriv_mahlerBinomialPow`: Volkenborn integral and $p$-adic derivative of
  $(1 + v)^x$.
* `PaperLib.Polynomial.descPochhammer_mul_eq_sum`,
  `PaperLib.Polynomial.eval_descPochhammer_mul_eq_sum`,
  `PaperLib.PadicInt.volkenbornIntegral_descPochhammer_mul`,
  `PaperLib.PadicInt.volkenbornIntegral_descPochhammer_mul_padic`: diagonal Chu--Vandermonde
  expansion of falling-factorial products and their Volkenborn integrals.
* `PaperLib.PadicInt.not_summable_mahlerBinomialPow_term_one_padic_three`: unit-circle divergence
  sharpness witness.

## Implementation notes

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* W. H. Schikhof, *Ultrametric Calculus: An Introduction to $p$-Adic Analysis*, Cambridge Studies
  in Advanced Mathematics, Vol. 4, Cambridge University Press, 1984 (Theorem 55.2 and Ch. 55),
  `doi:10.1017/cbo9780511623844`.
* A. M. Robert, *A Course in $p$-adic Analysis*, Graduate Texts in Mathematics, Vol. 198,
  Springer-Verlag, New York, 2000 (Ch. 4--5), `doi:10.1007/978-1-4757-3254-2`.
* A. Volkenborn, *Ein $p$-adisches Integral und seine Anwendungen I*, Manuscripta Math. **7**
  (1972), 341--373.
* Yilmaz Simsek, *Construction of a generalization of the Leibnitz numbers and their
  properties*, arXiv:2011.13701 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology ZeroAtInftyContinuousMap
open scoped fwdDiff ZeroAtInfty Polynomial

namespace PaperLib.PadicInt

open _root_.PadicInt

/-! ### 1. Mahler primitives and Schikhof's Mahler series Volkenborn formula -/

section MahlerPrimitive

private lemma sum_range_mul_split_aux {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M Q : ℕ) :
    ∑ k ∈ Finset.range (M * Q), g k =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range Q, g (r + M * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * Q) r]

private lemma pow_p_ne_zero_aux {p : ℕ} [hp : Fact p.Prime] (N : ℕ) : (p : ℚ_[p]) ^ N ≠ 0 :=
  pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)

private lemma block_average_sub_volkenbornSum {p : ℕ} [hp : Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] {f : ℤ_[p] → E} {Φ : ℤ_[p] × ℤ_[p] → E}
    (hΦ : ∀ x y : ℤ_[p], f x - f y = ((x - y : ℤ_[p]) : ℚ_[p]) • Φ (x, y))
    {u : ℕ} (hu : 0 < u) (N : ℕ) :
    ((u * p ^ N : ℕ) : ℚ_[p])⁻¹ • ∑ k ∈ Finset.range (u * p ^ N), f (k : ℤ_[p]) -
      volkenbornSum f N = (u : ℚ_[p])⁻¹ • ∑ q ∈ Finset.range u, (q : ℚ_[p]) •
        ∑ r ∈ Finset.range (p ^ N), Φ (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p])) := by
  have hu0 : (u : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have h1 : volkenbornSum f N = ((u : ℚ_[p]) * (p : ℚ_[p]) ^ N)⁻¹ •
      ∑ r ∈ Finset.range (p ^ N), ∑ _q ∈ Finset.range u, f (r : ℤ_[p]) := by
    simp only [volkenbornSum_def, Finset.sum_const, Finset.card_range, ← Finset.smul_sum]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p] u, smul_smul]
    congr 1; field_simp [hu0, pow_p_ne_zero_aux N]
  rw [h1, Nat.cast_mul, Nat.cast_pow, mul_comm u (p ^ N), sum_range_mul_split_aux, ← smul_sub,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ ↦ (Finset.sum_sub_distrib _ _).symm,
    Finset.sum_comm, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hΦ, show ((((r + p ^ N * q : ℕ) : ℤ_[p]) - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
      (p : ℚ_[p]) ^ N * (q : ℚ_[p]) by push_cast; ring, smul_smul]
  congr 1; field_simp [hu0, pow_p_ne_zero_aux (p := p) N]

private theorem isBoundedSMul_padicInt_aux {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] :
    let _ : Module ℤ_[p] E := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
    IsBoundedSMul ℤ_[p] E :=
  let _ : Module ℤ_[p] E := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
  IsBoundedSMul.of_norm_smul_le fun c v ↦ by
    change ‖(algebraMap ℤ_[p] ℚ_[p] c) • v‖ ≤ ‖c‖ * ‖v‖
    rw [norm_smul, _root_.PadicInt.algebraMap_apply, _root_.PadicInt.norm_coe]

private lemma fwdDiff_iter_mahlerPrimitive_zero_aux {p : ℕ} [Fact p.Prime] {E : Type*}
    [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
    [IsUltrametricDist E] [CompleteSpace E] (f : C(ℤ_[p], E)) (n : ℕ) :
    (fwdDiff 1)^[n + 1] (TauCeti.mahlerPrimitive E f) 0 = (fwdDiff 1)^[n] f 0 := by
  have h := DFunLike.congr_fun (TauCeti.mahlerEquiv_mahlerPrimitive E f) (n + 1)
  simpa only [← fwdDiff_iter_zero_eq_mahlerEquiv, cons_apply_succ] using h

section PrimitiveEval
variable {p : ℕ} [Fact p.Prime]

/-- Pointwise Mahler series expansion of `TauCeti.mahlerPrimitive`:
`TauCeti.mahlerPrimitive E f x = ∑' k, ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) • Δ^[k] f 0`. -/
theorem mahlerPrimitive_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
    [IsUltrametricDist E] [CompleteSpace E] (f : C(ℤ_[p], E)) (x : ℤ_[p]) :
    TauCeti.mahlerPrimitive E f x =
      ∑' k : ℕ, ((mahler (k + 1) x : ℤ_[p]) : ℚ_[p]) • (fwdDiff 1)^[k] f 0 := by
  let c : C₀(ℕ, E) := cons 0 (mahlerEquiv (p := p) E f)
  have hc0 : Tendsto c atTop (𝓝 0) := Nat.cofinite_eq_atTop ▸ c.tendsto_cofinite
  rw [← (mahlerEquiv (p := p) E).symm_apply_apply (TauCeti.mahlerPrimitive E f),
    TauCeti.mahlerEquiv_mahlerPrimitive E f]
  change (mahlerEquiv (p := p) E).symm c x = _
  rw [mahlerEquiv_symm_apply, mahlerSeries_apply hc0]
  have hs : Summable (fun n : ℕ ↦ mahler n x • c n) := by
    simpa only [mahlerTerm_apply] using
      (hasSum_apply (hasSum_mahlerSeries (p := p) hc0) x).summable
  rw [hs.tsum_eq_zero_add]
  simp only [c, cons_apply_zero, smul_zero, zero_add, cons_apply_succ,
    ← fwdDiff_iter_zero_eq_mahlerEquiv]
  refine tsum_congr fun k ↦ ?_
  rw [← _root_.PadicInt.algebraMap_apply, algebraMap_smul]

/-- Finite-sum evaluation `TauCeti.mahlerPrimitive E f (m : ℤ_[p]) = ∑ k ∈ Finset.range m, f k`
at `m : ℕ`. -/
theorem mahlerPrimitive_natCast {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E]
    [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
    (f : C(ℤ_[p], E)) (m : ℕ) :
    TauCeti.mahlerPrimitive E f (m : ℤ_[p]) = ∑ k ∈ Finset.range m, f (k : ℤ_[p]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := DFunLike.congr_fun (TauCeti.fwdDiffCLM_mahlerPrimitive E f) (m : ℤ_[p])
    rw [TauCeti.fwdDiffCLM_apply, sub_eq_iff_eq_add] at hstep
    rw [Nat.cast_succ, hstep, ih, Finset.sum_range_succ, add_comm]

end PrimitiveEval

section SchikhofPrimitiveDeriv
variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

private lemma norm_inv_mul_mahlerPrimitive_sub_volkenbornIntegral_le
    [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] {f : ℤ_[p] → E}
    (hf : ContDiffOne f) {η δ₀ : ℝ} (hη : 0 < η) {N₀ : ℕ}
    (hN₁ : ∀ N ≥ N₀, dist (volkenbornSum f N) (volkenbornIntegral f) < η)
    (hN₂ : ∀ N ≥ N₀,
      dist (∑ r ∈ Finset.range (p ^ N), hf.quotient ((r : ℤ_[p]), (r : ℤ_[p]))) 0 < η)
    (huc : ∀ {a b : ℤ_[p] × ℤ_[p]}, dist a b < δ₀ → dist (hf.quotient a) (hf.quotient b) < η)
    (hN₃ : (p : ℝ) ^ (-(N₀ : ℤ)) < δ₀) {m : ℕ} (hm : m ≠ 0)
    (hmnorm : ‖(m : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(N₀ : ℤ))) :
    ‖(m : ℚ_[p])⁻¹ • TauCeti.mahlerPrimitive E hf.toContinuousMap (m : ℤ_[p]) -
      volkenbornIntegral f‖ ≤ η := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  set N : ℕ := padicValNat p m
  have hm_norm_eq : ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(N : ℤ)) := Padic.norm_natCast_eq_zpow hm
  have hN_ge : N₀ ≤ N := by
    have hle : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(N₀ : ℤ)) := by
      rwa [← hm_norm_eq, ← _root_.PadicInt.coe_natCast, _root_.PadicInt.norm_coe]
    have hneg := (zpow_le_zpow_iff_right₀ hp1).mp hle
    omega
  have hdvd : p ^ N ∣ m := by
    dsimp only [N]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p m
  set u : ℕ := m / p ^ N
  have hum : u * p ^ N = m := Nat.div_mul_cancel hdvd
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 ↦ hm (by rw [← hum, hu0, zero_mul])
  have hu_norm : ‖(u : ℚ_[p])‖ = 1 := by
    have hmul : ‖(m : ℚ_[p])‖ = ‖(u : ℚ_[p])‖ * (p : ℝ) ^ (-(N : ℤ)) := by
      rw [← hum, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p,
        zpow_neg, zpow_natCast, inv_pow]
    have hpow_ne : (p : ℝ) ^ (-(N : ℤ)) ≠ 0 := zpow_ne_zero _ hp_pos.ne'
    exact mul_right_cancel₀ hpow_ne (by linarith)
  have hG_nat : TauCeti.mahlerPrimitive E hf.toContinuousMap (m : ℤ_[p]) =
      ∑ k ∈ Finset.range (u * p ^ N), f (k : ℤ_[p]) := by
    rw [hum]; simpa only [ContDiffOne.coe_toContinuousMap] using
      mahlerPrimitive_natCast hf.toContinuousMap m
  have hblock :
      ‖(m : ℚ_[p])⁻¹ • TauCeti.mahlerPrimitive E hf.toContinuousMap (m : ℤ_[p]) -
        volkenbornSum f N‖ ≤ η := by
    rw [hG_nat, ← hum, block_average_sub_volkenbornSum hf.sub_eq_smul_quotient hu_pos N,
      norm_smul, norm_inv, hu_norm, inv_one, one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη.le fun q _ ↦ ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℚ_[p] q)).trans ?_
    rw [show (∑ r ∈ Finset.range (p ^ N),
          hf.quotient (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p]))) =
        (∑ r ∈ Finset.range (p ^ N), hf.quotient ((r : ℤ_[p]), (r : ℤ_[p]))) +
        ∑ r ∈ Finset.range (p ^ N),
          (hf.quotient (((r + p ^ N * q : ℕ) : ℤ_[p]), (r : ℤ_[p])) -
            hf.quotient ((r : ℤ_[p]), (r : ℤ_[p]))) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by abel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · simpa only [dist_zero_right] using (hN₂ N hN_ge).le
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hη.le fun r _ ↦ ?_
      rw [← dist_eq_norm]
      refine (huc ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
        show ((r + p ^ N * q : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
          (p : ℤ_[p]) ^ N * (q : ℤ_[p]) by push_cast; ring,
        norm_mul, _root_.PadicInt.norm_p_pow]
      have hq_le : ‖(q : ℤ_[p])‖ ≤ 1 := _root_.PadicInt.norm_le_one _
      exact ((mul_le_of_le_one_right (zpow_nonneg hp_pos.le _) hq_le).trans
        (zpow_le_zpow_right₀ hp1.le (by omega))).trans_lt hN₃
  have hSN : ‖volkenbornSum f N - volkenbornIntegral f‖ ≤ η := by
    simpa only [dist_eq_norm] using (hN₁ N hN_ge).le
  rw [show (m : ℚ_[p])⁻¹ • TauCeti.mahlerPrimitive E hf.toContinuousMap (m : ℤ_[p]) -
      volkenbornIntegral f =
      ((m : ℚ_[p])⁻¹ • TauCeti.mahlerPrimitive E hf.toContinuousMap (m : ℤ_[p]) -
        volkenbornSum f N) + (volkenbornSum f N - volkenbornIntegral f) by abel]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hblock hSN)

/-- **Schikhof's Mahler primitive derivative theorem**: for every `f ∈ C^1(ℤ_[p], E)`, the
normalized discrete primitive `TauCeti.mahlerPrimitive E hf.toContinuousMap` has pointwise
`p`-adic derivative at `0` equal to `volkenbornIntegral f`. -/
theorem ContDiffOne.hasPadicDerivAt_mahlerPrimitive [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
    {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    HasPadicDerivAt (TauCeti.mahlerPrimitive E hf.toContinuousMap) (volkenbornIntegral f) 0 := by
  let G : C(ℤ_[p], E) := TauCeti.mahlerPrimitive E hf.toContinuousMap
  set I : E := volkenbornIntegral f
  rw [hasPadicDerivAt_iff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  -- Step 1: Choose `N₀` controlling Volkenborn sums, unnormalized `f'` sums, and `hf.quotient`.
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (hasVolkenbornIntegral_iff.mp hf.hasVolkenbornIntegral) η hη
  let dmap : C(ℤ_[p], E) :=
    ⟨fun r ↦ hf.quotient (r, r), hf.quotient.continuous.comp (continuous_id.prodMk continuous_id)⟩
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (tendsto_sum_range_pow_zero dmap) η hη
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf.quotient.continuous) η hη
  obtain ⟨N₃, hN₃⟩ := _root_.PadicInt.exists_pow_neg_lt p hδ₀
  let N₀ : ℕ := max N₁ (max N₂ N₃)
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  -- Step 2: Approximate any nonzero `x ∈ ℤ_[p]` with `‖x‖ < p^(-N₀)` by `m : ℕ` of the same norm.
  refine ⟨(p : ℝ) ^ (-(N₀ : ℤ)), zpow_pos hp_pos _, fun {x} hx0 hxdist ↦ ?_⟩
  rw [dist_zero_right] at hxdist
  have hxc0 : (x : ℚ_[p]) ≠ 0 := fun hc ↦ hx0 (_root_.PadicInt.coe_inj.mp (by simpa using hc))
  let Q : ℤ_[p] → E := fun z ↦ (z : ℚ_[p])⁻¹ • G z
  have hQ_cont : ContinuousAt Q x :=
    (ContinuousAt.inv₀ _root_.PadicInt.isEmbedding_coe_ringHom.continuous.continuousAt hxc0).smul
      G.continuous.continuousAt
  obtain ⟨δ₁, hδ₁, hQδ⟩ := Metric.continuousAt_iff.mp hQ_cont η hη
  obtain ⟨m, hm_dist⟩ := _root_.PadicInt.denseRange_natCast.exists_dist_lt x
    (lt_min hδ₁ (norm_pos_iff.mpr hx0))
  rw [dist_comm, lt_min_iff] at hm_dist
  obtain ⟨hmδ₁, hmx⟩ := hm_dist
  have hm_norm_eq : ‖(m : ℤ_[p])‖ = ‖x‖ := by
    have hlt : ‖(m : ℤ_[p]) - x‖ < ‖x‖ := by rwa [← dist_eq_norm]
    rw [show (m : ℤ_[p]) = x + ((m : ℤ_[p]) - x) by abel,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
  have hm0 : m ≠ 0 := fun h0 ↦ hx0 <| norm_eq_zero.mp <| by
    rw [← hm_norm_eq, h0, Nat.cast_zero, norm_zero]
  -- Step 3: Combine the `m : ℕ` block-average estimate with continuity of `Q` at `x`.
  have hQm : ‖Q (m : ℤ_[p]) - I‖ ≤ η := by
    simpa only [Q, _root_.PadicInt.coe_natCast] using
      norm_inv_mul_mahlerPrimitive_sub_volkenbornIntegral_le hf hη
        (fun N hN ↦ hN₁ N ((le_max_left N₁ _).trans hN))
        (fun N hN ↦ hN₂ N ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hN)))
        (fun h ↦ huc h)
        ((zpow_le_zpow_right₀ hp1.le (by omega)).trans_lt hN₃) hm0
        (hm_norm_eq.trans_le hxdist.le)
  have hQxm : ‖Q x - Q (m : ℤ_[p])‖ ≤ η := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact (hQδ hmδ₁).le
  rw [dist_eq_norm, sub_zero, TauCeti.mahlerPrimitive_apply_zero E hf.toContinuousMap, sub_zero]
  change ‖Q x - I‖ < ε
  refine (le_trans ?_ (max_le hQxm hQm)).trans_lt (half_lt_self hε)
  rw [show Q x - I = (Q x - Q (m : ℤ_[p])) + (Q (m : ℤ_[p]) - I) by abel]
  exact IsUltrametricDist.norm_add_le_max _ _

/-- Pointwise `p`-adic derivative evaluation
`padicDeriv (TauCeti.mahlerPrimitive E hf.toContinuousMap) 0 = volkenbornIntegral f`. -/
theorem ContDiffOne.padicDeriv_mahlerPrimitive_zero [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
    {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    padicDeriv (TauCeti.mahlerPrimitive E hf.toContinuousMap) 0 = volkenbornIntegral f :=
  (ContDiffOne.hasPadicDerivAt_mahlerPrimitive hf).padicDeriv

/-- For every `f ∈ C^1(ℤ_[p], E)`, `(n + 1)⁻¹ • Δ^[n] f 0 → 0` as `n → ∞`. -/
theorem ContDiffOne.tendsto_inv_succ_smul_fwdDiff_zero {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[n] f 0) atTop (𝓝 0) := by
  let _ : Module ℤ_[p] E := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
  have _ : IsBoundedSMul ℤ_[p] E := isBoundedSMul_padicInt_aux (p := p) (E := E)
  have h := (padicDifferentiableAt_zero_iff_tendsto_fwdDiff_succ
    (TauCeti.mahlerPrimitive E hf.toContinuousMap)).mp
    (ContDiffOne.hasPadicDerivAt_mahlerPrimitive hf).padicDifferentiableAt
  exact h.congr fun n ↦ by
    rw [fwdDiff_iter_mahlerPrimitive_zero_aux, ContDiffOne.coe_toContinuousMap]

/-- **Schikhof's Mahler series Volkenborn integral formula (`HasSum` form)**: for every
`f ∈ C^1(ℤ_[p], E)`, the alternating series `∑ (-1)^n (n + 1)⁻¹ • Δ^[n] f 0` converges to
`volkenbornIntegral f`. -/
theorem ContDiffOne.hasSum_volkenbornIntegral_mahler {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    HasSum (fun n : ℕ ↦ (-1 : ℚ_[p]) ^ n • (((n + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[n] f 0))
      (volkenbornIntegral f) := by
  let _ : Module ℤ_[p] E := Module.compHom E (algebraMap ℤ_[p] ℚ_[p])
  have _ : IsBoundedSMul ℤ_[p] E := isBoundedSMul_padicInt_aux (p := p) (E := E)
  have h := hasSum_padicDeriv_zero_of_padicDifferentiableAt
    (ContDiffOne.hasPadicDerivAt_mahlerPrimitive hf).padicDifferentiableAt
  rw [ContDiffOne.padicDeriv_mahlerPrimitive_zero hf] at h
  exact h.congr_fun fun n ↦ by
    rw [fwdDiff_iter_mahlerPrimitive_zero_aux, ContDiffOne.coe_toContinuousMap]

/-- **Schikhof's Mahler series Volkenborn integral formula (`tsum` form)**. -/
theorem ContDiffOne.volkenbornIntegral_eq_tsum_mahler {f : ℤ_[p] → E} (hf : ContDiffOne f) :
    volkenbornIntegral f =
      ∑' n : ℕ, (-1 : ℚ_[p]) ^ n • (((n + 1 : ℕ) : ℚ_[p])⁻¹ • (fwdDiff 1)^[n] f 0) :=
  (ContDiffOne.hasSum_volkenbornIntegral_mahler hf).tsum_eq.symm

end SchikhofPrimitiveDeriv
end MahlerPrimitive

/-! ### 2. Mahler binomial exponentials `(1 + v)^x` on `‖v‖ < 1` -/

section MahlerBinomialPow

section UltrametricHelper
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- If `‖u‖ < 1` and `‖w‖ < 1` in an ultrametric normed field, then `‖u + w + u * w‖ < 1`. -/
theorem norm_add_add_mul_lt_one {u w : K} (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    ‖u + w + u * w‖ < 1 := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · exact (IsUltrametricDist.norm_add_le_max u w).trans_lt (max_lt hu hw)
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg u) hw.le).trans_lt hu

end UltrametricHelper

section BasicDefs
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- The Mahler binomial exponential $(1 + v)^x = \sum_{n=0}^\infty \binom{x}{n} v^n$ on
$\mathbb{Z}_p$ with values in a normed field extension $K / \mathbb{Q}_p$. -/
@[expose] noncomputable def mahlerBinomialPow (v : K) (x : ℤ_[p]) : K :=
  ∑' n : ℕ, algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n

/-- Definitional unfolding of `PaperLib.PadicInt.mahlerBinomialPow`. -/
theorem mahlerBinomialPow_def (v : K) (x : ℤ_[p]) :
    mahlerBinomialPow v x =
      ∑' n : ℕ, algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n := rfl

/-- Evaluation at `v = 0`: `mahlerBinomialPow 0 x = 1` for all `x ∈ ℤ_[p]`. -/
@[simp, grind =] theorem mahlerBinomialPow_zero_left (x : ℤ_[p]) :
    mahlerBinomialPow (0 : K) x = 1 := by
  rw [mahlerBinomialPow_def, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [mahler_apply]

/-- Evaluation at `x = 0`: `mahlerBinomialPow v 0 = 1` for all `v ∈ K`. -/
@[simp, grind =] theorem mahlerBinomialPow_zero_right (v : K) :
    mahlerBinomialPow v (0 : ℤ_[p]) = 1 := by
  rw [mahlerBinomialPow_def, tsum_eq_single 0 fun n hn ↦ ?_]
  · simp [mahler_apply]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [mahler_apply]

/-- At every natural number `m : ℕ`, `mahlerBinomialPow v (m : ℤ_[p]) = (1 + v) ^ m`. -/
@[simp, grind =] theorem mahlerBinomialPow_natCast (v : K) (m : ℕ) :
    mahlerBinomialPow v (m : ℤ_[p]) = (1 + v) ^ m := by
  rw [mahlerBinomialPow_def, tsum_eq_sum (s := Finset.range (m + 1))]
  · rw [add_comm 1 v, add_pow]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [mahler_natCast_eq, _root_.PadicInt.coe_natCast, map_natCast, one_pow, mul_one, mul_comm]
  · intro n hn
    rw [mahler_natCast_eq, Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hn),
      Nat.cast_zero, _root_.PadicInt.coe_zero, map_zero, zero_mul]

private lemma norm_mahlerBinomialPow_term_le (v : K) (n : ℕ) (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n‖ ≤ ‖v‖ ^ n := by
  rw [norm_mul, norm_pow, norm_algebraMap', _root_.PadicInt.norm_coe]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg v) n) (_root_.PadicInt.norm_le_one _)

private noncomputable def mahlerBinomialTermQuotient (v : K) (n : ℕ) : C(ℤ_[p] × ℤ_[p], K) :=
  ⟨fun q ↦ v ^ n * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : K)⁻¹ *
      algebraMap ℚ_[p] K (((mahler k (q.1 - q.2 - 1) * mahler (n - (k + 1)) q.2 : ℤ_[p]) : ℚ_[p])),
    continuous_const.mul <| continuous_finsetSum _ fun k _ ↦ continuous_const.mul <|
      (continuous_algebraMap ℚ_[p] K).comp <|
        _root_.PadicInt.isEmbedding_coe_ringHom.continuous.comp <|
          ((mahler k).continuous.comp
            ((continuous_fst.sub continuous_snd).sub continuous_const)).mul
            ((mahler (n - (k + 1))).continuous.comp continuous_snd)⟩

private lemma mahlerBinomialTerm_sub_eq (v : K) (n : ℕ) (x y : ℤ_[p]) :
    algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n -
      algebraMap ℚ_[p] K ((mahler n y : ℤ_[p]) : ℚ_[p]) * v ^ n =
      ((x - y : ℤ_[p]) : ℚ_[p]) • mahlerBinomialTermQuotient (p := p) v n (x, y) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hvand : mahler n x - mahler n y =
      ∑ k ∈ Finset.range n, mahler (k + 1) (x - y) * mahler (n - (k + 1)) y := by
    have hadd := Ring.add_choose_eq n (Commute.all (x - y) y)
    rw [sub_add_cancel, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at hadd
    simp only [Nat.sub_zero, Ring.choose_zero_right, one_mul, ← mahler_apply] at hadd
    exact sub_eq_of_eq_add hadd
  rw [← sub_mul, ← map_sub, ← _root_.PadicInt.coe_sub, hvand, _root_.PadicInt.coe_sum,
    map_sum, Algebra.smul_def]
  change (∑ k ∈ Finset.range n,
      algebraMap ℚ_[p] K (((mahler (k + 1) (x - y) * mahler (n - (k + 1)) y : ℤ_[p]) : ℚ_[p]))) *
      v ^ n = algebraMap ℚ_[p] K ((x - y : ℤ_[p]) : ℚ_[p]) *
      (v ^ n * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : K)⁻¹ * algebraMap ℚ_[p] K
        (((mahler k (x - y - 1) * mahler (n - (k + 1)) y : ℤ_[p]) : ℚ_[p])))
  rw [mul_left_comm (algebraMap ℚ_[p] K _), Finset.mul_sum, mul_comm _ (v ^ n)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p]))
    (mul_mahler_succ k (x - y))
  simp only [_root_.PadicInt.coe_mul, _root_.PadicInt.coe_natCast, map_mul, map_natCast] at habs
  have hk0 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hm_eq : algebraMap ℚ_[p] K ((mahler (k + 1) (x - y) : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ_[p] K ((x - y : ℤ_[p]) : ℚ_[p]) *
        (((k + 1 : ℕ) : K)⁻¹ *
          algebraMap ℚ_[p] K ((mahler k (x - y - 1) : ℤ_[p]) : ℚ_[p])) := by
    apply mul_left_cancel₀ hk0
    rw [habs]; field_simp [hk0]
  rw [_root_.PadicInt.coe_mul, map_mul, _root_.PadicInt.coe_mul, map_mul, hm_eq]; ring

end BasicDefs

section ContinuityAndAlgebraic
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K]

/-- Summability of the Mahler series defining `mahlerBinomialPow v x` on `‖v‖ < 1`. -/
theorem summable_mahlerBinomialPow_term {v : K} (hv : ‖v‖ < 1) (x : ℤ_[p]) :
    Summable (fun n : ℕ ↦ algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg v) hv)
    fun n ↦ norm_mahlerBinomialPow_term_le v n x

/-- `HasSum` witness for `mahlerBinomialPow v x` on `‖v‖ < 1`. -/
theorem hasSum_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) (x : ℤ_[p]) :
    HasSum (fun n : ℕ ↦ algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n)
      (mahlerBinomialPow v x) :=
  (summable_mahlerBinomialPow_term hv x).hasSum

/-- Continuity of `x ↦ mahlerBinomialPow v x` on `ℤ_[p]` for `‖v‖ < 1`. -/
theorem continuous_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) :
    Continuous (mahlerBinomialPow (p := p) v) :=
  continuous_tsum
    (fun n ↦ ((continuous_algebraMap ℚ_[p] K).comp
      (_root_.PadicInt.isEmbedding_coe_ringHom.continuous.comp (mahler n).continuous)).mul
      continuous_const)
    (summable_geometric_of_lt_one (norm_nonneg v) hv)
    (fun n x ↦ norm_mahlerBinomialPow_term_le (p := p) v n x)

/-- Addition law `(1 + v)^(x + y) = (1 + v)^x * (1 + v)^y` on `ℤ_[p]` for `‖v‖ < 1`. -/
theorem mahlerBinomialPow_add {v : K} (hv : ‖v‖ < 1) (x y : ℤ_[p]) :
    mahlerBinomialPow v (x + y) = mahlerBinomialPow v x * mahlerBinomialPow v y := by
  have hc : Continuous (mahlerBinomialPow (p := p) v) := continuous_mahlerBinomialPow hv
  have h1 : Continuous (fun z : ℤ_[p] × ℤ_[p] ↦ mahlerBinomialPow v (z.1 + z.2)) :=
    hc.comp (continuous_fst.add continuous_snd)
  have h2 :
      Continuous (fun z : ℤ_[p] × ℤ_[p] ↦ mahlerBinomialPow v z.1 * mahlerBinomialPow v z.2) :=
    (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  exact congrFun (((_root_.PadicInt.denseRange_natCast (p := p)).prodMap
    (_root_.PadicInt.denseRange_natCast (p := p))).equalizer
    h1 h2 (funext fun ⟨m, n⟩ ↦ by
      dsimp only [Function.comp_apply, Prod.map_apply]
      rw [← Nat.cast_add, mahlerBinomialPow_natCast, mahlerBinomialPow_natCast,
        mahlerBinomialPow_natCast, pow_add])) (x, y)

/-- Unit-shift law `mahlerBinomialPow v (x + 1) = (1 + v) * mahlerBinomialPow v x` on `‖v‖ < 1`. -/
theorem mahlerBinomialPow_add_one {v : K} (hv : ‖v‖ < 1) (x : ℤ_[p]) :
    mahlerBinomialPow v (x + 1) = (1 + v) * mahlerBinomialPow v x := by
  rw [mahlerBinomialPow_add hv x 1, show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) from rfl,
    mahlerBinomialPow_natCast, pow_one, mul_comm]

section BaseMul
variable [IsUltrametricDist K]

/-- Base multiplication law `(1 + u)^x * (1 + w)^x = (1 + u + w + u * w)^x` for `‖u‖, ‖w‖ < 1`. -/
theorem mahlerBinomialPow_mul_right {u w : K} (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) (x : ℤ_[p]) :
    mahlerBinomialPow u x * mahlerBinomialPow w x = mahlerBinomialPow (u + w + u * w) x := by
  have huw : ‖u + w + u * w‖ < 1 := norm_add_add_mul_lt_one hu hw
  have h1 : Continuous (fun z : ℤ_[p] ↦ mahlerBinomialPow u z * mahlerBinomialPow w z) :=
    (continuous_mahlerBinomialPow (p := p) hu).mul (continuous_mahlerBinomialPow (p := p) hw)
  exact congrFun (_root_.PadicInt.denseRange_natCast.equalizer h1
    (continuous_mahlerBinomialPow (p := p) huw) (funext fun m ↦ by
      dsimp only [Function.comp_apply]
      rw [mahlerBinomialPow_natCast, mahlerBinomialPow_natCast, mahlerBinomialPow_natCast,
        ← mul_pow]
      congr 1; ring)) x

end BaseMul
end ContinuityAndAlgebraic

section StrictC1AndVolkenborn
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K]

include hp in
private lemma norm_mahlerBinomialTermQuotient_le (v : K) (n : ℕ) :
    ‖mahlerBinomialTermQuotient (p := p) v n‖ ≤ (n : ℝ) * ‖v‖ ^ n := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun q ↦ ?_
  change ‖v ^ n * ∑ k ∈ Finset.range n, _‖ ≤ _
  rw [norm_mul, norm_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Nat.cast_nonneg n) fun k hk ↦ ?_)
    (pow_nonneg (norm_nonneg v) n)
  rw [norm_mul, norm_algebraMap', _root_.PadicInt.norm_coe]
  refine (mul_le_of_le_one_right (norm_nonneg _) (_root_.PadicInt.norm_le_one _)).trans ?_
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_natCast_eq_zpow (Nat.succ_ne_zero k), zpow_neg, inv_inv, zpow_natCast]
  have hdvd : p ^ padicValNat p (k + 1) ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k)
    (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (k + 1))
  have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
  exact_mod_cast hdvd.trans hkn

include hp in
private lemma tendsto_norm_mahlerBinomialTermQuotient_zero {v : K} (hv : ‖v‖ < 1) :
    Tendsto (fun n : ℕ ↦ ‖mahlerBinomialTermQuotient (p := p) v n‖) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ norm_nonneg _) (norm_mahlerBinomialTermQuotient_le (p := p) v)
    (tendsto_self_mul_const_pow_of_lt_one (norm_nonneg v) hv)

variable [CompleteSpace K]

private lemma mahlerBinomialPow_c1_core {v : K} (hv : ‖v‖ < 1) :
    let f : ℕ → ℤ_[p] → K :=
      fun n x ↦ algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n
    ContDiffOne (mahlerBinomialPow (p := p) v) ∧
      Summable (fun n ↦ volkenbornIntegral (f n)) ∧
      volkenbornIntegral (mahlerBinomialPow (p := p) v) = ∑' n, volkenbornIntegral (f n) ∧
      ∀ a : ℤ_[p], padicDeriv (mahlerBinomialPow (p := p) v) a =
        ∑' n, mahlerBinomialTermQuotient (p := p) v n (a, a) := by
  let f : ℕ → ℤ_[p] → K := fun n x ↦ algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n
  have hΦ : ∀ n x y, x ≠ y → mahlerBinomialTermQuotient (p := p) v n (x, y) =
      ((x - y : ℤ_[p]) : ℚ_[p])⁻¹ • (f n x - f n y) := fun n x y hxy ↦ by
    have hne : ((x - y : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      fun hc ↦ hxy (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using hc)))
    rw [mahlerBinomialTerm_sub_eq (p := p) v n x y, inv_smul_smul₀ hne]
  have hf0 : Tendsto (fun n : ℕ ↦ ‖f n 0‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_mahlerBinomialPow_term_le (p := p) v n 0)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg v) hv)
  obtain ⟨_, hc1, hsumm_I, htsum_I, hderiv⟩ := volkenbornIntegral_tsum_of_contDiffOne hΦ hf0
    (tendsto_norm_mahlerBinomialTermQuotient_zero (p := p) hv)
  exact ⟨hc1, hsumm_I, htsum_I, hderiv⟩

/-- **Strict $C^1$ regularity of the Mahler binomial exponential**: for every prime `p` (including
`p = 2`) and every `v ∈ K` with `‖v‖ < 1`, `mahlerBinomialPow v` belongs to `C^1(ℤ_[p], K)`. -/
theorem contDiffOne_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) :
    ContDiffOne (mahlerBinomialPow (p := p) v) :=
  (mahlerBinomialPow_c1_core (p := p) hv).1

/-- `HasSum` evaluation of the Volkenborn integral of `mahlerBinomialPow v` on `‖v‖ < 1`. -/
theorem hasSum_volkenbornIntegral_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : K) ^ n * v ^ n / ((n + 1 : ℕ) : K))
      (volkenbornIntegral (mahlerBinomialPow (p := p) v)) := by
  obtain ⟨_, hsumm_I, htsum_I, _⟩ := mahlerBinomialPow_c1_core (p := p) hv
  have hterm : ∀ n : ℕ, volkenbornIntegral
      (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] K ((mahler n x : ℤ_[p]) : ℚ_[p]) * v ^ n) =
      (-1 : K) ^ n * v ^ n / ((n + 1 : ℕ) : K) := fun n ↦ by
    let T : ℚ_[p] →L[ℚ_[p]] K :=
      ⟨{ toFun := fun q ↦ algebraMap ℚ_[p] K q * v ^ n
         map_add' := fun a b ↦ by rw [map_add, add_mul]
         map_smul' := fun c a ↦ by
           simp only [RingHom.id_apply, Algebra.smul_def, map_mul, mul_assoc,
             Algebra.algebraMap_self_apply] },
       (continuous_algebraMap ℚ_[p] K).mul continuous_const⟩
    have h := ((hasVolkenbornIntegral_mahler (p := p) n).map T).volkenbornIntegral_eq
    simpa only [T, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, map_div₀,
      map_pow, map_neg, map_one, map_add, map_natCast, div_mul_eq_mul_div, Nat.cast_add,
      Nat.cast_one] using h
  rw [htsum_I]
  exact hsumm_I.hasSum.congr_fun fun n ↦ (hterm n).symm

/-- Series formula for the Volkenborn integral of `mahlerBinomialPow v` on `‖v‖ < 1`:
`∫ (1 + v)^x dx = ∑' n, (-1)^n * v^n / (n + 1)`. -/
theorem volkenbornIntegral_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) :
    volkenbornIntegral (mahlerBinomialPow (p := p) v) =
      ∑' n : ℕ, (-1 : K) ^ n * v ^ n / ((n + 1 : ℕ) : K) :=
  (hasSum_volkenbornIntegral_mahlerBinomialPow hv).tsum_eq.symm

/-- Unconditional product identity `volkenbornIntegral (mahlerBinomialPow v) * v = degLog 1 v` on
`‖v‖ < 1` (including `v = 0`). -/
theorem volkenbornIntegral_mahlerBinomialPow_mul_eq_degLog {v : K} (hv : ‖v‖ < 1) :
    volkenbornIntegral (mahlerBinomialPow (p := p) v) * v = Padic.degLog (1 : K) v := by
  have h1 := (hasSum_volkenbornIntegral_mahlerBinomialPow (p := p) hv).mul_right v
  have h2 := Padic.hasSum_degLog (p := p) (lam := (1 : K)) (t := v) (by simpa using hv)
  refine (h1.congr_fun fun n ↦ ?_).unique h2
  rw [pow_succ]; ring

/-- Closed-form Volkenborn integral `∫ (1 + v)^x dx = Padic.degLog 1 v / v` for `‖v‖ < 1`,
`v ≠ 0`. -/
theorem volkenbornIntegral_mahlerBinomialPow_eq_degLog_div {v : K} (hv : ‖v‖ < 1) (hv0 : v ≠ 0) :
    volkenbornIntegral (mahlerBinomialPow (p := p) v) = Padic.degLog (1 : K) v / v :=
  eq_div_of_mul_eq hv0 (volkenbornIntegral_mahlerBinomialPow_mul_eq_degLog hv)

/-- Over `ℚ_[p]`, `∫ (1 + v)^x dx = Padic.padicLogOneAdd v / v` for `‖v‖ < 1` and `v ≠ 0`. -/
theorem volkenbornIntegral_mahlerBinomialPow_padic_eq_div {v : ℚ_[p]} (hv : ‖v‖ < 1)
    (hv0 : v ≠ 0) :
    volkenbornIntegral (mahlerBinomialPow (p := p) v) = Padic.padicLogOneAdd v / v := by
  rw [volkenbornIntegral_mahlerBinomialPow_eq_degLog_div hv hv0]
  have hlog := Padic.mul_degLog_eq_padicLogOneAdd (lam := (1 : ℚ_[p])) (t := v) (by simpa using hv)
  simpa only [one_mul] using congrArg (· / v) hlog

private lemma padicDeriv_mahlerBinomialPow_zero {v : K} (hv : ‖v‖ < 1) :
    padicDeriv (mahlerBinomialPow (p := p) v) 0 = Padic.degLog (1 : K) v := by
  rw [(mahlerBinomialPow_c1_core (p := p) hv).2.2.2 0]
  have hsumm : Summable (fun n : ℕ ↦ mahlerBinomialTermQuotient (p := p) v n (0, 0)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
      rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (mahlerBinomialTermQuotient (p := p) v n).norm_coe_le_norm (0, 0))
        (tendsto_norm_mahlerBinomialTermQuotient_zero (p := p) hv)
  rw [hsumm.tsum_eq_zero_add, Padic.degLog_def]
  have hz : mahlerBinomialTermQuotient (p := p) v 0 (0, 0) = 0 := by
    simp [mahlerBinomialTermQuotient]
  rw [hz, zero_add]
  refine tsum_congr fun k ↦ ?_
  change v ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), ((j + 1 : ℕ) : K)⁻¹ *
    algebraMap ℚ_[p] K
      (((mahler j ((0 : ℤ_[p]) - 0 - 1) * mahler (k + 1 - (j + 1)) 0 : ℤ_[p]) : ℚ_[p])) = _
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ ?_, zero_add]
  · rw [Nat.sub_self, sub_self, zero_sub, mahler_neg_one, mahler_apply 0 0,
      Ring.choose_zero_right, mul_one, _root_.PadicInt.coe_pow, _root_.PadicInt.coe_neg,
      _root_.PadicInt.coe_one, map_pow, map_neg, map_one, div_eq_mul_inv]
    ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.sub_ne_zero_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj)))
    simp [hm, mahler_apply]

/-- Pointwise `p`-adic derivative of `mahlerBinomialPow v` on `‖v‖ < 1`:
`padicDeriv (mahlerBinomialPow v) x = Padic.degLog 1 v * mahlerBinomialPow v x`. -/
theorem padicDeriv_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) (x : ℤ_[p]) :
    padicDeriv (mahlerBinomialPow (p := p) v) x =
      Padic.degLog (1 : K) v * mahlerBinomialPow (p := p) v x := by
  have hc1 := contDiffOne_mahlerBinomialPow (p := p) hv
  have hshift := hc1.padicDeriv_comp_add_right x 0
  rw [zero_add, show (fun t : ℤ_[p] ↦ mahlerBinomialPow v (t + x)) =
      (mahlerBinomialPow v) * (fun _ ↦ mahlerBinomialPow v x) from
      funext fun t ↦ mahlerBinomialPow_add hv t x] at hshift
  rw [← hshift]
  have hd := (hc1.hasPadicDerivAt 0).mul
    ((ContDiffOne.const (p := p) (mahlerBinomialPow v x)).hasPadicDerivAt 0)
  rw [padicDeriv_const, mul_zero, add_zero, padicDeriv_mahlerBinomialPow_zero hv] at hd
  exact hd.padicDeriv

/-- Over `ℚ_[p]`, `padicDeriv (mahlerBinomialPow v) x = padicLogOneAdd v * mahlerBinomialPow v x`
for `‖v‖ < 1`. -/
theorem padicDeriv_mahlerBinomialPow_padic {v : ℚ_[p]} (hv : ‖v‖ < 1) (x : ℤ_[p]) :
    padicDeriv (mahlerBinomialPow (p := p) v) x =
      Padic.padicLogOneAdd v * mahlerBinomialPow (p := p) v x := by
  rw [padicDeriv_mahlerBinomialPow hv x]
  have hlog := Padic.mul_degLog_eq_padicLogOneAdd (lam := (1 : ℚ_[p])) (t := v) (by simpa using hv)
  simp only [one_mul] at hlog; rw [hlog]

/-- Strict `p`-adic differentiability of `mahlerBinomialPow v` at every `x : ℤ_[p]` on `‖v‖ < 1`. -/
theorem hasStrictPadicDerivAt_mahlerBinomialPow {v : K} (hv : ‖v‖ < 1) (x : ℤ_[p]) :
    HasStrictPadicDerivAt (mahlerBinomialPow (p := p) v)
      (Padic.degLog (1 : K) v * mahlerBinomialPow (p := p) v x) x := by
  have hc1 := contDiffOne_mahlerBinomialPow (p := p) hv
  rw [← padicDeriv_mahlerBinomialPow hv x, ← hc1.quotient_diag x]
  exact hc1.hasStrictPadicDerivAt x

end StrictC1AndVolkenborn
end MahlerBinomialPow

end PaperLib.PadicInt

/-! ### 3. Falling-factorial product expansion and Volkenborn moments -/

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma descPochhammer_mul_step_int (n m k : ℕ) :
    ((n.choose k * m.choose k * k.factorial) • descPochhammer ℤ (n + m - k)) *
      (X - (m : ℤ[X])) =
    (n.choose k * m.choose k * k.factorial) • descPochhammer ℤ (n + (m + 1) - k) +
      (n.choose (k + 1) * m.choose k * (k + 1).factorial) •
        descPochhammer ℤ (n + m - k) := by
  by_cases hkn : k ≤ n
  · have hch : (n.choose k * m.choose k * k.factorial) * (n - k) =
        n.choose (k + 1) * m.choose k * (k + 1).factorial := by
      have hc := Nat.choose_succ_right_eq n k
      rw [Nat.factorial_succ]
      calc (n.choose k * m.choose k * k.factorial) * (n - k)
          = (n.choose k * (n - k)) * m.choose k * k.factorial := by ring
        _ = (n.choose (k + 1) * (k + 1)) * m.choose k * k.factorial := by rw [hc]
        _ = n.choose (k + 1) * m.choose k * ((k + 1) * k.factorial) := by ring
    rw [smul_mul_assoc, show (X - (m : ℤ[X])) =
        (X - ((n + m - k : ℕ) : ℤ[X])) + ((n - k : ℕ) : ℤ[X]) by
          push_cast [hkn, show k ≤ n + m by omega]; ring,
      mul_add, ← descPochhammer_succ_right, show n + m - k + 1 = n + (m + 1) - k by omega,
      smul_add]
    congr 1
    rw [mul_comm (descPochhammer ℤ _), ← nsmul_eq_mul, smul_smul, hch]
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]

private lemma descPochhammer_mul_eq_sum_int (n m : ℕ) :
    descPochhammer ℤ n * descPochhammer ℤ m =
      ∑ k ∈ Finset.range (m + 1),
        (n.choose k * m.choose k * k.factorial) • descPochhammer ℤ (n + m - k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, ← mul_assoc, ih, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ descPochhammer_mul_step_int n m k, Finset.sum_add_distrib]
    have htop := Finset.sum_range_succ
      (fun k ↦ (n.choose k * m.choose k * k.factorial) • descPochhammer ℤ (n + (m + 1) - k)) (m + 1)
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, zero_mul, zero_smul,
      add_zero] at htop
    rw [← htop, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ'
      (fun k ↦ (n.choose k * (m + 1).choose k * k.factorial) • descPochhammer ℤ (n + (m + 1) - k))
      (m + 1)]
    simp only [Nat.choose_zero_right, Nat.factorial_zero, mul_one, Nat.sub_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + (m + 1) - (k + 1) = n + m - k by omega, ← add_smul, Nat.choose_succ_succ]
    congr 1; ring

/-- **Diagonal Chu--Vandermonde expansion of falling-factorial products**: over any commutative
ring `R`, `X_(n) * X_(m) = ∑ k ∈ range (m + 1), (n.choose k * m.choose k * k!) • X_(n + m - k)`. -/
theorem descPochhammer_mul_eq_sum (R : Type*) [CommRing R] (n m : ℕ) :
    descPochhammer R n * descPochhammer R m =
      ∑ k ∈ Finset.range (m + 1),
        ((n.choose k * m.choose k * k.factorial : ℕ) : R) • descPochhammer R (n + m - k) := by
  simpa only [map_mul, map_sum, map_nsmul, _root_.Polynomial.coe_mapRingHom, descPochhammer_map,
    Nat.cast_smul_eq_nsmul] using
    congrArg (_root_.Polynomial.mapRingHom (Int.castRingHom R))
      (descPochhammer_mul_eq_sum_int n m)

/-- Pointwise `eval` form of `PaperLib.Polynomial.descPochhammer_mul_eq_sum` over any commutative
ring. -/
theorem eval_descPochhammer_mul_eq_sum {R : Type*} [CommRing R] (x : R) (n m : ℕ) :
    (descPochhammer R n).eval x * (descPochhammer R m).eval x =
      ∑ k ∈ Finset.range (m + 1),
        ((n.choose k * m.choose k * k.factorial : ℕ) : R) *
          (descPochhammer R (n + m - k)).eval x := by
  simpa only [map_mul, map_sum, _root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_smul,
    smul_eq_mul] using
    congrArg (_root_.Polynomial.evalRingHom x) (descPochhammer_mul_eq_sum R n m)

/-- Algebra evaluation (`aeval`) form of `PaperLib.Polynomial.descPochhammer_mul_eq_sum`. -/
theorem aeval_descPochhammer_mul_eq_sum {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x : A) (n m : ℕ) :
    aeval x (descPochhammer R n) * aeval x (descPochhammer R m) =
      ∑ k ∈ Finset.range (m + 1),
        ((n.choose k * m.choose k * k.factorial : ℕ) : R) •
          aeval x (descPochhammer R (n + m - k)) := by
  simpa only [map_mul, map_sum, map_smul] using
    congrArg (aeval x) (descPochhammer_mul_eq_sum R n m)

end PaperLib.Polynomial

namespace PaperLib.PadicInt

open _root_.PadicInt

section FallingFactorialMoments
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

/-- `HasVolkenbornIntegral` of a single falling factorial `x_(n)` over `K / ℚ_[p]`:
`∫ x_(n) dx = (-1)^n * n! / (n + 1)`. -/
theorem hasVolkenbornIntegral_descPochhammer (n : ℕ) :
    HasVolkenbornIntegral
      (fun x : ℤ_[p] ↦ (descPochhammer K n).eval (algebraMap ℚ_[p] K (x : ℚ_[p])))
      ((-1 : K) ^ n * (n.factorial : K) / ((n + 1 : ℕ) : K)) := by
  let T : ℚ_[p] →L[ℚ_[p]] K :=
    ⟨{ toFun := fun q ↦ (n.factorial : K) * algebraMap ℚ_[p] K q
       map_add' := fun a b ↦ by rw [map_add, mul_add]
       map_smul' := fun c a ↦ by
         simp only [RingHom.id_apply, Algebra.smul_def, map_mul, mul_left_comm,
           Algebra.algebraMap_self_apply] },
     continuous_const.mul (continuous_algebraMap ℚ_[p] K)⟩
  have h := (hasVolkenbornIntegral_mahler (p := p) n).map T
  convert h.congr (fun x ↦ ?_) using 1
  · simp only [T, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, map_div₀,
      map_pow, map_neg, map_one, map_add, map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  · have hfac := DFunLike.congr_fun (TauCeti.factorial_smul_mahler (p := p) n) x
    change n.factorial • mahler n x = (descPochhammer ℤ_[p] n).eval x at hfac
    have hc := congrArg (TauCeti.padicIntAlgebraMap p K) hfac
    rw [nsmul_eq_mul, map_mul, map_natCast, ← _root_.Polynomial.eval_map_apply,
      descPochhammer_map] at hc
    simpa only [T, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      TauCeti.padicIntAlgebraMap_apply] using hc

/-- Volkenborn integral of a single falling factorial `x_(n)` over `K / ℚ_[p]`. -/
theorem volkenbornIntegral_descPochhammer (n : ℕ) :
    volkenbornIntegral
      (fun x : ℤ_[p] ↦ (descPochhammer K n).eval (algebraMap ℚ_[p] K (x : ℚ_[p]))) =
      (-1 : K) ^ n * (n.factorial : K) / ((n + 1 : ℕ) : K) :=
  (hasVolkenbornIntegral_descPochhammer n).volkenbornIntegral_eq

/-- **Volkenborn integral of falling-factorial products** over any normed field extension
`K / ℚ_[p]`, expanding `∫ x_(n) x_(m) dx` as the alternating diagonal Chu--Vandermonde sum over
`k ∈ Finset.range (m + 1)`. -/
theorem volkenbornIntegral_descPochhammer_mul (n m : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦
      (descPochhammer K n).eval (algebraMap ℚ_[p] K (x : ℚ_[p])) *
        (descPochhammer K m).eval (algebraMap ℚ_[p] K (x : ℚ_[p]))) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : K) ^ (m + n - k) * (n.choose k : K) * (m.choose k : K) *
          ((k.factorial : K) * ((n + m - k).factorial : K) /
            ((n + m - k + 1 : ℕ) : K)) := by
  let c : ℕ → K := fun k ↦ ((n.choose k * m.choose k * k.factorial : ℕ) : K)
  let mulC : K → K →L[ℚ_[p]] K := fun a ↦
    ⟨LinearMap.mulLeft ℚ_[p] a, continuous_const.mul continuous_id⟩
  have hsum := HasVolkenbornIntegral.sum (Finset.range (m + 1)) fun k _ ↦
    (hasVolkenbornIntegral_descPochhammer (p := p) (K := K) (n + m - k)).map (mulC (c k))
  have heq := (hsum.congr fun x ↦
    (Polynomial.eval_descPochhammer_mul_eq_sum (algebraMap ℚ_[p] K (x : ℚ_[p])) n m).symm
    ).volkenbornIntegral_eq
  rw [heq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change c k * ((-1 : K) ^ (n + m - k) * ((n + m - k).factorial : K) /
    ((n + m - k + 1 : ℕ) : K)) = _
  dsimp only [c]
  rw [Nat.cast_mul, Nat.cast_mul, add_comm n m]
  ring

/-- `ℚ_[p]` specialization of `PaperLib.PadicInt.volkenbornIntegral_descPochhammer_mul`. -/
theorem volkenbornIntegral_descPochhammer_mul_padic (n m : ℕ) :
    volkenbornIntegral (fun x : ℤ_[p] ↦
      (descPochhammer ℚ_[p] n).eval (x : ℚ_[p]) *
        (descPochhammer ℚ_[p] m).eval (x : ℚ_[p])) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℚ_[p]) ^ (m + n - k) * (n.choose k : ℚ_[p]) * (m.choose k : ℚ_[p]) *
          ((k.factorial : ℚ_[p]) * ((n + m - k).factorial : ℚ_[p]) /
            ((n + m - k + 1 : ℕ) : ℚ_[p])) := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
    volkenbornIntegral_descPochhammer_mul (p := p) (K := ℚ_[p]) n m

end FallingFactorialMoments

/-! ### 4. Non-vacuity and sharpness witnesses on `ℚ_[2]`, `ℂ_[2]`, and `ℚ_[3]` -/

section Witnesses

private lemma norm_two_padic_two_lt_one : ‖(2 : ℚ_[2])‖ < 1 := by
  rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- Active dyadic witness: `mahlerBinomialPow (2 : ℚ_[2])` belongs to `C^1(ℤ_[2], ℚ_[2])` even at
the $2$-adic exponential radius boundary `‖(2 : ℚ_[2])‖ = 1/2 = Padic.expRadius 2`. -/
theorem contDiffOne_mahlerBinomialPow_two_padic_two :
    ContDiffOne (mahlerBinomialPow (p := 2) (2 : ℚ_[2])) :=
  contDiffOne_mahlerBinomialPow norm_two_padic_two_lt_one

/-- Dyadic Volkenborn integral evaluation `∫ (1 + 2)^x dx = padicLogOneAdd 2 / 2` in `ℚ_[2]`. -/
theorem volkenbornIntegral_mahlerBinomialPow_two_padic_two :
    volkenbornIntegral (mahlerBinomialPow (p := 2) (2 : ℚ_[2])) =
      Padic.padicLogOneAdd (2 : ℚ_[2]) / 2 :=
  volkenbornIntegral_mahlerBinomialPow_padic_eq_div norm_two_padic_two_lt_one (by norm_num)

/-- Active field-extension witness on `ℂ_[2]` at the dyadic exponential radius boundary `v = 2`. -/
theorem contDiffOne_mahlerBinomialPow_two_padicComplex_two :
    ContDiffOne (mahlerBinomialPow (p := 2) (2 : ℂ_[2])) := by
  have h2 : ‖(2 : ℂ_[2])‖ < 1 := by
    have hn := TauCeti.norm_natCast_eq_norm_padic (p := 2) (K := ℂ_[2]) 2
    simpa only [Nat.cast_ofNat] using hn.trans_lt norm_two_padic_two_lt_one
  exact contDiffOne_mahlerBinomialPow h2

-- Combined dyadic boundary non-vacuity witness showing that `v = 2 ∈ ℚ_[2]` sits at the exact
-- exponential convergence boundary `‖2‖ = 1/2 = expRadius 2` outside `IsLogExpConvergent`, while
-- `mahlerBinomialPow 2` remains strictly `C^1` on `ℤ_[2]` with Volkenborn integral
-- `padicLogOneAdd 2 / 2`.
example :
    ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ ∧
      (2 : ℝ)⁻¹ = Padic.expRadius 2 ∧
      ¬ Padic.IsLogExpConvergent (2 : ℚ_[2]) ∧
      ContDiffOne (mahlerBinomialPow (p := 2) (2 : ℚ_[2])) ∧
      volkenbornIntegral (mahlerBinomialPow (p := 2) (2 : ℚ_[2])) =
        Padic.padicLogOneAdd (2 : ℚ_[2]) / 2 :=
  ⟨by rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]; norm_num,
   Padic.expRadius_two.symm,
   Padic.not_isLogExpConvergent_two,
   contDiffOne_mahlerBinomialPow_two_padic_two,
   volkenbornIntegral_mahlerBinomialPow_two_padic_two⟩

/-- Sharpness witness on the unit circle `‖v‖ = 1`: at `v = 1 ∈ ℚ_[3]` and `x = -1 ∈ ℤ_[3]`, the
defining Mahler series `n ↦ (mahler n (-1) : ℚ_[3]) * 1 ^ n` is not summable. -/
theorem not_summable_mahlerBinomialPow_term_one_padic_three :
    ¬ Summable (fun n : ℕ ↦ ((mahler n (-1 : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) * (1 : ℚ_[3]) ^ n) := by
  intro hs
  have ht := tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero
  have h1 : ∀ n : ℕ, ‖((mahler n (-1 : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) * (1 : ℚ_[3]) ^ n‖ = 1 :=
    fun n ↦ by rw [mahler_neg_one, one_pow, mul_one, _root_.PadicInt.coe_pow,
      _root_.PadicInt.coe_neg, _root_.PadicInt.coe_one, norm_pow, norm_neg, norm_one, one_pow]
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall fun n ↦ (h1 n).ge)
  linarith

/-- Concrete falling-factorial moment check on `ℤ_[2]`:
`∫ x_(1) * x_(1) dx = ∫ x^2 dx = 2/3 - 1/2 = 1/6`. -/
theorem volkenbornIntegral_descPochhammer_mul_one_one_padic_two :
    volkenbornIntegral (fun x : ℤ_[2] ↦
      (descPochhammer ℚ_[2] 1).eval (x : ℚ_[2]) *
        (descPochhammer ℚ_[2] 1).eval (x : ℚ_[2])) = (6 : ℚ_[2])⁻¹ := by
  rw [volkenbornIntegral_descPochhammer_mul_padic 1 1, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

end Witnesses

end PaperLib.PadicInt
