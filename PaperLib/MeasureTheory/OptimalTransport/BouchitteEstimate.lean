/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.LipschitzDomain
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Bouchitté–Jimenez–Mahadevan $L^\infty$–$L^p$ Wasserstein Estimate

Under standard Lean axioms, this module formalizes the quantitative $L^\infty$–$L^p$ Wasserstein
estimate of Bouchitté, Jimenez, and Mahadevan on bounded connected open domains $\Omega$ in a
finite-dimensional real inner product space $V$ satisfying the uniform cone property
(`EuclideanGeometry.HasUniformConeProperty`) or having Lipschitz boundary
(`EuclideanGeometry.HasLipschitzBoundary`, `Set.IsLipschitzDomain`, `Set.IsLipschitzDomainWith`,
or `MeasureTheory.IsBoundedLipschitzDomain`):

$$
  W_\infty(\mu, \nu)^{p + \dim V}
    \le C \, \mathrm{ess\,sup}_{x \in \Omega} f(x)^{-1} \, W_p(\mu, \nu)^p,
$$

where $\mu = f\,\mathrm{vol}$ is concentrated on $\Omega$, $\nu$ is concentrated on
$\overline{\Omega}$, $p > 1$, and $C \in (0, \infty)$ depends only on $V$, $\mathrm{vol}$,
$\Omega$, and $p$.

## Main results

- `MeasureTheory.wassersteinEDist_top_rpow_le_of_hasUniformConeProperty`: uniform
  $W_\infty(\mu, \nu)^{p + \dim V} \le C \, \mathrm{ess\,sup}_\Omega (f^{-1}) \, W_p(\mu, \nu)^p$
  estimate on bounded connected open domains with `EuclideanGeometry.HasUniformConeProperty`.
- `MeasureTheory.wassersteinEDist_top_rpow_le_of_hasLipschitzBoundary`: specialization to
  bounded connected open domains with `EuclideanGeometry.HasLipschitzBoundary`.
- `MeasureTheory.wassersteinEDist_top_rpow_le_of_absolutelyContinuous_hasLipschitzBoundary`:
  Radon–Nikodym formulation for $\mu \ll \mathrm{vol}$ with $f = \frac{d\mu}{d\mathrm{vol}}$.
- `MeasureTheory.wassersteinEDist_top_rpow_le_euclidean`: specialization to
  `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume` and exponent $p + n$.
- `MeasureTheory.wassersteinEDist_top_rpow_le_of_isLipschitzDomain`: specialization to bounded
  connected domains satisfying `Set.IsLipschitzDomain Ω E`.
- `MeasureTheory.wassersteinEDist_top_rpow_le_of_isLipschitzDomainWith`: specialization to bounded
  connected domains whose image under an affine isometry satisfies `Set.IsLipschitzDomainWith`.
- `MeasureTheory.wassersteinEDist_top_rpow_le_of_isBoundedLipschitzDomain`: specialization to
  connected `MeasureTheory.IsBoundedLipschitzDomain` sets in `EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.exists_bouchitteEstimate_witness_euclideanSpace_fin_two`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with $\Omega = B(0, 1)$, uniform density on $\Omega$, Dirac target
  $\nu = \delta_0$, and $p = 2$.

## References

* G. Bouchitté, C. Jimenez, and M. Rajesh, *A new $L^\infty$ estimate in optimal mass transport*,
  Proc. Amer. Math. Soc. **135** (2007), no. 11, 3525–3536,
  doi:10.1090/s0002-9939-07-08877-6.
* G. Bouchitté, C. Jimenez, and R. Mahadevan, *Asymptotic analysis of a class of optimal location
  problems*, J. Math. Pures Appl. **95** (2011), no. 4, 382–419,
  doi:10.1016/j.matpur.2010.10.009.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians: Calculus of Variations, PDEs,
  and Modeling*, Birkhäuser, 2015, doi:10.1007/978-3-319-20828-2, ISBN 978-3-319-20827-5.
* C. Villani, *Optimal Transport: Old and New*, Springer-Verlag, Berlin, 2009,
  doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
* Gennaro Auricchio, Marco Veneroni, *On the Structure of Optimal Transportation Plans between
  Discrete Measures*, arXiv:2104.13106 (2021) (source licensed under CC BY 4.0).

## Tags

optimal transport, Wasserstein distance, uniform cone property, Lipschitz domain,
cyclical monotonicity
-/

public section

noncomputable section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

section Helpers

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, a i ^ p ≤ (∑ i ∈ s, a i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [(zero_lt_one.trans_le hp).ne']
  | @insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    calc
      a x ^ p + ∑ i ∈ s, a i ^ p ≤ a x ^ p + (∑ i ∈ s, a i) ^ p := by gcongr; exact ih hs0
      _ ≤ (a x + ∑ i ∈ s, a i) ^ p := Real.add_rpow_le_rpow_add hx0 hsum0 hp

private lemma rpow_add_le_two_rpow_mul_sum {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hp

private lemma rpow_add_delta_uv_le {A δ uv p : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) (huv : 0 ≤ uv)
    (hp : 1 ≤ p) :
    (A + (δ + uv)) ^ p ≤
      2 ^ (p - 1) * A ^ p + 4 ^ (p - 1) * (δ ^ p + uv ^ p) := by
  have h1 : (A + (δ + uv)) ^ p ≤ 2 ^ (p - 1) * (A ^ p + (δ + uv) ^ p) :=
    rpow_add_le_two_rpow_mul_sum hA (add_nonneg hδ huv) hp
  have h2 : (δ + uv) ^ p ≤ 2 ^ (p - 1) * (δ ^ p + uv ^ p) :=
    rpow_add_le_two_rpow_mul_sum hδ huv hp
  have h2_nonneg : (0 : ℝ) ≤ 2 ^ (p - 1) := by positivity
  have h4 : (2 : ℝ) ^ (p - 1) * 2 ^ (p - 1) = 4 ^ (p - 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  calc
    (A + (δ + uv)) ^ p ≤ 2 ^ (p - 1) * A ^ p + 2 ^ (p - 1) * (δ + uv) ^ p := by
      linarith
    _ ≤ 2 ^ (p - 1) * A ^ p + 2 ^ (p - 1) * (2 ^ (p - 1) * (δ ^ p + uv ^ p)) := by
      gcongr
    _ = 2 ^ (p - 1) * A ^ p + 4 ^ (p - 1) * (δ ^ p + uv ^ p) := by
      rw [← mul_assoc, h4]

private lemma rpow_delta_uv_le {δ uv p : ℝ} (hδ : 0 ≤ δ) (huv : 0 ≤ uv) (hp : 1 ≤ p) :
    (δ + uv) ^ p ≤ 4 ^ (p - 1) * (δ ^ p + uv ^ p) := by
  have h1 : (δ + uv) ^ p ≤ 2 ^ (p - 1) * (δ ^ p + uv ^ p) :=
    rpow_add_le_two_rpow_mul_sum hδ huv hp
  have h2_le_4 : (2 : ℝ) ^ (p - 1) ≤ 4 ^ (p - 1) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (sub_nonneg.mpr hp)
  have hsum : 0 ≤ δ ^ p + uv ^ p := add_nonneg (Real.rpow_nonneg hδ p) (Real.rpow_nonneg huv p)
  exact h1.trans (mul_le_mul_of_nonneg_right h2_le_4 hsum)

private def subChain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} (M : ℕ) (q : Fin (m + 1) → V) (j : Fin (m * M + 1)) : V :=
  if hj : (j : ℕ) < m * M then
    let j' : Fin (m * M) := ⟨j, hj⟩
    let k : Fin m := j'.divNat
    let s : ℝ := (j'.modNat : ℕ)
    (1 - s / M) • q k.castSucc + (s / M) • q k.succ
  else
    q ⟨m, Nat.lt_succ_self m⟩

private lemma subChain_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (q : Fin (m + 1) → V) :
    subChain M q 0 = q 0 := by
  have hmul : 0 < m * M := Nat.mul_pos hm hM
  have hdiv : (⟨0, hmul⟩ : Fin (m * M)).divNat = ⟨0, hm⟩ := Fin.ext (Nat.zero_div M)
  have hmod : ((⟨0, hmul⟩ : Fin (m * M)).modNat : ℕ) = 0 := Nat.zero_mod M
  simp only [subChain, Fin.val_zero, hmul, ↓reduceDIte, hdiv, hmod, Nat.cast_zero, zero_div,
    sub_zero, one_smul, zero_smul, add_zero]
  rfl

private lemma subChain_last {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (q : Fin (m + 1) → V) :
    subChain M q ⟨m * M, Nat.lt_succ_self (m * M)⟩ = q ⟨m, Nat.lt_succ_self m⟩ := by
  simp [subChain]

private lemma subChain_castSucc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (q : Fin (m + 1) → V) (j : Fin (m * M)) :
    subChain M q j.castSucc =
      (1 - ((j.modNat : ℕ) : ℝ) / M) • q j.divNat.castSucc +
        (((j.modNat : ℕ) : ℝ) / M) • q j.divNat.succ := by
  simp [subChain]

private lemma subChain_mem_segment_params {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (hM : 0 < M) (q : Fin (m + 1) → V) (j : Fin (m * M)) :
    (((j.modNat : ℕ) : ℝ) / M) ∈ Set.Icc (0 : ℝ) 1 ∧
      subChain M q j.castSucc =
        (1 - ((j.modNat : ℕ) : ℝ) / M) • q j.divNat.castSucc +
          (((j.modNat : ℕ) : ℝ) / M) • q j.divNat.succ := by
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩, subChain_castSucc q j⟩
  rw [div_le_one (Nat.cast_pos.mpr hM)]
  exact_mod_cast j.modNat.isLt.le

private lemma subChain_succ_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (hM : 0 < M) (q : Fin (m + 1) → V) (j : Fin (m * M)) :
    subChain M q j.succ =
      (1 - ((((j.modNat : ℕ) + 1 : ℕ) : ℝ) / M)) • q j.divNat.castSucc +
        ((((j.modNat : ℕ) + 1 : ℕ) : ℝ) / M) • q j.divNat.succ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hdm : (j : ℕ) = M * (j.divNat : ℕ) + (j.modNat : ℕ) := by
    change (j : ℕ) = M * ((j : ℕ) / M) + (j : ℕ) % M
    exact (Nat.div_add_mod (j : ℕ) M).symm
  by_cases hmod : (j.modNat : ℕ) + 1 < M
  · have hsucc_lt : (j.succ : ℕ) < m * M := by
      have hk : (j.divNat : ℕ) + 1 ≤ m := j.divNat.isLt
      have h1 : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
      have h2 : (j : ℕ) + 1 < M * ((j.divNat : ℕ) + 1) := by rw [hdm]; nlinarith
      exact h1.symm ▸ h2.trans_le (by nlinarith)
    have hdiv_eq : (⟨(j.succ : ℕ), hsucc_lt⟩ : Fin (m * M)).divNat = j.divNat := by
      ext
      change ((j : ℕ) + 1) / M = (j.divNat : ℕ)
      rw [hdm, add_assoc, Nat.mul_add_div hM, Nat.div_eq_of_lt hmod, add_zero]
    have hmod_eq : ((⟨(j.succ : ℕ), hsucc_lt⟩ : Fin (m * M)).modNat : ℕ) =
        (j.modNat : ℕ) + 1 := by
      change ((j : ℕ) + 1) % M = (j.modNat : ℕ) + 1
      rw [hdm, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
    simp only [subChain, hsucc_lt, ↓reduceDIte, hdiv_eq, hmod_eq]
  · have hmod_eq_pred : (j.modNat : ℕ) + 1 = M := by
      have := j.modNat.isLt
      omega
    have hdiv_succ_eq : (j.succ : ℕ) = ((j.divNat : ℕ) + 1) * M := by
      rw [Fin.val_succ, hdm, Nat.add_one_mul, mul_comm M _]
      omega
    have hratio : ((((j.modNat : ℕ) + 1 : ℕ) : ℝ) / M) = 1 := by
      rw [hmod_eq_pred, div_self hM_ne]
    rw [hratio, sub_self, zero_smul, one_smul, zero_add]
    by_cases hk : (j.divNat : ℕ) + 1 < m
    · have hsucc_lt : (j.succ : ℕ) < m * M := by
        rw [hdiv_succ_eq]
        exact Nat.mul_lt_mul_of_pos_right hk hM
      have hdiv_eq : (⟨(j.succ : ℕ), hsucc_lt⟩ : Fin (m * M)).divNat =
          ⟨(j.divNat : ℕ) + 1, hk⟩ := by
        ext
        change (j.succ : ℕ) / M = (j.divNat : ℕ) + 1
        rw [hdiv_succ_eq, Nat.mul_div_cancel _ hM]
      have hmod_eq : ((⟨(j.succ : ℕ), hsucc_lt⟩ : Fin (m * M)).modNat : ℕ) = 0 := by
        change (j.succ : ℕ) % M = 0
        rw [hdiv_succ_eq, Nat.mul_mod_left]
      simp only [subChain, hsucc_lt, ↓reduceDIte, hdiv_eq, hmod_eq, Nat.cast_zero, zero_div,
        sub_zero, one_smul, zero_smul, add_zero]
      rfl
    · have hk_eq : (j.divNat : ℕ) + 1 = m := by
        have := j.divNat.isLt
        omega
      have hnot : ¬ (j.succ : ℕ) < m * M := by rw [hdiv_succ_eq, hk_eq]; exact lt_irrefl _
      simp only [subChain, hnot, ↓reduceDIte]
      congr 1
      ext
      change m = (j.divNat : ℕ) + 1
      exact hk_eq.symm

private lemma subChain_succ_sub_castSucc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (hM : 0 < M) (q : Fin (m + 1) → V) (j : Fin (m * M)) :
    subChain M q j.succ - subChain M q j.castSucc =
      (1 / (M : ℝ)) • (q j.divNat.succ - q j.divNat.castSucc) := by
  rw [subChain_succ_eq hM q j, subChain_castSucc q j]
  set t₁ : ℝ := ((j.modNat : ℕ) : ℝ) / M
  have ht₂ : ((((j.modNat : ℕ) + 1 : ℕ) : ℝ) / M) = t₁ + 1 / (M : ℝ) := by
    push_cast [t₁]
    ring
  rw [ht₂]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  calc
    (1 - (t₁ + 1 / (M : ℝ))) • q j.divNat.castSucc +
        (t₁ + 1 / (M : ℝ)) • q j.divNat.succ -
        ((1 - t₁) • q j.divNat.castSucc + t₁ • q j.divNat.succ)
        = (1 / (M : ℝ)) • (q j.divNat.succ - q j.divNat.castSucc) := by module

private lemma sum_norm_subChain_rpow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m M : ℕ} (hM : 0 < M) (q : Fin (m + 1) → V) {p : ℝ} (hp : 1 < p) :
    ∑ j : Fin (m * M), ‖subChain M q j.succ - subChain M q j.castSucc‖ ^ p =
      (M : ℝ) ^ (1 - p) * ∑ k : Fin m, ‖q k.succ - q k.castSucc‖ ^ p := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hterm : ∀ j : Fin (m * M),
      ‖subChain M q j.succ - subChain M q j.castSucc‖ ^ p =
        (M : ℝ) ^ (-p) * ‖q j.divNat.succ - q j.divNat.castSucc‖ ^ p := fun j ↦ by
    rw [subChain_succ_sub_castSucc hM q j, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _), one_div, Real.inv_rpow hM_pos.le,
      Real.rpow_neg hM_pos.le]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (finProdFinEquiv : Fin m × Fin M ≃ Fin (m * M))
    (fun ks ↦ (M : ℝ) ^ (-p) * ‖q (finProdFinEquiv ks).divNat.succ -
      q (finProdFinEquiv ks).divNat.castSucc‖ ^ p)
    (fun j ↦ (M : ℝ) ^ (-p) * ‖q j.divNat.succ - q j.divNat.castSucc‖ ^ p) (fun _ ↦ rfl)]
  have hdiv : ∀ ks : Fin m × Fin M, (finProdFinEquiv ks).divNat = ks.1 := fun ks ↦ by
    have := finProdFinEquiv.left_inv ks
    exact congrArg Prod.fst this
  simp_rw [hdiv]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← mul_assoc, ← Real.rpow_one_add' hM_pos.le (by linarith : 1 + (-p) ≠ 0),
    show (1 : ℝ) + -p = 1 - p by ring]

private lemma cyclic_chain_shifted_term_le {V : Type*} [NormedAddCommGroup V]
    {x_k x_next y_next z_k z_next : V} {p δ u_k u_next : ℝ} (hp1 : 1 ≤ p)
    (hδ : ‖z_k - z_next‖ = δ) (hxk : ‖x_k - z_k‖ ≤ u_k) (hxnext : ‖x_next - z_next‖ ≤ u_next)
    (hδ0 : 0 ≤ δ) (hu_k0 : 0 ≤ u_k) (hu_next0 : 0 ≤ u_next) :
    ‖x_k - y_next‖ ^ p ≤
      2 ^ (p - 1) * ‖x_next - y_next‖ ^ p + 4 ^ (p - 1) * (δ ^ p + (u_k + u_next) ^ p) := by
  have htri : ‖x_k - y_next‖ ≤ ‖x_next - y_next‖ + (δ + (u_k + u_next)) := by
    rw [norm_sub_rev] at hxnext
    have h1 := norm_sub_le_norm_sub_add_norm_sub x_k x_next y_next
    have h2 := norm_sub_le_norm_sub_add_norm_sub x_k z_k x_next
    have h3 := norm_sub_le_norm_sub_add_norm_sub z_k z_next x_next
    linarith
  have hpow : ‖x_k - y_next‖ ^ p ≤ (‖x_next - y_next‖ + (δ + (u_k + u_next))) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)
  exact hpow.trans (rpow_add_delta_uv_le (norm_nonneg _) hδ0 (add_nonneg hu_k0 hu_next0) hp1)

private lemma cyclic_chain_closing_term_le {V : Type*} [NormedAddCommGroup V]
    {x_last z_prev z_last y₀ : V} {p δ u_prev u_last : ℝ} (hp1 : 1 ≤ p)
    (hδ : ‖z_prev - z_last‖ = δ) (hxlast : ‖x_last - z_prev‖ ≤ u_prev)
    (hylast : ‖z_last - y₀‖ ≤ u_last) (hδ0 : 0 ≤ δ) (hu_p0 : 0 ≤ u_prev) (hu_l0 : 0 ≤ u_last) :
    ‖x_last - y₀‖ ^ p ≤ 4 ^ (p - 1) * (δ ^ p + (u_prev + u_last) ^ p) := by
  have htri : ‖x_last - y₀‖ ≤ δ + (u_prev + u_last) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub x_last z_last y₀
    have h2 := norm_sub_le_norm_sub_add_norm_sub x_last z_prev z_last
    linarith
  have hpow : ‖x_last - y₀‖ ^ p ≤ (δ + (u_prev + u_last)) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) htri (by positivity)
  exact hpow.trans (rpow_delta_uv_le hδ0 (add_nonneg hu_p0 hu_l0) hp1)

private lemma cyclic_chain_lower_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set (V × V)} {p : ℝ} (hp : 1 < p)
    (hcm : TauCeti.IsCyclicallyMonotone (fun z : V × V ↦ ‖z.1 - z.2‖ ^ p) S)
    {x₀ y₀ : V} (hxy₀ : (x₀, y₀) ∈ S)
    {m M : ℕ} (hm : 1 ≤ m) (hM : 2 ≤ M) {q : Fin (m + 1) → V}
    {c_rad c_len α : ℝ} (hc_rad : 0 < c_rad) (hc_len : 0 < c_len) (hα_pos : 0 < α)
    (hL_pos : 0 < ‖x₀ - y₀‖)
    (hq0 : ‖q 0 - x₀‖ ≤ α * ‖x₀ - y₀‖)
    (hqm : ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * ‖x₀ - y₀‖)
    (hqlen : ∑ k : Fin m, ‖q k.succ - q k.castSucc‖ ≤ c_len * ‖x₀ - y₀‖)
    (hM_bd : 4 ^ (p - 1) * (M : ℝ) ^ (1 - p) * c_len ^ p ≤ 1 / 4)
    (hα_bd : 4 ^ (p - 1) * ((m * M : ℕ) : ℝ) * (2 * max 1 c_rad) ^ p * α ^ p ≤ 1 / 4)
    {x_in : Fin (m * M - 1) → V × V}
    (hx_mem : ∀ j : Fin (m * M - 1),
      x_in j ∈ S ∧
        ‖(x_in j).1 - subChain M q ⟨(j : ℕ) + 1, by omega⟩‖ < c_rad * α * ‖x₀ - y₀‖) :
    (1 / 2) * ‖x₀ - y₀‖ ^ p ≤
      (2 ^ (p - 1) - 1) * ∑ j : Fin (m * M - 1), ‖(x_in j).1 - (x_in j).2‖ ^ p := by
  -- Step 1: Assemble the closed cycle of pairs `(x i, y i) ∈ S` and perturbation radii `u i`.
  set L : ℝ := ‖x₀ - y₀‖
  let K' : ℕ := m * M - 1
  have hK'_pos : 1 ≤ K' := by
    have : 2 ≤ m * M := Nat.le_mul_of_pos_left M hm |>.trans' hM
    omega
  have hK_eq : m * M = K' + 1 := by
    have : 1 ≤ m * M := Nat.le_mul_of_pos_left M hm |>.trans' (by omega)
    omega
  let z : Fin (K' + 2) → V := fun i ↦ subChain M q ⟨i, by omega⟩
  let x : Fin (K' + 1) → V := fun i ↦ if hi : (i : ℕ) = 0 then x₀ else (x_in ⟨i - 1, by omega⟩).1
  let y : Fin (K' + 1) → V := fun i ↦ if hi : (i : ℕ) = 0 then y₀ else (x_in ⟨i - 1, by omega⟩).2
  have hmem_xy : ∀ i : Fin (K' + 1), (x i, y i) ∈ S := fun i ↦ by
    dsimp [x, y]
    split_ifs with hi
    · exact hxy₀
    · simpa using (hx_mem ⟨i - 1, by omega⟩).1
  have hM_pos : 0 < M := by omega
  have hm_pos : 0 < m := by omega
  let c_u : ℝ := max 1 c_rad
  have hc_u : 1 ≤ c_u := le_max_left 1 c_rad
  have hcrad_le_cu : c_rad ≤ c_u := le_max_right 1 c_rad
  let u : Fin (K' + 2) → ℝ := fun i ↦
    if (i : ℕ) = 0 ∨ (i : ℕ) = K' + 1 then α * L else c_rad * α * L
  have hu_le : ∀ i : Fin (K' + 2), u i ≤ c_u * α * L := fun i ↦ by
    dsimp [u]
    split_ifs
    · have : 1 * α * L ≤ c_u * α * L := by gcongr
      simpa using this
    · gcongr
  have hu_nonneg : ∀ i : Fin (K' + 2), 0 ≤ u i := fun i ↦ by
    dsimp [u]
    split_ifs <;> positivity
  have hx_dist : ∀ i : Fin (K' + 1), ‖x i - z i.castSucc‖ ≤ u i.castSucc := fun i ↦ by
    dsimp [x, z, u]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, true_or, ↓reduceIte]
      change ‖x₀ - subChain M q 0‖ ≤ α * L
      rw [subChain_zero hm_pos hM_pos q, norm_sub_rev]
      exact hq0
    · have hi_lt : (i : ℕ) ≠ K' + 1 := by
        have := i.isLt
        omega
      simp only [hi, hi_lt, or_self, ↓reduceIte]
      have hidx : (⟨(i : ℕ), by omega⟩ : Fin (m * M + 1)) =
          ⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin (m * M - 1)) : ℕ) + 1, by omega⟩ := by
        ext; simp; omega
      rw [hidx]
      exact (hx_mem ⟨i - 1, by omega⟩).2.le
  have hy_last_dist : ‖z (Fin.last (K' + 1)) - y 0‖ ≤ u (Fin.last (K' + 1)) := by
    dsimp [z, y, u]
    simp only [or_true, ↓reduceIte]
    have hlast : (⟨K' + 1, by omega⟩ : Fin (m * M + 1)) =
        ⟨m * M, Nat.lt_succ_self (m * M)⟩ := by
      ext; simp [hK_eq]
    rw [hlast, subChain_last q]
    exact hqm
  -- Step 2: Apply cyclical monotonicity under the cyclic shift `σ j = j + 1`.
  set δ : Fin (K' + 1) → ℝ := fun j ↦ ‖z j.castSucc - z j.succ‖
  have hδ_nonneg : ∀ j, 0 ≤ δ j := fun _ ↦ norm_nonneg _
  let σ : Equiv.Perm (Fin (K' + 1)) := Equiv.addRight (1 : Fin (K' + 1))
  have hcyc : ∑ j : Fin (K' + 1), ‖x j - y j‖ ^ p ≤ ∑ j : Fin (K' + 1), ‖x j - y (σ j)‖ ^ p :=
    hcm.sum_le (K' + 1) x y hmem_xy σ
  have hp1 : 1 ≤ p := hp.le
  have hterm_cast : ∀ k : Fin K',
      ‖x k.castSucc - y (σ k.castSucc)‖ ^ p ≤
        2 ^ (p - 1) * ‖x k.succ - y k.succ‖ ^ p +
          4 ^ (p - 1) * (δ k.castSucc ^ p + (u k.castSucc.castSucc + u k.succ.castSucc) ^ p) := by
    intro k
    have hσ_eq : σ k.castSucc = k.succ := by
      dsimp [σ]
      ext
      simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one', Fin.val_succ]
      rw [Nat.mod_eq_of_lt (by omega : 1 < K' + 1), Nat.mod_eq_of_lt (by omega)]
    rw [hσ_eq]
    exact cyclic_chain_shifted_term_le hp1 rfl (hx_dist k.castSucc) (hx_dist k.succ)
      (hδ_nonneg _) (hu_nonneg _) (hu_nonneg _)
  have hterm_last :
      ‖x (Fin.last K') - y (σ (Fin.last K'))‖ ^ p ≤
        4 ^ (p - 1) * (δ (Fin.last K') ^ p +
          (u (Fin.last K').castSucc + u (Fin.last (K' + 1))) ^ p) := by
    have hσ_eq : σ (Fin.last K') = 0 := by dsimp [σ]; ext; simp
    rw [hσ_eq]
    exact cyclic_chain_closing_term_le hp1 rfl (hx_dist (Fin.last K')) hy_last_dist
      (hδ_nonneg _) (hu_nonneg _) (hu_nonneg _)
  have hrhs_le : ∑ j : Fin (K' + 1), ‖x j - y (σ j)‖ ^ p ≤
      2 ^ (p - 1) * ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p +
        4 ^ (p - 1) * ∑ j : Fin (K' + 1), δ j ^ p +
        4 ^ (p - 1) * ∑ j : Fin (K' + 1), (u j.castSucc + u j.succ) ^ p := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun j ↦ δ j ^ p),
      Fin.sum_univ_castSucc (f := fun j ↦ (u j.castSucc + u j.succ) ^ p)]
    have hsum_cast : ∑ k : Fin K', ‖x k.castSucc - y (σ k.castSucc)‖ ^ p ≤
        2 ^ (p - 1) * ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p +
          4 ^ (p - 1) * ∑ k : Fin K', δ k.castSucc ^ p +
          4 ^ (p - 1) * ∑ k : Fin K', (u k.castSucc.castSucc + u k.succ.castSucc) ^ p := by
      calc
        ∑ k : Fin K', ‖x k.castSucc - y (σ k.castSucc)‖ ^ p
            ≤ ∑ k : Fin K', (2 ^ (p - 1) * ‖x k.succ - y k.succ‖ ^ p +
                4 ^ (p - 1) * (δ k.castSucc ^ p +
                  (u k.castSucc.castSucc + u k.succ.castSucc) ^ p)) :=
              Finset.sum_le_sum fun k _ ↦ hterm_cast k
        _ = 2 ^ (p - 1) * ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p +
              4 ^ (p - 1) * ∑ k : Fin K', δ k.castSucc ^ p +
              4 ^ (p - 1) * ∑ k : Fin K', (u k.castSucc.castSucc + u k.succ.castSucc) ^ p := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hu_idx : ∀ k : Fin K', k.succ.castSucc = k.castSucc.succ := fun k ↦ by ext; simp
    simp_rw [hu_idx] at hsum_cast
    have hlast_succ : (Fin.last K').succ = Fin.last (K' + 1) := rfl
    rw [hlast_succ]
    linarith [hsum_cast, hterm_last]
  -- Step 3: Bound both the subsegment step sum `δ` and perturbation sum `u` by `(1 / 4) * L ^ p`.
  have hδ_sum_le : 4 ^ (p - 1) * ∑ j : Fin (K' + 1), δ j ^ p ≤ (1 / 4) * L ^ p := by
    have heq_sub : ∑ j : Fin (K' + 1), δ j ^ p =
        ∑ j : Fin (m * M), ‖subChain M q j.succ - subChain M q j.castSucc‖ ^ p := by
      let e : Fin (K' + 1) ≃ Fin (m * M) := Fin.castOrderIso hK_eq.symm |>.toEquiv
      refine Fintype.sum_equiv e _ _ fun j ↦ ?_
      dsimp [δ, z]
      rw [norm_sub_rev]
      congr 3
    rw [heq_sub, sum_norm_subChain_rpow hM_pos q hp]
    have hq_sum_le : ∑ k : Fin m, ‖q k.succ - q k.castSucc‖ ^ p ≤ (c_len * L) ^ p :=
      (sum_rpow_le_rpow_sum Finset.univ _ (fun _ _ ↦ norm_nonneg _) hp1).trans
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hqlen (by positivity))
    calc
      4 ^ (p - 1) * ((M : ℝ) ^ (1 - p) * ∑ k : Fin m, ‖q k.succ - q k.castSucc‖ ^ p)
          ≤ 4 ^ (p - 1) * ((M : ℝ) ^ (1 - p) * (c_len * L) ^ p) := by gcongr
      _ = (4 ^ (p - 1) * (M : ℝ) ^ (1 - p) * c_len ^ p) * L ^ p := by
          rw [Real.mul_rpow hc_len.le hL_pos.le]; ring
      _ ≤ (1 / 4) * L ^ p := by gcongr
  have hu_sum_le : 4 ^ (p - 1) * ∑ j : Fin (K' + 1), (u j.castSucc + u j.succ) ^ p ≤
      (1 / 4) * L ^ p := by
    have hterm_u : ∀ j : Fin (K' + 1), (u j.castSucc + u j.succ) ^ p ≤
        (2 * c_u * α * L) ^ p := fun j ↦ by
      refine Real.rpow_le_rpow (add_nonneg (hu_nonneg _) (hu_nonneg _)) ?_ (by positivity)
      linarith [hu_le j.castSucc, hu_le j.succ]
    calc
      4 ^ (p - 1) * ∑ j : Fin (K' + 1), (u j.castSucc + u j.succ) ^ p
          ≤ 4 ^ (p - 1) * ∑ _j : Fin (K' + 1), (2 * c_u * α * L) ^ p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm_u j) (by positivity)
      _ = 4 ^ (p - 1) * ((K' + 1 : ℕ) : ℝ) * (2 * c_u * α * L) ^ p := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = (4 ^ (p - 1) * ((m * M : ℕ) : ℝ) * (2 * c_u) ^ p * α ^ p) * L ^ p := by
            rw [← hK_eq, Real.mul_rpow (by positivity) hL_pos.le,
              Real.mul_rpow (by positivity) hα_pos.le]
            ring
      _ ≤ (1 / 4) * L ^ p := by gcongr
  -- Step 4: Combine the cycle inequality with the error bounds and rearrange.
  have hlhs_eq : ∑ j : Fin (K' + 1), ‖x j - y j‖ ^ p =
      L ^ p + ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p := by
    rw [Fin.sum_univ_succ]
    congr 1
  have hx_in_eq : ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p =
      ∑ j : Fin (m * M - 1), ‖(x_in j).1 - (x_in j).2‖ ^ p := by
    refine Fintype.sum_equiv (Equiv.refl (Fin K')) _ _ fun k ↦ ?_
    simp [x, y, Fin.succ_ne_zero]
  have hcombined : L ^ p + ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p ≤
      2 ^ (p - 1) * ∑ k : Fin K', ‖x k.succ - y k.succ‖ ^ p + (1 / 2) * L ^ p := by
    linarith [hlhs_eq, hcyc, hrhs_le, hδ_sum_le, hu_sum_le]
  rw [hx_in_eq] at hcombined
  rw [sub_mul, one_mul]
  linarith [hcombined]

private lemma essSup_inv_pos_of_withDensity {V : Type*} [MeasurableSpace V]
    (vol : Measure V) {Ω : Set V} {f : V → ℝ≥0∞} {μ : Measure V}
    [IsProbabilityMeasure μ] (hμ_dens : μ = vol.withDensity f) (hΩ_pos : 0 < vol Ω) :
    0 < essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) := by
  by_contra! hle
  have hzero : essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) = 0 := nonpos_iff_eq_zero.mp hle
  have hae : ∀ᵐ x ∂(vol.restrict Ω), (f x)⁻¹ ≤ 0 := by
    simpa [hzero] using (ENNReal.ae_le_essSup (f := fun x ↦ (f x)⁻¹) (μ := vol.restrict Ω))
  have hae_top : ∀ᵐ x ∂(vol.restrict Ω), f x = ⊤ := hae.mono fun x hx ↦ by
    have hinv : (f x)⁻¹ = 0 := nonpos_iff_eq_zero.mp hx
    simpa using congrArg (·⁻¹) hinv
  have hμ_top : μ Ω = ⊤ := by
    have hge : ⊤ ≤ μ Ω := by
      calc
        (⊤ : ℝ≥0∞) = ⊤ * vol Ω := (ENNReal.top_mul hΩ_pos.ne').symm
        _ = ∫⁻ _ in Ω, (⊤ : ℝ≥0∞) ∂vol := by simp
        _ = ∫⁻ x in Ω, f x ∂vol := lintegral_congr_ae (hae_top.mono fun _ h ↦ h.symm)
        _ ≤ (vol.withDensity f) Ω := withDensity_apply_le f Ω
        _ = μ Ω := by rw [hμ_dens]
    exact top_le_iff.mp hge
  have hle1 : μ Ω ≤ 1 := (measure_mono (Set.subset_univ Ω)).trans_eq measure_univ
  rw [hμ_top] at hle1
  exact not_lt_of_ge hle1 ENNReal.one_lt_top

private lemma volume_le_essSup_mul_withDensity {V : Type*} [MeasurableSpace V]
    (vol : Measure V) {Ω : Set V} {f : V → ℝ≥0∞} {μ : Measure V}
    (hμ_dens : μ = vol.withDensity f)
    (hD_pos : 0 < essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω))
    (hD_top : essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) ≠ ⊤)
    {B : Set V} (hB_sub : B ⊆ Ω) (hB_meas : MeasurableSet B) :
    vol B ≤ essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) * μ B := by
  set D : ℝ≥0∞ := essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω)
  have hae_B : ∀ᵐ x ∂(vol.restrict B), (f x)⁻¹ ≤ D :=
    ae_restrict_of_ae_restrict_of_subset hB_sub
      (ENNReal.ae_le_essSup (f := fun x ↦ (f x)⁻¹) (μ := vol.restrict Ω))
  have hae_mul : ∀ᵐ x ∂(vol.restrict B), (1 : ℝ≥0∞) ≤ D * f x :=
    hae_B.mono fun x hx ↦ by
      have hinv : D⁻¹ ≤ f x := by
        simpa using ENNReal.inv_le_inv.mpr hx
      calc
        (1 : ℝ≥0∞) = D * D⁻¹ := (ENNReal.mul_inv_cancel hD_pos.ne' hD_top).symm
        _ ≤ D * f x := by gcongr
  calc
    vol B = ∫⁻ _ in B, (1 : ℝ≥0∞) ∂vol := by simp
    _ ≤ ∫⁻ x in B, D * f x ∂vol := lintegral_mono_ae hae_mul
    _ = D * ∫⁻ x in B, f x ∂vol := lintegral_const_mul' D f hD_top
    _ = D * (vol.withDensity f) B := by rw [withDensity_apply f hB_meas]
    _ = D * μ B := by rw [hμ_dens]

private lemma transportCost_edist_rpow_ne_top_of_bounded
    {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [SecondCountableTopology V]
    {Ω : Set V} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_cl : μ (closure Ω)ᶜ = 0) (hν_cl : ν (closure Ω)ᶜ = 0)
    {p : ℝ} (hp : 0 ≤ p) :
    TauCeti.transportCost (fun z : V × V ↦ edist z.1 z.2 ^ p) μ ν ≠ ⊤ := by
  obtain ⟨w₀, _⟩ := hΩ_ne
  obtain ⟨R, hR⟩ := hΩ_bdd.closure.subset_closedBall w₀
  set R' : ℝ := max R 0
  have hprod_ae : ∀ᵐ z ∂(μ.prod ν), z.1 ∈ closure Ω ∧ z.2 ∈ closure Ω := by
    have h1 : μ.prod ν (Prod.fst ⁻¹' (closure Ω)ᶜ) = 0 := by
      rw [show Prod.fst ⁻¹' (closure Ω)ᶜ = (closure Ω)ᶜ ×ˢ Set.univ by ext; simp,
        Measure.prod_prod, hμ_cl, zero_mul]
    have h2 : μ.prod ν (Prod.snd ⁻¹' (closure Ω)ᶜ) = 0 := by
      rw [show Prod.snd ⁻¹' (closure Ω)ᶜ = Set.univ ×ˢ (closure Ω)ᶜ by ext; simp,
        Measure.prod_prod, hν_cl, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun z hz ↦ ?_) (measure_union_null h1 h2)
    simp only [mem_union, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_and] at hz ⊢
    tauto
  have hprod_le : ∫⁻ z : V × V, edist z.1 z.2 ^ p ∂(μ.prod ν) ≤ ENNReal.ofReal (2 * R') ^ p := by
    calc
      ∫⁻ z : V × V, edist z.1 z.2 ^ p ∂(μ.prod ν)
          ≤ ∫⁻ _ : V × V, ENNReal.ofReal (2 * R') ^ p ∂(μ.prod ν) := by
            refine lintegral_mono_ae (hprod_ae.mono fun z hz ↦ ?_)
            refine ENNReal.rpow_le_rpow ?_ hp
            rw [edist_dist]
            refine ENNReal.ofReal_le_ofReal ?_
            have hxR := Metric.mem_closedBall.mp (hR hz.1)
            have hyR := Metric.mem_closedBall.mp (hR hz.2)
            calc
              dist z.1 z.2 ≤ dist z.1 w₀ + dist w₀ z.2 := dist_triangle z.1 w₀ z.2
              _ = dist z.1 w₀ + dist z.2 w₀ := by rw [dist_comm w₀ z.2]
              _ ≤ R + R := add_le_add hxR hyR
              _ ≤ 2 * R' := by linarith [le_max_left R 0]
      _ = ENNReal.ofReal (2 * R') ^ p := by simp
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)
    ((TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _).trans hprod_le)

private lemma support_coupling_subset_closure_prod
    {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
    {Ω : Set V} {π : Measure (V × V)} {μ ν : Measure V}
    (hπ : TauCeti.IsCoupling π μ ν) (hμ_cl : μ (closure Ω)ᶜ = 0)
    (hν_cl : ν (closure Ω)ᶜ = 0) :
    π.support ⊆ closure Ω ×ˢ closure Ω := by
  refine Measure.support_subset_of_isClosed (isClosed_closure.prod isClosed_closure) ?_
  rw [mem_ae_iff]
  have hcompl : (closure Ω ×ˢ closure Ω)ᶜ =
      (Prod.fst ⁻¹' (closure Ω)ᶜ) ∪ (Prod.snd ⁻¹' (closure Ω)ᶜ) := by
    ext z; simp; tauto
  rw [hcompl]
  refine measure_union_null ?_ ?_
  · have h1 : π (Prod.fst ⁻¹' (closure Ω)ᶜ) = π.fst (closure Ω)ᶜ :=
      (Measure.fst_apply isClosed_closure.isOpen_compl.measurableSet).symm
    rw [h1, hπ.fst_eq, hμ_cl]
  · have h2 : π (Prod.snd ⁻¹' (closure Ω)ᶜ) = π.snd (closure Ω)ᶜ :=
      (Measure.snd_apply isClosed_closure.isOpen_compl.measurableSet).symm
    rw [h2, hπ.snd_eq, hν_cl]

private lemma exists_subChain_ball_lower_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set (V × V)} {p : ℝ} (hp : 1 < p)
    (hcm : TauCeti.IsCyclicallyMonotone (fun z : V × V ↦ ‖z.1 - z.2‖ ^ p) S)
    {x₀ y₀ : V} (hxy₀ : (x₀, y₀) ∈ S)
    {m M N₀ : ℕ} (hm_ge : 1 ≤ m) (hm_le : m ≤ N₀) (hM_ge2 : 2 ≤ M) {q : Fin (m + 1) → V}
    {c_rad c_len α : ℝ} (hc_rad : 0 < c_rad) (hc_len : 0 < c_len) (hα_pos : 0 < α)
    (hL_pos : 0 < ‖x₀ - y₀‖)
    (hq0 : ‖q 0 - x₀‖ ≤ α * ‖x₀ - y₀‖)
    (hqm : ‖q ⟨m, Nat.lt_succ_self m⟩ - y₀‖ ≤ α * ‖x₀ - y₀‖)
    (hqlen : ∑ k : Fin m, ‖q k.succ - q k.castSucc‖ ≤ c_len * ‖x₀ - y₀‖)
    (hM_bd : 4 ^ (p - 1) * (M : ℝ) ^ (1 - p) * c_len ^ p ≤ 1 / 4)
    (hα_bd : 4 ^ (p - 1) * ((m * M : ℕ) : ℝ) * (2 * max 1 c_rad) ^ p * α ^ p ≤ 1 / 4) :
    let c₀ : ℝ := (1 / 2) / ((2 ^ (p - 1) - 1) * ((N₀ * M : ℕ) : ℝ))
    ∃ j₀ : Fin (m * M - 1), ∀ z ∈
      (Metric.ball (subChain M q ⟨(j₀ : ℕ) + 1, by omega⟩) (c_rad * α * ‖x₀ - y₀‖) ×ˢ Set.univ) ∩
        S,
      c₀ * ‖x₀ - y₀‖ ^ p ≤ ‖z.1 - z.2‖ ^ p := by
  intro c₀
  set L : ℝ := ‖x₀ - y₀‖
  set r : ℝ := c_rad * α * L
  have h2p1_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.one_lt_rpow one_lt_two (sub_pos.mpr hp)
    linarith
  have hNM_pos : 0 < ((N₀ * M : ℕ) : ℝ) := by
    have hN₀ : 0 < N₀ := lt_of_lt_of_le (Nat.succ_pos 0) (hm_ge.trans hm_le)
    have hM_pos : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) hM_ge2
    positivity
  by_contra! hno
  have hex_pair : ∀ j : Fin (m * M - 1),
      ∃ z ∈ S, ‖z.1 - subChain M q ⟨(j : ℕ) + 1, by omega⟩‖ < r ∧
        ‖z.1 - z.2‖ ^ p < c₀ * L ^ p := fun j ↦ by
    obtain ⟨z, hz, hz_lt⟩ := hno j
    refine ⟨z, hz.2, ?_, hz_lt⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hz.1.1
  classical
  choose p_fn hp_supp hp_ball hp_lt using hex_pair
  have hcyc_low := cyclic_chain_lower_bound hp hcm hxy₀ hm_ge hM_ge2 hc_rad hc_len
    hα_pos hL_pos hq0 hqm hqlen hM_bd hα_bd (fun j ↦ ⟨hp_supp j, hp_ball j⟩)
  have hKm : 1 ≤ m * M - 1 := by
    have : 2 ≤ m * M := Nat.le_mul_of_pos_left M hm_ge |>.trans' hM_ge2
    omega
  have hne_fin : (Finset.univ : Finset (Fin (m * M - 1))).Nonempty :=
    ⟨⟨0, hKm⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ j : Fin (m * M - 1), ‖(p_fn j).1 - (p_fn j).2‖ ^ p <
      ∑ _j : Fin (m * M - 1), (c₀ * L ^ p) :=
    Finset.sum_lt_sum_of_nonempty hne_fin fun j _ ↦ hp_lt j
  have hcard_le : ((m * M - 1 : ℕ) : ℝ) ≤ ((N₀ * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.mul_le_mul_right M hm_le)
  have hupper : (2 ^ (p - 1) - 1) * ∑ j : Fin (m * M - 1), ‖(p_fn j).1 - (p_fn j).2‖ ^ p <
      (1 / 2) * L ^ p := by
    calc
      (2 ^ (p - 1) - 1) * ∑ j : Fin (m * M - 1), ‖(p_fn j).1 - (p_fn j).2‖ ^ p
          < (2 ^ (p - 1) - 1) * ∑ _j : Fin (m * M - 1), (c₀ * L ^ p) :=
            mul_lt_mul_of_pos_left hsum_lt h2p1_pos
      _ = (2 ^ (p - 1) - 1) * ((m * M - 1 : ℕ) : ℝ) * c₀ * L ^ p := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 ^ (p - 1) - 1) * ((N₀ * M : ℕ) : ℝ) * c₀ * L ^ p := by gcongr
      _ = (1 / 2) * L ^ p := by
            dsimp [c₀]; field_simp [h2p1_pos.ne', hNM_pos.ne']
  linarith

end Helpers

section MainTheorems

/-- Quantitative $L^\infty$–$L^p$ Wasserstein estimate of Bouchitté–Jimenez–Mahadevan on bounded
connected open domains satisfying the uniform $(\theta, \varepsilon)$-cone property in a
finite-dimensional real inner product space: there exists $C \in (0, \infty)$ depending only on
$V$, $\mathrm{vol}$, $\Omega$, $\theta$, $\varepsilon$, and $p > 1$ such that for all probability
measures $\mu = f\,\mathrm{vol}$ supported in $\Omega$ and $\nu$ supported in
$\overline{\Omega}$,
$W_\infty(\mu, \nu)^{p + \dim V} \le C \, \mathrm{ess\,sup}_{\Omega}(f^{-1}) \, W_p(\mu, \nu)^p$. -/
theorem wassersteinEDist_top_rpow_le_of_hasUniformConeProperty
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (vol : Measure V) [vol.IsAddHaarMeasure]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {θ ε : ℝ} (hcone : EuclideanGeometry.HasUniformConeProperty Ω θ ε)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : V → ℝ≥0∞},
        μ = vol.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (Module.finrank ℝ V : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  -- Step 1: Extract uniform tube-chaining constants and fix the subdivision `M` and scale `α`.
  obtain ⟨c_rad, c_len, N₀, hc_rad, hc_len, hN₀, hchain⟩ :=
    EuclideanGeometry.exists_tubeChain_of_hasUniformConeProperty hΩ_open hΩ_bdd hΩ_conn hcone
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  set M : ℕ := max 2 (Nat.ceil ((4 ^ p * c_len ^ p) ^ (1 / (p - 1))))
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  have hM_pos : 0 < (M : ℝ) := by positivity
  have hM_bd : 4 ^ (p - 1) * (M : ℝ) ^ (1 - p) * c_len ^ p ≤ 1 / 4 := by
    have hceil : (4 ^ p * c_len ^ p) ^ (1 / (p - 1)) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hpow : 4 ^ p * c_len ^ p ≤ (M : ℝ) ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (by positivity) hceil hp_sub.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_sub.ne', Real.rpow_one] at h1
    have h4p : (4 : ℝ) ^ p = 4 * 4 ^ (p - 1) := by
      rw [← Real.rpow_one_add' (by positivity) (by linarith : 1 + (p - 1) ≠ 0)]
      congr 1; ring
    rw [show (1 : ℝ) - p = -(p - 1) by ring, Real.rpow_neg hM_pos.le,
      mul_comm (4 ^ (p - 1)) ((M : ℝ) ^ (p - 1))⁻¹, mul_assoc, ← div_eq_inv_mul,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      4 ^ (p - 1) * c_len ^ p * 4 = 4 ^ p * c_len ^ p := by rw [h4p]; ring
      _ ≤ 1 * (M : ℝ) ^ (p - 1) := by simpa using hpow
  set c_u : ℝ := max 1 c_rad
  set A : ℝ := 4 ^ (p - 1) * ((N₀ * M : ℕ) : ℝ) * (2 * c_u) ^ p
  have hNM_pos : 0 < ((N₀ * M : ℕ) : ℝ) := by positivity
  have hA_pos : 0 < A := by
    have : 0 < c_u := lt_of_lt_of_le zero_lt_one (le_max_left 1 c_rad)
    positivity
  set α : ℝ := min 1 ((1 / (4 * A)) ^ (1 / p))
  have hα_pos : 0 < α := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hα_le : α ≤ 1 := min_le_left _ _
  have hα_bd : ∀ {m : ℕ}, m ≤ N₀ →
      4 ^ (p - 1) * ((m * M : ℕ) : ℝ) * (2 * c_u) ^ p * α ^ p ≤ 1 / 4 := fun {m} hm_le ↦ by
    have hα_p : α ^ p ≤ 1 / (4 * A) := by
      have h1 := Real.rpow_le_rpow hα_pos.le (min_le_right 1 ((1 / (4 * A)) ^ (1 / p))) hp_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    have hm_real : ((m * M : ℕ) : ℝ) ≤ ((N₀ * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right M hm_le
    calc
      4 ^ (p - 1) * ((m * M : ℕ) : ℝ) * (2 * c_u) ^ p * α ^ p
          ≤ A * α ^ p := by dsimp [A]; gcongr
      _ ≤ A * (1 / (4 * A)) := by gcongr
      _ = 1 / 4 := by field_simp [hA_pos.ne']
  set c₀ : ℝ := (1 / 2) / ((2 ^ (p - 1) - 1) * ((N₀ * M : ℕ) : ℝ))
  have h2p1_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (p - 1) := Real.one_lt_rpow one_lt_two hp_sub
    linarith
  have hc₀_pos : 0 < c₀ := by positivity
  set d : ℕ := Module.finrank ℝ V
  set q_exp : ℝ := p + (d : ℝ)
  have hq_exp_pos : 0 < q_exp := by positivity
  set c₁ : ℝ≥0∞ := ENNReal.ofReal (c₀ * (c_rad * α) ^ d) * vol (Metric.ball (0 : V) 1)
  have hc₁_pos : 0 < c₁ := by
    refine ENNReal.mul_pos ?_ (Metric.measure_ball_pos vol (0 : V) zero_lt_one).ne'
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc₁_ne_top : c₁ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ball_lt_top (μ := vol)).ne
  refine ⟨c₁⁻¹, ENNReal.inv_pos.mpr hc₁_ne_top, ENNReal.inv_ne_top.mpr hc₁_pos.ne', ?_⟩
  -- Step 2: Handle the degenerate case `D = ⊤` (either `μ = ν` or the right-hand side is `⊤`).
  intro μ ν _ _ f hμ_dens hμ_compl hν_compl
  set D : ℝ≥0∞ := essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω)
  have hp_enn0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_enn_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  by_cases hD_top : D = ⊤
  · rw [hD_top]
    by_cases hW_zero : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν = 0
    · have hμν : μ = ν := (TauCeti.wassersteinEDist_eq_zero_iff hp_enn0 hp_enn_top μ ν).1 hW_zero
      rw [hμν, TauCeti.wassersteinEDist_self, ENNReal.zero_rpow_of_pos hq_exp_pos]
      exact zero_le
    · have hWp_ne0 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≠ 0 := by
        intro h0
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨hbase, _⟩ | ⟨_, hneg⟩
        · exact hW_zero hbase
        · exact not_lt_of_gt hp_pos hneg
      have hc_inv0 : c₁⁻¹ ≠ 0 := (ENNReal.inv_pos.mpr hc₁_ne_top).ne'
      rw [ENNReal.mul_top hc_inv0, ENNReal.top_mul hWp_ne0]
      exact le_top
  -- Step 3: When `D < ⊤`, obtain an optimal `d^p`-coupling `π` with cyclically monotone support.
  · have hΩ_pos : 0 < vol Ω := hΩ_open.measure_pos vol hΩ_conn.nonempty
    have hD_pos : 0 < D := essSup_inv_pos_of_withDensity vol hμ_dens hΩ_pos
    have hμ_cl : μ (closure Ω)ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr subset_closure) hμ_compl
    have hfin_cost : TauCeti.transportCost (fun z : V × V ↦ edist z.1 z.2 ^ p) μ ν ≠ ⊤ :=
      transportCost_edist_rpow_ne_top_of_bounded hΩ_bdd hΩ_conn.nonempty hμ_cl hν_compl hp_pos.le
    obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow μ ν p
    have hπ_cost : ∫⁻ z : V × V, edist z.1 z.2 ^ p ∂π =
        TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
      have hπ' : TauCeti.IsOptimalCoupling
          (fun z : V × V ↦ edist z.1 z.2 ^ (ENNReal.ofReal p).toReal) π μ ν := by
        simpa [ENNReal.toReal_ofReal hp_pos.le] using hπ
      have h := hπ'.lintegral_edist_rpow_eq measurable_edist hp_enn0 hp_enn_top
      rwa [ENNReal.toReal_ofReal hp_pos.le] at h
    have hπ_cm_edist :
        TauCeti.IsCyclicallyMonotone (fun z : V × V ↦ edist z.1 z.2 ^ p) π.support :=
      hπ.isCyclicallyMonotone_support
        (ENNReal.continuous_rpow_const.comp continuous_edist) hfin_cost
    have hπ_cm_real :
        TauCeti.IsCyclicallyMonotone (fun z : V × V ↦ ‖z.1 - z.2‖ ^ p) π.support := by
      refine (TauCeti.isCyclicallyMonotone_ofReal_iff
        (fun z : V × V ↦ Real.rpow_nonneg (norm_nonneg _) p)).mp ?_
      convert hπ_cm_edist using 2 with z
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    have hπ_supp_sub : π.support ⊆ closure Ω ×ˢ closure Ω :=
      support_coupling_subset_closure_prod hπ.toIsCoupling hμ_cl hν_compl
    -- Step 4: Bound `edist x₀ y₀ ^ (p + d)` uniformly across all `(x₀, y₀) ∈ π.support`.
    set M_bound : ℝ≥0∞ := c₁⁻¹ * D * TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p
    have hpt_bound : ∀ z ∈ π.support, edist z.1 z.2 ^ q_exp ≤ M_bound := by
      rintro ⟨x₀, y₀⟩ hxy₀
      by_cases hL0 : ‖x₀ - y₀‖ = 0
      · have h_ed0 : edist x₀ y₀ = 0 := by rw [edist_dist, dist_eq_norm, hL0, ENNReal.ofReal_zero]
        rw [h_ed0, ENNReal.zero_rpow_of_pos hq_exp_pos]
        exact zero_le
      have hL_pos : 0 < ‖x₀ - y₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      set L : ℝ := ‖x₀ - y₀‖
      have hxy₀_cl := hπ_supp_sub hxy₀
      obtain ⟨m, q, hm_ge, hm_le, hq0, hqm, hqlen, hqtube⟩ :=
        hchain hxy₀_cl.1 hxy₀_cl.2 hL_pos hα_pos hα_le
      set r : ℝ := c_rad * α * L
      have hr_pos : 0 < r := by positivity
      have hball_sub : ∀ j : Fin (m * M - 1),
          Metric.ball (subChain M q ⟨(j : ℕ) + 1, by omega⟩) r ⊆ Ω := fun j ↦ by
        have hK_gt : 1 ≤ m * M := Nat.le_mul_of_pos_left M hm_ge |>.trans' (by omega)
        let j' : Fin (m * M) := ⟨(j : ℕ) + 1, by omega⟩
        have ht_mem := subChain_mem_segment_params (by omega : 0 < M) q j'
        have hsub := hqtube j'.divNat (((j'.modNat : ℕ) : ℝ) / M) ht_mem.1
        have hctr : subChain M q ⟨(j : ℕ) + 1, by omega⟩ =
            (1 - ((j'.modNat : ℕ) : ℝ) / M) • q j'.divNat.castSucc +
              (((j'.modNat : ℕ) : ℝ) / M) • q j'.divNat.succ := by
          simpa [j'] using ht_mem.2
        rwa [hctr]
      obtain ⟨j₀, hj₀⟩ := exists_subChain_ball_lower_bound hp hπ_cm_real hxy₀ hm_ge hm_le hM_ge2
        hc_rad hc_len hα_pos hL_pos hq0 hqm hqlen hM_bd (hα_bd hm_le)
      set z₀ : V := subChain M q ⟨(j₀ : ℕ) + 1, by omega⟩
      set B₀ : Set V := Metric.ball z₀ r
      have hB₀_sub : B₀ ⊆ Ω := hball_sub j₀
      have hvol_B₀ : vol B₀ = ENNReal.ofReal (r ^ d) * vol (Metric.ball (0 : V) 1) :=
        vol.addHaar_ball_of_pos z₀ hr_pos
      have hvol_le_μ : vol B₀ ≤ D * μ B₀ :=
        volume_le_essSup_mul_withDensity vol hμ_dens hD_pos hD_top hB₀_sub measurableSet_ball
      have hπ_B₀ : π (B₀ ×ˢ Set.univ) = μ B₀ := by
        rw [show B₀ ×ˢ Set.univ = Prod.fst ⁻¹' B₀ by ext; simp,
          ← Measure.fst_apply measurableSet_ball, hπ.toIsCoupling.fst_eq]
      have hae_B₀ : ∀ᵐ z ∂(π.restrict (B₀ ×ˢ Set.univ)),
          ENNReal.ofReal (c₀ * L ^ p) ≤ edist z.1 z.2 ^ p := by
        have hmem_ae : ∀ᵐ z ∂(π.restrict (B₀ ×ˢ Set.univ)), z ∈ B₀ ×ˢ Set.univ :=
          ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)
        have hsupp_ae : ∀ᵐ z ∂(π.restrict (B₀ ×ˢ Set.univ)), z ∈ π.support :=
          ae_restrict_of_ae Measure.support_mem_ae
        filter_upwards [hmem_ae, hsupp_ae] with z hz_B hz_S
        have hle := hj₀ z ⟨hz_B, hz_S⟩
        rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
        exact ENNReal.ofReal_le_ofReal hle
      have hWp_low : D⁻¹ * c₁ * edist x₀ y₀ ^ q_exp ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
        have hlint_low : ENNReal.ofReal (c₀ * L ^ p) * μ B₀ ≤
            TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
          calc
            ENNReal.ofReal (c₀ * L ^ p) * μ B₀
                = ∫⁻ _ in B₀ ×ˢ Set.univ, ENNReal.ofReal (c₀ * L ^ p) ∂π := by
                  rw [setLIntegral_const, hπ_B₀]
            _ ≤ ∫⁻ z in B₀ ×ˢ Set.univ, edist z.1 z.2 ^ p ∂π := lintegral_mono_ae hae_B₀
            _ ≤ ∫⁻ z, edist z.1 z.2 ^ p ∂π := setLIntegral_le_lintegral _ _
            _ = TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := hπ_cost
        have hDinv_vol : D⁻¹ * vol B₀ ≤ μ B₀ := by
          calc
            D⁻¹ * vol B₀ ≤ D⁻¹ * (D * μ B₀) := by gcongr
            _ = (D⁻¹ * D) * μ B₀ := by rw [mul_assoc]
            _ = μ B₀ := by rw [ENNReal.inv_mul_cancel hD_pos.ne' hD_top, one_mul]
        have hprod_eq : D⁻¹ * c₁ * edist x₀ y₀ ^ q_exp =
            ENNReal.ofReal (c₀ * L ^ p) * (D⁻¹ * vol B₀) := by
          rw [hvol_B₀, edist_dist, dist_eq_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_exp_pos.le]
          have hr_pow : r ^ d = (c_rad * α) ^ d * L ^ d := by dsimp [r]; rw [mul_pow]
          have hL_q : L ^ q_exp = L ^ p * L ^ d := by
            dsimp [q_exp]; rw [Real.rpow_add hL_pos, Real.rpow_natCast]
          dsimp [c₁]
          rw [hr_pow, hL_q, ENNReal.ofReal_mul hc₀_pos.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le p),
            ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc_rad.le hα_pos.le) d),
            ENNReal.ofReal_mul hc₀_pos.le]
          ring
        calc
          D⁻¹ * c₁ * edist x₀ y₀ ^ q_exp = ENNReal.ofReal (c₀ * L ^ p) * (D⁻¹ * vol B₀) :=
            hprod_eq
          _ ≤ ENNReal.ofReal (c₀ * L ^ p) * μ B₀ := by gcongr
          _ ≤ TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := hlint_low
      calc
        edist x₀ y₀ ^ q_exp
            = (c₁⁻¹ * D) * (D⁻¹ * c₁ * edist x₀ y₀ ^ q_exp) := by
              rw [show (c₁⁻¹ * D) * (D⁻¹ * c₁ * edist x₀ y₀ ^ q_exp) =
                  (c₁⁻¹ * c₁) * (D * D⁻¹) * edist x₀ y₀ ^ q_exp by ring,
                ENNReal.inv_mul_cancel hc₁_pos.ne' hc₁_ne_top,
                ENNReal.mul_inv_cancel hD_pos.ne' hD_top, one_mul, one_mul]
        _ ≤ (c₁⁻¹ * D) * TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by gcongr
        _ = M_bound := rfl
    -- Step 5: Convert the `π.support` bound into the `W_∞` estimate.
    have hae_bound : ∀ᵐ z : V × V ∂π, edist z.1 z.2 ≤ M_bound ^ q_exp⁻¹ := by
      filter_upwards [Measure.support_mem_ae (μ := π)] with z hz
      have hpow := hpt_bound z hz
      rw [← ENNReal.rpow_le_rpow_iff hq_exp_pos, ENNReal.rpow_inv_rpow hq_exp_pos.ne']
      exact hpow
    have hWinf_le : TauCeti.wassersteinEDist ∞ μ ν ≤ M_bound ^ q_exp⁻¹ :=
      (TauCeti.wassersteinEDist_top_le_iff μ ν ⟨π, hπ.toIsCoupling⟩).mpr
        ⟨π, hπ.toIsCoupling, hae_bound⟩
    calc
      TauCeti.wassersteinEDist ∞ μ ν ^ q_exp ≤ (M_bound ^ q_exp⁻¹) ^ q_exp :=
        ENNReal.rpow_le_rpow hWinf_le hq_exp_pos.le
      _ = M_bound := ENNReal.rpow_inv_rpow hq_exp_pos.ne' M_bound

/-- Quantitative $L^\infty$–$L^p$ Wasserstein estimate on bounded connected open domains with
Lipschitz boundary in a finite-dimensional real inner product space. -/
theorem wassersteinEDist_top_rpow_le_of_hasLipschitzBoundary
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (vol : Measure V) [vol.IsAddHaarMeasure]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : V → ℝ≥0∞},
        μ = vol.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (Module.finrank ℝ V : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  obtain ⟨θ, ε, hcone⟩ := hΩ_lip.hasUniformConeProperty hΩ_open hΩ_bdd
  exact wassersteinEDist_top_rpow_le_of_hasUniformConeProperty vol hΩ_open hΩ_bdd hΩ_conn hcone hp

/-- Radon–Nikodym formulation of the $L^\infty$–$L^p$ Wasserstein estimate on bounded connected open
Lipschitz domains for probability measures $\mu \ll \mathrm{vol}$ concentrated on $\Omega$ and
$\nu$ concentrated on $\overline{\Omega}$. -/
theorem wassersteinEDist_top_rpow_le_of_absolutelyContinuous_hasLipschitzBoundary
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (vol : Measure V) [vol.IsAddHaarMeasure]
    {Ω : Set V} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        μ ≪ vol → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (Module.finrank ℝ V : ℝ)) ≤
            C * essSup (fun x ↦ (μ.rnDeriv vol x)⁻¹) (vol.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  obtain ⟨C, hC_pos, hC_top, hbound⟩ :=
    wassersteinEDist_top_rpow_le_of_hasLipschitzBoundary vol hΩ_open hΩ_bdd hΩ_conn hΩ_lip hp
  refine ⟨C, hC_pos, hC_top, fun {μ ν} _ _ hμ_ac hμ_compl hν_compl ↦ ?_⟩
  exact hbound (Measure.withDensity_rnDeriv_eq μ vol hμ_ac).symm hμ_compl hν_compl

/-- Specialization of the $L^\infty$–$L^p$ Wasserstein estimate to `EuclideanSpace ℝ (Fin n)` with
Lebesgue measure `volume` and exponent $p + n$. -/
theorem wassersteinEDist_top_rpow_le_euclidean
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    (hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        μ = volume.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p := by
  simpa only [finrank_euclideanSpace_fin] using
    wassersteinEDist_top_rpow_le_of_hasLipschitzBoundary
      (volume : Measure (EuclideanSpace ℝ (Fin n))) hΩ_open hΩ_bdd hΩ_conn hΩ_lip hp

/-- Quantitative $L^\infty$–$L^p$ Wasserstein estimate specialized to bounded connected Sobolev
Lipschitz domains `Set.IsLipschitzDomain Ω E`. -/
theorem wassersteinEDist_top_rpow_le_of_isLipschitzDomain
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vol : Measure V) [vol.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : Ω.IsLipschitzDomain E)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : V → ℝ≥0∞},
        μ = vol.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (Module.finrank ℝ V : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p :=
  wassersteinEDist_top_rpow_le_of_hasLipschitzBoundary vol hΩ.isOpen hΩ_bdd hΩ_conn
    hΩ.hasLipschitzBoundary hp

/-- Quantitative $L^\infty$–$L^p$ Wasserstein estimate for bounded connected domains whose image
under an affine isometry `e : V ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` satisfies
`Set.IsLipschitzDomainWith`. -/
theorem wassersteinEDist_top_rpow_le_of_isLipschitzDomainWith
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (vol : Measure V) [vol.IsAddHaarMeasure]
    {Ω : Set V} {L : ℝ≥0} (e : V ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hΩ : (e '' Ω).IsLipschitzDomainWith L)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conn : IsConnected Ω)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : V → ℝ≥0∞},
        μ = vol.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (Module.finrank ℝ V : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (vol.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p :=
  wassersteinEDist_top_rpow_le_of_hasLipschitzBoundary vol
    ((Set.isLipschitzDomainWith_image_iff e).mp hΩ).1 hΩ_bdd hΩ_conn
    (Set.IsLipschitzDomainWith.hasLipschitzBoundary_preimage e hΩ) hp

/-- Quantitative $L^\infty$–$L^p$ Wasserstein estimate specialized to connected
`MeasureTheory.IsBoundedLipschitzDomain` subsets of `EuclideanSpace ℝ (Fin n)`. -/
theorem wassersteinEDist_top_rpow_le_of_isBoundedLipschitzDomain
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (hΩ_conn : IsConnected Ω)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∀ {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞},
        μ = volume.withDensity f → μ Ωᶜ = 0 → ν (closure Ω)ᶜ = 0 →
          TauCeti.wassersteinEDist ∞ μ ν ^ (p + (n : ℝ)) ≤
            C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
              TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p :=
  wassersteinEDist_top_rpow_le_euclidean hΩ.isOpen
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1 hΩ_conn
    hΩ.euclideanHasLipschitzBoundary hp

end MainTheorems

section Witnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the open unit disk `Metric.ball 0 1`
with the uniform probability density on it, Dirac target `Measure.dirac 0`, and exponent `p = 2`
satisfy every hypothesis of `MeasureTheory.wassersteinEDist_top_rpow_le_euclidean` with finite
essential supremum `essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) < ⊤` and strictly positive
`0 < TauCeti.wassersteinEDist ∞ μ ν`. -/
theorem exists_bouchitteEstimate_witness_euclideanSpace_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := Ω.indicator (fun _ ↦ (volume Ω)⁻¹)
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.withDensity f
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
      EuclideanGeometry.HasLipschitzBoundary Ω ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ = volume.withDensity f ∧ μ Ωᶜ = 0 ∧ ν (closure Ω)ᶜ = 0 ∧
      essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) < ⊤ ∧
      0 < TauCeti.wassersteinEDist ∞ μ ν ∧
      ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
        TauCeti.wassersteinEDist ∞ μ ν ^ ((2 : ℝ) + ((2 : ℕ) : ℝ)) ≤
          C * essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) *
            TauCeti.wassersteinEDist (ENNReal.ofReal 2) μ ν ^ (2 : ℝ) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := Ω.indicator (fun _ ↦ (volume Ω)⁻¹)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.withDensity f
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
  have hΩ_open : IsOpen Ω := Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hΩ_conn : IsConnected Ω :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩ |>.isConnected
  have hΩ_lip : EuclideanGeometry.HasLipschitzBoundary Ω :=
    EuclideanGeometry.hasLipschitzBoundary_ball 0 zero_lt_one
  have hvol_pos : 0 < volume Ω := Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : volume Ω < ⊤ := measure_ball_lt_top
  have hμ_eq : μ = (volume Ω)⁻¹ • volume.restrict Ω := by
    dsimp [μ, f]
    rw [withDensity_indicator measurableSet_ball, withDensity_const]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [hμ_eq, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt_top.ne]⟩
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hμ_compl : μ Ωᶜ = 0 := by
    rw [hμ_eq, smul_apply, Measure.restrict_apply measurableSet_ball.compl,
      Set.compl_inter_self, measure_empty, smul_eq_mul, mul_zero]
  have hν_compl : ν (closure Ω)ᶜ = 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ (closure Ω)ᶜ :=
      fun h ↦ h (subset_closure (Metric.mem_ball_self zero_lt_one))
    rw [show ν = Measure.dirac 0 from rfl,
      Measure.dirac_apply' _ isClosed_closure.isOpen_compl.measurableSet,
      Set.indicator_of_notMem h0]
  have hess_lt_top : essSup (fun x ↦ (f x)⁻¹) (volume.restrict Ω) < ⊤ := by
    have hae : (fun x ↦ (f x)⁻¹) =ᵐ[volume.restrict Ω] fun _ ↦ volume Ω := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [f, hx]
    have hrest_ne0 : volume.restrict Ω ≠ 0 := by
      intro h0
      have : (volume.restrict Ω) Ω = 0 := by rw [h0]; simp
      rw [Measure.restrict_apply measurableSet_ball, Set.inter_self] at this
      exact hvol_pos.ne' this
    rw [essSup_congr_ae hae, essSup_const _ hrest_ne0]
    exact hvol_lt_top
  have hWinf_pos : 0 < TauCeti.wassersteinEDist ∞ μ ν := by
    rw [pos_iff_ne_zero]
    intro h0
    have hμν := TauCeti.eq_of_wassersteinEDist_eq_zero ENNReal.top_ne_zero μ ν h0
    have hμ0 : μ {0} = 0 := by
      rw [hμ_eq, smul_apply, Measure.restrict_apply (measurableSet_singleton 0),
        smul_eq_mul]
      have hzero : volume ({0} ∩ Ω) = 0 :=
        measure_mono_null Set.inter_subset_left (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))
      rw [hzero, mul_zero]
    have hν0 : ν {0} = 1 := by simp [ν]
    rw [hμν, hν0] at hμ0
    exact one_ne_zero hμ0
  obtain ⟨C, hC_pos, hC_top, hbound⟩ :=
    wassersteinEDist_top_rpow_le_euclidean hΩ_open hΩ_bdd hΩ_conn hΩ_lip one_lt_two
  exact ⟨hΩ_open, hΩ_bdd, hΩ_conn, hΩ_lip, hμ_prob, hν_prob, rfl, hμ_compl, hν_compl,
    hess_lt_top, hWinf_pos, C, hC_pos, hC_top, hbound rfl hμ_compl hν_compl⟩

end Witnesses

end MeasureTheory
