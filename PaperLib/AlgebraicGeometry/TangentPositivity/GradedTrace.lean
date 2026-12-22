/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Spectral Projectors and Graded Trace Polynomiality

This module provides (unconditionally under standard Lean axioms):
1. Finite-order spectral eigenprojectors (`eigenProj`, `eigenProj_apply`,
   `card_nthRootsFinset_one`, `sum_inv_pow_nthRootsFinset_one`, `sum_eigenProj`) for a
   $K$-algebra element $g$ with $g^e = 1$ over a field $K$ where $(e : K) \ne 0$ and $X^e - 1$
   splits.
2. The idempotent trace identity (`finrank_range_eq_trace_of_isIdempotent`) and four-term exact
   trace recurrence (`trace_sub_mul_eq_of_comm`).
3. Graded finite-difference polynomiality (`poly_mul_traceSeries_of_gradedFinMod`) for finitely
   generated $\mathbb{N}$-graded $K[X_0, \dots, X_{s-1}]$-modules (`GradedFinMod`,
   `GradedFinMod.ofDecomposition`, `GradedFinMod.isInternal_deg`, `GradedEndo`, `IsPolySeries`).

## References

* Raghavendra N Bhat, Cristian Cobeli, Alexandru Zaharescu, *On Quasi-Periodicity in
  Proth-Gilbreath Triangles*, arXiv:2307.11776 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace PaperLib.AlgebraicGeometry.TangentPositivity

noncomputable section

section SpectralProjectors

/-- If `(e : K) ≠ 0` and $X^e - 1$ splits over $K$, then `Polynomial.nthRootsFinset e (1 : K)`
has cardinality `e`. -/
lemma card_nthRootsFinset_one (K : Type*) [Field K] {e : ℕ}
    (he0 : (e : K) ≠ 0) (hsplits : ((Polynomial.X : K[X]) ^ e - 1).Splits) :
    (Polynomial.nthRootsFinset e (1 : K)).card = e := by
  classical
  have hsep : ((Polynomial.X : K[X]) ^ e - 1).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C (1 : K) he0 one_ne_zero
  have hnodup : (Polynomial.nthRoots e (1 : K)).Nodup := by
    simpa [Polynomial.nthRoots] using Polynomial.nodup_roots hsep
  have hcard : (Polynomial.nthRoots e (1 : K)).card = e := by
    rw [Polynomial.nthRoots, Polynomial.C_1, Polynomial.splits_iff_card_roots.mp hsplits]
    simpa using Polynomial.natDegree_X_pow_sub_C (n := e) (1 : K)
  rw [Polynomial.nthRootsFinset, Multiset.toFinset_card_of_nodup hnodup, hcard]

/-- If `(e : K) ≠ 0` and $X^e - 1$ splits over $K$, then $\sum_{\zeta^e = 1} \zeta^{-k} = 0$
for every $0 < k < e$. -/
lemma sum_inv_pow_nthRootsFinset_one (K : Type*) [Field K] {e k : ℕ}
    (he0 : (e : K) ≠ 0) (hsplits : ((Polynomial.X : K[X]) ^ e - 1).Splits)
    (hk0 : 0 < k) (hke : k < e) :
    ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K), (ζ⁻¹) ^ k = 0 := by
  classical
  have he_ne : e ≠ 0 := fun h0 ↦ he0 (by simp [h0])
  have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he_ne
  have hcard_lt : (Polynomial.nthRootsFinset k (1 : K)).card <
      (Polynomial.nthRootsFinset e (1 : K)).card := by
    calc
      (Polynomial.nthRootsFinset k (1 : K)).card ≤
          (Polynomial.nthRoots k (1 : K)).card := Multiset.toFinset_card_le _
      _ ≤ k := Polynomial.card_nthRoots k (1 : K)
      _ < e := hke
      _ = (Polynomial.nthRootsFinset e (1 : K)).card :=
        (card_nthRootsFinset_one K he0 hsplits).symm
  obtain ⟨ξ, hξR, hξ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hξ_pow : ξ ^ e = 1 := (Polynomial.mem_nthRootsFinset he (1 : K)).mp hξR
  have hξ_ne0 : ξ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow he_ne] at hξ_pow
    exact zero_ne_one hξ_pow
  have hξ_pow_k : ξ ^ k ≠ 1 := by
    simpa [Polynomial.mem_nthRootsFinset hk0 (1 : K)] using hξ_not
  have hinv_k : (ξ⁻¹) ^ k ≠ 1 := by
    rw [inv_pow, inv_ne_one]
    exact hξ_pow_k
  let S := ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K), (ζ⁻¹) ^ k
  have hperm : S = ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K), ((ξ * ζ)⁻¹) ^ k := by
    refine (Finset.sum_bij (fun ζ _ ↦ ξ * ζ) ?_ ?_ ?_ ?_).symm
    · intro ζ hζ
      rw [Polynomial.mem_nthRootsFinset he (1 : K), mul_pow, hξ_pow,
        (Polynomial.mem_nthRootsFinset he (1 : K)).mp hζ, one_mul]
    · intro ζ₁ _ ζ₂ _ h
      exact mul_left_cancel₀ hξ_ne0 h
    · intro ζ hζ
      refine ⟨ξ⁻¹ * ζ, ?_, by simp [hξ_ne0]⟩
      rw [Polynomial.mem_nthRootsFinset he (1 : K), mul_pow, inv_pow, hξ_pow, inv_one, one_mul]
      exact (Polynomial.mem_nthRootsFinset he (1 : K)).mp hζ
    · intro ζ _
      rfl
  have hmul : S = (ξ⁻¹) ^ k * S := by
    calc
      S = ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K), ((ξ * ζ)⁻¹) ^ k := hperm
      _ = ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K), (ξ⁻¹) ^ k * (ζ⁻¹) ^ k := by
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        rw [mul_inv, mul_pow]
      _ = (ξ⁻¹) ^ k * S := (Finset.mul_sum _ _ _).symm
  have hprod : (1 - (ξ⁻¹) ^ k) * S = 0 := by
    rw [sub_mul, one_mul, ← hmul, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm hinv_k))

/-- The $\zeta$-eigenprojector associated to a $K$-algebra element $g$ with $g^e = 1$. -/
@[expose] def eigenProj (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]
    (e : ℕ) (g : A) (ζ : K) : A :=
  (e : K)⁻¹ • ∑ k : Fin e, (ζ⁻¹ ^ (k : ℕ)) • g ^ (k : ℕ)

/-- Pointwise evaluation of a linear-endomorphism spectral projector `eigenProj K e g ζ`. -/
lemma eigenProj_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (e : ℕ) (g : V →ₗ[K] V) (ζ : K) (v : V) :
    eigenProj K e g ζ v = (e : K)⁻¹ • ∑ k : Fin e, (ζ⁻¹ ^ (k : ℕ)) • (g ^ (k : ℕ)) v := by
  simp [eigenProj]

/-- Left multiplication by $g$ acts on `eigenProj K e g ζ` by scalar multiplication by $\zeta$. -/
lemma mul_eigenProj {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {e : ℕ} (he : 1 ≤ e) {g : A} (hg : g ^ e = 1) {ζ : K} (hζ : ζ ^ e = 1) :
    g * eigenProj K e g ζ = ζ • eigenProj K e g ζ := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hζ
    exact zero_ne_one hζ
  simp only [eigenProj, Algebra.mul_smul_comm, Finset.mul_sum]
  rw [smul_comm ζ (e : K)⁻¹]
  congr 1
  have hterm : ∀ k : Fin e,
      (ζ⁻¹ ^ (k : ℕ)) • (g * g ^ (k : ℕ)) =
        (ζ * (ζ⁻¹ ^ ((k : ℕ) + 1))) • g ^ ((k : ℕ) + 1) := by
    intro k
    rw [← pow_succ']
    congr 1
    rw [pow_succ, ← mul_assoc, mul_comm ζ (ζ⁻¹ ^ (k : ℕ)), mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
  calc
    ∑ k : Fin e, (ζ⁻¹ ^ (k : ℕ)) • (g * g ^ (k : ℕ))
        = ∑ k : Fin e, (ζ * (ζ⁻¹ ^ ((k : ℕ) + 1))) • g ^ ((k : ℕ) + 1) :=
      Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ζ • ∑ k : Fin e, (ζ⁻¹ ^ ((k : ℕ) + 1)) • g ^ ((k : ℕ) + 1) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]
    _ = ζ • ∑ k : Fin e, (ζ⁻¹ ^ (k : ℕ)) • g ^ (k : ℕ) := by
      congr 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul]
      rw [add_comm]
      congr 1
      rw [inv_pow, hζ, inv_one, one_smul, hg]

/-- Left multiplication by $g^k$ acts on `eigenProj K e g ζ` by scalar multiplication by
$\zeta^k$. -/
lemma pow_mul_eigenProj {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {e : ℕ} (he : 1 ≤ e) {g : A} (hg : g ^ e = 1) {ζ : K} (hζ : ζ ^ e = 1) (k : ℕ) :
    g ^ k * eigenProj K e g ζ = (ζ ^ k) • eigenProj K e g ζ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, mul_eigenProj he hg hζ, smul_smul,
      ← pow_succ]

/-- When `(e : K) ≠ 0`, `eigenProj K e g ζ` is idempotent whenever $g^e = 1$ and $\zeta^e = 1$. -/
lemma eigenProj_mul_eigenProj_same {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {e : ℕ} (he0 : (e : K) ≠ 0) {g : A} (hg : g ^ e = 1) {ζ : K} (hζ : ζ ^ e = 1) :
    eigenProj K e g ζ * eigenProj K e g ζ = eigenProj K e g ζ := by
  have he_ne : e ≠ 0 := fun h0 ↦ he0 (by simp [h0])
  have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he_ne
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow he_ne] at hζ
    exact zero_ne_one hζ
  calc
    eigenProj K e g ζ * eigenProj K e g ζ
        = (e : K)⁻¹ • ∑ k : Fin e,
            ((ζ⁻¹ ^ (k : ℕ)) • g ^ (k : ℕ)) * eigenProj K e g ζ := by
      rw [eigenProj, Algebra.smul_mul_assoc, Finset.sum_mul]
    _ = (e : K)⁻¹ • ∑ k : Fin e, ((ζ⁻¹ ^ (k : ℕ)) * (ζ ^ (k : ℕ))) • eigenProj K e g ζ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_mul_assoc, pow_mul_eigenProj he hg hζ, smul_smul]
    _ = (e : K)⁻¹ • ∑ _k : Fin e, eigenProj K e g ζ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_smul]
    _ = (e : K)⁻¹ • ((e : K) • eigenProj K e g ζ) := by
      simp [Nat.cast_smul_eq_nsmul]
    _ = eigenProj K e g ζ := by
      rw [smul_smul, inv_mul_cancel₀ he0, one_smul]

/-- Distinct $e$-th roots of unity yield orthogonal spectral projectors. -/
lemma eigenProj_mul_eigenProj_of_ne {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {e : ℕ} (he : 1 ≤ e) {g : A} (hg : g ^ e = 1) {μ ζ : K}
    (hμ : μ ^ e = 1) (hζ : ζ ^ e = 1) (hne : μ ≠ ζ) :
    eigenProj K e g μ * eigenProj K e g ζ = 0 := by
  have hμ0 : μ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hμ
    exact zero_ne_one hμ
  have hr_ne : μ⁻¹ * ζ ≠ 1 := by
    intro h1
    apply hne
    calc
      μ = μ * 1 := (mul_one μ).symm
      _ = μ * (μ⁻¹ * ζ) := by rw [h1]
      _ = ζ := by rw [← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
  have hr_pow : (μ⁻¹ * ζ) ^ e = 1 := by
    rw [mul_pow, inv_pow, hμ, hζ, inv_one, one_mul]
  have hsum : ∑ k : Fin e, (μ⁻¹ * ζ) ^ (k : ℕ) = 0 := by
    have hgeom : (∑ k ∈ Finset.range e, (μ⁻¹ * ζ) ^ k) * (μ⁻¹ * ζ - 1) =
        (μ⁻¹ * ζ) ^ e - 1 := geom_sum_mul (μ⁻¹ * ζ) e
    rw [hr_pow, sub_self] at hgeom
    have h0 := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)
    simpa [Fin.sum_univ_eq_sum_range] using h0
  calc
    eigenProj K e g μ * eigenProj K e g ζ
        = (e : K)⁻¹ • ∑ k : Fin e,
            ((μ⁻¹ ^ (k : ℕ)) • g ^ (k : ℕ)) * eigenProj K e g ζ := by
      rw [eigenProj, Algebra.smul_mul_assoc, Finset.sum_mul]
    _ = (e : K)⁻¹ • ∑ k : Fin e, ((μ⁻¹ * ζ) ^ (k : ℕ)) • eigenProj K e g ζ := by
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_mul_assoc, pow_mul_eigenProj he hg hζ, smul_smul, mul_pow]
    _ = (e : K)⁻¹ • ((∑ k : Fin e, (μ⁻¹ * ζ) ^ (k : ℕ)) • eigenProj K e g ζ) := by
      rw [← Finset.sum_smul]
    _ = 0 := by
      rw [hsum, zero_smul, smul_zero]

/-- If `(e : K) ≠ 0` and $X^e - 1$ splits over $K$, the spectral eigenprojectors over
`Polynomial.nthRootsFinset e (1 : K)` sum to `1`. -/
lemma sum_eigenProj {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {e : ℕ} (he0 : (e : K) ≠ 0) (hsplits : ((Polynomial.X : K[X]) ^ e - 1).Splits) (g : A) :
    ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K), eigenProj K e g ζ = 1 := by
  have he_ne : e ≠ 0 := fun h0 ↦ he0 (by simp [h0])
  simp only [eigenProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∑ k : Fin e, ∑ ζ ∈ Polynomial.nthRootsFinset e (1 : K),
      (ζ⁻¹ ^ (k : ℕ)) • g ^ (k : ℕ) = ((e : K) • (1 : A)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he_ne
    rw [Fin.sum_univ_succ]
    have h0 : ∑ ζ ∈ Polynomial.nthRootsFinset (m + 1) (1 : K), (ζ⁻¹ ^ 0) • g ^ 0 =
        ((m + 1 : ℕ) : K) • (1 : A) := by
      simp only [pow_zero, one_smul, Finset.sum_const,
        card_nthRootsFinset_one K he0 hsplits]
      rw [← Nat.cast_smul_eq_nsmul K (m + 1) (1 : A)]
    have hrest : ∑ x : Fin m, ∑ ζ ∈ Polynomial.nthRootsFinset (m + 1) (1 : K),
        (ζ⁻¹ ^ ((x.succ : ℕ))) • g ^ ((x.succ : ℕ)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [← Finset.sum_smul]
      have hs := sum_inv_pow_nthRootsFinset_one K (e := m + 1) (k := (x.succ : ℕ))
        he0 hsplits (by simp) x.succ.isLt
      simp only [Fin.val_succ] at hs ⊢
      rw [hs, zero_smul]
    rw [Fin.val_zero, h0, hrest, add_zero]
  rw [hsplit, smul_smul, inv_mul_cancel₀ he0, one_smul]

end SpectralProjectors

section ExactTrace

private lemma trace_eq_add_of_exact {K M N Q : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    [AddCommGroup Q] [Module K Q] [Module.Finite K Q]
    {i : N →ₗ[K] M} {π : M →ₗ[K] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : M →ₗ[K] M} {fN : N →ₗ[K] N} {fQ : Q →ₗ[K] Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π) :
    LinearMap.trace K M f = LinearMap.trace K N fN + LinearMap.trace K Q fQ := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr hπ)
  have hmem : ∀ x : M, x - s (π x) ∈ LinearMap.range i := by
    intro x
    rw [LinearMap.exact_iff] at hex
    rw [← hex, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  let e : N ≃ₗ[K] LinearMap.range i := LinearEquiv.ofInjective i hi
  let r : M →ₗ[K] N := e.symm.toLinearMap ∘ₗ (LinearMap.id - s ∘ₗ π).codRestrict _ hmem
  have hir : ∀ x : M, i (r x) = x - s (π x) := fun x ↦ by
    simp [r, e]
  have hdec : i ∘ₗ r + s ∘ₗ π = LinearMap.id := by
    ext x
    simp [hir x]
  have hri : r ∘ₗ i = LinearMap.id := by
    ext n
    apply hi
    have hπi : π (i n) = 0 := hex.apply_apply_eq_zero n
    simpa [hπi] using hir (i n)
  calc
    LinearMap.trace K M f
        = LinearMap.trace K M (f ∘ₗ (i ∘ₗ r + s ∘ₗ π)) := by rw [hdec, LinearMap.comp_id]
    _ = LinearMap.trace K M ((f ∘ₗ i) ∘ₗ r) + LinearMap.trace K M ((f ∘ₗ s) ∘ₗ π) := by
          rw [LinearMap.comp_add, map_add, LinearMap.comp_assoc, LinearMap.comp_assoc]
    _ = LinearMap.trace K N ((r ∘ₗ i) ∘ₗ fN) + LinearMap.trace K Q (fQ ∘ₗ (π ∘ₗ s)) := by
          rw [hN, LinearMap.trace_comp_comm' r (i ∘ₗ fN), LinearMap.trace_comp_comm' π (f ∘ₗ s)]
          congr 1
          rw [← LinearMap.comp_assoc, hQ, LinearMap.comp_assoc]
    _ = LinearMap.trace K N fN + LinearMap.trace K Q fQ := by
          rw [hri, hs, LinearMap.id_comp, LinearMap.comp_id]

/-- For an idempotent endomorphism $p$ on a finite-dimensional $K$-vector space $V$,
the dimension of $\mathrm{im}(p)$ cast to $K$ equals $\mathrm{Tr}(p)$. -/
theorem finrank_range_eq_trace_of_isIdempotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (p : V →ₗ[K] V) (hp : p ∘ₗ p = p) :
    (Module.finrank K (LinearMap.range p) : K) = LinearMap.trace K V p := by
  let q : V →ₗ[K] LinearMap.range p := p.rangeRestrict
  have hq_surj : Function.Surjective q := by
    rintro ⟨y, x, rfl⟩
    refine ⟨p x, Subtype.ext ?_⟩
    exact LinearMap.congr_fun hp x
  have hex : Function.Exact (LinearMap.ker p).subtype q := by
    rw [LinearMap.exact_iff]
    ext x
    simp [q, LinearMap.mem_ker]
  have hcomm1 : p ∘ₗ (LinearMap.ker p).subtype = (LinearMap.ker p).subtype ∘ₗ 0 := by
    ext ⟨x, hx⟩
    simpa [LinearMap.mem_ker] using hx
  have hcomm2 : q ∘ₗ p = LinearMap.id ∘ₗ q := by
    ext x
    exact LinearMap.congr_fun hp x
  have htr := trace_eq_add_of_exact (K := K) (M := V) (N := LinearMap.ker p)
    (Q := LinearMap.range p) (Submodule.injective_subtype _) hq_surj hex hcomm1 hcomm2
  rw [map_zero, zero_add, LinearMap.trace_id] at htr
  simpa using htr.symm

/-- Four-term exact trace identity for a map $m : A \to B$ satisfying
$g_B \circ m = \mu m \circ g_A$ with $\mu \ne 0$:
$\mathrm{Tr}(g_B) - \mu \mathrm{Tr}(g_A) =
\mathrm{Tr}(g_Q) - \mu \mathrm{Tr}(g_K)$. -/
theorem trace_sub_mul_eq_of_comm {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [Module.Finite K A]
    [AddCommGroup B] [Module K B] [Module.Finite K B]
    (m : A →ₗ[K] B) (gA : A →ₗ[K] A) (gB : B →ₗ[K] B)
    (μ : K) (hμ : μ ≠ 0) (hcomm : gB ∘ₗ m = μ • (m ∘ₗ gA))
    (gK : LinearMap.ker m →ₗ[K] LinearMap.ker m)
    (hgK : ∀ x : LinearMap.ker m, (gK x : A) = gA x)
    (gQ : (B ⧸ LinearMap.range m) →ₗ[K] (B ⧸ LinearMap.range m))
    (hgQ : ∀ b : B, gQ (Submodule.Quotient.mk b) = Submodule.Quotient.mk (gB b)) :
    LinearMap.trace K B gB - μ * LinearMap.trace K A gA =
      LinearMap.trace K (B ⧸ LinearMap.range m) gQ -
        μ * LinearMap.trace K (LinearMap.ker m) gK := by
  have hgI_mem : ∀ y ∈ LinearMap.range m, gB y ∈ LinearMap.range m := by
    rintro y ⟨a, rfl⟩
    refine ⟨μ • gA a, ?_⟩
    rw [map_smul]
    exact (LinearMap.congr_fun hcomm a).symm
  let gI : LinearMap.range m →ₗ[K] LinearMap.range m := gB.restrict hgI_mem
  have htrB : LinearMap.trace K B gB =
      LinearMap.trace K (LinearMap.range m) gI +
        LinearMap.trace K (B ⧸ LinearMap.range m) gQ := by
    refine trace_eq_add_of_exact (K := K) (M := B) (N := LinearMap.range m)
      (Q := B ⧸ LinearMap.range m) (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) ?_ ?_
    · ext ⟨y, hy⟩; rfl
    · ext b; exact (hgQ b).symm
  let gA_quot : (A ⧸ LinearMap.ker m) →ₗ[K] (A ⧸ LinearMap.ker m) := by
    refine Submodule.mapQ (LinearMap.ker m) (LinearMap.ker m) gA fun a ha ↦ ?_
    rw [LinearMap.mem_ker] at ha
    rw [Submodule.mem_comap, LinearMap.mem_ker]
    have h0 : μ • m (gA a) = 0 := by
      calc
        μ • m (gA a) = gB (m a) := (LinearMap.congr_fun hcomm a).symm
        _ = 0 := by rw [ha, map_zero]
    exact (smul_eq_zero.mp h0).resolve_left hμ
  have htrA : LinearMap.trace K A gA =
      LinearMap.trace K (LinearMap.ker m) gK +
        LinearMap.trace K (A ⧸ LinearMap.ker m) gA_quot := by
    refine trace_eq_add_of_exact (K := K) (M := A) (N := LinearMap.ker m)
      (Q := A ⧸ LinearMap.ker m) (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) ?_ ?_
    · ext ⟨a, ha⟩; exact (hgK ⟨a, ha⟩).symm
    · ext a; rfl
  let e := m.quotKerEquivRange
  have hconj : e.conj gA_quot = μ⁻¹ • gI := by
    ext ⟨y, a, rfl⟩
    have hinv : e.symm ⟨m a, a, rfl⟩ = Submodule.Quotient.mk a := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    have hm : gB (m a) = μ • m (gA a) := LinearMap.congr_fun hcomm a
    calc
      (e.conj gA_quot ⟨m a, a, rfl⟩ : B) = (e (gA_quot (e.symm ⟨m a, a, rfl⟩)) : B) := rfl
      _ = m (gA a) := by rw [hinv]; rfl
      _ = μ⁻¹ • gB (m a) := by rw [hm, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = ((μ⁻¹ • gI) ⟨m a, a, rfl⟩ : B) := rfl
  have htr_quot : μ * LinearMap.trace K (A ⧸ LinearMap.ker m) gA_quot =
      LinearMap.trace K (LinearMap.range m) gI := by
    rw [← LinearMap.trace_conj' gA_quot e, hconj, map_smul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  rw [htrB, htrA, mul_add, htr_quot]
  ring

end ExactTrace

section GradedFiniteDifference

/-- A finitely generated $\mathbb{N}$-graded $K[X_0, \dots, X_{s-1}]$-module with explicit
degree-$d$ finite-dimensional subspaces and degree projections, allowing independent universes
`K : Type u` and `M : Type v`. -/
structure GradedFinMod.{u, v} (K : Type u) [Field K] (s : ℕ) where
  /-- The underlying graded module. -/
  M : Type v
  [addCommGroup : AddCommGroup M]
  [moduleP : Module (MvPolynomial (Fin s) K) M]
  [moduleK : Module K M]
  [isScalarTower : IsScalarTower K (MvPolynomial (Fin s) K) M]
  [finiteP : Module.Finite (MvPolynomial (Fin s) K) M]
  /-- The degree-$d$ $K$-submodule. -/
  deg : ℕ → Submodule K M
  /-- The projection onto degree $d$. -/
  proj : ℕ → (M →ₗ[K] M)
  [finiteDeg : ∀ d, Module.Finite K (deg d)]
  /-- `proj d x` lies in `deg d`. -/
  proj_mem : ∀ d x, proj d x ∈ deg d
  /-- `proj d` acts as the identity on `deg d`. -/
  proj_of_mem : ∀ d {x}, x ∈ deg d → proj d x = x
  /-- `proj d` vanishes on `deg d'` whenever `d ≠ d'`. -/
  proj_of_ne : ∀ {d d'} {x}, d ≠ d' → x ∈ deg d' → proj d x = 0
  /-- The graded subspaces span `M`. -/
  iSup_deg : iSup deg = ⊤
  /-- Multiplication by each variable $X_i$ increases degree by $1$. -/
  X_smul_mem : ∀ (i : Fin s) (d : ℕ) {x : M},
    x ∈ deg d → (MvPolynomial.X i : MvPolynomial (Fin s) K) • x ∈ deg (d + 1)

attribute [instance] GradedFinMod.addCommGroup GradedFinMod.moduleP GradedFinMod.moduleK
  GradedFinMod.isScalarTower GradedFinMod.finiteP GradedFinMod.finiteDeg

universe u v

/-- Any `DirectSum.Decomposition` into finite-dimensional $K$-submodules `deg : ℕ → Submodule K M`
satisfying $X_i \cdot M_d \subseteq M_{d+1}$ induces a `GradedFinMod` with independent universes
`K : Type u` and `M : Type v`. -/
@[expose] def GradedFinMod.ofDecomposition {K : Type u} {M : Type v} [Field K] {s : ℕ}
    [AddCommGroup M] [Module (MvPolynomial (Fin s) K) M] [Module K M]
    [IsScalarTower K (MvPolynomial (Fin s) K) M]
    [Module.Finite (MvPolynomial (Fin s) K) M]
    (deg : ℕ → Submodule K M) [DirectSum.Decomposition deg]
    [∀ d, Module.Finite K (deg d)]
    (hX : ∀ (i : Fin s) (d : ℕ) {x : M},
      x ∈ deg d → (MvPolynomial.X i : MvPolynomial (Fin s) K) • x ∈ deg (d + 1)) :
    GradedFinMod.{u, v} K s where
  M := M
  deg := deg
  proj d :=
    (deg d).subtype.comp
      ((DirectSum.component K ℕ (fun n ↦ deg n) d).comp
        (DirectSum.decomposeLinearEquiv deg).toLinearMap)
  proj_mem d x := ((DirectSum.decomposeLinearEquiv deg x) d).property
  proj_of_mem d {x} hx := by
    change ((DirectSum.decompose deg x) d : M) = x
    exact DirectSum.decompose_of_mem_same deg hx
  proj_of_ne {d d' x} hne hx := by
    change ((DirectSum.decompose deg x) d : M) = 0
    exact DirectSum.decompose_of_mem_ne deg hx hne.symm
  iSup_deg := (DirectSum.Decomposition.isInternal deg).submodule_iSup_eq_top
  X_smul_mem := hX

/-- Every `GradedFinMod` decomposes internally as the direct sum of its degree subspaces. -/
theorem GradedFinMod.isInternal_deg {K : Type u} [Field K] {s : ℕ}
    (G : GradedFinMod.{u, v} K s) :
    DirectSum.IsInternal G.deg := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, G.iSup_deg⟩
  rw [iSupIndep_def]
  intro d
  rw [Submodule.disjoint_def]
  intro x hxd hxsup
  have h1 : G.proj d x = x := G.proj_of_mem d hxd
  have h2 : G.proj d x = 0 := by
    clear hxd h1
    induction hxsup using Submodule.iSup_induction' with
    | mem j y hy =>
      induction hy using Submodule.iSup_induction' with
      | mem hne z hz => exact G.proj_of_ne hne.symm hz
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
  exact h1.symm.trans h2

/-- A $K$-linear endomorphism of a `GradedFinMod` preserving degree and scaling each variable
$X_i$ by a nonzero scalar $\mu_i$. -/
structure GradedEndo {K : Type u} [Field K] {s : ℕ}
    (G : GradedFinMod.{u, v} K s) where
  /-- The underlying $K$-linear endomorphism. -/
  toLinearMap : G.M →ₗ[K] G.M
  /-- The endomorphism preserves every degree piece. -/
  map_deg : ∀ d {x}, x ∈ G.deg d → toLinearMap x ∈ G.deg d
  /-- The eigenvalues scaling each variable $X_i$. -/
  μ : Fin s → K
  /-- Each scaling eigenvalue $\mu_i$ is nonzero. -/
  μ_ne_zero : ∀ i, μ i ≠ 0
  /-- Equivariance: `toLinearMap (X_i • x) = μ_i • (X_i • toLinearMap x)`. -/
  smul_X : ∀ (i : Fin s) (x : G.M),
    toLinearMap ((MvPolynomial.X i : MvPolynomial (Fin s) K) • x) =
      μ i • ((MvPolynomial.X i : MvPolynomial (Fin s) K) • toLinearMap x)

/-- Restriction of a `GradedEndo` to degree $d$. -/
@[expose] def GradedEndo.restrictDeg {K : Type u} [Field K] {s : ℕ}
    {G : GradedFinMod.{u, v} K s} (E : GradedEndo G) (d : ℕ) : G.deg d →ₗ[K] G.deg d :=
  E.toLinearMap.restrict (fun _ hx ↦ E.map_deg d hx)

/-- Pointwise coercion of `GradedEndo.restrictDeg E d x` into `G.M`. -/
@[simp]
lemma GradedEndo.restrictDeg_coe {K : Type u} [Field K] {s : ℕ}
    {G : GradedFinMod.{u, v} K s} (E : GradedEndo G) (d : ℕ) (x : G.deg d) :
    (E.restrictDeg d x : G.M) = E.toLinearMap x.val := by
  unfold GradedEndo.restrictDeg
  rfl

/-- The generating trace series $\sum_{d \ge 0} \mathrm{Tr}(g \mid M_d) t^d$. -/
@[expose] def GradedEndo.traceSeries {K : Type u} [Field K] {s : ℕ}
    {G : GradedFinMod.{u, v} K s} (E : GradedEndo G) : PowerSeries K :=
  PowerSeries.mk fun d ↦ LinearMap.trace K (G.deg d) (E.restrictDeg d)

/-- The $d$-th coefficient of `E.traceSeries` is the trace of `E.restrictDeg d`. -/
@[simp]
lemma GradedEndo.traceSeries_coeff {K : Type u} [Field K] {s : ℕ}
    {G : GradedFinMod.{u, v} K s} (E : GradedEndo G) (d : ℕ) :
    PowerSeries.coeff d E.traceSeries = LinearMap.trace K (G.deg d) (E.restrictDeg d) := by
  dsimp only [GradedEndo.traceSeries]
  rw [PowerSeries.coeff_mk]

/-- A power series has eventually zero coefficients. -/
@[expose] def IsPolySeries {K : Type*} [Semiring K] (F : PowerSeries K) : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, PowerSeries.coeff d F = 0

/-- The zero power series is polynomial. -/
lemma isPolySeries_zero {K : Type*} [Semiring K] : IsPolySeries (0 : PowerSeries K) :=
  ⟨0, fun _ _ ↦ by simp⟩

/-- The sum of two polynomial power series is polynomial. -/
lemma isPolySeries_add {K : Type*} [Semiring K] {F G : PowerSeries K}
    (hF : IsPolySeries F) (hG : IsPolySeries G) : IsPolySeries (F + G) := by
  obtain ⟨DF, hDF⟩ := hF
  obtain ⟨DG, hDG⟩ := hG
  refine ⟨max DF DG, fun d hd ↦ ?_⟩
  rw [map_add, hDF d (le_trans (le_max_left _ _) hd),
    hDG d (le_trans (le_max_right _ _) hd), add_zero]

/-- The difference of two polynomial power series is polynomial. -/
lemma isPolySeries_sub {K : Type*} [Ring K] {F G : PowerSeries K}
    (hF : IsPolySeries F) (hG : IsPolySeries G) : IsPolySeries (F - G) := by
  obtain ⟨DF, hDF⟩ := hF
  obtain ⟨DG, hDG⟩ := hG
  refine ⟨max DF DG, fun d hd ↦ ?_⟩
  rw [map_sub, hDF d (le_trans (le_max_left _ _) hd),
    hDG d (le_trans (le_max_right _ _) hd), sub_zero]

/-- A finite sum of polynomial power series is polynomial. -/
lemma isPolySeries_sum {K ι : Type*} [Semiring K] (s : Finset ι) (F : ι → PowerSeries K)
    (hF : ∀ i ∈ s, IsPolySeries (F i)) : IsPolySeries (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolySeries_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPolySeries_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Multiplying a polynomial power series by $c T$ preserves polynomiality. -/
lemma isPolySeries_C_mul_X_mul {K : Type*} [CommRing K] (c : K) {F : PowerSeries K}
    (hF : IsPolySeries F) :
    IsPolySeries (PowerSeries.C c * PowerSeries.X * F) := by
  obtain ⟨D, hD⟩ := hF
  refine ⟨D + 1, fun d hd ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hD k (by omega), mul_zero]

/-- Multiplying a polynomial power series by a polynomial preserves polynomiality. -/
lemma isPolySeries_polynomial_mul {K : Type*} [CommRing K] (p : K[X]) {F : PowerSeries K}
    (hF : IsPolySeries F) : IsPolySeries ((p : PowerSeries K) * F) := by
  obtain ⟨D, hD⟩ := hF
  refine ⟨p.natDegree + D + 1, fun d hd ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases h1 : ab.1 ≤ p.natDegree
  · have h2 : D ≤ ab.2 := by omega
    rw [hD ab.2 h2, mul_zero]
  · have hgt : p.natDegree < ab.1 := lt_of_not_ge h1
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]

/-- Every element of a `GradedFinMod` is a finite sum of its homogeneous projections. -/
lemma gradedFinMod_exists_finset_span {K : Type u} [Field K] {s : ℕ}
    (G : GradedFinMod.{u, v} K s) :
    ∀ x : G.M, ∃ D : ℕ, x = ∑ d ∈ Finset.range D, G.proj d x := by
  intro x
  have hx : x ∈ ⨆ d : ℕ, G.deg d := by rw [G.iSup_deg]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem d x hx =>
    refine ⟨d + 1, ?_⟩
    rw [Finset.sum_eq_single d]
    · exact (G.proj_of_mem d hx).symm
    · intro d' _ hne
      exact G.proj_of_ne hne hx
    · intro hd
      simp at hd
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Dx, hDx⟩ := ihx
    obtain ⟨Dy, hDy⟩ := ihy
    refine ⟨max Dx Dy, ?_⟩
    have hproj_sum : ∀ {n : ℕ} {z : G.M},
        z = ∑ d ∈ Finset.range n, G.proj d z →
        ∀ d, n ≤ d → G.proj d z = 0 := by
      intro n z hz d hd
      conv_lhs => rw [hz, map_sum]
      refine Finset.sum_eq_zero fun d' hd' ↦ ?_
      rw [Finset.mem_range] at hd'
      exact G.proj_of_ne (by omega) (G.proj_mem d' z)
    have hsum_eq : ∀ {n m : ℕ} (_hnm : n ≤ m) (z : G.M),
        (z = ∑ d ∈ Finset.range n, G.proj d z) →
        z = ∑ d ∈ Finset.range m, G.proj d z := by
      intro n m hnm z hz
      calc
        z = ∑ d ∈ Finset.range n, G.proj d z := hz
        _ = ∑ d ∈ Finset.range m, G.proj d z := by
          refine Finset.sum_subset (Finset.range_mono hnm) fun d hd hdn ↦ ?_
          rw [Finset.mem_range] at hd hdn
          exact hproj_sum hz d (le_of_not_gt hdn)
    conv_lhs =>
      rw [hsum_eq (le_max_left Dx Dy) x hDx, hsum_eq (le_max_right Dx Dy) y hDy,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ (map_add _ _ _).symm

/-- In a finitely generated $\mathbb{N}$-graded module over $K$ ($s = 0$ variables),
high-degree components vanish. -/
lemma gradedFinMod_zero_large_deg_eq_bot {K : Type u} [Field K]
    (G : GradedFinMod.{u, v} K 0) :
    ∃ D : ℕ, ∀ d ≥ D, G.deg d = ⊥ := by
  classical
  obtain ⟨S, hS⟩ := G.finiteP.fg_top
  have hbounds : ∀ y : G.M, ∃ Dy : ℕ, y = ∑ d ∈ Finset.range Dy, G.proj d y :=
    gradedFinMod_exists_finset_span G
  choose Dfn hDfn using hbounds
  refine ⟨S.sup Dfn + 1, fun d hd ↦ ?_⟩
  have hzero : ∀ x : G.M, G.proj d x = 0 := by
    intro x
    have hx_span : x ∈ Submodule.span (MvPolynomial (Fin 0) K) (S : Set G.M) := by
      rw [hS]; trivial
    induction hx_span using Submodule.span_induction with
    | mem y hy =>
      conv_lhs => rw [hDfn y, map_sum]
      refine Finset.sum_eq_zero fun d' hd' ↦ ?_
      rw [Finset.mem_range] at hd'
      have hle : Dfn y ≤ S.sup Dfn := Finset.le_sup hy
      exact G.proj_of_ne (by omega) (G.proj_mem d' y)
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add, ihy, ihz, add_zero]
    | smul p y _ ihy =>
      have hp : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
        induction p using MvPolynomial.induction_on' with
        | monomial e c =>
          have he : e = 0 := Subsingleton.elim _ _
          subst he
          rw [MvPolynomial.monomial_zero', MvPolynomial.eval_C]
        | add a b ha hb =>
          conv_lhs => rw [ha, hb]
          simp only [map_add]
      rw [hp, ← MvPolynomial.algebraMap_eq, algebraMap_smul, map_smul, ihy, smul_zero]
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← G.proj_of_mem d hx, hzero x]

section InductiveStep

private def embedPoly (K : Type u) [Field K] (s : ℕ) :
    MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin (s + 1)) K :=
  MvPolynomial.rename Fin.castSucc

private def dropLastPoly (K : Type u) [Field K] (s : ℕ) :
    MvPolynomial (Fin (s + 1)) K →ₐ[K] MvPolynomial (Fin s) K :=
  MvPolynomial.aeval (Fin.snoc MvPolynomial.X 0)

private lemma sub_embedPoly_dropLastPoly_mem (K : Type u) [Field K] (s : ℕ)
    (p : MvPolynomial (Fin (s + 1)) K) :
    p - embedPoly K s (dropLastPoly K s p) ∈
      Ideal.span {(MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K)} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [embedPoly, dropLastPoly]
  | add p q hp hq =>
    have heq : (p + q) - embedPoly K s (dropLastPoly K s (p + q)) =
        (p - embedPoly K s (dropLastPoly K s p)) +
          (q - embedPoly K s (dropLastPoly K s q)) := by
      simp [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    induction i using Fin.lastCases with
    | last =>
      have hdrop : dropLastPoly K s (p * MvPolynomial.X (Fin.last s)) = 0 := by
        simp [dropLastPoly]
      rw [hdrop, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span rfl)
    | cast j =>
      have heq : p * MvPolynomial.X (Fin.castSucc j) -
          embedPoly K s (dropLastPoly K s (p * MvPolynomial.X (Fin.castSucc j))) =
          (p - embedPoly K s (dropLastPoly K s p)) * MvPolynomial.X (Fin.castSucc j) := by
        simp [dropLastPoly, embedPoly, sub_mul]
      rw [heq]
      exact Ideal.mul_mem_right _ _ hp

private def mulLastLinP {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    G.M →ₗ[MvPolynomial (Fin (s + 1)) K] G.M :=
  LinearMap.lsmul (MvPolynomial (Fin (s + 1)) K) G.M (MvPolynomial.X (Fin.last s))

private lemma mulLastLinP_apply {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (x : G.M) :
    mulLastLinP G x = (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • x :=
  rfl

private def mulLastLinK {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    G.M →ₗ[K] G.M :=
  (mulLastLinP G).restrictScalars K

private lemma mulLastLinK_apply {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (x : G.M) :
    mulLastLinK G x = (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • x :=
  rfl

private def mulLastDeg {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) (d : ℕ) :
    G.deg d →ₗ[K] G.deg (d + 1) where
  toFun x := ⟨mulLastLinK G x.val, G.X_smul_mem (Fin.last s) d x.property⟩
  map_add' x y := Subtype.ext (map_add (mulLastLinK G) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (mulLastLinK G) c x.val)

private lemma mulLast_mem_deg {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (d : ℕ) {x : G.M} (hx : x ∈ G.deg d) :
    mulLastLinK G x ∈ G.deg (d + 1) :=
  G.X_smul_mem (Fin.last s) d hx

private lemma proj_mulLast {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (x : G.M) :
    G.proj 0 (mulLastLinK G x) = 0 ∧
      (∀ d, G.proj (d + 1) (mulLastLinK G x) = mulLastLinK G (G.proj d x)) := by
  obtain ⟨D, hD⟩ := gradedFinMod_exists_finset_span G x
  have hm : mulLastLinK G x = ∑ d ∈ Finset.range D, mulLastLinK G (G.proj d x) := by
    conv_lhs => rw [hD, map_sum]
  constructor
  · rw [hm, map_sum]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    exact G.proj_of_ne (Nat.zero_ne_add_one e) (mulLast_mem_deg G e (G.proj_mem e x))
  · intro d
    rw [hm, map_sum]
    by_cases hd : d < D
    · rw [Finset.sum_eq_single d]
      · exact G.proj_of_mem (d + 1) (mulLast_mem_deg G d (G.proj_mem d x))
      · intro e _ hne
        exact G.proj_of_ne (by omega) (mulLast_mem_deg G e (G.proj_mem e x))
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hd))
    · have hproj0 : G.proj d x = 0 := by
        conv_lhs => rw [hD, map_sum]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [Finset.mem_range] at he
        exact G.proj_of_ne (by omega) (G.proj_mem e x)
      rw [hproj0, map_zero]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_range] at he
      exact G.proj_of_ne (by omega) (mulLast_mem_deg G e (G.proj_mem e x))

private lemma smul_sub_dropLast_eq_zero {K : Type u} [Field K] {s : ℕ}
    {N : Type v} [AddCommGroup N] [Module (MvPolynomial (Fin (s + 1)) K) N]
    (hlast : ∀ x : N, (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • x = 0)
    (p : MvPolynomial (Fin (s + 1)) K) (x : N) :
    p • x = embedPoly K s (dropLastPoly K s p) • x := by
  have hmem := sub_embedPoly_dropLastPoly_mem K s p
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hsub : (p - embedPoly K s (dropLastPoly K s p)) • x = 0 := by
    rw [hr, mul_comm, mul_smul, hlast x, smul_zero]
  rw [sub_smul, sub_eq_zero] at hsub
  exact hsub

private structure KerCarrier {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) where
  val : LinearMap.ker (mulLastLinP G)

@[ext]
private lemma KerCarrier.ext {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    {x y : KerCarrier G} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [KerCarrier.mk.injEq]; exact h

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    AddCommGroup (KerCarrier G) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := KerCarrier.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := KerCarrier.ext (zero_add _)
  add_zero _ := KerCarrier.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := KerCarrier.ext (zero_nsmul _)
  nsmul_succ n x := KerCarrier.ext (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := KerCarrier.ext (zero_zsmul _)
  zsmul_succ' n x := KerCarrier.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := KerCarrier.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := KerCarrier.ext (neg_add_cancel _)
  add_comm _ _ := KerCarrier.ext (add_comm _ _)

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    Module K (KerCarrier G) where
  smul c x := ⟨c • x.val⟩
  one_smul x := KerCarrier.ext (one_smul K x.val)
  mul_smul c₁ c₂ x := KerCarrier.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := KerCarrier.ext (smul_zero c)
  smul_add c x y := KerCarrier.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := KerCarrier.ext (add_smul c₁ c₂ x.val)
  zero_smul x := KerCarrier.ext (zero_smul K x.val)

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    Module (MvPolynomial (Fin s) K) (KerCarrier G) where
  smul q x := ⟨embedPoly K s q • x.val⟩
  one_smul x := KerCarrier.ext (by change embedPoly K s 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul q₁ q₂ x := KerCarrier.ext (by
    change embedPoly K s (q₁ * q₂) • x.val = embedPoly K s q₁ • (embedPoly K s q₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero q := KerCarrier.ext (smul_zero (embedPoly K s q))
  smul_add q x y := KerCarrier.ext (smul_add (embedPoly K s q) x.val y.val)
  add_smul q₁ q₂ x := KerCarrier.ext (by
    change embedPoly K s (q₁ + q₂) • x.val =
      embedPoly K s q₁ • x.val + embedPoly K s q₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := KerCarrier.ext (by
    change embedPoly K s 0 • x.val = 0
    rw [map_zero, zero_smul])

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    IsScalarTower K (MvPolynomial (Fin s) K) (KerCarrier G) where
  smul_assoc c q x := KerCarrier.ext (by
    change embedPoly K s (c • q) • x.val = c • (embedPoly K s q • x.val)
    rw [map_smul, smul_assoc])

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    Module.Finite (MvPolynomial (Fin s) K) (KerCarrier G) := by
  classical
  have hnoeth : IsNoetherian (MvPolynomial (Fin (s + 1)) K) G.M :=
    isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial (Fin (s + 1)) K) G.M
  have hfg : (LinearMap.ker (mulLastLinP G)).FG :=
    hnoeth.noetherian (LinearMap.ker (mulLastLinP G))
  have hfg_top : (⊤ : Submodule (MvPolynomial (Fin (s + 1)) K)
      (LinearMap.ker (mulLastLinP G))).FG :=
    Submodule.fg_top _ |>.mpr hfg
  obtain ⟨S, hS⟩ := hfg_top
  refine ⟨⟨S.image KerCarrier.mk, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x⟩ _
  have hlast : ∀ y : LinearMap.ker (mulLastLinP G),
      (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • y = 0 := by
    intro ⟨y, hy⟩
    apply Subtype.ext
    change (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • y = 0
    exact hy
  have hx : x ∈ Submodule.span (MvPolynomial (Fin (s + 1)) K) (S : Set _) := by
    rw [hS]; trivial
  clear ‹_ ∈ ⊤›
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  | zero => exact Submodule.zero_mem _
  | add y z _ _ ihy ihz =>
    exact Submodule.add_mem _ ihy ihz
  | smul p y _ ihy =>
    have hsm : (⟨p • y⟩ : KerCarrier G) = dropLastPoly K s p • ⟨y⟩ := by
      apply KerCarrier.ext
      exact smul_sub_dropLast_eq_zero hlast p y
    rw [hsm]
    exact Submodule.smul_mem _ _ ihy

private def kerDeg {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) (d : ℕ) :
    Submodule K (KerCarrier G) where
  carrier := {x | (x.val : G.M) ∈ G.deg d}
  add_mem' := Submodule.add_mem (G.deg d)
  zero_mem' := Submodule.zero_mem (G.deg d)
  smul_mem' c _ hx := (G.deg d).smul_mem c hx

private def kerProj {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) (d : ℕ) :
    KerCarrier G →ₗ[K] KerCarrier G where
  toFun x := ⟨⟨G.proj d x.val.val, by
    rw [LinearMap.mem_ker, mulLastLinP_apply, ← mulLastLinK_apply]
    have h0 : mulLastLinK G x.val.val = 0 := x.val.property
    have hm := (proj_mulLast G x.val.val).2 d
    rw [h0, map_zero] at hm
    exact hm.symm⟩⟩
  map_add' _ _ := KerCarrier.ext (Subtype.ext (map_add (G.proj d) _ _))
  map_smul' c _ := KerCarrier.ext (Subtype.ext (map_smul (G.proj d) c _))

private def kerDegEquiv {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) (d : ℕ) :
    kerDeg G d ≃ₗ[K] LinearMap.ker (mulLastDeg G d) where
  toFun x := ⟨⟨x.val.val.val, x.property⟩, Subtype.ext x.val.val.property⟩
  invFun y := ⟨⟨⟨y.val.val, congrArg Subtype.val y.property⟩⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def kerMod {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    GradedFinMod K s where
  M := KerCarrier G
  deg := kerDeg G
  proj := kerProj G
  finiteDeg d := Module.Finite.equiv (kerDegEquiv G d).symm
  proj_mem d x := G.proj_mem d x.val.val
  proj_of_mem d {_x} hx := KerCarrier.ext (Subtype.ext (G.proj_of_mem d hx))
  proj_of_ne {_d _d' _x} hne hx := KerCarrier.ext (Subtype.ext (G.proj_of_ne hne hx))
  iSup_deg := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨D, hD⟩ := gradedFinMod_exists_finset_span G x.val.val
    have hsum : x = ∑ d ∈ Finset.range D, kerProj G d x := by
      apply KerCarrier.ext
      apply Subtype.ext
      rw [hD]
      clear hD
      induction Finset.range D using Finset.induction_on with
      | empty => simp; rfl
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg₂ (· + ·) rfl ih
    rw [hsum]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d (G.proj_mem d x.val.val)
  X_smul_mem i d {x} hx := by
    change embedPoly K s (MvPolynomial.X i) • x.val.val ∈ G.deg (d + 1)
    simp only [embedPoly, MvPolynomial.rename_X]
    exact G.X_smul_mem (Fin.castSucc i) d hx

private def kerEndo {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) : GradedEndo (kerMod G) where
  toLinearMap :=
    { toFun := fun x ↦ (⟨⟨E.toLinearMap x.val.val, by
        rw [LinearMap.mem_ker, mulLastLinP_apply]
        have hx0 : (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • x.val.val = 0 :=
          x.val.property
        have hsm := E.smul_X (Fin.last s) x.val.val
        rw [hx0, map_zero] at hsm
        exact (smul_eq_zero.mp hsm.symm).resolve_left (E.μ_ne_zero (Fin.last s))⟩⟩ : KerCarrier G)
      map_add' _ _ := KerCarrier.ext (Subtype.ext (map_add E.toLinearMap _ _))
      map_smul' c _ := KerCarrier.ext (Subtype.ext (map_smul E.toLinearMap c _)) }
  map_deg d {x} hx := E.map_deg d hx
  μ i := E.μ (Fin.castSucc i)
  μ_ne_zero i := E.μ_ne_zero (Fin.castSucc i)
  smul_X i x := by
    apply KerCarrier.ext
    apply Subtype.ext
    change E.toLinearMap (embedPoly K s (MvPolynomial.X i) • x.val.val) =
      E.μ (Fin.castSucc i) • (embedPoly K s (MvPolynomial.X i) • E.toLinearMap x.val.val)
    simp only [embedPoly, MvPolynomial.rename_X]
    exact E.smul_X (Fin.castSucc i) x.val.val

private structure QuotCarrier {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) where
  val : G.M ⧸ LinearMap.range (mulLastLinP G)

@[ext]
private lemma QuotCarrier.ext {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    {x y : QuotCarrier G} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [QuotCarrier.mk.injEq]; exact h

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    AddCommGroup (QuotCarrier G) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := QuotCarrier.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := QuotCarrier.ext (zero_add _)
  add_zero _ := QuotCarrier.ext (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero _ := QuotCarrier.ext (zero_nsmul _)
  nsmul_succ n x := QuotCarrier.ext (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' _ := QuotCarrier.ext (zero_zsmul _)
  zsmul_succ' n x := QuotCarrier.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := QuotCarrier.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := QuotCarrier.ext (neg_add_cancel _)
  add_comm _ _ := QuotCarrier.ext (add_comm _ _)

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    Module K (QuotCarrier G) where
  smul c x := ⟨c • x.val⟩
  one_smul x := QuotCarrier.ext (one_smul K x.val)
  mul_smul c₁ c₂ x := QuotCarrier.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := QuotCarrier.ext (smul_zero c)
  smul_add c x y := QuotCarrier.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := QuotCarrier.ext (add_smul c₁ c₂ x.val)
  zero_smul x := QuotCarrier.ext (zero_smul K x.val)

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    Module (MvPolynomial (Fin s) K) (QuotCarrier G) where
  smul q x := ⟨embedPoly K s q • x.val⟩
  one_smul x := QuotCarrier.ext (by change embedPoly K s 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul q₁ q₂ x := QuotCarrier.ext (by
    change embedPoly K s (q₁ * q₂) • x.val = embedPoly K s q₁ • (embedPoly K s q₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero q := QuotCarrier.ext (smul_zero (embedPoly K s q))
  smul_add q x y := QuotCarrier.ext (smul_add (embedPoly K s q) x.val y.val)
  add_smul q₁ q₂ x := QuotCarrier.ext (by
    change embedPoly K s (q₁ + q₂) • x.val =
      embedPoly K s q₁ • x.val + embedPoly K s q₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := QuotCarrier.ext (by
    change embedPoly K s 0 • x.val = 0
    rw [map_zero, zero_smul])

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    IsScalarTower K (MvPolynomial (Fin s) K) (QuotCarrier G) where
  smul_assoc c q x := QuotCarrier.ext (by
    change embedPoly K s (c • q) • x.val = c • (embedPoly K s q • x.val)
    rw [map_smul, smul_assoc])

private def quotMap {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    G.M →ₗ[K] QuotCarrier G where
  toFun x := ⟨Submodule.Quotient.mk x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private instance {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    Module.Finite (MvPolynomial (Fin s) K) (QuotCarrier G) := by
  classical
  obtain ⟨S, hS⟩ := G.finiteP.fg_top
  refine ⟨⟨S.image (quotMap G), ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x⟩ _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hlast : ∀ y : G.M ⧸ LinearMap.range (mulLastLinP G),
      (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) • y = 0 := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨y, rfl⟩
  have hx : x ∈ Submodule.span (MvPolynomial (Fin (s + 1)) K) (S : Set G.M) := by
    rw [hS]; trivial
  clear ‹_ ∈ ⊤›
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  | zero => exact Submodule.zero_mem _
  | add y z _ _ ihy ihz =>
    exact Submodule.add_mem _ ihy ihz
  | smul p y _ ihy =>
    have hsm : quotMap G (p • y) = dropLastPoly K s p • quotMap G y := by
      apply QuotCarrier.ext
      change Submodule.Quotient.mk (p • y) =
        embedPoly K s (dropLastPoly K s p) • Submodule.Quotient.mk y
      rw [Submodule.Quotient.mk_smul]
      exact smul_sub_dropLast_eq_zero hlast p (Submodule.Quotient.mk y)
    change quotMap G (p • y) ∈ _
    rw [hsm]
    exact Submodule.smul_mem _ _ ihy

private def quotProj {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) (d : ℕ) :
    QuotCarrier G →ₗ[K] QuotCarrier G where
  toFun x := Quotient.lift (fun m ↦ quotMap G (G.proj d m)) (by
    intro m₁ m₂ h
    have hsub : m₁ - m₂ ∈ LinearMap.range (mulLastLinP G) :=
      (Submodule.Quotient.eq _).mp (Quotient.sound h)
    apply QuotCarrier.ext
    change Submodule.Quotient.mk (G.proj d m₁) = Submodule.Quotient.mk (G.proj d m₂)
    rw [Submodule.Quotient.eq]
    obtain ⟨z, hz⟩ := hsub
    change mulLastLinK G z = m₁ - m₂ at hz
    have hdiff : G.proj d (m₁ - m₂) = G.proj d m₁ - G.proj d m₂ := map_sub (G.proj d) m₁ m₂
    rw [← hz] at hdiff
    cases d with
    | zero =>
      rw [(proj_mulLast G z).1] at hdiff
      rw [← hdiff]
      exact Submodule.zero_mem _
    | succ d =>
      rw [(proj_mulLast G z).2 d] at hdiff
      exact ⟨G.proj d z, hdiff⟩) x.val
  map_add' x y := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply QuotCarrier.ext
    exact congrArg Submodule.Quotient.mk (map_add (G.proj d) x y)
  map_smul' c x := by
    obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply QuotCarrier.ext
    exact congrArg Submodule.Quotient.mk (map_smul (G.proj d) c x)

private lemma quotProj_quotMap {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (d : ℕ) (x : G.M) :
    quotProj G d (quotMap G x) = quotMap G (G.proj d x) :=
  rfl

private def quotMod {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    GradedFinMod K s where
  M := QuotCarrier G
  deg d := Submodule.map (quotMap G) (G.deg d)
  proj := quotProj G
  finiteDeg d := Module.Finite.map (G.deg d) (quotMap G)
  proj_mem d x := by
    obtain ⟨x₀⟩ := x
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x₀
    exact ⟨G.proj d x₀, G.proj_mem d x₀, rfl⟩
  proj_of_mem d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [quotProj_quotMap, G.proj_of_mem d hx]
  proj_of_ne := by
    rintro d d' _ hne ⟨x, hx, rfl⟩
    rw [quotProj_quotMap, G.proj_of_ne hne hx, map_zero]
  iSup_deg := by
    rw [eq_top_iff]
    rintro ⟨x⟩ _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨D, hD⟩ := gradedFinMod_exists_finset_span G x
    have hsum : quotMap G x = ∑ d ∈ Finset.range D, quotMap G (G.proj d x) := by
      conv_lhs => rw [hD, map_sum]
    change quotMap G x ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.mem_iSup_of_mem d ⟨G.proj d x, G.proj_mem d x, rfl⟩
  X_smul_mem i d := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (s + 1)) K) • x,
      G.X_smul_mem (Fin.castSucc i) d hx, ?_⟩
    apply QuotCarrier.ext
    change Submodule.Quotient.mk
        ((MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (s + 1)) K) • x) =
      embedPoly K s (MvPolynomial.X i) • Submodule.Quotient.mk x
    simp only [embedPoly, MvPolynomial.rename_X, Submodule.Quotient.mk_smul]

private def quotEndo {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) : GradedEndo (quotMod G) where
  toLinearMap :=
    { toFun := fun x ↦ Quotient.lift (fun m ↦ quotMap G (E.toLinearMap m)) (by
        intro m₁ m₂ h
        have hsub : m₁ - m₂ ∈ LinearMap.range (mulLastLinP G) :=
          (Submodule.Quotient.eq _).mp (Quotient.sound h)
        apply QuotCarrier.ext
        change Submodule.Quotient.mk (E.toLinearMap m₁) =
          Submodule.Quotient.mk (E.toLinearMap m₂)
        rw [Submodule.Quotient.eq]
        obtain ⟨z, hz⟩ := hsub
        have hdiff : E.toLinearMap m₁ - E.toLinearMap m₂ = E.toLinearMap (m₁ - m₂) :=
          (map_sub E.toLinearMap m₁ m₂).symm
        rw [← hz] at hdiff
        have hsm := E.smul_X (Fin.last s) z
        refine ⟨E.μ (Fin.last s) • E.toLinearMap z, ?_⟩
        change (MvPolynomial.X (Fin.last s) : MvPolynomial (Fin (s + 1)) K) •
            (E.μ (Fin.last s) • E.toLinearMap z) = E.toLinearMap m₁ - E.toLinearMap m₂
        rw [smul_comm, ← hsm, hdiff]
        rfl) x.val
      map_add' x y := by
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply QuotCarrier.ext
        exact congrArg Submodule.Quotient.mk (map_add E.toLinearMap x y)
      map_smul' c x := by
        obtain ⟨x⟩ := x
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        apply QuotCarrier.ext
        exact congrArg Submodule.Quotient.mk (map_smul E.toLinearMap c x) }
  map_deg d := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨E.toLinearMap x, E.map_deg d hx, rfl⟩
  μ i := E.μ (Fin.castSucc i)
  μ_ne_zero i := E.μ_ne_zero (Fin.castSucc i)
  smul_X i x := by
    obtain ⟨x₀⟩ := x
    obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective _ x₀
    apply QuotCarrier.ext
    change Submodule.Quotient.mk (E.toLinearMap (embedPoly K s (MvPolynomial.X i) • x₀)) =
      E.μ (Fin.castSucc i) • (embedPoly K s (MvPolynomial.X i) •
        Submodule.Quotient.mk (E.toLinearMap x₀))
    simp only [embedPoly, MvPolynomial.rename_X, E.smul_X]
    rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

private def quotDegZeroEquiv {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1)) :
    G.deg 0 ≃ₗ[K] (quotMod G).deg 0 := by
  let f : G.deg 0 →ₗ[K] (quotMod G).deg 0 :=
    { toFun := fun x ↦ ⟨quotMap G x.val, x.val, x.property, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    have h0 : quotMap G (x.val - y.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hmem : x.val - y.val ∈ LinearMap.range (mulLastLinP G) := by
      have h0' : Submodule.Quotient.mk (x.val - y.val) =
          (0 : G.M ⧸ LinearMap.range (mulLastLinP G)) := QuotCarrier.mk.inj h0
      rwa [Submodule.Quotient.mk_eq_zero] at h0'
    obtain ⟨z, hz⟩ := hmem
    have hproj : G.proj 0 (x.val - y.val) = 0 := by
      rw [← hz]
      exact (proj_mulLast G z).1
    rw [G.proj_of_mem 0 ((G.deg 0).sub_mem x.property y.property)] at hproj
    exact sub_eq_zero.mp hproj
  · rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

private def quotDegSuccEquiv {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (d : ℕ) :
    (G.deg (d + 1) ⧸ LinearMap.range (mulLastDeg G d)) ≃ₗ[K] (quotMod G).deg (d + 1) := by
  let f : G.deg (d + 1) →ₗ[K] (quotMod G).deg (d + 1) :=
    { toFun := fun x ↦ ⟨quotMap G x.val, x.val, x.property, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker f = LinearMap.range (mulLastDeg G d) := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, f]
    constructor
    · intro h0
      have hmem : x ∈ LinearMap.range (mulLastLinP G) := by
        have h0' : Submodule.Quotient.mk x =
            (0 : G.M ⧸ LinearMap.range (mulLastLinP G)) := QuotCarrier.mk.inj h0
        rwa [Submodule.Quotient.mk_eq_zero] at h0'
      obtain ⟨z, hz⟩ := hmem
      refine ⟨⟨G.proj d z, G.proj_mem d z⟩, ?_⟩
      change mulLastLinK G (G.proj d z) = x
      change mulLastLinK G z = x at hz
      rw [← (proj_mulLast G z).2 d, hz, G.proj_of_mem (d + 1) hx]
    · rintro ⟨⟨w, hw⟩, hwx⟩
      apply QuotCarrier.ext
      change Submodule.Quotient.mk x = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨w, hwx⟩
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, x, hx, rfl⟩ _
    exact ⟨⟨x, hx⟩, rfl⟩
  exact (Submodule.quotEquivOfEq (LinearMap.range (mulLastDeg G d)) (LinearMap.ker f)
    hker.symm).trans (f.quotKerEquivOfSurjective (LinearMap.range_eq_top.mp hsurj))

private lemma quotDegSuccEquiv_mk {K : Type u} [Field K] {s : ℕ} (G : GradedFinMod K (s + 1))
    (d : ℕ) (x : G.deg (d + 1)) :
    quotDegSuccEquiv G d (Submodule.Quotient.mk x) = ⟨quotMap G x.val, x.val, x.property, rfl⟩ := by
  simp [quotDegSuccEquiv, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

private def kerDegEndo {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) (d : ℕ) :
    LinearMap.ker (mulLastDeg G d) →ₗ[K] LinearMap.ker (mulLastDeg G d) where
  toFun x := ⟨E.restrictDeg d x.val, Subtype.ext (by
    have hx0 : mulLastLinK G x.val.val = 0 := congrArg Subtype.val x.property
    have hsm := E.smul_X (Fin.last s) x.val.val
    rw [← mulLastLinK_apply] at hsm
    change mulLastLinK G (E.toLinearMap x.val.val) = 0
    have h1 : E.toLinearMap (mulLastLinK G x.val.val) =
        E.μ (Fin.last s) • mulLastLinK G (E.toLinearMap x.val.val) := hsm
    rw [hx0, map_zero] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (E.μ_ne_zero (Fin.last s)))⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add E.toLinearMap _ _))
  map_smul' c _ := Subtype.ext (Subtype.ext (map_smul E.toLinearMap c _))

private def quotDegEndo {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) (d : ℕ) :
    (G.deg (d + 1) ⧸ LinearMap.range (mulLastDeg G d)) →ₗ[K]
      (G.deg (d + 1) ⧸ LinearMap.range (mulLastDeg G d)) :=
  Submodule.mapQ _ _ (E.restrictDeg (d + 1)) (by
    rintro x ⟨w, rfl⟩
    rw [Submodule.mem_comap]
    refine ⟨E.μ (Fin.last s) • (E.restrictDeg d) w, Subtype.ext ?_⟩
    have hsm := E.smul_X (Fin.last s) w.val
    change mulLastLinK G (E.μ (Fin.last s) • E.toLinearMap w.val) =
      E.toLinearMap (mulLastLinK G w.val)
    rw [map_smul]
    exact hsm.symm)

private lemma trace_kerEndo_eq {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) (d : ℕ) :
    LinearMap.trace K ((kerMod G).deg d) ((kerEndo E).restrictDeg d) =
      LinearMap.trace K (LinearMap.ker (mulLastDeg G d)) (kerDegEndo E d) := by
  let e : (kerMod G).deg d ≃ₗ[K] LinearMap.ker (mulLastDeg G d) := kerDegEquiv G d
  rw [← LinearMap.trace_conj' ((kerEndo E).restrictDeg d) e]
  rfl

private lemma trace_quotEndo_zero {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) :
    LinearMap.trace K ((quotMod G).deg 0) ((quotEndo E).restrictDeg 0) =
      LinearMap.trace K (G.deg 0) (E.restrictDeg 0) := by
  let e : G.deg 0 ≃ₗ[K] (quotMod G).deg 0 := quotDegZeroEquiv G
  rw [← LinearMap.trace_conj' (E.restrictDeg 0) e]
  congr 1
  ext x
  obtain ⟨⟨y, hy⟩, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
  rfl

private lemma trace_quotEndo_succ {K : Type u} [Field K] {s : ℕ} {G : GradedFinMod K (s + 1)}
    (E : GradedEndo G) (d : ℕ) :
    LinearMap.trace K ((quotMod G).deg (d + 1)) ((quotEndo E).restrictDeg (d + 1)) =
      LinearMap.trace K (G.deg (d + 1) ⧸ LinearMap.range (mulLastDeg G d)) (quotDegEndo E d) := by
  let e : (G.deg (d + 1) ⧸ LinearMap.range (mulLastDeg G d)) ≃ₗ[K] (quotMod G).deg (d + 1) :=
    quotDegSuccEquiv G d
  rw [← LinearMap.trace_conj' (quotDegEndo E d) e]
  congr 1
  ext x
  obtain ⟨q, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [quotDegEndo, Submodule.mapQ_apply]
  dsimp only [e]
  rw [quotDegSuccEquiv_mk, quotDegSuccEquiv_mk]
  rfl

/-- If $M$ is a finitely generated $\mathbb{N}$-graded $K[X_0, \dots, X_{s-1}]$-module with a
degree-preserving endomorphism $g$ scaling $X_i$ by $\mu_i \ne 0$, then multiplying its trace
series by $\prod_{i=0}^{s-1} (1 - \mu_i t)$ yields a series with eventually zero coefficients. -/
theorem poly_mul_traceSeries_of_gradedFinMod {K : Type u} [Field K] :
    ∀ (s : ℕ) (G : GradedFinMod.{u, v} K s) (E : GradedEndo G),
      IsPolySeries ((∏ i : Fin s, (1 - PowerSeries.C (E.μ i) * PowerSeries.X)) * E.traceSeries)
  | 0, G, E => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    obtain ⟨D, hD⟩ := gradedFinMod_zero_large_deg_eq_bot G
    refine ⟨D, fun d hd ↦ ?_⟩
    rw [GradedEndo.traceSeries, PowerSeries.coeff_mk]
    have hsub : Subsingleton (G.deg d) := by
      rw [hD d hd]
      infer_instance
    rw [Subsingleton.elim (E.restrictDeg d) 0, map_zero]
  | s + 1, G, E => by
    rw [Fin.prod_univ_castSucc, mul_assoc]
    let μLast := E.μ (Fin.last s)
    let gK := kerEndo E
    let gQ := quotEndo E
    have heq : (1 - PowerSeries.C μLast * PowerSeries.X) * E.traceSeries =
        gQ.traceSeries - PowerSeries.C μLast * PowerSeries.X * gK.traceSeries := by
      ext d
      rw [sub_mul, one_mul, map_sub, map_sub]
      cases d with
      | zero =>
        simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero,
          sub_zero, GradedEndo.traceSeries, PowerSeries.coeff_mk]
        exact (trace_quotEndo_zero E).symm
      | succ d =>
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        simp only [GradedEndo.traceSeries, PowerSeries.coeff_mk]
        have hcomm : E.restrictDeg (d + 1) ∘ₗ mulLastDeg G d =
            μLast • (mulLastDeg G d ∘ₗ E.restrictDeg d) := by
          ext ⟨x, hx⟩
          exact E.smul_X (Fin.last s) x
        have htr := trace_sub_mul_eq_of_comm (mulLastDeg G d) (E.restrictDeg d)
          (E.restrictDeg (d + 1)) μLast (E.μ_ne_zero (Fin.last s)) hcomm
          (kerDegEndo E d) (fun _ ↦ rfl) (quotDegEndo E d)
          (fun b ↦ Submodule.mapQ_apply _ _ (E.restrictDeg (d + 1)) b)
        rw [← trace_kerEndo_eq E d, ← trace_quotEndo_succ E d] at htr
        exact htr
    rw [heq, mul_sub]
    refine isPolySeries_sub ?_ ?_
    · exact poly_mul_traceSeries_of_gradedFinMod s (quotMod G) gQ
    · rw [← mul_assoc, mul_comm (∏ i : Fin s, _), mul_assoc]
      exact isPolySeries_C_mul_X_mul μLast (poly_mul_traceSeries_of_gradedFinMod s (kerMod G) gK)

end InductiveStep

end GradedFiniteDifference

end

end PaperLib.AlgebraicGeometry.TangentPositivity
