/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Constructible

import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.AlgebraicGeometry.Variety.Constructible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Sequences
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Euclidean and Zariski Closure of Constructible Sets over `ℂ`

This module establishes Mumford's local Euclidean density theorem for Zariski-open subsets of
irreducible Zariski-closed complex affine varieties and deduces the equality of Euclidean and
Zariski closures for Zariski-constructible subsets of `σ → ℂ` (`[Finite σ]`), proved under
standard Lean axioms.

## Main results

* `AlgebraicGeometry.subset_closure_inter_basicOpen_of_isIrreducible_affineZariski`,
  `AlgebraicGeometry.subset_closure_inter_of_isIrreducible_affineZariski`,
  `AlgebraicGeometry.closure_inter_eq_of_isIrreducible_affineZariski`: Mumford's theorem — for a
  Zariski-closed, Zariski-irreducible subset `V ⊆ σ → ℂ` (`Finite σ`) and a Zariski-open subset
  `U ⊆ σ → ℂ` meeting `V`, the Euclidean closure of `V ∩ U` equals `V`.
* `AlgebraicGeometry.closure_eq_zariskiClosure_of_isConstructible_complex`,
  `AlgebraicGeometry.isClosed_affineZariski_of_isConstructible_of_isClosed_complex`,
  `AlgebraicGeometry.isOpen_affineZariski_of_isConstructible_of_isOpen_complex`,
  `AlgebraicGeometry.dense_euclidean_of_dense_affineZariski_of_isConstructible_complex`,
  `AlgebraicGeometry.dense_euclidean_of_isOpen_affineZariski_complex`: the Euclidean closure of any
  Zariski-constructible subset `C ⊆ σ → ℂ` equals `MvPolynomial.zariskiClosure ℂ C`, with
  consequences for Euclidean-closed/open constructible sets and Euclidean density.
* `AlgebraicGeometry.closure_hyperbola_punctured_complex`,
  `AlgebraicGeometry.not_subset_closure_nodalCubic_punctured_real`,
  `AlgebraicGeometry.isConstructible_isClosed_not_isClosed_affineZariski_nodalCubic_real`:
  complex hyperbola witness and real sharpness via the nodal cubic over `ℝ`.

## References

* D. Mumford, *The Red Book of Varieties and Schemes*, Lecture Notes in Mathematics 1358,
  Springer, 1999.
* I. R. Shafarevich, *Basic Algebraic Geometry 2: Schemes and Complex Manifolds*, Springer, 1994.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1994.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977.
* Matthew M. Lin, Bing-Ze Lu, *Optimizing Mixed Quantum Channels via Projected Gradient
  Dynamics*, arXiv:2506.21830 (2025) (source licensed under CC BY 4.0).

## Tags

Zariski topology, Euclidean topology, constructible sets, Mumford's theorem
-/

public section

open Filter Polynomial Set TopologicalSpace Topology
open scoped Topology

namespace AlgebraicGeometry

/-! ### Euclidean closedness of complex Zariski zero loci -/

section EuclideanClosed

private lemma isClosed_euclidean_of_isClosed_affineZariski {σ : Type*} {Z : Set (σ → ℂ)}
    (hZ : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) Z) : IsClosed Z := by
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ
  exact MvPolynomial.isClosed_zeroLocus I

end EuclideanClosed

/-! ### Mumford's theorem: Euclidean density of Zariski-open subsets -/

section MumfordDensity

private lemma norm_le_of_monic_isRoot {f : Polynomial ℂ} (hf : f.Monic) {z : ℂ}
    (hz : f.IsRoot z) :
    ‖z‖ ≤ max 1 (∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) := by
  by_cases h1 : ‖z‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  have hz1 : 1 < ‖z‖ := lt_of_not_ge h1
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hne : f.natDegree ≠ 0 := by
    intro hd
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hd
    simp [hf1, Polynomial.IsRoot] at hz
  have hsplit : z ^ f.natDegree =
      - ∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i := by
    have hev : f.eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  have hpow_le : ‖z‖ ^ f.natDegree ≤
      (∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) * ‖z‖ ^ (f.natDegree - 1) := by
    calc ‖z‖ ^ f.natDegree
        = ‖z ^ f.natDegree‖ := (norm_pow z _).symm
      _ = ‖∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i‖ := by rw [hsplit, norm_neg]
      _ ≤ ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖ * ‖z‖ ^ (f.natDegree - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [norm_mul, norm_pow]
          have hi' : i ≤ f.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.1 hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1.le hi') (norm_nonneg _)
      _ = (∑ i ∈ Finset.range f.natDegree, ‖f.coeff i‖) * ‖z‖ ^ (f.natDegree - 1) := by
          rw [← Finset.sum_mul]
  have hpow_eq : ‖z‖ ^ f.natDegree = ‖z‖ * ‖z‖ ^ (f.natDegree - 1) := by
    have : f.natDegree = 1 + (f.natDegree - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  rw [hpow_eq] at hpow_le
  have hzpow_pos : 0 < ‖z‖ ^ (f.natDegree - 1) := pow_pos hz0 _
  exact (le_of_mul_le_mul_right hpow_le hzpow_pos).trans (le_max_right _ _)

private lemma pow_le_multiset_prod_norm (t₀ : ℂ) (m : Multiset ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hm : ∀ a ∈ m, ε ≤ ‖t₀ - a‖) : ε ^ m.card ≤ (m.map fun a ↦ ‖t₀ - a‖).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    refine mul_le_mul (hm a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)) (pow_nonneg hε _) (norm_nonneg _)

private lemma exists_root_dist_lt_of_monic {f : Polynomial ℂ} (hf : f.Monic) (_hd : 0 < f.natDegree)
    (t₀ : ℂ) {ε : ℝ} (hε : 0 < ε) (heval : ‖f.eval t₀‖ < ε ^ f.natDegree) :
    ∃ ζ : ℂ, f.IsRoot ζ ∧ ‖t₀ - ζ‖ < ε := by
  have hsp : Polynomial.Splits f := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := Polynomial.splits_iff_card_roots.1 hsp
  have hfac : f = (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simpa [hf.leadingCoeff] using hsp.eq_prod_roots
  have hprod_eval : f.eval t₀ = (f.roots.map fun a ↦ t₀ - a).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hnorm_prod : ‖f.eval t₀‖ = (f.roots.map fun a ↦ ‖t₀ - a‖).prod := by
    rw [hprod_eval]
    simp
  by_contra! hge
  have hpow_le : ε ^ f.natDegree ≤ (f.roots.map fun a ↦ ‖t₀ - a‖).prod := by
    rw [← hcard]
    exact pow_le_multiset_prod_norm t₀ f.roots hε.le fun a ha ↦
      hge a ((Polynomial.mem_roots hf.ne_zero).1 ha)
  exact heval.not_ge (hnorm_prod ▸ hpow_le)

private lemma minpoly_coeff_zero_ne_zero {R A : Type*} [CommRing R] [CommRing A]
    [IsDomain R] [IsDomain A] [Algebra R A] {a : A} (ha : a ≠ 0) (hint : IsIntegral R a) :
    (minpoly R a).coeff 0 ≠ 0 := by
  intro hc0
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 hc0
  have hzero : (Polynomial.aeval a) (Polynomial.X : Polynomial R) * (Polynomial.aeval a) q = 0 := by
    rw [← map_mul, ← hq, minpoly.aeval]
  rw [Polynomial.aeval_X] at hzero
  rcases mul_eq_zero.1 hzero with ha0 | hq0
  · exact ha ha0
  rcases (minpoly.irreducible hint).isUnit_or_isUnit hq with hX | hq_unit
  · exact Polynomial.not_isUnit_X hX
  let _ : Nontrivial A := ⟨⟨a, 0, ha⟩⟩
  exact (hq_unit.map (Polynomial.aeval a)).ne_zero hq0

private lemma exists_linear_separator_finset {m : ℕ} (T : Finset (Fin m → ℂ)) (x₀ : Fin m → ℂ)
    (hx₀ : ∀ x ∈ T, x ≠ x₀) :
    ∃ c : Fin m → ℂ, ∀ x ∈ T, ∑ i, c i * x i ≠ ∑ i, c i * x₀ i := by
  let D : MvPolynomial (Fin m) ℂ :=
    ∏ x ∈ T, ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (x i - x₀ i)
  have hD : D ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx
    have hne : ∃ i, x i ≠ x₀ i := Function.ne_iff.1 (hx₀ x hx)
    obtain ⟨i₀, hi₀⟩ := hne
    intro hsum
    have hcoeff := congrArg (fun p : MvPolynomial (Fin m) ℂ ↦ p.coeff (Finsupp.single i₀ 1)) hsum
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hsingle : ∀ i : Fin m,
        (MvPolynomial.X i * MvPolynomial.C (x i - x₀ i) : MvPolynomial (Fin m) ℂ).coeff
          (Finsupp.single i₀ 1) = if i = i₀ then x i₀ - x₀ i₀ else 0 := by
      intro i
      rw [mul_comm, MvPolynomial.coeff_C_mul]
      by_cases hi : i = i₀
      · subst hi; simp [MvPolynomial.coeff_X]
      · simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hi, Ne.symm hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hsingle i, Finset.sum_ite_eq'] at hcoeff
    simp only [Finset.mem_univ, ↓reduceIte] at hcoeff
    have hzero_coeff : ((0 : MvPolynomial (Fin m) ℂ).coeff (Finsupp.single i₀ 1)) = 0 := rfl
    rw [hzero_coeff] at hcoeff
    exact hi₀ (sub_eq_zero.1 hcoeff)
  have hex : ∃ c ∈ (Set.univ : Set (Fin m → ℂ)), MvPolynomial.eval c D ≠ 0 := by
    by_contra! hzero
    have hD0 : D = 0 :=
      MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior
        ⟨0, by rw [interior_univ]; exact Set.mem_univ 0⟩ (fun c _ ↦ hzero c (Set.mem_univ c))
    exact hD hD0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, fun x hx heq ↦ hc ?_⟩
  have hfac : MvPolynomial.eval c
      (∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (x i - x₀ i)) = 0 := by
    simp only [map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have hsub : (∑ i : Fin m, c i * (x i - x₀ i)) =
        (∑ i : Fin m, c i * x i) - ∑ i : Fin m, c i * x₀ i := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, heq, sub_self]
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero hx hfac

private lemma tendsto_of_dist_lt_inv_succ {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} {u₀ : α} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hdist : ∀ k, dist (u (φ k)) u₀ < ((φ k : ℝ) + 1)⁻¹) :
    Tendsto (u ∘ φ) atTop (𝓝 u₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk ↦ (hdist k).trans (lt_of_le_of_lt ?_ hN)⟩
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have hkn : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.2 (hk.trans (hφ.id_le k))
  linarith

private lemma algHom_comp_noether_eq_eval {s : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    [Algebra (MvPolynomial (Fin s) ℂ) A] (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] A)
    (hg : algebraMap (MvPolynomial (Fin s) ℂ) A = g.toRingHom)
    (φ : A →ₐ[ℂ] ℂ) {y : Fin s → ℂ} (hy : ∀ j, φ (g (MvPolynomial.X j)) = y j) :
    φ.toRingHom.comp (algebraMap (MvPolynomial (Fin s) ℂ) A) =
      (MvPolynomial.eval y : MvPolynomial (Fin s) ℂ →+* ℂ) := by
  rw [hg]
  apply RingHom.ext
  intro r
  change φ (g r) = MvPolynomial.eval y r
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, g.commutes a, φ.commutes a]
    simp [Algebra.algebraMap_self]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add]
  | mul_X r j hr =>
    rw [map_mul, map_mul, hr, hy j, map_mul, MvPolynomial.eval_X]

private lemma exists_lift_point_of_root {m s : ℕ} {V : Set (Fin m → ℂ)}
    {P : Ideal (MvPolynomial (Fin m) ℂ)} (hP_prime : P.IsPrime)
    (hVz : MvPolynomial.zeroLocus ℂ P = V)
    (g : MvPolynomial (Fin s) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ ⧸ P))
    (hg_inj : Function.Injective g) (hg_int : g.IsIntegral)
    (hex_ev : ∀ x ∈ V, ∃ φ : (MvPolynomial (Fin m) ℂ ⧸ P) →ₐ[ℂ] ℂ,
      ∀ p, φ (Ideal.Quotient.mk P p) = MvPolynomial.eval x p)
    (c : Fin m → ℂ) (h : MvPolynomial (Fin m) ℂ) {y : Fin s → ℂ} {t : ℂ}
    (hz_int :
      let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin m) ℂ ⧸ P) :=
        g.toRingHom.toAlgebra
      IsIntegral (MvPolynomial (Fin s) ℂ)
        (Ideal.Quotient.mk P (∑ i : Fin m, MvPolynomial.C (c i) * MvPolynomial.X i)))
    (ht_root :
      let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin m) ℂ ⧸ P) :=
        g.toRingHom.toAlgebra
      ((minpoly (MvPolynomial (Fin s) ℂ)
        (Ideal.Quotient.mk P (∑ i : Fin m, MvPolynomial.C (c i) * MvPolynomial.X i))).map
        (MvPolynomial.eval y : MvPolynomial (Fin s) ℂ →+* ℂ)).IsRoot t)
    (hy_b₀ :
      let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial (Fin m) ℂ ⧸ P) :=
        g.toRingHom.toAlgebra
      MvPolynomial.eval y
        ((minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P h)).coeff 0) ≠ 0) :
    ∃ x ∈ V, MvPolynomial.eval x h ≠ 0 ∧ (∑ i : Fin m, c i * x i = t) ∧
      ∃ φ : (MvPolynomial (Fin m) ℂ ⧸ P) →ₐ[ℂ] ℂ,
        (∀ p, φ (Ideal.Quotient.mk P p) = MvPolynomial.eval x p) ∧
        ∀ j, φ (g (MvPolynomial.X j)) = y j := by
  let R := MvPolynomial (Fin s) ℂ
  let A := MvPolynomial (Fin m) ℂ ⧸ P
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  have _ : Algebra.IsIntegral R A := ⟨fun x ↦ hg_int x⟩
  have hRA_faithful : FaithfulSMul R A :=
    (faithfulSMul_iff_algebraMap_injective R A).2 hg_inj
  have _ : Module.IsTorsionFree R A :=
    @FaithfulSMul.to_isTorsionFree R A _ _ _ hRA_faithful inferInstance inferInstance
  let z_poly : MvPolynomial (Fin m) ℂ := ∑ i : Fin m, MvPolynomial.C (c i) * MvPolynomial.X i
  let z : A := Ideal.Quotient.mk P z_poly
  let q_z : Polynomial R := minpoly R z
  let hbar : A := Ideal.Quotient.mk P h
  have hψ₀_qz : Polynomial.eval₂ (MvPolynomial.eval y : R →+* ℂ) t q_z = 0 := by
    rw [← Polynomial.eval_map]
    exact ht_root
  let ψ_adj : AdjoinRoot q_z →+* ℂ := AdjoinRoot.lift (MvPolynomial.eval y : R →+* ℂ) t hψ₀_qz
  let e_adj : AdjoinRoot q_z ≃ₐ[R] Algebra.adjoin R ({z} : Set A) := minpoly.equivAdjoin hz_int
  let ψ₁ : Algebra.adjoin R ({z} : Set A) →+* ℂ := ψ_adj.comp e_adj.symm.toRingEquiv.toRingHom
  have hψ₁_surj : Function.Surjective ψ₁ := by
    intro w
    refine ⟨e_adj (AdjoinRoot.of q_z (MvPolynomial.C w)), ?_⟩
    change ψ_adj (e_adj.symm (e_adj (AdjoinRoot.of q_z (MvPolynomial.C w)))) = w
    rw [e_adj.symm_apply_apply, AdjoinRoot.lift_of]
    exact MvPolynomial.eval_C w
  let m₁ : Ideal (Algebra.adjoin R ({z} : Set A)) := RingHom.ker ψ₁
  have hm₁_max : m₁.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ₁ hψ₁_surj
  have h_int_tower : Algebra.IsIntegral (Algebra.adjoin R ({z} : Set A)) A :=
    Algebra.IsIntegral.tower_top R
  have h_ker_sub : RingHom.ker (algebraMap (Algebra.adjoin R ({z} : Set A)) A) ≤ m₁ := by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]
    exact bot_le
  obtain ⟨M, hM_max, hM_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m₁ h_ker_sub
  let I_pt : Ideal (MvPolynomial (Fin m) ℂ) := M.comap (Ideal.Quotient.mk P)
  have hI_max : I_pt.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have hP_le_I : P ≤ I_pt := fun p hp ↦ by
    change Ideal.Quotient.mk P p ∈ M
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hp]
    exact M.zero_mem
  obtain ⟨x, hxI⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hI_max
  have hxV : x ∈ V := by
    rw [← hVz]
    intro p hp
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).1 (hxI ▸ hP_le_I hp)
  obtain ⟨φ, hφ⟩ := hex_ev x hxV
  have hker_φ : RingHom.ker φ.toRingHom = M := by
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hφ p]
    change MvPolynomial.eval x p = 0 ↔ p ∈ I_pt
    rw [hxI, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  have h_res_eq : ∀ u : Algebra.adjoin R ({z} : Set A), φ u.val = ψ₁ u := by
    intro u
    let w : ℂ := ψ₁ u
    let wc : Algebra.adjoin R ({z} : Set A) := ⟨g (MvPolynomial.C w),
      Subalgebra.algebraMap_mem _ (MvPolynomial.C w)⟩
    have hwc_val : (wc : A) = algebraMap ℂ A w := by
      change g (MvPolynomial.C w) = algebraMap ℂ A w
      rw [← MvPolynomial.algebraMap_eq]
      exact g.commutes w
    have hwc_map : ψ₁ wc = w := by
      have hwc_eq : wc = e_adj (AdjoinRoot.of q_z (MvPolynomial.C w)) := by
        apply Subtype.ext
        change g (MvPolynomial.C w) =
          (AdjoinRoot.Minpoly.toAdjoin R z (AdjoinRoot.of q_z (MvPolynomial.C w)) : A)
        rw [AdjoinRoot.Minpoly.toAdjoin, AdjoinRoot.liftAlgHom_of]
        rfl
      change ψ_adj (e_adj.symm wc) = w
      rw [hwc_eq, e_adj.symm_apply_apply, AdjoinRoot.lift_of]
      exact MvPolynomial.eval_C w
    have hu_sub : u - wc ∈ m₁ :=
      RingHom.mem_ker.2 (by rw [RingHom.map_sub ψ₁ u wc, hwc_map, sub_self])
    have huM : (u : A) - algebraMap ℂ A w ∈ M := by
      rw [← hM_over] at hu_sub
      simpa [hwc_val] using hu_sub
    rw [← hker_φ, RingHom.mem_ker] at huM
    have huM' : φ.toRingHom ((u : A) - algebraMap ℂ A w) = 0 := huM
    rw [RingHom.map_sub, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φ.commutes w,
      sub_eq_zero] at huM'
    exact huM'
  have hφ_g (r : R) : φ (g r) = MvPolynomial.eval y r := by
    let rc : Algebra.adjoin R ({z} : Set A) := ⟨g r, Subalgebra.algebraMap_mem _ r⟩
    have hr := h_res_eq rc
    have hrc_eq : rc = e_adj (AdjoinRoot.of q_z r) := by
      apply Subtype.ext
      change g r = (AdjoinRoot.Minpoly.toAdjoin R z (AdjoinRoot.of q_z r) : A)
      rw [AdjoinRoot.Minpoly.toAdjoin, AdjoinRoot.liftAlgHom_of]
      rfl
    change φ (g r) = ψ₁ rc at hr
    rw [hr, hrc_eq]
    change ψ_adj (e_adj.symm (e_adj (AdjoinRoot.of q_z r))) = MvPolynomial.eval y r
    rw [e_adj.symm_apply_apply, AdjoinRoot.lift_of]
  have hL_eq : ∑ i : Fin m, c i * x i = t := by
    have hz_mem : z ∈ Algebra.adjoin R ({z} : Set A) := Algebra.subset_adjoin rfl
    have hrz := h_res_eq ⟨z, hz_mem⟩
    have h1 : φ z = ∑ i : Fin m, c i * x i := by simp [z, z_poly, hφ]
    have h2 : ψ₁ ⟨z, hz_mem⟩ = t := by
      have heq : e_adj (AdjoinRoot.root q_z) = ⟨z, hz_mem⟩ := by
        apply Subtype.ext
        change (AdjoinRoot.Minpoly.toAdjoin R z (AdjoinRoot.root q_z) : A) = z
        rw [AdjoinRoot.Minpoly.toAdjoin, AdjoinRoot.liftAlgHom_root]
      have heq' : e_adj.symm ⟨z, hz_mem⟩ = AdjoinRoot.root q_z := e_adj.symm_apply_eq.2 heq.symm
      change ψ_adj (e_adj.symm ⟨z, hz_mem⟩) = t
      rw [heq']
      simp [ψ_adj]
    exact h1.symm.trans (hrz.trans h2)
  have hhx_ne : MvPolynomial.eval x h ≠ 0 := by
    intro h0
    have hcomp := algHom_comp_noether_eq_eval g rfl φ fun j ↦ by
      simpa using hφ_g (MvPolynomial.X j)
    have hqh0 := congrArg φ.toRingHom (minpoly.aeval R hbar)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp] at hqh0
    have hφh : φ.toRingHom hbar = 0 := by simpa [hbar, hφ h] using h0
    rw [hφh, ← Polynomial.eval_map, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map] at hqh0
    exact hy_b₀ hqh0
  exact ⟨x, hxV, hhx_ne, hL_eq, φ, hφ, fun j ↦ by simpa using hφ_g (MvPolynomial.X j)⟩

private lemma subset_closure_inter_basicOpen_fin {m : ℕ} {V : Set (Fin m → ℂ)}
    (hVc : @IsClosed (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) V)
    (hVi : @IsIrreducible (Fin m → ℂ) (affineZariskiTopology ℂ (Fin m)) V)
    (h : MvPolynomial (Fin m) ℂ)
    (hne : (V ∩ {x : Fin m → ℂ | MvPolynomial.eval x h ≠ 0}).Nonempty) :
    V ⊆ closure (V ∩ {x : Fin m → ℂ | MvPolynomial.eval x h ≠ 0}) := by
  classical
  intro x₀ hx₀
  by_cases hh0 : MvPolynomial.eval x₀ h ≠ 0
  · exact subset_closure ⟨hx₀, hh0⟩
  -- Step 1: Set up the coordinate ring `A = ℂ[X₀,…,X_{m-1}] / P` and Noether normalization `R → A`.
  set P : Ideal (MvPolynomial (Fin m) ℂ) := MvPolynomial.vanishingIdeal ℂ V
  have hP_prime : P.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hVi
  have hVz : MvPolynomial.zeroLocus ℂ P = V := by
    have hzc : MvPolynomial.zariskiClosure ℂ V = V :=
      isClosed_affineZariski_iff_zariskiClosure.1 hVc
    rwa [MvPolynomial.zariskiClosure_apply] at hzc
  let A := MvPolynomial (Fin m) ℂ ⧸ P
  have _ : IsDomain A := Ideal.Quotient.isDomain P
  obtain ⟨s, _, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_quotient P hP_prime.ne_top
  let R := MvPolynomial (Fin s) ℂ
  let _ : Algebra R A := g.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral R A := ⟨fun x ↦ hg_int x⟩
  have hex_ev (x : Fin m → ℂ) (hxV : x ∈ V) :
      ∃ φ : A →ₐ[ℂ] ℂ, ∀ p, φ (Ideal.Quotient.mk P p) = MvPolynomial.eval x p := by
    have hPx : ∀ p ∈ P, MvPolynomial.aeval (R := ℂ) x p = 0 :=
      fun p hp ↦ (MvPolynomial.mem_vanishingIdeal_iff.1 hp) x hxV
    refine ⟨Ideal.Quotient.liftₐ P (MvPolynomial.aeval x) hPx, fun p ↦ ?_⟩
    change MvPolynomial.aeval (R := ℂ) x p = MvPolynomial.eval x p
    rfl
  obtain ⟨φ₀, hφ₀⟩ := hex_ev x₀ hx₀
  let y₀ : Fin s → ℂ := fun j ↦ φ₀ (g (MvPolynomial.X j))
  -- Step 2: Bound the fiber over `y₀` via minimal polynomials of coordinate generators and choose a
  -- linear form `L` separating `x₀` from all other points in the fiber.
  let xbar : Fin m → A := fun i ↦ Ideal.Quotient.mk P (MvPolynomial.X i)
  let p_min : Fin m → Polynomial R := fun i ↦ minpoly R (xbar i)
  have hp_min_monic (i : Fin m) : (p_min i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have h_eval_p_min (x : Fin m → ℂ) (hxV : x ∈ V) (y : Fin s → ℂ)
      (hy : ∀ j, ∃ φ : A →ₐ[ℂ] ℂ, (∀ p, φ (Ideal.Quotient.mk P p) = MvPolynomial.eval x p) ∧
        φ (g (MvPolynomial.X j)) = y j) (i : Fin m) :
      ((p_min i).map (MvPolynomial.eval y : R →+* ℂ)).IsRoot (x i) := by
    obtain ⟨φ, hφ⟩ := hex_ev x hxV
    have hy' : ∀ j, φ (g (MvPolynomial.X j)) = y j := fun j ↦ by
      obtain ⟨φj, hφj, hφjy⟩ := hy j
      have hφ_eq : φ = φj := by
        ext q
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [hφ, hφj]
      rwa [hφ_eq]
    have hcomp := algHom_comp_noether_eq_eval g rfl φ hy'
    have h1 := congrArg φ.toRingHom (minpoly.aeval R (xbar i))
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp] at h1
    have hxi : φ.toRingHom (xbar i) = x i := by simpa [xbar] using hφ (MvPolynomial.X i)
    rwa [hxi, ← Polynomial.eval_map] at h1
  let fiberFinset : Finset (Fin m → ℂ) :=
    Fintype.piFinset fun i : Fin m ↦
      ((p_min i).map (MvPolynomial.eval y₀ : R →+* ℂ)).roots.toFinset
  let T : Finset (Fin m → ℂ) := fiberFinset.filter (· ≠ x₀)
  obtain ⟨c, hc⟩ := exists_linear_separator_finset T x₀ fun x hx ↦ (Finset.mem_filter.1 hx).2
  let z_poly : MvPolynomial (Fin m) ℂ := ∑ i : Fin m, MvPolynomial.C (c i) * MvPolynomial.X i
  let z : A := Ideal.Quotient.mk P z_poly
  have hz_int : IsIntegral R z := Algebra.IsIntegral.isIntegral z
  let q_z : Polynomial R := minpoly R z
  have hqz_monic : q_z.Monic := minpoly.monic hz_int
  have hqz_pos : 0 < q_z.natDegree := minpoly.natDegree_pos hz_int
  let t₀ : ℂ := ∑ i : Fin m, c i * x₀ i
  have ht₀_root : (q_z.map (MvPolynomial.eval y₀ : R →+* ℂ)).IsRoot t₀ := by
    have ht₀_eq : φ₀ z = t₀ := by simp [z, z_poly, hφ₀, t₀]
    have hcomp := algHom_comp_noether_eq_eval g rfl φ₀ fun _ ↦ rfl
    have h1 := congrArg φ₀.toRingHom (minpoly.aeval R z)
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ht₀_eq, ← Polynomial.eval_map] at h1
    exact h1
  -- Step 3: Use the constant term `b₀` of `minpoly R hbar` to avoid the locus `h = 0` and build
  -- approximations `(y_seq ℓ, t_seq ℓ)` converging to `(y₀, t₀)`.
  obtain ⟨v, hvV, hvh⟩ := hne
  let hbar : A := Ideal.Quotient.mk P h
  have hbar_ne : hbar ≠ 0 := by
    intro h0
    exact hvh ((MvPolynomial.mem_vanishingIdeal_iff.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)) v hvV)
  let b₀ : R := (minpoly R hbar).coeff 0
  have hb₀_ne : b₀ ≠ 0 := minpoly_coeff_zero_ne_zero hbar_ne (Algebra.IsIntegral.isIntegral hbar)
  have h_cont_qz : Continuous (fun y : Fin s → ℂ ↦
      (q_z.map (MvPolynomial.eval y : R →+* ℂ)).eval t₀) := by
    have heq : (fun y : Fin s → ℂ ↦ (q_z.map (MvPolynomial.eval y : R →+* ℂ)).eval t₀) =
        fun y ↦ ∑ d ∈ Finset.range (q_z.natDegree + 1),
          MvPolynomial.eval y (q_z.coeff d) * t₀ ^ d := by
      ext y
      rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
      exact Finset.sum_congr rfl fun d _ ↦ by simp
    rw [heq]
    exact continuous_finsetSum _ fun d _ ↦
      (continuous_aeval (k := ℂ) (K := ℂ) _).mul continuous_const
  have hex_seq (ℓ : ℕ) : ∃ y : Fin s → ℂ, (∀ j, dist (y j) (y₀ j) < ((ℓ + 1 : ℝ))⁻¹) ∧
      MvPolynomial.eval y b₀ ≠ 0 ∧
      ‖(q_z.map (MvPolynomial.eval y : R →+* ℂ)).eval t₀‖ < (((ℓ + 1 : ℝ))⁻¹) ^ q_z.natDegree := by
    let ε : ℝ := ((ℓ + 1 : ℝ))⁻¹
    have hε_pos : 0 < ε := inv_pos.2 (by positivity)
    let W : Set (Fin s → ℂ) := {y : Fin s → ℂ | (∀ j, dist (y j) (y₀ j) < ε) ∧
      ‖(q_z.map (MvPolynomial.eval y : R →+* ℂ)).eval t₀‖ < ε ^ q_z.natDegree}
    have hW_open : IsOpen W := by
      have hW_eq : W = (⋂ j ∈ (Finset.univ : Finset (Fin s)), {y | dist (y j) (y₀ j) < ε}) ∩
          {y | ‖(q_z.map (MvPolynomial.eval y : R →+* ℂ)).eval t₀‖ < ε ^ q_z.natDegree} := by
        ext y; simp [W]
      rw [hW_eq]
      refine IsOpen.inter (isOpen_biInter_finset fun j _ ↦ ?_) ?_
      · exact isOpen_lt (continuous_apply j |>.dist continuous_const) continuous_const
      · exact isOpen_lt h_cont_qz.norm continuous_const
    have hy₀_mem : y₀ ∈ W := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · simpa [dist_self] using hε_pos
      · rw [Polynomial.IsRoot.eq_zero ht₀_root, norm_zero]
        exact pow_pos hε_pos _
    have hW_int : (interior W).Nonempty := ⟨y₀, by rw [hW_open.interior_eq]; exact hy₀_mem⟩
    have hex_y : ∃ y ∈ W, MvPolynomial.eval y b₀ ≠ 0 := by
      by_contra! hzero
      exact hb₀_ne (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hW_int hzero)
    obtain ⟨y, hyW, hyb⟩ := hex_y
    exact ⟨y, hyW.1, hyb, hyW.2⟩
  choose y_seq hy_dist hy_b₀ hy_qz using hex_seq
  have hex_root (ℓ : ℕ) : ∃ t : ℂ,
      (q_z.map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)).IsRoot t ∧
      ‖t₀ - t‖ < ((ℓ + 1 : ℝ))⁻¹ := by
    have hmonic : (q_z.map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)).Monic :=
      hqz_monic.map _
    have hdeg : (q_z.map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)).natDegree = q_z.natDegree :=
      hqz_monic.natDegree_map _
    have hd_pos : 0 < (q_z.map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)).natDegree := by
      rw [hdeg]; exact hqz_pos
    refine exists_root_dist_lt_of_monic hmonic hd_pos t₀ (inv_pos.2 (by positivity)) ?_
    rw [hdeg]
    exact hy_qz ℓ
  choose t_seq ht_root ht_dist using hex_root
  -- Step 4: Lift each `(y_seq ℓ, t_seq ℓ)` to a point `x_seq ℓ ∈ V ∩ D(h)` with
  -- `L(x_seq ℓ) = t_seq ℓ`.
  have hex_lift (ℓ : ℕ) :=
    exists_lift_point_of_root hP_prime hVz g hg_inj hg_int hex_ev c h hz_int (ht_root ℓ) (hy_b₀ ℓ)
  choose x_seq hx_V hx_h hx_L φ_seq hφ_seq hφ_y using hex_lift
  -- Step 5: Bound `(x_seq ℓ)` via Cauchy's root bound on `p_min i` and extract a convergent subseq.
  have h_bound : ∃ R_bd : ℝ, ∀ (ℓ : ℕ) (i : Fin m), ‖x_seq ℓ i‖ ≤ R_bd := by
    let K_y : Set (Fin s → ℂ) := Set.pi Set.univ fun j ↦ Metric.closedBall (y₀ j) 1
    have hK_y : IsCompact K_y := isCompact_univ_pi fun j ↦ isCompact_closedBall _ _
    have hy_in (ℓ : ℕ) : y_seq ℓ ∈ K_y := fun j _ ↦ by
      rw [Metric.mem_closedBall]
      exact (hy_dist ℓ j).le.trans (inv_le_one_of_one_le₀ (by linarith))
    have h_bdd_i (i : Fin m) : ∃ R_i : ℝ, ∀ ℓ, ‖x_seq ℓ i‖ ≤ R_i := by
      let f_bd : (Fin s → ℂ) → ℝ := fun y ↦
        max 1 (∑ d ∈ Finset.range (p_min i).natDegree, ‖MvPolynomial.eval y ((p_min i).coeff d)‖)
      have hf_cont : Continuous f_bd :=
        continuous_const.max (continuous_finsetSum _ fun d _ ↦
          (continuous_aeval (k := ℂ) (K := ℂ) _).norm)
      have hK_ne : K_y.Nonempty := ⟨y₀, fun j _ ↦ Metric.mem_closedBall_self zero_le_one⟩
      obtain ⟨y_max, _, hy_max⟩ := hK_y.exists_isMaxOn hK_ne hf_cont.continuousOn
      refine ⟨f_bd y_max, fun ℓ ↦ ?_⟩
      have hroot := h_eval_p_min (x_seq ℓ) (hx_V ℓ) (y_seq ℓ)
        (fun j ↦ ⟨φ_seq ℓ, hφ_seq ℓ, hφ_y ℓ j⟩) i
      have hmonic := (hp_min_monic i).map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)
      have hdeg := (hp_min_monic i).natDegree_map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)
      have hle1 := norm_le_of_monic_isRoot hmonic hroot
      rw [hdeg] at hle1
      have hle2 : max 1 (∑ d ∈ Finset.range (p_min i).natDegree,
          ‖((p_min i).map (MvPolynomial.eval (y_seq ℓ) : R →+* ℂ)).coeff d‖) =
          f_bd (y_seq ℓ) := by
        simp [f_bd]
      exact hle1.trans (hle2 ▸ hy_max (hy_in ℓ))
    choose R_i hR_i using h_bdd_i
    refine ⟨if h : Nonempty (Fin m) then Finset.univ.sup' Finset.univ_nonempty R_i else 0,
      fun ℓ i ↦ ?_⟩
    have hm_ne : Nonempty (Fin m) := ⟨i⟩
    split_ifs
    exact (hR_i i ℓ).trans (Finset.le_sup' R_i (Finset.mem_univ i))
  have hx_tendsto : ∃ x_inf : Fin m → ℂ, ∃ φ_sub : ℕ → ℕ,
      StrictMono φ_sub ∧ Tendsto (x_seq ∘ φ_sub) atTop (𝓝 x_inf) := by
    by_cases hm0 : IsEmpty (Fin m)
    · refine ⟨fun i ↦ (hm0.false i).elim, id, strictMono_id, ?_⟩
      exact tendsto_const_nhds.congr fun ℓ ↦ Subsingleton.elim _ _
    obtain ⟨R_bd, hR_bd⟩ := h_bound
    let K_x : Set (Fin m → ℂ) := Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) R_bd
    have hK_x : IsCompact K_x := isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
    have hx_in (ℓ : ℕ) : x_seq ℓ ∈ K_x := fun i _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR_bd ℓ i
    obtain ⟨x_inf, _, φ_sub, hφ_mono, hφ_lim⟩ := hK_x.tendsto_subseq hx_in
    exact ⟨x_inf, φ_sub, hφ_mono, hφ_lim⟩
  -- Step 6: Show the limit `x_inf` lies in the fiber over `y₀` with `L(x_inf) = t₀`, so
  -- `x_inf = x₀`.
  obtain ⟨x_inf, φ_sub, hφ_mono, hφ_lim⟩ := hx_tendsto
  have hx_inf_V : x_inf ∈ V :=
    (isClosed_euclidean_of_isClosed_affineZariski hVc).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ hx_V (φ_sub k))
  have hy_lim : Tendsto (y_seq ∘ φ_sub) atTop (𝓝 y₀) :=
    tendsto_pi_nhds.2 fun j ↦
      tendsto_of_dist_lt_inv_succ (u := fun k ↦ y_seq k j) hφ_mono fun k ↦ hy_dist (φ_sub k) j
  have ht_lim : Tendsto (t_seq ∘ φ_sub) atTop (𝓝 t₀) :=
    tendsto_of_dist_lt_inv_succ hφ_mono fun k ↦ by
      rw [dist_comm, Complex.dist_eq]
      exact ht_dist (φ_sub k)
  have hx_inf_y₀ : ∀ j, ∃ φ : A →ₐ[ℂ] ℂ,
      (∀ p, φ (Ideal.Quotient.mk P p) = MvPolynomial.eval x_inf p) ∧
      φ (g (MvPolynomial.X j)) = y₀ j := by
    intro j
    obtain ⟨φ, hφ⟩ := hex_ev x_inf hx_inf_V
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨q_j, hq_j⟩ := Ideal.Quotient.mk_surjective (g (MvPolynomial.X j))
    have heval_k (k : ℕ) : MvPolynomial.eval (x_seq (φ_sub k)) q_j = y_seq (φ_sub k) j := by
      have := hφ_seq (φ_sub k) q_j
      rw [hq_j, hφ_y (φ_sub k) j] at this
      exact this.symm
    have heval_inf : Tendsto (fun k ↦ MvPolynomial.eval (x_seq (φ_sub k)) q_j) atTop
        (𝓝 (MvPolynomial.eval x_inf q_j)) :=
      (continuous_aeval (k := ℂ) (K := ℂ) q_j).continuousAt.tendsto.comp hφ_lim
    have heval_y : Tendsto (fun k ↦ MvPolynomial.eval (x_seq (φ_sub k)) q_j) atTop (𝓝 (y₀ j)) :=
      (tendsto_pi_nhds.1 hy_lim j).congr fun k ↦ (heval_k k).symm
    have heq : MvPolynomial.eval x_inf q_j = y₀ j := tendsto_nhds_unique heval_inf heval_y
    rw [← hq_j, hφ q_j]
    exact heq
  have hx_inf_mem_fiber : x_inf ∈ fiberFinset := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((hp_min_monic i).map _).ne_zero]
    exact h_eval_p_min x_inf hx_inf_V y₀ hx_inf_y₀ i
  have hx_inf_L : ∑ i : Fin m, c i * x_inf i = t₀ := by
    have h1 : Tendsto (fun k ↦ ∑ i : Fin m, c i * x_seq (φ_sub k) i) atTop
        (𝓝 (∑ i : Fin m, c i * x_inf i)) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_const_nhds.mul ((tendsto_pi_nhds.1 hφ_lim) i)
    have h2 : Tendsto (fun k ↦ ∑ i : Fin m, c i * x_seq (φ_sub k) i) atTop (𝓝 t₀) :=
      ht_lim.congr fun k ↦ (hx_L (φ_sub k)).symm
    exact tendsto_nhds_unique h1 h2
  have hx_inf_eq : x_inf = x₀ := by
    by_contra hne_x
    exact hc x_inf (Finset.mem_filter.2 ⟨hx_inf_mem_fiber, hne_x⟩) hx_inf_L
  rw [hx_inf_eq] at hφ_lim
  exact mem_closure_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ ⟨hx_V _, hx_h _⟩)

/-- **Mumford's theorem (principal open case)**: if `σ` is finite, `V ⊆ σ → ℂ` is Zariski-closed
and Zariski-irreducible, and `h : MvPolynomial σ ℂ` does not vanish identically on `V`, then `V`
lies in the Euclidean closure of `V ∩ {x | MvPolynomial.eval x h ≠ 0}`. -/
theorem subset_closure_inter_basicOpen_of_isIrreducible_affineZariski {σ : Type*} [Finite σ]
    {V : Set (σ → ℂ)}
    (hVc : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) V)
    (hVi : @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) V)
    (h : MvPolynomial σ ℂ) (hne : (V ∩ {x : σ → ℂ | MvPolynomial.eval x h ≠ 0}).Nonempty) :
    V ⊆ closure (V ∩ {x : σ → ℂ | MvPolynomial.eval x h ≠ 0}) := by
  classical
  have _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let Φ : (Fin (Fintype.card σ) → ℂ) ≃ₜ (σ → ℂ) :=
    { toFun := fun x a ↦ x (e a)
      invFun := fun y i ↦ y (e.symm i)
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun a ↦ by simp
      continuous_toFun := continuous_pi fun a ↦ continuous_apply (e a)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (e.symm i) }
  let V' : Set (Fin (Fintype.card σ) → ℂ) := Φ ⁻¹' V
  let h' : MvPolynomial (Fin (Fintype.card σ)) ℂ := MvPolynomial.rename e h
  have hΦ_eval (x : Fin (Fintype.card σ) → ℂ) :
      MvPolynomial.eval x h' = MvPolynomial.eval (Φ x) h := by
    simpa [h', Φ, Function.comp_def] using MvPolynomial.eval_rename e x h
  have hcont1 : @Continuous (Fin (Fintype.card σ) → ℂ) (σ → ℂ)
      (affineZariskiTopology ℂ (Fin (Fintype.card σ))) (affineZariskiTopology ℂ σ) Φ :=
    continuous_precomp_affineZariski (K := ℂ) e
  have hcont2 : @Continuous (σ → ℂ) (Fin (Fintype.card σ) → ℂ)
      (affineZariskiTopology ℂ σ) (affineZariskiTopology ℂ (Fin (Fintype.card σ))) Φ.symm :=
    continuous_precomp_affineZariski (K := ℂ) e.symm
  have hV'c : @IsClosed (Fin (Fintype.card σ) → ℂ)
      (affineZariskiTopology ℂ (Fin (Fintype.card σ))) V' :=
    @IsClosed.preimage _ _ (affineZariskiTopology ℂ (Fin (Fintype.card σ)))
      (affineZariskiTopology ℂ σ) Φ hcont1 V hVc
  have hV'i : @IsIrreducible (Fin (Fintype.card σ) → ℂ)
      (affineZariskiTopology ℂ (Fin (Fintype.card σ))) V' := by
    have hV'eq : V' = Φ.symm '' V := by
      ext x
      simp [V', Φ.symm_apply_eq]
    rw [hV'eq]
    exact @IsIrreducible.image (σ → ℂ) (Fin (Fintype.card σ) → ℂ)
      (affineZariskiTopology ℂ σ) (affineZariskiTopology ℂ (Fin (Fintype.card σ)))
      V hVi Φ.symm (@Continuous.continuousOn _ _ (affineZariskiTopology ℂ σ)
        (affineZariskiTopology ℂ (Fin (Fintype.card σ))) _ _ hcont2)
  have hne' : (V' ∩ {x : Fin (Fintype.card σ) → ℂ | MvPolynomial.eval x h' ≠ 0}).Nonempty := by
    obtain ⟨v, hvV, hvh⟩ := hne
    refine ⟨Φ.symm v, ?_, ?_⟩
    · simpa [V'] using hvV
    · rw [Set.mem_ofPred_eq, hΦ_eval, Φ.apply_symm_apply]
      exact hvh
  have hsub' := subset_closure_inter_basicOpen_fin hV'c hV'i h' hne'
  intro x₀ hx₀
  have hx₀' : Φ.symm x₀ ∈ V' := by simpa [V'] using hx₀
  have hcl' : Φ.symm x₀ ∈ closure (V' ∩ {x | MvPolynomial.eval x h' ≠ 0}) := hsub' hx₀'
  have him : Φ (Φ.symm x₀) ∈ Φ '' closure (V' ∩ {x | MvPolynomial.eval x h' ≠ 0}) :=
    Set.mem_image_of_mem Φ hcl'
  rw [Φ.apply_symm_apply, Φ.image_closure] at him
  have him_eq : Φ '' (V' ∩ {x | MvPolynomial.eval x h' ≠ 0}) =
      V ∩ {x | MvPolynomial.eval x h ≠ 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxV, hxh⟩, rfl⟩
      refine ⟨hxV, ?_⟩
      change MvPolynomial.eval (Φ x) h ≠ 0
      rw [← hΦ_eval x]
      exact hxh
    · rintro ⟨hyV, hyh⟩
      refine ⟨Φ.symm y, ⟨by simpa [V'] using hyV, ?_⟩, Φ.apply_symm_apply y⟩
      rw [Set.mem_ofPred_eq, hΦ_eval, Φ.apply_symm_apply]
      exact hyh
  rwa [him_eq] at him

/-- **Mumford's theorem**: if `σ` is finite, `V ⊆ σ → ℂ` is Zariski-closed and
Zariski-irreducible, and `U ⊆ σ → ℂ` is Zariski-open with `V ∩ U` nonempty, then `V` is contained
in the Euclidean closure of `V ∩ U`. -/
theorem subset_closure_inter_of_isIrreducible_affineZariski {σ : Type*} [Finite σ]
    {V U : Set (σ → ℂ)}
    (hVc : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) V)
    (hVi : @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) V)
    (hUo : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U)
    (hne : (V ∩ U).Nonempty) : V ⊆ closure (V ∩ U) := by
  obtain ⟨v, hvV, hvU⟩ := hne
  obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.1 hUo
  have hv_not : v ∉ MvPolynomial.zeroLocus ℂ I := by
    rw [hI]
    exact fun h ↦ h hvU
  rw [MvPolynomial.mem_zeroLocus_iff] at hv_not
  push Not at hv_not
  obtain ⟨h, hhI, hvh⟩ := hv_not
  have hDh_sub : {x : σ → ℂ | MvPolynomial.eval x h ≠ 0} ⊆ U := by
    intro x hx
    by_contra hxU
    have hx_mem : x ∈ MvPolynomial.zeroLocus ℂ I := hI.symm ▸ hxU
    exact hx (by
      simpa [MvPolynomial.aeval_def] using (MvPolynomial.mem_zeroLocus_iff.1 hx_mem) h hhI)
  have hvh' : MvPolynomial.eval v h ≠ 0 := by simpa [MvPolynomial.aeval_def] using hvh
  have hsub :=
    subset_closure_inter_basicOpen_of_isIrreducible_affineZariski hVc hVi h ⟨v, hvV, hvh'⟩
  exact hsub.trans (closure_mono (Set.inter_subset_inter_right V hDh_sub))

/-- Under the hypotheses of `subset_closure_inter_of_isIrreducible_affineZariski`, the Euclidean
closure of `V ∩ U` equals `V`. -/
theorem closure_inter_eq_of_isIrreducible_affineZariski {σ : Type*} [Finite σ]
    {V U : Set (σ → ℂ)}
    (hVc : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) V)
    (hVi : @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) V)
    (hUo : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U)
    (hne : (V ∩ U).Nonempty) : closure (V ∩ U) = V :=
  Subset.antisymm
    ((isClosed_euclidean_of_isClosed_affineZariski hVc).closure_subset_iff.2 inter_subset_left)
    (subset_closure_inter_of_isIrreducible_affineZariski hVc hVi hUo hne)

end MumfordDensity

/-! ### Euclidean and Zariski closures of complex constructible sets -/

section ConstructibleClosure

private lemma isIrreducible_subset_biUnion {X ι : Type*} [TopologicalSpace X] {V : Set X}
    (hVi : IsIrreducible V) (S : Set ι) (hS : S.Finite) {f : ι → Set X}
    (hf : ∀ i ∈ S, IsClosed (f i)) (hsub : V ⊆ ⋃ i ∈ S, f i) :
    ∃ i ∈ S, V ⊆ f i := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hVi.nonempty
    have := hsub hx
    simp at this
  | @insert a s _ hs ih =>
    have hcov : V ⊆ f a ∪ ⋃ i ∈ s, f i := by
      intro x hx
      simpa using hsub hx
    have hcl_a : IsClosed (f a) := hf a (Set.mem_insert a s)
    have hcl_s : IsClosed (⋃ i ∈ s, f i) :=
      hs.isClosed_biUnion fun i hi ↦ hf i (Set.mem_insert_of_mem a hi)
    by_cases ha : V ⊆ f a
    · exact ⟨a, Set.mem_insert a s, ha⟩
    by_cases hs_sub : V ⊆ ⋃ i ∈ s, f i
    · obtain ⟨i, his, hi_sub⟩ := ih (fun i hi ↦ hf i (Set.mem_insert_of_mem a hi)) hs_sub
      exact ⟨i, Set.mem_insert_of_mem a his, hi_sub⟩
    exfalso
    obtain ⟨x₁, hx₁V, hx₁a⟩ := Set.not_subset.1 ha
    obtain ⟨x₂, hx₂V, hx₂s⟩ := Set.not_subset.1 hs_sub
    obtain ⟨y, hyV, hya, hys⟩ :=
      hVi.isPreirreducible (f a)ᶜ (⋃ i ∈ s, f i)ᶜ hcl_a.isOpen_compl hcl_s.isOpen_compl
        ⟨x₁, hx₁V, hx₁a⟩ ⟨x₂, hx₂V, hx₂s⟩
    rcases hcov hyV with h | h
    · exact hya h
    · exact hys h

private lemma exists_zariskiOpen_inter_subset_of_component {σ : Type*} [Finite σ]
    {C : Set (σ → ℂ)}
    (hC : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) C)
    (S : Set (Set (σ → ℂ))) (hS_fin : S.Finite)
    (hS_cl : ∀ T ∈ S, @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) T)
    (hS_irr : ∀ T ∈ S, @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) T)
    (hS_anti : IsAntichain (· ⊆ ·) S)
    (hS_eq : MvPolynomial.zariskiClosure ℂ C = ⋃₀ S)
    {V : Set (σ → ℂ)} (hVS : V ∈ S) :
    ∃ U' : Set (σ → ℂ), @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U' ∧
      (V ∩ U').Nonempty ∧ V ∩ U' ⊆ C := by
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  let W : Set (σ → ℂ) := (⋃ T ∈ S \ {V}, T)ᶜ
  have hS_diff_fin : (S \ {V}).Finite := hS_fin.sdiff
  have hW_open : IsOpen W :=
    (hS_diff_fin.isClosed_biUnion fun T hT ↦ hS_cl T hT.1).isOpen_compl
  have hVW_ne : (V ∩ W).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hV_sub : V ⊆ ⋃ T ∈ S \ {V}, T := fun x hx ↦ by
      by_contra hnx
      have hx_empty : x ∈ V ∩ W := ⟨hx, hnx⟩
      rw [h_empty] at hx_empty
      exact hx_empty
    obtain ⟨T, hT_mem, hVT⟩ :=
      isIrreducible_subset_biUnion (hS_irr V hVS) (S \ {V}) hS_diff_fin
        (fun T hT ↦ hS_cl T hT.1) hV_sub
    exact hT_mem.2 (hS_anti.eq hVS hT_mem.1 hVT).symm
  have hCVW_dense : Dense (Subtype.val ⁻¹' (C ∩ W) : Set V) := by
    rw [dense_iff_closure_eq]
    ext ⟨x, hxV⟩
    simp only [mem_univ, iff_true]
    rw [mem_closure_iff]
    intro U₀ hU₀ hxU₀
    rw [isOpen_induced_iff] at hU₀
    obtain ⟨U, hU_open, hU_eq⟩ := hU₀
    have hxU : x ∈ U := (Set.ext_iff.1 hU_eq ⟨x, hxV⟩).2 hxU₀
    have hVUW : (V ∩ (U ∩ W)).Nonempty :=
      (hS_irr V hVS).isPreirreducible U W hU_open hW_open ⟨x, hxV, hxU⟩ hVW_ne
    have hCUW : (C ∩ (U ∩ W)).Nonempty := by
      by_contra h_emp
      rw [Set.not_nonempty_iff_eq_empty] at h_emp
      have hC_sub : C ⊆ (U ∩ W)ᶜ := fun y hyC hyUW ↦ by
        have : y ∈ C ∩ (U ∩ W) := ⟨hyC, hyUW⟩
        rw [h_emp] at this
        exact this
      have hZ_sub : MvPolynomial.zariskiClosure ℂ C ⊆ (U ∩ W)ᶜ := by
        rw [← closure_affineZariski_eq_zariskiClosure]
        exact (hU_open.inter hW_open).isClosed_compl.closure_subset_iff.2 hC_sub
      obtain ⟨y, hyV, hyUW⟩ := hVUW
      have hyZ : y ∈ MvPolynomial.zariskiClosure ℂ C := hS_eq ▸ Set.mem_sUnion_of_mem hyV hVS
      exact hZ_sub hyZ hyUW
    obtain ⟨y, hyC, hyU, hyW⟩ := hCUW
    have hyZ : y ∈ MvPolynomial.zariskiClosure ℂ C :=
      (MvPolynomial.zariskiClosure ℂ).le_closure C hyC
    have hyV : y ∈ V := by
      rw [hS_eq, Set.mem_sUnion] at hyZ
      obtain ⟨T, hTS, hyT⟩ := hyZ
      by_cases hTV : T = V
      · exact hTV ▸ hyT
      · exact False.elim (hyW (Set.mem_biUnion ⟨hTS, hTV⟩ hyT))
    refine ⟨⟨y, hyV⟩, ?_, ?_⟩
    · exact (Set.ext_iff.1 hU_eq ⟨y, hyV⟩).1 hyU
    · exact ⟨hyC, hyW⟩
  have hCW_cons : Topology.IsConstructible (C ∩ W) :=
    hC.inter (isConstructible_affineZariski_of_isOpen hW_open)
  have hS₀_cons : Topology.IsConstructible (Subtype.val ⁻¹' (C ∩ W) : Set V) :=
    hCW_cons.preimage continuous_subtypeVal fun _ _ _ _ _ _ ↦ NoetherianSpace.isCompact _
  have hS₀_int_dense : Dense (interior (Subtype.val ⁻¹' (C ∩ W) : Set V)) :=
    hS₀_cons.dense_interior hCVW_dense
  have : Nonempty V := (hS_irr V hVS).nonempty.to_subtype
  obtain ⟨⟨x₁, hx₁V⟩, hx₁_int⟩ := hS₀_int_dense.nonempty
  have hopen_int : IsOpen (interior (Subtype.val ⁻¹' (C ∩ W) : Set V)) := isOpen_interior
  rw [isOpen_induced_iff] at hopen_int
  obtain ⟨U', hU'_open, hU'_eq⟩ := hopen_int
  refine ⟨U', hU'_open, ⟨x₁, hx₁V, (Set.ext_iff.1 hU'_eq ⟨x₁, hx₁V⟩).2 hx₁_int⟩, ?_⟩
  intro y ⟨hyV, hyU'⟩
  have hy_int : (⟨y, hyV⟩ : V) ∈ interior (Subtype.val ⁻¹' (C ∩ W) : Set V) :=
    (Set.ext_iff.1 hU'_eq ⟨y, hyV⟩).1 hyU'
  exact (interior_subset hy_int).1

/-- Over `ℂ` in finitely many variables, the Euclidean closure of every Zariski-constructible
subset equals its Zariski closure. -/
theorem closure_eq_zariskiClosure_of_isConstructible_complex {σ : Type*} [Finite σ]
    {C : Set (σ → ℂ)}
    (hC : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) C) :
    closure C = MvPolynomial.zariskiClosure ℂ C := by
  have hZ_closed : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ)
      (MvPolynomial.zariskiClosure ℂ C) := by
    rw [← closure_affineZariski_eq_zariskiClosure]
    exact @isClosed_closure _ (affineZariskiTopology ℂ σ) _
  refine Subset.antisymm ?_ ?_
  · have hZ_euc : IsClosed (MvPolynomial.zariskiClosure ℂ C) :=
      isClosed_euclidean_of_isClosed_affineZariski hZ_closed
    exact hZ_euc.closure_subset_iff.2 ((MvPolynomial.zariskiClosure ℂ).le_closure C)
  · obtain ⟨S, hS_fin, hS_cl, hS_irr, hS_anti, hS_eq⟩ :=
      @TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace (σ → ℂ)
        (affineZariskiTopology ℂ σ) instNoetherianSpaceAffineZariski _ hZ_closed
    rw [hS_eq, sUnion_subset_iff]
    intro V hVS
    obtain ⟨U', hU'_open, hVU'_ne, hVU'_sub⟩ :=
      exists_zariskiOpen_inter_subset_of_component hC S hS_fin hS_cl hS_irr hS_anti hS_eq hVS
    exact (subset_closure_inter_of_isIrreducible_affineZariski (hS_cl V hVS) (hS_irr V hVS)
      hU'_open hVU'_ne).trans (closure_mono hVU'_sub)

/-- A Zariski-constructible subset of `σ → ℂ` (`Finite σ`) that is Euclidean-closed is
Zariski-closed. -/
theorem isClosed_affineZariski_of_isConstructible_of_isClosed_complex {σ : Type*} [Finite σ]
    {C : Set (σ → ℂ)}
    (hC : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) C)
    (hCl : IsClosed C) :
    @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) C := by
  rw [isClosed_affineZariski_iff_zariskiClosure,
    ← closure_eq_zariskiClosure_of_isConstructible_complex hC, hCl.closure_eq]

/-- A Zariski-constructible subset of `σ → ℂ` (`Finite σ`) that is Euclidean-open is
Zariski-open. -/
theorem isOpen_affineZariski_of_isConstructible_of_isOpen_complex {σ : Type*} [Finite σ]
    {C : Set (σ → ℂ)}
    (hC : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) C)
    (hOp : IsOpen C) :
    @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) C := by
  have hCc : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) Cᶜ :=
    @Topology.IsConstructible.compl _ (affineZariskiTopology ℂ σ) _ hC
  have hcl : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) Cᶜ :=
    isClosed_affineZariski_of_isConstructible_of_isClosed_complex hCc hOp.isClosed_compl
  rwa [@isClosed_compl_iff _ (affineZariskiTopology ℂ σ)] at hcl

/-- Every Zariski-dense Zariski-constructible subset of `σ → ℂ` (`Finite σ`) is Euclidean-dense. -/
theorem dense_euclidean_of_dense_affineZariski_of_isConstructible_complex {σ : Type*} [Finite σ]
    {C : Set (σ → ℂ)}
    (hC : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) C)
    (hD : @Dense (σ → ℂ) (affineZariskiTopology ℂ σ) C) :
    Dense C := by
  rw [dense_iff_closure_eq, closure_eq_zariskiClosure_of_isConstructible_complex hC]
  exact dense_affineZariski_iff_zariskiClosure_eq_univ.1 hD

private lemma dense_affineZariski_of_isOpen {σ : Type*} {U : Set (σ → ℂ)}
    (hU : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U) (hne : U.Nonempty) :
    @Dense (σ → ℂ) (affineZariskiTopology ℂ σ) U := by
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  have hirr : IsIrreducible (Set.univ : Set (σ → ℂ)) := isIrreducible_affineZariski_univ
  rw [dense_iff_inter_open]
  intro V hV hVne
  have := hirr.isPreirreducible U V hU hV (by simpa using hne) (by simpa using hVne)
  simpa [Set.inter_comm] using this

/-- Every nonempty Zariski-open subset of `σ → ℂ` (`Finite σ`) is Euclidean-dense. -/
theorem dense_euclidean_of_isOpen_affineZariski_complex {σ : Type*} [Finite σ]
    {U : Set (σ → ℂ)}
    (hU : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U) (hne : U.Nonempty) :
    Dense U :=
  dense_euclidean_of_dense_affineZariski_of_isConstructible_complex
    (isConstructible_affineZariski_of_isOpen hU) (dense_affineZariski_of_isOpen hU hne)

end ConstructibleClosure

/-! ### Complex witness and real sharpness -/

section Witnesses

/-- Positive witness over `ℂ`: for the complex hyperbola `V = {z : Fin 2 → ℂ | z 0 * z 1 - 1 = 0}`
and `U = {z : Fin 2 → ℂ | z 0 ≠ 1}`, the point `![1, 1] ∈ V` belongs to the Euclidean closure of
`V ∩ U`. -/
theorem closure_hyperbola_punctured_complex :
    let V : Set (Fin 2 → ℂ) := {z | z 0 * z 1 - 1 = 0}
    let U : Set (Fin 2 → ℂ) := {z | z 0 ≠ 1}
    (![1, 1] : Fin 2 → ℂ) ∈ closure (V ∩ U) := by
  intro V U
  let seq : ℕ → Fin 2 → ℂ := fun k ↦ ![1 + ((k : ℂ) + 1)⁻¹, (1 + ((k : ℂ) + 1)⁻¹)⁻¹]
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have hinvR : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hinvR)
    simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] using h
  have hlim : Tendsto seq atTop (𝓝 (![1, 1] : Fin 2 → ℂ)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [seq] using tendsto_const_nhds.add hinv
    · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℂ) + ((k : ℂ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hinv
      simpa [seq] using h1.inv₀ one_ne_zero
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
  have hk_neR : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast hk_neR
  have h1_ne : (1 : ℂ) + ((k : ℂ) + 1)⁻¹ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    have hinv_nonneg : 0 ≤ (((k : ℂ) + 1)⁻¹).re := by
      have hk_eq : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hk_eq, ← Complex.ofReal_inv, Complex.ofReal_re]
      positivity
    linarith
  refine ⟨?_, ?_⟩
  · simp [V, seq, mul_inv_cancel₀ h1_ne]
  · simp [U, seq, inv_ne_zero hk_ne]

private def realNodalParam (t : ℝ) : Fin 2 → ℝ := ![t ^ 2 + 1, t * (t ^ 2 + 1)]

private lemma range_realNodalParam_eq :
    Set.range realNodalParam =
      {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0} ∩ {x : Fin 2 → ℝ | x 0 ≠ 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, realNodalParam, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Set.mem_ofPred_eq, realNodalParam, Matrix.cons_val_zero]
      positivity
  · rintro ⟨hx_eq, hx0⟩
    refine ⟨x 1 / x 0, ?_⟩
    have hsq : x 1 ^ 2 = x 0 ^ 2 * (x 0 - 1) := sub_eq_zero.1 hx_eq
    have hsq1 : (x 1 / x 0) ^ 2 + 1 = x 0 := by
      rw [div_pow, hsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]
      ring
    ext i
    fin_cases i
    · simpa [realNodalParam] using hsq1
    · simp [realNodalParam, hsq1, div_mul_cancel₀ _ hx0]

private lemma aeval_realNodalParam_I (p : MvPolynomial (Fin 2) ℝ) :
    (Polynomial.aeval Complex.I)
      (MvPolynomial.aeval (![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)] :
        Fin 2 → Polynomial ℝ) p) =
      algebraMap ℝ ℂ (MvPolynomial.aeval (![0, 0] : Fin 2 → ℝ) p) := by
  let γ : Fin 2 → Polynomial ℝ := ![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)]
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add] at hp₁ hp₂ ⊢
    exact congrArg₂ (· + ·) hp₁ hp₂
  | mul_X p₁ i hp₁ =>
    have hγi : (Polynomial.aeval Complex.I) (γ i) =
        algebraMap ℝ ℂ ((![0, 0] : Fin 2 → ℝ) i) := by
      fin_cases i <;> simp [γ, Complex.I_sq]
    simp only [map_mul, MvPolynomial.aeval_X] at hp₁ ⊢
    rw [hp₁, hγi]

private lemma zero_mem_zariskiClosure_realNodalParam :
    (![0, 0] : Fin 2 → ℝ) ∈ MvPolynomial.zariskiClosure ℝ (Set.range realNodalParam) := by
  rw [MvPolynomial.mem_zariskiClosure_iff]
  intro p hp
  let γ : Fin 2 → Polynomial ℝ := ![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)]
  let q : Polynomial ℝ := MvPolynomial.aeval γ p
  have hq_eval (t : ℝ) : q.eval t = MvPolynomial.aeval (realNodalParam t) p := by
    have hcomp := congrArg (· p)
      (MvPolynomial.comp_aeval (R := ℝ) γ ((Polynomial.aeval t).restrictScalars ℝ))
    have h1 : q.eval t = (Polynomial.aeval t) q :=
      (congrFun (Polynomial.coe_aeval_eq_eval t) q).symm
    have h2 : (Polynomial.aeval t) q =
        (MvPolynomial.aeval fun i ↦ (Polynomial.aeval t) (γ i)) p := by
      simpa [q] using hcomp
    have h3 : (fun i ↦ (Polynomial.aeval t) (γ i)) = realNodalParam t := by
      ext i
      fin_cases i <;> simp [γ, realNodalParam, Polynomial.coe_aeval_eq_eval]
    rw [h1, h2, h3]
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q
      ((Set.infinite_univ : (Set.univ : Set ℝ).Infinite).mono fun t _ ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq_eval]
    exact hp (realNodalParam t) ⟨t, rfl⟩
  have hevI := aeval_realNodalParam_I p
  change (Polynomial.aeval Complex.I) q =
    algebraMap ℝ ℂ (MvPolynomial.aeval (![0, 0] : Fin 2 → ℝ) p) at hevI
  rw [hq0, map_zero] at hevI
  exact (algebraMap ℝ ℂ).injective (by simpa using hevI.symm)

private lemma realNodal_zariskiClosure_eq :
    MvPolynomial.zariskiClosure ℝ (Set.range realNodalParam) =
      {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0} := by
  let V : Set (Fin 2 → ℝ) := {x | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0}
  have hVc : @IsClosed (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) V := by
    rw [isClosed_affineZariski_iff]
    refine ⟨Ideal.span {MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - 1)}, ?_⟩
    ext x
    simp [MvPolynomial.zeroLocus_span, V]
  refine Subset.antisymm ?_ ?_
  · rw [← closure_affineZariski_eq_zariskiClosure]
    refine @IsClosed.closure_subset_iff _ (affineZariskiTopology ℝ (Fin 2)) _ _ hVc |>.2 ?_
    rw [range_realNodalParam_eq]
    exact inter_subset_left
  · intro x hxV
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 = 0 := by
        have hmem : x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0 := hxV
        rw [hx0] at hmem
        simpa using hmem
      have hx_eq : x = ![0, 0] := by
        ext i; fin_cases i <;> simp [hx0, hx1]
      rw [hx_eq]
      exact zero_mem_zariskiClosure_realNodalParam
    · refine (MvPolynomial.zariskiClosure ℝ).le_closure (Set.range realNodalParam) ?_
      rw [range_realNodalParam_eq]
      exact ⟨hxV, hx0⟩

private lemma realNodal_branch_isClosed_euclidean :
    IsClosed ({x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0} ∩ {x : Fin 2 → ℝ | x 0 ≠ 0}) := by
  have hC_eq : {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0} ∩ {x : Fin 2 → ℝ | x 0 ≠ 0} =
      {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0} ∩ {x : Fin 2 → ℝ | 1 ≤ x 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxV, hx0⟩ ↦ ⟨hxV, ?_⟩, fun ⟨hxV, hx1⟩ ↦ ⟨hxV, ne_of_gt (zero_lt_one.trans_le hx1)⟩⟩
    nlinarith [sq_nonneg (x 1), sq_pos_of_ne_zero hx0, sub_eq_zero.1 hxV]
  rw [hC_eq]
  refine IsClosed.inter ?_ (isClosed_le continuous_const (continuous_apply 0))
  exact isClosed_singleton.preimage
    (((continuous_apply 1).pow 2).sub
      (((continuous_apply 0).pow 2).mul ((continuous_apply 0).sub continuous_const)))

/-- Sharpness over `ℝ`: for the real nodal cubic `V = {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 *
(x 0 - 1) = 0}` and `U = {x : Fin 2 → ℝ | x 0 ≠ 0}`, `V` is Zariski-closed and
Zariski-irreducible, `U` is Zariski-open, `V ∩ U` is nonempty, and `(0, 0) ∈ V`, yet `(0, 0)`
does not belong to the Euclidean closure of `V ∩ U`. -/
theorem not_subset_closure_nodalCubic_punctured_real :
    let V : Set (Fin 2 → ℝ) := {x | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0}
    let U : Set (Fin 2 → ℝ) := {x | x 0 ≠ 0}
    @IsClosed (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) V ∧
    @IsIrreducible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) V ∧
    @IsOpen (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) U ∧
    (V ∩ U).Nonempty ∧
    (![0, 0] : Fin 2 → ℝ) ∈ V ∧
    (![0, 0] : Fin 2 → ℝ) ∉ closure (V ∩ U) := by
  intro V U
  have hV_eq : V = MvPolynomial.zariskiClosure ℝ (Set.range realNodalParam) :=
    realNodal_zariskiClosure_eq.symm
  have hVc : @IsClosed (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) V := by
    rw [hV_eq, ← closure_affineZariski_eq_zariskiClosure]
    exact @isClosed_closure _ (affineZariskiTopology ℝ (Fin 2)) _
  have him_irr : @IsIrreducible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2))
      (Set.range realNodalParam) := by
    have him : Set.range realNodalParam =
        (fun u : Fin 1 → ℝ ↦ fun j : Fin 2 ↦ MvPolynomial.aeval u
          ((![MvPolynomial.X 0 ^ 2 + 1,
            MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + 1)] : Fin 2 → MvPolynomial (Fin 1) ℝ) j)) ''
          Set.univ := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨fun _ ↦ t, Set.mem_univ _, ?_⟩
        ext i; fin_cases i <;> simp [realNodalParam]
      · rintro ⟨u, -, rfl⟩
        refine ⟨u 0, ?_⟩
        ext i; fin_cases i <;> simp [realNodalParam]
    rw [him]
    exact isIrreducible_affineZariski_image_poly _ isIrreducible_affineZariski_univ
  have hVi : @IsIrreducible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) V := by
    rw [hV_eq]
    exact isIrreducible_affineZariski_closure him_irr
  have hUo : @IsOpen (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) U := by
    rw [isOpen_affineZariski_iff]
    refine ⟨Ideal.span {MvPolynomial.X (R := ℝ) (0 : Fin 2)}, ?_⟩
    ext x
    simp [U, MvPolynomial.zeroLocus_span]
  have hne : (V ∩ U).Nonempty := ⟨![1, 0], by simp [V, U]⟩
  have h0V : (![0, 0] : Fin 2 → ℝ) ∈ V := by simp [V]
  have h0_not_cl : (![0, 0] : Fin 2 → ℝ) ∉ closure (V ∩ U) := by
    rw [realNodal_branch_isClosed_euclidean.closure_eq]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Matrix.cons_val_zero, ne_eq,
      not_true_eq_false, and_false, not_false_eq_true]
  exact ⟨hVc, hVi, hUo, hne, h0V, h0_not_cl⟩

/-- Sharpness over `ℝ`: the punctured real nodal cubic `{x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 *
(x 0 - 1) = 0 ∧ x 0 ≠ 0}` is Zariski-constructible and Euclidean-closed, yet not Zariski-closed. -/
theorem isConstructible_isClosed_not_isClosed_affineZariski_nodalCubic_real :
    let C : Set (Fin 2 → ℝ) := {x | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0 ∧ x 0 ≠ 0}
    @Topology.IsConstructible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) C ∧
    IsClosed C ∧
    ¬ @IsClosed (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) C := by
  intro C
  have h := not_subset_closure_nodalCubic_punctured_real
  have hC_eq : C = {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 ^ 2 * (x 0 - 1) = 0} ∩ {x | x 0 ≠ 0} := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hC_eq]
    exact @Topology.IsConstructible.inter _ (affineZariskiTopology ℝ (Fin 2)) _ _
      (isConstructible_affineZariski_of_isClosed h.1)
      (isConstructible_affineZariski_of_isOpen h.2.2.1)
  · rw [hC_eq]
    exact realNodal_branch_isClosed_euclidean
  · intro hCl
    have hzc : MvPolynomial.zariskiClosure ℝ C = C :=
      isClosed_affineZariski_iff_zariskiClosure.1 hCl
    have h0_mem : (![0, 0] : Fin 2 → ℝ) ∈ MvPolynomial.zariskiClosure ℝ C := by
      rw [hC_eq, ← range_realNodalParam_eq]
      exact zero_mem_zariskiClosure_realNodalParam
    rw [hzc] at h0_mem
    exact h0_mem.2 rfl

end Witnesses

end AlgebraicGeometry
