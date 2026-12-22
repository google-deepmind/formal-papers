/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.GIT.ConstructibleStability
public import PaperLib.AlgebraicGeometry.Variety.Constructible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.FieldTheory.Minpoly

/-!
# Complex Analytic Refinement of the Affine Zariski Topology and Constructible Closures

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that for any finite coordinate index type `σ`, the standard Euclidean product
topology on complex affine space `σ → ℂ` is an analytic refinement
(`Topology.IsAnalyticRefinement`) of the classical affine Zariski topology
`AlgebraicGeometry.affineZariskiTopology ℂ σ`:

1. **Product-topology refinement over topological fields**: over any `T₁` topological field `K`,
   every Zariski-closed (resp. Zariski-open) subset of `σ → K` is closed (resp. open) in the
   product topology, so the product closure of any subset is contained in its Zariski closure.
2. **Euclidean density of principal Zariski opens on irreducible complex varieties**: via Noether
   normalization (`exists_integral_inj_algHom_of_fg`), minimal polynomials over the integrally
   closed polynomial ring `MvPolynomial (Fin s) ℂ`, Cohen–Seidenberg lying-over, Hilbert's
   Nullstellensatz, and complex root bounds, every nonempty Zariski-open subset of an irreducible
   Zariski-closed variety `Z ⊆ (σ → ℂ)` is Euclidean-dense in `Z`.
3. **Constructible closure equality and openness/closedness comparison**: for every
   Zariski-constructible subset `E ⊆ (σ → ℂ)`, the Euclidean closure `closure E` coincides with
   `MvPolynomial.zariskiClosure ℂ E`; consequently `E` is Zariski-closed (resp. Zariski-open,
   Zariski-dense) if and only if it is Euclidean-closed (resp. Euclidean-open, Euclidean-dense).
4. **Sharpness witnesses**: positive density on `Fin 1 → ℂ`, failure for non-constructible
   semialgebraic half-spaces in `Fin 1 → ℝ` and `Fin 1 → ℂ`, and failure of analytic refinement
   over the non-algebraically closed field `ℝ` in `Fin 2 → ℝ` via the punctured acnode cubic
   `x₁² = x₀²(x₀ - 1)`.

## Main results

* `AlgebraicGeometry.isClosed_of_isClosed_affineZariski`,
  `AlgebraicGeometry.isOpen_of_isOpen_affineZariski`,
  `AlgebraicGeometry.topologicalSpace_le_affineZariskiTopology`,
  `AlgebraicGeometry.closure_subset_zariskiClosure`: product-topology refinement of the affine
  Zariski topology over arbitrary `T₁` topological fields.
* `AlgebraicGeometry.subset_euclideanClosure_inter_ne_zero_of_isIrreducible_affineZariski`,
  `AlgebraicGeometry.euclideanClosure_inter_open_eq_of_isIrreducible_affineZariski`: Euclidean
  density of nonempty Zariski-open subsets in irreducible complex affine varieties.
* `AlgebraicGeometry.isAnalyticRefinement_affineZariski_complex`,
  `AlgebraicGeometry.euclideanClosure_eq_zariskiClosure_of_isTopConstructible`,
  `AlgebraicGeometry.euclideanClosure_eq_zariskiClosure_of_isConstructible`,
  `AlgebraicGeometry.isClosed_affineZariski_of_isConstructible_of_isClosed`,
  `AlgebraicGeometry.isClosed_affineZariski_iff_isClosed_of_isConstructible`,
  `AlgebraicGeometry.isOpen_affineZariski_of_isConstructible_of_isOpen`,
  `AlgebraicGeometry.isOpen_affineZariski_iff_isOpen_of_isConstructible`,
  `AlgebraicGeometry.dense_iff_dense_affineZariski_of_isConstructible`: analytic refinement and
  equality of Euclidean and Zariski closure, closedness, openness, and density on complex
  Zariski-constructible sets.
* `AlgebraicGeometry.isOpen_affineZariski_and_dense_ne_zero_finOne_complex`,
  `AlgebraicGeometry.not_isClosed_affineZariski_nonneg_finOne_real`,
  `AlgebraicGeometry.not_isClosed_affineZariski_nonnegRe_finOne_complex`,
  `AlgebraicGeometry.exists_isConstructible_isClosed_not_isClosed_affineZariski_real_finTwo`,
  `AlgebraicGeometry.not_isAnalyticRefinement_affineZariski_real_finTwo`: positive witness on
  `Fin 1 → ℂ` and sharpness counterexamples for constructibility and algebraic closedness.

## References

* D. Mumford, *The Red Book of Varieties and Schemes*, Lecture Notes in Mathematics 1358,
  Springer (1999), doi:10.1007/b62130.
* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : IV. Étude locale des
  schémas et des morphismes de schémas, Troisième partie*, Publ. Math. IHÉS 28 (1966),
  doi:10.1007/bf02684343.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley (1994),
  doi:10.1002/9781118032527.
* I. R. Shafarevich, *Basic Algebraic Geometry 2: Schemes and Complex Manifolds*, Springer (1994),
  doi:10.1007/978-3-642-57956-1.
* Zbigniew Jelonek, *On mappings with Jacobian one*, arXiv:2607.20597 (2026) (source licensed
  under CC BY 4.0).

## Tags

algebraic geometry, affine Zariski topology, Euclidean topology, constructible set,
analytic refinement, Noether normalization, complex variety
-/

public section

open Set TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### Product-topology refinement over arbitrary `T₁` topological fields -/

section TopologicalField

variable {K σ : Type*} [Field K] [TopologicalSpace K] [T1Space K] [IsTopologicalRing K]

omit [T1Space K] in
private lemma continuous_mvPolynomial_eval (f : MvPolynomial σ K) :
    Continuous (fun x : σ → K ↦ MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

/-- Over any `T₁` topological field `K`, every Zariski-closed subset of `σ → K` is closed in the
product topology. -/
theorem isClosed_of_isClosed_affineZariski {S : Set (σ → K)}
    (hS : @IsClosed (σ → K) (affineZariskiTopology K σ) S) : IsClosed S := by
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.mp hS
  have heq : MvPolynomial.zeroLocus K I =
      ⋂ f : I, {x : σ → K | MvPolynomial.eval x f.val = 0} := by
    ext x
    simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_def, MvPolynomial.eval_eq]
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_eq (continuous_mvPolynomial_eval f.val) continuous_const

/-- Over any `T₁` topological field `K`, every Zariski-open subset of `σ → K` is open in the
product topology. -/
theorem isOpen_of_isOpen_affineZariski {U : Set (σ → K)}
    (hU : @IsOpen (σ → K) (affineZariskiTopology K σ) U) : IsOpen U := by
  rw [← isClosed_compl_iff]
  exact isClosed_of_isClosed_affineZariski
    (@IsOpen.isClosed_compl (σ → K) (affineZariskiTopology K σ) U hU)

variable (K σ) in
/-- Over any `T₁` topological field `K`, the product topology on `σ → K` refines
`AlgebraicGeometry.affineZariskiTopology K σ`. -/
theorem topologicalSpace_le_affineZariskiTopology :
    (inferInstance : TopologicalSpace (σ → K)) ≤ affineZariskiTopology K σ :=
  fun _ hU ↦ isOpen_of_isOpen_affineZariski hU

/-- Over any `T₁` topological field `K`, the product-topology closure of any subset `E ⊆ (σ → K)`
is contained in `MvPolynomial.zariskiClosure K E`. -/
theorem closure_subset_zariskiClosure (E : Set (σ → K)) :
    closure E ⊆ MvPolynomial.zariskiClosure K E := by
  rw [← closure_affineZariski_eq_zariskiClosure]
  exact closure_minimal (@subset_closure (σ → K) (affineZariskiTopology K σ) E)
    (isClosed_of_isClosed_affineZariski
      (@isClosed_closure (σ → K) (affineZariskiTopology K σ) E))

end TopologicalField

/-! ### Polynomial root bounds and Noether-normalization lifting helpers -/

section IrreducibleDensityHelpers

private lemma norm_root_le_of_monic {P : Polynomial ℂ} (hP : P.Monic) {z : ℂ}
    (hz : P.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith
  · push Not at hz1
    have hd_ne : P.natDegree ≠ 0 := by
      intro hd0
      have hP1 : P = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ← hd0, hP.coeff_natDegree, map_one]
      rw [hP1, Polynomial.eval_one] at hz
      exact one_ne_zero hz
    obtain ⟨m, hm0⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne
    have hm : P.natDegree = m + 1 := hm0
    have heval := Polynomial.eval_eq_sum_range (p := P) z
    rw [hz, hm, Finset.sum_range_succ, ← hm, hP.coeff_natDegree, one_mul, hm] at heval
    have hpow : z ^ (m + 1) = -∑ i ∈ Finset.range (m + 1), P.coeff i * z ^ i := by
      linear_combination -heval
    have hnorm_pow : ‖z‖ ^ (m + 1) ≤
        (∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖z ^ (m + 1)‖ := (norm_pow z (m + 1)).symm
        _ = ‖∑ i ∈ Finset.range (m + 1), P.coeff i * z ^ i‖ := by rw [hpow, norm_neg]
        _ ≤ ∑ i ∈ Finset.range (m + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖ * ‖z‖ ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_pow]
        _ ≤ ∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖ * ‖z‖ ^ m := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hz1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
              (norm_nonneg _)
        _ = (∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖) * ‖z‖ ^ m := (Finset.sum_mul _ _ _).symm
    have hzm_pos : 0 < ‖z‖ ^ m := pow_pos (by linarith) m
    have hz_le : ‖z‖ ≤ ∑ i ∈ Finset.range (m + 1), ‖P.coeff i‖ := by
      nlinarith [pow_succ' ‖z‖ m]
    rw [hm]
    linarith

private lemma pow_card_le_multiset_prod {s : Multiset ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ s, c ≤ ‖a‖) : c ^ s.card ≤ (s.map fun a ↦ ‖a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (h a (Multiset.mem_cons_self a t))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)) (pow_nonneg hc _) (norm_nonneg a)

private lemma exists_root_norm_pow_le_norm_coeff_zero {P : Polynomial ℂ} (hP : P.Monic)
    (hd : 0 < P.natDegree) :
    ∃ r : ℂ, P.eval r = 0 ∧ ‖r‖ ^ P.natDegree ≤ ‖P.coeff 0‖ := by
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := Polynomial.splits_iff_card_roots.mp hsplit
  have hprod_eq : (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = P :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP hcard
  have hne : P.roots.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (hcard ▸ hd)
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  obtain ⟨r, hr_mem, hr_min⟩ := P.roots.toFinset.exists_min_image (fun a ↦ ‖a‖) hne
  have hr_roots : r ∈ P.roots := Multiset.mem_toFinset.mp hr_mem
  refine ⟨r, Polynomial.isRoot_of_mem_roots hr_roots, ?_⟩
  have heval0 : P.coeff 0 = (P.roots.map fun a ↦ -a).prod := by
    calc P.coeff 0 = P.eval 0 := Polynomial.coeff_zero_eq_eval_zero P
      _ = ((P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval 0 := by rw [hprod_eq]
      _ = (P.roots.map fun a ↦ -a).prod := by
          rw [Polynomial.eval_multiset_prod, Multiset.map_map]
          simp
  have hnorm0 : ‖P.coeff 0‖ = (P.roots.map fun a ↦ ‖a‖).prod := by
    rw [heval0, Multiset.norm_prod, Multiset.map_map]
    simp
  rw [← hcard, hnorm0]
  exact pow_card_le_multiset_prod (norm_nonneg r) fun a ha ↦
    hr_min a (Multiset.mem_toFinset.mpr ha)

private lemma tendsto_zero_of_norm_pow_le {d : ℕ} {u : ℕ → ℂ} {b : ℕ → ℝ}
    (hle : ∀ k, ‖u k‖ ^ d ≤ b k) (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb) (ε ^ d) (pow_pos hε d)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hbk : b k < ε ^ d := by
    have hdist := hN k hk
    rw [Real.dist_0_eq_abs] at hdist
    exact (le_abs_self _).trans_lt hdist
  exact lt_of_pow_lt_pow_left₀ d hε.le (lt_of_le_of_lt (hle k) hbk)

private lemma exists_eval_ne_zero_in_ball {s : ℕ} {b₀ : MvPolynomial (Fin s) ℂ} (hb₀ : b₀ ≠ 0)
    (w₀ : Fin s → ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.ball w₀ r, MvPolynomial.eval w b₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hint : (interior (Metric.ball w₀ r)).Nonempty := by
    rw [Metric.isOpen_ball.interior_eq]
    exact ⟨w₀, Metric.mem_ball_self hr⟩
  exact hb₀ (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hint hall)

private lemma exists_separating_mvPolynomial {σ : Type*} (z₀ : σ → ℂ) {S : Set (σ → ℂ)}
    (hSfin : S.Finite) (hz₀ : z₀ ∉ S) :
    ∃ h : MvPolynomial σ ℂ, MvPolynomial.eval z₀ h = 0 ∧
      ∀ y ∈ S, MvPolynomial.eval y h ≠ 0 := by
  classical
  have hne : ∀ y : hSfin.toFinset, ∃ i : σ, y.val i ≠ z₀ i := fun y ↦ by
    have hy : y.val ≠ z₀ := fun heq ↦ hz₀ (heq ▸ hSfin.mem_toFinset.mp y.property)
    exact Function.ne_iff.mp hy
  choose idx hidx using hne
  let f : MvPolynomial σ ℂ :=
    ∏ y : hSfin.toFinset, (MvPolynomial.X (idx y) - MvPolynomial.C (y.val (idx y)))
  have hf_z₀ : MvPolynomial.eval z₀ f ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun y _ ↦ ?_
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact sub_ne_zero.mpr (hidx y).symm
  refine ⟨MvPolynomial.C (MvPolynomial.eval z₀ f) - f, ?_, fun y hy ↦ ?_⟩
  · simp
  · have hy_mem : (⟨y, hSfin.mem_toFinset.mpr hy⟩ : hSfin.toFinset) ∈ Finset.univ :=
      Finset.mem_univ _
    have hf_y : MvPolynomial.eval y f = 0 := by
      rw [map_prod]
      refine Finset.prod_eq_zero hy_mem ?_
      simp
    simp [hf_y, hf_z₀]

private lemma ringHom_isIntegral_aeval {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (hInt : Algebra.IsIntegral B A) (a : A) :
    ((Polynomial.aeval a).toRingHom : Polynomial B →+* A).IsIntegral := by
  intro x
  obtain ⟨p, hp_monic, hp_eval⟩ := hInt.isIntegral x
  refine ⟨p.map Polynomial.C, hp_monic.map Polynomial.C, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : ((Polynomial.aeval a).toRingHom : Polynomial B →+* A).comp Polynomial.C =
      algebraMap B A := by
    ext b
    simp
  rwa [hcomp]

private lemma exists_maximal_over_of_isIntegral_ker_le {R₀ A : Type*} [CommRing R₀] [CommRing A]
    (ψ : R₀ →+* A) (hψ : ψ.IsIntegral) (𝔪 : Ideal R₀) [𝔪.IsMaximal]
    (hker : RingHom.ker ψ ≤ 𝔪) :
    ∃ 𝔐 : Ideal A, 𝔐.IsMaximal ∧ 𝔐.comap ψ = 𝔪 := by
  let _ : Algebra R₀ A := ψ.toAlgebra
  have _ : Algebra.IsIntegral R₀ A := ⟨hψ⟩
  exact Ideal.exists_ideal_over_maximal_of_isIntegral 𝔪 hker

private lemma exists_point_zeroLocus_of_root_minpoly {σ : Type*} [Finite σ]
    {P : Ideal (MvPolynomial σ ℂ)} [P.IsPrime] {s : ℕ}
    (φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P)
    (hφ_inj : Function.Injective φ) (hφ_int : φ.IsIntegral)
    (q : Fin s → MvPolynomial σ ℂ)
    (hq : ∀ j, Ideal.Quotient.mk P (q j) = φ (MvPolynomial.X j))
    (h : MvPolynomial σ ℂ) (w : Fin s → ℂ) (r : ℂ)
    (hroot :
      let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial σ ℂ ⧸ P) := φ.toRingHom.toAlgebra
      ((minpoly (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk P h)).map
        (MvPolynomial.eval w)).eval r = 0) :
    ∃ z ∈ MvPolynomial.zeroLocus ℂ P,
      (∀ j, MvPolynomial.eval z (q j) = w j) ∧ MvPolynomial.eval z h = r := by
  let B := MvPolynomial (Fin s) ℂ
  let A := MvPolynomial σ ℂ ⧸ P
  let _ : Algebra B A := φ.toRingHom.toAlgebra
  have hInt : Algebra.IsIntegral B A := ⟨hφ_int⟩
  have _ : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hφ_inj
  have _ : Module.IsTorsionFree B A := inferInstance
  let hbar : A := Ideal.Quotient.mk P h
  have hhbar_int : IsIntegral B hbar := hInt.isIntegral hbar
  let ψ : Polynomial B →+* A := (Polynomial.aeval hbar).toRingHom
  let ev : Polynomial B →+* ℂ :=
    (Polynomial.evalRingHom r).comp (Polynomial.mapRingHom (MvPolynomial.eval w))
  have hev_C : ∀ b : MvPolynomial (Fin s) ℂ, ev (Polynomial.C b) = MvPolynomial.eval w b :=
    fun b ↦ by simp [ev]
  have hev_surj : Function.Surjective ev := fun c ↦
    ⟨Polynomial.C (MvPolynomial.C c), by rw [hev_C, MvPolynomial.eval_C]⟩
  have _ : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hev_surj
  have hker_le : RingHom.ker ψ ≤ RingHom.ker ev := by
    rw [minpoly.ker_eval hhbar_int, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [ev] using hroot
  obtain ⟨𝔐, _, h𝔐_comap⟩ :=
    exists_maximal_over_of_isIntegral_ker_le ψ (ringHom_isIntegral_aeval hInt hbar)
      (RingHom.ker ev) hker_le
  let 𝔐₀ : Ideal (MvPolynomial σ ℂ) := 𝔐.comap (Ideal.Quotient.mk P)
  have h𝔐₀_max : 𝔐₀.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  obtain ⟨z, hz_van⟩ :=
    (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (I := 𝔐₀)).mp h𝔐₀_max
  have hmem_iff : ∀ f : MvPolynomial σ ℂ, f ∈ 𝔐₀ ↔ MvPolynomial.eval z f = 0 := fun f ↦ by
    rw [hz_van, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    rfl
  have hmk_C : ∀ c : ℂ, Ideal.Quotient.mk P (MvPolynomial.C c) =
      (algebraMap B A) (MvPolynomial.C c) := fun c ↦ by
    change algebraMap ℂ A c = φ (algebraMap ℂ (MvPolynomial (Fin s) ℂ) c)
    exact (φ.commutes c).symm
  refine ⟨z, ?_, fun j ↦ ?_, ?_⟩
  · rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    change MvPolynomial.eval z f = 0
    rw [← hmem_iff]
    change Ideal.Quotient.mk P f ∈ 𝔐
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hf]
    exact 𝔐.zero_mem
  · have hj : q j - MvPolynomial.C (w j) ∈ 𝔐₀ := by
      change Ideal.Quotient.mk P (q j - MvPolynomial.C (w j)) ∈ 𝔐
      have hψ_eq : Ideal.Quotient.mk P (q j - MvPolynomial.C (w j)) =
          ψ (Polynomial.C (MvPolynomial.X j - MvPolynomial.C (w j))) := by
        rw [map_sub, hq j, hmk_C (w j)]
        simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C, map_sub]
        rfl
      rw [hψ_eq, ← Ideal.mem_comap, h𝔐_comap, RingHom.mem_ker, hev_C, map_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
    exact sub_eq_zero.mp (by simpa using (hmem_iff _).mp hj)
  · have hh : h - MvPolynomial.C r ∈ 𝔐₀ := by
      change Ideal.Quotient.mk P (h - MvPolynomial.C r) ∈ 𝔐
      have hψ_eq : Ideal.Quotient.mk P (h - MvPolynomial.C r) =
          ψ (Polynomial.X - Polynomial.C (MvPolynomial.C r)) := by
        rw [map_sub, hmk_C r]
        simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rfl
      rw [hψ_eq, ← Ideal.mem_comap, h𝔐_comap, RingHom.mem_ker, map_sub, hev_C,
        MvPolynomial.eval_C]
      simp [ev]
    exact sub_eq_zero.mp (by simpa using (hmem_iff _).mp hh)

private lemma quotEvalAlgHom_comp_eq {σ : Type*} {P : Ideal (MvPolynomial σ ℂ)} {s : ℕ}
    (φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P)
    (q : Fin s → MvPolynomial σ ℂ)
    (hq : ∀ j, Ideal.Quotient.mk P (q j) = φ (MvPolynomial.X j))
    {z : σ → ℂ} (hz : z ∈ MvPolynomial.zeroLocus ℂ P) :
    (Ideal.Quotient.liftₐ P (MvPolynomial.aeval z)
      (fun f hf ↦ MvPolynomial.mem_zeroLocus_iff.mp hz f hf)).comp φ =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.eval z (q j)) := by
  ext j
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ← hq j]
  change MvPolynomial.aeval z (q j) = MvPolynomial.eval z (q j)
  rfl

private lemma eval_poly_map_eq_zero_of_eval₂_eq_zero {σ : Type*}
    {P : Ideal (MvPolynomial σ ℂ)} {s : ℕ}
    (φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P)
    (q : Fin s → MvPolynomial σ ℂ)
    (hq : ∀ j, Ideal.Quotient.mk P (q j) = φ (MvPolynomial.X j))
    {z : σ → ℂ} (hz : z ∈ MvPolynomial.zeroLocus ℂ P)
    (f : MvPolynomial σ ℂ) (Q : Polynomial (MvPolynomial (Fin s) ℂ))
    (hQ : Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk P f) Q = 0) :
    (Q.map (MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (q j)))).eval
      (MvPolynomial.eval z f) = 0 := by
  let evz : MvPolynomial σ ℂ ⧸ P →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ P (MvPolynomial.aeval z)
      (fun p hp ↦ MvPolynomial.mem_zeroLocus_iff.mp hz p hp)
  have hcomp : evz.toRingHom.comp φ.toRingHom =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (q j)) :=
    congrArg AlgHom.toRingHom (quotEvalAlgHom_comp_eq φ q hq hz)
  have happ := congrArg evz.toRingHom hQ
  rw [map_zero, Polynomial.hom_eval₂, hcomp] at happ
  have hevz_f : evz.toRingHom (Ideal.Quotient.mk P f) = MvPolynomial.eval z f := rfl
  rwa [hevz_f, ← Polynomial.eval_map] at happ

private lemma eval_ne_zero_of_eval₂_eq_zero_of_coeff_zero_ne_zero {σ : Type*}
    {P : Ideal (MvPolynomial σ ℂ)} {s : ℕ}
    (φ : MvPolynomial (Fin s) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ P)
    (q : Fin s → MvPolynomial σ ℂ)
    (hq : ∀ j, Ideal.Quotient.mk P (q j) = φ (MvPolynomial.X j))
    (g : MvPolynomial σ ℂ) (ν : Polynomial (MvPolynomial (Fin s) ℂ))
    (hν : Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk P g) ν = 0)
    {z : σ → ℂ} (hzP : z ∈ MvPolynomial.zeroLocus ℂ P)
    (hb₀z : MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (q j)) (ν.coeff 0) ≠ 0) :
    MvPolynomial.eval z g ≠ 0 := by
  intro hgz
  have hev := eval_poly_map_eq_zero_of_eval₂_eq_zero φ q hq hzP g ν hν
  rw [hgz, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hev
  exact hb₀z hev

private lemma exists_norm_bound_of_monic_tendsto {s : ℕ}
    {Q : Polynomial (MvPolynomial (Fin s) ℂ)} (hQ : Q.Monic)
    {w : ℕ → Fin s → ℂ} {w₀ : Fin s → ℂ} (hw : Filter.Tendsto w Filter.atTop (nhds w₀))
    {u : ℕ → ℂ} (hu : ∀ k, (Q.map (MvPolynomial.eval (w k))).eval (u k) = 0) :
    ∃ C : ℝ, ∀ k : ℕ, ‖u k‖ ≤ C := by
  let boundFun : (Fin s → ℂ) → ℝ := fun v ↦
    1 + ∑ m ∈ Finset.range Q.natDegree, ‖MvPolynomial.eval v (Q.coeff m)‖
  have hterm : ∀ m ∈ Finset.range Q.natDegree,
      Continuous (fun v : Fin s → ℂ ↦ ‖MvPolynomial.eval v (Q.coeff m)‖) := fun m _ ↦
    (continuous_mvPolynomial_eval (Q.coeff m)).norm
  have hbf_cont : Continuous boundFun := by
    have hsum : Continuous (fun v : Fin s → ℂ ↦
        ∑ m ∈ Finset.range Q.natDegree, ‖MvPolynomial.eval v (Q.coeff m)‖) := by
      fun_prop
    exact continuous_const.add hsum
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (boundFun ∘ w)
    (hbf_cont.continuousAt.tendsto.comp hw)).subset_closedBall 0
  refine ⟨C, fun k ↦ ?_⟩
  have hmon_k : (Q.map (MvPolynomial.eval (w k))).Monic := hQ.map _
  have hdeg_le : (Q.map (MvPolynomial.eval (w k))).natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_map_le
  have hle1 := norm_root_le_of_monic hmon_k (hu k)
  have hle2 : 1 + ∑ m ∈ Finset.range (Q.map (MvPolynomial.eval (w k))).natDegree,
        ‖(Q.map (MvPolynomial.eval (w k))).coeff m‖ ≤ boundFun (w k) := by
    simp only [boundFun, Polynomial.coeff_map]
    gcongr
  have hmem_ball : boundFun (w k) ∈ Metric.closedBall (0 : ℝ) C := hC ⟨k, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hmem_ball
  exact (hle1.trans hle2).trans ((le_abs_self _).trans hmem_ball)

/-- On any Zariski-irreducible Zariski-closed variety `Z ⊆ (σ → ℂ)` (`σ` finite), the principal
Zariski-open subset `Z ∩ {x | MvPolynomial.eval x g ≠ 0}` is Euclidean-dense in `Z` whenever
`g ∉ MvPolynomial.vanishingIdeal ℂ Z`. -/
theorem subset_euclideanClosure_inter_ne_zero_of_isIrreducible_affineZariski
    {σ : Type*} [Finite σ] {Z : Set (σ → ℂ)}
    (hZclosed : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) Z)
    (hZirr : @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) Z)
    {g : MvPolynomial σ ℂ} (hg : g ∉ MvPolynomial.vanishingIdeal ℂ Z) :
    Z ⊆ closure (Z ∩ {x : σ → ℂ | MvPolynomial.eval x g ≠ 0}) := by
  classical
  cases nonempty_fintype σ
  intro z₀ hz₀
  -- Step 1: Apply Noether normalization to the coordinate domain `ℂ[X_σ] / I(Z)`.
  let P : Ideal (MvPolynomial σ ℂ) := MvPolynomial.vanishingIdeal ℂ Z
  have _ : P.IsPrime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mp hZirr
  have hZ_eq : MvPolynomial.zeroLocus ℂ P = Z := by
    rw [← MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_iff_zariskiClosure.mp hZclosed
  have hz₀P : z₀ ∈ MvPolynomial.zeroLocus ℂ P := hZ_eq.symm ▸ hz₀
  let A := MvPolynomial σ ℂ ⧸ P
  have _ : Algebra.FiniteType ℂ A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P)
  obtain ⟨s, φ, hφ_inj, hφ_int⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin s) ℂ
  let _ : Algebra B A := φ.toRingHom.toAlgebra
  have hInt : Algebra.IsIntegral B A := ⟨hφ_int⟩
  have _ : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hφ_inj
  have _ : Module.IsTorsionFree B A := inferInstance
  choose q hq using fun j : Fin s ↦ Ideal.Quotient.mk_surjective (I := P) (φ (MvPolynomial.X j))
  let π : (σ → ℂ) → (Fin s → ℂ) := fun z j ↦ MvPolynomial.eval z (q j)
  have hπ_cont : Continuous π :=
    continuous_pi fun j ↦ continuous_mvPolynomial_eval (q j)
  let w₀ : Fin s → ℂ := π z₀
  -- Step 2: Separate `z₀` from the other points in its finite fiber `F = π⁻¹(w₀) ∩ Z`.
  choose Pcoord hPcoord_monic hPcoord_eval using fun i : σ ↦
    hφ_int (Ideal.Quotient.mk P (MvPolynomial.X i))
  have hcoord_root : ∀ {z : σ → ℂ}, z ∈ MvPolynomial.zeroLocus ℂ P → ∀ i : σ,
      ((Pcoord i).map (MvPolynomial.eval (π z))).eval (z i) = 0 := by
    intro z hz i
    simpa using eval_poly_map_eq_zero_of_eval₂_eq_zero φ q hq hz (MvPolynomial.X i)
      (Pcoord i) (hPcoord_eval i)
  let F : Set (σ → ℂ) := {z ∈ MvPolynomial.zeroLocus ℂ P | π z = w₀}
  have hF_fin : F.Finite := by
    refine (Set.Finite.pi fun i : σ ↦
      (((Pcoord i).map (MvPolynomial.eval w₀)).roots.toFinset).finite_toSet).subset ?_
    intro z ⟨hzP, hzπ⟩ i _
    have hmon : ((Pcoord i).map (MvPolynomial.eval w₀)).Monic :=
      (hPcoord_monic i).map (MvPolynomial.eval w₀)
    have hrt : ((Pcoord i).map (MvPolynomial.eval w₀)).eval (z i) = 0 :=
      hzπ ▸ hcoord_root hzP i
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hmon.ne_zero).mpr hrt))
  obtain ⟨h, hh_z₀, hh_sep⟩ :=
    exists_separating_mvPolynomial z₀ (hF_fin.sdiff (t := {z₀}))
      (fun hmem ↦ hmem.2 rfl)
  let hbar : A := Ideal.Quotient.mk P h
  have hhbar_int : IsIntegral B hbar := hInt.isIntegral hbar
  let μ : Polynomial B := minpoly B hbar
  have hμ_monic : μ.Monic := minpoly.monic hhbar_int
  have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hhbar_int
  have hμ_root_z₀ : (μ.map (MvPolynomial.eval w₀)).coeff 0 = 0 := by
    have hev := eval_poly_map_eq_zero_of_eval₂_eq_zero φ q hq hz₀P h μ (minpoly.aeval B hbar)
    rw [hh_z₀] at hev
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hev
  -- Step 3: Build `w_k → w₀` avoiding the nonzero constant term `b₀` of `minpoly B ḡ`.
  let gbar : A := Ideal.Quotient.mk P g
  have hgbar_ne : gbar ≠ 0 :=
    fun h0 ↦ hg ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hgbar_int : IsIntegral B gbar := hInt.isIntegral gbar
  let ν : Polynomial B := minpoly B gbar
  let b₀ : B := ν.coeff 0
  have hb₀_ne : b₀ ≠ 0 :=
    minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors hgbar_int
      (mem_nonZeroDivisors_of_ne_zero hgbar_ne)
  have hw_ex : ∀ k : ℕ, ∃ w ∈ Metric.ball w₀ (1 / ((k : ℝ) + 1)),
      MvPolynomial.eval w b₀ ≠ 0 :=
    fun k ↦ exists_eval_ne_zero_in_ball hb₀_ne w₀ (by positivity)
  choose w hw_ball hw_b₀ using hw_ex
  have hw_lim : Filter.Tendsto w Filter.atTop (nhds w₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ (hw_ball k).trans (lt_of_le_of_lt ?_ hN)⟩
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hle : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact one_div_le_one_div_of_le hpos hle
  -- Step 4: Pick minimal-modulus roots `r_k → 0` of `μ(w_k)` and lift `(w_k, r_k)` to `z_k ∈ Z_g`.
  have hr_ex : ∀ k : ℕ, ∃ r : ℂ,
      ((μ.map (MvPolynomial.eval (w k))).eval r = 0) ∧
        ‖r‖ ^ μ.natDegree ≤ ‖MvPolynomial.eval (w k) (μ.coeff 0)‖ := by
    intro k
    have hmon_k : (μ.map (MvPolynomial.eval (w k))).Monic := hμ_monic.map _
    have hdeg_k : (μ.map (MvPolynomial.eval (w k))).natDegree = μ.natDegree :=
      hμ_monic.natDegree_map _
    obtain ⟨r, hr_eval, hr_bound⟩ :=
      exists_root_norm_pow_le_norm_coeff_zero hmon_k (hdeg_k ▸ hμ_pos)
    rw [hdeg_k, Polynomial.coeff_map] at hr_bound
    exact ⟨r, hr_eval, hr_bound⟩
  choose r hr_root hr_bound using hr_ex
  have hr_lim : Filter.Tendsto r Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_norm_pow_le hr_bound ?_
    have hc_cont : Continuous (fun u : Fin s → ℂ ↦ ‖MvPolynomial.eval u (μ.coeff 0)‖) :=
      (continuous_mvPolynomial_eval (μ.coeff 0)).norm
    have hc_w₀ : ‖MvPolynomial.eval w₀ (μ.coeff 0)‖ = 0 := by
      have h0 : MvPolynomial.eval w₀ (μ.coeff 0) = 0 := by
        simpa [Polynomial.coeff_map] using hμ_root_z₀
      simp [h0]
    simpa [Function.comp_def, hc_w₀] using hc_cont.continuousAt.tendsto.comp hw_lim
  have hz_ex : ∀ k : ℕ, ∃ z ∈ MvPolynomial.zeroLocus ℂ P,
      (∀ j, MvPolynomial.eval z (q j) = w k j) ∧ MvPolynomial.eval z h = r k :=
    fun k ↦ exists_point_zeroLocus_of_root_minpoly φ hφ_inj hφ_int q hq h (w k) (r k) (hr_root k)
  choose z hzP hz_π hz_h using hz_ex
  have hz_π_eq : ∀ k, π (z k) = w k := fun k ↦ funext (hz_π k)
  have hz_mem_open : ∀ k, z k ∈ Z ∩ {x : σ → ℂ | MvPolynomial.eval x g ≠ 0} := fun k ↦
    ⟨hZ_eq ▸ hzP k,
      eval_ne_zero_of_eval₂_eq_zero_of_coeff_zero_ne_zero φ q hq g ν (minpoly.aeval B gbar) (hzP k)
        (by rw [show (fun j ↦ MvPolynomial.eval (z k) (q j)) = w k from hz_π_eq k]; exact hw_b₀ k)⟩
  -- Step 5: Bound `z_k` uniformly by the Cauchy root bound and extract a convergent subsequence.
  have hcoord_bdd : ∀ i : σ, ∃ C : ℝ, ∀ k : ℕ, ‖z k i‖ ≤ C := fun i ↦
    exists_norm_bound_of_monic_tendsto (hPcoord_monic i) hw_lim fun k ↦ by
      rw [← hz_π_eq k]
      exact hcoord_root (hzP k) i
  choose Ccoord hCcoord using hcoord_bdd
  let R : ℝ := ∑ i : σ, max 0 (Ccoord i)
  have hz_in_ball : ∀ k : ℕ, z k ∈ Metric.closedBall (0 : σ → ℂ) R := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun i _ ↦ le_max_left 0 (Ccoord i))]
    intro i
    exact (hCcoord i k).trans
      ((le_max_right 0 (Ccoord i)).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (Ccoord j)) (Finset.mem_univ i)))
  obtain ⟨zStar, _, φsub, hφsub_mono, hφsub_lim⟩ :=
    (isCompact_closedBall (0 : σ → ℂ) R).tendsto_subseq hz_in_ball
  -- Step 6: Identify the subsequential limit `zStar = z₀` via continuity of `π` and `h`.
  have hzStar_Z : zStar ∈ Z :=
    (isClosed_of_isClosed_affineZariski hZclosed).mem_of_tendsto hφsub_lim
      (Filter.Eventually.of_forall fun m ↦ (hz_mem_open (φsub m)).1)
  have hzStar_π : π zStar = w₀ := by
    have h1 : Filter.Tendsto (π ∘ z ∘ φsub) Filter.atTop (nhds (π zStar)) :=
      hπ_cont.continuousAt.tendsto.comp hφsub_lim
    have h2 : Filter.Tendsto (π ∘ z ∘ φsub) Filter.atTop (nhds w₀) := by
      have heq : (π ∘ z ∘ φsub) = (w ∘ φsub) := funext fun m ↦ hz_π_eq (φsub m)
      rw [heq]
      exact hw_lim.comp hφsub_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hzStar_h : MvPolynomial.eval zStar h = 0 := by
    have h1 : Filter.Tendsto ((fun u ↦ MvPolynomial.eval u h) ∘ z ∘ φsub) Filter.atTop
        (nhds (MvPolynomial.eval zStar h)) :=
      (continuous_mvPolynomial_eval h).continuousAt.tendsto.comp hφsub_lim
    have h2 : Filter.Tendsto ((fun u ↦ MvPolynomial.eval u h) ∘ z ∘ φsub) Filter.atTop
        (nhds 0) := by
      have heq : ((fun u ↦ MvPolynomial.eval u h) ∘ z ∘ φsub) = (r ∘ φsub) :=
        funext fun m ↦ hz_h (φsub m)
      rw [heq]
      exact hr_lim.comp hφsub_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hzStar_eq : zStar = z₀ := by
    by_contra hne
    exact hh_sep zStar ⟨⟨hZ_eq.symm ▸ hzStar_Z, hzStar_π⟩, hne⟩ hzStar_h
  rw [← hzStar_eq]
  exact mem_closure_of_tendsto hφsub_lim
    (Filter.Eventually.of_forall fun m ↦ hz_mem_open (φsub m))

/-- Every nonempty Zariski-open subset `Z ∩ U` of an irreducible Zariski-closed variety
`Z ⊆ (σ → ℂ)` (`σ` finite) has Euclidean closure equal to `Z`. -/
theorem euclideanClosure_inter_open_eq_of_isIrreducible_affineZariski
    {σ : Type*} [Finite σ] {Z U : Set (σ → ℂ)}
    (hZclosed : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) Z)
    (hZirr : @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) Z)
    (hUopen : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U)
    (hne : (Z ∩ U).Nonempty) :
    closure (Z ∩ U) = Z := by
  refine Subset.antisymm
    (closure_minimal inter_subset_left (isClosed_of_isClosed_affineZariski hZclosed)) ?_
  obtain ⟨x₀, hx₀Z, hx₀U⟩ := hne
  obtain ⟨I, hI⟩ := isOpen_affineZariski_iff.mp hUopen
  have hx₀_not : x₀ ∉ MvPolynomial.zeroLocus ℂ I := by
    rw [hI]
    exact not_not.mpr hx₀U
  rw [MvPolynomial.mem_zeroLocus_iff] at hx₀_not
  push Not at hx₀_not
  obtain ⟨g, hgI, hgx₀⟩ := hx₀_not
  have hg_not_van : g ∉ MvPolynomial.vanishingIdeal ℂ Z :=
    fun hgZ ↦ hgx₀ (hgZ x₀ hx₀Z)
  have hsub : Z ∩ {x : σ → ℂ | MvPolynomial.eval x g ≠ 0} ⊆ Z ∩ U := by
    rintro x ⟨hxZ, hgx⟩
    refine ⟨hxZ, ?_⟩
    by_contra hxU
    have hx_zero : x ∈ MvPolynomial.zeroLocus ℂ I := hI.symm ▸ hxU
    exact hgx (by simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq] using hx_zero g hgI)
  exact (subset_euclideanClosure_inter_ne_zero_of_isIrreducible_affineZariski
    hZclosed hZirr hg_not_van).trans (closure_mono hsub)

end IrreducibleDensityHelpers

/-! ### Complex analytic refinement and constructible closure/openness/closedness -/

section AnalyticRefinement

private lemma isConstructible_sdiff_sup_induction {X : Type*} [TopologicalSpace X]
    {P : Set X → Prop}
    (h_sdiff : ∀ U V : Set X, IsOpen U → IsOpen V → P (U \ V))
    (h_union : ∀ s t : Set X, P s → P t → P (s ∪ t))
    {E : Set X} (hE : Topology.IsConstructible E) : P E := by
  induction E, hE using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ hs _ ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun _ hs _ ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV => exact h_sdiff U V hU.1 hV.1
  | sup s _ t _ ihs iht => exact h_union s t ihs iht

private lemma exists_irreducible_cover_affineZariski {σ : Type*} [Finite σ]
    {Z : Set (σ → ℂ)} (hZ : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) Z) :
    ∃ S : Set (Set (σ → ℂ)), S.Finite ∧
      (∀ T ∈ S, @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) T) ∧
      (∀ T ∈ S, @IsIrreducible (σ → ℂ) (affineZariskiTopology ℂ σ) T) ∧
      Z = ⋃₀ S := by
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  exact NoetherianSpace.exists_finite_set_isClosed_irreducible hZ

private lemma zariskiClosure_biUnion_subset {σ : Type*} {S : Set (Set (σ → ℂ))}
    (hSfin : S.Finite) (f : Set (σ → ℂ) → Set (σ → ℂ)) :
    MvPolynomial.zariskiClosure ℂ (⋃ T ∈ S, f T) ⊆
      ⋃ T ∈ S, MvPolynomial.zariskiClosure ℂ (f T) := by
  let _ : TopologicalSpace (σ → ℂ) := affineZariskiTopology ℂ σ
  rw [← closure_affineZariski_eq_zariskiClosure]
  refine closure_minimal (fun y hy ↦ ?_) (hSfin.isClosed_biUnion fun T _ ↦ ?_)
  · obtain ⟨T, hTS, hyT⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨T, hTS, ?_⟩
    rw [← closure_affineZariski_eq_zariskiClosure]
    exact subset_closure hyT
  · rw [← closure_affineZariski_eq_zariskiClosure]
    exact isClosed_closure

private lemma zariskiClosure_inter_open_subset_euclideanClosure {σ : Type*} [Finite σ]
    {Z U : Set (σ → ℂ)} (hZclosed : @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) Z)
    (hUopen : @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U) :
    MvPolynomial.zariskiClosure ℂ (Z ∩ U) ⊆ closure (Z ∩ U) := by
  obtain ⟨S, hSfin, hSclosed, hSirr, rfl⟩ := exists_irreducible_cover_affineZariski hZclosed
  intro x hx
  have hcov : (⋃₀ S) ∩ U = ⋃ T ∈ S, (T ∩ U) := by
    ext y
    simp only [mem_inter_iff, mem_sUnion, mem_iUnion, exists_prop]
    exact ⟨fun ⟨⟨T, hTS, hyT⟩, hyU⟩ ↦ ⟨T, hTS, hyT, hyU⟩,
      fun ⟨T, hTS, hyT, hyU⟩ ↦ ⟨⟨T, hTS, hyT⟩, hyU⟩⟩
  have hzar_le := zariskiClosure_biUnion_subset hSfin (fun T ↦ T ∩ U)
  rw [← hcov] at hzar_le
  obtain ⟨T, hTS, hxT⟩ := Set.mem_iUnion₂.mp (hzar_le hx)
  by_cases hne : (T ∩ U).Nonempty
  · have hT_zar : MvPolynomial.zariskiClosure ℂ (T ∩ U) ⊆ T :=
      calc MvPolynomial.zariskiClosure ℂ (T ∩ U)
          ⊆ MvPolynomial.zariskiClosure ℂ T :=
            (MvPolynomial.zariskiClosure ℂ).monotone inter_subset_left
        _ = T := isClosed_affineZariski_iff_zariskiClosure.mp (hSclosed T hTS)
    have hx_in_T : x ∈ T := hT_zar hxT
    rw [← euclideanClosure_inter_open_eq_of_isIrreducible_affineZariski
      (hSclosed T hTS) (hSirr T hTS) hUopen hne] at hx_in_T
    exact closure_mono (inter_subset_inter_left U (Set.subset_sUnion_of_mem hTS)) hx_in_T
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, MvPolynomial.zariskiClosure_empty] at hxT
    exact False.elim hxT

private lemma zariskiClosure_subset_euclideanClosure_of_isConstructible {σ : Type*} [Finite σ]
    {E : Set (σ → ℂ)}
    (hE : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E) :
    MvPolynomial.zariskiClosure ℂ E ⊆ closure E := by
  refine @isConstructible_sdiff_sup_induction (σ → ℂ) (affineZariskiTopology ℂ σ)
    (fun s ↦ MvPolynomial.zariskiClosure ℂ s ⊆ closure s) ?_ ?_ E hE
  · intro U V hU hV
    have heq : U \ V = Vᶜ ∩ U := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.2, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1⟩⟩
    rw [heq]
    exact zariskiClosure_inter_open_subset_euclideanClosure
      (@IsOpen.isClosed_compl _ (affineZariskiTopology ℂ σ) V hV) hU
  · intro s t ihs iht
    rw [MvPolynomial.zariskiClosure_union, closure_union]
    exact union_subset_union ihs iht

/-- For any finite coordinate index type `σ`, the Euclidean product topology on `σ → ℂ` is an
analytic refinement (`Topology.IsAnalyticRefinement`) of
`AlgebraicGeometry.affineZariskiTopology ℂ σ`. -/
theorem isAnalyticRefinement_affineZariski_complex (σ : Type*) [Finite σ] :
    Topology.IsAnalyticRefinement (affineZariskiTopology ℂ σ) inferInstance := by
  rw [Topology.isAnalyticRefinement_iff]
  refine ⟨topologicalSpace_le_affineZariskiTopology ℂ σ, fun E hE ↦ ?_⟩
  rw [closure_affineZariski_eq_zariskiClosure]
  have hE_cons : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E :=
    (@Topology.isTopConstructible_iff_isConstructible (σ → ℂ) (affineZariskiTopology ℂ σ)
      instNoetherianSpaceAffineZariski E).mp hE
  exact Subset.antisymm
    (zariskiClosure_subset_euclideanClosure_of_isConstructible hE_cons)
    (closure_subset_zariskiClosure E)

/-- For any finite coordinate index type `σ` and any Zariski-topologically constructible subset
`E ⊆ (σ → ℂ)`, the Euclidean closure `closure E` equals `MvPolynomial.zariskiClosure ℂ E`. -/
theorem euclideanClosure_eq_zariskiClosure_of_isTopConstructible {σ : Type*} [Finite σ]
    {E : Set (σ → ℂ)}
    (hE : @Topology.IsTopConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E) :
    closure E = MvPolynomial.zariskiClosure ℂ E := by
  rw [← closure_affineZariski_eq_zariskiClosure]
  exact ((isAnalyticRefinement_affineZariski_complex σ).closure_eq hE).symm

/-- For any finite coordinate index type `σ` and any Zariski-constructible subset `E ⊆ (σ → ℂ)`,
the Euclidean closure `closure E` equals `MvPolynomial.zariskiClosure ℂ E`. -/
theorem euclideanClosure_eq_zariskiClosure_of_isConstructible {σ : Type*} [Finite σ]
    {E : Set (σ → ℂ)}
    (hE : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E) :
    closure E = MvPolynomial.zariskiClosure ℂ E :=
  euclideanClosure_eq_zariskiClosure_of_isTopConstructible
    (@Topology.IsConstructible.isTopConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E hE)

/-- Every Zariski-constructible subset `E ⊆ (σ → ℂ)` (`σ` finite) that is closed in the Euclidean
product topology is closed in `AlgebraicGeometry.affineZariskiTopology ℂ σ`. -/
theorem isClosed_affineZariski_of_isConstructible_of_isClosed {σ : Type*} [Finite σ]
    {E : Set (σ → ℂ)}
    (hE : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E)
    (hclosed : IsClosed E) :
    @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) E := by
  rw [isClosed_affineZariski_iff_zariskiClosure,
    ← euclideanClosure_eq_zariskiClosure_of_isConstructible hE]
  exact hclosed.closure_eq

/-- A Zariski-constructible subset `E ⊆ (σ → ℂ)` (`σ` finite) is Zariski-closed if and only if it
is closed in the Euclidean product topology. -/
theorem isClosed_affineZariski_iff_isClosed_of_isConstructible {σ : Type*} [Finite σ]
    {E : Set (σ → ℂ)}
    (hE : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E) :
    @IsClosed (σ → ℂ) (affineZariskiTopology ℂ σ) E ↔ IsClosed E :=
  ⟨isClosed_of_isClosed_affineZariski,
    isClosed_affineZariski_of_isConstructible_of_isClosed hE⟩

/-- Every Zariski-constructible subset `U ⊆ (σ → ℂ)` (`σ` finite) that is open in the Euclidean
product topology is open in `AlgebraicGeometry.affineZariskiTopology ℂ σ`. -/
theorem isOpen_affineZariski_of_isConstructible_of_isOpen {σ : Type*} [Finite σ]
    {U : Set (σ → ℂ)}
    (hU : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) U)
    (hopen : IsOpen U) :
    @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U := by
  have href := isAnalyticRefinement_affineZariski_complex σ
  exact href.isOpen_zariski_of_isConstructible_of_isOpen_analytic hU hopen

/-- A Zariski-constructible subset `U ⊆ (σ → ℂ)` (`σ` finite) is Zariski-open if and only if it is
open in the Euclidean product topology. -/
theorem isOpen_affineZariski_iff_isOpen_of_isConstructible {σ : Type*} [Finite σ]
    {U : Set (σ → ℂ)}
    (hU : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) U) :
    @IsOpen (σ → ℂ) (affineZariskiTopology ℂ σ) U ↔ IsOpen U :=
  ⟨isOpen_of_isOpen_affineZariski, isOpen_affineZariski_of_isConstructible_of_isOpen hU⟩

/-- A Zariski-constructible subset `E ⊆ (σ → ℂ)` (`σ` finite) is dense in the Euclidean product
topology if and only if it is dense in `AlgebraicGeometry.affineZariskiTopology ℂ σ`. -/
theorem dense_iff_dense_affineZariski_of_isConstructible {σ : Type*} [Finite σ]
    {E : Set (σ → ℂ)}
    (hE : @Topology.IsConstructible (σ → ℂ) (affineZariskiTopology ℂ σ) E) :
    Dense E ↔ @Dense (σ → ℂ) (affineZariskiTopology ℂ σ) E := by
  rw [dense_iff_closure_eq, dense_affineZariski_iff_zariskiClosure_eq_univ,
    euclideanClosure_eq_zariskiClosure_of_isConstructible hE]

end AnalyticRefinement

/-! ### Positive and sharpness witnesses -/

section SharpnessWitnesses

/-- Positive witness on `Fin 1 → ℂ`: the punctured complex line `{x : Fin 1 → ℂ | x 0 ≠ 0}` is
both Zariski-open and Euclidean-dense in `Fin 1 → ℂ`. -/
theorem isOpen_affineZariski_and_dense_ne_zero_finOne_complex :
    @IsOpen (Fin 1 → ℂ) (affineZariskiTopology ℂ (Fin 1)) {x : Fin 1 → ℂ | x 0 ≠ 0} ∧
      Dense {x : Fin 1 → ℂ | x 0 ≠ 0} := by
  have hopen : @IsOpen (Fin 1 → ℂ) (affineZariskiTopology ℂ (Fin 1))
      {x : Fin 1 → ℂ | x 0 ≠ 0} := by
    rw [isOpen_affineZariski_iff]
    refine ⟨Ideal.span {MvPolynomial.X 0}, ?_⟩
    ext x
    simp [MvPolynomial.zeroLocus_span]
  refine ⟨hopen, ?_⟩
  rw [dense_iff_dense_affineZariski_of_isConstructible
    (isConstructible_affineZariski_of_isOpen hopen)]
  refine dense_affineZariski_of_vanishingIdeal_eq_bot (eq_bot_iff.mpr fun p hp ↦ ?_)
  rw [Ideal.mem_bot]
  have hmul_van : p * MvPolynomial.X 0 ∈
      MvPolynomial.vanishingIdeal ℂ (Set.univ : Set (Fin 1 → ℂ)) := by
    intro x _
    by_cases hx0 : x 0 = 0
    · simp [hx0]
    · rw [map_mul, hp x hx0, zero_mul]
  rw [MvPolynomial.vanishingIdeal_univ, Ideal.mem_bot] at hmul_van
  exact (mul_eq_zero.mp hmul_van).resolve_right (MvPolynomial.X_ne_zero 0)

/-- Constructibility sharpness on `Fin 1 → ℝ`: the closed ray `{x : Fin 1 → ℝ | 0 ≤ x 0}` is
Euclidean-closed yet not closed in `AlgebraicGeometry.affineZariskiTopology ℝ (Fin 1)`. -/
theorem not_isClosed_affineZariski_nonneg_finOne_real :
    IsClosed {x : Fin 1 → ℝ | 0 ≤ x 0} ∧
      ¬ @IsClosed (Fin 1 → ℝ) (affineZariskiTopology ℝ (Fin 1)) {x : Fin 1 → ℝ | 0 ≤ x 0} := by
  refine ⟨isClosed_le continuous_const (continuous_apply 0), fun hcl ↦ ?_⟩
  have heq : MvPolynomial.zariskiClosure ℝ {x : Fin 1 → ℝ | 0 ≤ x 0} =
      {x : Fin 1 → ℝ | 0 ≤ x 0} :=
    isClosed_affineZariski_iff_zariskiClosure.mp hcl
  have huniv : MvPolynomial.zariskiClosure ℝ {x : Fin 1 → ℝ | 0 ≤ x 0} = Set.univ := by
    have hset : {x : Fin 1 → ℝ | 0 ≤ x 0} = {x : Fin 1 → ℝ | ∀ i, 0 ≤ x i} := by
      ext x
      exact ⟨fun hx i ↦ Subsingleton.elim i 0 ▸ hx, fun hx ↦ hx 0⟩
    rw [hset]
    exact MvPolynomial.zariskiClosure_nonnegOrthant_eq_univ
  rw [huniv] at heq
  have hmem : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ (Set.univ : Set (Fin 1 → ℝ)) := mem_univ _
  rw [heq] at hmem
  norm_num at hmem

/-- Constructibility sharpness on `Fin 1 → ℂ`: the closed half-plane
`{z : Fin 1 → ℂ | 0 ≤ (z 0).re}` is Euclidean-closed yet not closed in
`AlgebraicGeometry.affineZariskiTopology ℂ (Fin 1)` (showing that the Zariski-constructibility
hypothesis in `isClosed_affineZariski_of_isConstructible_of_isClosed` cannot be omitted). -/
theorem not_isClosed_affineZariski_nonnegRe_finOne_complex :
    IsClosed {z : Fin 1 → ℂ | 0 ≤ (z 0).re} ∧
      ¬ @IsClosed (Fin 1 → ℂ) (affineZariskiTopology ℂ (Fin 1))
        {z : Fin 1 → ℂ | 0 ≤ (z 0).re} := by
  have hre_cont : Continuous (fun z : Fin 1 → ℂ ↦ (z 0).re) :=
    Complex.continuous_re.comp (continuous_apply 0)
  refine ⟨isClosed_le continuous_const hre_cont, fun hcl ↦ ?_⟩
  have hint : (interior {z : Fin 1 → ℂ | 0 ≤ (z 0).re}).Nonempty := by
    refine ⟨fun _ ↦ (1 : ℂ), mem_interior.mpr ⟨{z : Fin 1 → ℂ | 0 < (z 0).re},
      fun z (hz : 0 < (z 0).re) ↦ le_of_lt hz, isOpen_lt continuous_const hre_cont, ?_⟩⟩
    simp
  have huniv := MvPolynomial.zariskiClosure_eq_univ_of_nonempty_interior (k := ℂ) hint
  rw [isClosed_affineZariski_iff_zariskiClosure.mp hcl] at huniv
  have hmem : (fun _ : Fin 1 ↦ (-1 : ℂ)) ∈ (Set.univ : Set (Fin 1 → ℂ)) := mem_univ _
  rw [← huniv] at hmem
  norm_num at hmem

private lemma eval_acnodeParam_eq_of_eq (p : MvPolynomial (Fin 2) ℝ) (z : ℂ) (x : Fin 2 → ℝ)
    (hx0 : z ^ 2 + 1 = algebraMap ℝ ℂ (x 0))
    (hx1 : z * (z ^ 2 + 1) = algebraMap ℝ ℂ (x 1)) :
    (MvPolynomial.aeval ![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)]
      (MvPolynomial.map (algebraMap ℝ ℂ) p)).eval z =
      algebraMap ℝ ℂ (MvPolynomial.aeval x p) := by
  let lhs : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    ((Polynomial.evalRingHom z).comp
      (MvPolynomial.aeval
        ![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)]).toRingHom).comp
      (MvPolynomial.map (algebraMap ℝ ℂ))
  let rhs : MvPolynomial (Fin 2) ℝ →+* ℂ :=
    (algebraMap ℝ ℂ).comp (MvPolynomial.aeval x).toRingHom
  have hlhs_eq : lhs = rhs := by
    ext i
    · simp [lhs, rhs]
    · fin_cases i
      · simpa [lhs, rhs] using hx0
      · simpa [lhs, rhs] using hx1
  exact DFunLike.congr_fun hlhs_eq p

/-- Algebraic-closedness sharpness on `Fin 2 → ℝ`: the punctured real acnode cubic
`E = {x : Fin 2 → ℝ | x 1 ^ 2 = x 0 ^ 2 * (x 0 - 1) ∧ x 0 ≠ 0}` is Zariski-constructible and
Euclidean-closed, yet not Zariski-closed (its Zariski closure contains the isolated node `0`). -/
theorem exists_isConstructible_isClosed_not_isClosed_affineZariski_real_finTwo :
    ∃ E : Set (Fin 2 → ℝ),
      @Topology.IsConstructible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) E ∧
      IsClosed E ∧
      ¬ @IsClosed (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) E := by
  -- Step 1: Exhibit `E` as Zariski-constructible (cubic hypersurface minus the line `x₀ = 0`).
  let f : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - 1)
  let E : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 1 ^ 2 = x 0 ^ 2 * (x 0 - 1) ∧ x 0 ≠ 0}
  have hE_eq : E = MvPolynomial.zeroLocus ℝ (Ideal.span {f}) ∩
      {x : Fin 2 → ℝ | x 0 ≠ 0} := by
    ext x
    simp [E, f, MvPolynomial.zeroLocus_span, sub_eq_zero]
  have hopen_x0 : @IsOpen (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2))
      {x : Fin 2 → ℝ | x 0 ≠ 0} := by
    rw [isOpen_affineZariski_iff]
    refine ⟨Ideal.span {MvPolynomial.X 0}, ?_⟩
    ext x
    simp [MvPolynomial.zeroLocus_span]
  have hE_cons : @Topology.IsConstructible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) E := by
    rw [hE_eq]
    exact @Topology.IsConstructible.inter _ (affineZariskiTopology ℝ (Fin 2)) _ _
      (isConstructible_affineZariski_of_isClosed
        (isClosed_affineZariski_zeroLocus (Ideal.span {f})))
      (isConstructible_affineZariski_of_isOpen hopen_x0)
  -- Step 2: Show `E` is Euclidean-closed because `x₀ ≠ 0` on the cubic forces `1 ≤ x₀`.
  have hE_eucl_eq : E = {x : Fin 2 → ℝ | x 1 ^ 2 = x 0 ^ 2 * (x 0 - 1) ∧ 1 ≤ x 0} := by
    ext x
    refine ⟨fun ⟨heq, hne⟩ ↦ ⟨heq, ?_⟩, fun ⟨heq, hle⟩ ↦ ⟨heq, by linarith⟩⟩
    nlinarith [sq_pos_of_ne_zero hne, sq_nonneg (x 1)]
  have hE_closed : IsClosed E := by
    rw [hE_eucl_eq]
    exact (isClosed_eq ((continuous_apply 1).pow 2)
      (((continuous_apply 0).pow 2).mul ((continuous_apply 0).sub continuous_const))).inter
      (isClosed_le continuous_const (continuous_apply 0))
  -- Step 3: Show `0 ∈ zariskiClosure ℝ E` via the complex curve `t ↦ (t² + 1, t(t² + 1))`.
  refine ⟨E, hE_cons, hE_closed, fun hE_zar ↦ ?_⟩
  have h0_mem : (0 : Fin 2 → ℝ) ∈ MvPolynomial.zariskiClosure ℝ E := by
    rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    let pC : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (algebraMap ℝ ℂ) p
    let q : Polynomial ℂ :=
      MvPolynomial.aeval ![Polynomial.X ^ 2 + 1, Polynomial.X * (Polynomial.X ^ 2 + 1)] pC
    have hq_real : ∀ t : ℝ, q.IsRoot (t : ℂ) := by
      intro t
      have ht_mem : ![t ^ 2 + 1, t * (t ^ 2 + 1)] ∈ E := by
        refine ⟨?_, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        · simp only [Matrix.cons_val_zero]
          positivity
      have hp_t : MvPolynomial.aeval ![t ^ 2 + 1, t * (t ^ 2 + 1)] p = 0 := hp _ ht_mem
      have hev := eval_acnodeParam_eq_of_eq p (t : ℂ) ![t ^ 2 + 1, t * (t ^ 2 + 1)]
        (by simp) (by simp)
      change q.eval (t : ℂ) = 0
      rw [hev, hp_t, map_zero]
    have hq_zero : q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot q ?_
      refine (Set.infinite_univ.image (f := (Complex.ofReal : ℝ → ℂ)) fun t₁ _ t₂ _ heq ↦
        Complex.ofReal_injective heq).mono ?_
      rintro z ⟨t, _, rfl⟩
      exact hq_real t
    have hI := eval_acnodeParam_eq_of_eq p Complex.I (0 : Fin 2 → ℝ)
      (by simp [Complex.I_sq]) (by simp [Complex.I_sq])
    have h0C : algebraMap ℝ ℂ (MvPolynomial.aeval (0 : Fin 2 → ℝ) p) = 0 := by
      rw [← hI]
      change q.eval Complex.I = 0
      rw [hq_zero, Polynomial.eval_zero]
    exact Complex.ofReal_injective (by simpa using h0C)
  rw [isClosed_affineZariski_iff_zariskiClosure.mp hE_zar] at h0_mem
  exact h0_mem.2 rfl

/-- Over `ℝ`, the Euclidean product topology on `Fin 2 → ℝ` is **not** an analytic refinement of
`AlgebraicGeometry.affineZariskiTopology ℝ (Fin 2)`, showing that algebraic closedness of `ℂ` in
`isAnalyticRefinement_affineZariski_complex` cannot be dropped. -/
theorem not_isAnalyticRefinement_affineZariski_real_finTwo :
    ¬ Topology.IsAnalyticRefinement (affineZariskiTopology ℝ (Fin 2)) inferInstance := by
  intro href
  obtain ⟨E, hE_cons, hE_closed, hE_not_zar⟩ :=
    exists_isConstructible_isClosed_not_isClosed_affineZariski_real_finTwo
  have hE_compl_cons :
      @Topology.IsConstructible (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) Eᶜ :=
    @Topology.IsConstructible.compl _ (affineZariskiTopology ℝ (Fin 2)) E hE_cons
  have hopen_zar : @IsOpen (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) Eᶜ :=
    href.isOpen_zariski_of_isConstructible_of_isOpen_analytic hE_compl_cons hE_closed.isOpen_compl
  have hcl_zar : @IsClosed (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) Eᶜᶜ :=
    @IsOpen.isClosed_compl (Fin 2 → ℝ) (affineZariskiTopology ℝ (Fin 2)) Eᶜ hopen_zar
  rw [compl_compl] at hcl_zar
  exact hE_not_zar hcl_zar

end SharpnessWitnesses

end AlgebraicGeometry
