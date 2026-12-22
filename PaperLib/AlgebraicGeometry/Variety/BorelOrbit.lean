/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat

/-!
# Affine Orbit Closures, Parametrized Curves, and Borel Non-Degeneration Criteria

Built on `PaperLib.AlgebraicGeometry.Variety.AffineZariski`, this module develops algebraic
degeneration, Zariski irreducibility, projective-line (`ℙ¹`) elimination, Borel saturation, and
subspace openness criteria on affine point spaces `σ → K`:

1. **Parametrized polynomial, rational, and topological curve limits**: points obtained by
   evaluating polynomial or regular rational curves at `t₀` (in particular `t = 0`), as well as
   limits in topological rings along nontrivial filters, lie in `MvPolynomial.zariskiClosure`.
2. **Zariski irreducibility of polynomial and rational images**: polynomial maps are Zariski
   continuous, nonempty Zariski-open subsets of `τ → K` (over infinite fields) are Zariski
   irreducible, and regular rational images of Zariski-irreducible sets are Zariski irreducible
   (hence their Zariski closures are closed and irreducible).
3. **Projective-line (`ℙ¹`) elimination and `GL₂` Borel non-degeneration**: over an algebraically
   closed field `K`, the projection of a closed cone defined by polynomials homogeneous in
   `(u₀, u₁) ∈ K² \ {0}` is Zariski closed in `σ → K`. Combined with the Bruhat decomposition of
   `GL (Fin 2) K` and stability under the upper-triangular (or lower-triangular) Borel subgroup,
   the `GL₂(K)`-saturation of a Borel-stable Zariski-closed set is Zariski closed.
4. **Rigidity and subspace openness helpers**: criteria showing when a `G`-orbit is Zariski open in
   a finite closed cover, when its closure is an irreducible component, and when a degeneration
   obstructs Zariski openness.

## Main declarations

* Curve and topological limits: `AlgebraicGeometry.mem_zariskiClosure_of_eval_poly`,
  `mem_zariskiClosure_of_eval_poly_zero`, `mem_zariskiClosure_of_eval_rat`,
  `mem_zariskiClosure_of_tendsto_rational`, `continuous_aeval`, `mem_zariskiClosure_of_tendsto`,
  `mem_zariskiClosure_of_tendsto_nhdsWithin`.
* Continuity and irreducibility: `AlgebraicGeometry.continuous_affineZariski_poly`,
  `isIrreducible_affineZariski_univ`, `isIrreducible_affineZariski_inter_open`,
  `isIrreducible_affineZariski_open_nonempty`, `isIrreducible_affineZariski_closure`,
  `isIrreducible_affineZariski_image_poly`, `isIrreducible_affineZariski_image_rat`.
* `ℙ¹` elimination and `GL₂` Borel non-degeneration: `isClosed_affineZariski_exists_homog_zero`,
  `lowerBorelGL2`, `bruhatShearGL2`, `gl2_bruhat_decomp`,
  `isClosed_affineZariski_gl2Action_of_borelStable`,
  `isClosed_affineZariski_gl2Action_of_lowerBorelStable`,
  `mem_gl2_orbit_of_mem_zariskiClosure_of_borelStable`.
* Subspace openness and rigidity: `not_isOpen_of_mem_zariskiClosure_disjoint`,
  `isOpen_affineZariski_subspace_of_disjoint`, `disjoint_orbit_of_closed_stable`,
  `isOpen_affineZariski_orbit_of_cover`,
  `zariskiClosure_mem_affineZariskiIrreducibleComponents_of_isOpen`.
* Witnesses: `isClosed_affineZariski_singular_finTwo_complex`,
  `not_isClosed_affineZariski_exists_homog_zero_real`, `mem_zariskiClosure_ratCurve_witness`.

## References

* Kenta Suzuki, *Geometric characterization of the group law in the Weyl group*,
  arXiv:2503.19645 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Parametrized polynomial, rational, and topological curve limits -/

section CurveLimits

private noncomputable def clearDenom {k R σ : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (P Q : σ → R) (p : MvPolynomial σ k) : R :=
  ∑ d ∈ p.support,
    algebraMap k R (p.coeff d) * ∏ i ∈ p.vars, P i ^ d i * Q i ^ (p.totalDegree - d i)

private lemma map_clearDenom {k R K σ : Type*} [Field k] [CommRing R] [Field K]
    [Algebra k R] [Algebra k K] (f : R →+* K)
    (hf : f.comp (algebraMap k R) = algebraMap k K)
    (P Q : σ → R) (p : MvPolynomial σ k) (hQ : ∀ i ∈ p.vars, f (Q i) ≠ 0) :
    f (clearDenom P Q p) =
      (∏ i ∈ p.vars, f (Q i) ^ p.totalDegree) *
        MvPolynomial.aeval (fun i ↦ f (P i) / f (Q i)) p := by
  classical
  have hle (d : σ →₀ ℕ) (hd : d ∈ p.support) (i : σ) : d i ≤ p.totalDegree := by
    have hdeg : d.sum (fun _ e ↦ e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun m ↦ m.sum fun _ e ↦ e) hd
    by_cases hi : i ∈ d.support
    · exact (Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi).trans hdeg
    · simp [show d i = 0 by simpa [Finsupp.mem_support_iff] using hi]
  rw [clearDenom, map_sum]
  have hterm (d : σ →₀ ℕ) (hd : d ∈ p.support) :
      f (algebraMap k R (p.coeff d) * ∏ i ∈ p.vars, P i ^ d i * Q i ^ (p.totalDegree - d i)) =
        (∏ i ∈ p.vars, f (Q i) ^ p.totalDegree) *
          (algebraMap k K (p.coeff d) * ∏ i ∈ p.vars, (f (P i) / f (Q i)) ^ d i) := by
    rw [map_mul, ← RingHom.comp_apply, hf, map_prod]
    have hprod : ∏ i ∈ p.vars, f (P i ^ d i * Q i ^ (p.totalDegree - d i)) =
        (∏ i ∈ p.vars, f (Q i) ^ p.totalDegree) * ∏ i ∈ p.vars, (f (P i) / f (Q i)) ^ d i := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hQi : f (Q i) ≠ 0 := hQ i hi
      have hdi : d i ≤ p.totalDegree := hle d hd i
      rw [map_mul, map_pow, map_pow, div_pow, mul_comm (f (Q i) ^ p.totalDegree)]
      have hpow : f (Q i) ^ p.totalDegree = f (Q i) ^ d i * f (Q i) ^ (p.totalDegree - d i) := by
        rw [← pow_add, Nat.add_sub_of_le hdi]
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hQi)]
    rw [hprod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hp_eq : p = ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * ∏ i ∈ p.vars, X i ^ d i := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod]; congr 1
    refine Finset.prod_subset
      (fun i hi ↦ by simp only [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨d, hd, hi⟩)
      (fun i _ hi ↦ by simp [show d i = 0 by simpa [Finsupp.mem_support_iff] using hi])
  conv_rhs => rw [hp_eq]; rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [map_mul, map_prod, map_pow]

section AlgebraicCurve

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]

/-- If a polynomial curve `t ↦ (fun i ↦ (γ i).eval t)` lies in `S` for all `t : K` outside a
finite set `F`, then its value at any `t₀ : K` lies in `MvPolynomial.zariskiClosure k S`. -/
theorem mem_zariskiClosure_of_eval_poly {S : Set (σ → K)}
    (γ : σ → Polynomial K) {F : Finset K}
    (hγ : ∀ t : K, t ∉ F → (fun i ↦ (γ i).eval t) ∈ S) (t₀ : K) :
    (fun i ↦ (γ i).eval t₀) ∈ MvPolynomial.zariskiClosure k S := by
  refine MvPolynomial.mem_zariskiClosure_iff.2 fun p hp ↦ ?_
  let q : Polynomial K := MvPolynomial.aeval γ p
  have hq (t : K) : q.eval t = MvPolynomial.aeval (fun i ↦ (γ i).eval t) p := by
    have hcomp := congrArg (· p)
      (MvPolynomial.comp_aeval (R := k) γ ((Polynomial.aeval t).restrictScalars k))
    simpa [Polynomial.coe_aeval_eq_eval] using hcomp
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q
      (F.finite_toSet.infinite_compl.mono fun t ht ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq]; exact hp _ (hγ t (by simpa using ht))
  simpa [hq0] using (hq t₀).symm

/-- Specialization of `mem_zariskiClosure_of_eval_poly` at `t₀ = 0`. -/
theorem mem_zariskiClosure_of_eval_poly_zero {S : Set (σ → K)}
    (γ : σ → Polynomial K) {F : Finset K}
    (hγ : ∀ t : K, t ∉ F → (fun i ↦ (γ i).eval t) ∈ S) :
    (fun i ↦ (γ i).eval 0) ∈ MvPolynomial.zariskiClosure k S :=
  mem_zariskiClosure_of_eval_poly γ hγ 0

/-- If a rational curve `t ↦ (fun i ↦ (P i).eval t / (Q i).eval t)` lies in `S` for all `t : K`
outside a finite set `F` and each denominator `(Q i).eval t₀` is nonzero at `t₀`, then its value at
`t₀` lies in `MvPolynomial.zariskiClosure k S`. -/
theorem mem_zariskiClosure_of_eval_rat {S : Set (σ → K)}
    (P Q : σ → Polynomial K) {t₀ : K} (hQ : ∀ i, (Q i).eval t₀ ≠ 0) {F : Finset K}
    (hPQ : ∀ t : K, t ∉ F → (fun i ↦ (P i).eval t / (Q i).eval t) ∈ S) :
    (fun i ↦ (P i).eval t₀ / (Q i).eval t₀) ∈ MvPolynomial.zariskiClosure k S := by
  classical
  refine MvPolynomial.mem_zariskiClosure_iff.2 fun p hp ↦ ?_
  let q : Polynomial K := clearDenom P Q p
  have hq_eval (t : K) (ht : ∀ i ∈ p.vars, (Q i).eval t ≠ 0) :
      q.eval t = (∏ i ∈ p.vars, (Q i).eval t ^ p.totalDegree) *
        MvPolynomial.aeval (fun i ↦ (P i).eval t / (Q i).eval t) p := by
    have hcomp :
        (Polynomial.evalRingHom t).comp (algebraMap k (Polynomial K)) = algebraMap k K := by
      ext c; simp [Algebra.algebraMap_eq_smul_one, Polynomial.single_eq_monomial]
    exact map_clearDenom (Polynomial.evalRingHom t) hcomp P Q p ht
  have hQ_ne (i : σ) : Q i ≠ 0 := fun h0 ↦ hQ i (by simp [h0])
  let F' : Finset K := F ∪ p.vars.biUnion fun i ↦ (Q i).roots.toFinset
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q
      (F'.finite_toSet.infinite_compl.mono fun t ht ↦ ?_)
    have htF' : t ∉ F' := by simpa using ht
    have htF : t ∉ F := fun h ↦ htF' (Finset.mem_union_left _ h)
    have htQ : ∀ i ∈ p.vars, (Q i).eval t ≠ 0 := fun i hi h0 ↦
      htF' (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQ_ne i), Polynomial.IsRoot, h0]⟩))
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hq_eval t htQ, hp _ (hPQ t htF), mul_zero]
  have h0 := hq_eval t₀ fun i _ ↦ hQ i
  rw [hq0, Polynomial.eval_zero, eq_comm, mul_eq_zero] at h0
  exact h0.resolve_left (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hQ i))

/-- Cofinite rational-curve degeneration at `t = 0`: if `t ↦ (fun i ↦ (P i).eval t / (Q i).eval t)`
lies in `S` for all cofinitely many `t : K` and `∀ i, (Q i).eval 0 ≠ 0`, then its value at `0`
lies in `MvPolynomial.zariskiClosure k S`. -/
theorem mem_zariskiClosure_of_tendsto_rational {S : Set (σ → K)}
    (P Q : σ → Polynomial K) (hQ : ∀ i, (Q i).eval 0 ≠ 0)
    (hPQ : ∀ᶠ t : K in Filter.cofinite, (fun i ↦ (P i).eval t / (Q i).eval t) ∈ S) :
    (fun i ↦ (P i).eval 0 / (Q i).eval 0) ∈ MvPolynomial.zariskiClosure k S := by
  classical
  have hF : ({t : K | (fun i ↦ (P i).eval t / (Q i).eval t) ∉ S}).Finite :=
    Filter.eventually_cofinite.1 hPQ
  exact mem_zariskiClosure_of_eval_rat P Q hQ (F := hF.toFinset) fun t ht ↦ by
    by_contra hnot; exact ht (hF.mem_toFinset.2 hnot)

end AlgebraicCurve

section TopologicalCurve

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- In any topological ring `K`, polynomial evaluation `x ↦ MvPolynomial.aeval x p` is continuous
for the product topology on `σ → K`. -/
theorem continuous_aeval [TopologicalSpace K] [IsTopologicalRing K] (p : MvPolynomial σ k) :
    Continuous (fun x : σ → K ↦ MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (continuous_apply i)

/-- Euclidean-to-Zariski limit criterion: in any `T₂` topological field `K`, if a net
`f : α → σ → K` along a nontrivial filter `l` eventually lies in `S` and converges to `x` in the
product topology, then `x ∈ MvPolynomial.zariskiClosure k S`. -/
theorem mem_zariskiClosure_of_tendsto [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    {α : Type*} {l : Filter α} [l.NeBot] {f : α → σ → K} {S : Set (σ → K)} {x : σ → K}
    (hf : ∀ᶠ a in l, f a ∈ S) (hlim : Filter.Tendsto f l (nhds x)) :
    x ∈ MvPolynomial.zariskiClosure k S := by
  refine MvPolynomial.mem_zariskiClosure_iff.2 fun p hp ↦ ?_
  have hcont : Filter.Tendsto (fun a ↦ MvPolynomial.aeval (f a) p) l
      (nhds (MvPolynomial.aeval x p)) :=
    ((continuous_aeval (k := k) (K := K) p).continuousAt.tendsto).comp hlim
  have hev : ∀ᶠ a in l, MvPolynomial.aeval (f a) p = 0 := hf.mono fun a ha ↦ hp _ ha
  exact tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Punctured-neighborhood specialization of `mem_zariskiClosure_of_tendsto` in a `T₂` perfect
topological field `K` (such as `ℝ` or `ℂ`). -/
theorem mem_zariskiClosure_of_tendsto_nhdsWithin [TopologicalSpace K] [T2Space K]
    [IsTopologicalRing K] [PerfectSpace K] {f : K → σ → K} {S : Set (σ → K)} {t₀ : K}
    {x : σ → K} (hf : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, f t ∈ S)
    (hlim : Filter.Tendsto f (nhdsWithin t₀ {t₀}ᶜ) (nhds x)) :
    x ∈ MvPolynomial.zariskiClosure k S := by
  have hne : (nhdsWithin t₀ ({t₀}ᶜ : Set K)).NeBot := by
    have hacc : AccPt t₀ (Filter.principal Set.univ) :=
      (PerfectSpace.univ_perfect (α := K)).preperfect t₀ (Set.mem_univ t₀)
    have h := accPt_principal_iff_nhdsWithin.1 hacc
    rwa [show (Set.univ \ ({t₀} : Set K)) = {t₀}ᶜ by ext; simp] at h
  exact mem_zariskiClosure_of_tendsto hf hlim

end TopologicalCurve

end CurveLimits

/-! ### Zariski continuity and irreducibility of polynomial and rational images -/

section IrreducibleImages

variable {K σ τ : Type*} [Field K]

/-- Every polynomial map `u ↦ (fun i ↦ MvPolynomial.aeval u (P i))` is continuous with respect to
the classical affine Zariski topologies on `τ → K` and `σ → K`. -/
theorem continuous_affineZariski_poly (P : σ → MvPolynomial τ K) :
    @Continuous (τ → K) (σ → K) (affineZariskiTopology K τ) (affineZariskiTopology K σ)
      (fun u i ↦ MvPolynomial.aeval u (P i)) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [continuous_iff_isClosed]; intro S hS
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hS
  refine isClosed_affineZariski_iff.2
    ⟨Ideal.span (MvPolynomial.aeval P '' (I : Set (MvPolynomial σ K))), ?_⟩
  ext u
  rw [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_preimage,
    MvPolynomial.mem_zeroLocus_iff]
  refine ⟨fun hu p hp ↦ ?_, fun hu q hq ↦ ?_⟩
  · have h1 := hu (MvPolynomial.aeval P p) ⟨p, hp, rfl⟩
    change MvPolynomial.aeval u (MvPolynomial.aeval P p) = 0 at h1
    rw [MvPolynomial.comp_aeval_apply] at h1; exact h1
  · obtain ⟨p, hp, rfl⟩ := hq
    change MvPolynomial.aeval u (MvPolynomial.aeval P p) = 0
    rw [MvPolynomial.comp_aeval_apply]; exact hu p hp

/-- Over an infinite field `K`, the whole affine space `Set.univ : Set (τ → K)` is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_univ [Infinite K] :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) Set.univ := by
  simpa using isIrreducible_affineZariski_submodule (⊤ : Submodule K (τ → K))

/-- Any nonempty Zariski-open intersection `S ∩ U` with a Zariski-irreducible set `S` is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_inter_open {S U : Set (τ → K)}
    (hS : @IsIrreducible (τ → K) (affineZariskiTopology K τ) S)
    (hU : @IsOpen (τ → K) (affineZariskiTopology K τ) U) (hne : (S ∩ U).Nonempty) :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) (S ∩ U) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  refine ⟨hne, fun u v hu hv hsu hsv ↦ ?_⟩
  obtain ⟨x, ⟨hxS, hxU⟩, hxu⟩ := hsu; obtain ⟨y, ⟨hyS, hyV⟩, hyv⟩ := hsv
  obtain ⟨z, hzS, ⟨hzu, hzU⟩, hzv, _⟩ := hS.isPreirreducible (u ∩ U) (v ∩ U)
    (hu.inter hU) (hv.inter hU) ⟨x, hxS, hxu, hxU⟩ ⟨y, hyS, hyv, hyV⟩
  exact ⟨z, ⟨hzS, hzU⟩, hzu, hzv⟩

/-- Over an infinite field `K`, every nonempty Zariski-open subset `U ⊆ τ → K` is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_open_nonempty [Infinite K] {U : Set (τ → K)}
    (hU : @IsOpen (τ → K) (affineZariskiTopology K τ) U) (hne : U.Nonempty) :
    @IsIrreducible (τ → K) (affineZariskiTopology K τ) U := by
  simpa using isIrreducible_affineZariski_inter_open isIrreducible_affineZariski_univ hU
    (by simpa using hne)

/-- The Zariski closure of any Zariski-irreducible set is Zariski irreducible (and Zariski
closed). -/
theorem isIrreducible_affineZariski_closure {S : Set (σ → K)}
    (hS : @IsIrreducible (σ → K) (affineZariskiTopology K σ) S) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ) (MvPolynomial.zariskiClosure K S) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [← closure_affineZariski_eq_zariskiClosure]; exact hS.closure

/-- The image of a Zariski-irreducible subset `U ⊆ τ → K` under a polynomial map
`u ↦ (fun i ↦ MvPolynomial.aeval u (P i))` is Zariski irreducible. -/
theorem isIrreducible_affineZariski_image_poly (P : σ → MvPolynomial τ K) {U : Set (τ → K)}
    (hU : @IsIrreducible (τ → K) (affineZariskiTopology K τ) U) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ)
      ((fun u i ↦ MvPolynomial.aeval u (P i)) '' U) := by
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  exact hU.image _ (continuous_affineZariski_poly P).continuousOn

/-- The image of a Zariski-irreducible subset `U ⊆ τ → K` under a regular rational map
`u ↦ (fun i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i))` (with all denominators
nonvanishing on `U`) is Zariski irreducible. -/
theorem isIrreducible_affineZariski_image_rat (P Q : σ → MvPolynomial τ K) {U : Set (τ → K)}
    (hU : @IsIrreducible (τ → K) (affineZariskiTopology K τ) U)
    (hQ : ∀ u ∈ U, ∀ i, MvPolynomial.aeval u (Q i) ≠ 0) :
    @IsIrreducible (σ → K) (affineZariskiTopology K σ)
      ((fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)) '' U) := by
  classical
  let _ : TopologicalSpace (τ → K) := affineZariskiTopology K τ
  let Φ : (τ → K) → (σ → K) := fun u i ↦ MvPolynomial.aeval u (P i) / MvPolynomial.aeval u (Q i)
  rw [isIrreducible_affineZariski_iff_isPrime_vanishingIdeal, Ideal.isPrime_iff]
  have hU_prime := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.1 hU
  refine ⟨fun htop ↦ ?_, fun {p q} hpq ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hU.nonempty
    have h1 : (1 : MvPolynomial σ K) ∈ MvPolynomial.vanishingIdeal K (Φ '' U) :=
      htop ▸ Submodule.mem_top
    simpa using h1 (Φ u) ⟨u, hu, rfl⟩
  · have heval_cd (u : τ → K) (hu : u ∈ U) (r : MvPolynomial σ K) :
        MvPolynomial.aeval u (clearDenom P Q r) =
          (∏ i ∈ r.vars, MvPolynomial.aeval u (Q i) ^ r.totalDegree) *
            MvPolynomial.aeval (Φ u) r := by
      have hcomp :
          (MvPolynomial.aeval u (R := K)).toRingHom.comp (algebraMap K (MvPolynomial τ K)) =
            algebraMap K K := by ext c; simp
      exact map_clearDenom (MvPolynomial.aeval u).toRingHom hcomp P Q r (fun i _ ↦ hQ u hu i)
    have hpt : clearDenom P Q p * clearDenom P Q q ∈ MvPolynomial.vanishingIdeal K U := by
      intro u hu; rw [map_mul, heval_cd u hu p, heval_cd u hu q]
      have h0 : MvPolynomial.aeval (Φ u) (p * q) = 0 := hpq (Φ u) ⟨u, hu, rfl⟩
      rw [map_mul] at h0
      linear_combination (∏ i ∈ p.vars, MvPolynomial.aeval u (Q i) ^ p.totalDegree) *
        (∏ i ∈ q.vars, MvPolynomial.aeval u (Q i) ^ q.totalDegree) * h0
    rcases hU_prime.mem_or_mem hpt with hpU | hqU
    · left; rintro _ ⟨u, hu, rfl⟩; have hev := hpU u hu
      rw [heval_cd u hu p, mul_eq_zero] at hev
      exact hev.resolve_left (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hQ u hu i))
    · right; rintro _ ⟨u, hu, rfl⟩; have hev := hqU u hu
      rw [heval_cd u hu q, mul_eq_zero] at hev
      exact hev.resolve_left (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hQ u hu i))

end IrreducibleImages

/-! ### Projective-line (`ℙ¹`) elimination and `GL₂` Borel non-degeneration -/

section Proj1Elimination

variable {K σ : Type*} [Field K]

private noncomputable def dehomogOne : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![Polynomial.X, 1]

private lemma eval_dehomogOne (f : MvPolynomial (Fin 2) K) (t : K) :
    (dehomogOne (K := K) f).eval t = MvPolynomial.aeval ![t, 1] f := by
  have hcomp : (Polynomial.aeval t).comp (dehomogOne (K := K)) = MvPolynomial.aeval ![t, 1] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [dehomogOne]
  exact congrArg (· f) hcomp

private noncomputable def homogOne (D : ℕ) (p : Polynomial K) : MvPolynomial (Fin 2) K :=
  ∑ k ∈ Finset.range (D + 1),
    MvPolynomial.C (p.coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (D - k)

private lemma homogOne_sum {α : Type*} (D : ℕ) (s : Finset α) (g : α → Polynomial K) :
    homogOne D (∑ a ∈ s, g a) = ∑ a ∈ s, homogOne D (g a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [homogOne]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, homogOne, Polynomial.coeff_add, map_add, add_mul,
        Finset.sum_add_distrib] at ih ⊢
      rw [ih]

private lemma homogOne_C_mul_X_pow {D i : ℕ} (hi : i ≤ D) (c : K) :
    homogOne D (Polynomial.C c * Polynomial.X ^ i) =
      MvPolynomial.C c * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (D - i) := by
  rw [homogOne, Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro k _ hk; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk]
  · intro hi_not; exact (hi_not (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).elim

private lemma homogOne_mul {D₁ D₂ : ℕ} {p q : Polynomial K}
    (hp : p.natDegree ≤ D₁) (hq : q.natDegree ≤ D₂) :
    homogOne (D₁ + D₂) (p * q) = homogOne D₁ p * homogOne D₂ q := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow, Finset.sum_mul,
    homogOne_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow, q.as_sum_support_C_mul_X_pow, homogOne_sum,
    homogOne_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, homogOne_sum]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hiD : i ≤ D₁ := (Polynomial.le_natDegree_of_mem_supp _ hi).trans hp
  have hjD : j ≤ D₂ := (Polynomial.le_natDegree_of_mem_supp _ hj).trans hq
  rw [show (Polynomial.C (p.coeff i) * Polynomial.X ^ i) *
      (Polynomial.C (q.coeff j) * Polynomial.X ^ j) =
      Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j) by
    rw [Polynomial.C_mul]; ring]
  rw [homogOne_C_mul_X_pow (Nat.add_le_add hiD hjD), homogOne_C_mul_X_pow hiD,
    homogOne_C_mul_X_pow hjD, map_mul, pow_add,
    show D₁ + D₂ - (i + j) = (D₁ - i) + (D₂ - j) by omega, pow_add]
  ring

private lemma finTwo_degree_eq {m : Fin 2 →₀ ℕ} {d : ℕ}
    (hm : (Finsupp.weight (1 : Fin 2 → ℕ)) m = d) : m 0 + m 1 = d := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hm

private lemma dehomogOne_monomial (m : Fin 2 →₀ ℕ) (c : K) :
    dehomogOne (K := K) (MvPolynomial.monomial m c) = Polynomial.C c * Polynomial.X ^ m 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    Fin.prod_univ_two]
  simp [dehomogOne]

private lemma natDegree_dehomogOne_le {f : MvPolynomial (Fin 2) K} {d : ℕ}
    (hf : f.IsHomogeneous d) : (dehomogOne (K := K) f).natDegree ≤ d := by
  rw [f.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  have hdeg : m 0 + m 1 = d := finTwo_degree_eq (hf (by simpa [Finsupp.mem_support_iff] using hm))
  change (dehomogOne (K := K) (MvPolynomial.monomial m (f.coeff m))).natDegree ≤ d
  rw [dehomogOne_monomial]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma homogOne_dehomogOne {f : MvPolynomial (Fin 2) K} {d : ℕ}
    (hf : f.IsHomogeneous d) : homogOne d (dehomogOne (K := K) f) = f := by
  conv_lhs => rw [f.as_sum, map_sum, homogOne_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m 0 + m 1 = d := finTwo_degree_eq (hf (by simpa [Finsupp.mem_support_iff] using hm))
  rw [dehomogOne_monomial, homogOne_C_mul_X_pow (by omega), show d - m 0 = m 1 by omega,
    MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two]
  simp [mul_assoc]

private lemma exists_pow_one_mem_span_of_no_root [IsAlgClosed K] {ι : Type*}
    (f : ι → MvPolynomial (Fin 2) K) (d : ι → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hno : ∀ t : K, ∃ i, MvPolynomial.aeval ![t, 1] (f i) ≠ 0) :
    ∃ M : ℕ, MvPolynomial.X (1 : Fin 2) ^ M ∈
      Submodule.span (MvPolynomial (Fin 2) K) (Set.range f) := by
  classical
  let J : Ideal (Polynomial K) := Ideal.span (Set.range fun i ↦ dehomogOne (K := K) (f i))
  have hJ : J = ⊤ := by
    obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal J
    have hg0 : g ≠ 0 := by
      intro h0
      obtain ⟨i₀, hi₀⟩ := hno 0
      have hmem : dehomogOne (K := K) (f i₀) ∈ J := Ideal.subset_span ⟨i₀, rfl⟩
      rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton, h0, zero_dvd_iff] at hmem
      exact hi₀ (by rw [← eval_dehomogOne, hmem, Polynomial.eval_zero])
    have hdeg0 : g.degree = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hne
      obtain ⟨i, hi⟩ := hno t
      have hmem : dehomogOne (K := K) (f i) ∈ J := Ideal.subset_span ⟨i, rfl⟩
      rw [hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact hi (by rw [← eval_dehomogOne, hc, Polynomial.eval_mul,
        Polynomial.IsRoot.def.1 ht, zero_mul])
    rw [Ideal.eq_top_iff_one, hg, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact (Polynomial.isUnit_iff_degree_eq_zero.2 hdeg0).dvd
  have h1 : (1 : Polynomial K) ∈ J := hJ ▸ Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
  obtain ⟨c, hc⟩ := h1
  let M : ℕ := c.support.sup fun i ↦ (c i).natDegree + d i
  refine ⟨M, ?_⟩
  have hsum_eq : MvPolynomial.X (1 : Fin 2) ^ M =
      ∑ i ∈ c.support, homogOne (M - d i) (c i) * f i := by
    have h1_hom : homogOne M (1 : Polynomial K) = MvPolynomial.X 1 ^ M := by
      rw [show (1 : Polynomial K) = Polynomial.C 1 * Polynomial.X ^ 0 by simp,
        homogOne_C_mul_X_pow (Nat.zero_le _)]; simp
    rw [← h1_hom, ← hc, Finsupp.sum, homogOne_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsup : (c i).natDegree + d i ≤ M :=
      Finset.le_sup (f := fun j ↦ (c j).natDegree + d j) hi
    have hadd : (M - d i) + d i = M := by omega
    rw [smul_eq_mul]
    conv_lhs => rw [← hadd]
    rw [homogOne_mul (by omega) (natDegree_dehomogOne_le (hf i)), homogOne_dehomogOne (hf i)]
  rw [hsum_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_full_degree_span_of_no_root [IsAlgClosed K] {ι : Type*}
    (f : ι → MvPolynomial (Fin 2) K) (d : ι → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hno : ∀ u : Fin 2 → K, u ≠ 0 → ∃ i, MvPolynomial.aeval u (f i) ≠ 0) :
    ∃ N : ℕ, ∀ k : Fin (N + 1),
      MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ)) ∈
        Submodule.span K (Set.range fun α : Σ i : {i : ι // d i ≤ N}, Fin (N - d i.val + 1) ↦
          MvPolynomial.X (0 : Fin 2) ^ (α.2 : ℕ) *
            MvPolynomial.X 1 ^ (N - d α.1.val - (α.2 : ℕ)) * f α.1.val) := by
  classical
  obtain ⟨M₁, hM₁⟩ := exists_pow_one_mem_span_of_no_root f d hf fun t ↦ hno ![t, 1] (by
    intro h0; have h1 := congrFun h0 1; simp at h1)
  let σsw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  obtain ⟨M₀, hM₀_sw⟩ := exists_pow_one_mem_span_of_no_root
    (fun i ↦ MvPolynomial.rename σsw (f i)) d
    (fun i ↦ MvPolynomial.IsHomogeneous.rename_isHomogeneous (hf i)) fun t ↦ by
      obtain ⟨i, hi⟩ := hno ![1, t] (by intro h0; have h1 := congrFun h0 0; simp at h1)
      refine ⟨i, ?_⟩
      rw [MvPolynomial.aeval_rename]
      convert hi using 2
      ext j; fin_cases j <;> simp [σsw]
  have hM₀ : MvPolynomial.X (0 : Fin 2) ^ M₀ ∈
      Submodule.span (MvPolynomial (Fin 2) K) (Set.range f) := by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hM₀_sw ⊢
    obtain ⟨c, hc⟩ := hM₀_sw
    refine ⟨Finsupp.mapRange (MvPolynomial.rename σsw) (map_zero _) c, ?_⟩
    have hc' := congrArg (MvPolynomial.rename σsw) hc
    simp only [map_pow, MvPolynomial.rename_X, Equiv.swap_apply_right, σsw] at hc'
    rw [Finsupp.sum_mapRange_index (h := fun i a ↦ a • f i) (fun _ ↦ zero_smul _ _),
      ← hc', Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, map_mul, MvPolynomial.rename_rename,
      show (⇑σsw ∘ ⇑σsw) = id by ext j; simp [σsw], MvPolynomial.rename_id, AlgHom.id_apply]
  let N := M₀ + M₁
  refine ⟨N, fun k ↦ ?_⟩
  let V : Submodule K (MvPolynomial (Fin 2) K) :=
    Submodule.span K (Set.range fun α : Σ i : {i : ι // d i ≤ N}, Fin (N - d i.val + 1) ↦
      MvPolynomial.X (0 : Fin 2) ^ (α.2 : ℕ) *
        MvPolynomial.X 1 ^ (N - d α.1.val - (α.2 : ℕ)) * f α.1.val)
  have hcomp_mem {g : MvPolynomial (Fin 2) K}
      (hg : g ∈ Submodule.span (MvPolynomial (Fin 2) K) (Set.range f))
      (hg_hom : g.IsHomogeneous N) : g ∈ V := by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hg
    obtain ⟨c, hc⟩ := hg
    have hhc := congrArg (MvPolynomial.homogeneousComponent N) hc
    rw [MvPolynomial.homogeneousComponent_eq_self hg_hom, Finsupp.sum, map_sum] at hhc
    rw [← hhc]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_eq_mul, ← MvPolynomial.sum_homogeneousComponent (c i), Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    have hm_hom : (MvPolynomial.homogeneousComponent m (c i) * f i).IsHomogeneous (m + d i) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous m (c i)).mul (hf i)
    rw [MvPolynomial.homogeneousComponent_of_mem hm_hom]
    split_ifs with hmd
    · have hdN : d i ≤ N := by omega
      let q := MvPolynomial.homogeneousComponent m (c i)
      have hq_hom : q.IsHomogeneous (N - d i) := by
        dsimp [q]; rw [show m = N - d i by omega]
        exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
      change q * f i ∈ V
      rw [q.as_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun e he ↦ ?_
      have he_deg : e 0 + e 1 = N - d i :=
        finTwo_degree_eq (hq_hom (by simpa [Finsupp.mem_support_iff] using he))
      have hmon : MvPolynomial.monomial e (q.coeff e) * f i =
          q.coeff e • (MvPolynomial.X (0 : Fin 2) ^ e 0 *
            MvPolynomial.X 1 ^ (N - d i - e 0) * f i) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          Fin.prod_univ_two, show e 1 = N - d i - e 0 by omega, Algebra.smul_def,
          MvPolynomial.algebraMap_eq, mul_assoc]
      rw [hmon]
      let idx : {i : ι // d i ≤ N} := ⟨i, hdN⟩
      exact V.smul_mem _ (Submodule.subset_span
        ⟨⟨idx, ⟨e 0, show e 0 < N - d idx.val + 1 by dsimp [idx]; omega⟩⟩, rfl⟩)
    · exact V.zero_mem
  have hk_hom : (MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ)) :
      MvPolynomial (Fin 2) K).IsHomogeneous N := by
    simpa [Nat.add_sub_of_le (Nat.lt_succ_iff.1 k.isLt)] using
      (MvPolynomial.isHomogeneous_X_pow 0 (k : ℕ)).mul
        (MvPolynomial.isHomogeneous_X_pow 1 (N - (k : ℕ)))
  refine hcomp_mem ?_ hk_hom
  rcases (by omega : M₀ ≤ (k : ℕ) ∨ M₁ ≤ N - (k : ℕ)) with hk0 | hk1
  · rw [show MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ)) =
        (MvPolynomial.X 0 ^ ((k : ℕ) - M₀) * MvPolynomial.X 1 ^ (N - (k : ℕ))) *
          MvPolynomial.X 0 ^ M₀ by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hk0]]
    exact Submodule.smul_mem _ _ hM₀
  · rw [show MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ)) =
        (MvPolynomial.X 0 ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ) - M₁)) *
          MvPolynomial.X 1 ^ M₁ by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk1]]
    exact Submodule.smul_mem _ _ hM₁

private noncomputable def degNBasisIdx (N k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (N - k)

private noncomputable def coeffVec {R : Type*} [CommSemiring R] (N : ℕ)
    (g : MvPolynomial (Fin 2) R) : Fin (N + 1) → R :=
  fun k ↦ g.coeff (degNBasisIdx N k)

private lemma X_pow_eq_monomial_degN (N k : ℕ) (_hk : k ≤ N) :
    (MvPolynomial.X (0 : Fin 2) ^ k * MvPolynomial.X 1 ^ (N - k) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (degNBasisIdx N k) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    Fin.prod_univ_two]
  simp [degNBasisIdx]

private lemma coeffVec_X_pow (N : ℕ) (k : Fin (N + 1)) :
    coeffVec N (MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ)) :
      MvPolynomial (Fin 2) K) = Pi.single k 1 := by
  ext j
  rw [coeffVec, X_pow_eq_monomial_degN N k (Nat.lt_succ_iff.1 k.isLt), MvPolynomial.coeff_monomial]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hneq : degNBasisIdx N j ≠ degNBasisIdx N k := fun heq ↦ hjk <| Fin.ext <| by
      simpa [degNBasisIdx] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    simp [hneq, hjk]

private lemma eval_homog_eq_sum_coeffVec {N : ℕ}
    {g : MvPolynomial (Fin 2) K} (hg : g.IsHomogeneous N) (u : Fin 2 → K) :
    MvPolynomial.aeval u g =
      ∑ k : Fin (N + 1), coeffVec N g k * (u 0 ^ (k : ℕ) * u 1 ^ (N - (k : ℕ))) := by
  have hg_sum : g = ∑ k : Fin (N + 1), coeffVec N g k •
      (MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ))) := by
    ext m
    have hcoeff (k : Fin (N + 1)) :
        (coeffVec N g k •
          (MvPolynomial.X (0 : Fin 2) ^ (k : ℕ) * MvPolynomial.X 1 ^ (N - (k : ℕ))) :
            MvPolynomial (Fin 2) K).coeff m =
          if m = degNBasisIdx N k then coeffVec N g k else 0 := by
      rw [AddMonoidAlgebra.coeff_smul, smul_apply,
        X_pow_eq_monomial_degN N k (Nat.lt_succ_iff.1 k.isLt),
        MvPolynomial.coeff_monomial, smul_eq_mul, mul_boole]
    simp_rw [MvPolynomial.coeff_sum, hcoeff]
    by_cases hm : m ∈ g.support
    · have hdeg : m 0 + m 1 = N :=
        finTwo_degree_eq (hg (by simpa [Finsupp.mem_support_iff] using hm))
      have hm_eq : degNBasisIdx N (m 0) = m := by
        ext i; fin_cases i
        · simp [degNBasisIdx]
        · simp [degNBasisIdx]; omega
      rw [Finset.sum_eq_single ⟨m 0, by omega⟩]
      · simp [hm_eq, coeffVec]
      · intro k _ hk
        have hneq : m ≠ degNBasisIdx N (k : ℕ) := fun heq ↦ hk <| Fin.ext <| by
          simpa [degNBasisIdx] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq).symm
        simp [hneq]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    · have hm0 : g.coeff m = 0 := by simpa [Finsupp.mem_support_iff] using hm
      rw [hm0]; symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with heq
      · simp [coeffVec, ← heq, hm0]
      · rfl
  conv_lhs => rw [hg_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Algebra.smul_def, map_mul, map_pow]

/-- **Projective-line (`ℙ¹`) elimination**: over an algebraically closed field `K`, if
`F : ι → MvPolynomial (Fin 2 ⊕ σ) K` is a family of polynomials homogeneous of degrees `d i` in
the first two variables `Fin 2`, then the set of `x : σ → K` for which `F · (u; x)` has a
nontrivial common root `u ≠ 0` is closed in the classical affine Zariski topology on `σ → K`. -/
theorem isClosed_affineZariski_exists_homog_zero [IsAlgClosed K]
    {ι : Type*} (F : ι → MvPolynomial (Fin 2 ⊕ σ) K) (d : ι → ℕ)
    (hF : ∀ i, (MvPolynomial.sumAlgEquiv K (Fin 2) σ (F i)).IsHomogeneous (d i)) :
    @IsClosed (σ → K) (affineZariskiTopology K σ)
      {x : σ → K | ∃ u : Fin 2 → K, u ≠ 0 ∧ ∀ i, MvPolynomial.aeval (Sum.elim u x) (F i) = 0} := by
  classical
  let J (N : ℕ) := Σ i : {i : ι // d i ≤ N}, Fin (N - d i.val + 1)
  let genPoly (N : ℕ) (α : J N) : MvPolynomial (Fin 2) (MvPolynomial σ K) :=
    MvPolynomial.X 0 ^ (α.2 : ℕ) * MvPolynomial.X 1 ^ (N - d α.1.val - (α.2 : ℕ)) *
      MvPolynomial.sumAlgEquiv K (Fin 2) σ (F α.1.val)
  let minorPoly (N : ℕ) (β : Fin (N + 1) → J N) : MvPolynomial σ K :=
    (Matrix.of fun j k ↦ coeffVec N (genPoly N (β j)) k).det
  let I : Ideal (MvPolynomial σ K) :=
    Ideal.span { p : MvPolynomial σ K | ∃ (N : ℕ) (β : Fin (N + 1) → J N), p = minorPoly N β }
  refine isClosed_affineZariski_iff.2 ⟨I, ?_⟩
  ext x; rw [MvPolynomial.mem_zeroLocus_iff]
  let f : ι → MvPolynomial (Fin 2) K :=
    fun i ↦ MvPolynomial.map (MvPolynomial.aeval x).toRingHom
      (MvPolynomial.sumAlgEquiv K (Fin 2) σ (F i))
  have hf (i : ι) : (f i).IsHomogeneous (d i) := (hF i).map _
  have heval_f (u : Fin 2 → K) (i : ι) :
      MvPolynomial.aeval u (f i) = MvPolynomial.aeval (Sum.elim u x) (F i) := by
    have hcomp :
        (MvPolynomial.aeval u).toRingHom.comp
            ((MvPolynomial.map (MvPolynomial.aeval x).toRingHom).comp
              (MvPolynomial.sumAlgEquiv K (Fin 2) σ).toRingHom) =
          (MvPolynomial.aeval (Sum.elim u x)).toRingHom :=
      MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun v ↦ by
        rcases v with j | s <;> simp [MvPolynomial.sumAlgEquiv_X_inl,
          MvPolynomial.sumAlgEquiv_X_inr])
    exact RingHom.congr_fun hcomp (F i)
  have hgen_eval (N : ℕ) (α : J N) :
      MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N α) =
        MvPolynomial.X 0 ^ (α.2 : ℕ) * MvPolynomial.X 1 ^ (N - d α.1.val -
            (α.2 : ℕ)) * f α.1.val := by
    simp [genPoly, f, map_mul, map_pow]
  have hgen_hom (N : ℕ) (α : J N) :
      (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N α)).IsHomogeneous N := by
    rw [hgen_eval]
    have hadd : (α.2 : ℕ) + (N - d α.1.val - (α.2 : ℕ)) + d α.1.val = N := by
      have := α.1.property; have := α.2.isLt; omega
    simpa [hadd] using ((MvPolynomial.isHomogeneous_X_pow 0 (α.2 : ℕ)).mul
      (MvPolynomial.isHomogeneous_X_pow 1 (N - d α.1.val - (α.2 : ℕ)))).mul (hf α.1.val)
  have hminor_eval (N : ℕ) (β : Fin (N + 1) → J N) :
      MvPolynomial.aeval x (minorPoly N β) =
        (Matrix.of fun j k ↦ coeffVec N
          (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N (β j))) k).det := by
    dsimp only [minorPoly]
    change (MvPolynomial.aeval x).toRingHom _ = _
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun j k ↦ ?_)
    simp [coeffVec, MvPolynomial.coeff_map]
  constructor
  · intro hx; rw [Set.mem_ofPred_eq]; by_contra hno; push Not at hno
    obtain ⟨N, hN⟩ := exists_full_degree_span_of_no_root f d hf fun u hu ↦ by
      obtain ⟨i, hi⟩ := hno u hu; exact ⟨i, by rwa [heval_f]⟩
    let g : J N → (Fin (N + 1) → K) :=
      fun α ↦ coeffVec N (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N α))
    have hspan : Submodule.span K (Set.range g) = ⊤ := by
      rw [eq_top_iff]; intro v _
      rw [show v = ∑ k : Fin (N + 1), v k • Pi.single k (1 : K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
      have hk := hN k; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hk
      obtain ⟨c, hc⟩ := hk
      let coeffLin : MvPolynomial (Fin 2) K →ₗ[K] (Fin (N + 1) → K) :=
        { toFun := coeffVec N
          map_add' := fun a b ↦ by ext j; simp [coeffVec]
          map_smul' := fun r a ↦ by ext j; simp [coeffVec] }
      have hck := congrArg coeffLin hc
      rw [show coeffLin _ = Pi.single k (1 : K) from coeffVec_X_pow N k,
        Finsupp.sum, map_sum] at hck
      rw [← hck]
      refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, ?_⟩)
      have hα : coeffLin (MvPolynomial.X 0 ^ (α.2 : ℕ) *
          MvPolynomial.X 1 ^ (N - d α.1.val - (α.2 : ℕ)) * f α.1.val) = g α := by
        dsimp only [g, coeffLin, LinearMap.coe_mk, AddHom.coe_mk]; rw [hgen_eval]
      exact hα.symm
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent K (Set.range g)
    have hcard : Nat.card s = N + 1 := by
      rw [← Module.finrank_eq_nat_card_basis
        (Module.Basis.mk hs_ind (by rw [Subtype.range_coe, hs_span, hspan])),
        Module.finrank_fin_fun]
    have hs_fin : s.Finite := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype s := hs_fin.fintype
    let e : Fin (N + 1) ≃ s :=
      (Fintype.equivFinOfCardEq (by simp [← Nat.card_eq_fintype_card, hcard])).symm
    choose β hβ using fun j : Fin (N + 1) ↦ hs_sub (e j).property
    have hlin : LinearIndependent K (fun j : Fin (N + 1) ↦ g (β j)) := by
      rw [show (fun j : Fin (N + 1) ↦ g (β j)) = (fun j ↦ ((e j : s) : Fin (N + 1) → K)) from
        funext hβ]
      exact hs_ind.comp _ e.injective
    have hdet0 : (Matrix.of fun j k ↦ g (β j) k).det = 0 := by
      have h := hx (minorPoly N β) (Ideal.subset_span ⟨N, β, rfl⟩)
      change MvPolynomial.aeval x (minorPoly N β) = 0 at h
      rwa [hminor_eval N β] at h
    obtain ⟨c, hc0, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet0
    have hrel : ∑ j : Fin (N + 1), c j • g (β j) = 0 := by
      ext k; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hc_mul k
    exact hc0 (funext fun j ↦ (Fintype.linearIndependent_iff.1 hlin c hrel) j)
  · rintro ⟨u, hu, hFu⟩ p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
        obtain ⟨N, β, rfl⟩ := hp
        rw [hminor_eval N β]
        let φ : (Fin (N + 1) → K) →ₗ[K] K :=
          { toFun := fun v ↦ ∑ k : Fin (N + 1), v k * (u 0 ^ (k : ℕ) * u 1 ^ (N - (k : ℕ)))
            map_add' := fun v w ↦ by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r v ↦ by simp [Finset.mul_sum, mul_assoc] }
        have hker (j : Fin (N + 1)) :
            φ (coeffVec N (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N (β j)))) =
              0 := by
          change ∑ k : Fin (N + 1), coeffVec N _ k * _ = 0
          rw [← eval_homog_eq_sum_coeffVec (hgen_hom N (β j)) u, hgen_eval, map_mul,
            heval_f u (β j).1.val, hFu (β j).1.val, mul_zero]
        refine Matrix.det_eq_zero_of_not_linearIndependent_rows fun hlin ↦ ?_
        have hlin' : LinearIndependent K (fun j : Fin (N + 1) ↦
            coeffVec N (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N (β j)))) :=
          hlin
        have hspan_top : Submodule.span K (Set.range fun j : Fin (N + 1) ↦
            coeffVec N (MvPolynomial.map (MvPolynomial.aeval x).toRingHom (genPoly N (β j)))) =
              ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [finrank_span_eq_card hlin', Fintype.card_fin, Module.finrank_fin_fun])
        have hφ0 : φ = 0 := by
          ext k
          simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearMap.zero_apply]
          change φ (Pi.single k (1 : K)) = 0
          have hk_mem : Pi.single k (1 : K) ∈ Submodule.span K (Set.range fun j : Fin (N + 1) ↦
              coeffVec N (MvPolynomial.map (MvPolynomial.aeval x).toRingHom
                (genPoly N (β j)))) := by rw [hspan_top]; trivial
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hk_mem
          obtain ⟨c, hc⟩ := hk_mem
          rw [← hc, Finsupp.sum, map_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, hker j, smul_zero]
        have hne0 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
          by_contra hboth; push Not at hboth
          exact hu (funext fun i ↦ by fin_cases i <;> simp [hboth])
        rcases Nat.eq_zero_or_pos N with rfl | hNpos
        · have hval := LinearMap.congr_fun hφ0 (Pi.single 0 1)
          simp [φ] at hval
        · rcases hne0 with hu0 | hu1
          · have hval := LinearMap.congr_fun hφ0 (Pi.single ⟨N, Nat.lt_succ_self N⟩ 1)
            dsimp [φ] at hval
            rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩
              (fun j _ hj ↦ by simp [hj])
              (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at hval
            simp only [Pi.single_apply, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, one_mul]
              at hval
            exact hu0 ((pow_eq_zero_iff hNpos.ne').1 hval)
          · have hval := LinearMap.congr_fun hφ0 (Pi.single 0 1)
            dsimp [φ] at hval
            rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj])
              (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at hval
            simp only [Pi.single_apply, ↓reduceIte, Fin.val_zero, pow_zero, Nat.sub_zero, one_mul]
              at hval
            exact hu1 ((pow_eq_zero_iff hNpos.ne').1 hval)
    | zero => simp
    | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
    | smul c p _ hp => rw [Algebra.smul_def, map_mul, hp, mul_zero]

end Proj1Elimination

/-! ### Borel subgroups, Bruhat decomposition, and `GL₂` Borel non-degeneration -/

section GL2Borel

private lemma mem_upperTriangularGroup_finTwo_iff {K : Type*} [Field K] {g : GL (Fin 2) K} :
    g ∈ TauCeti.upperTriangularGroup (Fin 2) K ↔ g.val 1 0 = 0 :=
  TauCeti.GL2Borel.mem_iff

/-- The lower-triangular Borel subgroup of `GL (Fin 2) K`, consisting of invertible `2 × 2`
matrices with `(0, 1)` entry equal to `0`. -/
def lowerBorelGL2 (K : Type*) [Field K] : Subgroup (GL (Fin 2) K) where
  carrier := { g : GL (Fin 2) K | g.val 0 1 = 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [ha, hb]; ring
  inv_mem' {a} ha := by
    have hmul : a⁻¹.val * a.val = (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h01 := congrFun (congrFun hmul 0) 1
    have h11 : a.val 1 1 ≠ 0 := fun h0 ↦
      ((Matrix.isUnit_iff_isUnit_det a.val).1 a.isUnit).ne_zero (by
        rw [Matrix.det_fin_two, ha, h0]; ring)
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      ha, mul_zero, zero_add, mul_eq_zero] at h01
    exact h01.resolve_right h11

@[simp]
theorem mem_lowerBorelGL2_iff {K : Type*} [Field K] {g : GL (Fin 2) K} :
    g ∈ lowerBorelGL2 K ↔ g.val 0 1 = 0 := Iff.rfl

/-- The Bruhat big-cell representative `[[0, 1], [1, s]]` in `GL (Fin 2) K`. -/
def bruhatShearGL2 (K : Type*) [Field K] (s : K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else s))
    (by rw [Matrix.det_fin_two]; norm_num)

@[simp]
theorem bruhatShearGL2_apply {K : Type*} [Field K] (s : K) (i j : Fin 2) :
    (bruhatShearGL2 K s).val i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else s) := rfl

/-- Bruhat decomposition of `GL (Fin 2) K` relative to `TauCeti.upperTriangularGroup (Fin 2) K`:
every invertible `2 × 2` matrix is either upper triangular or factors as `b * bruhatShearGL2 K s`
with `b ∈ TauCeti.upperTriangularGroup (Fin 2) K` and `s : K`. -/
theorem gl2_bruhat_decomp {K : Type*} [Field K] (g : GL (Fin 2) K) :
    g ∈ TauCeti.upperTriangularGroup (Fin 2) K ∨
      ∃ b ∈ TauCeti.upperTriangularGroup (Fin 2) K, ∃ s : K, g = b * bruhatShearGL2 K s := by
  by_cases hc : g.val 1 0 = 0
  · exact Or.inl (mem_upperTriangularGroup_finTwo_iff.2 hc)
  · right
    let s : K := g.val 1 1 / g.val 1 0
    let B : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -(g.val.det) / g.val 1 0 else g.val 0 0)
        else (if j = 0 then 0 else g.val 1 0)
    have hdetB : B.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have hdetg : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).1 g.isUnit).ne_zero
      have hB00 : B 0 0 = -(g.val.det) / g.val 1 0 := rfl
      have hB01 : B 0 1 = g.val 0 0 := rfl
      have hB10 : B 1 0 = 0 := rfl
      have hB11 : B 1 1 = g.val 1 0 := rfl
      rw [hB00, hB01, hB10, hB11, mul_zero, sub_zero, neg_div, neg_mul,
        div_mul_cancel₀ _ hc, neg_ne_zero]
      exact hdetg
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero B hdetB, ?_, s, ?_⟩
    · exact mem_upperTriangularGroup_finTwo_iff.2 (by simp [B])
    · ext i j
      fin_cases i <;> fin_cases j <;> dsimp
      · simp [B, s, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte,
          bruhatShearGL2_apply, one_ne_zero, B, s, Matrix.det_fin_two]
        field_simp [hc]; ring
      · simp [B, s, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, one_ne_zero, ↓reduceIte,
          bruhatShearGL2_apply, B, s]
        field_simp [hc]; ring

section GL2Saturation

variable {K σ : Type*} [Field K]

private lemma aeval_smul_finTwo_homog {q : MvPolynomial (Fin 2) (MvPolynomial σ K)} {d : ℕ}
    (hq : q.IsHomogeneous d) (c : K) (u : Fin 2 → K) (x : σ → K) :
    MvPolynomial.aeval (Sum.elim (c • u) x)
        ((MvPolynomial.sumAlgEquiv K (Fin 2) σ).symm q) =
      c ^ d * MvPolynomial.aeval (Sum.elim u x)
        ((MvPolynomial.sumAlgEquiv K (Fin 2) σ).symm q) := by
  classical
  let f : MvPolynomial (Fin 2) K := MvPolynomial.map (MvPolynomial.aeval x).toRingHom q
  have hev (v : Fin 2 → K) :
      MvPolynomial.aeval (Sum.elim v x) ((MvPolynomial.sumAlgEquiv K (Fin 2) σ).symm q) =
        MvPolynomial.aeval v f := by
    have hcomp :
        (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map (MvPolynomial.aeval x).toRingHom) =
          (MvPolynomial.aeval (Sum.elim v x)).toRingHom.comp
            ((MvPolynomial.sumAlgEquiv K (Fin 2) σ).symm.toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, MvPolynomial.map_C]
        change MvPolynomial.aeval v (MvPolynomial.C (MvPolynomial.aeval x r)) = _
        rw [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have hsub :
            (MvPolynomial.aeval x).toRingHom =
              (MvPolynomial.aeval (Sum.elim v x)).toRingHom.comp
                (((MvPolynomial.sumAlgEquiv K (Fin 2) σ).symm.toRingHom).comp MvPolynomial.C) :=
          MvPolynomial.ringHom_ext (fun a ↦ by simp [MvPolynomial.sumAlgEquiv_symm_C_C])
            (fun s ↦ by simp [MvPolynomial.sumAlgEquiv_symm_C_X])
        exact RingHom.congr_fun hsub r
      · intro j; simp [MvPolynomial.sumAlgEquiv_symm_X]
    exact (RingHom.congr_fun hcomp q).symm
  rw [hev (c • u), hev u, f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m 0 + m 1 = d :=
    finTwo_degree_eq (hq.map _ (by simpa [Finsupp.mem_support_iff] using hm))
  simp only [MvPolynomial.aeval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two,
    mul_pow, mul_pow, show (c ^ m 0 * u 0 ^ m 0) * (c ^ m 1 * u 1 ^ m 1) =
    c ^ (m 0 + m 1) * (u 0 ^ m 0 * u 1 ^ m 1) by rw [pow_add]; ring, hdeg]
  ring

/-- **Borel non-degeneration / `GL₂`-saturation closedness**: over an algebraically closed field
`K`, if `GL (Fin 2) K` acts rationally on `σ → K` (coordinates given by polynomials in the matrix
entries divided by powers of `det g`) and `Z ⊆ σ → K` is Zariski closed and stable under
`TauCeti.upperTriangularGroup (Fin 2) K`, then the `GL (Fin 2) K`-saturation
`{x | ∃ g : GL (Fin 2) K, g • x ∈ Z}` is Zariski closed in `σ → K`. -/
theorem isClosed_affineZariski_gl2Action_of_borelStable [IsAlgClosed K]
    [MulAction (GL (Fin 2) K) (σ → K)]
    (P : σ → MvPolynomial ((Fin 2 × Fin 2) ⊕ σ) K) (N : σ → ℕ)
    (hact : ∀ (g : GL (Fin 2) K) (x : σ → K) (i : σ),
      (g • x) i =
        MvPolynomial.aeval (Sum.elim (fun p : Fin 2 × Fin 2 ↦ g.val p.1 p.2) x) (P i) /
          (g.val.det) ^ (N i))
    {Z : Set (σ → K)} (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z)
    (hB : ∀ b ∈ TauCeti.upperTriangularGroup (Fin 2) K, ∀ x ∈ Z, b • x ∈ Z) :
    @IsClosed (σ → K) (affineZariskiTopology K σ)
      {x : σ → K | ∃ g : GL (Fin 2) K, g • x ∈ Z} := by
  classical
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ
  let matVar (p : Fin 2 × Fin 2) : MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ σ)) K :=
    if p.1 = 0 then MvPolynomial.X (Sum.inl p.2) else MvPolynomial.X (Sum.inr (Sum.inl p.2))
  let detPoly : MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ σ)) K :=
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr (Sum.inl 1)) -
      MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr (Sum.inl 0))
  let P' : σ → MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ σ)) K := fun i ↦
    MvPolynomial.aeval (Sum.elim matVar (fun s ↦ MvPolynomial.X (Sum.inr (Sum.inr s)))) (P i)
  let Q' : σ → MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ σ)) K := fun i ↦ detPoly ^ (N i)
  let matOf (v u : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ if i = 0 then v j else u j
  have hdet_eval (v u : Fin 2 → K) (x : σ → K) :
      MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) detPoly = (matOf v u).det := by
    simp [detPoly, matOf, Matrix.det_fin_two]
  have hP'_eval (v u : Fin 2 → K) (x : σ → K) (i : σ) :
      MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (P' i) =
        MvPolynomial.aeval (Sum.elim (fun p : Fin 2 × Fin 2 ↦ matOf v u p.1 p.2) x) (P i) := by
    simp only [P', MvPolynomial.comp_aeval_apply]
    refine congrArg (fun φ ↦ MvPolynomial.aeval φ (P i)) (funext fun w ↦ ?_)
    rcases w with p | s
    · simp only [Sum.elim_inl, matVar, matOf, Matrix.of_apply]; split_ifs <;> simp
    · simp
  let eV := MvPolynomial.sumAlgEquiv K (Fin 2) (Fin 2 ⊕ σ)
  let eU := MvPolynomial.sumAlgEquiv K (Fin 2) σ
  let F : (I × (Fin 2 →₀ ℕ) × ℕ) → MvPolynomial (Fin 2 ⊕ σ) K := fun ⟨p, μ, d⟩ ↦
    eU.symm (MvPolynomial.homogeneousComponent d (eU ((eV (clearDenom P' Q' p.val)).coeff μ)))
  have hF_hom (idx : I × (Fin 2 →₀ ℕ) × ℕ) : (eU (F idx)).IsHomogeneous idx.2.2 := by
    simp only [F, AlgEquiv.apply_symm_apply]
    exact MvPolynomial.homogeneousComponent_isHomogeneous idx.2.2 _
  convert isClosed_affineZariski_exists_homog_zero F (fun idx ↦ idx.2.2) hF_hom using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  have hclear (v u : Fin 2 → K) (hdet : (matOf v u).det ≠ 0) (p : MvPolynomial σ K) :
      MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (clearDenom P' Q' p) =
        (∏ i ∈ p.vars, ((matOf v u).det ^ (N i)) ^ p.totalDegree) *
          MvPolynomial.aeval (Matrix.GeneralLinearGroup.mkOfDetNeZero (matOf v u) hdet • x) p := by
    have hcomp :
        (MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (R := K)).toRingHom.comp
            (algebraMap K (MvPolynomial (Fin 2 ⊕ (Fin 2 ⊕ σ)) K)) = algebraMap K K := by
      ext c; simp
    have hQ : ∀ i ∈ p.vars, MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (Q' i) ≠ 0 :=
      fun i _ ↦ by simp only [Q', map_pow, hdet_eval]; exact pow_ne_zero _ hdet
    change (MvPolynomial.aeval (Sum.elim v (Sum.elim u x))).toRingHom (clearDenom P' Q' p) = _
    rw [map_clearDenom (MvPolynomial.aeval (Sum.elim v (Sum.elim u x))).toRingHom hcomp P' Q' p hQ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (Q' i)) ^ p.totalDegree = _
      simp only [Q', map_pow, hdet_eval]
    · refine congrArg (fun φ ↦ MvPolynomial.aeval φ p) (funext fun i ↦ ?_)
      rw [hact (Matrix.GeneralLinearGroup.mkOfDetNeZero (matOf v u) hdet) x i]
      change MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (P' i) /
          MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (Q' i) = _
      simp only [Q', map_pow, hdet_eval, hP'_eval]
      rfl
  have heval_v (v u : Fin 2 → K) (p : MvPolynomial σ K) :
      MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (clearDenom P' Q' p) =
        MvPolynomial.aeval v
          (MvPolynomial.map (MvPolynomial.aeval (Sum.elim u x)).toRingHom
            (eV (clearDenom P' Q' p))) := by
    have hcomp :
        (MvPolynomial.aeval v).toRingHom.comp
            ((MvPolynomial.map (MvPolynomial.aeval (Sum.elim u x)).toRingHom).comp eV.toRingHom) =
          (MvPolynomial.aeval (Sum.elim v (Sum.elim u x))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change MvPolynomial.aeval v (MvPolynomial.map (MvPolynomial.aeval (Sum.elim u x)).toRingHom
          (eV (MvPolynomial.C c))) =
            MvPolynomial.aeval (Sum.elim v (Sum.elim u x)) (MvPolynomial.C c)
        rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 2 ⊕ σ) K)]
        simp only [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      · intro w
        rcases w with j | w' <;> simp [eV, MvPolynomial.sumAlgEquiv_X_inl,
          MvPolynomial.sumAlgEquiv_X_inr]
    exact (RingHom.congr_fun hcomp (clearDenom P' Q' p)).symm
  constructor
  · rintro ⟨g, hg⟩
    let u : Fin 2 → K := fun j ↦ g.val 1 j
    have hu : u ≠ 0 := fun h0 ↦
      ((Matrix.isUnit_iff_isUnit_det g.val).1 g.isUnit).ne_zero (by
        rw [Matrix.det_fin_two, show g.val 1 0 = u 0 from rfl, show g.val 1 1 = u 1 from rfl, h0]
        simp)
    refine ⟨u, hu, fun ⟨⟨p, hpI⟩, μ, d⟩ ↦ ?_⟩
    have hvan_c (c : K) (hc : c ≠ 0) :
        MvPolynomial.aeval (Sum.elim (c • u) x) ((eV (clearDenom P' Q' p)).coeff μ) = 0 := by
      let p_u : MvPolynomial (Fin 2) K :=
        MvPolynomial.C (u 1) * MvPolynomial.X 0 - MvPolynomial.C (u 0) * MvPolynomial.X 1
      let U_v : Set (Fin 2 → K) := { v : Fin 2 → K | MvPolynomial.aeval v p_u ≠ 0 }
      have hU_open : @IsOpen (Fin 2 → K) (affineZariskiTopology K (Fin 2)) U_v := by
        rw [isOpen_affineZariski_iff]
        refine ⟨Ideal.span ({p_u} : Set (MvPolynomial (Fin 2) K)), ?_⟩
        ext v; simp [U_v, MvPolynomial.zeroLocus_span]
      have hU_ne : U_v.Nonempty := by
        by_cases hu0 : u 0 = 0
        · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (funext fun j ↦ by fin_cases j <;> simp [hu0, h1])
          exact ⟨![1, 0], by simp [U_v, p_u, hu0, hu1]⟩
        · exact ⟨![0, 1], by simp [U_v, p_u, hu0]⟩
      have hU_dense : @Dense (Fin 2 → K) (affineZariskiTopology K (Fin 2)) U_v := by
        rw [dense_affineZariski_iff_vanishingIdeal_eq_bot,
          ← MvPolynomial.vanishingIdeal_zariskiClosure U_v]
        let _ : TopologicalSpace (Fin 2 → K) := affineZariskiTopology K (Fin 2)
        have hsub : Set.univ ⊆ MvPolynomial.zariskiClosure K U_v := by
          rw [← closure_affineZariski_eq_zariskiClosure]
          simpa using subset_closure_inter_of_isPreirreducible_of_isOpen
            isIrreducible_affineZariski_univ.isPreirreducible hU_open (by simpa using hU_ne)
        rw [Set.univ_subset_iff.1 hsub, MvPolynomial.vanishingIdeal_univ]
      let q_v : MvPolynomial (Fin 2) K :=
        MvPolynomial.map (MvPolynomial.aeval (Sum.elim (c • u) x)).toRingHom
          (eV (clearDenom P' Q' p))
      have hq_van : q_v ∈ MvPolynomial.vanishingIdeal K U_v := by
        intro v hv
        rw [← heval_v v (c • u) p]
        have hdet_cu : (matOf v (c • u)).det ≠ 0 := by
          have hdet_u : (matOf v u).det ≠ 0 := by
            simpa [U_v, p_u, matOf, Matrix.det_fin_two, mul_comm] using hv
          rw [show (matOf v (c • u)).det = c * (matOf v u).det by
            simp [matOf, Matrix.det_fin_two]; ring]
          exact mul_ne_zero hc hdet_u
        rw [hclear v (c • u) hdet_cu p]
        let g' : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (matOf v (c • u)) hdet_cu
        have hb : g' * g⁻¹ ∈ TauCeti.upperTriangularGroup (Fin 2) K := by
          rw [mem_upperTriangularGroup_finTwo_iff]
          have hrow (j : Fin 2) : g'.val 1 j = c * g.val 1 j := by simp [g', matOf, u]
          have heq10 : (g'.val * g⁻¹.val) 1 0 = c * (g.val * g⁻¹.val) 1 0 := by
            simp [Matrix.mul_apply, Fin.sum_univ_two, hrow]; ring
          rw [show g.val * g⁻¹.val = 1 from by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]]
            at heq10
          simpa [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] using heq10
        have hmemZ : g' • x ∈ MvPolynomial.zeroLocus K I := by
          have hgb : g' • x = (g' * g⁻¹) • (g • x) := by rw [← mul_smul]; simp
          rw [hgb]; exact hB (g' * g⁻¹) hb (g • x) hg
        rw [MvPolynomial.mem_zeroLocus_iff.1 hmemZ p hpI, mul_zero]
      rw [dense_affineZariski_iff_vanishingIdeal_eq_bot.1 hU_dense, Ideal.mem_bot] at hq_van
      simpa [q_v, MvPolynomial.coeff_map] using
        congrArg (fun r : MvPolynomial (Fin 2) K ↦ r.coeff μ) hq_van
    let q_ux := eU ((eV (clearDenom P' Q' p)).coeff μ)
    let polyC : Polynomial K := ∑ k ∈ Finset.range (q_ux.totalDegree + 1), Polynomial.C
      (MvPolynomial.aeval (Sum.elim u x) (eU.symm (MvPolynomial.homogeneousComponent k q_ux))) *
        Polynomial.X ^ k
    have hpolyC_eval (c : K) :
        polyC.eval c = MvPolynomial.aeval (Sum.elim (c • u) x) (eU.symm q_ux) := by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent q_ux, map_sum, map_sum]
      dsimp only [polyC]; rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [aeval_smul_finTwo_homog (MvPolynomial.homogeneousComponent_isHomogeneous k q_ux) c u x,
        mul_comm]
    have hpolyC_zero : polyC = 0 := Polynomial.eq_zero_of_infinite_isRoot polyC
      ((Set.finite_singleton (0 : K)).infinite_compl.mono fun c hc ↦ by
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hpolyC_eval, AlgEquiv.symm_apply_apply]
        exact hvan_c c hc)
    by_cases hd_le : d ≤ q_ux.totalDegree
    · have hcoeff := congrArg (fun r : Polynomial K ↦ r.coeff d) hpolyC_zero
      simpa [polyC, F, q_ux, hd_le] using hcoeff
    · dsimp only [F]
      rw [MvPolynomial.homogeneousComponent_eq_zero (n := d) (φ := q_ux) (by omega),
        map_zero, map_zero]
  · rintro ⟨u, hu, hFu⟩
    let v : Fin 2 → K := if u 0 ≠ 0 then ![0, 1] else ![1, 0]
    have hdet_vu : (matOf v u).det ≠ 0 := by
      by_cases hu0 : u 0 = 0
      · have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (funext fun j ↦ by fin_cases j <;> simp [hu0, h1])
        simp [v, hu0, matOf, Matrix.det_fin_two, hu1]
      · simp [v, hu0, matOf, Matrix.det_fin_two]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (matOf v u) hdet_vu,
      MvPolynomial.mem_zeroLocus_iff.2 fun p hpI ↦ ?_⟩
    let q_u := eV (clearDenom P' Q' p)
    have hmap_zero : MvPolynomial.map (MvPolynomial.aeval (Sum.elim u x)).toRingHom q_u = 0 := by
      ext μ; simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
      have hsum := congrArg (fun r ↦ MvPolynomial.aeval (Sum.elim u x) (eU.symm r))
        (MvPolynomial.sum_homogeneousComponent (eU (q_u.coeff μ)))
      rw [AlgEquiv.symm_apply_apply, map_sum, map_sum] at hsum
      change (MvPolynomial.aeval (Sum.elim u x)) (q_u.coeff μ) = 0
      rw [← hsum]; exact Finset.sum_eq_zero fun d _ ↦ hFu ⟨⟨p, hpI⟩, μ, d⟩
    have h0 := heval_v v u p
    rw [show eV (clearDenom P' Q' p) = q_u from rfl, hmap_zero, map_zero,
      hclear v u hdet_vu p, mul_eq_zero] at h0
    exact h0.resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (pow_ne_zero _ hdet_vu))

/-- Lower-triangular Borel counterpart of `isClosed_affineZariski_gl2Action_of_borelStable`:
if `Z ⊆ σ → K` is Zariski closed and stable under `lowerBorelGL2 K`, then `GL (Fin 2) K • Z` is
Zariski closed in `σ → K`. -/
theorem isClosed_affineZariski_gl2Action_of_lowerBorelStable [IsAlgClosed K]
    [MulAction (GL (Fin 2) K) (σ → K)]
    (P : σ → MvPolynomial ((Fin 2 × Fin 2) ⊕ σ) K) (N : σ → ℕ)
    (hact : ∀ (g : GL (Fin 2) K) (x : σ → K) (i : σ),
      (g • x) i =
        MvPolynomial.aeval (Sum.elim (fun p : Fin 2 × Fin 2 ↦ g.val p.1 p.2) x) (P i) /
          (g.val.det) ^ (N i))
    {Z : Set (σ → K)} (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z)
    (hB : ∀ b ∈ lowerBorelGL2 K, ∀ x ∈ Z, b • x ∈ Z) :
    @IsClosed (σ → K) (affineZariskiTopology K σ)
      {x : σ → K | ∃ g : GL (Fin 2) K, g • x ∈ Z} := by
  let w : GL (Fin 2) K := TauCeti.GL2WeylElement K
  let Z' : Set (σ → K) := (fun y ↦ w • y) ⁻¹' Z
  have hZ'_closed : @IsClosed (σ → K) (affineZariskiTopology K σ) Z' := by
    obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hZ
    let Q : σ → MvPolynomial σ K := fun i ↦ MvPolynomial.aeval
      (Sum.elim (fun p : Fin 2 × Fin 2 ↦ MvPolynomial.C (w.val p.1 p.2)) MvPolynomial.X) (P i) *
        MvPolynomial.C ((w.val.det ^ (N i))⁻¹)
    have hcont : @Continuous (σ → K) (σ → K) (affineZariskiTopology K σ)
        (affineZariskiTopology K σ) (fun y ↦ w • y) := by
      have hfun : (fun y : σ → K ↦ w • y) = (fun y i ↦ MvPolynomial.aeval y (Q i)) := by
        funext y i
        rw [hact w y i, map_mul, MvPolynomial.aeval_C, MvPolynomial.comp_aeval_apply,
          div_eq_mul_inv]
        congr 1
        exact congrArg (fun φ ↦ MvPolynomial.aeval φ (P i)) (funext fun u ↦ by
          rcases u with p | s <;> simp)
      rw [hfun]; exact continuous_affineZariski_poly Q
    exact @IsClosed.preimage _ _ (affineZariskiTopology K σ) (affineZariskiTopology K σ) _
      hcont _ (isClosed_affineZariski_zeroLocus I)
  have hB' : ∀ b ∈ TauCeti.upperTriangularGroup (Fin 2) K, ∀ x ∈ Z', b • x ∈ Z' := by
    intro b hb x hx; change w • (b • x) ∈ Z
    have hwb : w * b * w ∈ lowerBorelGL2 K := by
      rw [mem_lowerBorelGL2_iff]
      have hb10 : b.val 1 0 = 0 := mem_upperTriangularGroup_finTwo_iff.1 hb
      simp [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, w,
        TauCeti.coe_gl2WeylElement, hb10]
    have hsmul : w • (b • x) = (w * b * w) • (w • x) := by
      calc w • (b • x) = (w * b) • x := (mul_smul _ _ _).symm
        _ = (w * b * (w * w)) • x := by rw [TauCeti.gl2WeylElement_mul_self, mul_one]
        _ = (w * b * w) • (w • x) := by simp [mul_smul, mul_assoc]
    rw [hsmul]; exact hB _ hwb _ hx
  rw [show {x : σ → K | ∃ g : GL (Fin 2) K, g • x ∈ Z} =
      {x : σ → K | ∃ g : GL (Fin 2) K, g • x ∈ Z'} by
    ext x; constructor
    · rintro ⟨g, hg⟩; refine ⟨w * g, ?_⟩
      change w • ((w * g) • x) ∈ Z
      rwa [← mul_smul, ← mul_assoc, TauCeti.gl2WeylElement_mul_self, one_mul]
    · rintro ⟨g, hg⟩; exact ⟨w * g, by rwa [mul_smul]⟩]
  exact isClosed_affineZariski_gl2Action_of_borelStable P N hact hZ'_closed hB'

/-- **Borel non-degeneration criterion**: if `Z ⊆ σ → K` is Zariski closed and stable under
`TauCeti.upperTriangularGroup (Fin 2) K`, and every point of `S` lies in `GL (Fin 2) K • Z`, then
every point `x` in `MvPolynomial.zariskiClosure K S` also lies in `GL (Fin 2) K • Z` (and in
particular satisfies `x ∈ Z` or `bruhatShearGL2 K s • x ∈ Z` for some `s : K`). -/
theorem mem_gl2_orbit_of_mem_zariskiClosure_of_borelStable [IsAlgClosed K]
    [MulAction (GL (Fin 2) K) (σ → K)]
    (P : σ → MvPolynomial ((Fin 2 × Fin 2) ⊕ σ) K) (N : σ → ℕ)
    (hact : ∀ (g : GL (Fin 2) K) (x : σ → K) (i : σ),
      (g • x) i =
        MvPolynomial.aeval (Sum.elim (fun p : Fin 2 × Fin 2 ↦ g.val p.1 p.2) x) (P i) /
          (g.val.det) ^ (N i))
    {Z S : Set (σ → K)} (hZ : @IsClosed (σ → K) (affineZariskiTopology K σ) Z)
    (hB : ∀ b ∈ TauCeti.upperTriangularGroup (Fin 2) K, ∀ y ∈ Z, b • y ∈ Z)
    (hS : S ⊆ {y : σ → K | ∃ g : GL (Fin 2) K, g • y ∈ Z})
    {x : σ → K} (hx : x ∈ MvPolynomial.zariskiClosure K S) :
    (∃ g : GL (Fin 2) K, g • x ∈ Z) ∧ (x ∈ Z ∨ ∃ s : K, bruhatShearGL2 K s • x ∈ Z) := by
  have hclosed := isClosed_affineZariski_gl2Action_of_borelStable P N hact hZ hB
  have hsub : MvPolynomial.zariskiClosure K S ⊆ {y : σ → K | ∃ g : GL (Fin 2) K, g • y ∈ Z} := by
    let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
    rw [← closure_affineZariski_eq_zariskiClosure]; exact closure_minimal hS hclosed
  obtain ⟨g, hg⟩ := hsub hx; refine ⟨⟨g, hg⟩, ?_⟩
  rcases gl2_bruhat_decomp g with hgb | ⟨b, hb, s, rfl⟩
  · left
    simpa [← mul_smul] using
      hB g⁻¹ ((TauCeti.upperTriangularGroup (Fin 2) K).inv_mem hgb) (g • x) hg
  · right; refine ⟨s, ?_⟩
    simpa [mul_smul] using
      hB b⁻¹ ((TauCeti.upperTriangularGroup (Fin 2) K).inv_mem hb)
        ((b * bruhatShearGL2 K s) • x) hg

end GL2Saturation

end GL2Borel

/-! ### Zariski subspace openness and rigidity criteria -/

section OrbitRigidity

variable {K σ : Type*} [Field K]

/-- **Degeneration obstruction to openness**: if `x ∈ O ∩ zariskiClosure K S` where `O` and `S`
are disjoint subsets of `V`, then `O` is not open in `V` for the subspace Zariski topology. -/
theorem not_isOpen_of_mem_zariskiClosure_disjoint {O S V : Set (σ → K)}
    (hOV : O ⊆ V) (hSV : S ⊆ V) (hdisj : Disjoint O S)
    {x : σ → K} (hxO : x ∈ O) (hxS : x ∈ MvPolynomial.zariskiClosure K S) :
    ¬ @IsOpen V (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (((↑) : V → σ → K) ⁻¹' O) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  intro hopen
  obtain ⟨U, hU, hUO⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hopen
  have hxU : x ∈ U := show (⟨x, hOV hxO⟩ : V) ∈ ((↑) : V → σ → K) ⁻¹' U from hUO ▸ hxO
  rw [← closure_affineZariski_eq_zariskiClosure] at hxS
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.1 hxS U hU hxU
  have hyO : y ∈ O := show (⟨y, hSV hyS⟩ : V) ∈ ((↑) : V → σ → K) ⁻¹' O from hUO.symm ▸ hyU
  exact Set.disjoint_left.1 hdisj hyO hyS

/-- If `V = ⋃ i, C i` is a finite closed cover in `affineZariskiTopology K σ`, and `O ⊆ C i₀` is
open in `C i₀` and disjoint from `C i` for every `i ≠ i₀`, then `O` is open in `V`. -/
theorem isOpen_affineZariski_subspace_of_disjoint {ι : Type*} [Finite ι]
    {V : Set (σ → K)} (C : ι → Set (σ → K)) {i₀ : ι} {O : Set (σ → K)}
    (hcov : V = ⋃ i, C i)
    (hclosed : ∀ i, @IsClosed (σ → K) (affineZariskiTopology K σ) (C i))
    (hOC : O ⊆ C i₀)
    (hopenC : @IsOpen (C i₀) (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (((↑) : C i₀ → σ → K) ⁻¹' O))
    (hdisj : ∀ i ≠ i₀, Disjoint O (C i)) :
    @IsOpen V (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (((↑) : V → σ → K) ⁻¹' O) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  obtain ⟨U, hU, hUO⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hopenC
  have hOU : O = C i₀ ∩ U := by
    ext x; refine ⟨fun hx ↦ ⟨hOC hx, show (⟨x, hOC hx⟩ : C i₀) ∈ ((↑) : C i₀ → σ → K) ⁻¹' U from
      hUO ▸ hx⟩, fun ⟨hxC, hxU⟩ ↦ show (⟨x, hxC⟩ : C i₀) ∈ ((↑) : C i₀ → σ → K) ⁻¹' O from
      hUO.symm ▸ hxU⟩
  let B : Set (σ → K) := ⋃ i : {i : ι // i ≠ i₀}, C i.val
  have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun i ↦ hclosed i.val
  let U' : Set (σ → K) := U \ B
  have hVO : V ∩ U' = O := by
    ext x; refine ⟨fun ⟨hxV, hxU, hxB⟩ ↦ ?_, fun hxO ↦ ?_⟩
    · rw [hcov, Set.mem_iUnion] at hxV; obtain ⟨i, hxi⟩ := hxV
      by_cases hi : i = i₀
      · subst hi; exact hOU ▸ ⟨hxi, hxU⟩
      · exact (hxB (Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)).elim
    · refine ⟨hcov ▸ Set.mem_iUnion.2 ⟨i₀, hOC hxO⟩, (hOU ▸ hxO).2, fun hxB ↦ ?_⟩
      obtain ⟨⟨i, hi⟩, hxi⟩ := Set.mem_iUnion.1 hxB
      exact Set.disjoint_left.1 (hdisj i hi) hxO hxi
  refine Topology.IsInducing.subtypeVal.isOpen_iff.2 ⟨U', hU.sdiff hB_closed, ?_⟩
  ext ⟨x, hxV⟩; simp only [Set.mem_preimage]
  exact ⟨fun hxU' ↦ hVO ▸ ⟨hxV, hxU'⟩, fun hxO ↦ (hVO ▸ hxO).2⟩

/-- If `C` is a `G`-stable Zariski-closed set not containing `zariskiClosure K (orbit G x₀)`, then
`orbit G x₀` is disjoint from `C`. -/
theorem disjoint_orbit_of_closed_stable {G : Type*} [Group G] [MulAction G (σ → K)]
    {x₀ : σ → K} {C : Set (σ → K)}
    (hC : @IsClosed (σ → K) (affineZariskiTopology K σ) C)
    (hstable : ∀ g : G, ∀ y ∈ C, g • y ∈ C)
    (hnot : ¬ MvPolynomial.zariskiClosure K (MulAction.orbit G x₀) ⊆ C) :
    Disjoint (MulAction.orbit G x₀) C := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [Set.disjoint_left]; rintro y ⟨g, rfl⟩ hyC; apply hnot
  rw [← closure_affineZariski_eq_zariskiClosure]; refine closure_minimal ?_ hC
  rintro _ ⟨h, rfl⟩; exact hstable h x₀ (by simpa using hstable g⁻¹ (g • x₀) hyC)

/-- **Rigidity openness criterion**: if `V = ⋃ i, C i` is a finite pairwise-incomparable cover by
`G`-stable Zariski-closed sets, `C i₀ = zariskiClosure K (orbit G x₀)`, and
`C i₀ \ orbit G x₀ = ⋃ k : κ, D k` is a finite union of Zariski-closed sets, then `orbit G x₀`
is Zariski open in `V`. -/
theorem isOpen_affineZariski_orbit_of_cover {G ι κ : Type*} [Group G] [MulAction G (σ → K)]
    [Finite ι] [Finite κ] {V : Set (σ → K)} (C : ι → Set (σ → K)) (i₀ : ι) (x₀ : σ → K)
    (D : κ → Set (σ → K)) (hcov : V = ⋃ i, C i)
    (hclosed : ∀ i, @IsClosed (σ → K) (affineZariskiTopology K σ) (C i))
    (hstable : ∀ i (g : G), ∀ y ∈ C i, g • y ∈ C i) (hanti : ∀ i j, C i ⊆ C j → i = j)
    (hCi₀ : C i₀ = MvPolynomial.zariskiClosure K (MulAction.orbit G x₀))
    (hbdry : C i₀ \ MulAction.orbit G x₀ = ⋃ k, D k)
    (hD : ∀ k, @IsClosed (σ → K) (affineZariskiTopology K σ) (D k)) :
    @IsOpen V (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (((↑) : V → σ → K) ⁻¹' MulAction.orbit G x₀) := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hOC : MulAction.orbit G x₀ ⊆ C i₀ := hCi₀ ▸ (MvPolynomial.zariskiClosure K).le_closure _
  have hbdry_closed : IsClosed (⋃ k, D k) := isClosed_iUnion_of_finite hD
  have hopenC : @IsOpen (C i₀) (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (((↑) : C i₀ → σ → K) ⁻¹' MulAction.orbit G x₀) := by
    refine Topology.IsInducing.subtypeVal.isOpen_iff.2
      ⟨(⋃ k, D k)ᶜ, hbdry_closed.isOpen_compl, ?_⟩
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, ← hbdry, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h ↦ h hy, fun h _ ↦ h⟩
  refine isOpen_affineZariski_subspace_of_disjoint C hcov hclosed hOC hopenC fun i hi ↦ ?_
  refine disjoint_orbit_of_closed_stable (hclosed i) (hstable i) fun hsub ↦ ?_
  rw [← hCi₀] at hsub; exact hi (hanti i₀ i hsub).symm

/-- If `O ⊆ V` is nonempty, Zariski irreducible, and Zariski open in a Zariski-closed set `V`,
then `MvPolynomial.zariskiClosure K O` is an affine Zariski irreducible component of `V`. -/
theorem zariskiClosure_mem_affineZariskiIrreducibleComponents_of_isOpen {O V : Set (σ → K)}
    (hOV : O ⊆ V) (hV : @IsClosed (σ → K) (affineZariskiTopology K σ) V)
    (hO_irr : @IsIrreducible (σ → K) (affineZariskiTopology K σ) O)
    (hO_open : @IsOpen V (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology K σ))
      (((↑) : V → σ → K) ⁻¹' O)) :
    MvPolynomial.zariskiClosure K O ∈ affineZariskiIrreducibleComponents V := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  rw [mem_affineZariskiIrreducibleComponents_iff]
  have hcl_sub : MvPolynomial.zariskiClosure K O ⊆ V := by
    rw [← closure_affineZariski_eq_zariskiClosure]; exact closure_minimal hOV hV
  refine ⟨⟨hcl_sub, isIrreducible_affineZariski_closure hO_irr⟩, fun U hUV hU hsub ↦ ?_⟩
  obtain ⟨W, hW, hWO⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hO_open
  have hOU : O = V ∩ W := by
    ext x; refine ⟨fun hx ↦ ⟨hOV hx, show (⟨x, hOV hx⟩ : V) ∈ ((↑) : V → σ → K) ⁻¹' W from
      hWO ▸ hx⟩, fun ⟨hxV, hxW⟩ ↦ show (⟨x, hxV⟩ : V) ∈ ((↑) : V → σ → K) ⁻¹' O from
      hWO.symm ▸ hxW⟩
  have hUW : U ∩ W = O := by
    ext x; exact ⟨fun ⟨hxU, hxW⟩ ↦ hOU ▸ ⟨hUV hxU, hxW⟩,
      fun hxO ↦ ⟨hsub ((MvPolynomial.zariskiClosure K).le_closure O hxO), (hOU ▸ hxO).2⟩⟩
  have hU_sub : U ⊆ MvPolynomial.zariskiClosure K (U ∩ W) := by
    rw [← closure_affineZariski_eq_zariskiClosure]
    exact subset_closure_inter_of_isPreirreducible_of_isOpen hU.isPreirreducible hW
      (by rw [hUW]; exact hO_irr.nonempty)
  rwa [hUW] at hU_sub

end OrbitRigidity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for `isClosed_affineZariski_exists_homog_zero`: the locus of singular
`2 × 2` complex matrices `{M | ∃ u ≠ 0, M u = 0}` is Zariski closed in `(Fin 2 × Fin 2) → ℂ`. -/
theorem isClosed_affineZariski_singular_finTwo_complex :
    @IsClosed ((Fin 2 × Fin 2) → ℂ) (affineZariskiTopology ℂ (Fin 2 × Fin 2))
      {M : (Fin 2 × Fin 2) → ℂ | ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        M (0, 0) * u 0 + M (0, 1) * u 1 = 0 ∧ M (1, 0) * u 0 + M (1, 1) * u 1 = 0} := by
  let F : Fin 2 → MvPolynomial (Fin 2 ⊕ (Fin 2 × Fin 2)) ℂ := fun i ↦
    MvPolynomial.X (Sum.inr (i, 0)) * MvPolynomial.X (Sum.inl 0) +
      MvPolynomial.X (Sum.inr (i, 1)) * MvPolynomial.X (Sum.inl 1)
  have hF (i : Fin 2) :
      (MvPolynomial.sumAlgEquiv ℂ (Fin 2) (Fin 2 × Fin 2) (F i)).IsHomogeneous 1 := by
    simp only [F, map_add, map_mul, MvPolynomial.sumAlgEquiv_X_inl,
      MvPolynomial.sumAlgEquiv_X_inr]
    exact ((MvPolynomial.isHomogeneous_X _ 0).C_mul _).add
      ((MvPolynomial.isHomogeneous_X _ 1).C_mul _)
  convert isClosed_affineZariski_exists_homog_zero F (fun _ ↦ 1) hF using 2
  ext M; simp [F, Fin.forall_fin_two, mul_comm]

/-- Sharpness witness for `[IsAlgClosed K]` in `isClosed_affineZariski_exists_homog_zero`: over
`ℝ`, the projection `{x : Fin 1 → ℝ | ∃ u ≠ 0, u 0 ^ 2 + x 0 * u 1 ^ 2 = 0}` contains all
negative squares `-(n : ℝ)^2` yet omits `![1]`, so it is not Zariski closed in `Fin 1 → ℝ`. -/
theorem not_isClosed_affineZariski_exists_homog_zero_real :
    ¬ @IsClosed (Fin 1 → ℝ) (affineZariskiTopology ℝ (Fin 1))
      {x : Fin 1 → ℝ | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ u 0 ^ 2 + x 0 * u 1 ^ 2 = 0} := by
  let S : Set (Fin 1 → ℝ) := {x | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ u 0 ^ 2 + x 0 * u 1 ^ 2 = 0}
  intro hclosed; have hneg (n : ℕ) : (fun _ : Fin 1 ↦ -((n : ℝ) ^ 2)) ∈ S :=
    ⟨![(n : ℝ), 1], fun h0 ↦ by have h1 := congrFun h0 1; simp at h1, by simp⟩
  have hbox : ({x : Fin 1 → ℝ | ∃ n : ℕ, x 0 = -((n : ℝ) ^ 2)} : Set (Fin 1 → ℝ)) =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.range fun n : ℕ ↦ -((n : ℝ) ^ 2)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_range, Fin.forall_fin_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩
  have hinf : (Set.range fun n : ℕ ↦ -((n : ℝ) ^ 2)).Infinite := by
    refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hmn_r : (m : ℝ) = (n : ℝ) := by
      nlinarith [neg_inj.1 hmn, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hmn_r
  have hcl_univ : MvPolynomial.zariskiClosure ℝ S = Set.univ := by
    rw [eq_univ_iff_forall]; intro x
    have hsub : {y : Fin 1 → ℝ | ∃ n : ℕ, y 0 = -((n : ℝ) ^ 2)} ⊆ S := by
      rintro y ⟨n, hy⟩
      have heq : y = fun _ ↦ -((n : ℝ) ^ 2) := funext fun i ↦ by fin_cases i; exact hy
      simpa [heq] using hneg n
    refine (MvPolynomial.zariskiClosure ℝ).monotone hsub ?_
    rw [hbox, MvPolynomial.zariskiClosure_pi_eq_univ (fun _ ↦ hinf)]; trivial
  rw [isClosed_affineZariski_iff_zariskiClosure, hcl_univ] at hclosed
  have h1S : (![1] : Fin 1 → ℝ) ∈ S := by
    change (![1] : Fin 1 → ℝ) ∈ {x | ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ u 0 ^ 2 + x 0 * u 1 ^ 2 = 0}
    rw [← hclosed]; trivial
  obtain ⟨u, hu0, hu_eq⟩ := h1S; simp only [Matrix.cons_val_zero] at hu_eq
  have hu0' : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hu1' : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  exact hu0 (funext fun i ↦ by fin_cases i <;> dsimp <;> first | exact hu0' | exact hu1')

/-- Witness for `mem_zariskiClosure_of_eval_rat`: on `Fin 2 → ℂ`, the rational curve
`t ↦ ![t, 1 / (t + 1)]` lies in `{x | x 0 ≠ 0 ∧ (x 0 + 1) * x 1 = 1}` for all `t ∉ {0, -1}`,
so its value `![0, 1]` at `t = 0` lies in the Zariski closure without lying in the set. -/
theorem mem_zariskiClosure_ratCurve_witness :
    let S : Set (Fin 2 → ℂ) := {x : Fin 2 → ℂ | x 0 ≠ 0 ∧ (x 0 + 1) * x 1 = 1}
    (![0, 1] : Fin 2 → ℂ) ∈ MvPolynomial.zariskiClosure ℂ S \ S := by
  intro S; refine ⟨?_, fun h ↦ h.1 rfl⟩
  let P : Fin 2 → Polynomial ℂ := ![Polynomial.X, 1]
  let Q : Fin 2 → Polynomial ℂ := ![1, Polynomial.X + 1]
  have hQ (i : Fin 2) : (Q i).eval 0 ≠ 0 := by fin_cases i <;> simp [Q]
  have hmem := mem_zariskiClosure_of_eval_rat (k := ℂ) (S := S) P Q hQ
    (F := ({0, -1} : Finset ℂ)) fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      refine ⟨by simpa [P, Q] using ht.1, ?_⟩
      have ht1 : t + 1 ≠ 0 := fun h0 ↦ ht.2 (eq_neg_of_add_eq_zero_left h0)
      simp only [P, Q, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_add, div_one]
      exact mul_div_cancel₀ 1 ht1
  convert hmem using 1; ext i; fin_cases i <;> simp [P, Q]

end Witnesses

end AlgebraicGeometry
