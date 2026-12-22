/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import PaperLib.RingTheory.Regular.Permutability
import PaperLib.RingTheory.Regular.Transformation
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Hilbert Functions, Stabilization, and Reducedness of Homogeneous Complete Intersections

Over a field $K$ and the standard graded polynomial ring $T = K[X_0, \dots, X_n]$, this module
develops the Hilbert-function calculus, exact Hilbert series, Artinian and codimension-$n$
stabilization thresholds, saturation criteria, degree threshold for non-reducedness, and
$\mathrm{Proj}$-reducedness / square-factor obstructions for homogeneous complete intersections.

## Main declarations

* `MvPolynomial.hilbertFun_eq_finrank_quotientPiece`, `MvPolynomial.hilbertFun_anti`,
  `MvPolynomial.mem_of_le_of_hilbertFun_eq`, `MvPolynomial.eq_of_le_of_hilbertFun_eq`
* `MvPolynomial.isSMulRegular_quotient_iff_colon_eq`,
  `MvPolynomial.hilbertFun_sup_span_singleton_add`,
  `MvPolynomial.hilbertFun_sup_span_singleton_of_lt`,
  `MvPolynomial.hilbertFun_eq_of_sup_span_singleton_eq`
* `MvPolynomial.pos_deg_of_isRegular_mvPolynomial`, `MvPolynomial.hilbertSeries_mvPolynomial`,
  `MvPolynomial.hilbertSeries_completeIntersection`,
  `MvPolynomial.hilbertFun_completeIntersection_artinian_eq_zero`,
  `MvPolynomial.sum_hilbertFun_completeIntersection_artinian`,
  `MvPolynomial.hilbertSeries_completeIntersection_codim_n`,
  `MvPolynomial.hilbertFun_completeIntersection_codim_n_eq_prod`
* `MvPolynomial.isSaturated_of_exists_irrelevant_isSMulRegular`,
  `MvPolynomial.exists_linearForm_isSMulRegular_of_exists_pos_isSMulRegular`,
  `MvPolynomial.exists_linearForm_sq_mul_of_large_degree`
* `MvPolynomial.isReduced_proj_iff_isRadical_of_isSaturated`,
  `MvPolynomial.not_exists_sq_mul_of_isRadical_completeIntersection`
* `MvPolynomial.hilbertFun_rat_quadric_cube_codim_two`,
  `MvPolynomial.hilbertFun_rat_quadric_cube_artinian`,
  `MvPolynomial.exists_linearForm_sq_mul_rat_witness`,
  `MvPolynomial.not_isRadical_rat_quadric_cube`,
  `MvPolynomial.isReduced_proj_span_X_zero_rat`,
  `MvPolynomial.not_isReduced_proj_span_X_zero_sq_rat`

## References

* Meghana Bhat, Ronnie Sebastian, *On the variety of sum of powers of certain complete
  intersection forms*, arXiv:2610.21544 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace MvPolynomial

open Finset RingTheory.Sequence TauCeti.GradedAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Bridge between `hilbertFun` and `TauCeti.GradedAlgebra.quotientPiece` -/

/-- The Hilbert function `MvPolynomial.hilbertFun K n I m` equals the `K`-dimension of the
descended degree-`m` piece `TauCeti.GradedAlgebra.quotientPiece` of `K[X_0, ..., X_n] ⧸ I`. -/
theorem hilbertFun_eq_finrank_quotientPiece (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ) :
    hilbertFun K n I m =
      Module.finrank K (quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I m) :=
  (homogeneousQuotientLinearEquiv K n I m).finrank_eq

section HilbertBridge

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def quotientPieceFactorMap
    {I J : Ideal (MvPolynomial (Fin (n + 1)) K)} (hIJ : I ≤ J) (m : ℕ) :
    quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I m →ₗ[K]
      quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) J m :=
  let φ : MvPolynomial (Fin (n + 1)) K ⧸ I →ₐ[K] MvPolynomial (Fin (n + 1)) K ⧸ J :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ K J) fun _ hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)
  φ.toLinearMap.restrict (p := quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I m)
    (q := quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) J m) fun _ hx ↦ by
      obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ I).mp hx
      exact mk_mem_quotientPiece _ J hp

private lemma quotientPieceFactorMap_surjective
    {I J : Ideal (MvPolynomial (Fin (n + 1)) K)} (hIJ : I ≤ J) (m : ℕ) :
    Function.Surjective (quotientPieceFactorMap hIJ m) := by
  rintro ⟨y, hy⟩
  obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ J).mp hy
  exact ⟨⟨Ideal.Quotient.mk I p, mk_mem_quotientPiece _ I hp⟩, Subtype.ext rfl⟩

/-- Antitonicity of the Hilbert function with respect to ideal inclusion: if `I ≤ J`, then
`hilbertFun K n J m ≤ hilbertFun K n I m` in every degree `m`. -/
theorem hilbertFun_anti {I J : Ideal (MvPolynomial (Fin (n + 1)) K)} (hIJ : I ≤ J) (m : ℕ) :
    hilbertFun K n J m ≤ hilbertFun K n I m := by
  rw [hilbertFun_eq_finrank_quotientPiece, hilbertFun_eq_finrank_quotientPiece]
  exact LinearMap.finrank_le_finrank_of_surjective (quotientPieceFactorMap_surjective hIJ m)

/-- Single-degree equality criterion: if `I ≤ J` have the same Hilbert function value in degree `m`,
then every homogeneous element of `J` of degree `m` belongs to `I`. -/
theorem mem_of_le_of_hilbertFun_eq {I J : Ideal (MvPolynomial (Fin (n + 1)) K)} (hIJ : I ≤ J)
    {m : ℕ} (hdim : hilbertFun K n I m = hilbertFun K n J m)
    {p : MvPolynomial (Fin (n + 1)) K} (hpJ : p ∈ J) (hpm : p.IsHomogeneous m) : p ∈ I := by
  rw [hilbertFun_eq_finrank_quotientPiece, hilbertFun_eq_finrank_quotientPiece] at hdim
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    (quotientPieceFactorMap_surjective hIJ m)
  have hzero : quotientPieceFactorMap hIJ m
      ⟨Ideal.Quotient.mk I p, mk_mem_quotientPiece _ I hpm⟩ = 0 :=
    Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hpJ)
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (congrArg Subtype.val (hinj (hzero.trans (map_zero _).symm)))

/-- If `I ≤ J`, `J` is homogeneous, and `I` and `J` have the same Hilbert function in every degree,
then `I = J`. -/
theorem eq_of_le_of_hilbertFun_eq {I J : Ideal (MvPolynomial (Fin (n + 1)) K)} (hIJ : I ≤ J)
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    (hdim : ∀ m, hilbertFun K n I m = hilbertFun K n J m) : I = J := by
  refine le_antisymm hIJ fun p hpJ ↦ ?_
  rw [← sum_homogeneousComponent p]
  exact I.sum_mem fun m _ ↦ mem_of_le_of_hilbertFun_eq hIJ (hdim m)
    (homogeneousComponent_mem_of_mem hJ hpJ m) (homogeneousComponent_isHomogeneous m p)

private lemma finrank_quotientPiece_quotientPiece_span_singleton
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (h : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    Module.finrank K
        (quotientPiece (quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I)
          (Ideal.span {Ideal.Quotient.mk I h}) k) =
      Module.finrank K
        (quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) (I ⊔ Ideal.span {h}) k) := by
  have hmap := map_quotientPiece_quotientPiece
    (homogeneousSubmodule (Fin (n + 1)) K) I (Ideal.span {h}) k
  let e := (DoubleQuot.quotQuotEquivQuotSupₐ K I (Ideal.span {h})).toLinearEquiv
  have hdim := (e.finrank_map_eq _).symm.trans (congrArg
    (fun q : Submodule K (MvPolynomial (Fin (n + 1)) K ⧸ (I ⊔ Ideal.span {h})) ↦
      Module.finrank K q) hmap)
  rwa [Ideal.map_span, Set.image_singleton] at hdim

/-- Adding a homogeneous regular element `h` of degree `d` modulo a homogeneous ideal `I` subtracts
`hilbertFun K n I m` from `hilbertFun K n I (m + d)`. -/
theorem hilbertFun_sup_span_singleton_add {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    {h : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hh : h.IsHomogeneous d)
    (hreg : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ I) h) (m : ℕ) :
    hilbertFun K n (I ⊔ Ideal.span {h}) (m + d) + hilbertFun K n I m =
      hilbertFun K n I (m + d) := by
  rw [hilbertFun_eq_finrank_quotientPiece, hilbertFun_eq_finrank_quotientPiece,
    hilbertFun_eq_finrank_quotientPiece]
  let _ := gradedAlgebraQuotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I hI
  have hleft : IsLeftRegular (Ideal.Quotient.mk I h) := fun x y hxy ↦ hreg (by
    simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hxy)
  have hstep := finrank_quotientPiece_span_singleton_add
    (quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I)
    (mk_mem_quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I hh) hleft m
  rwa [finrank_quotientPiece_quotientPiece_span_singleton, add_comm d m] at hstep

/-- Quotienting a homogeneous ideal `I` by a homogeneous element `h` of degree `d` does not change
the Hilbert function in degrees strictly below `d`. -/
theorem hilbertFun_sup_span_singleton_of_lt {I : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    {h : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hh : h.IsHomogeneous d) {m : ℕ} (hm : m < d) :
    hilbertFun K n (I ⊔ Ideal.span {h}) m = hilbertFun K n I m := by
  rw [hilbertFun_eq_finrank_quotientPiece, hilbertFun_eq_finrank_quotientPiece]
  let _ := gradedAlgebraQuotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I hI
  have hstep := finrank_quotientPiece_span_singleton_of_lt
    (quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I)
    (mk_mem_quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I hh) hm
  rwa [finrank_quotientPiece_quotientPiece_span_singleton] at hstep

/-- If `h` is a homogeneous element of positive degree `d ≥ 1` that is regular modulo both
homogeneous ideals `I` and `J`, and `I ⊔ Ideal.span {h} = J ⊔ Ideal.span {h}`, then `I` and `J`
have the same Hilbert function in every degree. -/
theorem hilbertFun_eq_of_sup_span_singleton_eq {I J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K))
    {h : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hh : h.IsHomogeneous d) (hd : 1 ≤ d)
    (hregI : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ I) h)
    (hregJ : IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ J) h)
    (hsup : I ⊔ Ideal.span {h} = J ⊔ Ideal.span {h}) (m : ℕ) :
    hilbertFun K n I m = hilbertFun K n J m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmd : m < d
    · rw [← hilbertFun_sup_span_singleton_of_lt hI hh hmd, hsup,
        hilbertFun_sup_span_singleton_of_lt hJ hh hmd]
    · have hsub : m - d + d = m := Nat.sub_add_cancel (Nat.le_of_not_lt hmd)
      have hI' := hilbertFun_sup_span_singleton_add hI hh hregI (m - d)
      have hJ' := hilbertFun_sup_span_singleton_add hJ hh hregJ (m - d)
      rw [hsub] at hI' hJ'
      rw [← hI', ← hJ', hsup, ih (m - d) (by omega)]

end HilbertBridge

/-- Over any commutative ring `R`, an element `h : R` is regular on `R ⧸ I` if and only if
the colon ideal `I.colon {h}` equals `I`. -/
theorem isSMulRegular_quotient_iff_colon_eq {R : Type*} [CommRing R] (I : Ideal R) (h : R) :
    IsSMulRegular (R ⧸ I) h ↔ I.colon {h} = I := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  refine ⟨fun hreg ↦ le_antisymm (fun x hx ↦ hreg x ?_) Ideal.le_colon, fun hcol x hx ↦ ?_⟩
  · simpa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hx
  · rw [← hcol, Submodule.mem_colon_singleton]
    simpa [smul_eq_mul, mul_comm] using hx

/-! ### 2. Positivity, Hilbert series, Artinian vanishing, and codimension-`n` stabilization -/

private lemma mem_idealOfVars_of_isHomogeneous_pos {R : Type*} [CommRing R] {m d : ℕ}
    {p : MvPolynomial (Fin (m + 1)) R} (hp : p.IsHomogeneous d) (hd : 1 ≤ d) :
    p ∈ idealOfVars (Fin (m + 1)) R := by
  simpa only [pow_one] using (mem_pow_idealOfVars_iff 1 p).mpr fun s hs ↦ by
    rw [Finsupp.degree_eq_weight_one]
    change 1 ≤ (Finsupp.weight (1 : Fin (m + 1) → ℕ)) s
    rw [hp (mem_support_iff.mp hs)]
    exact hd

/-- The Hilbert series of `K[X_0, ..., X_n]` satisfies
`(∑_m dim_K(K[X_0, ..., X_n]_m) t^m) * (1 - t)^(n + 1) = 1` in `PowerSeries ℤ`. -/
theorem hilbertSeries_mvPolynomial (K : Type*) [Field K] (n : ℕ) :
    PowerSeries.mk (fun m ↦
      (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K m) : ℤ)) *
        (1 - PowerSeries.X) ^ (n + 1) = 1 := by
  simpa using mk_finrank_mul_prod_one_sub_X_pow (homogeneousSubmodule (Fin (n + 1)) K) ℤ
    (f := X (R := K)) (d := fun _ ↦ 1) (isHomogeneous_X K)
    (by simpa [aeval_X_left] using Function.bijective_id) (fun _ ↦ one_ne_zero)

section CompleteIntersectionSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- Every entry of a homogeneous regular sequence in `K[X_0, ..., X_n]` is nonzero and has
strictly positive degree. -/
theorem pos_deg_of_isRegular_mvPolynomial {r : ℕ} {f : Fin r → MvPolynomial (Fin (n + 1)) K}
    {a : Fin r → ℕ}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) :
    ∀ i, f i ≠ 0 ∧ 1 ≤ a i := by
  intro i
  have htop : Ideal.ofList (List.ofFn f) ≠ ⊤ := fun h ↦
    hreg.top_ne_smul (by rw [h, Ideal.smul_eq_mul, Ideal.mul_top])
  have htake_ne_top : Ideal.ofList ((List.ofFn f).take i.val) ≠ ⊤ :=
    ne_top_of_le_ne_top htop (Ideal.span_mono fun _ hx ↦ List.mem_of_mem_take hx)
  have hsmul : IsSMulRegular
      (MvPolynomial (Fin (n + 1)) K ⧸ Ideal.ofList ((List.ofFn f).take i.val)) (f i) := by
    have h0 := hreg.toIsWeaklyRegular.regular_mod_prev i.val (by simp)
    rwa [List.getElem_ofFn, Ideal.smul_eq_mul, Ideal.mul_top] at h0
  have hf_ne : f i ≠ 0 := by
    intro hf0
    have hnt : Nontrivial
        (MvPolynomial (Fin (n + 1)) K ⧸ Ideal.ofList ((List.ofFn f).take i.val)) :=
      Ideal.Quotient.nontrivial_iff.mpr htake_ne_top
    exact one_ne_zero (hsmul (by simp [hf0]) :
      (1 : MvPolynomial (Fin (n + 1)) K ⧸ Ideal.ofList ((List.ofFn f).take i.val)) = 0)
  refine ⟨hf_ne, ?_⟩
  by_contra hlt
  have htot : (f i).totalDegree = 0 := (show a i = 0 by omega) ▸ (hhom i).totalDegree hf_ne
  have hC : f i = C ((f i).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot
  have hc_ne : (f i).coeff 0 ≠ 0 := fun hc0 ↦ hf_ne (by rw [hC, hc0, map_zero])
  have hu : IsUnit (f i) := hC ▸ (IsUnit.mk0 _ hc_ne).map C
  exact htop (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (List.mem_ofFn.mpr ⟨i, rfl⟩)) hu)

/-- The exact Hilbert series of a homogeneous complete intersection: for any weakly regular
sequence `f : Fin r → K[X_0, ..., X_n]` of homogeneous polynomials of degrees `a : Fin r → ℕ`,
`(∑_m H(T / (f), m) t^m) * (1 - t)^(n + 1) = ∏ i, (1 - t^(a i))` in `PowerSeries ℤ`. -/
theorem hilbertSeries_completeIntersection {r : ℕ}
    {f : Fin r → MvPolynomial (Fin (n + 1)) K} {a : Fin r → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) :
    PowerSeries.mk (fun m ↦ (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ)) *
        (1 - PowerSeries.X) ^ (n + 1) =
      ∏ i : Fin r, (1 - PowerSeries.X ^ a i) := by
  let fs : List (MvPolynomial (Fin (n + 1)) K × ℕ) := List.ofFn fun i ↦ (f i, a i)
  have hhom_fs : ∀ p ∈ fs, p.1 ∈ homogeneousSubmodule (Fin (n + 1)) K p.2 := by
    intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact hhom i
  have hmap_fst : fs.map Prod.fst = List.ofFn f := by simp [fs, List.map_ofFn, Function.comp_def]
  have hser := mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (homogeneousSubmodule (Fin (n + 1)) K) fs hhom_fs (hmap_fst ▸ hreg)
  rw [hmap_fst] at hser
  have hfun : PowerSeries.mk (fun m ↦ (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ)) =
      PowerSeries.mk (fun m ↦ (Module.finrank K (quotientPiece
        (homogeneousSubmodule (Fin (n + 1)) K) (Ideal.ofList (List.ofFn f)) m) : ℤ)) := by
    congr 1; ext m; rw [hilbertFun_eq_finrank_quotientPiece]
  have hprod : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
      ∏ i : Fin r, (1 - PowerSeries.X ^ a i) := by
    simp [fs, List.map_ofFn, Function.comp_def, List.prod_ofFn]
  rw [hfun, hser, hprod, mul_right_comm, hilbertSeries_mvPolynomial, one_mul]

private lemma isUnit_one_sub_X_pow (k : ℕ) :
    IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ k) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow k

private lemma prod_one_sub_X_pow_eq_mul_geom {r : ℕ} (a : Fin r → ℕ) :
    ∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ) ^ a i) =
      (∏ i : Fin r, ∑ j ∈ range (a i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
        (1 - PowerSeries.X) ^ r := by
  calc
    ∏ i : Fin r, (1 - (PowerSeries.X : PowerSeries ℤ) ^ a i)
      = ∏ i : Fin r, ((∑ j ∈ range (a i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
          (1 - PowerSeries.X)) :=
        prod_congr rfl fun i _ ↦ (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) (a i)).symm
    _ = (∏ i : Fin r, ∑ j ∈ range (a i), (PowerSeries.X : PowerSeries ℤ) ^ j) *
          (1 - PowerSeries.X) ^ r := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

private noncomputable def geomProdPoly {r : ℕ} (a : Fin r → ℕ) : Polynomial ℤ :=
  ∏ i : Fin r, ∑ j ∈ range (a i), (Polynomial.X : Polynomial ℤ) ^ j

private lemma coe_geomProdPoly {r : ℕ} (a : Fin r → ℕ) :
    (geomProdPoly a : PowerSeries ℤ) =
      ∏ i : Fin r, ∑ j ∈ range (a i), (PowerSeries.X : PowerSeries ℤ) ^ j := by
  change Polynomial.coeToPowerSeries.ringHom (geomProdPoly a) = _
  simp [geomProdPoly, map_prod, map_sum, map_pow]

private lemma natDegree_geomProdPoly_le {r : ℕ} (a : Fin r → ℕ) :
    (geomProdPoly a).natDegree ≤ ∑ i : Fin r, (a i - 1) := by
  refine (Polynomial.natDegree_prod_le univ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  exact (Polynomial.natDegree_X_pow_le j).trans (by omega)

private lemma sum_tsub_one_add {r : ℕ} {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (∑ i : Fin r, (a i - 1)) + r = ∑ i : Fin r, a i := by
  calc
    (∑ i : Fin r, (a i - 1)) + r
      = (∑ i : Fin r, (a i - 1)) + ∑ _i : Fin r, 1 := by simp
    _ = ∑ i : Fin r, (a i - 1 + 1) := sum_add_distrib.symm
    _ = ∑ i : Fin r, a i := sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (ha i)

private lemma eval_one_geomProdPoly {r : ℕ} (a : Fin r → ℕ) :
    (geomProdPoly a).eval 1 = ∏ i : Fin r, (a i : ℤ) := by
  change Polynomial.evalRingHom 1 (geomProdPoly a) = _
  simp [geomProdPoly, map_prod, map_sum, map_pow]

private lemma hilbertSeries_completeIntersection_artinian_eq
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) :
    PowerSeries.mk (fun m ↦ (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ)) =
      (geomProdPoly a : PowerSeries ℤ) := by
  apply (isUnit_one_sub_X_pow (n + 1)).mul_right_cancel
  rw [hilbertSeries_completeIntersection hreg hhom, prod_one_sub_X_pow_eq_mul_geom,
    coe_geomProdPoly]

/-- **Artinian complete-intersection vanishing**: for a homogeneous weakly regular sequence of
length `n + 1` in `K[X_0, ..., X_n]` with positive degrees `a : Fin (n + 1) → ℕ`, the Hilbert
function vanishes in all degrees `m` satisfying `∑ i, a i ≤ m + n`. -/
theorem hilbertFun_completeIntersection_artinian_eq_zero
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) (ha : ∀ i, 1 ≤ a i)
    {m : ℕ} (hm : ∑ i : Fin (n + 1), a i ≤ m + n) :
    hilbertFun K n (Ideal.ofList (List.ofFn f)) m = 0 := by
  have hcoeff : (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ) = (geomProdPoly a).coeff m := by
    have h := congrArg (PowerSeries.coeff m)
      (hilbertSeries_completeIntersection_artinian_eq hreg hhom)
    simpa [Polynomial.coeff_coe] using h
  have hdeg : (geomProdPoly a).natDegree < m := by
    have := natDegree_geomProdPoly_le a; have := sum_tsub_one_add ha; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg] at hcoeff
  exact Nat.cast_eq_zero.mp hcoeff

/-- **Total dimension of an Artinian homogeneous complete intersection**: for a homogeneous weakly
regular sequence of length `n + 1` in `K[X_0, ..., X_n]` with positive degrees `a`, summing the
Hilbert function over `Finset.range M` for any `M` with `∑ i, a i ≤ M + n` equals `∏ i, a i`. -/
theorem sum_hilbertFun_completeIntersection_artinian
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) (ha : ∀ i, 1 ≤ a i)
    {M : ℕ} (hM : ∑ i : Fin (n + 1), a i ≤ M + n) :
    ∑ m ∈ range M, hilbertFun K n (Ideal.ofList (List.ofFn f)) m = ∏ i : Fin (n + 1), a i := by
  have hser := hilbertSeries_completeIntersection_artinian_eq hreg hhom
  have hdeg : (geomProdPoly a).natDegree < M := by
    have := natDegree_geomProdPoly_le a; have := sum_tsub_one_add ha; omega
  have hint : ((∑ m ∈ range M, hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℕ) : ℤ) =
      ((∏ i : Fin (n + 1), a i : ℕ) : ℤ) := by
    push_cast
    calc
      ∑ m ∈ range M, (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ)
        = ∑ m ∈ range M, (geomProdPoly a).coeff m := sum_congr rfl fun m _ ↦ by
            simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff m) hser
      _ = (geomProdPoly a).eval 1 := by rw [Polynomial.eval_eq_sum_range' hdeg]; simp
      _ = ∏ i : Fin (n + 1), (a i : ℤ) := eval_one_geomProdPoly a
  exact_mod_cast hint

/-- **Codimension-`n` complete-intersection Hilbert series**: for a homogeneous weakly regular
sequence `f : Fin n → K[X_0, ..., X_n]` of degrees `a : Fin n → ℕ`,
`(∑_m H(T / (f), m) t^m) * (1 - t) = ∏ i, ∑ j < a i, t^j` in `PowerSeries ℤ`. -/
theorem hilbertSeries_completeIntersection_codim_n
    {f : Fin n → MvPolynomial (Fin (n + 1)) K} {a : Fin n → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) :
    PowerSeries.mk (fun m ↦ (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ)) *
        (1 - PowerSeries.X) =
      ∏ i : Fin n, ∑ j ∈ range (a i), (PowerSeries.X : PowerSeries ℤ) ^ j := by
  apply (isUnit_one_sub_X_pow n).mul_right_cancel
  rw [mul_assoc, ← pow_succ', hilbertSeries_completeIntersection hreg hhom,
    prod_one_sub_X_pow_eq_mul_geom]

private lemma coeff_eq_sum_coeff_mul_one_sub_X (H : PowerSeries ℤ) (b : ℕ) :
    PowerSeries.coeff b H = ∑ k ∈ range (b + 1), PowerSeries.coeff k (H * (1 - PowerSeries.X)) := by
  induction b with
  | zero =>
    rw [range_one, sum_singleton, mul_sub, mul_one, map_sub, ← pow_one PowerSeries.X,
      PowerSeries.coeff_mul_X_pow']
    simp
  | succ b ih =>
    rw [sum_range_succ, ← ih, mul_sub, mul_one, map_sub, ← pow_one PowerSeries.X,
      PowerSeries.coeff_mul_X_pow']
    simp

/-- **Codimension-`n` Hilbert-function stabilization**: for a homogeneous weakly regular sequence
`f : Fin n → K[X_0, ..., X_n]` of positive degrees `a : Fin n → ℕ`, the Hilbert function of
`J := Ideal.ofList (List.ofFn f)` stabilizes to the Bézout degree `∏ i, a i` in all degrees `b`
satisfying `∑ i, a i ≤ b + n`. -/
theorem hilbertFun_completeIntersection_codim_n_eq_prod
    {f : Fin n → MvPolynomial (Fin (n + 1)) K} {a : Fin n → ℕ}
    (hreg : IsWeaklyRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i)) (ha : ∀ i, 1 ≤ a i)
    {b : ℕ} (hb : ∑ i : Fin n, a i ≤ b + n) :
    hilbertFun K n (Ideal.ofList (List.ofFn f)) b = ∏ i : Fin n, a i := by
  let H : PowerSeries ℤ :=
    PowerSeries.mk fun m ↦ (hilbertFun K n (Ideal.ofList (List.ofFn f)) m : ℤ)
  have hmul : H * (1 - PowerSeries.X) = (geomProdPoly a : PowerSeries ℤ) :=
    (hilbertSeries_completeIntersection_codim_n hreg hhom).trans (coe_geomProdPoly a).symm
  have hdeg : (geomProdPoly a).natDegree < b + 1 := by
    have := natDegree_geomProdPoly_le a; have := sum_tsub_one_add ha; omega
  have hint : ((hilbertFun K n (Ideal.ofList (List.ofFn f)) b : ℕ) : ℤ) =
      ((∏ i : Fin n, a i : ℕ) : ℤ) := by
    push_cast
    calc
      (hilbertFun K n (Ideal.ofList (List.ofFn f)) b : ℤ)
        = PowerSeries.coeff b H := by simp [H]
      _ = ∑ k ∈ range (b + 1), PowerSeries.coeff k (H * (1 - PowerSeries.X)) :=
          coeff_eq_sum_coeff_mul_one_sub_X H b
      _ = ∑ k ∈ range (b + 1), (geomProdPoly a).coeff k := by simp [hmul, Polynomial.coeff_coe]
      _ = (geomProdPoly a).eval 1 := by rw [Polynomial.eval_eq_sum_range' hdeg]; simp
      _ = ∏ i : Fin n, (a i : ℤ) := eval_one_geomProdPoly a
  exact_mod_cast hint

end CompleteIntersectionSeries

/-! ### 3. Saturation, regular linear forms, and non-reducedness degree threshold -/

section SaturationAndThreshold

/-- Over any internally `ℕ`-graded commutative ring `A`, if a homogeneous ideal `J` admits a
regular element inside the irrelevant ideal `HomogeneousIdeal.irrelevant 𝒜`, then `J` is
saturated. -/
theorem isSaturated_of_exists_irrelevant_isSMulRegular {A σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {J : HomogeneousIdeal 𝒜}
    (hex : ∃ g ∈ HomogeneousIdeal.irrelevant 𝒜, IsSMulRegular (A ⧸ J.toIdeal) g) :
    J.IsSaturated := by
  obtain ⟨g, hg, hreg⟩ := hex
  intro x hx
  have hsmul : g • Ideal.Quotient.mk J.toIdeal x = 0 := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hx g hg)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hreg.right_eq_zero_of_smul hsmul)

/-- Over an infinite field `K`, if an ideal `J` of `K[X_0, ..., X_n]` admits a homogeneous regular
element of positive degree `d ≥ 1`, then it admits a homogeneous regular linear form `ℓ` of degree
`1`. -/
theorem exists_linearForm_isSMulRegular_of_exists_pos_isSMulRegular
    {K : Type*} [Field K] [Infinite K] {n : ℕ} {J : Ideal (MvPolynomial (Fin (n + 1)) K)}
    (hex : ∃ d ≥ 1, ∃ g : MvPolynomial (Fin (n + 1)) K,
      g.IsHomogeneous d ∧ IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ J) g) :
    ∃ ℓ : MvPolynomial (Fin (n + 1)) K,
      ℓ.IsHomogeneous 1 ∧ IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ J) ℓ := by
  obtain ⟨d, hd, g, hg_hom, hg_reg⟩ := hex
  let T := MvPolynomial (Fin (n + 1)) K
  have : Finite {p // p ∈ associatedPrimes T (T ⧸ J)} :=
    (associatedPrimes.finite T (T ⧸ J)).to_subtype
  let V := homogeneousSubmodule (Fin (n + 1)) K 1
  let W : {p // p ∈ associatedPrimes T (T ⧸ J)} → Submodule K V :=
    fun p ↦ (p.val.restrictScalars K).comap V.subtype
  have hne_top : ∀ p, W p ≠ ⊤ := by
    intro p htop
    have hvars_le : idealOfVars (Fin (n + 1)) K ≤ p.val := by
      rw [idealOfVars, Ideal.span_le]; rintro _ ⟨i, rfl⟩
      exact (htop ▸ Submodule.mem_top : (⟨X i, isHomogeneous_X K i⟩ : V) ∈ W p)
    have hg_mem : g ∈ ⋃ q ∈ associatedPrimes T (T ⧸ J), (q : Set T) :=
      Set.mem_biUnion p.property (hvars_le (mem_idealOfVars_of_isHomogeneous_pos hg_hom hd))
    rw [biUnion_associatedPrimes_eq_compl_regular T (T ⧸ J)] at hg_mem
    exact hg_mem hg_reg
  obtain ⟨⟨ℓ, hℓ_hom⟩, hℓ_avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hne_top
  refine ⟨ℓ, hℓ_hom, ?_⟩
  by_contra hnot
  have hmem : ℓ ∈ ⋃ q ∈ associatedPrimes T (T ⧸ J), (q : Set T) := by
    rw [biUnion_associatedPrimes_eq_compl_regular T (T ⧸ J)]; exact hnot
  obtain ⟨p, hp_ass, hℓp⟩ := Set.mem_iUnion₂.mp hmem
  exact hℓ_avoid ⟨p, hp_ass⟩ hℓp

/-- **Non-reducedness degree threshold for homogeneous complete intersections**: over an infinite
field `K`, let `f : Fin (n + 1) → K[X_0, ..., X_n]` be a homogeneous regular sequence of degrees
`a : Fin (n + 1) → ℕ`. If `(∑ i : Fin n, a i.castSucc) + 2 ≤ a (Fin.last n) + n`, then there exist
a nonzero linear form `ℓ` and a homogeneous polynomial `g` of degree `a (Fin.last n) - 2` such that
replacing `f (Fin.last n)` by `ℓ ^ 2 * g` preserves both the generated ideal and regularity of the
sequence. -/
theorem exists_linearForm_sq_mul_of_large_degree {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {f : Fin (n + 1) → MvPolynomial (Fin (n + 1)) K} {a : Fin (n + 1) → ℕ}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i))
    (hdeg : (∑ i : Fin n, a i.castSucc) + 2 ≤ a (Fin.last n) + n) :
    ∃ ℓ g : MvPolynomial (Fin (n + 1)) K,
      ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ g.IsHomogeneous (a (Fin.last n) - 2) ∧
        Ideal.ofList (List.ofFn f) =
          Ideal.ofList (List.ofFn (Fin.snoc (fun i : Fin n ↦ f i.castSucc) (ℓ ^ 2 * g))) ∧
        IsRegular (MvPolynomial (Fin (n + 1)) K)
          (List.ofFn (Fin.snoc (fun i : Fin n ↦ f i.castSucc) (ℓ ^ 2 * g))) := by
  let T := MvPolynomial (Fin (n + 1)) K
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) K
  let f' : Fin n → T := fun i ↦ f i.castSucc
  let J : Ideal T := Ideal.ofList (List.ofFn f')
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hhom
  have ha' : ∀ i : Fin n, 1 ≤ a i.castSucc := fun i ↦ (hpos i.castSucc).2
  have hn_le_sum : n ≤ ∑ i : Fin n, a i.castSucc :=
    (by simp : n = ∑ _i : Fin n, 1).trans_le (sum_le_sum fun i _ ↦ ha' i)
  have hadd2 : 2 + (a (Fin.last n) - 2) = a (Fin.last n) := by omega
  have hlist : List.ofFn f = List.ofFn f' ++ [f (Fin.last n)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
  have hreg_split : IsWeaklyRegular T (List.ofFn f') ∧
      IsSMulRegular (T ⧸ J) (f (Fin.last n)) := by
    have hw := hreg.toIsWeaklyRegular
    rwa [hlist, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
      Ideal.smul_eq_mul, Ideal.mul_top] at hw
  obtain ⟨ℓ, hℓ_hom, hℓ_reg⟩ :=
    exists_linearForm_isSMulRegular_of_exists_pos_isSMulRegular (J := J)
      ⟨a (Fin.last n), (hpos (Fin.last n)).2, f (Fin.last n), hhom (Fin.last n), hreg_split.2⟩
  have hJ_ne_top : J ≠ ⊤ := fun hJtop ↦ by
    have hle : J ≤ Ideal.ofList (List.ofFn f) := by
      rw [hlist, Ideal.ofList_append]; exact le_sup_left
    have htop : Ideal.ofList (List.ofFn f) = ⊤ := top_unique (hJtop ▸ hle)
    exact hreg.top_ne_smul (by rw [htop, Ideal.smul_eq_mul, Ideal.mul_top])
  have hℓ_ne : ℓ ≠ 0 := fun hℓ0 ↦ by
    have hnt : Nontrivial (T ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
    exact one_ne_zero (hℓ_reg (by simp [hℓ0]) : (1 : T ⧸ J) = 0)
  have hℓ2_hom : (ℓ ^ 2).IsHomogeneous 2 := by simpa using hℓ_hom.pow 2
  have hℓ2_reg : IsSMulRegular (T ⧸ J) (ℓ ^ 2) := hℓ_reg.pow 2
  let μ : quotientPiece 𝒜 J (a (Fin.last n) - 2) →ₗ[K] quotientPiece 𝒜 J (a (Fin.last n)) :=
    (LinearMap.mulLeft K (Ideal.Quotient.mk J (ℓ ^ 2))).restrict
      (p := quotientPiece 𝒜 J (a (Fin.last n) - 2))
      (q := quotientPiece 𝒜 J (a (Fin.last n))) fun _ hx ↦ by
        obtain ⟨q, hq, rfl⟩ := (mem_quotientPiece_iff 𝒜 J).mp hx
        change Ideal.Quotient.mk J (ℓ ^ 2) * Ideal.Quotient.mk J q ∈
          quotientPiece 𝒜 J (a (Fin.last n))
        rw [← map_mul]
        exact mk_mem_quotientPiece 𝒜 J (hadd2 ▸ hℓ2_hom.mul hq)
  have hμ_inj : Function.Injective μ := fun _ _ hxy ↦
    Subtype.ext (hℓ2_reg (congrArg Subtype.val hxy))
  have hdim_eq : Module.finrank K (quotientPiece 𝒜 J (a (Fin.last n) - 2)) =
      Module.finrank K (quotientPiece 𝒜 J (a (Fin.last n))) := by
    rw [← hilbertFun_eq_finrank_quotientPiece, ← hilbertFun_eq_finrank_quotientPiece,
      hilbertFun_completeIntersection_codim_n_eq_prod hreg_split.1 (fun i ↦ hhom i.castSucc) ha'
        (by omega),
      hilbertFun_completeIntersection_codim_n_eq_prod hreg_split.1 (fun i ↦ hhom i.castSucc) ha'
        (by omega)]
  obtain ⟨⟨y, hy⟩, hy_eq⟩ :=
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hμ_inj)
      ⟨Ideal.Quotient.mk J (f (Fin.last n)), mk_mem_quotientPiece 𝒜 J (hhom (Fin.last n))⟩
  obtain ⟨g, hg_hom, rfl⟩ := (mem_quotientPiece_iff 𝒜 J).mp hy
  have hmk_eq : Ideal.Quotient.mk J (ℓ ^ 2 * g) = Ideal.Quotient.mk J (f (Fin.last n)) := by
    simpa [μ, map_mul] using congrArg Subtype.val hy_eq
  have hdiff_mem : ℓ ^ 2 * g - f (Fin.last n) ∈ J :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hmk_eq, sub_self])
  have hsnoc : List.ofFn (Fin.snoc f' (ℓ ^ 2 * g)) = List.ofFn f' ++ [ℓ ^ 2 * g] := by
    rw [List.ofFn_succ', List.concat_eq_append]; simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hideal : Ideal.ofList (List.ofFn f) =
      Ideal.ofList (List.ofFn (Fin.snoc f' (ℓ ^ 2 * g))) := by
    rw [hlist, hsnoc, Ideal.ofList_append, Ideal.ofList_append,
      Ideal.ofList_singleton, Ideal.ofList_singleton]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (show f (Fin.last n) = ℓ ^ 2 * g - (ℓ ^ 2 * g - f (Fin.last n)) by ring) ▸
        sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left hdiff_mem)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact (show ℓ ^ 2 * g = f (Fin.last n) + (ℓ ^ 2 * g - f (Fin.last n)) by ring) ▸
        add_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left hdiff_mem)
  have hreg_snoc : IsRegular T (List.ofFn (Fin.snoc f' (ℓ ^ 2 * g))) := by
    rw [RingTheory.Sequence.isRegular_iff, ← hideal]
    refine ⟨?_, hreg.top_ne_smul⟩
    rw [hsnoc, isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
      Ideal.smul_eq_mul, Ideal.mul_top]
    refine ⟨hreg_split.1, fun x y hxy ↦ hreg_split.2 ?_⟩
    have hsmul_eq : ∀ z : T ⧸ J, (ℓ ^ 2 * g) • z = f (Fin.last n) • z := fun z ↦ by
      change Ideal.Quotient.mk J (ℓ ^ 2 * g) * z = Ideal.Quotient.mk J (f (Fin.last n)) * z
      rw [hmk_eq]
    dsimp only at hxy ⊢
    rwa [hsmul_eq, hsmul_eq] at hxy
  exact ⟨ℓ, g, hℓ_hom, hℓ_ne, hg_hom, hideal, hreg_snoc⟩

end SaturationAndThreshold

/-! ### 4. Reducedness of `Proj`, radicality obstruction, and concrete `ℚ`-witnesses -/

section ProjReducedAndObstruction

/-- For any saturated homogeneous ideal `J` of `R[X_0, ..., X_n]` over a commutative ring `R`,
the projective scheme `Proj (R[X_0, ..., X_n] ⧸ J)` is reduced if and only if `J` is a radical
ideal. -/
theorem isReduced_proj_iff_isRadical_of_isSaturated {R : Type u} [CommRing R] {n : ℕ}
    {J : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) R)} (hJ : J.IsSaturated) :
    AlgebraicGeometry.IsReduced (AlgebraicGeometry.Proj J.quotientGrading) ↔
      J.toIdeal.IsRadical := by
  constructor
  · intro hred
    let T := MvPolynomial (Fin (n + 1)) R
    let 𝒜 := homogeneousSubmodule (Fin (n + 1)) R
    have hhom_mem : ∀ (d : ℕ) (p : T), p.IsHomogeneous d → p ∈ J.toIdeal.radical →
        p ∈ J.toIdeal := by
      intro d p hpd ⟨k, hpk⟩
      have hpow_ann : ∀ j : Fin (n + 1), ∃ m : ℕ, (X j : T) ^ m * p ∈ J.toIdeal := by
        intro j
        have hopen : AlgebraicGeometry.IsReduced
            (AlgebraicGeometry.Proj.basicOpen J.quotientGrading
              (Ideal.Quotient.mk J.toIdeal (X j))).toScheme := inferInstance
        have hspec : AlgebraicGeometry.IsReduced
            (AlgebraicGeometry.Spec (CommRingCat.of (HomogeneousLocalization.Away
              J.quotientGrading (Ideal.Quotient.mk J.toIdeal (X j))))) :=
          AlgebraicGeometry.isReduced_of_isOpenImmersion
            (AlgebraicGeometry.Proj.basicOpenIsoSpec J.quotientGrading
              (Ideal.Quotient.mk J.toIdeal (X j))
              (J.mk_X_mem_quotientGrading j) one_pos).inv
        have hring : IsReduced (HomogeneousLocalization.Away J.quotientGrading
            (Ideal.Quotient.mk J.toIdeal (X j))) :=
          (AlgebraicGeometry.affine_isReduced_iff _).mp hspec
        have hp_piece : Ideal.Quotient.mk J.toIdeal p ∈ J.quotientGrading (d • 1) := by
          rw [smul_eq_mul, mul_one]; exact mk_mem_quotientPiece 𝒜 J.toIdeal hpd
        let z := HomogeneousLocalization.Away.mk J.quotientGrading
          (J.mk_X_mem_quotientGrading j) d (Ideal.Quotient.mk J.toIdeal p) hp_piece
        have hzk : z ^ k = 0 := by
          apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.val_zero,
            HomogeneousLocalization.Away.val_mk, Localization.mk_pow,
            show (Ideal.Quotient.mk J.toIdeal p) ^ k = 0 from
              map_pow (Ideal.Quotient.mk J.toIdeal) p k ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hpk,
            Localization.mk_zero]
        have hval0 : z.val = 0 := by
          rw [IsNilpotent.eq_zero ⟨k, hzk⟩, HomogeneousLocalization.val_zero]
        rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_zero (1 : Submonoid.powers _),
          Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval0
        obtain ⟨⟨_, m, rfl⟩, hm⟩ := hval0
        exact ⟨m, Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [map_mul, map_pow] using hm)⟩
      choose m hm using hpow_ann
      let M : ℕ := (∑ j : Fin (n + 1), m j) + 1
      have hsat_mem : p ∈ J.irrelevantSaturation := by
        rw [HomogeneousIdeal.mem_irrelevantSaturation_iff]
        refine ⟨M, fun g hg ↦ ?_⟩
        have hle : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ idealOfVars (Fin (n + 1)) R := by
          rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
          rintro q hq; simp only [Set.mem_iUnion, SetLike.mem_coe] at hq
          obtain ⟨i, hi, hqi⟩ := hq
          exact mem_idealOfVars_of_isHomogeneous_pos hqi hi
        have hdeg_supp := (mem_pow_idealOfVars_iff M g).mp (Ideal.pow_right_mono hle M hg)
        rw [g.as_sum, sum_mul]
        refine J.toIdeal.sum_mem fun e he ↦ ?_
        have hdeg_e : M ≤ ∑ j : Fin (n + 1), e j := by
          have h := hdeg_supp e he; rwa [Finsupp.degree_eq_sum] at h
        obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), m j ≤ e j := by
          by_contra! hlt
          have := sum_le_sum fun j (_ : j ∈ univ) ↦ Nat.le_of_lt (hlt j); omega
        have hdecomp : monomial e (g.coeff e) =
            monomial (e - Finsupp.single j (m j)) (g.coeff e) * (X j : T) ^ m j := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
          refine congrArg (fun d ↦ monomial d (g.coeff e)) (Finsupp.ext fun i ↦ ?_)
          rw [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hij
          · subst hij; omega
          · omega
        rw [hdecomp, mul_assoc]
        exact J.toIdeal.mul_mem_left _ (hm j)
      rwa [HomogeneousIdeal.isSaturated_iff_irrelevantSaturation_eq_self.mp hJ] at hsat_mem
    intro x hx
    rw [← sum_homogeneousComponent x]
    exact J.toIdeal.sum_mem fun d _ ↦ hhom_mem d (homogeneousComponent d x)
      (homogeneousComponent_isHomogeneous d x)
      (homogeneousComponent_mem_of_mem J.isHomogeneous.radical hx d)
  · intro hrad
    have hred_ring : IsReduced (MvPolynomial (Fin (n + 1)) R ⧸ J.toIdeal) :=
      (Ideal.isRadical_iff_quotient_reduced J.toIdeal).mp hrad
    exact AlgebraicGeometry.Proj.isReduced J.quotientGrading

/-- **Square-factor obstruction to radicality of homogeneous complete intersections**: if
`f : Fin m → K[X_0, ..., X_n]` is a homogeneous regular sequence whose generated ideal is radical,
then no generator `f j` is divisible by the square of a positive-degree homogeneous polynomial. -/
theorem not_exists_sq_mul_of_isRadical_completeIntersection {K : Type*} [Field K] {n m : ℕ}
    {f : Fin m → MvPolynomial (Fin (n + 1)) K} {a : Fin m → ℕ}
    (hreg : IsRegular (MvPolynomial (Fin (n + 1)) K) (List.ofFn f))
    (hhom : ∀ i, (f i).IsHomogeneous (a i))
    (hrad : (Ideal.ofList (List.ofFn f)).IsRadical) (j : Fin m) :
    ¬ ∃ (d_h : ℕ) (h g : MvPolynomial (Fin (n + 1)) K),
      h.IsHomogeneous d_h ∧ 1 ≤ d_h ∧ f j = h ^ 2 * g := by
  classical
  rintro ⟨d_h, h, g, hh, hdh, hfj⟩
  let T := MvPolynomial (Fin (n + 1)) K
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) K
  have hpos := pos_deg_of_isRegular_mvPolynomial hreg hhom
  have hrs_pos : ∀ r ∈ List.ofFn f, ∃ d ≥ 1, r ∈ 𝒜 d := by
    intro r hr; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact ⟨a i, (hpos i).2, hhom i⟩
  let u : List T := (List.ofFn f).erase (f j)
  have hmem_fj : f j ∈ List.ofFn f := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hperm : (List.ofFn f).Perm (u ++ [f j]) :=
    (List.perm_cons_erase hmem_fj).trans (by
      simpa using (List.perm_middle (l₁ := u) (a := f j) (l₂ := [])).symm)
  have hreg_hg : IsWeaklyRegular T (u ++ [h * g]) := by
    have hw := (hreg.of_perm_of_gradedRing 𝒜 hperm hrs_pos).toIsWeaklyRegular
    rw [show f j = h * (h * g) by rw [hfj, sq, mul_assoc]] at hw
    exact ((isWeaklyRegular_append_mul_singleton_iff T u h (h * g)).mp hw).2
  have hsmul_hg : IsSMulRegular (T ⧸ Ideal.ofList u) (h * g) := by
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_singleton_iff,
      Ideal.smul_eq_mul, Ideal.mul_top] at hreg_hg
    exact hreg_hg.2
  have hhg_mem : h * g ∈ Ideal.ofList u ⊔ Ideal.span {f j} := by
    have hsq : (h * g) ^ 2 ∈ Ideal.ofList (List.ofFn f) :=
      (show (h * g) ^ 2 = g * f j by rw [hfj]; ring) ▸
        (Ideal.ofList (List.ofFn f)).mul_mem_left g (Ideal.subset_span hmem_fj)
    have hmem' : h * g ∈ Ideal.ofList (List.ofFn f) := hrad ⟨2, hsq⟩
    rwa [Ideal.ofList_eq_of_perm hperm, Ideal.ofList_append, Ideal.ofList_singleton] at hmem'
  obtain ⟨x, hx, _, hy, hxy⟩ := Submodule.mem_sup.mp hhg_mem
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hmul_mem : (h * g) * (1 - q * h) ∈ Ideal.ofList u := by
    have heq : (h * g) * (1 - q * h) = x := by
      calc (h * g) * (1 - q * h) = h * g - q * (h ^ 2 * g) := by ring
        _ = x := by rw [← hfj, ← hxy, mul_comm q (f j)]; ring
    rwa [heq]
  have h1qh_mem : 1 - q * h ∈ Ideal.ofList u :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.ofList u) (h * g)).mp hsmul_hg _ hmul_mem
  have hu_le_ker : Ideal.ofList u ≤ RingHom.ker constantCoeff := by
    rw [Ideal.ofList, Ideal.span_le]; intro r hr
    obtain ⟨d, hd, hrd⟩ := hrs_pos r (List.mem_of_mem_erase hr)
    exact IsHomogeneous.constantCoeff_eq_zero hrd (by omega)
  have h0 : constantCoeff (1 - q * h) = 0 := hu_le_ker h1qh_mem
  have hh0 : constantCoeff h = 0 := IsHomogeneous.constantCoeff_eq_zero hh (by omega)
  simp [map_sub, map_one, map_mul, hh0] at h0

/-! ### 5. Concrete `[Nontrivial]` witnesses over `ℚ` -/

private lemma isRegular_rat_X_pow_pair {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    IsRegular (MvPolynomial (Fin m) ℚ)
      [(X ⟨0, by omega⟩ : MvPolynomial (Fin m) ℚ) ^ k₁, X ⟨1, by omega⟩ ^ k₂] := by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hX : IsRegular (MvPolynomial (Fin m) ℚ)
      [(X i₀ : MvPolynomial (Fin m) ℚ), X i₁] := by
    simpa [i₀, i₁] using isRegular_map_X (R := ℚ) ([i₀, i₁] : List (Fin m))
      (by simp [i₀, i₁, Fin.ext_iff])
  have hpow := (isRegular_powList_iff (MvPolynomial (Fin m) ℚ)
    [(X i₀ : MvPolynomial (Fin m) ℚ), X i₁] (e := ![k₁, k₂])
    (fun i ↦ by fin_cases i <;> simpa using ‹_›)).mpr hX
  rw [powList_cons, powList_cons, powList_nil] at hpow
  simpa [i₀, i₁] using hpow

/-- **Positive codimension-`2` stabilization witness over `ℚ`**: in `ℚ[X_0, X_1, X_2]`, the
regular sequence `(X_0^2, X_1^3)` has Hilbert function identically equal to `6` in every degree
`b ≥ 3`. -/
theorem hilbertFun_rat_quadric_cube_codim_two {b : ℕ} (hb : 3 ≤ b) :
    hilbertFun ℚ 2
        (Ideal.ofList (List.ofFn (![(X 0 : MvPolynomial (Fin 3) ℚ) ^ 2, X 1 ^ 3]))) b = 6 := by
  have hreg : IsRegular (MvPolynomial (Fin 3) ℚ)
      (List.ofFn (![(X 0 : MvPolynomial (Fin 3) ℚ) ^ 2, X 1 ^ 3])) := by
    simpa [List.ofFn_succ] using isRegular_rat_X_pow_pair (m := 3) (by decide)
      (k₁ := 2) (k₂ := 3) (by decide) (by decide)
  have h := hilbertFun_completeIntersection_codim_n_eq_prod
    (K := ℚ) (n := 2) (a := ![2, 3]) hreg.toIsWeaklyRegular
    (fun i ↦ by fin_cases i <;> simpa using (isHomogeneous_X ℚ _).pow _)
    (fun i ↦ by fin_cases i <;> decide) (b := b) (by simp [Fin.sum_univ_two]; omega)
  simpa [Fin.prod_univ_two] using h

private lemma isRegular_rat_quadric_cube_fin_two :
    IsRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3])) := by
  simpa [List.ofFn_succ] using isRegular_rat_X_pow_pair (m := 2) le_rfl
    (k₁ := 2) (k₂ := 3) (by decide) (by decide)

/-- **Positive Artinian vanishing and total-dimension witness over `ℚ`**: in `ℚ[X_0, X_1]`, the
regular sequence `(X_0^2, X_1^3)` has Hilbert function vanishing in all degrees `m ≥ 4` and total
Hilbert-function sum `6` over degrees `0, 1, 2, 3`. -/
theorem hilbertFun_rat_quadric_cube_artinian :
    (∀ m ≥ 4, hilbertFun ℚ 1
        (Ideal.ofList (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3]))) m = 0) ∧
      ∑ m ∈ range 4, hilbertFun ℚ 1
        (Ideal.ofList (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3]))) m = 6 := by
  have hhom : ∀ i : Fin 2,
      ((![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3]) i).IsHomogeneous ((![2, 3]) i) := by
    intro i; fin_cases i <;> simpa using (isHomogeneous_X ℚ _).pow _
  have ha : ∀ i : Fin 2, 1 ≤ (![2, 3]) i := fun i ↦ by fin_cases i <;> decide
  refine ⟨fun m hm ↦ hilbertFun_completeIntersection_artinian_eq_zero
    isRegular_rat_quadric_cube_fin_two.toIsWeaklyRegular hhom ha
    (by simp [Fin.sum_univ_two]; omega), ?_⟩
  simpa [Fin.prod_univ_two] using sum_hilbertFun_completeIntersection_artinian
    isRegular_rat_quadric_cube_fin_two.toIsWeaklyRegular hhom ha (M := 4)
    (by simp [Fin.sum_univ_two])

/-- **Positive degree-threshold witness over `ℚ`**: in `ℚ[X_0, X_1]`, the homogeneous regular
sequence `(X_0^2, X_1^3)` meets the threshold `2 + 2 ≤ 3 + 1` with equality, so `X_1^3` can be
replaced modulo `(X_0^2)` by `ℓ^2 * g` for a nonzero linear form `ℓ` and a linear form `g`. -/
theorem exists_linearForm_sq_mul_rat_witness :
    ∃ ℓ g : MvPolynomial (Fin 2) ℚ,
      ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ g.IsHomogeneous 1 ∧
        Ideal.ofList (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3])) =
          Ideal.ofList (List.ofFn ![((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2), ℓ ^ 2 * g]) := by
  obtain ⟨ℓ, g, hℓ, hℓ0, hg, hideal, -⟩ :=
    exists_linearForm_sq_mul_of_large_degree (K := ℚ) (n := 1)
      (f := ![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3]) (a := ![2, 3])
      isRegular_rat_quadric_cube_fin_two
      (fun i ↦ by fin_cases i <;> simpa using (isHomogeneous_X ℚ _).pow _) (by simp)
  refine ⟨ℓ, g, hℓ, hℓ0, hg, ?_⟩
  have hsnoc : Fin.snoc (fun i : Fin 1 ↦ (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3])
      i.castSucc) (ℓ ^ 2 * g) = ![((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2), ℓ ^ 2 * g] := by
    funext i; fin_cases i
    · rfl
    · exact Fin.snoc_last _ _
  rwa [hsnoc] at hideal

/-- **Negative radicality witness over `ℚ`**: in `ℚ[X_0, X_1]`, the ideal generated by the
homogeneous regular sequence `(X_0^2, X_1^3)` is not radical. -/
theorem not_isRadical_rat_quadric_cube :
    ¬ (Ideal.ofList (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1 ^ 3]))).IsRadical :=
  fun hrad ↦ not_exists_sq_mul_of_isRadical_completeIntersection isRegular_rat_quadric_cube_fin_two
    (a := ![2, 3]) (fun i ↦ by fin_cases i <;> simpa using (isHomogeneous_X ℚ _).pow _)
    hrad 0 ⟨1, X 0, 1, isHomogeneous_X ℚ 0, le_rfl, by simp⟩

/-- **Positive `Proj`-reducedness witness over `ℚ`**: the saturated homogeneous ideal
`J = (X_0)` in `ℚ[X_0, X_1]` defines a reduced projective scheme `Proj (ℚ[X_0, X_1] ⧸ J)`. -/
theorem isReduced_proj_span_X_zero_rat :
    ∃ J : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ),
      J.toIdeal = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)} ∧
        AlgebraicGeometry.IsReduced (AlgebraicGeometry.Proj J.quotientGrading) := by
  let J : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ) :=
    ⟨Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)}, Ideal.homogeneous_span _ _ fun _ hx ↦ by
      rcases Set.mem_singleton_iff.mp hx with rfl; exact ⟨1, isHomogeneous_X ℚ 0⟩⟩
  refine ⟨J, rfl, ?_⟩
  have hX1_reg :
      IsSMulRegular (MvPolynomial (Fin 2) ℚ ⧸ J.toIdeal) (X 1 : MvPolynomial (Fin 2) ℚ) := by
    have hw := (isRegular_rat_X_pow_pair (m := 2) le_rfl (k₁ := 1) (k₂ := 1)
      one_ne_zero one_ne_zero).toIsWeaklyRegular
    simp only [pow_one] at hw
    change IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      ([(X 0 : MvPolynomial (Fin 2) ℚ)] ++ [X 1]) at hw
    rw [isWeaklyRegular_append_iff, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton] at hw
    exact (isWeaklyRegular_singleton_iff _ _).mp hw.2
  have hsat : J.IsSaturated := isSaturated_of_exists_irrelevant_isSMulRegular
    ⟨X 1, HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (isHomogeneous_X ℚ 1), hX1_reg⟩
  rw [isReduced_proj_iff_isRadical_of_isSaturated hsat]
  have hker := span_X_image_eq_ker_aeval_ite_mem (R := ℚ) ({0} : Set (Fin 2))
  rw [Set.image_singleton] at hker
  exact (hker ▸ RingHom.ker_isPrime _).isRadical

/-- **Negative `Proj`-reducedness witness over `ℚ`**: the saturated homogeneous ideal
`J = (X_0^2)` in `ℚ[X_0, X_1]` defines a non-reduced projective scheme
`Proj (ℚ[X_0, X_1] ⧸ J)`. -/
theorem not_isReduced_proj_span_X_zero_sq_rat :
    ∃ J : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ),
      J.toIdeal = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2} ∧
        ¬ AlgebraicGeometry.IsReduced (AlgebraicGeometry.Proj J.quotientGrading) := by
  let J : HomogeneousIdeal (homogeneousSubmodule (Fin 2) ℚ) :=
    ⟨Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2}, Ideal.homogeneous_span _ _ fun _ hx ↦ by
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact ⟨2, by simpa using (isHomogeneous_X ℚ 0).pow 2⟩⟩
  refine ⟨J, rfl, ?_⟩
  have hpow : IsRegular (MvPolynomial (Fin 2) ℚ) [(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2, X 1] := by
    simpa using isRegular_rat_X_pow_pair (m := 2) le_rfl (k₁ := 2) (k₂ := 1)
      (by decide) one_ne_zero
  have hX1_reg :
      IsSMulRegular (MvPolynomial (Fin 2) ℚ ⧸ J.toIdeal) (X 1 : MvPolynomial (Fin 2) ℚ) := by
    have hw := hpow.toIsWeaklyRegular
    change IsWeaklyRegular (MvPolynomial (Fin 2) ℚ)
      ([(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2] ++ [X 1]) at hw
    rw [isWeaklyRegular_append_iff, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.ofList_singleton] at hw
    exact (isWeaklyRegular_singleton_iff _ _).mp hw.2
  have hsat : J.IsSaturated := isSaturated_of_exists_irrelevant_isSMulRegular
    ⟨X 1, HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (isHomogeneous_X ℚ 1), hX1_reg⟩
  rw [isReduced_proj_iff_isRadical_of_isSaturated hsat]
  intro hrad
  have hreg1 : IsRegular (MvPolynomial (Fin 2) ℚ)
      (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2])) := by
    have hsub := hpow.sublist_of_gradedRing (homogeneousSubmodule (Fin 2) ℚ)
      (List.Sublist.cons_cons _ (List.nil_sublist _)) fun r hr ↦ by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨2, by decide, by simpa using (isHomogeneous_X ℚ 0).pow 2⟩
        · rcases List.mem_singleton.mp hr with rfl
          exact ⟨1, le_rfl, isHomogeneous_X ℚ 1⟩
    simpa [List.ofFn_succ] using hsub
  have hJ_eq : Ideal.ofList (List.ofFn (![(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2])) = J.toIdeal := by
    simp [J, Ideal.ofList, List.ofFn_succ]
  exact not_exists_sq_mul_of_isRadical_completeIntersection hreg1 (a := ![2])
    (fun i ↦ by fin_cases i; simpa using (isHomogeneous_X ℚ 0).pow 2)
    (hJ_eq.symm ▸ hrad) 0 ⟨1, X 0, 1, isHomogeneous_X ℚ 0, le_rfl, by simp⟩

end ProjReducedAndObstruction

end MvPolynomial
