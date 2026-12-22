module

public import PaperLib.AlgebraicGeometry.Analytification.Projective
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.RingTheory.MvPolynomial.CommonZero
public import TauCeti.RingTheory.Smooth.Hypersurface

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Smooth Projective Hypersurfaces, Threefold Classification, and Graded Coordinate Automorphisms

For a homogeneous polynomial $G \in R[X_0, \dots, X_m]$ of degree $d$, this module develops the
smoothness, regularity, integrality, dimension, and threefold theory of the projective hypersurface
scheme $\mathcal{H}(G) = \mathrm{Proj}(R[X_0, \dots, X_m] / (G))$ over $\mathrm{Spec}\,R$, together
with graded coordinate-monomial automorphisms acting on $\mathcal{H}(G)$ and their naturality on
rational points.

## Main declarations

- **Smoothness, regularity, integrality, and threefold classification**:
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface`
    `.locally_isStandardSmoothOfRelativeDimension_away`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.isRegularLocalRing_stalk`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.topologicalKrullDim_eq`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.nonempty_of_exists_zero`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.nonempty_of_isAlgClosed`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.irreducible_of_smoothHypersurface`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.isIntegral`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.isSmoothProjectiveThreefoldOver`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension_of_isSmoothForm`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.smoothOfRelativeDimension_of_map_isSmoothForm`
- **Graded coordinate automorphisms and naturality**:
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.coordActionAlgEquiv`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.coordQuotientAlgEquiv`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.coordAut`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.coordAut_isOver`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.pointHomOfTuple_comp_coordAut_hom`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.coordAut_eq_one_imp_smul_eq`
- **Witnesses**:
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface.fermatQuadricThree_smooth_and_isIntegral`
  - `TauCeti.AlgebraicGeometry.projectiveHypersurface`
    `.degenerateQuadricThree_not_smooth_and_reducible`

## References

* Benson Farb, *Irrationality of the general smooth quartic $3$-fold using intermediate
  Jacobians*, arXiv:2407.16084 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.projectiveHypersurface

universe u

section SmoothnessAndThreefold

variable {n d : ℕ} {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
  {G : MvPolynomial (Fin (n + 2)) k} (hG : G.IsHomogeneous d)
  (hsm : ∀ b : Fin (n + 2) → K, b ≠ 0 → aeval b G = 0 → ∃ j, aeval b (pderiv j G) ≠ 0)

include hsm

/-- Each standard affine chart `D₊(X̄_i)` of a nonsingular projective hypersurface
`projectiveHypersurface hG` is locally standard smooth of relative dimension `n` over `k`. -/
theorem locally_isStandardSmoothOfRelativeDimension_away (i : Fin (n + 2)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap k (Away (ideal hG).quotientGrading
        (Ideal.Quotient.mk (ideal hG).toIdeal (X i)))) := by
  let e := chartAwayAlgEquiv hG i
  have hspan := span_insert_range_pderiv_dehomogenize_eq_top (K := K) hG i fun a ha ↦
    hsm (i.insertNth 1 a) (fun h ↦ (one_ne_zero : (1 : K) ≠ 0)
      (by simpa using congrFun h i)) ha
  have h := MvPolynomial.locally_isStandardSmoothOfRelativeDimension_quotient
    (dehomogenize i G) hspan
  have he : e.symm.toRingEquiv.toRingHom.comp (algebraMap k _) = algebraMap k _ :=
    e.symm.toAlgHom.comp_algebraMap
  rw [← he]
  exact (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso).left _ e.symm.toRingEquiv
      (by simpa using h)

private theorem smoothOfRelativeDimension_awayι (i : Fin (n + 2)) :
    SmoothOfRelativeDimension n
      (Proj.awayι _ _ ((ideal hG).mk_X_mem_quotientGrading i) one_pos ≫
        (projectiveHypersurface hG ↘ Spec (.of k))) := by
  rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact locally_isStandardSmoothOfRelativeDimension_away hG hsm i

/-- **A nonsingular projective hypersurface equation in `n + 2` variables defines a smooth scheme of
relative dimension `n` over `Spec k`.** -/
theorem smoothOfRelativeDimension :
    SmoothOfRelativeDimension n (projectiveHypersurface hG ↘ Spec (.of k)) := by
  let I := ideal hG
  let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan I.quotientGrading
    (fun i ↦ Ideal.Quotient.mk I.toIdeal (X i)) I.mk_X_mem_quotientGrading
    (fun _ ↦ one_pos) I.irrelevant_le_span_range_mk_X).openCover
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  exact HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension n) 𝒰
    fun i ↦ (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp
      (smoothOfRelativeDimension_awayι hG hsm i)

/-- Every stalk of a nonsingular projective hypersurface over a field `k` is a regular local
ring. -/
theorem isRegularLocalRing_stalk (x : projectiveHypersurface hG) :
    IsRegularLocalRing ((projectiveHypersurface hG).presheaf.stalk x) := by
  have := smoothOfRelativeDimension hG hsm
  have := SmoothOfRelativeDimension.smooth n (projectiveHypersurface hG ↘ Spec (.of k))
  exact isRegularLocalRing_stalk_of_smooth (projectiveHypersurface hG ↘ Spec (.of k)) x

/-- Any nonempty nonsingular projective hypersurface in `ℙ^{n+1}_k` has topological Krull
dimension `n`. -/
theorem topologicalKrullDim_eq [Nonempty (projectiveHypersurface hG)] :
    topologicalKrullDim (projectiveHypersurface hG) = n := by
  have := smoothOfRelativeDimension hG hsm
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (projectiveHypersurface hG ↘ Spec (.of k))

omit hsm in
/-- A nonzero zero `v` of `G` in any field `L` over `R` witnesses `Nonempty (projectiveHypersurface
hG)`. -/
theorem nonempty_of_exists_zero {R : Type u} [CommRing R] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) R} (hG : G.IsHomogeneous d) {L : Type u} [Field L]
    [Algebra R L] {v : Fin (m + 1) → L} (hv : v ≠ 0) (hvG : aeval v G = 0) :
    Nonempty (projectiveHypersurface hG) :=
  ⟨pointHomOfTuple hG hv hvG default⟩

omit hG hsm in
/-- In `ℙ^{n+1}_k` (`n ≥ 1`, at least `3` homogeneous coordinates), a nonsingular homogeneous
polynomial `G` of positive degree is irreducible over `k`. -/
theorem irreducible_of_smoothHypersurface (hG : G.IsHomogeneous d)
    (hsm : ∀ b : Fin (n + 2) → K, b ≠ 0 → aeval b G = 0 → ∃ j, aeval b (pderiv j G) ≠ 0)
    (hn : 1 ≤ n) (hd : 0 < d) : Irreducible G :=
  TauCeti.irreducible_of_isHomogeneous (K := K) (Nat.succ_le_succ hn) hG hd.ne' hsm

/-- When `1 ≤ n` and `0 < d`, a nonsingular projective hypersurface `projectiveHypersurface hG` is
an integral scheme. -/
theorem isIntegral (hn : 1 ≤ n) (hd : 0 < d) : IsIntegral (projectiveHypersurface hG) := by
  have hirr : Irreducible G := irreducible_of_smoothHypersurface (K := K) hG hsm hn hd
  have : IsDomain (MvPolynomial (Fin (n + 2)) k ⧸ (ideal hG).toIdeal) := by
    rw [toIdeal_ideal, Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime hirr.ne_zero]
    exact hirr.prime
  have hnot_dvd : ∃ i : Fin (n + 2), ¬ G ∣ X i := by
    by_contra! h
    have h0 := hirr.associated_of_dvd (prime_X (i := 0)).irreducible (h 0)
    have h1 := hirr.associated_of_dvd (prime_X (i := 1)).irreducible (h 1)
    exact absurd (X_dvd_X.mp (h0.symm.trans h1).dvd) (by simp)
  obtain ⟨i, hi⟩ := hnot_dvd
  refine Proj.isIntegral_of_isDomain _ fun hbot ↦ ?_
  have hmk : Ideal.Quotient.mk (ideal hG).toIdeal (X i) ≠ 0 := by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, toIdeal_ideal, Ideal.mem_span_singleton]
    exact hi
  have hmem := HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
    ((ideal hG).mk_X_mem_quotientGrading i)
  rw [hbot, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hmem
  exact hmk hmem

omit hsm in
/-- Over an algebraically closed field `k`, every projective hypersurface of positive degree in
`ℙ^{n+1}_k` is nonempty. -/
theorem nonempty_of_isAlgClosed [IsAlgClosed k] (hd : 0 < d) :
    Nonempty (projectiveHypersurface hG) := by
  obtain ⟨v, hv, hvG⟩ := MvPolynomial.exists_ne_zero_forall_aeval_eq_zero (K := k)
    (s := {G}) (by
      rw [Finset.card_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega)
    (fun p hp ↦ by
      rw [Finset.mem_singleton.mp hp]
      exact hG.constantCoeff_eq_zero hd.ne')
  exact nonempty_of_exists_zero hG hv (hvG G (Finset.mem_singleton_self G))

omit hG hsm in
/-- **A nonsingular projective hypersurface of positive degree in `ℙ⁴_k` is a smooth projective
threefold over `k`.** -/
theorem isSmoothProjectiveThreefoldOver {d : ℕ} {G : MvPolynomial (Fin 5) k}
    (hG : G.IsHomogeneous d) (hd : 0 < d)
    (hsm : ∀ b : Fin 5 → K, b ≠ 0 → aeval b G = 0 → ∃ j, aeval b (pderiv j G) ≠ 0) :
    (projectiveHypersurface hG).IsSmoothProjectiveThreefoldOver k := by
  have : IsIntegral (projectiveHypersurface hG) := isIntegral (K := K) hG hsm (n := 3) (by omega) hd
  have : Nonempty (projectiveHypersurface hG) := ⟨genericPoint (projectiveHypersurface hG)⟩
  have : Smooth (projectiveHypersurface hG ↘ Spec (.of k)) :=
    (smoothOfRelativeDimension (n := 3) hG hsm).smooth
  exact
    { topologicalKrullDim_eq_three := topologicalKrullDim_eq (n := 3) hG hsm }

omit hsm in
/-- Bridge from `MvPolynomial.IsSmoothHypersurfaceForm d (G.map (algebraMap k K))` to
`smoothOfRelativeDimension`. -/
theorem smoothOfRelativeDimension_of_map_isSmoothForm
    (hform : MvPolynomial.IsSmoothHypersurfaceForm d (G.map (algebraMap k K))) :
    SmoothOfRelativeDimension n (projectiveHypersurface hG ↘ Spec (.of k)) :=
  smoothOfRelativeDimension hG (K := K) fun b hb hbG ↦ by
    obtain ⟨j, hj⟩ := hform.exists_pderiv_ne_zero hb (by rwa [eval_map, ← aeval_def])
    exact ⟨j, by rwa [aeval_def, ← eval_map, ← pderiv_map]⟩

omit hsm in
/-- Bridge from `MvPolynomial.IsSmoothHypersurfaceForm d G` over an algebraically closed field `k`
to `smoothOfRelativeDimension`. -/
theorem smoothOfRelativeDimension_of_isSmoothForm [IsAlgClosed k] {G : MvPolynomial (Fin (n + 2)) k}
    (hform : MvPolynomial.IsSmoothHypersurfaceForm d G) :
    SmoothOfRelativeDimension n (projectiveHypersurface hform.isHomogeneous ↘ Spec (.of k)) :=
  smoothOfRelativeDimension hform.isHomogeneous (K := k) fun b hb hbG ↦
    hform.exists_pderiv_ne_zero hb (by simpa using hbG)

end SmoothnessAndThreefold

section GradedCoordinateAutomorphisms

variable {R : Type u} [CommRing R] {m d : ℕ} {G : MvPolynomial (Fin (m + 1)) R}
  (hG : G.IsHomogeneous d)

/-- Graded `R`-algebra automorphism of `R[X_0, …, X_m]` sending `X i ↦ C (u i : R) * X (σ i)` for a
coordinate permutation `σ` and unit weights `u : Fin (m + 1) → Rˣ`. -/
noncomputable def coordActionAlgEquiv (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (m + 1) → Rˣ) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] MvPolynomial (Fin (m + 1)) R :=
  AlgEquiv.ofAlgHom
    (aeval fun i ↦ C (u i : R) * X (σ i))
    (aeval fun j ↦ C (((u (σ.symm j))⁻¹ : Rˣ) : R) * X (σ.symm j))
    (algHom_ext fun j ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, algHom_C,
        MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← C_mul, ← Units.val_mul]
      simp)
    (algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, aeval_X, map_mul, algHom_C,
        MvPolynomial.algebraMap_eq]
      rw [Equiv.symm_apply_apply, ← mul_assoc, ← C_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, C_1, one_mul])

@[simp, grind =]
theorem coordActionAlgEquiv_X (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1) → Rˣ)
    (i : Fin (m + 1)) :
    coordActionAlgEquiv σ u (X i) = C (u i : R) * X (σ i) :=
  aeval_X _ i

@[simp, grind =]
theorem coordActionAlgEquiv_symm_X (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (m + 1) → Rˣ)
    (j : Fin (m + 1)) :
    (coordActionAlgEquiv σ u).symm (X j) =
      C (((u (σ.symm j))⁻¹ : Rˣ) : R) * X (σ.symm j) :=
  aeval_X _ j

/-- `coordActionAlgEquiv σ u` preserves homogeneous polynomials of every degree `k`. -/
theorem coordActionAlgEquiv_isHomogeneous (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (m + 1) → Rˣ) {k : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p.IsHomogeneous k) :
    (coordActionAlgEquiv σ u p).IsHomogeneous k := by
  rw [← one_mul k]
  exact hp.aeval _ fun i ↦ by
    simpa only [one_mul] using isHomogeneous_C_mul_X (u i : R) (σ i)

theorem coordActionAlgEquiv_isHomogeneous_iff (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (m + 1) → Rˣ) {k : ℕ} (p : MvPolynomial (Fin (m + 1)) R) :
    (coordActionAlgEquiv σ u p).IsHomogeneous k ↔ p.IsHomogeneous k := by
  refine ⟨fun hp ↦ ?_, coordActionAlgEquiv_isHomogeneous σ u⟩
  have hsymm : ((coordActionAlgEquiv σ u).symm (coordActionAlgEquiv σ u p)).IsHomogeneous k := by
    change (aeval (fun j ↦ C (((u (σ.symm j))⁻¹ : Rˣ) : R) * X (σ.symm j))
      (coordActionAlgEquiv σ u p)).IsHomogeneous k
    rw [← one_mul k]
    exact hp.aeval _ fun j ↦ by
      simpa only [one_mul] using
        isHomogeneous_C_mul_X (((u (σ.symm j))⁻¹ : Rˣ) : R) (σ.symm j)
  simpa only [AlgEquiv.symm_apply_apply] using hsymm

/-- When `coordActionAlgEquiv σ u` scales `G` by a unit `c : Rˣ`, it stabilizes the principal
ideal `(G)`. -/
theorem map_ideal_coordActionAlgEquiv {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    (ideal hG).toIdeal = (ideal hG).toIdeal.map (coordActionAlgEquiv σ u : _ →+* _) := by
  obtain ⟨c, hc⟩ := hinv
  have hG_eq : (coordActionAlgEquiv σ u : MvPolynomial (Fin (m + 1)) R →+* _) G =
      C (c : R) * G := by
    change coordActionAlgEquiv σ u G = C (c : R) * G
    rwa [← smul_eq_C_mul]
  rw [toIdeal_ideal, Ideal.map_span, Set.image_singleton, hG_eq]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ rfl
    refine Ideal.mem_span_singleton.mpr ⟨C (c⁻¹ : Rˣ), ?_⟩
    rw [mul_right_comm, ← C_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, C_1, one_mul]
  · rintro _ rfl
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

/-- Quotient `R`-algebra automorphism of `R[X_0, …, X_m] ⧸ (G)` induced by `coordActionAlgEquiv`
when `(G)` is preserved (`∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G`). -/
noncomputable def coordQuotientAlgEquiv {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    (MvPolynomial (Fin (m + 1)) R ⧸ (ideal hG).toIdeal) ≃ₐ[R]
      (MvPolynomial (Fin (m + 1)) R ⧸ (ideal hG).toIdeal) :=
  Ideal.quotientEquivAlg (ideal hG).toIdeal (ideal hG).toIdeal (coordActionAlgEquiv σ u)
    (map_ideal_coordActionAlgEquiv hG hinv)

@[simp, grind =]
theorem coordQuotientAlgEquiv_mk {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G)
    (p : MvPolynomial (Fin (m + 1)) R) :
    coordQuotientAlgEquiv hG hinv (Ideal.Quotient.mk (ideal hG).toIdeal p) =
      Ideal.Quotient.mk (ideal hG).toIdeal (coordActionAlgEquiv σ u p) :=
  rfl

/-- Graded ring homomorphism on the quotient grading `(ideal hG).quotientGrading` underlying
`coordQuotientAlgEquiv hG hinv`. -/
noncomputable def coordQuotientGradedHom {σ : Equiv.Perm (Fin (m + 1))}
    {u : Fin (m + 1) → Rˣ} (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    (ideal hG).quotientGrading →+*ᵍ (ideal hG).quotientGrading where
  toRingHom := (coordQuotientAlgEquiv hG hinv).toRingHom
  map_mem {k x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change coordQuotientAlgEquiv hG hinv (Ideal.Quotient.mk (ideal hG).toIdeal p) ∈
      (ideal hG).quotientGrading k
    rw [coordQuotientAlgEquiv_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (ideal hG).toIdeal
      ((mem_homogeneousSubmodule k _).mpr
        (coordActionAlgEquiv_isHomogeneous σ u ((mem_homogeneousSubmodule k p).mp hp)))

/-- Inverse graded ring homomorphism on `(ideal hG).quotientGrading` underlying
`(coordQuotientAlgEquiv hG hinv).symm`. -/
noncomputable def coordQuotientSymmGradedHom {σ : Equiv.Perm (Fin (m + 1))}
    {u : Fin (m + 1) → Rˣ} (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    (ideal hG).quotientGrading →+*ᵍ (ideal hG).quotientGrading where
  toRingHom := (coordQuotientAlgEquiv hG hinv).symm.toRingHom
  map_mem {k x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    have hsymm : (coordQuotientAlgEquiv hG hinv).symm
        (Ideal.Quotient.mk (ideal hG).toIdeal p) =
        Ideal.Quotient.mk (ideal hG).toIdeal ((coordActionAlgEquiv σ u).symm p) := by
      rw [AlgEquiv.symm_apply_eq, coordQuotientAlgEquiv_mk, AlgEquiv.apply_symm_apply]
    change (coordQuotientAlgEquiv hG hinv).symm (Ideal.Quotient.mk (ideal hG).toIdeal p) ∈
      (ideal hG).quotientGrading k
    rw [hsymm]
    have hhom : ((coordActionAlgEquiv σ u).symm p).IsHomogeneous k := by
      rw [← coordActionAlgEquiv_isHomogeneous_iff σ u, AlgEquiv.apply_symm_apply]
      exact (mem_homogeneousSubmodule k p).mp hp
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ (ideal hG).toIdeal
      ((mem_homogeneousSubmodule k _).mpr hhom)

/-- Scheme automorphism of `projectiveHypersurface hG` induced by a graded coordinate action
`X i ↦ u i * X (σ i)` preserving `(G)` up to a scalar unit `c : Rˣ`. -/
noncomputable def coordAut {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    Aut (projectiveHypersurface hG) :=
  .of (Proj.mapIso (coordQuotientGradedHom hG hinv) (coordQuotientSymmGradedHom hG hinv)
    (fun x ↦ (coordQuotientAlgEquiv hG hinv).apply_symm_apply x)
    (fun x ↦ (coordQuotientAlgEquiv hG hinv).symm_apply_apply x))

/-- The underlying morphism of `coordAut hG hinv` is `Proj.map` of `coordQuotientGradedHom`. -/
theorem coordAut_asIso_hom {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    (coordAut hG hinv).asIso.hom =
      Proj.map (coordQuotientGradedHom hG hinv)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (coordQuotientAlgEquiv hG hinv).surjective) :=
  Proj.mapIso_hom (coordQuotientGradedHom hG hinv) (coordQuotientSymmGradedHom hG hinv)
    (fun x ↦ (coordQuotientAlgEquiv hG hinv).apply_symm_apply x)
    (fun x ↦ (coordQuotientAlgEquiv hG hinv).symm_apply_apply x)

/-- `coordAut hG hinv` is a scheme automorphism over `Spec (.of R)`. -/
theorem coordAut_isOver {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G) :
    Scheme.Hom.IsOver (coordAut hG hinv).asIso.hom (Spec (.of R)) where
  comp_over := by
    rw [coordAut_asIso_hom, HomogeneousIdeal.over_proj_quotientGrading]
    refine Proj.map_toSpecCoeff _ (coordQuotientGradedHom hG hinv) _ fun r ↦ Subtype.ext ?_
    change (coordQuotientAlgEquiv hG hinv) (algebraMap R _ r) = algebraMap R _ r
    exact (coordQuotientAlgEquiv hG hinv).commutes r

section Naturality

variable {L : Type u} [Field L] [Algebra R L]

/-- Transformed coordinate tuple `i ↦ u i * v (σ i)` remains nonzero whenever `v ≠ 0`. -/
theorem coord_transformed_ne_zero {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    {v : Fin (m + 1) → L} (hv : v ≠ 0) :
    (fun i ↦ algebraMap R L (u i : R) * v (σ i)) ≠ 0 := by
  intro h0
  apply hv
  funext j
  have hj := congrFun h0 (σ.symm j)
  simp only [Equiv.apply_symm_apply, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left
    ((Units.map (algebraMap R L).toMonoidHom (u (σ.symm j))).ne_zero)

/-- Transformed coordinate tuple `i ↦ u i * v (σ i)` vanishes on `G` when `coordActionAlgEquiv σ u`
scales `G` by a unit and `aeval v G = 0`. -/
theorem coord_transformed_aeval_eq_zero {σ : Equiv.Perm (Fin (m + 1))}
    {u : Fin (m + 1) → Rˣ} (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G)
    {v : Fin (m + 1) → L} (hvG : aeval v G = 0) :
    aeval (fun i ↦ algebraMap R L (u i : R) * v (σ i)) G = 0 := by
  obtain ⟨c, hc⟩ := hinv
  have hcomp : aeval (fun i ↦ algebraMap R L (u i : R) * v (σ i)) =
      (aeval v).comp (coordActionAlgEquiv σ u).toAlgHom := by
    refine algHom_ext fun i ↦ ?_
    simp
  rw [hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hc, smul_eq_C_mul,
    map_mul, hvG, mul_zero]

/-- **Naturality of `coordAut` on `pointHomOfTuple`:** postcomposing `pointHomOfTuple hG hv hvG`
with `(coordAut hG hinv).asIso.hom` yields `pointHomOfTuple` at the pulled-back vector
`fun i ↦ algebraMap R L (u i : R) * v (σ i)`. -/
theorem pointHomOfTuple_comp_coordAut_hom {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G)
    {v : Fin (m + 1) → L} (hv : v ≠ 0) (hvG : aeval v G = 0) :
    pointHomOfTuple hG hv hvG ≫ (coordAut hG hinv).asIso.hom =
      pointHomOfTuple hG (coord_transformed_ne_zero hv)
        (coord_transformed_aeval_eq_zero hinv hvG) := by
  let v' : Fin (m + 1) → L := fun i ↦ algebraMap R L (u i : R) * v (σ i)
  have hv' : v' ≠ 0 := coord_transformed_ne_zero hv
  have hv'G : aeval v' G = 0 := coord_transformed_aeval_eq_zero hinv hvG
  obtain ⟨j, hv'j⟩ := Function.ne_iff.mp hv'
  have hσj : v (σ j) ≠ 0 := right_ne_zero_of_mul hv'j
  let F := coordQuotientGradedHom hG hinv
  have hcomp_eval : (quotientEvalAlgHom hG hvG).toRingHom.comp F.toRingHom =
      (quotientEvalAlgHom hG hv'G).toRingHom := by
    have hcomp_alg : (aeval v).comp (coordActionAlgEquiv σ u).toAlgHom = aeval v' := by
      refine algHom_ext fun i ↦ ?_
      simp [v']
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change quotientEvalAlgHom hG hvG (coordQuotientAlgEquiv hG hinv (Ideal.Quotient.mk _ p)) =
      quotientEvalAlgHom hG hv'G (Ideal.Quotient.mk _ p)
    rw [coordQuotientAlgEquiv_mk, quotientEvalAlgHom_mk, quotientEvalAlgHom_mk]
    exact AlgHom.congr_fun hcomp_alg p
  have hFj_deg : F (Ideal.Quotient.mk (ideal hG).toIdeal (X j)) ∈ (ideal hG).quotientGrading 1 :=
    F.map_mem ((ideal hG).mk_X_mem_quotientGrading j)
  have hFj_unit : IsUnit ((quotientEvalAlgHom hG hvG).toRingHom
      (F (Ideal.Quotient.mk (ideal hG).toIdeal (X j)))) := by
    change IsUnit (((quotientEvalAlgHom hG hvG).toRingHom.comp F.toRingHom)
      (Ideal.Quotient.mk (ideal hG).toIdeal (X j)))
    rw [hcomp_eval]
    exact isUnit_quotientEvalAlgHom_mk_X hG hv'G hv'j
  rw [coordAut_asIso_hom, pointHomOfTuple_eq_awayLift hG hv hvG hσj,
    pointHomOfTuple_eq_awayLift hG hv' hv'G hv'j,
    Proj.SpecMap_awayLift_awayι_eq (quotientEvalAlgHom hG hvG).toRingHom
      ((ideal hG).mk_X_mem_quotientGrading (σ j)) one_pos hFj_deg one_pos
      (isUnit_quotientEvalAlgHom_mk_X hG hvG hσj) hFj_unit,
    Category.assoc, Proj.awayι_comp_map F _ one_pos
      (Ideal.Quotient.mk (ideal hG).toIdeal (X j)) ((ideal hG).mk_X_mem_quotientGrading j),
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, Away.lift_comp_map]
  simp only [hcomp_eval]

/-- If `coordAut hG hinv` acts as the identity scheme automorphism on `projectiveHypersurface hG`,
then for every field `L` over `R` and every nonzero `L`-zero `v` of `G`, the transformed coordinate
vector `fun i ↦ algebraMap R L (u i : R) * v (σ i)` is a scalar unit multiple of `v`. -/
theorem coordAut_eq_one_imp_smul_eq {σ : Equiv.Perm (Fin (m + 1))} {u : Fin (m + 1) → Rˣ}
    (hinv : ∃ c : Rˣ, coordActionAlgEquiv σ u G = (c : R) • G)
    (hid : (coordAut hG hinv).asIso.hom = 𝟙 (projectiveHypersurface hG))
    {v : Fin (m + 1) → L} (hv : v ≠ 0) (hvG : aeval v G = 0) :
    ∃ c : Lˣ, c • (fun i ↦ algebraMap R L (u i : R) * v (σ i)) = v := by
  have hpt : pointHomOfTuple hG (coord_transformed_ne_zero hv)
      (coord_transformed_aeval_eq_zero hinv hvG) = pointHomOfTuple hG hv hvG := by
    rw [← pointHomOfTuple_comp_coordAut_hom hG hinv hv hvG, hid, Category.comp_id]
  exact (pointHomOfTuple_eq_iff hG _ _ hv hvG).mp hpt

end Naturality

end GradedCoordinateAutomorphisms

section Witnesses

/-- Fermat quadric form `X₀² + X₁² + X₂² + X₃²` over `ℚ` used for the positive witness. -/
noncomputable def fermatQuadricThree : MvPolynomial (Fin 4) ℚ :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2

/-- Homogeneity of `fermatQuadricThree` of degree `2`. -/
theorem fermatQuadricThree_hom : fermatQuadricThree.IsHomogeneous 2 :=
  (((isHomogeneous_X_pow (R := ℚ) 0 2).add (isHomogeneous_X_pow 1 2)).add
    (isHomogeneous_X_pow 2 2)).add (isHomogeneous_X_pow 3 2)

private theorem fermatQuadricThree_pderiv (j : Fin 4) :
    pderiv j fermatQuadricThree = 2 * X j := by
  fin_cases j <;> simp [fermatQuadricThree, pderiv_X, two_mul]

/-- Positive `[Nontrivial]` witness over `ℚ`: the Fermat quadric surface
`X₀² + X₁² + X₂² + X₃² = 0` in `ℙ³_ℚ` is smooth of relative dimension `2` over `Spec ℚ`, has regular
local rings, is integral, is nonempty, and has topological Krull dimension `2`. -/
theorem fermatQuadricThree_smooth_and_isIntegral :
    SmoothOfRelativeDimension 2 (projectiveHypersurface fermatQuadricThree_hom ↘ Spec (.of ℚ)) ∧
      (∀ x : projectiveHypersurface fermatQuadricThree_hom,
        IsRegularLocalRing ((projectiveHypersurface fermatQuadricThree_hom).presheaf.stalk x)) ∧
      IsIntegral (projectiveHypersurface fermatQuadricThree_hom) ∧
      Nonempty (projectiveHypersurface fermatQuadricThree_hom) ∧
      topologicalKrullDim (projectiveHypersurface fermatQuadricThree_hom) = 2 := by
  have hsm : ∀ b : Fin 4 → AlgebraicClosure ℚ, b ≠ 0 → aeval b fermatQuadricThree = 0 →
      ∃ j, aeval b (pderiv j fermatQuadricThree) ≠ 0 := by
    intro b hb _
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    refine ⟨j, ?_⟩
    rw [fermatQuadricThree_pderiv, map_mul, map_ofNat, aeval_X]
    exact mul_ne_zero (by norm_num) hj
  have : IsIntegral (projectiveHypersurface fermatQuadricThree_hom) :=
    isIntegral (n := 2) fermatQuadricThree_hom hsm (by decide) (by decide)
  have : Nonempty (projectiveHypersurface fermatQuadricThree_hom) :=
    ⟨genericPoint (projectiveHypersurface fermatQuadricThree_hom)⟩
  exact ⟨smoothOfRelativeDimension (n := 2) fermatQuadricThree_hom hsm,
    isRegularLocalRing_stalk (n := 2) fermatQuadricThree_hom hsm,
    inferInstance,
    inferInstance,
    topologicalKrullDim_eq (n := 2) fermatQuadricThree_hom hsm⟩

/-- Negative `[Nontrivial]` witness over `ℚ`: the doubled hyperplane `(X₀ : ℚ[X₀, X₁, X₂])²` is
homogeneous of degree `2`, is not smooth (`¬ MvPolynomial.IsSmoothHypersurfaceForm 2 _`), and is
reducible. -/
theorem degenerateQuadricThree_not_smooth_and_reducible :
    let G : MvPolynomial (Fin 3) ℚ := X 0 ^ 2
    G.IsHomogeneous 2 ∧ ¬ MvPolynomial.IsSmoothHypersurfaceForm 2 G ∧ ¬ Irreducible G := by
  intro G
  refine ⟨isHomogeneous_X_pow 0 2, fun hsm ↦ ?_, fun hirr ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hsm.exists_pderiv_ne_zero
      (fun h ↦ by simpa using congrFun h (1 : Fin 3) : (![0, (1 : ℚ), 0] : Fin 3 → ℚ) ≠ 0)
      (by simp [G])
    fin_cases i <;> simp [G, pderiv_X] at hi
  · rcases hirr.isUnit_or_isUnit (show G = X 0 * X 0 by simp [G, sq]) with h | h
    · have hdeg := (MvPolynomial.isUnit_iff_totalDegree_eq_zero (X_ne_zero 0)).mp h
      simp at hdeg
    · have hdeg := (MvPolynomial.isUnit_iff_totalDegree_eq_zero (X_ne_zero 0)).mp h
      simp at hdeg

end Witnesses

end TauCeti.AlgebraicGeometry.projectiveHypersurface

end
