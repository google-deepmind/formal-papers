/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronElkik

import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Transitivity and Unit-Ideal Smoothing for Smooth Factorization

Develops core algebraic closure and smoothing properties of `Algebra.HasSmoothFactorization`:
directed unions of subalgebras, transitivity via submersive descent and base change
(Stacks Tag 07M8 / 07GC), smooth factorization from a smooth open cover, and unit-ideal Elkik
smoothing (Stacks Tag 07C5).

## Main declarations

* `Algebra.HasSmoothFactorization.of_directed_iSup`: smooth factorization descends from a
  nonempty directed covering family of `A`-subalgebras.
* `Algebra.HasSmoothFactorization.trans`: transitivity of `Algebra.HasSmoothFactorization` in a
  tower `A → B → R`.
* `Algebra.exists_smooth_factorization_of_smooth_span`: factorization of `B →ₐ[A] R` through a
  smooth `A`-algebra when elements with smooth away-localizations generate the unit ideal in `R`.
* `Algebra.exists_smooth_factorization_of_elkik_top`: unit-ideal Elkik smoothing when the image
  of `MvPolynomial.elkikJacobianIdeal f` generates the unit ideal of `R`.
-/

public section

open MvPolynomial TensorProduct
open scoped KaehlerDifferential

universe u

namespace Algebra

/-! ### 1. Directed Unions and Transitivity -/

section DirectedAndTrans

/-- If `R` is covered by a nonempty directed family of `A`-subalgebras each admitting smooth
factorizations, then `A → R` admits smooth factorizations. -/
theorem HasSmoothFactorization.of_directed_iSup {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {ι : Type*} [Nonempty ι] (S : ι → Subalgebra A R)
    (hdir : Directed (· ≤ ·) S) (hcov : ∀ r : R, ∃ i : ι, r ∈ S i)
    (hS : ∀ i : ι, HasSmoothFactorization A (S i)) :
    HasSmoothFactorization A R := by
  intro B _ _ _ f
  obtain ⟨n, m, rels, ⟨e⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
  let fP : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range rels)) →ₐ[A] R := f.comp e.toAlgHom
  have hex : ∀ k : Fin n, ∃ i : ι, fP (Ideal.Quotient.mk _ (X k)) ∈ S i :=
    fun k ↦ hcov (fP (Ideal.Quotient.mk _ (X k)))
  choose idx hidx using hex
  have hbound : ∀ s : Finset (Fin n), ∃ i : ι, ∀ k ∈ s, S (idx k) ≤ S i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | insert a s _ ih =>
      obtain ⟨i₀, hi₀⟩ := ih
      obtain ⟨i₁, hi₁a, hi₁₀⟩ := hdir (idx a) i₀
      refine ⟨i₁, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hi₁a
      · exact (hi₀ k hks).trans hi₁₀
  obtain ⟨i, hi⟩ := hbound Finset.univ
  have hmem (k : Fin n) : fP (Ideal.Quotient.mk _ (X k)) ∈ S i :=
    hi k (Finset.mem_univ k) (hidx k)
  let evS : MvPolynomial (Fin n) A →ₐ[A] S i :=
    MvPolynomial.aeval fun k ↦ (⟨fP (Ideal.Quotient.mk _ (X k)), hmem k⟩ : S i)
  have hevS_val (p : MvPolynomial (Fin n) A) : (S i).val (evS p) = fP (Ideal.Quotient.mk _ p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [evS, MvPolynomial.aeval_C, AlgHom.commutes]
      exact (AlgHom.commutes fP a).symm
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p k hp =>
      simp only [map_mul, hp, evS, aeval_X]
      rfl
  let fS : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range rels)) →ₐ[A] S i :=
    Ideal.Quotient.liftₐ _ evS fun p hp ↦ by
      apply Subtype.ext
      change (S i).val (evS p) = 0
      rw [hevS_val, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  obtain ⟨C, _, _, gP, kS, hC_sm, hkg⟩ := hS i B (fS.comp e.symm.toAlgHom)
  refine ⟨C, inferInstance, inferInstance, gP, (S i).val.comp kS, hC_sm, ?_⟩
  ext b
  have hb := AlgHom.congr_fun hkg b
  change (S i).val (kS (gP b)) = f b
  rw [show kS (gP b) = fS (e.symm b) from hb]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e.symm b)
  rw [← hp]
  change (S i).val (evS p) = f b
  rw [hevS_val]
  change f (e (Ideal.Quotient.mk _ p)) = f b
  rw [hp, AlgEquiv.apply_symm_apply]

/-- Helper for `HasSmoothFactorization.trans`: lifts a polynomial in `MvPolynomial ι B` whose
coefficients lie in a finite set `T ⊆ B` to `MvPolynomial ι (MvPolynomial (Fin N) A)`. -/
private noncomputable def liftPolyCoeff {A B : Type u} [CommRing A] [CommRing B]
    {ι : Type} {N : ℕ} (T : Finset B) (eT : Fin N ≃ T)
    (p : MvPolynomial ι B) : MvPolynomial ι (MvPolynomial (Fin N) A) := by
  classical
  exact ∑ d ∈ p.support,
    if h : p.coeff d ∈ T then
      MvPolynomial.monomial d (MvPolynomial.X (eT.symm ⟨p.coeff d, h⟩))
    else 0

private lemma map_liftPolyCoeff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type} {N : ℕ} (T : Finset B) (eT : Fin N ≃ T)
    (p : MvPolynomial ι B) (hp : ∀ d ∈ p.support, p.coeff d ∈ T) :
    MvPolynomial.map (MvPolynomial.aeval (R := A) (fun k : Fin N ↦ (eT k : B))).toRingHom
      (liftPolyCoeff (A := A) T eT p) = p := by
  classical
  simp only [liftPolyCoeff, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [hp d hd, dite_true, MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.aeval_X, Equiv.apply_symm_apply]

/-- Helper for `HasSmoothFactorization.trans`: given a standard smooth `B`-algebra `C` factoring
`B ⊗[A] P →ₐ[B] R` where `P = A[X₁,…,Xₙ] ⧸ (h₁,…,hₘ)`, descends the submersive presentation
and the map `P → C` to a finitely presented `A`-algebra `B₀ →ₐ[A] B`. -/
private lemma exists_submersive_descent {A B C R : Type u} [CommRing A] [CommRing B]
    [CommRing C] [CommRing R] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra A R] [Algebra B R] [IsScalarTower A B R] [Algebra.IsStandardSmooth B C]
    {nP mP : ℕ} (hP : Fin mP → MvPolynomial (Fin nP) A)
    (fP : (MvPolynomial (Fin nP) A ⧸ Ideal.span (Set.range hP)) →ₐ[A] R)
    (g₁ : (MvPolynomial (Fin nP) B ⧸
        Ideal.span (Set.range (MvPolynomial.map (algebraMap A B) ∘ hP))) →ₐ[B] C)
    (k₁ : C →ₐ[B] R)
    (hcomp : ∀ i : Fin nP, k₁ (g₁ (Ideal.Quotient.mk _ (X i))) = fP (Ideal.Quotient.mk _ (X i))) :
    ∃ (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A B₀) (_ : Algebra.FinitePresentation A B₀)
      (φB₀ : B₀ →ₐ[A] B) (C₀ : Type u) (_ : CommRing C₀) (_ : Algebra B₀ C₀)
      (_ : Algebra A C₀) (_ : IsScalarTower A B₀ C₀) (_ : Algebra.IsStandardSmooth B₀ C₀)
      (g₀ : (MvPolynomial (Fin nP) A ⧸ Ideal.span (Set.range hP)) →ₐ[A] C₀)
      (ψ₀ : C₀ →ₐ[A] C),
      (∀ b₀ : B₀, ψ₀ (algebraMap B₀ C₀ b₀) = algebraMap B C (φB₀ b₀)) ∧
      ((k₁.restrictScalars A).comp ψ₀).comp g₀ = fP := by
  classical
  obtain ⟨ι, σ, _, _, ⟨S⟩⟩ := Algebra.IsStandardSmooth.out (R := B) (S := C)
  cases nonempty_fintype ι
  cases nonempty_fintype σ
  -- Witness that `S.jacobian` is a unit in `C` via `u * det - 1 = ∑ j, q j * S.relation j`.
  obtain ⟨uC, huC⟩ := S.jacobian_isUnit.exists_left_inv
  obtain ⟨u, hu⟩ := S.algebraMap_surjective uC
  have hdet_rel : u * S.jacobiMatrix.det - 1 ∈ Ideal.span (Set.range S.relation) := by
    rw [S.span_range_relation_eq_ker, S.ker_eq_ker_aeval_val, RingHom.mem_ker, RingHom.coe_coe,
      map_sub, map_mul, map_one]
    have hu' : MvPolynomial.aeval S.val u = uC := by
      rw [← S.algebraMap_apply]; exact hu
    have hJ : MvPolynomial.aeval S.val S.jacobiMatrix.det = S.jacobian := by
      rw [← S.algebraMap_apply]; exact (S.jacobian_eq_jacobiMatrix_det).symm
    rw [hu', hJ, huC, sub_self]
  obtain ⟨q, hq⟩ : ∃ q : σ → MvPolynomial ι B,
      u * S.jacobiMatrix.det - 1 = ∑ j : σ, q j * S.relation j := by
    rw [Ideal.mem_span_range_iff_exists_fun] at hdet_rel
    obtain ⟨q, hq⟩ := hdet_rel
    exact ⟨q, hq.symm⟩
  -- Lift `g₁ (mk (X i))` to `pLift i : MvPolynomial ι B`.
  have hpLift_ex (i : Fin nP) :
      ∃ p : MvPolynomial ι B, MvPolynomial.aeval S.val p = g₁ (Ideal.Quotient.mk _ (X i)) := by
    obtain ⟨p, hp⟩ := S.algebraMap_surjective (g₁ (Ideal.Quotient.mk _ (X i)))
    exact ⟨p, by rw [← S.algebraMap_apply]; exact hp⟩
  choose pLift hpLift using hpLift_ex
  -- Witness `aeval pLift (map (algebraMap A B) (hP l)) ∈ Ideal.span (Set.range S.relation)`.
  have hcRel_ex (l : Fin mP) : ∃ c : σ → MvPolynomial ι B,
      MvPolynomial.aeval pLift (MvPolynomial.map (algebraMap A B) (hP l)) =
        ∑ j : σ, c j * S.relation j := by
    have hmem : MvPolynomial.aeval pLift (MvPolynomial.map (algebraMap A B) (hP l)) ∈
        Ideal.span (Set.range S.relation) := by
      rw [S.span_range_relation_eq_ker, S.ker_eq_ker_aeval_val, RingHom.mem_ker, RingHom.coe_coe]
      rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_map_algebraMap]
      have hfun : (fun i ↦ MvPolynomial.aeval S.val (pLift i)) =
          (fun i ↦ g₁ (Ideal.Quotient.mk _ (X i))) := funext hpLift
      rw [hfun]
      have haeval : MvPolynomial.aeval (R := A) (fun i ↦ g₁ (Ideal.Quotient.mk _ (X i))) (hP l) =
          g₁ (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap A B) (hP l))) := by
        have h1 := MvPolynomial.aeval_map_algebraMap B (fun i ↦ g₁ (Ideal.Quotient.mk _ (X i)))
          (hP l)
        rw [← h1]
        have h2 : MvPolynomial.aeval (R := B) (fun i ↦ g₁ (Ideal.Quotient.mk _ (X i))) =
            g₁.comp (Ideal.Quotient.mkₐ B _) := by
          ext i; simp
        rw [h2]; rfl
      rw [haeval]
      have hzero : Ideal.Quotient.mk
          (Ideal.span (Set.range (MvPolynomial.map (algebraMap A B) ∘ hP)))
          (MvPolynomial.map (algebraMap A B) (hP l)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l, rfl⟩)
      rw [hzero, map_zero]
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  choose cRel hcRel using hcRel_ex
  -- Collect all coefficients appearing in `S.relation`, `u`, `q`, `pLift`, `cRel`.
  let coeffsOf (p : MvPolynomial ι B) : Finset B := p.support.image p.coeff
  let T : Finset B :=
    (Finset.univ.biUnion fun j : σ ↦ coeffsOf (S.relation j)) ∪
    coeffsOf u ∪
    (Finset.univ.biUnion fun j : σ ↦ coeffsOf (q j)) ∪
    (Finset.univ.biUnion fun i : Fin nP ↦ coeffsOf (pLift i)) ∪
    (Finset.univ.biUnion fun l : Fin mP ↦ Finset.univ.biUnion fun j : σ ↦ coeffsOf (cRel l j))
  let N := Fintype.card T
  let eT : Fin N ≃ T := (Fintype.equivFin T).symm
  let ev : MvPolynomial (Fin N) A →ₐ[A] B := MvPolynomial.aeval (fun k : Fin N ↦ (eT k : B))
  let rel₀ : σ → MvPolynomial ι (MvPolynomial (Fin N) A) :=
    fun j ↦ liftPolyCoeff (A := A) T eT (S.relation j)
  let u₀ : MvPolynomial ι (MvPolynomial (Fin N) A) := liftPolyCoeff (A := A) T eT u
  let q₀ : σ → MvPolynomial ι (MvPolynomial (Fin N) A) :=
    fun j ↦ liftPolyCoeff (A := A) T eT (q j)
  let pLift₀ : Fin nP → MvPolynomial ι (MvPolynomial (Fin N) A) :=
    fun i ↦ liftPolyCoeff (A := A) T eT (pLift i)
  let cRel₀ : Fin mP → σ → MvPolynomial ι (MvPolynomial (Fin N) A) :=
    fun l j ↦ liftPolyCoeff (A := A) T eT (cRel l j)
  have hmap_rel₀ (j : σ) : MvPolynomial.map ev.toRingHom (rel₀ j) = S.relation j := by
    refine map_liftPolyCoeff T eT (S.relation j) fun d hd ↦ ?_
    simp only [T, coeffsOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨j, d, hd, rfl⟩)))
  have hmap_u₀ : MvPolynomial.map ev.toRingHom u₀ = u := by
    refine map_liftPolyCoeff T eT u fun d hd ↦ ?_
    simp only [T, coeffsOf, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨d, hd, rfl⟩)))
  have hmap_q₀ (j : σ) : MvPolynomial.map ev.toRingHom (q₀ j) = q j := by
    refine map_liftPolyCoeff T eT (q j) fun d hd ↦ ?_
    simp only [T, coeffsOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inl (Or.inr ⟨j, d, hd, rfl⟩))
  have hmap_pLift₀ (i : Fin nP) : MvPolynomial.map ev.toRingHom (pLift₀ i) = pLift i := by
    refine map_liftPolyCoeff T eT (pLift i) fun d hd ↦ ?_
    simp only [T, coeffsOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inr ⟨i, d, hd, rfl⟩)
  have hmap_cRel₀ (l : Fin mP) (j : σ) : MvPolynomial.map ev.toRingHom (cRel₀ l j) = cRel l j := by
    refine map_liftPolyCoeff T eT (cRel l j) fun d hd ↦ ?_
    simp only [T, coeffsOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨l, j, d, hd, rfl⟩
  -- Build the error polynomials over `MvPolynomial (Fin N) A`.
  let jacMat₀ : Matrix σ σ (MvPolynomial ι (MvPolynomial (Fin N) A)) :=
    Matrix.of fun i j ↦ MvPolynomial.pderiv (S.map i) (rel₀ j)
  let errJac : MvPolynomial ι (MvPolynomial (Fin N) A) :=
    u₀ * jacMat₀.det - 1 - ∑ j : σ, q₀ j * rel₀ j
  let errRel (l : Fin mP) : MvPolynomial ι (MvPolynomial (Fin N) A) :=
    MvPolynomial.aeval pLift₀ (MvPolynomial.map (algebraMap A (MvPolynomial (Fin N) A)) (hP l)) -
      ∑ j : σ, cRel₀ l j * rel₀ j
  have herrJac_map : MvPolynomial.map ev.toRingHom errJac = 0 := by
    have hmat : (MvPolynomial.map ev.toRingHom).mapMatrix jacMat₀ = S.jacobiMatrix := by
      ext i j : 1
      rw [RingHom.mapMatrix_apply, Matrix.map_apply,
        PreSubmersivePresentation.jacobiMatrix_apply]
      change MvPolynomial.map ev.toRingHom (MvPolynomial.pderiv (S.map i) (rel₀ j)) = _
      rw [← MvPolynomial.pderiv_map, hmap_rel₀]
    have hdet : MvPolynomial.map ev.toRingHom jacMat₀.det = S.jacobiMatrix.det := by
      rw [← hmat, RingHom.map_det]
    simp only [errJac, map_sub, map_mul, map_one, map_sum, hmap_u₀, hmap_q₀, hmap_rel₀, hdet, hq,
      sub_self]
  have herrRel_map (l : Fin mP) : MvPolynomial.map ev.toRingHom (errRel l) = 0 := by
    simp only [errRel, map_sub, map_sum, map_mul, hmap_cRel₀, hmap_rel₀]
    have hbind : MvPolynomial.map ev.toRingHom
        (MvPolynomial.aeval pLift₀
          (MvPolynomial.map (algebraMap A (MvPolynomial (Fin N) A)) (hP l))) =
        MvPolynomial.aeval pLift (MvPolynomial.map (algebraMap A B) (hP l)) := by
      rw [MvPolynomial.map_aeval_eq_aeval_map_map, MvPolynomial.map_map]
      have hring : ev.toRingHom.comp (algebraMap A (MvPolynomial (Fin N) A)) = algebraMap A B := by
        ext a; exact AlgHom.commutes ev a
      rw [hring]
      have hfun : (fun i ↦ MvPolynomial.map ev.toRingHom (pLift₀ i)) = pLift := funext hmap_pLift₀
      rw [hfun]
    rw [hbind, hcRel l, sub_self]
  -- Let `K₀` be the finitely generated ideal of all coefficients of `errJac` and `errRel l`.
  let coeffSet : Finset (MvPolynomial (Fin N) A) :=
    (errJac.support.image errJac.coeff) ∪
      Finset.univ.biUnion fun l : Fin mP ↦ (errRel l).support.image (errRel l).coeff
  let K₀ : Ideal (MvPolynomial (Fin N) A) := Ideal.span (coeffSet : Set (MvPolynomial (Fin N) A))
  have hK₀_le : K₀ ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]
    intro p hp
    simp only [Finset.mem_coe, coeffSet, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hp
    rcases hp with ⟨d, _, rfl⟩ | ⟨l, d, _, rfl⟩
    · have h := congrArg (fun q ↦ q.coeff d) herrJac_map
      simpa [MvPolynomial.coeff_map] using h
    · have h := congrArg (fun q ↦ q.coeff d) (herrRel_map l)
      simpa [MvPolynomial.coeff_map] using h
  let B₀ := MvPolynomial (Fin N) A ⧸ K₀
  have hB₀_fp : Algebra.FinitePresentation A B₀ :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span coeffSet.finite_toSet)
  let φB₀ : B₀ →ₐ[A] B := Ideal.Quotient.liftₐ K₀ ev fun p hp ↦ hK₀_le hp
  let qK₀ : MvPolynomial (Fin N) A →+* B₀ := Ideal.Quotient.mk K₀
  have hmap_errJac_zero : MvPolynomial.map qK₀ errJac = 0 := by
    ext d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ errJac.support
    · simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))))
    · simp [MvPolynomial.notMem_support_iff.mp hd]
  have hmap_errRel_zero (l : Fin mP) : MvPolynomial.map qK₀ (errRel l) = 0 := by
    ext d
    rw [MvPolynomial.coeff_map]
    by_cases hd : d ∈ (errRel l).support
    · have hmem : (errRel l).coeff d ∈ K₀ := Ideal.subset_span (Finset.mem_coe.mpr
        (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_image_of_mem _ hd⟩)))
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    · simp [MvPolynomial.notMem_support_iff.mp hd]
  -- Define `C₀ := MvPolynomial ι B₀ ⧸ Ideal.span (Set.range (map qK₀ ∘ rel₀))`.
  let relB₀ : σ → MvPolynomial ι B₀ := fun j ↦ MvPolynomial.map qK₀ (rel₀ j)
  let J₀ : Ideal (MvPolynomial ι B₀) := Ideal.span (Set.range relB₀)
  let C₀ := MvPolynomial ι B₀ ⧸ J₀
  let P₀ : Algebra.PreSubmersivePresentation B₀ C₀ ι σ :=
    Algebra.PreSubmersivePresentation.naive (v := relB₀) S.map S.map_inj
  have hP₀_unit : IsUnit P₀.jacobian := by
    rw [P₀.jacobian_eq_jacobiMatrix_det]
    have hmat₀ : P₀.jacobiMatrix = (MvPolynomial.map qK₀).mapMatrix jacMat₀ := by
      ext i j : 1
      rw [RingHom.mapMatrix_apply, Matrix.map_apply,
        Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
      change MvPolynomial.pderiv (S.map i) (MvPolynomial.map qK₀ (rel₀ j)) =
        MvPolynomial.map qK₀ (MvPolynomial.pderiv (S.map i) (rel₀ j))
      rw [MvPolynomial.pderiv_map]
    have hdet₀ : MvPolynomial.map qK₀ jacMat₀.det = P₀.jacobiMatrix.det := by
      rw [hmat₀, RingHom.map_det]
    have hdet_eq : MvPolynomial.map qK₀ u₀ * P₀.jacobiMatrix.det - 1 =
        ∑ j : σ, MvPolynomial.map qK₀ (q₀ j) * relB₀ j := by
      have h := hmap_errJac_zero
      simp only [errJac, map_sub, map_mul, map_one, map_sum, hdet₀] at h
      exact sub_eq_zero.mp h
    have hmem : MvPolynomial.map qK₀ u₀ * P₀.jacobiMatrix.det - 1 ∈ J₀ := by
      rw [hdet_eq]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hmul : Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ u₀) *
        Ideal.Quotient.mk J₀ P₀.jacobiMatrix.det = 1 := by
      rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J₀), ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    change IsUnit (Ideal.Quotient.mk J₀ P₀.jacobiMatrix.det)
    exact ⟨⟨Ideal.Quotient.mk J₀ P₀.jacobiMatrix.det,
      Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ u₀), by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩
  let S₀ : Algebra.SubmersivePresentation B₀ C₀ ι σ :=
    { P₀ with jacobian_isUnit := hP₀_unit }
  have hC₀_std : Algebra.IsStandardSmooth B₀ C₀ := ⟨ι, σ, inferInstance, inferInstance, ⟨S₀⟩⟩
  -- Build `g₀ : (MvPolynomial (Fin nP) A ⧸ (hP)) →ₐ[A] C₀`.
  let g₀Poly : MvPolynomial (Fin nP) A →ₐ[A] C₀ :=
    MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ (pLift₀ i))
  have hg₀_ker : Ideal.span (Set.range hP) ≤ RingHom.ker g₀Poly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : g₀Poly (hP l) = Ideal.Quotient.mk J₀
        (MvPolynomial.aeval (fun i ↦ MvPolynomial.map qK₀ (pLift₀ i))
          (MvPolynomial.map (algebraMap A B₀) (hP l))) := by
      change MvPolynomial.aeval (R := A)
        (fun i ↦ Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ (pLift₀ i))) (hP l) = _
      have ha1 := MvPolynomial.aeval_map_algebraMap B₀
        (fun i ↦ Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ (pLift₀ i))) (hP l)
      rw [← ha1]
      have ha2 : MvPolynomial.aeval (R := B₀)
          (fun i ↦ Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ (pLift₀ i))) =
          (Ideal.Quotient.mkₐ B₀ J₀).comp
            (MvPolynomial.aeval (fun i ↦ MvPolynomial.map qK₀ (pLift₀ i))) := by
        ext i; simp
      rw [ha2]; rfl
    rw [h1]
    have h2 : MvPolynomial.aeval (fun i ↦ MvPolynomial.map qK₀ (pLift₀ i))
        (MvPolynomial.map (algebraMap A B₀) (hP l)) =
        ∑ j : σ, MvPolynomial.map qK₀ (cRel₀ l j) * relB₀ j := by
      have h := hmap_errRel_zero l
      simp only [errRel, map_sub, map_sum, map_mul, MvPolynomial.map_aeval_eq_aeval_map_map,
        MvPolynomial.map_map] at h
      have hring : qK₀.comp (algebraMap A (MvPolynomial (Fin N) A)) = algebraMap A B₀ := rfl
      rw [hring] at h
      exact sub_eq_zero.mp h
    rw [h2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  let g₀ : (MvPolynomial (Fin nP) A ⧸ Ideal.span (Set.range hP)) →ₐ[A] C₀ :=
    Ideal.Quotient.liftₐ _ g₀Poly fun p hp ↦ hg₀_ker hp
  -- Build `ψ₀ : C₀ →ₐ[A] C` extending `φB₀` and sending `X i ↦ S.val i`.
  let ψ₀Poly : MvPolynomial ι B₀ →ₐ[A] C :=
    { MvPolynomial.eval₂Hom ((algebraMap B C).comp φB₀.toRingHom) S.val with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ ((algebraMap B C).comp φB₀.toRingHom) S.val
          (MvPolynomial.C (algebraMap A B₀ a)) = algebraMap A C a
        rw [MvPolynomial.eval₂_C]
        simp [AlgHom.commutes, IsScalarTower.algebraMap_apply A B C] }
  have hψ₀_map (p : MvPolynomial ι (MvPolynomial (Fin N) A)) :
      ψ₀Poly (MvPolynomial.map qK₀ p) =
        MvPolynomial.aeval S.val (MvPolynomial.map ev.toRingHom p) := by
    induction p using MvPolynomial.induction_on with
    | C f =>
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
      change MvPolynomial.eval₂ ((algebraMap B C).comp φB₀.toRingHom) S.val
        (MvPolynomial.C (qK₀ f)) = algebraMap B C (ev f)
      rw [MvPolynomial.eval₂_C]
      rfl
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
      congr 1
      exact MvPolynomial.eval₂_X _ _ _
  have hψ₀_ker : J₀ ≤ RingHom.ker ψ₀Poly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change ψ₀Poly (MvPolynomial.map qK₀ (rel₀ j)) = 0
    rw [hψ₀_map, hmap_rel₀]
    exact S.aeval_val_relation j
  let ψ₀ : C₀ →ₐ[A] C := Ideal.Quotient.liftₐ J₀ ψ₀Poly fun p hp ↦ hψ₀_ker hp
  refine ⟨B₀, inferInstance, inferInstance, hB₀_fp, φB₀, C₀, inferInstance, inferInstance,
    inferInstance, inferInstance, hC₀_std, g₀, ψ₀, ?_, ?_⟩
  · intro b₀
    change MvPolynomial.eval₂ ((algebraMap B C).comp φB₀.toRingHom) S.val (MvPolynomial.C b₀) = _
    rw [MvPolynomial.eval₂_C]
    rfl
  · apply Ideal.Quotient.algHom_ext
    ext i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hg₀i : g₀ (Ideal.Quotient.mk _ (X i)) =
        Ideal.Quotient.mk J₀ (MvPolynomial.map qK₀ (pLift₀ i)) := by
      change g₀Poly (X i) = _
      simp [g₀Poly]
    rw [hg₀i]
    change k₁ (ψ₀Poly (MvPolynomial.map qK₀ (pLift₀ i))) = fP (Ideal.Quotient.mk _ (X i))
    rw [hψ₀_map, hmap_pLift₀, hpLift, hcomp i]

/-- **Transitivity of smooth factorization** (Stacks Tag 07M8/07GC): if `A → B` and `B → R` both
admit smooth factorizations, then so does `A → R`. -/
theorem HasSmoothFactorization.trans {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra B R] [Algebra A R] [IsScalarTower A B R]
    (hAB : HasSmoothFactorization A B) (hBR : HasSmoothFactorization B R) :
    HasSmoothFactorization A R := by
  classical
  intro P _ _ _ f
  obtain ⟨nP, mP, hP, ⟨eP⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := P)
  let Ppres := MvPolynomial (Fin nP) A ⧸ Ideal.span (Set.range hP)
  let fP : Ppres →ₐ[A] R := f.comp eP.toAlgHom
  let PB := MvPolynomial (Fin nP) B ⧸
    Ideal.span (Set.range (MvPolynomial.map (algebraMap A B) ∘ hP))
  have hPB_fp : Algebra.FinitePresentation B PB :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  let fPBPoly : MvPolynomial (Fin nP) B →ₐ[B] R :=
    MvPolynomial.aeval fun i ↦ fP (Ideal.Quotient.mk _ (X i))
  have hfPB_ker : Ideal.span (Set.range (MvPolynomial.map (algebraMap A B) ∘ hP)) ≤
      RingHom.ker fPBPoly.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Function.comp_apply]
    change MvPolynomial.aeval (R := B) (fun i ↦ fP (Ideal.Quotient.mk _ (X i)))
      (MvPolynomial.map (algebraMap A B) (hP l)) = 0
    rw [MvPolynomial.aeval_map_algebraMap]
    have h1 : MvPolynomial.aeval (R := A) (fun i ↦ fP (Ideal.Quotient.mk _ (X i))) =
        fP.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range hP))) := by
      ext i
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    rw [h1]
    change fP (Ideal.Quotient.mk (Ideal.span (Set.range hP)) (hP l)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range.mpr ⟨l, rfl⟩)),
      map_zero]
  let fPB : PB →ₐ[B] R := Ideal.Quotient.liftₐ _ fPBPoly fun p hp ↦ hfPB_ker hp
  obtain ⟨C₁, _, _, g₁', k₁', hC₁_sm, hkg₁'⟩ := hBR PB fPB
  obtain ⟨C, _, _, gC, k₁, hC_std, hk₁gC⟩ := exists_isStandardSmooth_factorization k₁'
  let g₁ : PB →ₐ[B] C := gC.comp g₁'
  have hcomp (i : Fin nP) : k₁ (g₁ (Ideal.Quotient.mk _ (X i))) =
      fP (Ideal.Quotient.mk _ (X i)) := by
    have h := AlgHom.congr_fun (by rw [← AlgHom.comp_assoc, hk₁gC, hkg₁'] : k₁.comp g₁ = fPB)
      (Ideal.Quotient.mk _ (X i))
    change k₁ (g₁ (Ideal.Quotient.mk _ (X i))) = fPBPoly (X i) at h
    simpa [fPBPoly] using h
  let : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B₀, _, _, _, φB₀, C₀, _, _, _, _, _, g₀, ψ₀, hψ₀B₀, hcomp₀⟩ :=
    exists_submersive_descent hP fP g₁ k₁ hcomp
  obtain ⟨D, _, _, gD, kD, hD_sm, hkgD⟩ := hAB B₀ φB₀
  -- Base-change `C₀` along `gD : B₀ →ₐ[A] D`: `E := D ⊗[B₀] C₀` is smooth over `D`, hence over `A`.
  let : Algebra B₀ D := gD.toRingHom.toAlgebra
  have : IsScalarTower A B₀ D := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A D a = gD (algebraMap A B₀ a)
    exact (AlgHom.commutes gD a).symm
  let E := D ⊗[B₀] C₀
  have : Algebra.IsStandardSmooth D E := Algebra.IsStandardSmooth.baseChange D
  have : Algebra.Smooth D E := inferInstance
  have hE_sm : Algebra.Smooth A E := Algebra.Smooth.comp A D E
  let : Algebra B₀ R := ((algebraMap B R).comp φB₀.toRingHom).toAlgebra
  have : IsScalarTower A B₀ R := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap A R a = algebraMap B R (φB₀ (algebraMap A B₀ a))
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A B R]
  let kDR : D →ₐ[B₀] R :=
    { ((IsScalarTower.toAlgHom A B R).comp kD).toRingHom with
      commutes' := fun b₀ ↦ by
        change algebraMap B R (kD (gD b₀)) = algebraMap B R (φB₀ b₀)
        rw [show kD (gD b₀) = φB₀ b₀ from AlgHom.congr_fun hkgD b₀] }
  let ψR : C₀ →ₐ[B₀] R :=
    { ((k₁.restrictScalars A).comp ψ₀).toRingHom with
      commutes' := fun b₀ ↦ by
        change k₁ (ψ₀ (algebraMap B₀ C₀ b₀)) = algebraMap B R (φB₀ b₀)
        rw [hψ₀B₀, AlgHom.commutes] }
  let kE : E →ₐ[A] R :=
    (Algebra.TensorProduct.lift kDR ψR fun _ _ ↦ Commute.all _ _).restrictScalars A
  let gE : P →ₐ[A] E :=
    (((Algebra.TensorProduct.includeRight (R := B₀) (A := D) (B := C₀)).restrictScalars A).comp
      g₀).comp eP.symm.toAlgHom
  refine ⟨E, inferInstance, inferInstance, gE, kE, hE_sm, ?_⟩
  ext x
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (eP.symm x)
  have hx : x = eP (Ideal.Quotient.mk _ p) := by rw [hp, AlgEquiv.apply_symm_apply]
  rw [hx]
  change kE (1 ⊗ₜ[B₀] g₀ (eP.symm (eP (Ideal.Quotient.mk _ p)))) = f (eP (Ideal.Quotient.mk _ p))
  rw [AlgEquiv.symm_apply_apply]
  change kDR 1 * ψR (g₀ (Ideal.Quotient.mk _ p)) = fP (Ideal.Quotient.mk _ p)
  rw [map_one, one_mul]
  exact AlgHom.congr_fun hcomp₀ (Ideal.Quotient.mk _ p)

end DirectedAndTrans

/-! ### 2. Unit-Ideal Smoothing (Stacks Tag 07C5) -/

section UnitIdealSmoothing

/-- Localization away from a generator `det(∂f_i/∂X_{col j}) * c` of `elkikJacobianIdeal f`
is smooth over `A`. -/
private lemma smooth_localizationAway_of_elkik_gen {A : Type u} [CommRing A] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) A) (s : Finset (Fin m)) (col : s → Fin n)
    (c : MvPolynomial (Fin n) A)
    (hc : c ∈ (Ideal.span (f '' (s : Set (Fin m)))).colon (Ideal.span (Set.range f))) :
    let Δ := Matrix.det (Matrix.of fun i j : s ↦ MvPolynomial.pderiv (col j) (f i))
    Algebra.Smooth A
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))) := by
  classical
  intro Δ
  let B := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)
  by_cases hcol : Function.Injective col
  · -- `B₀ := A[X₁,…,Xₙ] ⧸ (f_i : i ∈ s)` is smooth after inverting `Δ`, hence after `Δ*c`.
    let fs : s → MvPolynomial (Fin n) A := fun i ↦ f i.val
    let I₀ : Ideal (MvPolynomial (Fin n) A) := Ideal.span (Set.range fs)
    have hI₀_eq : I₀ = Ideal.span (f '' (s : Set (Fin m))) := by
      have hset : Set.range fs = f '' (s : Set (Fin m)) := by
        ext x
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.property, hi⟩, fun ⟨i, his, hi⟩ ↦ ⟨⟨i, his⟩, hi⟩⟩
      exact congrArg Ideal.span hset
    let B₀ := MvPolynomial (Fin n) A ⧸ I₀
    let P := Algebra.PreSubmersivePresentation.naive (v := fs) col hcol
    have hP_jac : P.jacobian = Ideal.Quotient.mk I₀ Δ := by
      rw [P.jacobian_eq_jacobiMatrix_det]
      change Ideal.Quotient.mk I₀ P.jacobiMatrix.det = Ideal.Quotient.mk I₀ Δ
      congr 1
      rw [← Matrix.det_transpose]
      congr 1
      ext i j
      simp [P, fs]
    let LΔ := Localization.Away (Ideal.Quotient.mk I₀ Δ)
    have hLΔ_away : IsLocalization.Away P.jacobian LΔ := by
      rw [hP_jac]; infer_instance
    have hLΔ_std : Algebra.IsStandardSmoothOfRelativeDimension P.dimension A LΔ :=
      P.isStandardSmoothOfRelativeDimension_localizationAway LΔ
    have : Algebra.IsStandardSmooth A LΔ := hLΔ_std.isStandardSmooth
    have : Algebra.Smooth A LΔ := inferInstance
    let L₀ := Localization.Away (Ideal.Quotient.mk I₀ (Δ * c))
    have hL₀_sm : Algebra.Smooth A L₀ := by
      let cLΔ : LΔ := algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ c)
      let LΔc := Localization.Away cLΔ
      have : Algebra.Smooth LΔ LΔc :=
        ⟨Algebra.FormallySmooth.of_isLocalization (.powers cLΔ),
          IsLocalization.Away.finitePresentation cLΔ⟩
      have : Algebra.Smooth A LΔc := Algebra.Smooth.comp A LΔ LΔc
      have hunit1 : IsUnit (algebraMap B₀ LΔc (Ideal.Quotient.mk I₀ (Δ * c))) := by
        rw [map_mul, map_mul, IsScalarTower.algebraMap_apply B₀ LΔ LΔc,
          IsScalarTower.algebraMap_apply B₀ LΔ LΔc]
        exact ((IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I₀ Δ)).map _).mul
          (IsLocalization.Away.algebraMap_isUnit cLΔ)
      have hunit2 : IsUnit (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ Δ)) := by
        have hu := IsLocalization.Away.algebraMap_isUnit (S := L₀) (Ideal.Quotient.mk I₀ (Δ * c))
        have hmul : algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) =
            algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ Δ) *
              algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ c) := by
          rw [← map_mul, ← map_mul]
        rw [hmul] at hu
        exact isUnit_of_mul_isUnit_left hu
      let φ₁ : L₀ →ₐ[A] LΔc :=
        (IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I₀ (Δ * c))
          (f := Algebra.ofId B₀ LΔc) hunit1).restrictScalars A
      let ψ₁ : LΔ →ₐ[B₀] L₀ :=
        IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I₀ Δ) (f := Algebra.ofId B₀ L₀) hunit2
      have hunit3 : IsUnit (ψ₁ cLΔ) := by
        have hψ₁ : ψ₁ cLΔ = algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ c) := by
          change IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I₀ Δ)
            (f := Algebra.ofId B₀ L₀) hunit2 (algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ c)) = _
          simp
        rw [hψ₁]
        have hu := IsLocalization.Away.algebraMap_isUnit (S := L₀) (Ideal.Quotient.mk I₀ (Δ * c))
        have hmul : algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) =
            algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ Δ) *
              algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ c) := by
          rw [← map_mul, ← map_mul]
        rw [hmul] at hu
        exact isUnit_of_mul_isUnit_right hu
      let ψ₂ : LΔc →ₐ[A] L₀ :=
        (IsLocalization.Away.liftAlgHom cLΔ (f := ψ₁) hunit3).restrictScalars A
      have hinv12 : φ₁.comp ψ₂ = AlgHom.id A LΔc := by
        apply AlgHom.ext
        intro x
        obtain ⟨k, y, hy⟩ := IsLocalization.Away.surj (S := LΔc) cLΔ x
        have hmul : φ₁ (ψ₂ (x * algebraMap LΔ LΔc cLΔ ^ k)) =
            x * algebraMap LΔ LΔc cLΔ ^ k := by
          rw [hy]
          obtain ⟨l, b, hb⟩ :=
            IsLocalization.Away.surj (S := LΔ) (Ideal.Quotient.mk I₀ Δ) y
          have hbase12 (z : B₀) :
              φ₁ (ψ₂ (algebraMap LΔ LΔc (algebraMap B₀ LΔ z))) =
                algebraMap LΔ LΔc (algebraMap B₀ LΔ z) := by
            have h1 : ψ₂ (algebraMap LΔ LΔc (algebraMap B₀ LΔ z)) = ψ₁ (algebraMap B₀ LΔ z) :=
              IsLocalization.lift_eq _ _
            have h2 : ψ₁ (algebraMap B₀ LΔ z) = algebraMap B₀ L₀ z :=
              IsLocalization.lift_eq _ _
            have h3 : φ₁ (algebraMap B₀ L₀ z) = algebraMap B₀ LΔc z :=
              IsLocalization.lift_eq _ _
            rw [h1, h2, h3, IsScalarTower.algebraMap_apply B₀ LΔ LΔc]
          have hmul2 : φ₁ (ψ₂ (algebraMap LΔ LΔc (y * algebraMap B₀ LΔ
              (Ideal.Quotient.mk I₀ Δ) ^ l))) =
              algebraMap LΔ LΔc (y * algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ Δ) ^ l) := by
            rw [hb]; exact hbase12 b
          have hΔ : φ₁ (ψ₂ (algebraMap LΔ LΔc (algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ Δ)))) =
              algebraMap LΔ LΔc (algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ Δ)) :=
            hbase12 (Ideal.Quotient.mk I₀ Δ)
          have hmul2' : φ₁ (ψ₂ (algebraMap LΔ LΔc y)) *
              (algebraMap LΔ LΔc (algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ Δ))) ^ l =
              algebraMap LΔ LΔc y *
              (algebraMap LΔ LΔc (algebraMap B₀ LΔ (Ideal.Quotient.mk I₀ Δ))) ^ l := by
            rw [map_mul (algebraMap LΔ LΔc), map_pow (algebraMap LΔ LΔc),
              map_mul ψ₂, map_pow ψ₂, map_mul φ₁, map_pow φ₁, hΔ] at hmul2
            exact hmul2
          exact (((IsLocalization.Away.algebraMap_isUnit (S := LΔ)
            (Ideal.Quotient.mk I₀ Δ)).map (algebraMap LΔ LΔc)).pow l).mul_left_inj.mp hmul2'
        have hcL : φ₁ (ψ₂ (algebraMap LΔ LΔc cLΔ)) = algebraMap LΔ LΔc cLΔ := by
          have h1 : ψ₂ (algebraMap LΔ LΔc cLΔ) = ψ₁ cLΔ := IsLocalization.lift_eq _ _
          have h2 : ψ₁ cLΔ = algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ c) :=
            IsLocalization.lift_eq _ _
          have h3 : φ₁ (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ c)) =
              algebraMap B₀ LΔc (Ideal.Quotient.mk I₀ c) :=
            IsLocalization.lift_eq _ _
          rw [h1, h2, h3, IsScalarTower.algebraMap_apply B₀ LΔ LΔc]
        have hmul' : φ₁ (ψ₂ x) * (algebraMap LΔ LΔc cLΔ) ^ k =
            x * (algebraMap LΔ LΔc cLΔ) ^ k := by
          rw [map_mul ψ₂, map_pow ψ₂, map_mul φ₁, map_pow φ₁, hcL] at hmul
          exact hmul
        exact ((IsLocalization.Away.algebraMap_isUnit (S := LΔc) cLΔ).pow k).mul_left_inj.mp hmul'
      have hinv21 : ψ₂.comp φ₁ = AlgHom.id A L₀ := by
        apply AlgHom.ext
        intro x
        obtain ⟨l, b, hb⟩ :=
          IsLocalization.Away.surj (S := L₀) (Ideal.Quotient.mk I₀ (Δ * c)) x
        have hbase (z : B₀) : ψ₂ (φ₁ (algebraMap B₀ L₀ z)) = algebraMap B₀ L₀ z := by
          have h1 : φ₁ (algebraMap B₀ L₀ z) = algebraMap B₀ LΔc z := IsLocalization.lift_eq _ _
          have h2 : ψ₂ (algebraMap LΔ LΔc (algebraMap B₀ LΔ z)) = ψ₁ (algebraMap B₀ LΔ z) :=
            IsLocalization.lift_eq _ _
          have h3 : ψ₁ (algebraMap B₀ LΔ z) = algebraMap B₀ L₀ z := IsLocalization.lift_eq _ _
          rw [h1, IsScalarTower.algebraMap_apply B₀ LΔ LΔc, h2, h3]
        have hmul : ψ₂ (φ₁ (x * algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) ^ l)) =
            x * algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) ^ l := by
          rw [hb]
          exact hbase b
        have hgen : ψ₂ (φ₁ (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)))) =
            algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) :=
          hbase (Ideal.Quotient.mk I₀ (Δ * c))
        have hmul' : ψ₂ (φ₁ x) * (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c))) ^ l =
            x * (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c))) ^ l := by
          rw [map_mul φ₁, map_pow φ₁, map_mul ψ₂, map_pow ψ₂, hgen] at hmul
          exact hmul
        exact ((IsLocalization.Away.algebraMap_isUnit (S := L₀)
          (Ideal.Quotient.mk I₀ (Δ * c))).pow l).mul_left_inj.mp hmul'
      exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom ψ₂ φ₁ hinv21 hinv12)
    -- Now show `L₀ ≃ₐ[A] Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))`.
    let qI : B₀ →ₐ[A] B := Ideal.Quotient.factorₐ A (by
      rw [hI₀_eq]; exact Ideal.span_mono (Set.image_subset_range f s))
    let L := Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))
    let fwd : L₀ →ₐ[A] L :=
      (IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I₀ (Δ * c))
        (f := (IsScalarTower.toAlgHom A B L).comp qI)
        (IsLocalization.Away.algebraMap_isUnit (S := L)
          (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c)))).restrictScalars A
    -- `I_f` vanishes in `L₀` because `c * f k ∈ I₀` and `mk c` is a unit in `L₀`!
    have hkerB : Ideal.span (Set.range f) ≤
        RingHom.ker ((algebraMap B₀ L₀).comp (Ideal.Quotient.mk I₀)) := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply]
      have hcf : c * f k ∈ I₀ := by
        rw [hI₀_eq]
        have h := (Submodule.mem_colon.mp hc) (f k) (Ideal.subset_span ⟨k, rfl⟩)
        simpa [smul_eq_mul, mul_comm] using h
      have hzero : algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) *
          algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (f k)) = 0 := by
        rw [← map_mul, ← map_mul, mul_assoc, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_left I₀ Δ hcf), map_zero]
      exact (IsLocalization.Away.algebraMap_isUnit (S := L₀)
        (Ideal.Quotient.mk I₀ (Δ * c))).mul_right_eq_zero.mp hzero
    let bwdB : B →ₐ[A] L₀ :=
      Ideal.Quotient.liftₐ (Ideal.span (Set.range f))
        ((IsScalarTower.toAlgHom A B₀ L₀).comp (Ideal.Quotient.mkₐ A I₀))
        fun p hp ↦ hkerB hp
    let bwd : L →ₐ[A] L₀ :=
      (IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))
        (f := bwdB)
        (IsLocalization.Away.algebraMap_isUnit (S := L₀)
          (Ideal.Quotient.mk I₀ (Δ * c)))).restrictScalars A
    have hfb : fwd.comp bwd = AlgHom.id A L := by
      apply AlgHom.ext
      intro x
      obtain ⟨l, b, hb⟩ := IsLocalization.Away.surj (S := L)
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c)) x
      have hbase (z : B) : fwd (bwd (algebraMap B L z)) = algebraMap B L z := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        have h1 : bwd (algebraMap B L (Ideal.Quotient.mk _ p)) =
            algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ p) :=
          IsLocalization.lift_eq _ _
        have h2 : fwd (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ p)) =
            algebraMap B L (Ideal.Quotient.mk _ p) :=
          IsLocalization.lift_eq _ _
        rw [h1, h2]
      have hmul : fwd (bwd (x * algebraMap B L
          (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c)) ^ l)) =
          x * algebraMap B L (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c)) ^ l := by
        rw [hb]; exact hbase b
      have hgen : fwd (bwd (algebraMap B L
          (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c)))) =
          algebraMap B L (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c)) :=
        hbase _
      have hmul' : fwd (bwd x) *
          (algebraMap B L (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))) ^ l =
          x * (algebraMap B L (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))) ^ l := by
        rw [map_mul bwd, map_pow bwd, map_mul fwd, map_pow fwd, hgen] at hmul
        exact hmul
      exact ((IsLocalization.Away.algebraMap_isUnit (S := L)
        (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))).pow l).mul_left_inj.mp hmul'
    have hbf : bwd.comp fwd = AlgHom.id A L₀ := by
      apply AlgHom.ext
      intro x
      obtain ⟨l, b, hb⟩ :=
        IsLocalization.Away.surj (S := L₀) (Ideal.Quotient.mk I₀ (Δ * c)) x
      have hbase (z : B₀) : bwd (fwd (algebraMap B₀ L₀ z)) = algebraMap B₀ L₀ z := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        have h1 : fwd (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ p)) =
            algebraMap B L (Ideal.Quotient.mk _ p) :=
          IsLocalization.lift_eq _ _
        have h2 : bwd (algebraMap B L (Ideal.Quotient.mk _ p)) =
            algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ p) :=
          IsLocalization.lift_eq _ _
        rw [h1, h2]
      have hmul : bwd (fwd (x * algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) ^ l)) =
          x * algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) ^ l := by
        rw [hb]; exact hbase b
      have hgen : bwd (fwd (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)))) =
          algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c)) :=
        hbase _
      have hmul' : bwd (fwd x) * (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c))) ^ l =
          x * (algebraMap B₀ L₀ (Ideal.Quotient.mk I₀ (Δ * c))) ^ l := by
        rw [map_mul fwd, map_pow fwd, map_mul bwd, map_pow bwd, hgen] at hmul
        exact hmul
      exact ((IsLocalization.Away.algebraMap_isUnit (S := L₀)
        (Ideal.Quotient.mk I₀ (Δ * c))).pow l).mul_left_inj.mp hmul'
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom fwd bwd hfb hbf)
  · -- If `col` is not injective, two columns of the matrix coincide, so `Δ = 0`, and
    -- `Localization.Away 0` is subsingleton, hence automatically standard smooth over `A`.
    have hΔ0 : Δ = 0 := by
      simp only [Function.Injective, not_forall] at hcol
      obtain ⟨j₁, j₂, hcol_eq, hne⟩ := hcol
      exact Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hcol_eq]
    have hsub : Subsingleton (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f))
        (Δ * c))) := by
      rw [hΔ0, zero_mul, map_zero]
      exact IsLocalization.subsingleton (Submonoid.mem_powers (0 : B))
    have : Algebra.IsStandardSmooth A
        (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) (Δ * c))) := inferInstance
    infer_instance

private theorem smooth_localizationAway_of_linearRel {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] {k : ℕ} (b : Fin k → B) (r : Fin k)
    (hsm : Algebra.Smooth A (Localization.Away (b r))) :
    let rel : MvPolynomial (Fin k) B := ∑ j : Fin k, MvPolynomial.C (b j) * X j - 1
    let C := MvPolynomial (Fin k) B ⧸ Ideal.span {rel}
    Algebra.Smooth A (Localization.Away (algebraMap B C (b r))) := by
  classical
  intro rel C
  let I : Ideal (MvPolynomial (Fin k) B) := Ideal.span {rel}
  let g : B →ₐ[A] C := IsScalarTower.toAlgHom A B C
  let Br := Localization.Away (b r)
  let Poly := MvPolynomial {j : Fin k // j ≠ r} Br
  have : Algebra.Smooth Br Poly := inferInstance
  have : Algebra.Smooth A Poly := Algebra.Smooth.comp A Br Poly
  let Cr := Localization.Away (g (b r))
  have hbr_inv : IsUnit (algebraMap B Br (b r)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Br) (b r)
  let uBr : Brˣ := hbr_inv.unit
  have huBr : (uBr : Br) = algebraMap B Br (b r) := hbr_inv.unit_spec
  let xVal : Fin k → Poly := fun j ↦
    if hj : j = r then
      MvPolynomial.C (↑uBr⁻¹ : Br) *
        (1 - ∑ l : {j : Fin k // j ≠ r}, MvPolynomial.C (algebraMap B Br (b l.val)) * X l)
    else MvPolynomial.X ⟨j, hj⟩
  let fwdPoly : MvPolynomial (Fin k) B →ₐ[B] Poly := MvPolynomial.aeval xVal
  have hfwd_ker : I ≤ RingHom.ker fwdPoly.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change MvPolynomial.aeval xVal (∑ j : Fin k, MvPolynomial.C (b j) * X j - 1) = 0
    simp only [map_sub, map_sum, map_mul, map_one, aeval_C, aeval_X]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrTerm : algebraMap B Poly (b r) * xVal r =
        1 - ∑ l : {j : Fin k // j ≠ r}, MvPolynomial.C (algebraMap B Br (b l.val)) * X l := by
      simp only [xVal, dite_true, ← mul_assoc]
      have h1 : algebraMap B Poly (b r) * MvPolynomial.C (↑uBr⁻¹ : Br) = 1 := by
        change MvPolynomial.C (algebraMap B Br (b r)) * MvPolynomial.C (↑uBr⁻¹ : Br) = 1
        rw [← map_mul, ← huBr, Units.mul_inv, map_one]
      rw [h1, one_mul]
    have hrest : ∑ j ∈ Finset.univ.erase r, algebraMap B Poly (b j) * xVal j =
        ∑ l : {j : Fin k // j ≠ r}, MvPolynomial.C (algebraMap B Br (b l.val)) * X l := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase r)]
      refine Finset.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp) (by simp) fun l _ ↦ ?_
      have hne : (l : Fin k) ≠ r := Finset.ne_of_mem_erase l.property
      simp only [Equiv.subtypeEquivRight_apply_coe, xVal, hne, dite_false]
      rfl
    rw [hrTerm, hrest, sub_add_cancel, sub_self]
  let fwdC : C →ₐ[B] Poly := Ideal.Quotient.liftₐ I fwdPoly fun p hp ↦ hfwd_ker hp
  have hfwd_unit : IsUnit (fwdC (g (b r))) := by
    have hval : fwdC (g (b r)) = MvPolynomial.C (algebraMap B Br (b r)) := by
      change fwdPoly (MvPolynomial.C (b r)) = _
      simp [fwdPoly]; rfl
    rw [hval]
    exact hbr_inv.map MvPolynomial.C
  let fwd : Cr →ₐ[A] Poly :=
    (IsLocalization.Away.liftAlgHom (g (b r)) (f := fwdC.restrictScalars A)
      hfwd_unit).restrictScalars A
  have hcr_unit : IsUnit (algebraMap C Cr (g (b r))) :=
    IsLocalization.Away.algebraMap_isUnit (S := Cr) (g (b r))
  let bwdBr : Br →ₐ[A] Cr :=
    (IsLocalization.Away.liftAlgHom (b r) (f := (IsScalarTower.toAlgHom A C Cr).comp g)
      hcr_unit).restrictScalars A
  let bwd : Poly →ₐ[A] Cr :=
    { MvPolynomial.eval₂Hom bwdBr.toRingHom
        (fun l : {j : Fin k // j ≠ r} ↦ algebraMap C Cr (Ideal.Quotient.mk I (X l.val))) with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ bwdBr.toRingHom _ (MvPolynomial.C (algebraMap A Br a)) = _
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes bwdBr a }
  have hfwd_mk (q : MvPolynomial (Fin k) B) :
      fwd (algebraMap C Cr (Ideal.Quotient.mk I q)) = fwdPoly q :=
    IsLocalization.lift_eq _ _
  have hbwd_C (y : Br) : bwd (MvPolynomial.C y) = bwdBr y := by
    change MvPolynomial.eval₂ bwdBr.toRingHom _ (MvPolynomial.C y) = _
    rw [MvPolynomial.eval₂_C]; rfl
  have hbwd_Br (y : B) : bwdBr (algebraMap B Br y) = algebraMap C Cr (g y) :=
    IsLocalization.lift_eq _ _
  have hbwd_X (l : {j : Fin k // j ≠ r}) :
      bwd (X l) = algebraMap C Cr (Ideal.Quotient.mk I (X l.val)) := by
    change MvPolynomial.eval₂ bwdBr.toRingHom _ (X l) = _
    rw [MvPolynomial.eval₂_X]
  have hbf : bwd.comp fwd = AlgHom.id A Cr := by
    apply AlgHom.ext
    intro x
    obtain ⟨l, c, hc⟩ := IsLocalization.Away.surj (S := Cr) (g (b r)) x
    have hcb (q : MvPolynomial (Fin k) B) :
        bwd (fwd (algebraMap C Cr (Ideal.Quotient.mk I q))) =
          algebraMap C Cr (Ideal.Quotient.mk I q) := by
      induction q using MvPolynomial.induction_on with
      | C y =>
        rw [hfwd_mk]
        have h1 : fwdPoly (MvPolynomial.C y) = MvPolynomial.C (algebraMap B Br y) := by
          simp [fwdPoly]; rfl
        rw [h1, hbwd_C, hbwd_Br]; rfl
      | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X q j hq =>
        rw [map_mul, map_mul, map_mul, map_mul, hq]
        congr 1
        by_cases hj : j = r
        · subst j
          apply hcr_unit.mul_right_inj.mp
          have hrel0 : Ideal.Quotient.mk I rel = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          have hrCr : algebraMap C Cr (g (b r)) *
              algebraMap C Cr (Ideal.Quotient.mk I (X r)) =
              1 - ∑ l : {j : Fin k // j ≠ r},
                algebraMap C Cr (g (b l.val)) *
                  algebraMap C Cr (Ideal.Quotient.mk I (X l.val)) := by
            have h0 := congrArg (algebraMap C Cr) hrel0
            simp only [rel, map_sub, map_sum, map_mul, map_one, map_zero] at h0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at h0
            have hsum_eq : ∑ l ∈ Finset.univ.erase r,
                algebraMap C Cr (Ideal.Quotient.mk I (MvPolynomial.C (b l))) *
                  algebraMap C Cr (Ideal.Quotient.mk I (X l)) =
                ∑ l : {j : Fin k // j ≠ r},
                  algebraMap C Cr (g (b l.val)) *
                    algebraMap C Cr (Ideal.Quotient.mk I (X l.val)) := by
              rw [← Finset.sum_coe_sort (Finset.univ.erase r)]
              refine Finset.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp)
                (by simp) fun l _ ↦ rfl
            rw [hsum_eq] at h0
            exact eq_sub_of_add_eq (sub_eq_zero.mp h0)
          rw [hrCr, hfwd_mk]
          have hfwdX : fwdPoly (X r) = MvPolynomial.C (↑uBr⁻¹ : Br) *
              (1 - ∑ l : {j : Fin k // j ≠ r},
                MvPolynomial.C (algebraMap B Br (b l.val)) * X l) := by
            simp [fwdPoly, xVal]
          rw [hfwdX, map_mul, ← mul_assoc]
          have hinv : algebraMap C Cr (g (b r)) * bwd (MvPolynomial.C (↑uBr⁻¹ : Br)) = 1 := by
            rw [hbwd_C, ← hbwd_Br, ← map_mul, ← huBr, Units.mul_inv, map_one]
          rw [hinv, one_mul, map_sub, map_one, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [map_mul, hbwd_C, hbwd_Br, hbwd_X]
        · rw [hfwd_mk]
          have hfwdX : fwdPoly (X j) = X ⟨j, hj⟩ := by simp [fwdPoly, xVal, hj]
          rw [hfwdX, hbwd_X]
    have hmul : bwd (fwd (x * algebraMap C Cr (g (b r)) ^ l)) =
        x * algebraMap C Cr (g (b r)) ^ l := by
      rw [hc]
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact hcb p
    have hgen : bwd (fwd (algebraMap C Cr (g (b r)))) = algebraMap C Cr (g (b r)) :=
      hcb (MvPolynomial.C (b r))
    have hmul' : bwd (fwd x) * (algebraMap C Cr (g (b r))) ^ l =
        x * (algebraMap C Cr (g (b r))) ^ l := by
      rw [map_mul, map_pow, map_mul, map_pow, hgen] at hmul
      exact hmul
    exact (hcr_unit.pow l).mul_left_inj.mp hmul'
  have hfb : fwd.comp bwd = AlgHom.id A Poly := by
    apply AlgHom.ext
    intro x
    induction x using MvPolynomial.induction_on with
    | C y =>
      obtain ⟨l, z, hz⟩ := IsLocalization.Away.surj (S := Br) (b r) y
      have hbase (w : B) : fwd (bwd (MvPolynomial.C (algebraMap B Br w))) =
          MvPolynomial.C (algebraMap B Br w) := by
        rw [hbwd_C, hbwd_Br]
        change fwd (algebraMap C Cr (Ideal.Quotient.mk I (MvPolynomial.C w))) = _
        rw [hfwd_mk]; simp [fwdPoly]; rfl
      have hmul : fwd (bwd (MvPolynomial.C (y * algebraMap B Br (b r) ^ l))) =
          MvPolynomial.C (y * algebraMap B Br (b r) ^ l) := by
        rw [hz]; exact hbase z
      have hgen : fwd (bwd (MvPolynomial.C (algebraMap B Br (b r)))) =
          MvPolynomial.C (algebraMap B Br (b r)) :=
        hbase (b r)
      have hmul' : fwd (bwd (MvPolynomial.C y)) *
          (MvPolynomial.C (algebraMap B Br (b r))) ^ l =
          MvPolynomial.C y * (MvPolynomial.C (algebraMap B Br (b r))) ^ l := by
        rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hgen] at hmul
        exact hmul
      exact ((hbr_inv.map MvPolynomial.C).pow l).mul_left_inj.mp hmul'
    | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X p l hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      change fwd (bwd (X l)) = X l
      rw [hbwd_X, hfwd_mk]
      simp [fwdPoly, xVal, l.property]
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofAlgHom bwd fwd hbf hfb)

/-- Given `φ : B →ₐ[A] R` and elements `b₁,…,bₖ ∈ B` whose localizations `B_{bᵣ}` are smooth over
`A` and whose images generate the unit ideal of `R`, `φ` factors through a smooth `A`-algebra. -/
theorem exists_smooth_factorization_of_smooth_span {A B R : Type u} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] (φ : B →ₐ[A] R) {k : ℕ}
    (b : Fin k → B) (u : Fin k → R) (hu : ∑ r : Fin k, u r * φ (b r) = 1)
    (hsm : ∀ r : Fin k, Algebra.Smooth A (Localization.Away (b r))) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (ψ : C →ₐ[A] R),
      Algebra.Smooth A C ∧ ψ.comp g = φ := by
  classical
  let rel : MvPolynomial (Fin k) B := ∑ r : Fin k, MvPolynomial.C (b r) * X r - 1
  let I : Ideal (MvPolynomial (Fin k) B) := Ideal.span {rel}
  let C := MvPolynomial (Fin k) B ⧸ I
  let g : B →ₐ[A] C := IsScalarTower.toAlgHom A B C
  let ψPoly : MvPolynomial (Fin k) B →ₐ[A] R :=
    { MvPolynomial.eval₂Hom φ.toRingHom u with
      commutes' := fun a ↦ by
        change MvPolynomial.eval₂ φ.toRingHom u (MvPolynomial.C (algebraMap A B a)) =
          algebraMap A R a
        rw [MvPolynomial.eval₂_C]
        exact AlgHom.commutes φ a }
  have hψ_ker : I ≤ RingHom.ker ψPoly.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change MvPolynomial.eval₂Hom φ.toRingHom u (∑ r, MvPolynomial.C (b r) * X r - 1) = 0
    simp only [map_sub, map_sum, map_mul, map_one, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have : ∑ r : Fin k, φ (b r) * u r = 1 := by
      simpa [mul_comm] using hu
    rw [this, sub_self]
  let ψ : C →ₐ[A] R := Ideal.Quotient.liftₐ I ψPoly fun p hp ↦ hψ_ker hp
  have hψg : ψ.comp g = φ := by
    ext x
    change MvPolynomial.eval₂ φ.toRingHom u (MvPolynomial.C x) = φ x
    rw [MvPolynomial.eval₂_C]; rfl
  have hspan : Ideal.span (Set.range (fun r : Fin k ↦ g (b r))) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hrel0 : Ideal.Quotient.mk I rel = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hsum1 : ∑ r : Fin k, Ideal.Quotient.mk I (X r) * g (b r) = 1 := by
      rw [← sub_eq_zero]
      have h0 : (∑ r : Fin k, g (b r) * Ideal.Quotient.mk I (X r)) - 1 = 0 := by
        have hrel0' : (∑ r : Fin k, Ideal.Quotient.mk I (MvPolynomial.C (b r)) *
            Ideal.Quotient.mk I (X r)) - 1 = 0 := by
          simpa [rel, map_sub, map_sum, map_mul, map_one] using hrel0
        exact hrel0'
      have hcomm : ∑ r : Fin k, Ideal.Quotient.mk I (X r) * g (b r) =
          ∑ r : Fin k, g (b r) * Ideal.Quotient.mk I (X r) :=
        Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [hcomm]; exact h0
    rw [← hsum1]
    exact Ideal.sum_mem _ fun r _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨r, rfl⟩)
  have hC_sm : Algebra.Smooth A C := by
    rw [← RingHom.smooth_algebraMap]
    refine RingHom.Smooth.ofLocalizationSpanTarget (algebraMap A C)
      (Set.range (fun r : Fin k ↦ g (b r))) hspan ?_
    rintro ⟨_, ⟨r, rfl⟩⟩
    change ((algebraMap C (Localization.Away (g (b r)))).comp (algebraMap A C)).Smooth
    rw [← IsScalarTower.algebraMap_eq A C (Localization.Away (g (b r))), RingHom.smooth_algebraMap]
    exact smooth_localizationAway_of_linearRel b r (hsm r)
  exact ⟨C, inferInstance, inferInstance, g, ψ, hC_sm, hψg⟩

/-- **Unit-Ideal Smoothing (Stacks Tag 07C5)**: if `B = A[X₁,…,Xₙ] ⧸ (f₁,…,fₘ)` maps to `R` via
`φ` and the image of `MvPolynomial.elkikJacobianIdeal f` generates the unit ideal of `R`, then `φ`
factors through a smooth `A`-algebra. -/
theorem exists_smooth_factorization_of_elkik_top {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) A)
    (φ : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) →ₐ[A] R)
    (htop : Ideal.map (φ.toRingHom.comp (Ideal.Quotient.mk (Ideal.span (Set.range f))))
      (MvPolynomial.elkikJacobianIdeal f) = ⊤) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C)
      (g : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)) →ₐ[A] C) (ψ : C →ₐ[A] R),
      Algebra.Smooth A C ∧ ψ.comp g = φ := by
  classical
  let B := MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range f)
  let q : MvPolynomial (Fin n) A →+* B := Ideal.Quotient.mk (Ideal.span (Set.range f))
  -- Define the set `S ⊆ MvPolynomial (Fin n) A` of standard Elkik generators `Δ * c`.
  let S : Set (MvPolynomial (Fin n) A) :=
    { d | ∃ (s : Finset (Fin m)) (col : s → Fin n) (c : MvPolynomial (Fin n) A),
      c ∈ (Ideal.span (f '' (s : Set (Fin m)))).colon (Ideal.span (Set.range f)) ∧
      d = Matrix.det (Matrix.of fun i j : s ↦ MvPolynomial.pderiv (col j) (f i)) * c }
  have hle : MvPolynomial.elkikJacobianIdeal f ≤ Ideal.span S := by
    rw [MvPolynomial.elkikJacobianIdeal_eq_iSup, iSup_le_iff]
    intro s
    rw [Ideal.mul_le]
    intro a ha c hc
    rw [MvPolynomial.jacobianMinorsIdeal_eq_span] at ha
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Ideal.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx) ha
    obtain ⟨col, rfl⟩ := hx
    exact Ideal.subset_span ⟨s, col, c, hc, rfl⟩
  have hspan_top : Ideal.span ((φ.toRingHom.comp q) '' S) = ⊤ := by
    rw [← Ideal.map_span]
    exact top_unique (htop ▸ Ideal.map_mono hle)
  have h1 : (1 : R) ∈ Ideal.span ((φ.toRingHom.comp q) '' S) := by
    rw [hspan_top]; trivial
  rw [Submodule.mem_span_set] at h1
  obtain ⟨u, hu_supp, hsum⟩ := h1
  have hfin : ∃ (k : ℕ) (d : Fin k → MvPolynomial (Fin n) A) (w : Fin k → R),
      (∀ r, d r ∈ S) ∧ ∑ r : Fin k, w r * φ (q (d r)) = 1 := by
    let t := u.support
    let N := Fintype.card t
    let e : Fin N ≃ t := (Fintype.equivFin t).symm
    have hmem (r : Fin N) : (e r : R) ∈ (φ.toRingHom.comp q) '' S := hu_supp (e r).property
    choose d hd hdeq using hmem
    refine ⟨N, d, fun r ↦ u (e r), hd, ?_⟩
    rw [← hsum, Finsupp.sum]
    rw [← Finset.sum_coe_sort t (fun x ↦ u x • x)]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_eq_mul]
    simp only [← hdeq r, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  obtain ⟨k, d, w, hd, hsum1⟩ := hfin
  refine exists_smooth_factorization_of_smooth_span φ (fun r ↦ q (d r)) w hsum1 fun r ↦ ?_
  obtain ⟨s, col, c, hc, hd_eq⟩ := hd r
  rw [hd_eq]
  exact smooth_localizationAway_of_elkik_gen f s col c hc

end UnitIdealSmoothing

end Algebra
