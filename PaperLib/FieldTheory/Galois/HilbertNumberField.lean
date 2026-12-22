module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.FieldTheory.Galois.HilbertIrreducibilityRat
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing

/-!
# Hilbert's Irreducibility Theorem over Number Fields

This module lifts Hilbert's irreducibility theorem over `ℚ`
(`PaperLib.FieldTheory.Galois.exists_irreducible_eval_rat` in
`PaperLib.FieldTheory.Galois.HilbertIrreducibilityRat`)
to any finite extension `M` of `ℚ` (`[Field M] [CharZero M] [FiniteDimensional ℚ M]`), specializing
at a *rational* point `a : ℚ`: for every monic polynomial `F ∈ M[T][Y]` that is irreducible over
`RatFunc M` and every nonzero `Q ∈ M[T]`, there exists `a : ℚ` with `Q.eval (algebraMap ℚ M a) ≠ 0`
such that `F(a, Y) ∈ M[Y]` is irreducible over `M`.

## Main declarations

- `PaperLib.FieldTheory.Galois.exists_irreducible_eval_of_finiteDimensional_rat`: Hilbert's
  irreducibility theorem over any finite extension `M / ℚ` with specialization at a rational point
  `a : ℚ`, proved entirely under standard Lean axioms.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate IntermediateField

universe u

namespace PaperLib.FieldTheory.Galois

section NumberFieldLift

private lemma coeff_finset_sum_eq {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]

private lemma eval_finset_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← coe_evalRingHom, map_sum]

private noncomputable def scaleAlgEquiv {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    F[X] ≃ₐ[F] F[X] :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (C c * X))
    (Polynomial.aeval (C c⁻¹ * X))
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C,
        algebraMap_eq]
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul])
    (by
      apply Polynomial.algHom_ext
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul, aeval_C,
        algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul])

private lemma scaleAlgEquiv_apply {F : Type*} [Field F] {c : F} (hc : c ≠ 0) (p : F[X]) :
    scaleAlgEquiv hc p = p.comp (C c * X) := by
  change aeval (C c * X) p = p.comp (C c * X)
  rw [Polynomial.aeval_def, Polynomial.comp]
  rfl

private lemma comp_C_mul_X_scale {R : Type*} [CommRing R] (f : R[X]) (c : R) (n : ℕ)
    (hdeg : f.natDegree ≤ n) :
    (∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * f.coeff j)).comp (C c * X) =
      C (c ^ n) * f := by
  ext k
  rw [Polynomial.sum_comp]
  simp only [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_finset_sum_eq,
    coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one]
      rw [mul_comm (c ^ (n - k)), mul_assoc, ← pow_add, Nat.sub_add_cancel hk, mul_comm]
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        simp only [show k ≠ j by omega, ↓reduceIte, mul_zero]),
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma irreducible_scale_iff' {F : Type*} [Field F] {p : F[X]} {c : F} (hc : c ≠ 0)
    (n : ℕ) (hdeg : p.natDegree ≤ n) :
    Irreducible (∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * p.coeff j)) ↔
      Irreducible p := by
  set q := ∑ j ∈ Finset.range (n + 1), monomial j (c ^ (n - j) * p.coeff j)
  let σ : F[X] ≃ₐ[F] F[X] := scaleAlgEquiv hc
  have hqσ : σ q = C (c ^ n) * p := by
    rw [scaleAlgEquiv_apply, comp_C_mul_X_scale p c n hdeg]
  have hu : IsUnit (C (c ^ n)) := isUnit_C.mpr (pow_ne_zero n hc).isUnit
  rw [← MulEquiv.irreducible_iff σ.toMulEquiv (x := q)]
  change Irreducible (σ q) ↔ Irreducible p
  rw [hqσ, mul_comm]
  exact (associated_mul_unit_left p (C (c ^ n)) hu).irreducible_iff

private lemma lift_clear_denom_ratFunc (P : Polynomial (RatFunc ℚ)) :
    ∃ (q : ℚ[X]) (P₀ : ℚ[X][Y]), q ≠ 0 ∧
      P₀.map (algebraMap ℚ[X] (RatFunc ℚ)) = C (algebraMap ℚ[X] (RatFunc ℚ) q) * P := by
  set φ := algebraMap ℚ[X] (RatFunc ℚ)
  let q : ℚ[X] := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).denom
  have hq_ne : q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (P.coeff i)
  have hcoeff : ∀ i, ∃ c : ℚ[X], φ c = φ q * P.coeff i := fun i ↦ by
    by_cases hi : i ≤ P.natDegree
    · have hdvd : (P.coeff i).denom ∣ q :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
      rcases hdvd with ⟨r, hr⟩
      refine ⟨r * (P.coeff i).num, ?_⟩
      rw [map_mul, hr, map_mul, mul_comm (φ (P.coeff i).denom), mul_assoc]
      congr 1
      have hnd := (RatFunc.num_div_denom (P.coeff i)).symm
      have hd0 : φ (P.coeff i).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
          (RatFunc.denom_ne_zero _)
      conv_rhs => arg 2; rw [hnd]
      rw [mul_div_cancel₀ _ hd0]
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]
  choose c hc using hcoeff
  refine ⟨q, ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (c i), hq_ne, ?_⟩
  ext k
  rw [coeff_map, coeff_C_mul, coeff_finset_sum_eq]
  by_cases hk : k ≤ P.natDegree
  · rw [Finset.sum_eq_single k]
    · simp [hc k]
    · intro j _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
      map_zero, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma dvd_in_poly_of_aeval_zero_monic {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    {G : ℚ[X][Y]} (hG_monic : G.Monic)
    (hG_irr : Irreducible (G.map (algebraMap ℚ[X] (RatFunc ℚ))))
    {θ : L} (hθ : aeval θ (G.map (algebraMap ℚ[X] (RatFunc ℚ))) = 0)
    (A : ℚ[X][Y]) (hA : aeval θ (A.map (algebraMap ℚ[X] (RatFunc ℚ))) = 0) :
    G ∣ A := by
  set φ := algebraMap ℚ[X] (RatFunc ℚ)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hG_RF_monic : (G.map φ).Monic := hG_monic.map φ
  have hmin : minpoly (RatFunc ℚ) θ = G.map φ :=
    (minpoly.eq_of_irreducible_of_monic hG_irr hθ hG_RF_monic).symm
  have hdvd_RF : G.map φ ∣ A.map φ := by
    rw [← hmin]
    exact minpoly.dvd (RatFunc ℚ) θ hA
  have hdiv := Polynomial.modByMonic_add_div A G
  have hrem0 : A %ₘ G = 0 := by
    by_contra hrem_ne
    have hrem_lt : (A %ₘ G).natDegree < G.natDegree :=
      (Polynomial.natDegree_lt_iff_degree_lt hrem_ne).mpr
        (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt A hG_monic) degree_le_natDegree)
    rcases hdvd_RF with ⟨W, hW⟩
    have hmap_div := congrArg (Polynomial.map φ) hdiv
    rw [Polynomial.map_add, Polynomial.map_mul] at hmap_div
    have hdvd_rem : G.map φ ∣ (A %ₘ G).map φ :=
      ⟨W - (A /ₘ G).map φ, by rw [mul_sub, ← hW]; exact eq_sub_of_add_eq hmap_div⟩
    rcases hdvd_rem with ⟨U, hU⟩
    have hrem_map_ne : (A %ₘ G).map φ ≠ 0 := fun h0 ↦ hrem_ne (by
      apply Polynomial.map_injective φ hφ_inj
      rw [h0, Polynomial.map_zero])
    have hU_ne : U ≠ 0 := fun h0 ↦ hrem_map_ne (by rw [hU, h0, mul_zero])
    have hdeg_ge : (G.map φ).natDegree ≤ ((A %ₘ G).map φ).natDegree := by
      rw [hU, hG_RF_monic.natDegree_mul' hU_ne]; omega
    rw [natDegree_map_eq_of_injective hφ_inj, natDegree_map_eq_of_injective hφ_inj] at hdeg_ge
    omega
  rw [hrem0, zero_add] at hdiv
  exact ⟨A /ₘ G, hdiv.symm⟩

private lemma exists_poly_aeval_eq_of_adjoin_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    {θ : L} (hθ_int : IsIntegral K θ) (htop : K⟮θ⟯ = ⊤) (z : L) :
    ∃ U : Polynomial K, aeval θ U = z := by
  let pb : PowerBasis K K⟮θ⟯ := IntermediateField.adjoin.powerBasis hθ_int
  let z' : K⟮θ⟯ := ⟨z, by rw [htop]; trivial⟩
  let U : Polynomial K := ∑ k : Fin pb.dim, monomial k.val (pb.basis.repr z' k)
  refine ⟨U, ?_⟩
  have h1 : aeval pb.gen U = z' := by
    dsimp only [U]
    rw [map_sum]
    have hsum : ∑ k : Fin pb.dim, aeval pb.gen (monomial k.val (pb.basis.repr z' k)) =
        ∑ k : Fin pb.dim, pb.basis.repr z' k • pb.basis k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [aeval_monomial, Algebra.smul_def, PowerBasis.coe_basis]
    rw [hsum, pb.basis.sum_repr]
  have h2 := congrArg Subtype.val h1
  simpa [pb, IntermediateField.adjoin.powerBasis_gen] using h2

private noncomputable def adjoinRootCoordPoly {m : Polynomial ℚ} [hm : Fact (Irreducible m)]
    (p : (AdjoinRoot m)[X]) (i : Fin m.natDegree) : ℚ[X] :=
  let pbM : PowerBasis ℚ (AdjoinRoot m) := AdjoinRoot.powerBasis hm.out.ne_zero
  let hn_dim : pbM.dim = m.natDegree := AdjoinRoot.powerBasis_dim hm.out.ne_zero
  ∑ k ∈ Finset.range (p.natDegree + 1),
    monomial k (pbM.basis.repr (p.coeff k) (i.cast hn_dim.symm))

private lemma eq_sum_adjoinRootCoordPoly {m : Polynomial ℚ} [hm : Fact (Irreducible m)]
    (p : (AdjoinRoot m)[X]) :
    p = ∑ i : Fin m.natDegree,
      (adjoinRootCoordPoly p i).map (algebraMap ℚ (AdjoinRoot m)) *
        C (AdjoinRoot.root m ^ i.val) := by
  let M₀ : Type := AdjoinRoot m
  let α : M₀ := AdjoinRoot.root m
  let pbM : PowerBasis ℚ M₀ := AdjoinRoot.powerBasis hm.out.ne_zero
  let n : ℕ := m.natDegree
  have hn_dim : pbM.dim = n := AdjoinRoot.powerBasis_dim hm.out.ne_zero
  ext k
  rw [coeff_finset_sum_eq]
  by_cases hk : k ≤ p.natDegree
  · have hsum_i :
        ∑ i : Fin n,
          ((adjoinRootCoordPoly p i).map (algebraMap ℚ M₀) * C (α ^ i.val)).coeff k =
          ∑ i : Fin pbM.dim, pbM.basis.repr (p.coeff k) i • pbM.basis i := by
      refine (Finset.sum_equiv (finCongr hn_dim.symm) (fun _ ↦ by simp) (fun i _ ↦ ?_))
      rw [coeff_mul_C, coeff_map]
      dsimp only [adjoinRootCoordPoly]
      rw [coeff_finset_sum_eq, Finset.sum_eq_single k]
      · rw [coeff_monomial, Finsupp.single_eq_same, Algebra.smul_def, finCongr_apply]
        congr 1
        rw [PowerBasis.coe_basis]
        rfl
      · intro j _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hsum_i, pbM.basis.sum_repr]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_mul_C, coeff_map]
    dsimp only [adjoinRootCoordPoly]
    rw [coeff_finset_sum_eq, Finset.sum_eq_zero (fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]), map_zero, zero_mul]

private lemma exists_adjoinRootCoordPoly_ne_zero {m : Polynomial ℚ} [hm : Fact (Irreducible m)]
    {Q : (AdjoinRoot m)[X]} (hQ : Q ≠ 0) :
    ∃ i₀ : Fin m.natDegree, adjoinRootCoordPoly Q i₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hQ
  rw [eq_sum_adjoinRootCoordPoly Q]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hall i, Polynomial.map_zero, zero_mul]

private noncomputable def ratFuncAdjoinRootRingHom (m : Polynomial ℚ) [hm : Fact (Irreducible m)] :
    RatFunc ℚ →+* RatFunc (AdjoinRoot m) :=
  let ι₀ : ℚ[X] →+* (AdjoinRoot m)[X] := Polynomial.mapRingHom (algebraMap ℚ (AdjoinRoot m))
  have hι₀_inj : Function.Injective ι₀ :=
    Polynomial.map_injective _ (algebraMap ℚ (AdjoinRoot m)).injective
  have hι₀_nzd : ∀ x : nonZeroDivisors ℚ[X],
      IsUnit (((algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))).comp ι₀) x) := fun x ↦ by
    have hx0 : (x : ℚ[X]) ≠ 0 := nonZeroDivisors.ne_zero x.property
    have hιx0 : ι₀ x ≠ 0 := (map_ne_zero_iff ι₀ hι₀_inj).mpr hx0
    exact IsUnit.mk0 _ ((map_ne_zero_iff _
      (IsFractionRing.injective (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m)))).mpr hιx0)
  IsLocalization.lift hι₀_nzd

private lemma ratFuncAdjoinRootRingHom_poly (m : Polynomial ℚ) [hm : Fact (Irreducible m)]
    (p : ℚ[X]) :
    ratFuncAdjoinRootRingHom m (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))
        (p.map (algebraMap ℚ (AdjoinRoot m))) :=
  IsLocalization.lift_eq _ p

private lemma ratFuncAdjoinRootRingHom_rat (m : Polynomial ℚ) [hm : Fact (Irreducible m)]
    (r : ℚ) :
    ratFuncAdjoinRootRingHom m (algebraMap ℚ (RatFunc ℚ) r) =
      algebraMap (AdjoinRoot m) (RatFunc (AdjoinRoot m)) (algebraMap ℚ (AdjoinRoot m) r) := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), ratFuncAdjoinRootRingHom_poly,
    IsScalarTower.algebraMap_apply (AdjoinRoot m) (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))]
  congr 1
  simp

@[instance_reducible]
private noncomputable def ratFuncAdjoinRootAlgebra (m : Polynomial ℚ) [hm : Fact (Irreducible m)] :
    Algebra (RatFunc ℚ) (RatFunc (AdjoinRoot m)) :=
  (ratFuncAdjoinRootRingHom m).toAlgebra

private lemma ratFuncAdjoinRoot_aeval_root (m : Polynomial ℚ) [hm : Fact (Irreducible m)] :
    letI : Algebra (RatFunc ℚ) (RatFunc (AdjoinRoot m)) := ratFuncAdjoinRootAlgebra m
    aeval (algebraMap (AdjoinRoot m) (RatFunc (AdjoinRoot m)) (AdjoinRoot.root m))
      (m.map (algebraMap ℚ (RatFunc ℚ))) = 0 := by
  let _ : Algebra (RatFunc ℚ) (RatFunc (AdjoinRoot m)) := ratFuncAdjoinRootAlgebra m
  rw [aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (RatFunc ℚ) (RatFunc (AdjoinRoot m))).comp (algebraMap ℚ (RatFunc ℚ)) =
      (algebraMap (AdjoinRoot m) (RatFunc (AdjoinRoot m))).comp (algebraMap ℚ (AdjoinRoot m)) :=
    RingHom.ext fun r ↦ ratFuncAdjoinRootRingHom_rat m r
  rw [hcomp]
  change eval₂
    ((algebraMap (AdjoinRoot m) (RatFunc (AdjoinRoot m))).comp (algebraMap ℚ (AdjoinRoot m)))
    (algebraMap (AdjoinRoot m) (RatFunc (AdjoinRoot m)) (AdjoinRoot.root m)) m = 0
  rw [← Polynomial.hom_eval₂,
    Subsingleton.elim (algebraMap ℚ (AdjoinRoot m)) (AdjoinRoot.of m),
    AdjoinRoot.eval₂_root, map_zero]

private lemma ratFuncAdjoinRoot_tower_props {m : Polynomial ℚ} (hm_monic : m.Monic)
    [hm : Fact (Irreducible m)] :
    letI : Algebra (RatFunc ℚ) (RatFunc (AdjoinRoot m)) := ratFuncAdjoinRootAlgebra m
    FiniteDimensional (RatFunc ℚ) (RatFunc (AdjoinRoot m)) ∧
    Module.finrank (RatFunc ℚ) (RatFunc (AdjoinRoot m)) = m.natDegree ∧
    LinearIndependent (RatFunc ℚ)
      (fun i : Fin m.natDegree ↦
        (algebraMap (AdjoinRoot m) (RatFunc (AdjoinRoot m)) (AdjoinRoot.root m)) ^ i.val) := by
  classical
  let _ : Algebra (RatFunc ℚ) (RatFunc (AdjoinRoot m)) := ratFuncAdjoinRootAlgebra m
  let M₀ : Type := AdjoinRoot m
  let α : M₀ := AdjoinRoot.root m
  let pbM : PowerBasis ℚ M₀ := AdjoinRoot.powerBasis hm.out.ne_zero
  let n : ℕ := m.natDegree
  have hn_dim : pbM.dim = n := AdjoinRoot.powerBasis_dim hm.out.ne_zero
  let α_RF : RatFunc M₀ := algebraMap M₀ (RatFunc M₀) α
  have hα_RF_root : aeval α_RF (m.map (algebraMap ℚ (RatFunc ℚ))) = 0 :=
    ratFuncAdjoinRoot_aeval_root m
  have hα_RF_int : IsIntegral (RatFunc ℚ) α_RF :=
    ⟨m.map (algebraMap ℚ (RatFunc ℚ)), hm_monic.map _, hα_RF_root⟩
  have hRF_top : (RatFunc ℚ)⟮α_RF⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hpoly_mem : ∀ p : M₀[X], algebraMap M₀[X] (RatFunc M₀) p ∈ (RatFunc ℚ)⟮α_RF⟯ := fun p ↦ by
      rw [eq_sum_adjoinRootCoordPoly p, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [map_mul]
      refine mul_mem ?_ ?_
      · have : algebraMap M₀[X] (RatFunc M₀)
              ((adjoinRootCoordPoly p i).map (algebraMap ℚ M₀)) =
            algebraMap (RatFunc ℚ) (RatFunc M₀)
              (algebraMap ℚ[X] (RatFunc ℚ) (adjoinRootCoordPoly p i)) :=
          (ratFuncAdjoinRootRingHom_poly m (adjoinRootCoordPoly p i)).symm
        rw [this]
        exact IntermediateField.algebraMap_mem _ _
      · have : algebraMap M₀[X] (RatFunc M₀) (C (α ^ i.val)) = α_RF ^ i.val := by
          rw [← Polynomial.algebraMap_eq,
            ← IsScalarTower.algebraMap_apply M₀ M₀[X] (RatFunc M₀), map_pow]
        rw [this]
        exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
    rw [← RatFunc.num_div_denom x]
    exact div_mem (hpoly_mem x.num) (hpoly_mem x.denom)
  have hlin_ind : LinearIndependent (RatFunc ℚ) (fun i : Fin n ↦ α_RF ^ i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    let d_r : ℚ[X] := ∏ i : Fin n, (r i).denom
    have hd_r_ne : d_r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (r i)
    have hclear : ∀ i : Fin n, ∃ p : ℚ[X],
        algebraMap ℚ[X] (RatFunc ℚ) p = algebraMap ℚ[X] (RatFunc ℚ) d_r * r i := fun i ↦ by
      have hdvd : (r i).denom ∣ d_r := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q * (r i).num, ?_⟩
      rw [map_mul, hq, map_mul, mul_comm (algebraMap ℚ[X] (RatFunc ℚ) (r i).denom), mul_assoc]
      congr 1
      have hd0 : algebraMap ℚ[X] (RatFunc ℚ) (r i).denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr
          (RatFunc.denom_ne_zero _)
      conv_rhs => arg 2; rw [← RatFunc.num_div_denom (r i)]
      rw [mul_div_cancel₀ _ hd0]
    choose p hp using hclear
    have hsum0 : ∑ i : Fin n, (p i).map (algebraMap ℚ M₀) * C (α ^ i.val) = 0 := by
      apply IsFractionRing.injective M₀[X] (RatFunc M₀)
      rw [map_zero, map_sum]
      have hterm : ∀ i : Fin n,
          algebraMap M₀[X] (RatFunc M₀) ((p i).map (algebraMap ℚ M₀) * C (α ^ i.val)) =
            algebraMap (RatFunc ℚ) (RatFunc M₀) (algebraMap ℚ[X] (RatFunc ℚ) d_r) *
              (r i • α_RF ^ i.val) := fun i ↦ by
        rw [map_mul, ← ratFuncAdjoinRootRingHom_poly, hp i,
          show algebraMap M₀[X] (RatFunc M₀) (C (α ^ i.val)) = α_RF ^ i.val by
            rw [← Polynomial.algebraMap_eq,
              ← IsScalarTower.algebraMap_apply M₀ M₀[X] (RatFunc M₀), map_pow],
          Algebra.smul_def]
        change ratFuncAdjoinRootRingHom m (algebraMap ℚ[X] (RatFunc ℚ) d_r * r i) * α_RF ^ i.val =
          ratFuncAdjoinRootRingHom m (algebraMap ℚ[X] (RatFunc ℚ) d_r) *
            (ratFuncAdjoinRootRingHom m (r i) * α_RF ^ i.val)
        rw [map_mul, mul_assoc]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hr, mul_zero]
    have hp0 : ∀ i : Fin n, p i = 0 := fun i ↦ by
      ext k
      have hk := congrArg (fun f : M₀[X] ↦ f.coeff k) hsum0
      rw [coeff_finset_sum_eq, coeff_zero] at hk
      have hlin := Fintype.linearIndependent_iff.mp pbM.basis.linearIndependent
        (fun j : Fin pbM.dim ↦ (p (j.cast hn_dim)).coeff k)
      have hsum_pb : ∑ j : Fin pbM.dim, (p (j.cast hn_dim)).coeff k • pbM.basis j = 0 := by
        rw [← hk]
        refine (Finset.sum_equiv (finCongr hn_dim) (fun _ ↦ by simp) (fun j _ ↦ ?_))
        rw [coeff_mul_C, finCongr_apply, coeff_map, Algebra.smul_def, PowerBasis.coe_basis]
        rfl
      have := hlin hsum_pb (i.cast hn_dim.symm)
      simpa using this
    intro i
    have hmul0 : algebraMap ℚ[X] (RatFunc ℚ) d_r * r i = 0 := by
      rw [← hp i, hp0 i, map_zero]
    have hd_ne : algebraMap ℚ[X] (RatFunc ℚ) d_r ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hd_r_ne
    exact (mul_eq_zero.mp hmul0).resolve_left hd_ne
  have hfin_adjoin : FiniteDimensional (RatFunc ℚ) (RatFunc ℚ)⟮α_RF⟯ :=
    IntermediateField.adjoin.finiteDimensional hα_RF_int
  have hfin_RF : FiniteDimensional (RatFunc ℚ) (RatFunc M₀) := by
    rw [hRF_top] at hfin_adjoin
    exact Module.Finite.equiv
      (IntermediateField.topEquiv (F := RatFunc ℚ) (E := RatFunc M₀)).toLinearEquiv
  have hfinrank_RF : Module.finrank (RatFunc ℚ) (RatFunc M₀) = n := by
    have hge : n ≤ Module.finrank (RatFunc ℚ) (RatFunc M₀) := by
      simpa using hlin_ind.fintype_card_le_finrank
    have hle : Module.finrank (RatFunc ℚ) (RatFunc M₀) ≤ n := by
      rw [← IntermediateField.finrank_top' (F := RatFunc ℚ) (E := RatFunc M₀), ← hRF_top,
        IntermediateField.adjoin.finrank hα_RF_int]
      have hdvd := minpoly.dvd (RatFunc ℚ) α_RF hα_RF_root
      have hne : m.map (algebraMap ℚ (RatFunc ℚ)) ≠ 0 := (hm_monic.map _).ne_zero
      calc (minpoly (RatFunc ℚ) α_RF).natDegree
          ≤ (m.map (algebraMap ℚ (RatFunc ℚ))).natDegree := natDegree_le_of_dvd hdvd hne
        _ = n := hm_monic.natDegree_map _
    omega
  exact ⟨hfin_RF, hfinrank_RF, hlin_ind⟩

private lemma exists_primitive_relation_polys {m : Polynomial ℚ} (hm_monic : m.Monic)
    [hm : Fact (Irreducible m)]
    (F : (AdjoinRoot m)[X][Y]) (hF_monic : F.Monic)
    (hF_irr : Irreducible (F.map (algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))))) :
    ∃ (G : ℚ[X][Y]) (q₁ q₂ q₃ : ℚ[X]) (P₁ P₂ : ℚ[X][Y])
      (rPoly : Fin m.natDegree → Fin F.natDegree → ℚ[X]),
      G.Monic ∧
      G.natDegree = m.natDegree * F.natDegree ∧
      Irreducible (G.map (algebraMap ℚ[X] (RatFunc ℚ))) ∧
      q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₃ ≠ 0 ∧
      G ∣ (∑ k ∈ Finset.range (m.natDegree + 1),
            C (C (m.coeff k) * q₁ ^ (m.natDegree - k)) * P₁ ^ k) ∧
      G ∣ (∑ j ∈ Finset.range (F.natDegree + 1),
            (∑ i : Fin m.natDegree,
              C (adjoinRootCoordPoly (F.coeff j) i * q₁ ^ (m.natDegree - i.val)) * P₁ ^ i.val) *
              (C (q₂ ^ (F.natDegree - j)) * P₂ ^ j)) ∧
      G ∣ (C (q₃ * q₁ ^ m.natDegree * q₂ ^ F.natDegree) * X -
            ∑ i : Fin m.natDegree, ∑ j : Fin F.natDegree,
              C (rPoly i j * q₁ ^ (m.natDegree - i.val) * q₂ ^ (F.natDegree - j.val)) *
                (P₁ ^ i.val * P₂ ^ j.val)) := by
  classical
  let M₀ : Type := AdjoinRoot m
  let α : M₀ := AdjoinRoot.root m
  let n : ℕ := m.natDegree
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hdeg0 : m.natDegree = 0 := by omega
    exact hm.out.not_isUnit (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm_monic hdeg0]; exact isUnit_one)
  set d : ℕ := F.natDegree
  set F_RF : Polynomial (RatFunc M₀) := F.map (algebraMap M₀[X] (RatFunc M₀))
  have hF_RF_deg : F_RF.natDegree = d := hF_monic.natDegree_map _
  have : Fact (Irreducible F_RF) := ⟨hF_irr⟩
  let L : Type := AdjoinRoot F_RF
  let y : L := AdjoinRoot.root F_RF
  let pbL : PowerBasis (RatFunc M₀) L := AdjoinRoot.powerBasis hF_irr.ne_zero
  have hd_dim : pbL.dim = d := (AdjoinRoot.powerBasis_dim hF_irr.ne_zero).trans hF_RF_deg
  let _ : Algebra (RatFunc ℚ) (RatFunc M₀) := ratFuncAdjoinRootAlgebra m
  let α_RF : RatFunc M₀ := algebraMap M₀ (RatFunc M₀) α
  let α_L : L := algebraMap (RatFunc M₀) L α_RF
  have hα_RF_root : aeval α_RF (m.map (algebraMap ℚ (RatFunc ℚ))) = 0 :=
    ratFuncAdjoinRoot_aeval_root m
  obtain ⟨hfin_RF, hfinrank_RF, hlin_ind⟩ := ratFuncAdjoinRoot_tower_props hm_monic
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let bRF : Module.Basis (Fin n) (RatFunc ℚ) (RatFunc M₀) :=
    basisOfLinearIndependentOfCardEqFinrank hlin_ind (by rw [Fintype.card_fin, hfinrank_RF])
  have hfin_L_M : FiniteDimensional (RatFunc M₀) L := pbL.finite
  have hfin_L : FiniteDimensional (RatFunc ℚ) L := Module.Finite.trans (RatFunc M₀) L
  have hfinrank_L_M : Module.finrank (RatFunc M₀) L = d := by
    rw [pbL.finrank, hd_dim]
  have hfinrank_L : Module.finrank (RatFunc ℚ) L = n * d := by
    rw [← Module.finrank_mul_finrank (RatFunc ℚ) (RatFunc M₀) L, hfinrank_RF, hfinrank_L_M]
  obtain ⟨θ, hθ_top⟩ := Field.exists_primitive_element (RatFunc ℚ) L
  have hθ_int : IsIntegral (RatFunc ℚ) θ := Algebra.IsIntegral.isIntegral θ
  set P : Polynomial (RatFunc ℚ) := minpoly (RatFunc ℚ) θ
  have hP_monic : P.Monic := minpoly.monic hθ_int
  have hP_irr : Irreducible P := minpoly.irreducible hθ_int
  set D : ℕ := P.natDegree
  have hD_eq : D = n * d := by
    rw [← hfinrank_L, ← IntermediateField.finrank_top' (F := RatFunc ℚ) (E := L), ← hθ_top,
      IntermediateField.adjoin.finrank hθ_int]
  set φ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  let cP : ℚ[X] := ∏ j ∈ Finset.range (D + 1), (P.coeff j).denom
  have hcP_ne : cP ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (P.coeff j)
  have hcP_RF_ne : φ cP ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hcP_ne
  have hG_coeff : ∀ j ≤ D, ∃ g : ℚ[X], φ g = (φ cP) ^ (D - j) * P.coeff j := fun j hj ↦ by
    rcases eq_or_ne j D with rfl | hne
    · refine ⟨1, ?_⟩
      rw [Nat.sub_self, pow_zero, one_mul, map_one, hP_monic.coeff_natDegree]
    · have hdvd : (P.coeff j).denom ∣ cP :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
      rcases hdvd with ⟨r, hr⟩
      refine ⟨cP ^ (D - j - 1) * (r * (P.coeff j).num), ?_⟩
      rw [map_mul, map_pow, map_mul, show D - j = (D - j - 1) + 1 by omega, pow_succ, mul_assoc]
      congr 1
      rw [hr, map_mul, mul_comm (φ (P.coeff j).denom), mul_assoc]
      congr 1
      have hd0 : φ (P.coeff j).denom ≠ 0 :=
        (map_ne_zero_iff φ hφ_inj).mpr (RatFunc.denom_ne_zero _)
      conv_rhs => arg 2; rw [← RatFunc.num_div_denom (P.coeff j)]
      rw [mul_div_cancel₀ _ hd0]
  choose gPoly hgPoly using hG_coeff
  let G : ℚ[X][Y] := ∑ j ∈ Finset.range (D + 1), monomial j (if h : j ≤ D then gPoly j h else 0)
  have hG_map : G.map φ =
      ∑ j ∈ Finset.range (D + 1), monomial j ((φ cP) ^ (D - j) * P.coeff j) := by
    ext j
    rw [coeff_map, coeff_finset_sum_eq, coeff_finset_sum_eq]
    by_cases hj : j ≤ D
    · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
      · simp [hj, hgPoly j hj]
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [Finset.sum_eq_zero (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
        Finset.sum_eq_zero (fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]),
        map_zero]
  have hG_deg : G.natDegree = D := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · dsimp only [G]; rw [coeff_finset_sum_eq]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
    · intro h0
      have := congrArg φ h0
      rw [← coeff_map, hG_map, coeff_finset_sum_eq, Finset.sum_eq_single D] at this
      · simp [D, hP_monic.coeff_natDegree] at this
      · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
  have hG_monic : G.Monic := by
    rw [Monic, leadingCoeff, hG_deg]
    apply hφ_inj
    rw [map_one, ← coeff_map, hG_map, coeff_finset_sum_eq, Finset.sum_eq_single D]
    · simp [D, hP_monic.coeff_natDegree]
    · intro k _ hne; rw [coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) hnot
  have hG_irr : Irreducible (G.map φ) := by
    rw [hG_map]
    exact (irreducible_scale_iff' hcP_RF_ne D le_rfl).mpr hP_irr
  let θ' : L := (algebraMap (RatFunc ℚ) L (φ cP)) * θ
  have hθ'_root : aeval θ' (G.map φ) = 0 := by
    have hcomp := comp_C_mul_X_scale P (φ cP) D le_rfl
    have hev := congrArg (aeval θ) hcomp
    rw [← hG_map, aeval_comp, aeval_mul, aeval_C, aeval_X, aeval_mul, aeval_C,
      minpoly.aeval (RatFunc ℚ) θ, mul_zero] at hev
    exact hev
  have hθ'_top : (RatFunc ℚ)⟮θ'⟯ = ⊤ := by
    rw [eq_top_iff, ← hθ_top, IntermediateField.adjoin_simple_le_iff]
    have hθ_eq : θ = (algebraMap (RatFunc ℚ) L (φ cP)⁻¹) * θ' := by
      dsimp only [θ']
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcP_RF_ne, map_one, one_mul]
    rw [hθ_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  have hθ'_int : IsIntegral (RatFunc ℚ) θ' := Algebra.IsIntegral.isIntegral θ'
  obtain ⟨U₁, hU₁⟩ := exists_poly_aeval_eq_of_adjoin_top hθ'_int hθ'_top α_L
  obtain ⟨U₂, hU₂⟩ := exists_poly_aeval_eq_of_adjoin_top hθ'_int hθ'_top y
  obtain ⟨q₁, P₁, hq₁_ne, hP₁_map⟩ := lift_clear_denom_ratFunc U₁
  obtain ⟨q₂, P₂, hq₂_ne, hP₂_map⟩ := lift_clear_denom_ratFunc U₂
  have hP₁_ev : aeval θ' (P₁.map φ) = algebraMap (RatFunc ℚ) L (φ q₁) * α_L := by
    rw [hP₁_map, map_mul, aeval_C, hU₁]
  have hP₂_ev : aeval θ' (P₂.map φ) = algebraMap (RatFunc ℚ) L (φ q₂) * y := by
    rw [hP₂_map, map_mul, aeval_C, hU₂]
  let u : Fin n → Fin d → RatFunc ℚ := fun i j ↦
    bRF.repr (pbL.basis.repr θ' (j.cast hd_dim.symm)) i
  have hθ'_span : θ' = ∑ i : Fin n, ∑ j : Fin d,
      (algebraMap (RatFunc ℚ) L (u i j)) * (α_L ^ i.val * y ^ j.val) := by
    have h1 : θ' = ∑ j : Fin pbL.dim, pbL.basis.repr θ' j • pbL.basis j :=
      (pbL.basis.sum_repr θ').symm
    have h2 : ∀ j : Fin pbL.dim, pbL.basis.repr θ' j =
        ∑ i : Fin n, bRF.repr (pbL.basis.repr θ' j) i • bRF i := fun j ↦
      (bRF.sum_repr _).symm
    rw [h1]
    calc ∑ j : Fin pbL.dim, pbL.basis.repr θ' j • pbL.basis j
        = ∑ j : Fin d,
            pbL.basis.repr θ' (j.cast hd_dim.symm) • pbL.basis (j.cast hd_dim.symm) :=
          Finset.sum_equiv (finCongr hd_dim) (fun _ ↦ by simp) (fun j _ ↦ by simp [finCongr_apply])
      _ = ∑ j : Fin d, ∑ i : Fin n,
            (algebraMap (RatFunc ℚ) L (u i j)) * (α_L ^ i.val * y ^ j.val) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h2 (j.cast hd_dim.symm), Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc, PowerBasis.coe_basis,
            IsScalarTower.algebraMap_apply (RatFunc ℚ) (RatFunc M₀) L]
          dsimp only
          rw [show bRF i = α_RF ^ i.val from
              congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin_ind _) i,
            map_pow, AdjoinRoot.powerBasis_gen]
          rfl
      _ = _ := Finset.sum_comm
  let q₃ : ℚ[X] := ∏ i : Fin n, ∏ j : Fin d, (u i j).denom
  have hq₃_ne : q₃ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (u i j)
  have hr_ex : ∀ i : Fin n, ∀ j : Fin d, ∃ r : ℚ[X], φ r = φ q₃ * u i j := fun i j ↦ by
    have hdvd1 : (u i j).denom ∣ ∏ k : Fin d, (u i k).denom :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hdvd2 : (∏ k : Fin d, (u i k).denom) ∣ q₃ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases dvd_trans hdvd1 hdvd2 with ⟨w, hw⟩
    refine ⟨w * (u i j).num, ?_⟩
    rw [map_mul, hw, map_mul, mul_comm (φ (u i j).denom), mul_assoc]
    congr 1
    have hd0 : φ (u i j).denom ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr (RatFunc.denom_ne_zero _)
    conv_rhs => arg 2; rw [← RatFunc.num_div_denom (u i j)]
    rw [mul_div_cancel₀ _ hd0]
  choose rPoly hrPoly using hr_ex
  let A₁ : ℚ[X][Y] :=
    ∑ k ∈ Finset.range (n + 1), C (C (m.coeff k) * q₁ ^ (n - k)) * P₁ ^ k
  have hA₁_dvd : G ∣ A₁ := by
    refine dvd_in_poly_of_aeval_zero_monic hG_monic hG_irr hθ'_root A₁ ?_
    dsimp only [A₁]
    rw [Polynomial.map_sum, map_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        aeval θ' ((C (C (m.coeff k) * q₁ ^ (n - k)) * P₁ ^ k).map φ) =
          algebraMap (RatFunc ℚ) L (φ q₁) ^ n *
            (algebraMap (RatFunc ℚ) L (algebraMap ℚ (RatFunc ℚ) (m.coeff k)) * α_L ^ k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C, map_pow,
        hP₁_ev, mul_pow, map_mul, map_pow, map_mul, map_pow]
      have hC : φ (C (m.coeff k)) = algebraMap ℚ (RatFunc ℚ) (m.coeff k) := by
        rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ)]; rfl
      rw [hC]
      conv_rhs => rw [show n = (n - k) + k by omega, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hm0 : ∑ k ∈ Finset.range (n + 1),
        algebraMap (RatFunc ℚ) L (algebraMap ℚ (RatFunc ℚ) (m.coeff k)) * α_L ^ k = 0 := by
      have := congrArg (algebraMap (RatFunc M₀) L) hα_RF_root
      rw [map_zero, aeval_def, eval₂_eq_sum_range, map_sum] at this
      rw [← this]
      refine Finset.sum_congr (by rw [hm_monic.natDegree_map]) fun k _ ↦ ?_
      rw [coeff_map, map_mul, map_pow,
        IsScalarTower.algebraMap_apply (RatFunc ℚ) (RatFunc M₀) L]
    rw [hm0, mul_zero]
  let A₂ : ℚ[X][Y] :=
    ∑ j ∈ Finset.range (d + 1),
      (∑ i : Fin n, C (adjoinRootCoordPoly (F.coeff j) i * q₁ ^ (n - i.val)) * P₁ ^ i.val) *
        (C (q₂ ^ (d - j)) * P₂ ^ j)
  have hA₂_dvd : G ∣ A₂ := by
    refine dvd_in_poly_of_aeval_zero_monic hG_monic hG_irr hθ'_root A₂ ?_
    dsimp only [A₂]
    rw [Polynomial.map_sum, map_sum]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        aeval θ' (((∑ i : Fin n,
            C (adjoinRootCoordPoly (F.coeff j) i * q₁ ^ (n - i.val)) * P₁ ^ i.val) *
            (C (q₂ ^ (d - j)) * P₂ ^ j)).map φ) =
          algebraMap (RatFunc ℚ) L (φ q₁) ^ n * algebraMap (RatFunc ℚ) L (φ q₂) ^ d *
            (algebraMap (RatFunc M₀) L (F_RF.coeff j) * y ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.map_mul, map_mul, Polynomial.map_sum, map_sum]
      have hinner : ∑ i : Fin n,
          aeval θ' ((C (adjoinRootCoordPoly (F.coeff j) i * q₁ ^ (n - i.val)) *
            P₁ ^ i.val).map φ) =
          algebraMap (RatFunc ℚ) L (φ q₁) ^ n *
            algebraMap (RatFunc M₀) L (F_RF.coeff j) := by
        have hFcoeff : F_RF.coeff j =
            ∑ i : Fin n,
              algebraMap (RatFunc ℚ) (RatFunc M₀) (φ (adjoinRootCoordPoly (F.coeff j) i)) *
                α_RF ^ i.val := by
          dsimp only [F_RF]
          rw [coeff_map]
          conv_lhs => rw [eq_sum_adjoinRootCoordPoly (F.coeff j)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ← ratFuncAdjoinRootRingHom_poly,
            show algebraMap M₀[X] (RatFunc M₀) (C (α ^ i.val)) = α_RF ^ i.val by
              rw [← Polynomial.algebraMap_eq,
                ← IsScalarTower.algebraMap_apply M₀ M₀[X] (RatFunc M₀), map_pow]]
          rfl
        rw [hFcoeff, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C,
          map_pow, hP₁_ev, mul_pow,
          ← IsScalarTower.algebraMap_apply (RatFunc ℚ) (RatFunc M₀) L]
        have hpow : algebraMap (RatFunc ℚ) L (φ q₁) ^ n =
            algebraMap (RatFunc ℚ) L (φ q₁) ^ (n - i.val) *
              algebraMap (RatFunc ℚ) L (φ q₁) ^ i.val := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.isLt)]
        rw [hpow]
        ring
      have hright : aeval θ' ((C (q₂ ^ (d - j)) * P₂ ^ j).map φ) =
          algebraMap (RatFunc ℚ) L (φ q₂) ^ d * y ^ j := by
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C,
          map_pow, hP₂_ev, mul_pow]
        have hd_eq : d = (d - j) + j := by omega
        conv_rhs => rw [hd_eq, pow_add]
        ring
      rw [hinner, hright]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hFy0 : ∑ j ∈ Finset.range (d + 1),
        algebraMap (RatFunc M₀) L (F_RF.coeff j) * y ^ j = 0 := by
      have hy0 : aeval y F_RF = 0 := AdjoinRoot.aeval_eq F_RF |>.trans (AdjoinRoot.mk_self)
      rw [aeval_def, eval₂_eq_sum_range, hF_RF_deg] at hy0
      exact hy0
    rw [hFy0, mul_zero]
  let A₃ : ℚ[X][Y] :=
    C (q₃ * q₁ ^ n * q₂ ^ d) * X -
      ∑ i : Fin n, ∑ j : Fin d,
        C (rPoly i j * q₁ ^ (n - i.val) * q₂ ^ (d - j.val)) * (P₁ ^ i.val * P₂ ^ j.val)
  have hA₃_dvd : G ∣ A₃ := by
    refine dvd_in_poly_of_aeval_zero_monic hG_monic hG_irr hθ'_root A₃ ?_
    change aeval θ' (A₃.map φ) = 0
    dsimp only [A₃]
    rw [Polynomial.map_sub, map_sub, sub_eq_zero]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul, aeval_C, aeval_X,
      map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow]
    conv_lhs => rw [hθ'_span]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C,
      map_pow, hP₁_ev, hP₂_ev, mul_pow, hrPoly i j]
    have hpow₁ : algebraMap (RatFunc ℚ) L (φ q₁) ^ n =
        algebraMap (RatFunc ℚ) L (φ q₁) ^ (n - i.val) *
          algebraMap (RatFunc ℚ) L (φ q₁) ^ i.val := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.isLt)]
    have hpow₂ : algebraMap (RatFunc ℚ) L (φ q₂) ^ d =
        algebraMap (RatFunc ℚ) L (φ q₂) ^ (d - j.val) *
          algebraMap (RatFunc ℚ) L (φ q₂) ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt j.isLt)]
    rw [hpow₁, hpow₂]
    ring
  exact ⟨G, q₁, q₂, q₃, P₁, P₂, rPoly, hG_monic, hG_deg.trans hD_eq, hG_irr, hq₁_ne, hq₂_ne,
    hq₃_ne, hA₁_dvd, hA₂_dvd, hA₃_dvd⟩

/-- Specialization of HIT to `M₀ = AdjoinRoot m` (`Type 0`) for monic irreducible `m ∈ ℚ[X]`. -/
private lemma exists_irreducible_eval_adjoinRoot {m : Polynomial ℚ} (hm_monic : m.Monic)
    [hm : Fact (Irreducible m)]
    (F : (AdjoinRoot m)[X][Y]) (hF_monic : F.Monic)
    (hF_irr : Irreducible (F.map (algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m)))))
    (Q : (AdjoinRoot m)[X]) (hQ : Q ≠ 0) :
    ∃ a : ℚ, Q.eval (algebraMap ℚ (AdjoinRoot m) a) ≠ 0 ∧
      Irreducible (F.map (evalRingHom (algebraMap ℚ (AdjoinRoot m) a))) := by
  classical
  let M₀ : Type := AdjoinRoot m
  let α : M₀ := AdjoinRoot.root m
  let pbM : PowerBasis ℚ M₀ := AdjoinRoot.powerBasis hm.out.ne_zero
  let n : ℕ := m.natDegree
  have hn_dim : pbM.dim = n := AdjoinRoot.powerBasis_dim hm.out.ne_zero
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hdeg0 : m.natDegree = 0 := by omega
    exact hm.out.not_isUnit (by
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm_monic hdeg0]; exact isUnit_one)
  set d : ℕ := F.natDegree
  obtain ⟨i₀, hQ_nz⟩ := exists_adjoinRootCoordPoly_ne_zero hQ
  obtain ⟨G, q₁, q₂, q₃, P₁, P₂, rPoly, hG_monic, hG_deg, hG_irr, hq₁_ne, hq₂_ne, hq₃_ne,
    hA₁_dvd, hA₂_dvd, hA₃_dvd⟩ := exists_primitive_relation_polys hm_monic F hF_monic hF_irr
  let R : ℚ[X] := q₁ * q₂ * q₃ * adjoinRootCoordPoly Q i₀
  have hR_ne : R ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq₁_ne hq₂_ne) hq₃_ne) hQ_nz
  obtain ⟨a, hRa, hGa_irr⟩ := exists_irreducible_eval_rat G hG_monic hG_irr R hR_ne
  have hq₁a : q₁.eval a ≠ 0 := fun h0 ↦ hRa (by simp [R, h0])
  have hq₂a : q₂.eval a ≠ 0 := fun h0 ↦ hRa (by simp [R, h0])
  have hq₃a : q₃.eval a ≠ 0 := fun h0 ↦ hRa (by simp [R, h0])
  have hQia : (adjoinRootCoordPoly Q i₀).eval a ≠ 0 := fun h0 ↦ hRa (by simp [R, h0])
  refine ⟨a, ?_, ?_⟩
  · -- Show `Q.eval (algebraMap ℚ M₀ a) ≠ 0`
    intro hQ0
    rw [eq_sum_adjoinRootCoordPoly Q, eval_finset_sum_eq] at hQ0
    have hlin := Fintype.linearIndependent_iff.mp pbM.basis.linearIndependent
      (fun j : Fin pbM.dim ↦ (adjoinRootCoordPoly Q (j.cast hn_dim)).eval a)
    have hsum0 :
        ∑ j : Fin pbM.dim, (adjoinRootCoordPoly Q (j.cast hn_dim)).eval a • pbM.basis j = 0 := by
      rw [← hQ0]
      refine (Finset.sum_equiv (finCongr hn_dim) (fun _ ↦ by simp) (fun j _ ↦ ?_))
      rw [eval_mul, Polynomial.eval_map_apply, eval_C, Algebra.smul_def, PowerBasis.coe_basis]
      rfl
    have := hlin hsum0 (i₀.cast hn_dim.symm)
    exact hQia (by simpa using this)
  · -- Show `F.map (evalRingHom (algebraMap ℚ M₀ a))` is irreducible over `M₀`
    set Ga : Polynomial ℚ := G.map (evalRingHom a)
    have hGa_deg : Ga.natDegree = n * d := (hG_monic.natDegree_map _).trans hG_deg
    have : Fact (Irreducible Ga) := ⟨hGa_irr⟩
    let La : Type := AdjoinRoot Ga
    let β : La := AdjoinRoot.root Ga
    let pbLa : PowerBasis ℚ La := AdjoinRoot.powerBasis hGa_irr.ne_zero
    have hLa_finrank : Module.finrank ℚ La = n * d := by
      rw [pbLa.finrank, AdjoinRoot.powerBasis_dim hGa_irr.ne_zero, hGa_deg]
    have heval_zero_of_dvd : ∀ A : ℚ[X][Y], G ∣ A → aeval β (A.map (evalRingHom a)) = 0 := by
      rintro A ⟨W, rfl⟩
      rw [Polynomial.map_mul, map_mul]
      change aeval β Ga * _ = 0
      dsimp only [La, β]
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ (AdjoinRoot Ga)) (AdjoinRoot.of Ga),
        AdjoinRoot.eval₂_root, zero_mul]
    let α₀ : La := (algebraMap ℚ La (q₁.eval a))⁻¹ * aeval β (P₁.map (evalRingHom a))
    let y₀ : La := (algebraMap ℚ La (q₂.eval a))⁻¹ * aeval β (P₂.map (evalRingHom a))
    have hq₁_La : algebraMap ℚ La (q₁.eval a) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ La).injective).mpr hq₁a
    have hq₂_La : algebraMap ℚ La (q₂.eval a) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ La).injective).mpr hq₂a
    have hq₃_La : algebraMap ℚ La (q₃.eval a) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap ℚ La).injective).mpr hq₃a
    have hP₁a : aeval β (P₁.map (evalRingHom a)) = algebraMap ℚ La (q₁.eval a) * α₀ := by
      dsimp only [α₀]; rw [← mul_assoc, mul_inv_cancel₀ hq₁_La, one_mul]
    have hP₂a : aeval β (P₂.map (evalRingHom a)) = algebraMap ℚ La (q₂.eval a) * y₀ := by
      dsimp only [y₀]; rw [← mul_assoc, mul_inv_cancel₀ hq₂_La, one_mul]
    -- `m(α₀) = 0`, giving `ι : M₀ →ₐ[ℚ] La` with `ι α = α₀`
    have hm_α₀ : aeval α₀ m = 0 := by
      have h0 := heval_zero_of_dvd _ hA₁_dvd
      rw [Polynomial.map_sum, map_sum] at h0
      have hterm : ∀ k ∈ Finset.range (n + 1),
          aeval β ((C (C (m.coeff k) * q₁ ^ (n - k)) * P₁ ^ k).map (evalRingHom a)) =
            algebraMap ℚ La (q₁.eval a) ^ n * (algebraMap ℚ La (m.coeff k) * α₀ ^ k) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C, map_pow,
          hP₁a, mul_pow, coe_evalRingHom, eval_mul, eval_C, eval_pow, map_mul, map_pow]
        have hn_eq : n = (n - k) + k := by omega
        conv_rhs => rw [hn_eq, pow_add]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
      have hsum0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hq₁_La)
      rw [aeval_def, eval₂_eq_sum_range]
      exact hsum0
    let ι : M₀ →ₐ[ℚ] La := AdjoinRoot.liftAlgHom m (Algebra.ofId ℚ La) α₀ hm_α₀
    have hι_α : ι α = α₀ := AdjoinRoot.liftAlgHom_root m (Algebra.ofId ℚ La) α₀ hm_α₀
    -- `((F.map (evalRingHom (algebraMap ℚ M₀ a))).map ι.toRingHom).eval y₀ = 0`
    set Fa : Polynomial M₀ := F.map (evalRingHom (algebraMap ℚ M₀ a))
    have hFa_monic : Fa.Monic := hF_monic.map _
    have hFa_deg : Fa.natDegree = d := hF_monic.natDegree_map _
    have hFa_y₀ : (Fa.map ι.toRingHom).eval y₀ = 0 := by
      have h0 := heval_zero_of_dvd _ hA₂_dvd
      rw [Polynomial.map_sum, map_sum] at h0
      have hterm : ∀ j ∈ Finset.range (d + 1),
          aeval β (((∑ i : Fin n,
              C (adjoinRootCoordPoly (F.coeff j) i * q₁ ^ (n - i.val)) * P₁ ^ i.val) *
              (C (q₂ ^ (d - j)) * P₂ ^ j)).map (evalRingHom a)) =
            algebraMap ℚ La (q₁.eval a) ^ n * algebraMap ℚ La (q₂.eval a) ^ d *
              (ι (Fa.coeff j) * y₀ ^ j) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [Polynomial.map_mul, map_mul, Polynomial.map_sum, map_sum]
        have hinner : ∑ i : Fin n,
            aeval β ((C (adjoinRootCoordPoly (F.coeff j) i * q₁ ^ (n - i.val)) * P₁ ^ i.val).map
              (evalRingHom a)) =
            algebraMap ℚ La (q₁.eval a) ^ n * ι (Fa.coeff j) := by
          have hFac : ι (Fa.coeff j) =
              ∑ i : Fin n,
                algebraMap ℚ La ((adjoinRootCoordPoly (F.coeff j) i).eval a) * α₀ ^ i.val := by
            dsimp only [Fa]
            rw [coeff_map, coe_evalRingHom]
            conv_lhs => rw [eq_sum_adjoinRootCoordPoly (F.coeff j)]
            rw [eval_finset_sum_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [eval_mul, Polynomial.eval_map_apply, eval_C, map_mul, map_pow, hι_α,
              AlgHom.commutes]
          rw [hFac, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C,
            map_pow, hP₁a, mul_pow, coe_evalRingHom]
          have hpow : algebraMap ℚ La (q₁.eval a) ^ n =
              algebraMap ℚ La (q₁.eval a) ^ (n - i.val) *
                algebraMap ℚ La (q₁.eval a) ^ i.val := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt i.isLt)]
          rw [hpow]
          ring
        have hright : aeval β ((C (q₂ ^ (d - j)) * P₂ ^ j).map (evalRingHom a)) =
            algebraMap ℚ La (q₂.eval a) ^ d * y₀ ^ j := by
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C,
            map_pow, hP₂a, mul_pow, coe_evalRingHom]
          have hd_eq : d = (d - j) + j := by omega
          conv_rhs => rw [hd_eq, pow_add]
          ring
        rw [hinner, hright]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
      have hsum0 := (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (pow_ne_zero n hq₁_La) (pow_ne_zero d hq₂_La))
      rw [Polynomial.eval_eq_sum_range, (hFa_monic.natDegree_map ι.toRingHom).trans hFa_deg]
      simpa [coeff_map] using hsum0
    -- `β ∈ ι(M₀)⟮y₀⟯`, hence `[ι(M₀)⟮y₀⟯ : ι(M₀)] = d`, so `Fa` is irreducible over `M₀`
    let _ : Algebra M₀ La := ι.toRingHom.toAlgebra
    have : IsScalarTower ℚ M₀ La := IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
    have hβ_mem : β ∈ M₀⟮y₀⟯ := by
      have h0 := heval_zero_of_dvd _ hA₃_dvd
      rw [Polynomial.map_sub, map_sub, sub_eq_zero, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X, map_mul, aeval_C, aeval_X, coe_evalRingHom, eval_mul, eval_mul,
        eval_pow, eval_pow, map_mul, map_mul, map_pow, map_pow] at h0
      have hden_ne : algebraMap ℚ La (q₃.eval a) * algebraMap ℚ La (q₁.eval a) ^ n *
          algebraMap ℚ La (q₂.eval a) ^ d ≠ 0 :=
        mul_ne_zero (mul_ne_zero hq₃_La (pow_ne_zero n hq₁_La)) (pow_ne_zero d hq₂_La)
      have hβ_eq : β = (algebraMap ℚ La (q₃.eval a) * algebraMap ℚ La (q₁.eval a) ^ n *
          algebraMap ℚ La (q₂.eval a) ^ d)⁻¹ *
          aeval β ((∑ i : Fin n, ∑ j : Fin d,
            C (rPoly i j * q₁ ^ (n - i.val) * q₂ ^ (d - j.val)) * (P₁ ^ i.val * P₂ ^ j.val)).map
              (evalRingHom a)) := by
        rw [← h0, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
      rw [hβ_eq]
      have hrat_mem : ∀ r : ℚ, algebraMap ℚ La r ∈ M₀⟮y₀⟯ := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply ℚ M₀ La]
        exact IntermediateField.algebraMap_mem _ _
      refine mul_mem (inv_mem (mul_mem (mul_mem (hrat_mem _) (pow_mem (hrat_mem _) _))
        (pow_mem (hrat_mem _) _))) ?_
      rw [Polynomial.map_sum, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [Polynomial.map_sum, map_sum]
      refine sum_mem fun j _ ↦ ?_
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_mul, aeval_C,
        map_pow, hP₁a, hP₂a, mul_pow, coe_evalRingHom]
      have hα₀_mem : α₀ ∈ M₀⟮y₀⟯ := by
        rw [← hι_α]; exact IntermediateField.algebraMap_mem _ α
      exact mul_mem (mul_mem (mul_mem (hrat_mem _) (pow_mem (hrat_mem _) _))
        (pow_mem (hrat_mem _) _))
        (mul_mem (mul_mem (pow_mem (hrat_mem _) _) (pow_mem hα₀_mem _))
          (mul_mem (pow_mem (hrat_mem _) _)
            (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)))
    have hM₀y₀_top : M₀⟮y₀⟯ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hLa_β : ℚ⟮β⟯ = ⊤ := by
        rw [eq_top_iff]
        intro w _
        have hw : w = ∑ k : Fin pbLa.dim, pbLa.basis.repr w k • pbLa.basis k :=
          (pbLa.basis.sum_repr w).symm
        rw [hw]
        refine sum_mem fun k _ ↦ ?_
        rw [Algebra.smul_def, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
        exact mul_mem (IntermediateField.algebraMap_mem _ _)
          (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
      have hz : z ∈ ℚ⟮β⟯ := by rw [hLa_β]; trivial
      have hle : ℚ⟮β⟯ ≤ M₀⟮y₀⟯.restrictScalars ℚ :=
        IntermediateField.adjoin_simple_le_iff.mpr hβ_mem
      exact hle hz
    have hM₀_finrank : Module.finrank ℚ M₀ = n := by rw [pbM.finrank, hn_dim]
    have hLa_M₀_finrank : Module.finrank M₀ La = d := by
      have hmul := Module.finrank_mul_finrank ℚ M₀ La
      rw [hM₀_finrank, hLa_finrank] at hmul
      exact mul_left_cancel₀ (by omega : n ≠ 0) hmul
    have hy₀_aeval : aeval y₀ Fa = 0 := by
      rw [aeval_def, ← Polynomial.eval_map]; exact hFa_y₀
    have hy₀_int : IsIntegral M₀ y₀ := ⟨Fa, hFa_monic, hy₀_aeval⟩
    have hmin_deg : (minpoly M₀ y₀).natDegree = d := by
      rw [← IntermediateField.adjoin.finrank hy₀_int, hM₀y₀_top,
        IntermediateField.finrank_top', hLa_M₀_finrank]
    have hFa_eq_min : Fa = minpoly M₀ y₀ := by
      rcases minpoly.dvd M₀ y₀ hy₀_aeval with ⟨W, hW⟩
      have hW_ne : W ≠ 0 := fun h0 ↦ hFa_monic.ne_zero (by rw [hW, h0, mul_zero])
      have hW_deg : W.natDegree = 0 := by
        have hd := congrArg Polynomial.natDegree hW
        rw [hFa_deg, (minpoly.monic hy₀_int).natDegree_mul' hW_ne, hmin_deg] at hd
        omega
      have hW_lc : W.leadingCoeff = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hW
        rw [hFa_monic.leadingCoeff, leadingCoeff_mul, (minpoly.monic hy₀_int).leadingCoeff,
          one_mul] at hlc
        exact hlc.symm
      have hW_one : W = 1 := by
        rw [eq_C_of_natDegree_eq_zero hW_deg, show W.coeff 0 = W.leadingCoeff by
          rw [leadingCoeff, hW_deg], hW_lc, C_1]
      rw [hW, hW_one, mul_one]
    rw [hFa_eq_min]
    exact minpoly.irreducible hy₀_int

/-- **Hilbert's Irreducibility Theorem over Number Fields** (proved 100% under standard Lean
axioms): for any field `M` of characteristic zero that is finite-dimensional over `ℚ`, any monic
polynomial `F ∈ M[T][Y]` that is irreducible over `RatFunc M`, and any nonzero `Q ∈ M[T]`, there
exists a rational number `a : ℚ` with `Q.eval (algebraMap ℚ M a) ≠ 0` such that
`F(a, Y) ∈ M[Y]` is irreducible over `M`. -/
theorem exists_irreducible_eval_of_finiteDimensional_rat
    {M : Type u} [Field M] [CharZero M] [FiniteDimensional ℚ M]
    (F : M[X][Y]) (hF_monic : F.Monic)
    (hF_irr : Irreducible (F.map (algebraMap M[X] (RatFunc M))))
    (Q : M[X]) (hQ : Q ≠ 0) :
    ∃ a : ℚ, Q.eval (algebraMap ℚ M a) ≠ 0 ∧
      Irreducible (F.map (evalRingHom (algebraMap ℚ M a))) := by
  -- Reduce `M : Type u` to `AdjoinRoot (minpoly ℚ α) : Type 0` via the primitive element theorem
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element ℚ M
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  set m : Polynomial ℚ := minpoly ℚ α
  have hm_monic : m.Monic := minpoly.monic hα_int
  have hm_irr : Irreducible m := minpoly.irreducible hα_int
  let _ : Fact (Irreducible m) := ⟨hm_irr⟩
  let e : AdjoinRoot m ≃ₐ[ℚ] M :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int).trans
      ((IntermediateField.equivOfEq hα_top).trans IntermediateField.topEquiv)
  let F₀ : (AdjoinRoot m)[X][Y] := F.map (Polynomial.mapRingHom e.symm.toRingHom)
  let Q₀ : (AdjoinRoot m)[X] := Q.map e.symm.toRingHom
  have hF₀_monic : F₀.Monic := hF_monic.map _
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    apply hQ
    apply Polynomial.map_injective e.symm.toRingHom e.symm.injective
    exact h0.trans (Polynomial.map_zero _).symm
  -- Transfer irreducibility from `RatFunc M` to `RatFunc (AdjoinRoot m)`
  have hF₀_irr : Irreducible (F₀.map (algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m)))) := by
    let ePoly : M[X] ≃+* (AdjoinRoot m)[X] := Polynomial.mapEquiv e.symm.toRingEquiv
    have hmem : ∀ y : nonZeroDivisors M[X],
        IsUnit (((algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))).comp
          ePoly.toRingHom) y) := fun y ↦
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        ((map_ne_zero_iff ePoly.toRingHom ePoly.injective).mpr
            (nonZeroDivisors.ne_zero y.property)))
    have hmem' : ∀ y : nonZeroDivisors (AdjoinRoot m)[X],
        IsUnit (((algebraMap M[X] (RatFunc M)).comp ePoly.symm.toRingHom) y) := fun y ↦
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        ((map_ne_zero_iff ePoly.symm.toRingHom ePoly.symm.injective).mpr
          (nonZeroDivisors.ne_zero y.property)))
    let fRF : RatFunc M →+* RatFunc (AdjoinRoot m) := IsLocalization.lift hmem
    let gRF : RatFunc (AdjoinRoot m) →+* RatFunc M := IsLocalization.lift hmem'
    have hfg : fRF.comp gRF = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (AdjoinRoot m)[X])
      apply RingHom.ext; intro p
      simp [fRF, gRF, IsLocalization.lift_eq]
    have hgf : gRF.comp fRF = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors M[X])
      apply RingHom.ext; intro p
      simp [fRF, gRF, IsLocalization.lift_eq]
    let eRF : RatFunc M ≃+* RatFunc (AdjoinRoot m) := RingEquiv.ofRingHom fRF gRF hfg hgf
    have hcomm : eRF.toRingHom.comp (algebraMap M[X] (RatFunc M)) =
        (algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))).comp
          (Polynomial.mapRingHom e.symm.toRingHom) :=
      RingHom.ext fun p ↦ IsLocalization.lift_eq hmem p
    have hmap : F₀.map (algebraMap (AdjoinRoot m)[X] (RatFunc (AdjoinRoot m))) =
        (F.map (algebraMap M[X] (RatFunc M))).map eRF.toRingHom := by
      dsimp only [F₀]
      rw [Polynomial.map_map, Polynomial.map_map, hcomm]
    rw [hmap]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eRF).toMulEquiv).mpr hF_irr
  obtain ⟨a, hQa, hFa_irr⟩ :=
    exists_irreducible_eval_adjoinRoot hm_monic F₀ hF₀_monic hF₀_irr Q₀ hQ₀_ne
  refine ⟨a, ?_, ?_⟩
  · intro h0
    apply hQa
    have h1 : Q₀.eval (algebraMap ℚ (AdjoinRoot m) a) =
        e.symm.toRingHom (Q.eval (algebraMap ℚ M a)) := by
      dsimp only [Q₀]
      rw [show algebraMap ℚ (AdjoinRoot m) a = e.symm.toRingHom (algebraMap ℚ M a) from
          (e.symm.commutes a).symm,
        Polynomial.eval_map_apply]
    rw [h1, h0, map_zero]
  · have hFa_eq : F₀.map (evalRingHom (algebraMap ℚ (AdjoinRoot m) a)) =
        (F.map (evalRingHom (algebraMap ℚ M a))).map e.symm.toRingHom := by
      dsimp only [F₀]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      refine RingHom.ext fun p ↦ ?_
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, coe_evalRingHom,
        show algebraMap ℚ (AdjoinRoot m) a = e.symm.toRingHom (algebraMap ℚ M a) from
          (e.symm.commutes a).symm,
        Polynomial.eval_map_apply]
    rw [hFa_eq] at hFa_irr
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv e.symm.toRingEquiv).toMulEquiv).mp hFa_irr

end NumberFieldLift

end PaperLib.FieldTheory.Galois
