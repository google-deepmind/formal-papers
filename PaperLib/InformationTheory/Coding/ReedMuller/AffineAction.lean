module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.FieldTheory.Finite.Basic

/-!
# Reed–Muller Euclidean Duality, Homogeneous Pairing, and Affine Group Actions

This module establishes finite-field power sums and monomial biorthogonality, Euclidean duality of
generalized $q$-ary Reed–Muller codes $\mathcal{R}_q(r, n)$, the non-degenerate descended bilinear
pairing between complementary homogeneous quotients $H_q(r, n)$ and $H_q(r', n)$
($r + r' = n(q - 1)$), the affine general linear group $\mathrm{AGL}(n, F) \le
\mathrm{GL}(n + 1, F)$ and its right-row affine action, the induced representations of
$\mathrm{AGL}(n, F)$ and $\mathrm{GL}(n, F)$ on $\mathcal{R}_q(r, n)$ and $H_q(r, n)$, triviality
of pure translations on $H_q(r, n)$, contragredient pairing invariance, and concrete witnesses over
$\mathbb{F}_2$ and $\mathbb{F}_3$.

## Main declarations

* `TauCeti.sum_pow_finiteField`, `TauCeti.sum_monomialFun_eq_prod`,
  `TauCeti.dotProduct_monomialFun_eq_zero_of_sum_lt`, `TauCeti.dotProduct_monomialFun_complement`.
* `TauCeti.euclideanDual_reedMullerCode`, `TauCeti.reedMullerPairing`,
  `TauCeti.reedMullerPairing_mk_mk`, `TauCeti.reedMullerPairing_basis_dualBasis`,
  `TauCeti.reedMullerQuotientBasis_repr_eq_reedMullerPairing`,
  `TauCeti.reedMullerQuotientDualBasis_repr_eq_reedMullerPairing`,
  `TauCeti.eq_zero_of_reedMullerPairing_eq_zero_left`,
  `TauCeti.eq_zero_of_reedMullerPairing_eq_zero_right`.
* `TauCeti.affineGeneralLinearGroup`, `TauCeti.affineGeneralLinearGroup_def`,
  `TauCeti.mem_affineGeneralLinearGroup_iff`, `TauCeti.aglOfBlock`, `TauCeti.aglLinearPartHom`,
  `TauCeti.aglTranslationVec`, `TauCeti.glToAGLHom`, `TauCeti.aglPureTranslation`,
  `TauCeti.aglOfBlock_aglLinearPartHom_aglTranslationVec`,
  `TauCeti.glToAGLHom_aglLinearPartHom_mul_aglPureTranslation`, `TauCeti.aglActVec`,
  `TauCeti.aglActVec_mul`, `TauCeti.aglActVec_bijective`.
* `TauCeti.aglFuncRep`, `TauCeti.glFuncRep`, `TauCeti.dotProduct_aglFuncRep_left`,
  `TauCeti.dotProduct_glFuncRep_left`, `TauCeti.aglFuncRep_evalFuncLinearMap`,
  `TauCeti.glFuncRep_evalFuncLinearMap`, `TauCeti.totalDegree_aeval_affine_le`,
  `TauCeti.totalDegree_aeval_linear_le`, `TauCeti.aglFuncRep_mem_reedMullerCode`,
  `TauCeti.glFuncRep_mem_reedMullerCode`, `TauCeti.aglReedMullerSubrep`,
  `TauCeti.aglReedMullerSubrep_def`, `TauCeti.coe_aglReedMullerSubrep`,
  `TauCeti.aglReedMullerSubrep_mono`, `TauCeti.aglReedMullerRep`, `TauCeti.glReedMullerRep`.
* `TauCeti.aglReedMullerQuotientRep`, `TauCeti.aglReedMullerQuotientRep_apply_mk`,
  `TauCeti.aglReedMullerQuotientRep_pureTranslation`,
  `TauCeti.aglReedMullerQuotientRep_pureTranslation_apply`, `TauCeti.glReedMullerQuotientRep`,
  `TauCeti.glReedMullerQuotientRep_apply_mk`,
  `TauCeti.aglReedMullerQuotientRep_eq_glReedMullerQuotientRep`,
  `TauCeti.subrepresentationAglQuotientOrderIsoGl`,
  `TauCeti.subrepresentationAglQuotientOrderIsoGl_toSubmodule`,
  `TauCeti.subrepresentationAglQuotientOrderIsoGl_symm_toSubmodule`,
  `TauCeti.subrepresentationAglQuotientOrderIsoIcc`,
  `TauCeti.subrepresentationAglQuotientOrderIsoIcc_toSubmodule`,
  `TauCeti.subrepresentationAglQuotientOrderIsoIcc_symm_toSubmodule`,
  `TauCeti.subrepresentationGlQuotientOrderIsoIcc`,
  `TauCeti.subrepresentationGlQuotientOrderIsoIcc_toSubmodule`,
  `TauCeti.subrepresentationGlQuotientOrderIsoIcc_symm_toSubmodule`,
  `TauCeti.glReedMullerQuotientRep_mk_eval`, `TauCeti.glReedMullerQuotientRep_monomial`,
  `TauCeti.reedMullerPairing_aglReedMullerQuotientRep_left`,
  `TauCeti.reedMullerPairing_glReedMullerQuotientRep_left`.
* `TauCeti.euclideanDual_reedMullerCode_zmod_two_one_two`,
  `TauCeti.finrank_reedMullerQuotient_zmod_three_two_two`,
  `TauCeti.nontrivial_reedMullerQuotient_zmod_three_two_two`,
  `TauCeti.exists_reedMullerPairing_eq_one_zmod_three`.

## References

* Xiang-dong Hou, *Some Algebraic Questions about the Reed-Muller Code*, arXiv:2209.00169 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix MvPolynomial Submodule
open scoped BigOperators Matrix

namespace TauCeti

/-! ### 1. Finite-field power sums, Euclidean duality, and homogeneous pairing -/

/-- Over a finite commutative semiring $F$, summing `monomialFun F d` across $F^n$ factors into the
product of univariate power sums $\prod_{j = 0}^{n - 1} \sum_{a \in F} a^{d_j}$. -/
theorem sum_monomialFun_eq_prod (F : Type*) [CommSemiring F] [Fintype F] {n : ℕ} (d : Fin n → ℕ) :
    ∑ x : Fin n → F, monomialFun F d x = ∏ j : Fin n, ∑ a : F, a ^ d j := by
  simp only [monomialFun_apply]; exact (Fintype.prod_sum fun (j : Fin n) (a : F) ↦ a ^ d j).symm

section PairingAndDuality

variable (F : Type*) [Field F] [Fintype F]

/-- Sum of $k$-th powers over a finite field $F$: $\sum_{x \in F} x^k = -1$ if $k > 0$ and
$(|F| - 1) \mid k$, and $0$ otherwise. -/
theorem sum_pow_finiteField (k : ℕ) :
    ∑ x : F, x ^ k = if 0 < k ∧ (Fintype.card F - 1) ∣ k then -1 else 0 := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hmap : (Finset.univ : Finset Fˣ).map ⟨Units.val, Units.val_injective⟩ =
        (Finset.univ : Finset F) \ {0} := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hx ↦ ⟨Units.mk0 x hx, rfl⟩⟩
    have hsum : ∑ x : F, x ^ k = ∑ u : Fˣ, (u : F) ^ k := by
      rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk0,
        add_zero, ← hmap, Finset.sum_map]; rfl
    rw [hsum, FiniteField.sum_pow_units F k]; simp [Nat.pos_of_ne_zero hk0]

/-- If `∑ k, i k + ∑ k, j k < n * (Fintype.card F - 1)`, then `monomialFun F i` and
`monomialFun F j` are orthogonal under the standard dot product on `(Fin n → F) → F`. -/
theorem dotProduct_monomialFun_eq_zero_of_sum_lt {n : ℕ} {i j : Fin n → ℕ}
    (hlt : ∑ k, i k + ∑ k, j k < n * (Fintype.card F - 1)) :
    monomialFun F i ⬝ᵥ monomialFun F j = 0 := by
  have hex : ∃ k : Fin n, i k + j k < Fintype.card F - 1 := by
    by_contra hall; push Not at hall
    have hge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun k _ ↦ hall k
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hge; omega
  rcases hex with ⟨k₀, hk₀⟩
  have hdot : monomialFun F i ⬝ᵥ monomialFun F j = ∑ x : Fin n → F, monomialFun F (i + j) x :=
    Finset.sum_congr rfl fun x _ ↦ by simpa using (congrFun (monomialFun_add F i j) x).symm
  rw [hdot, sum_monomialFun_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) (FiniteField.sum_pow_lt_card_sub_one F _ hk₀)

/-- **Monomial biorthogonality on homogeneous shells**: for `i, j ∈ reducedExponentsOfSum |F| n r`,
pairing `monomialFun F i` against `(-1)^n • monomialFun F (complementExponent |F| j)` gives
`if i = j then 1 else 0`. -/
theorem dotProduct_monomialFun_complement {n r : ℕ} {i j : Fin n → ℕ}
    (hi : i ∈ reducedExponentsOfSum (Fintype.card F) n r)
    (hj : j ∈ reducedExponentsOfSum (Fintype.card F) n r) :
    monomialFun F i ⬝ᵥ ((-1 : F) ^ n • monomialFun F (complementExponent (Fintype.card F) j)) =
      if i = j then 1 else 0 := by
  have hrewrite :
      monomialFun F i ⬝ᵥ ((-1 : F) ^ n • monomialFun F (complementExponent (Fintype.card F) j)) =
        (-1 : F) ^ n *
          ∑ x : Fin n → F, monomialFun F (i + complementExponent (Fintype.card F) j) x := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul := congrFun (monomialFun_add F i (complementExponent (Fintype.card F) j)) x
    simp only [Pi.mul_apply] at hmul; rw [hmul]; ring
  rw [hrewrite, sum_monomialFun_eq_prod]
  rcases mem_reducedExponentsOfSum_iff.mp hi with ⟨hilt, hisum⟩
  rcases mem_reducedExponentsOfSum_iff.mp hj with ⟨hjlt, hjsum⟩
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    have hprod : (∏ k : Fin n, ∑ a : F, a ^ (i + complementExponent (Fintype.card F) i) k) =
        (-1 : F) ^ n := (Finset.prod_congr rfl (g := fun _ ↦ (-1 : F)) fun k _ ↦ by
      have hk : (i + complementExponent (Fintype.card F) i) k = Fintype.card F - 1 := by
        have := hilt k; simp only [Pi.add_apply, complementExponent_apply]; omega
      rw [hk, sum_pow_finiteField]; simp [show 0 < Fintype.card F - 1 by omega]).trans (by simp)
    rw [hprod, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · rw [ite_eq_right hij]
    have hex_lt : ∃ k : Fin n, i k < j k := by
      by_contra hall; push Not at hall
      have hex_gt : ∃ k : Fin n, j k < i k := by
        by_contra hall'; push Not at hall'
        exact hij (funext fun k ↦ le_antisymm (hall' k) (hall k))
      rcases hex_gt with ⟨k₀, hk₀⟩
      have := Finset.sum_lt_sum (fun k _ ↦ hall k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩; omega
    rcases hex_lt with ⟨k₀, hk₀⟩
    have hprod0 : (∏ k : Fin n, ∑ a : F, a ^ (i + complementExponent (Fintype.card F) j) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k₀) (FiniteField.sum_pow_lt_card_sub_one F _
        (by have := hjlt k₀; simp only [Pi.add_apply, complementExponent_apply]; omega))
    rw [hprod0, mul_zero]

private lemma card_reducedExponents_add_compl {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (r : ℤ) :
    #((reducedExponents q n).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) +
      #((reducedExponents q n).filter fun i ↦ (∑ j, i j : ℤ) ≤ (n * (q - 1) : ℤ) - 1 - r) =
      #(reducedExponents q n) := by
  rw [← Finset.card_filter_add_card_filter_not (s := reducedExponents q n)
    (p := fun i ↦ (∑ j, i j : ℤ) ≤ r)]; congr 1
  have hsum_compl : ∀ i ∈ reducedExponents q n,
      (∑ j : Fin n, (complementExponent q i j : ℤ)) + ∑ j : Fin n, (i j : ℤ) =
        (n * (q - 1) : ℤ) := fun i hi_red ↦ by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (complementExponent q i j : ℤ) + (i j : ℤ) = (q : ℤ) - 1 := fun j _ ↦ by
      have := mem_reducedExponents_iff.mp hi_red j; rw [complementExponent_apply]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  refine Finset.card_bij (fun i _ ↦ complementExponent q i) (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun i hi ↦ ?_)
  · rcases Finset.mem_filter.mp hi with ⟨hi_red, _⟩; have := hsum_compl i hi_red
    exact Finset.mem_filter.mpr ⟨complementExponent_mem_reducedExponents hq i, by omega⟩
  · rw [← complementExponent_complementExponent (Finset.mem_filter.mp hi₁).1, heq,
      complementExponent_complementExponent (Finset.mem_filter.mp hi₂).1]
  · rcases Finset.mem_filter.mp hi with ⟨hi_red, _⟩; have := hsum_compl i hi_red
    exact ⟨complementExponent q i,
      Finset.mem_filter.mpr ⟨complementExponent_mem_reducedExponents hq i, by omega⟩,
      complementExponent_complementExponent hi_red⟩

/-- **Euclidean duality of generalized Reed–Muller codes**: for every $r \in \mathbb{Z}$ and
$n \in \mathbb{N}$ over a finite field $F$ ($q = |F|$), the Euclidean dual of $\mathcal{R}_q(r, n)$
is $\mathcal{R}_q(n(q - 1) - 1 - r, n)$. -/
@[simp] theorem euclideanDual_reedMullerCode (r : ℤ) (n : ℕ) :
    Submodule.euclideanDual (reedMullerCode F r n) =
      reedMullerCode F ((n * (Fintype.card F - 1) : ℤ) - 1 - r) n := by
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hle : reedMullerCode F ((n * (Fintype.card F - 1) : ℤ) - 1 - r) n ≤
      Submodule.euclideanDual (reedMullerCode F r n) := by
    rw [reedMullerCode_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, reedMullerCode_def, Submodule.mem_euclideanDual_span]
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨_, hisum⟩
    rcases mem_reducedExponentsLE_iff.mp hj with ⟨_, hjsum⟩
    rw [← Nat.cast_sum] at hisum hjsum; refine dotProduct_monomialFun_eq_zero_of_sum_lt F ?_
    have hcast : ((n * (Fintype.card F - 1) : ℕ) : ℤ) = (n * (Fintype.card F - 1) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]
    omega
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (reedMullerCode F r n)
  have hsum_dim := card_reducedExponents_add_compl hpos n r; rw [card_reducedExponents] at hsum_dim
  have hcard_pi : Fintype.card (Fin n → F) = Fintype.card F ^ n := by simp
  rw [finrank_reedMullerCode, hcard_pi] at hdual_dim; rw [finrank_reedMullerCode]; omega

/-- Standard dot-product bilinear pairing descended to `reedMullerQuotient F r n` and
`reedMullerQuotient F r' n` when `r + r' = n * (Fintype.card F - 1)`. -/
def reedMullerPairing {r r' n : ℕ} (hrr' : r + r' = n * (Fintype.card F - 1)) :
    reedMullerQuotient F r n →ₗ[F] reedMullerQuotient F r' n →ₗ[F] F := by
  let S := Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n)
  let S' := Submodule.comap (reedMullerCode F (r' : ℤ) n).subtype
    (reedMullerCode F ((r' : ℤ) - 1) n)
  have hrr'_int : (r : ℤ) + (r' : ℤ) = (n * (Fintype.card F - 1) : ℤ) := by
    have h1 := congrArg (Nat.cast : ℕ → ℤ) hrr'
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
  let step1 : reedMullerCode F (r : ℤ) n →ₗ[F] (reedMullerQuotient F r' n →ₗ[F] F) :=
    { toFun := fun x ↦ S'.liftQ ((dotProductBilin F F x.val).domRestrict
          (reedMullerCode F (r' : ℤ) n)) fun y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, dotProductBilin_apply_apply]
        have hle : reedMullerCode F ((r' : ℤ) - 1) n ≤
            Submodule.euclideanDual (reedMullerCode F (r : ℤ) n) := by
          rw [euclideanDual_reedMullerCode]; exact reedMullerCode_mono F (by omega) n
        exact Submodule.mem_euclideanDual.mp (hle hy) x.val x.property
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective S' q; simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective S' q; simp }
  refine S.liftQ step1 fun x hx ↦ LinearMap.ext fun q ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S' q
  simp only [LinearMap.zero_apply, step1, LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply,
    LinearMap.domRestrict_apply, dotProductBilin_apply_apply]
  have hle : reedMullerCode F ((r : ℤ) - 1) n ≤
      Submodule.euclideanDual (reedMullerCode F (r' : ℤ) n) := by
    rw [euclideanDual_reedMullerCode]; exact reedMullerCode_mono F (by omega) n
  exact Submodule.mem_euclideanDual'.mp (hle hx) y.val y.property

@[simp, grind =] theorem reedMullerPairing_mk_mk {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) (x : reedMullerCode F (r : ℤ) n)
    (y : reedMullerCode F (r' : ℤ) n) :
    reedMullerPairing F hrr' (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = x.val ⬝ᵥ y.val :=
  (rfl)

/-- `reedMullerPairing F hrr'` pairs `reedMullerQuotientBasis F r n` and
`reedMullerQuotientDualBasis F hrr'` into the identity matrix `if i = j then 1 else 0`. -/
theorem reedMullerPairing_basis_dualBasis {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1))
    (i j : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r}) :
    reedMullerPairing F hrr' (reedMullerQuotientBasis F r n i)
        (reedMullerQuotientDualBasis F hrr' j) = if i = j then 1 else 0 := by
  rw [reedMullerQuotientBasis_apply, reedMullerQuotientDualBasis_apply, map_smul,
    reedMullerQuotientMonomial_def, reedMullerQuotientMonomial_def, reedMullerPairing_mk_mk,
    ← dotProduct_smul, dotProduct_monomialFun_complement F i.property j.property]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, show i.val ≠ j.val from fun h ↦ hij (Subtype.ext h)]

/-- Coordinates of `u : reedMullerQuotient F r n` in `reedMullerQuotientBasis F r n` are extracted
by pairing against `reedMullerQuotientDualBasis F hrr'`. -/
theorem reedMullerQuotientBasis_repr_eq_reedMullerPairing {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) (u : reedMullerQuotient F r n)
    (j : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r}) :
    (reedMullerQuotientBasis F r n).repr u j =
      reedMullerPairing F hrr' u (reedMullerQuotientDualBasis F hrr' j) := by
  conv_rhs => rw [← (reedMullerQuotientBasis F r n).sum_repr u]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    reedMullerPairing_basis_dualBasis, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_eq_single j (fun i hne ↦ by simp [hne]), ite_eq_left rfl]

/-- Coordinates of `v : reedMullerQuotient F r' n` in `reedMullerQuotientDualBasis F hrr'` are
extracted by pairing against `reedMullerQuotientBasis F r n`. -/
theorem reedMullerQuotientDualBasis_repr_eq_reedMullerPairing {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) (v : reedMullerQuotient F r' n)
    (i : {i // i ∈ reducedExponentsOfSum (Fintype.card F) n r}) :
    (reedMullerQuotientDualBasis F hrr').repr v i =
      reedMullerPairing F hrr' (reedMullerQuotientBasis F r n i) v := by
  conv_rhs => rw [← (reedMullerQuotientDualBasis F hrr').sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul, reedMullerPairing_basis_dualBasis, mul_ite, mul_one,
    mul_zero]
  rw [Fintype.sum_eq_single i (fun j hne ↦ by simp [Ne.symm hne]), ite_eq_left rfl]

/-- Left non-degeneracy of `reedMullerPairing`. -/
theorem eq_zero_of_reedMullerPairing_eq_zero_left {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) {u : reedMullerQuotient F r n}
    (hu : ∀ v : reedMullerQuotient F r' n, reedMullerPairing F hrr' u v = 0) : u = 0 := by
  refine (reedMullerQuotientBasis F r n).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero, zero_apply, reedMullerQuotientBasis_repr_eq_reedMullerPairing F hrr', hu]

/-- Right non-degeneracy of `reedMullerPairing`. -/
theorem eq_zero_of_reedMullerPairing_eq_zero_right {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) {v : reedMullerQuotient F r' n}
    (hv : ∀ u : reedMullerQuotient F r n, reedMullerPairing F hrr' u v = 0) : v = 0 := by
  refine (reedMullerQuotientDualBasis F hrr').repr.injective (Finsupp.ext fun i ↦ ?_)
  rw [map_zero, zero_apply, reedMullerQuotientDualBasis_repr_eq_reedMullerPairing F hrr',
    hv]

end PairingAndDuality

/-! ### 2. Affine general linear group and right-row affine action -/

section AffineGroup

private def aglRawMatrix {n : ℕ} {F : Type*} [Zero F] [One F]
    (A : Matrix (Fin n) (Fin n) F) (a : Fin n → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : F) (fun _ ↦ 0) i)
    (fun j' ↦ Fin.lastCases (a j') (fun i' ↦ A i' j') i) j

private lemma aglRawMatrix_last_col {n : ℕ} {F : Type*} [Zero F] [One F]
    (A : Matrix (Fin n) (Fin n) F) (a : Fin n → F) (i : Fin (n + 1)) :
    aglRawMatrix A a i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → F) i := by
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [aglRawMatrix, Fin.castSucc_ne_last]

private lemma aglRawMatrix_mul {n : ℕ} {F : Type*} [Semiring F]
    (A B : Matrix (Fin n) (Fin n) F) (a b : Fin n → F) :
    aglRawMatrix A a * aglRawMatrix B b = aglRawMatrix (A * B) (a ᵥ* B + b) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) i) j
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [aglRawMatrix]
  · simp [aglRawMatrix, Matrix.vecMul, dotProduct]
  · simp [aglRawMatrix, Matrix.mul_apply]

private lemma aglRawMatrix_one {n : ℕ} {F : Type*} [Semiring F] :
    aglRawMatrix (1 : Matrix (Fin n) (Fin n) F) (0 : Fin n → F) = 1 := by
  ext i j; refine Fin.lastCases ?_ (fun j' ↦ Fin.lastCases ?_ (fun _ ↦ ?_) i) j
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [aglRawMatrix, Fin.castSucc_ne_last]
  · simp [aglRawMatrix, (Fin.castSucc_ne_last j').symm]
  · simp [aglRawMatrix, Matrix.one_apply]

/-- The **affine general linear group** $\mathrm{AGL}(n, F)$, realized as the subgroup of
`GL (Fin (n + 1)) F` of invertible matrices whose last column is `Pi.single (Fin.last n) 1`. -/
def affineGeneralLinearGroup (n : ℕ) (F : Type*) [Ring F] : Subgroup (GL (Fin (n + 1)) F) where
  carrier := {M : GL (Fin (n + 1)) F | ∀ i : Fin (n + 1),
    M.val i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → F) i}
  one_mem' i := by
    refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Units.val_one, Fin.castSucc_ne_last]
  mul_mem' {M N} hM hN i := by
    change (M.val * N.val) i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → F) i
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hN0 : ∀ k : Fin n, N.val k.castSucc (Fin.last n) = 0 := fun k ↦ by
      simpa [Fin.castSucc_ne_last] using hN k.castSucc
    have hN1 : N.val (Fin.last n) (Fin.last n) = 1 := by simpa using hN (Fin.last n)
    simp [hN0, hN1, hM i]
  inv_mem' {M} hM i := by
    have hentry := congrFun (congrFun M.inv_mul i) (Fin.last n)
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hentry
    have hM0 : ∀ k : Fin n, M.val k.castSucc (Fin.last n) = 0 := fun k ↦ by
      simpa [Fin.castSucc_ne_last] using hM k.castSucc
    have hM1 : M.val (Fin.last n) (Fin.last n) = 1 := by simpa using hM (Fin.last n)
    simp only [hM0, hM1, mul_zero, sum_const_zero, zero_add, mul_one] at hentry
    rw [hentry]; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [Fin.castSucc_ne_last]

/-- Carrier formula for `TauCeti.affineGeneralLinearGroup`. -/
theorem affineGeneralLinearGroup_def (n : ℕ) (F : Type*) [Ring F] :
    (affineGeneralLinearGroup n F : Set (GL (Fin (n + 1)) F)) = {M : GL (Fin (n + 1)) F |
      ∀ i : Fin (n + 1), M.val i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → F) i} :=
  (rfl)

variable {n : ℕ} {F : Type*} [Ring F]

@[simp, grind =] theorem mem_affineGeneralLinearGroup_iff {M : GL (Fin (n + 1)) F} :
    M ∈ affineGeneralLinearGroup n F ↔ ∀ i : Fin (n + 1),
      M.val i (Fin.last n) = (Pi.single (Fin.last n) 1 : Fin (n + 1) → F) i := (Iff.rfl)

private lemma agl_castSucc_last_eq_zero (σ : affineGeneralLinearGroup n F) (i : Fin n) :
    σ.val.val i.castSucc (Fin.last n) = 0 := by
  simpa [Fin.castSucc_ne_last] using mem_affineGeneralLinearGroup_iff.mp σ.property i.castSucc

private lemma agl_last_last_eq_one (σ : affineGeneralLinearGroup n F) :
    σ.val.val (Fin.last n) (Fin.last n) = 1 := by
  simpa using mem_affineGeneralLinearGroup_iff.mp σ.property (Fin.last n)

/-- Construct an element of `affineGeneralLinearGroup n F` from its upper-left invertible block
`A : GL (Fin n) F` and bottom-left translation row `a : Fin n → F`. -/
def aglOfBlock (A : GL (Fin n) F) (a : Fin n → F) : affineGeneralLinearGroup n F :=
  ⟨⟨aglRawMatrix A.val a, aglRawMatrix (A⁻¹).val (-(a ᵥ* (A⁻¹).val)),
    by rw [aglRawMatrix_mul, A.mul_inv, add_neg_cancel, aglRawMatrix_one],
    by rw [aglRawMatrix_mul, A.inv_mul, Matrix.neg_vecMul, Matrix.vecMul_vecMul, A.inv_mul,
        Matrix.vecMul_one, neg_add_cancel, aglRawMatrix_one]⟩,
    aglRawMatrix_last_col _ _⟩

@[simp] theorem aglOfBlock_one_zero : aglOfBlock (1 : GL (Fin n) F) (0 : Fin n → F) = 1 :=
  Subtype.ext <| Units.ext aglRawMatrix_one

/-- Semidirect block-multiplication law for `aglOfBlock`. -/
theorem aglOfBlock_mul (A B : GL (Fin n) F) (a b : Fin n → F) :
    aglOfBlock A a * aglOfBlock B b = aglOfBlock (A * B) (a ᵥ* B.val + b) :=
  Subtype.ext <| Units.ext (aglRawMatrix_mul A.val B.val a b)

/-- Explicit block-inverse formula for `aglOfBlock`. -/
theorem aglOfBlock_inv (A : GL (Fin n) F) (a : Fin n → F) :
    (aglOfBlock A a)⁻¹ = aglOfBlock A⁻¹ (-(a ᵥ* (A⁻¹).val)) := Subtype.ext <| Units.ext rfl

private def aglLinearPart (σ : affineGeneralLinearGroup n F) : GL (Fin n) F where
  val := Matrix.of fun i j ↦ σ.val.val i.castSucc j.castSucc
  inv := Matrix.of fun i j ↦ (σ⁻¹).val.val i.castSucc j.castSucc
  val_inv := by
    ext i j; have hentry := congrFun (congrFun σ.val.mul_inv i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, agl_castSucc_last_eq_zero σ i, zero_mul,
      add_zero] at hentry
    simpa [Matrix.mul_apply, Matrix.one_apply] using hentry
  inv_val := by
    ext i j
    have hmul : (σ⁻¹).val.val * σ.val.val = 1 := by rw [Subgroup.coe_inv]; exact σ.val.inv_mul
    have hentry := congrFun (congrFun hmul i.castSucc) j.castSucc
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, agl_castSucc_last_eq_zero σ⁻¹ i, zero_mul,
      add_zero] at hentry
    simpa [Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Group homomorphism `AGL(n, F) →* GL(n, F)` extracting the upper-left `n × n` linear part. -/
def aglLinearPartHom : affineGeneralLinearGroup n F →* GL (Fin n) F where
  toFun := aglLinearPart
  map_one' := by ext i j; simp [aglLinearPart, Units.val_one, Matrix.one_apply]
  map_mul' σ τ := by
    ext i j
    change (σ.val.val * τ.val.val) i.castSucc j.castSucc =
      ((aglLinearPart σ).val * (aglLinearPart τ).val) i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, agl_castSucc_last_eq_zero σ i, zero_mul, add_zero,
      Matrix.mul_apply]; rfl

@[simp, grind =] theorem aglLinearPartHom_apply (σ : affineGeneralLinearGroup n F) (i j : Fin n) :
    (aglLinearPartHom σ).val i j = σ.val.val i.castSucc j.castSucc := (rfl)

@[simp] theorem aglLinearPartHom_ofBlock (A : GL (Fin n) F) (a : Fin n → F) :
    aglLinearPartHom (aglOfBlock A a) = A := by ext i j; simp [aglOfBlock, aglRawMatrix]

/-- Extract the bottom-left translation vector `a : Fin n → F` of `σ ∈ AGL(n, F)`. -/
def aglTranslationVec (σ : affineGeneralLinearGroup n F) : Fin n → F :=
  fun j ↦ σ.val.val (Fin.last n) j.castSucc

/-- Definitional formula for `TauCeti.aglTranslationVec`. -/
theorem aglTranslationVec_def (σ : affineGeneralLinearGroup n F) :
    aglTranslationVec σ = fun j ↦ σ.val.val (Fin.last n) j.castSucc := (rfl)

@[simp, grind =] theorem aglTranslationVec_apply (σ : affineGeneralLinearGroup n F) (j : Fin n) :
    aglTranslationVec σ j = σ.val.val (Fin.last n) j.castSucc := (rfl)

@[simp] theorem aglTranslationVec_one : aglTranslationVec (1 : affineGeneralLinearGroup n F) = 0 :=
  by
    ext j; change (1 : GL (Fin (n + 1)) F).val (Fin.last n) j.castSucc = 0
    simp [Units.val_one, (Fin.castSucc_ne_last j).symm]

@[simp] theorem aglTranslationVec_mul (σ τ : affineGeneralLinearGroup n F) :
    aglTranslationVec (σ * τ) =
      aglTranslationVec σ ᵥ* (aglLinearPartHom τ).val + aglTranslationVec τ := by
  ext j; change (σ.val.val * τ.val.val) (Fin.last n) j.castSucc = _
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, agl_last_last_eq_one σ, one_mul]; rfl

@[simp] theorem aglTranslationVec_ofBlock (A : GL (Fin n) F) (a : Fin n → F) :
    aglTranslationVec (aglOfBlock A a) = a := by ext j; simp [aglOfBlock, aglRawMatrix]

/-- Every `σ ∈ affineGeneralLinearGroup n F` is reconstructed via `aglOfBlock`. -/
@[simp] theorem aglOfBlock_aglLinearPartHom_aglTranslationVec (σ : affineGeneralLinearGroup n F) :
    aglOfBlock (aglLinearPartHom σ) (aglTranslationVec σ) = σ := by
  refine Subtype.ext <| Units.ext <| Matrix.ext fun i j ↦ Fin.lastCases ?_ (fun _ ↦ ?_) j
  · change aglRawMatrix (aglLinearPartHom σ).val (aglTranslationVec σ) i (Fin.last n) = _
    rw [aglRawMatrix_last_col, mem_affineGeneralLinearGroup_iff.mp σ.property i]
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [aglOfBlock, aglRawMatrix]

/-- Canonical group embedding `ι : GL(n, F) →* AGL(n, F)` sending `A` to `aglOfBlock A 0`. -/
def glToAGLHom : GL (Fin n) F →* affineGeneralLinearGroup n F where
  toFun A := aglOfBlock A 0
  map_one' := aglOfBlock_one_zero
  map_mul' _ _ := by rw [aglOfBlock_mul, Matrix.zero_vecMul, zero_add]

theorem glToAGLHom_apply (A : GL (Fin n) F) : glToAGLHom A = aglOfBlock A 0 := (rfl)

@[simp] theorem aglLinearPartHom_glToAGLHom (A : GL (Fin n) F) :
    aglLinearPartHom (glToAGLHom A) = A := aglLinearPartHom_ofBlock A 0

@[simp] theorem aglTranslationVec_glToAGLHom (A : GL (Fin n) F) :
    aglTranslationVec (glToAGLHom A) = 0 := aglTranslationVec_ofBlock A 0

/-- Pure translation element `τ_a = aglOfBlock 1 a ∈ affineGeneralLinearGroup n F`. -/
def aglPureTranslation (a : Fin n → F) : affineGeneralLinearGroup n F := aglOfBlock 1 a

/-- Definitional formula for `TauCeti.aglPureTranslation`. -/
theorem aglPureTranslation_def (a : Fin n → F) : aglPureTranslation a = aglOfBlock 1 a := (rfl)

@[simp] theorem aglPureTranslation_zero : aglPureTranslation (0 : Fin n → F) = 1 :=
  aglOfBlock_one_zero

/-- Additive-to-multiplicative homomorphism law for `aglPureTranslation`. -/
theorem aglPureTranslation_add (a b : Fin n → F) :
    aglPureTranslation (a + b) = aglPureTranslation a * aglPureTranslation b := by
  rw [aglPureTranslation_def, aglPureTranslation_def, aglPureTranslation_def, aglOfBlock_mul,
    mul_one, Units.val_one, Matrix.vecMul_one]

@[simp] theorem aglPureTranslation_inv (a : Fin n → F) :
    (aglPureTranslation a)⁻¹ = aglPureTranslation (-a) := by
  rw [aglPureTranslation_def, aglOfBlock_inv, inv_one, Units.val_one, Matrix.vecMul_one,
    aglPureTranslation_def]

@[simp] theorem aglLinearPartHom_pureTranslation (a : Fin n → F) :
    aglLinearPartHom (aglPureTranslation a) = 1 := aglLinearPartHom_ofBlock 1 a

@[simp] theorem aglTranslationVec_pureTranslation (a : Fin n → F) :
    aglTranslationVec (aglPureTranslation a) = a := aglTranslationVec_ofBlock 1 a

/-- Factoring `aglOfBlock A a` into `glToAGLHom A * aglPureTranslation a`. -/
theorem glToAGLHom_mul_aglPureTranslation (A : GL (Fin n) F) (a : Fin n → F) :
    glToAGLHom A * aglPureTranslation a = aglOfBlock A a := by
  rw [glToAGLHom_apply, aglPureTranslation_def, aglOfBlock_mul, mul_one, Matrix.zero_vecMul,
    zero_add]

/-- Canonical semidirect decomposition `σ = glToAGLHom (aglLinearPartHom σ) * aglPureTranslation
(aglTranslationVec σ)` in `affineGeneralLinearGroup n F`. -/
theorem glToAGLHom_aglLinearPartHom_mul_aglPureTranslation (σ : affineGeneralLinearGroup n F) :
    glToAGLHom (aglLinearPartHom σ) * aglPureTranslation (aglTranslationVec σ) = σ := by
  rw [glToAGLHom_mul_aglPureTranslation, aglOfBlock_aglLinearPartHom_aglTranslationVec]

/-- Right-row affine action `aglActVec σ x = x ᵥ* aglLinearPartHom σ + aglTranslationVec σ`. -/
def aglActVec (σ : affineGeneralLinearGroup n F) (x : Fin n → F) : Fin n → F :=
  x ᵥ* (aglLinearPartHom σ).val + aglTranslationVec σ

/-- Definitional formula for `TauCeti.aglActVec`. -/
theorem aglActVec_def (σ : affineGeneralLinearGroup n F) (x : Fin n → F) :
    aglActVec σ x = x ᵥ* (aglLinearPartHom σ).val + aglTranslationVec σ := (rfl)

@[simp] theorem aglActVec_one (x : Fin n → F) :
    aglActVec (1 : affineGeneralLinearGroup n F) x = x := by
  rw [aglActVec_def, map_one, Units.val_one, Matrix.vecMul_one, aglTranslationVec_one, add_zero]

/-- Contravariant composition law `aglActVec (σ * τ) x = aglActVec τ (aglActVec σ x)`. -/
theorem aglActVec_mul (σ τ : affineGeneralLinearGroup n F) (x : Fin n → F) :
    aglActVec (σ * τ) x = aglActVec τ (aglActVec σ x) := by
  simp only [aglActVec_def, map_mul, aglTranslationVec_mul, Units.val_mul, Matrix.add_vecMul,
    Matrix.vecMul_vecMul, add_assoc]

@[simp] theorem aglActVec_inv_apply (σ : affineGeneralLinearGroup n F) (x : Fin n → F) :
    aglActVec σ⁻¹ (aglActVec σ x) = x := by rw [← aglActVec_mul, mul_inv_cancel, aglActVec_one]

@[simp] theorem aglActVec_apply_inv (σ : affineGeneralLinearGroup n F) (x : Fin n → F) :
    aglActVec σ (aglActVec σ⁻¹ x) = x := by rw [← aglActVec_mul, inv_mul_cancel, aglActVec_one]

@[simp] theorem aglActVec_ofBlock (A : GL (Fin n) F) (a x : Fin n → F) :
    aglActVec (aglOfBlock A a) x = x ᵥ* A.val + a := by simp [aglActVec_def]

@[simp] theorem aglActVec_glToAGLHom (A : GL (Fin n) F) (x : Fin n → F) :
    aglActVec (glToAGLHom A) x = x ᵥ* A.val := by simp [aglActVec_def]

@[simp] theorem aglActVec_pureTranslation (a x : Fin n → F) :
    aglActVec (aglPureTranslation a) x = x + a := by
  rw [aglActVec_def, aglLinearPartHom_pureTranslation, Units.val_one, Matrix.vecMul_one,
    aglTranslationVec_pureTranslation]

/-- Every element `σ ∈ affineGeneralLinearGroup n F` acts bijectively on `Fin n → F`. -/
theorem aglActVec_bijective (σ : affineGeneralLinearGroup n F) :
    Function.Bijective (aglActVec σ) :=
  ⟨fun _ _ hxy ↦ by
      have h := congrArg (aglActVec σ⁻¹) hxy; rwa [aglActVec_inv_apply, aglActVec_inv_apply] at h,
    fun y ↦ ⟨aglActVec σ⁻¹ y, aglActVec_apply_inv σ y⟩⟩

end AffineGroup

/-! ### 3. Representations on function spaces, Reed–Muller codes, and homogeneous quotients -/

section FuncRepRing

variable (F : Type*) [Ring F] (n : ℕ)

/-- Covariant representation of `AGL(n, F)` on `(Fin n → F) → F` via `(σ · f)(x) = f(σ(x))`. -/
def aglFuncRep : Representation F (affineGeneralLinearGroup n F) ((Fin n → F) → F) where
  toFun σ :=
    { toFun := fun f x ↦ f (aglActVec σ x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' _ _ := by ext f x; simp [aglActVec_mul]

/-- Definitional formula for `TauCeti.aglFuncRep` on a group element. -/
theorem aglFuncRep_def (σ : affineGeneralLinearGroup n F) :
    aglFuncRep F n σ =
      { toFun := fun f x ↦ f (aglActVec σ x)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := (rfl)

@[simp, grind =] theorem aglFuncRep_apply (σ : affineGeneralLinearGroup n F) (f : (Fin n → F) → F)
    (x : Fin n → F) : aglFuncRep F n σ f x = f (aglActVec σ x) := (rfl)

/-- Covariant representation of `GL(n, F)` on `(Fin n → F) → F` via `(A · f)(x) = f(x ᵥ* A)`. -/
def glFuncRep : Representation F (GL (Fin n) F) ((Fin n → F) → F) where
  toFun A :=
    { toFun := fun f x ↦ f (x ᵥ* A.val), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp [Units.val_one]
  map_mul' _ _ := by ext f x; simp [Units.val_mul, Matrix.vecMul_vecMul]

/-- Definitional formula for `TauCeti.glFuncRep` on a group element. -/
theorem glFuncRep_def (A : GL (Fin n) F) :
    glFuncRep F n A =
      { toFun := fun f x ↦ f (x ᵥ* A.val)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := (rfl)

@[simp, grind =] theorem glFuncRep_apply (A : GL (Fin n) F) (f : (Fin n → F) → F) (x : Fin n → F) :
    glFuncRep F n A f x = f (x ᵥ* A.val) := (rfl)

@[simp] theorem aglFuncRep_glToAGLHom (A : GL (Fin n) F) :
    aglFuncRep F n (glToAGLHom A) = glFuncRep F n A := by ext f x; simp

end FuncRepRing

section PolyDegreeHelpers

private lemma totalDegree_X_le_one {F : Type*} [CommSemiring F] {n : ℕ} (k : Fin n) :
    (MvPolynomial.X k : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
  simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single k 1) (1 : F)

private lemma totalDegree_X_pow_le {F : Type*} [CommSemiring F] {n : ℕ} (k : Fin n) (m : ℕ) :
    ((MvPolynomial.X k : MvPolynomial (Fin n) F) ^ m).totalDegree ≤ m :=
  (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left m (totalDegree_X_le_one k))

private lemma zero_or_totalDegree_add_lt {F : Type*} [CommSemiring F] {n k : ℕ}
    {P Q : MvPolynomial (Fin n) F}
    (hP : P = 0 ∨ P.totalDegree < k) (hQ : Q = 0 ∨ Q.totalDegree < k) :
    P + Q = 0 ∨ (P + Q).totalDegree < k := by
  rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
  · exact Or.inl (add_zero 0)
  · exact Or.inr (by simpa using hQ)
  · exact Or.inr (by simpa using hP)
  · exact Or.inr ((MvPolynomial.totalDegree_add _ _).trans_lt (max_lt hP hQ))

private lemma zero_or_totalDegree_mul_lt {F : Type*} [CommSemiring F] {n a b : ℕ}
    {P Q : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ a) (hQ : Q = 0 ∨ Q.totalDegree < b) :
    P * Q = 0 ∨ (P * Q).totalDegree < a + b :=
  hQ.elim (fun h ↦ Or.inl (by simp [h])) fun h ↦
    Or.inr ((MvPolynomial.totalDegree_mul _ _).trans_lt (by omega))

private lemma exists_shift_prod_decomp {F : Type*} [CommSemiring F] {n : ℕ}
    (a : Fin n → F) (i : Fin n → ℕ) (s : Finset (Fin n)) :
    ∃ Q : MvPolynomial (Fin n) F,
      (∏ j ∈ s, (MvPolynomial.X j + MvPolynomial.C (a j)) ^ i j) =
        (∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ i j) + Q ∧
      (Q = 0 ∨ Q.totalDegree < ∑ j ∈ s, i j) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | cons j s _ ih =>
    obtain ⟨Qs, hQs_eq, hQs_deg⟩ := ih
    have hfac : ∃ R : MvPolynomial (Fin n) F,
        ((MvPolynomial.X j : MvPolynomial (Fin n) F) + MvPolynomial.C (a j)) ^ i j =
          MvPolynomial.X j ^ i j + R ∧ (R = 0 ∨ R.totalDegree < i j) := by
      by_cases hij0 : i j = 0
      · exact ⟨0, by simp [hij0], Or.inl rfl⟩
      · let R : MvPolynomial (Fin n) F := ∑ m ∈ Finset.range (i j),
          MvPolynomial.C (a j ^ (i j - m) * (Nat.choose (i j) m : F)) * MvPolynomial.X j ^ m
        have hexp : ((MvPolynomial.X j : MvPolynomial (Fin n) F) + MvPolynomial.C (a j)) ^ i j =
            MvPolynomial.X j ^ i j + R := by
          rw [add_pow, Finset.sum_range_succ, add_comm]
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by
            simp only [map_mul, map_pow, map_natCast]; ring
        refine ⟨R, hexp, Or.inr ?_⟩
        have hle : R.totalDegree ≤ i j - 1 := MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ by
          have := Finset.mem_range.mp hm; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (totalDegree_X_pow_le j m).trans (by omega)
        omega
    obtain ⟨R, hR_eq, hR_deg⟩ := hfac
    let P_s : MvPolynomial (Fin n) F := ∏ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin n) F) ^ i k
    have hPs_deg : P_s.totalDegree ≤ ∑ k ∈ s, i k := (MvPolynomial.totalDegree_finsetProd s _).trans
      (Finset.sum_le_sum fun k _ ↦ totalDegree_X_pow_le k (i k))
    have hLin_one :
        ((MvPolynomial.X j : MvPolynomial (Fin n) F) + MvPolynomial.C (a j)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one j) (by simp))
    have hLin_deg :
        (((MvPolynomial.X j : MvPolynomial (Fin n) F) + MvPolynomial.C (a j)) ^ i j).totalDegree ≤
          i j :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (i j) hLin_one)
    refine ⟨((MvPolynomial.X j + MvPolynomial.C (a j)) ^ i j) * Qs + P_s * R, ?_, ?_⟩
    · rw [Finset.prod_cons, Finset.prod_cons, hQs_eq, mul_add, hR_eq]; dsimp only [P_s]; ring
    · rw [Finset.sum_cons]
      refine zero_or_totalDegree_add_lt (zero_or_totalDegree_mul_lt hLin_deg hQs_deg) ?_
      rw [Nat.add_comm]; exact zero_or_totalDegree_mul_lt hPs_deg hR_deg

end PolyDegreeHelpers

section FuncRepCommRing

variable (F : Type*) [CommRing F]

/-- Adjointness of `aglFuncRep`: `(aglFuncRep F n σ f) ⬝ᵥ g = f ⬝ᵥ (aglFuncRep F n σ⁻¹ g)`. -/
theorem dotProduct_aglFuncRep_left [Fintype F] (n : ℕ)
    (σ : affineGeneralLinearGroup n F) (f g : (Fin n → F) → F) :
    aglFuncRep F n σ f ⬝ᵥ g = f ⬝ᵥ aglFuncRep F n σ⁻¹ g := by
  let e : (Fin n → F) ≃ (Fin n → F) :=
    ⟨aglActVec σ, aglActVec σ⁻¹, aglActVec_inv_apply σ, aglActVec_apply_inv σ⟩
  simp only [dotProduct, aglFuncRep_apply]; refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hx : aglActVec σ⁻¹ (e x) = x := e.symm_apply_apply x
  simp only [e, Equiv.coe_fn_mk] at hx ⊢; rw [hx]

/-- Adjointness of `glFuncRep`: `(glFuncRep F n A f) ⬝ᵥ g = f ⬝ᵥ (glFuncRep F n A⁻¹ g)`. -/
theorem dotProduct_glFuncRep_left [Fintype F] (n : ℕ)
    (A : GL (Fin n) F) (f g : (Fin n → F) → F) :
    glFuncRep F n A f ⬝ᵥ g = f ⬝ᵥ glFuncRep F n A⁻¹ g := by
  rw [← aglFuncRep_glToAGLHom F n A, ← aglFuncRep_glToAGLHom F n A⁻¹, map_inv]
  exact dotProduct_aglFuncRep_left F n (glToAGLHom A) f g

/-- Action of `aglFuncRep` on `evalFuncLinearMap F n P` via affine coordinate substitution. -/
theorem aglFuncRep_evalFuncLinearMap (n : ℕ)
    (σ : affineGeneralLinearGroup n F) (P : MvPolynomial (Fin n) F) :
    aglFuncRep F n σ (evalFuncLinearMap F n P) = evalFuncLinearMap F n
      (MvPolynomial.aeval (fun j ↦
        (∑ k : Fin n, MvPolynomial.C ((aglLinearPartHom σ).val k j) * MvPolynomial.X k) +
          MvPolynomial.C (aglTranslationVec σ j)) P) := by
  ext x; simp only [aglFuncRep_apply, evalFuncLinearMap_apply]
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ _ hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X, hp]
    congr 1; simp [aglActVec_def, Matrix.vecMul, dotProduct, mul_comm]

/-- Action of `glFuncRep` on `evalFuncLinearMap F n P` via linear coordinate substitution. -/
theorem glFuncRep_evalFuncLinearMap (n : ℕ) (A : GL (Fin n) F) (P : MvPolynomial (Fin n) F) :
    glFuncRep F n A (evalFuncLinearMap F n P) = evalFuncLinearMap F n
      (MvPolynomial.aeval (fun j ↦ ∑ k : Fin n, MvPolynomial.C (A.val k j) * MvPolynomial.X k) P) :=
  by rw [← aglFuncRep_glToAGLHom, aglFuncRep_evalFuncLinearMap]
     simp only [aglLinearPartHom_glToAGLHom, aglTranslationVec_glToAGLHom, Pi.zero_apply, map_zero,
       add_zero]

private lemma totalDegree_aeval_le_of_forall_le_one {n : ℕ}
    (L : Fin n → MvPolynomial (Fin n) F) (hL : ∀ j, (L j).totalDegree ≤ 1)
    (P : MvPolynomial (Fin n) F) : (MvPolynomial.aeval L P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod fun j e ↦ L j ^ e).totalDegree ≤ d.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (MvPolynomial.totalDegree_finsetProd d.support _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ (hL j))
  exact hprod.trans (MvPolynomial.le_totalDegree hd)

/-- Affine coordinate substitution does not increase `MvPolynomial.totalDegree`. -/
theorem totalDegree_aeval_affine_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (a : Fin n → F) (P : MvPolynomial (Fin n) F) :
    (MvPolynomial.aeval (fun j ↦ (∑ k : Fin n, MvPolynomial.C (A k j) * MvPolynomial.X k) +
      MvPolynomial.C (a j)) P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le_of_forall_le_one F _ (fun j ↦ ?_) P
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  exact MvPolynomial.totalDegree_finsetSum_le fun k _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by simpa using totalDegree_X_le_one k)

/-- Homogeneous linear coordinate substitution does not increase `MvPolynomial.totalDegree`. -/
theorem totalDegree_aeval_linear_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (P : MvPolynomial (Fin n) F) :
    (MvPolynomial.aeval (fun j ↦ ∑ k : Fin n, MvPolynomial.C (A k j) * MvPolynomial.X k)
      P).totalDegree ≤ P.totalDegree := by simpa using totalDegree_aeval_affine_le F A 0 P

end FuncRepCommRing

section ReedMullerRep

variable (F : Type*) [Field F] [Fintype F]

/-- Generalized Reed–Muller codes are invariant under `aglFuncRep`. -/
theorem aglFuncRep_mem_reedMullerCode {r : ℤ} {n : ℕ}
    (σ : affineGeneralLinearGroup n F) {f : (Fin n → F) → F} (hf : f ∈ reedMullerCode F r n) :
    aglFuncRep F n σ f ∈ reedMullerCode F r n := by
  by_cases hr : r < 0
  · rw [reedMullerCode_of_neg F hr n] at hf ⊢
    rw [(Submodule.mem_bot F).mp hf, map_zero]; exact Submodule.zero_mem _
  · lift r to ℕ using Int.not_lt.mp hr
    rw [reedMullerCode_def] at hf
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hf
    rintro _ ⟨i, hi, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨_, hisum⟩; rw [← Nat.cast_sum] at hisum
    let M : MvPolynomial (Fin n) F := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i) 1
    have hM_deg : M.totalDegree ≤ r := (MvPolynomial.totalDegree_monomial_le _ _).trans <| by
      rw [Finsupp.sum_fintype _ (fun _ ↦ id) (fun _ ↦ rfl)]; exact Int.ofNat_le.mp hisum
    have heval : evalFuncLinearMap F n M = monomialFun F i :=
      (evalFuncLinearMap_monomial_one F (Finsupp.equivFunOnFinite.symm i)).trans
        (congrArg (monomialFun F) (by ext; rfl))
    rw [← heval, aglFuncRep_evalFuncLinearMap]
    exact eval_mem_reedMullerCode_of_totalDegree_le F
      ((totalDegree_aeval_affine_le F _ _ M).trans hM_deg)

/-- Generalized Reed–Muller codes are invariant under `glFuncRep`. -/
theorem glFuncRep_mem_reedMullerCode {r : ℤ} {n : ℕ}
    (A : GL (Fin n) F) {f : (Fin n → F) → F} (hf : f ∈ reedMullerCode F r n) :
    glFuncRep F n A f ∈ reedMullerCode F r n := by
  rw [← aglFuncRep_glToAGLHom]; exact aglFuncRep_mem_reedMullerCode F (glToAGLHom A) hf

/-- Restriction of `aglFuncRep F n` to the invariant submodule `reedMullerCode F r n`. -/
def aglReedMullerRep (r : ℤ) (n : ℕ) :
    Representation F (affineGeneralLinearGroup n F) (reedMullerCode F r n) where
  toFun σ := (aglFuncRep F n σ).restrict fun _ hf ↦ aglFuncRep_mem_reedMullerCode F σ hf
  map_one' := by ext x y; simp
  map_mul' _ _ := by ext x y; simp

/-- Definitional formula for `TauCeti.aglReedMullerRep` on a group element. -/
theorem aglReedMullerRep_def (r : ℤ) (n : ℕ) (σ : affineGeneralLinearGroup n F) :
    aglReedMullerRep F r n σ =
      (aglFuncRep F n σ).restrict fun _ hf ↦ aglFuncRep_mem_reedMullerCode F σ hf := (rfl)

@[simp, grind =] theorem coe_aglReedMullerRep_apply (r : ℤ) (n : ℕ)
    (σ : affineGeneralLinearGroup n F) (f : reedMullerCode F r n) :
    ((aglReedMullerRep F r n σ f : reedMullerCode F r n) : (Fin n → F) → F) =
      aglFuncRep F n σ f.val := (rfl)

/-- Restriction of `glFuncRep F n` to the invariant submodule `reedMullerCode F r n`. -/
def glReedMullerRep (r : ℤ) (n : ℕ) : Representation F (GL (Fin n) F) (reedMullerCode F r n) :=
  (aglReedMullerRep F r n).comp glToAGLHom

/-- Definitional formula for `TauCeti.glReedMullerRep`. -/
theorem glReedMullerRep_def (r : ℤ) (n : ℕ) :
    glReedMullerRep F r n = (aglReedMullerRep F r n).comp glToAGLHom := (rfl)

@[simp, grind =] theorem coe_glReedMullerRep_apply (r : ℤ) (n : ℕ) (A : GL (Fin n) F)
    (f : reedMullerCode F r n) :
    ((glReedMullerRep F r n A f : reedMullerCode F r n) : (Fin n → F) → F) =
      glFuncRep F n A f.val := by
  change ((aglReedMullerRep F r n (glToAGLHom A) f : reedMullerCode F r n) : (Fin n → F) → F) = _
  rw [coe_aglReedMullerRep_apply, aglFuncRep_glToAGLHom]

/-- Induced representation of `AGL(n, F)` on `reedMullerQuotient F r n`. -/
def aglReedMullerQuotientRep (r n : ℕ) :
    Representation F (affineGeneralLinearGroup n F) (reedMullerQuotient F r n) where
  toFun σ :=
    (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n)).mapQ
      (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n))
      (aglReedMullerRep F (r : ℤ) n σ) fun _ hx ↦ aglFuncRep_mem_reedMullerCode F σ hx
  map_one' := LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q; simp
  map_mul' _ _ := LinearMap.ext fun q ↦ by
    obtain ⟨_, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [map_mul, mul_apply_eq_comp]; rfl

@[simp, grind =] theorem aglReedMullerQuotientRep_apply_mk (r n : ℕ)
    (σ : affineGeneralLinearGroup n F) (f : reedMullerCode F (r : ℤ) n) :
    aglReedMullerQuotientRep F r n σ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (aglReedMullerRep F (r : ℤ) n σ f) := (rfl)

/-- **Translation triviality on homogeneous Reed–Muller quotients**: every pure translation
`aglPureTranslation a` acts as `LinearMap.id` on `reedMullerQuotient F r n`. -/
@[simp] theorem aglReedMullerQuotientRep_pureTranslation (r n : ℕ) (a : Fin n → F) :
    aglReedMullerQuotientRep F r n (aglPureTranslation a) = LinearMap.id := by
  refine (reedMullerQuotientBasis F r n).ext fun i ↦ ?_
  rw [reedMullerQuotientBasis_apply, reedMullerQuotientMonomial_def,
    aglReedMullerQuotientRep_apply_mk, LinearMap.id_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, coe_aglReedMullerRep_apply]
  rcases mem_reducedExponentsOfSum_iff.mp i.property with ⟨_, hisum⟩
  obtain ⟨Q, hQ_eq, hQ_deg⟩ := exists_shift_prod_decomp a i.val Finset.univ
  have hdiff_eq :
      aglFuncRep F n (aglPureTranslation a) (monomialFun F i.val) - monomialFun F i.val =
        evalFuncLinearMap F n Q := by
    ext x; have heval := congrArg (MvPolynomial.eval x) hQ_eq
    simp only [MvPolynomial.eval_prod, map_add, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C] at heval
    simp only [Pi.sub_apply, aglFuncRep_apply, aglActVec_pureTranslation, Pi.add_apply,
      monomialFun_apply, evalFuncLinearMap_apply]
    rw [heval]; ring
  rw [hdiff_eq]
  rcases hQ_deg with rfl | hQ_lt
  · rw [map_zero]; exact Submodule.zero_mem _
  · rw [hisum] at hQ_lt; rcases r with _ | r'
    · omega
    · have heq_idx : ((Nat.succ r' : ℤ) - 1) = (r' : ℤ) := by omega
      rw [heq_idx]; exact eval_mem_reedMullerCode_of_totalDegree_le F (Nat.le_of_lt_succ hQ_lt)

/-- Pointwise form of `aglReedMullerQuotientRep_pureTranslation`. -/
theorem aglReedMullerQuotientRep_pureTranslation_apply (r n : ℕ) (a : Fin n → F)
    (u : reedMullerQuotient F r n) :
    aglReedMullerQuotientRep F r n (aglPureTranslation a) u = u := by simp

/-- Induced representation of `GL(n, F)` on `reedMullerQuotient F r n` via `glToAGLHom`. -/
def glReedMullerQuotientRep (r n : ℕ) : Representation F (GL (Fin n) F) (reedMullerQuotient F r n)
    := (aglReedMullerQuotientRep F r n).comp glToAGLHom

/-- Definitional formula for `TauCeti.glReedMullerQuotientRep`. -/
theorem glReedMullerQuotientRep_def (r n : ℕ) :
    glReedMullerQuotientRep F r n = (aglReedMullerQuotientRep F r n).comp glToAGLHom := (rfl)

@[simp, grind =] theorem glReedMullerQuotientRep_apply_mk (r n : ℕ)
    (A : GL (Fin n) F) (f : reedMullerCode F (r : ℤ) n) :
    glReedMullerQuotientRep F r n A (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (glReedMullerRep F (r : ℤ) n A f) := (rfl)

/-- Every `σ ∈ AGL(n, F)` acts on `reedMullerQuotient F r n` solely through `aglLinearPartHom σ`. -/
theorem aglReedMullerQuotientRep_eq_glReedMullerQuotientRep (r n : ℕ)
    (σ : affineGeneralLinearGroup n F) :
    aglReedMullerQuotientRep F r n σ = glReedMullerQuotientRep F r n (aglLinearPartHom σ) := by
  conv_lhs => rw [← glToAGLHom_aglLinearPartHom_mul_aglPureTranslation σ]
  rw [map_mul, aglReedMullerQuotientRep_pureTranslation, Module.End.mul_eq_comp,
    LinearMap.comp_id]; rfl

/-- Explicit polynomial-evaluation formula for `glReedMullerQuotientRep F r n A` on the quotient
class of a polynomial `P` of total degree at most `r`. -/
theorem glReedMullerQuotientRep_mk_eval {r n : ℕ}
    (A : GL (Fin n) F) {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ r) :
    glReedMullerQuotientRep F r n A
        (Submodule.Quotient.mk
          ⟨evalFuncLinearMap F n P, eval_mem_reedMullerCode_of_totalDegree_le F hP⟩) =
      Submodule.Quotient.mk
        ⟨evalFuncLinearMap F n (MvPolynomial.aeval
            (fun j ↦ ∑ k : Fin n, MvPolynomial.C (A.val k j) * MvPolynomial.X k) P),
          eval_mem_reedMullerCode_of_totalDegree_le F
            ((totalDegree_aeval_linear_le F A.val P).trans hP)⟩ := by
  rw [glReedMullerQuotientRep_apply_mk]
  let S := Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n)
  refine congrArg (Submodule.Quotient.mk (p := S)) (Subtype.ext ?_)
  rw [coe_glReedMullerRep_apply, glFuncRep_evalFuncLinearMap]

/-- Explicit polynomial-evaluation formula for `glReedMullerQuotientRep F r n A` on a homogeneous
monomial basis class `reedMullerQuotientMonomial F r n i hi`. -/
theorem glReedMullerQuotientRep_monomial {r n : ℕ} (A : GL (Fin n) F) {i : Fin n → ℕ}
    (hi : i ∈ reducedExponentsOfSum (Fintype.card F) n r) :
    glReedMullerQuotientRep F r n A (reedMullerQuotientMonomial F r n i hi) =
      Submodule.Quotient.mk
        ⟨evalFuncLinearMap F n
            (∏ j : Fin n, (∑ k : Fin n, MvPolynomial.C (A.val k j) * MvPolynomial.X k) ^ i j),
          eval_mem_reedMullerCode_of_totalDegree_le F (by
            refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans ?_
            refine (Finset.sum_le_sum fun j _ ↦ (MvPolynomial.totalDegree_pow _ _).trans ?_).trans
              (mem_reducedExponentsOfSum_iff.mp hi).2.le
            have hlin :
                (∑ k : Fin n, MvPolynomial.C (A.val k j) * MvPolynomial.X k).totalDegree ≤ 1 :=
              MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
                (MvPolynomial.totalDegree_mul _ _).trans (by simp)
            simpa using Nat.mul_le_mul_left (i j) hlin)⟩ := by
  rw [reedMullerQuotientMonomial_def, glReedMullerQuotientRep_apply_mk]
  let S := Submodule.comap (reedMullerCode F (r : ℤ) n).subtype (reedMullerCode F ((r : ℤ) - 1) n)
  refine congrArg (Submodule.Quotient.mk (p := S)) (Subtype.ext ?_); ext x
  simp [coe_glReedMullerRep_apply, glFuncRep_apply, monomialFun_apply, evalFuncLinearMap_apply,
    Matrix.vecMul, dotProduct, mul_comm]

/-- Contragredient invariance of `reedMullerPairing` under `aglReedMullerQuotientRep`. -/
theorem reedMullerPairing_aglReedMullerQuotientRep_left {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) (σ : affineGeneralLinearGroup n F)
    (u : reedMullerQuotient F r n) (v : reedMullerQuotient F r' n) :
    reedMullerPairing F hrr' (aglReedMullerQuotientRep F r n σ u) v =
      reedMullerPairing F hrr' u (aglReedMullerQuotientRep F r' n σ⁻¹ v) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  simp only [aglReedMullerQuotientRep_apply_mk, reedMullerPairing_mk_mk, coe_aglReedMullerRep_apply]
  exact dotProduct_aglFuncRep_left F n σ x.val y.val

/-- Contragredient invariance of `reedMullerPairing` under `glReedMullerQuotientRep`. -/
theorem reedMullerPairing_glReedMullerQuotientRep_left {r r' n : ℕ}
    (hrr' : r + r' = n * (Fintype.card F - 1)) (A : GL (Fin n) F)
    (u : reedMullerQuotient F r n) (v : reedMullerQuotient F r' n) :
    reedMullerPairing F hrr' (glReedMullerQuotientRep F r n A u) v =
      reedMullerPairing F hrr' u (glReedMullerQuotientRep F r' n A⁻¹ v) := by
  change reedMullerPairing F hrr' (aglReedMullerQuotientRep F r n (glToAGLHom A) u) v =
    reedMullerPairing F hrr' u (aglReedMullerQuotientRep F r' n (glToAGLHom A⁻¹) v)
  rw [map_inv]; exact reedMullerPairing_aglReedMullerQuotientRep_left F hrr' (glToAGLHom A) u v

/-- `reedMullerCode F r n` packaged as a `Subrepresentation (aglFuncRep F n)`. -/
@[expose]
def aglReedMullerSubrep (r : ℤ) (n : ℕ) : Subrepresentation (aglFuncRep F n) where
  toSubmodule := reedMullerCode F r n
  apply_mem_toSubmodule σ _ hf := aglFuncRep_mem_reedMullerCode F σ hf

/-- Definitional formula for `TauCeti.aglReedMullerSubrep`. -/
theorem aglReedMullerSubrep_def (r : ℤ) (n : ℕ) :
    aglReedMullerSubrep F r n =
      ⟨reedMullerCode F r n, fun σ _ hf ↦ aglFuncRep_mem_reedMullerCode F σ hf⟩ :=
  rfl

@[simp]
theorem coe_aglReedMullerSubrep (r : ℤ) (n : ℕ) :
    (aglReedMullerSubrep F r n).toSubmodule = reedMullerCode F r n :=
  rfl

/-- `aglReedMullerSubrep` is monotone in the degree bound `r : ℤ`. -/
@[gcongr]
theorem aglReedMullerSubrep_mono {r₁ r₂ : ℤ} (hr : r₁ ≤ r₂) (n : ℕ) :
    aglReedMullerSubrep F r₁ n ≤ aglReedMullerSubrep F r₂ n :=
  reedMullerCode_mono F hr n

/-- Because pure translations act trivially on `H_q(r, n)`, the lattices of `AGL(n, F)`- and
`GL(n, F)`-subrepresentations of `reedMullerQuotient F r n` are canonically order-isomorphic with
identical underlying submodules. -/
@[expose]
def subrepresentationAglQuotientOrderIsoGl (r n : ℕ) :
    Subrepresentation (aglReedMullerQuotientRep F r n) ≃o
      Subrepresentation (glReedMullerQuotientRep F r n) where
  toFun M :=
    { toSubmodule := M.toSubmodule
      apply_mem_toSubmodule := fun A _ hv ↦ by
        simpa [glReedMullerQuotientRep_def] using M.apply_mem_toSubmodule (glToAGLHom A) hv }
  invFun N :=
    { toSubmodule := N.toSubmodule
      apply_mem_toSubmodule := fun σ _ hv ↦ by
        rw [aglReedMullerQuotientRep_eq_glReedMullerQuotientRep]
        exact N.apply_mem_toSubmodule (aglLinearPartHom σ) hv }
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem subrepresentationAglQuotientOrderIsoGl_toSubmodule (r n : ℕ)
    (M : Subrepresentation (aglReedMullerQuotientRep F r n)) :
    (subrepresentationAglQuotientOrderIsoGl F r n M).toSubmodule = M.toSubmodule :=
  rfl

@[simp]
theorem subrepresentationAglQuotientOrderIsoGl_symm_toSubmodule (r n : ℕ)
    (N : Subrepresentation (glReedMullerQuotientRep F r n)) :
    ((subrepresentationAglQuotientOrderIsoGl F r n).symm N).toSubmodule = N.toSubmodule :=
  rfl

/-- Lattice correspondence between `AGL(n, F)`-subrepresentations of `H_q(r, n)` and
`AGL(n, F)`-subrepresentations of `F^{F^n}` lying between `R_q(r - 1, n)` and `R_q(r, n)`. -/
@[expose]
def subrepresentationAglQuotientOrderIsoIcc (r n : ℕ) :
    Subrepresentation (aglReedMullerQuotientRep F r n) ≃o
      Set.Icc (aglReedMullerSubrep F ((r : ℤ) - 1) n) (aglReedMullerSubrep F (r : ℤ) n) where
  toFun K :=
    let R₂ := reedMullerCode F (r : ℤ) n
    let S := Submodule.comap R₂.subtype (reedMullerCode F ((r : ℤ) - 1) n)
    let M : Subrepresentation (aglFuncRep F n) :=
      { toSubmodule := (K.toSubmodule.comap S.mkQ).map R₂.subtype
        apply_mem_toSubmodule := fun σ _ hv ↦ by
          rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
          refine Submodule.mem_map.mpr
            ⟨aglReedMullerRep F (r : ℤ) n σ w, ?_, coe_aglReedMullerRep_apply F (r : ℤ) n σ w⟩
          rw [Submodule.mem_comap, S.mkQ_apply, ← aglReedMullerQuotientRep_apply_mk]
          exact K.apply_mem_toSubmodule σ hw }
    ⟨M,
      fun _ hv₁ ↦ by
        let w : R₂ := ⟨_, reedMullerCode_mono F (by omega) n hv₁⟩
        refine Submodule.mem_map.mpr ⟨w, ?_, rfl⟩
        rw [Submodule.mem_comap, S.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hv₁]
        exact K.toSubmodule.zero_mem,
      fun _ hv ↦ by
        rcases Submodule.mem_map.mp hv with ⟨w, _, rfl⟩
        exact w.property⟩
  invFun M :=
    let R₂ := reedMullerCode F (r : ℤ) n
    let S := Submodule.comap R₂.subtype (reedMullerCode F ((r : ℤ) - 1) n)
    { toSubmodule := (M.val.toSubmodule.comap R₂.subtype).map S.mkQ
      apply_mem_toSubmodule := fun σ _ hq ↦ by
        rcases Submodule.mem_map.mp hq with ⟨w, hw, rfl⟩
        refine Submodule.mem_map.mpr ⟨aglReedMullerRep F (r : ℤ) n σ w, ?_, ?_⟩
        · rw [Submodule.mem_comap, Submodule.coe_subtype, coe_aglReedMullerRep_apply]
          exact M.val.apply_mem_toSubmodule σ hw
        · rfl }
  left_inv K := by
    refine Subrepresentation.toSubmodule_injective (Submodule.ext fun q ↦ ?_)
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mkQ_apply]
    refine ⟨?_, fun hq ↦ ⟨w, ⟨w, hq, rfl⟩, rfl⟩⟩
    rintro ⟨u, ⟨v, hv, huv⟩, huw⟩
    have hv_eq : u = v := Subtype.ext huv.symm
    subst hv_eq
    have heq : (Submodule.Quotient.mk u : reedMullerQuotient F r n) = Submodule.Quotient.mk w := huw
    exact heq ▸ hv
  right_inv M := by
    refine Subtype.ext (Subrepresentation.toSubmodule_injective (Submodule.ext fun v ↦ ?_))
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mkQ_apply]
    refine ⟨?_, fun hv ↦ ?_⟩
    · rintro ⟨w, ⟨u, hu, huw⟩, rfl⟩
      have hsub : w.val - u.val ∈ reedMullerCode F ((r : ℤ) - 1) n :=
        Submodule.mem_comap.mp ((Submodule.Quotient.eq _).mp huw.symm)
      have hmem_sub : w.val - u.val ∈ M.val.toSubmodule := M.property.1 hsub
      have hadd := M.val.toSubmodule.add_mem hmem_sub hu
      simpa using hadd
    · exact ⟨⟨v, M.property.2 hv⟩, ⟨⟨v, M.property.2 hv⟩, hv, rfl⟩, rfl⟩
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h q hq ↦ ?_, fun h v hv ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hw : w.val ∈ ((K₁.toSubmodule.comap
          (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype
            (reedMullerCode F ((r : ℤ) - 1) n)).mkQ).map
          (reedMullerCode F (r : ℤ) n).subtype) :=
        Submodule.mem_map.mpr ⟨w, hq, rfl⟩
      rcases Submodule.mem_map.mp (h hw) with ⟨u, hu, huw⟩
      have hu_eq : u = w := Subtype.ext huw
      exact hu_eq ▸ hu
    · rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
      exact Submodule.mem_map.mpr ⟨w, h hw, rfl⟩

@[simp]
theorem subrepresentationAglQuotientOrderIsoIcc_toSubmodule (r n : ℕ)
    (K : Subrepresentation (aglReedMullerQuotientRep F r n)) :
    (subrepresentationAglQuotientOrderIsoIcc F r n K).val.toSubmodule =
      (K.toSubmodule.comap
        (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype
          (reedMullerCode F ((r : ℤ) - 1) n)).mkQ).map
        (reedMullerCode F (r : ℤ) n).subtype :=
  rfl

@[simp]
theorem subrepresentationAglQuotientOrderIsoIcc_symm_toSubmodule (r n : ℕ)
    (M : Set.Icc (aglReedMullerSubrep F ((r : ℤ) - 1) n) (aglReedMullerSubrep F (r : ℤ) n)) :
    ((subrepresentationAglQuotientOrderIsoIcc F r n).symm M).toSubmodule =
      (M.val.toSubmodule.comap (reedMullerCode F (r : ℤ) n).subtype).map
        (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype
          (reedMullerCode F ((r : ℤ) - 1) n)).mkQ :=
  rfl

/-- Lattice correspondence between `GL(n, F)`-subrepresentations of `H_q(r, n)` and
`AGL(n, F)`-subrepresentations of `F^{F^n}` lying between `R_q(r - 1, n)` and `R_q(r, n)`. -/
@[expose]
def subrepresentationGlQuotientOrderIsoIcc (r n : ℕ) :
    Subrepresentation (glReedMullerQuotientRep F r n) ≃o
      Set.Icc (aglReedMullerSubrep F ((r : ℤ) - 1) n) (aglReedMullerSubrep F (r : ℤ) n) :=
  (subrepresentationAglQuotientOrderIsoGl F r n).symm.trans
    (subrepresentationAglQuotientOrderIsoIcc F r n)

@[simp]
theorem subrepresentationGlQuotientOrderIsoIcc_toSubmodule (r n : ℕ)
    (N : Subrepresentation (glReedMullerQuotientRep F r n)) :
    (subrepresentationGlQuotientOrderIsoIcc F r n N).val.toSubmodule =
      (N.toSubmodule.comap
        (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype
          (reedMullerCode F ((r : ℤ) - 1) n)).mkQ).map
        (reedMullerCode F (r : ℤ) n).subtype :=
  rfl

@[simp]
theorem subrepresentationGlQuotientOrderIsoIcc_symm_toSubmodule (r n : ℕ)
    (M : Set.Icc (aglReedMullerSubrep F ((r : ℤ) - 1) n) (aglReedMullerSubrep F (r : ℤ) n)) :
    ((subrepresentationGlQuotientOrderIsoIcc F r n).symm M).toSubmodule =
      (M.val.toSubmodule.comap (reedMullerCode F (r : ℤ) n).subtype).map
        (Submodule.comap (reedMullerCode F (r : ℤ) n).subtype
          (reedMullerCode F ((r : ℤ) - 1) n)).mkQ :=
  rfl

end ReedMullerRep

/-! ### 4. Concrete non-vacuity witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$ -/

section ConcreteWitnesses

/-- Over $\mathbb{F}_2$ ($n = 2$), $\mathcal{R}_2(1, 2)^\perp = \mathcal{R}_2(0, 2)$. -/
theorem euclideanDual_reedMullerCode_zmod_two_one_two :
    Submodule.euclideanDual (reedMullerCode (ZMod 2) 1 2) = reedMullerCode (ZMod 2) 0 2 := by
  simp [ZMod.card]

/-- Over $\mathbb{F}_3$ ($n = 2$), `reedMullerQuotient (ZMod 3) 2 2` has dimension $3$. -/
theorem finrank_reedMullerQuotient_zmod_three_two_two :
    Module.finrank (ZMod 3) (reedMullerQuotient (ZMod 3) 2 2) = 3 := by
  rw [finrank_reedMullerQuotient, ZMod.card, reducedExponentsOfSum_def, reducedExponents_def]
  decide

/-- Over $\mathbb{F}_3$ ($n = 2$), `reedMullerQuotient (ZMod 3) 2 2` is `Nontrivial`. -/
theorem nontrivial_reedMullerQuotient_zmod_three_two_two :
    Nontrivial (reedMullerQuotient (ZMod 3) 2 2) := (Module.finrank_pos_iff (R := ZMod 3)).mp
  (by rw [finrank_reedMullerQuotient_zmod_three_two_two]; omega)

/-- Concrete non-degeneracy and translation-invariance witness over $\mathbb{F}_3$ ($n = 2$,
$r = r' = 2$): $[x_0 x_1]$ in `reedMullerQuotient (ZMod 3) 2 2` satisfies
`reedMullerPairing (ZMod 3) hrr' u u = 1` and is fixed by `aglPureTranslation ![1, 2]`. -/
theorem exists_reedMullerPairing_eq_one_zmod_three :
    ∃ (hrr' : 2 + 2 = 2 * (Fintype.card (ZMod 3) - 1)) (u : reedMullerQuotient (ZMod 3) 2 2),
      reedMullerPairing (ZMod 3) hrr' u u = 1 ∧
        aglReedMullerQuotientRep (ZMod 3) 2 2 (aglPureTranslation ![1, 2]) u = u := by
  have hrr' : 2 + 2 = 2 * (Fintype.card (ZMod 3) - 1) := by rw [ZMod.card]
  have hi : (![1, 1] : Fin 2 → ℕ) ∈ reducedExponentsOfSum (Fintype.card (ZMod 3)) 2 2 := by
    rw [mem_reducedExponentsOfSum_iff, ZMod.card]; decide
  let idx : {i // i ∈ reducedExponentsOfSum (Fintype.card (ZMod 3)) 2 2} := ⟨![1, 1], hi⟩
  refine ⟨hrr', reedMullerQuotientBasis (ZMod 3) 2 2 idx, ?_, by simp⟩
  have hdual_eq : reedMullerQuotientDualBasis (ZMod 3) hrr' idx =
      reedMullerQuotientBasis (ZMod 3) 2 2 idx := by
    rw [reedMullerQuotientDualBasis_apply, reedMullerQuotientBasis_apply,
      show ((-1 : ZMod 3) ^ 2) = 1 by decide, one_smul]
    have hcomp : complementExponent (Fintype.card (ZMod 3)) idx.val = idx.val := by
      ext j; simp only [complementExponent_apply, ZMod.card, idx]
      match j with | 0 => rfl | 1 => rfl
    simp only [reedMullerQuotientMonomial_def, hcomp]
  nth_rw 2 [← hdual_eq]; rw [reedMullerPairing_basis_dualBasis, ite_eq_left rfl]

end ConcreteWitnesses

end TauCeti
