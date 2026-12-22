module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.DiagonalWeil
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

/-!
# Projective Geometric Integrality, Smooth Diagonal Bounds, Hermitian Sharpness, and Solvability

This module establishes geometric integrality of projective hypersurfaces cut out by absolutely
irreducible homogeneous polynomials over arbitrary fields (`1 ≤ n`), derives the projective
Weil–Deligne–Lang–Weil point-counting bounds `≤ (d - 1)^n q^((n - 1)/2)` and plane Hasse–Weil bound
`≤ (d - 1)(d - 2)√q` for diagonal hypersurfaces over finite fields, proves exact Hasse–Weil
equality `q^3 + 1 = (Q + 1) + (d - 1)(d - 2)√Q` for the Hermitian curve over quadratic finite-field
extensions (`Q = q^2`, `d = q + 1`), and deduces quantitative rational-point solvability whenever
`(d - 1)^(2 n) ≤ q^(n - 1)` beyond the Chevalley–Warning degree barrier.

## Main declarations

- `TauCeti.AlgebraicGeometry.projectiveHypersurface.isIntegral_of_irreducible`,
  `TauCeti.AlgebraicGeometry.projectiveHypersurface.geometricallyIntegral`.
- `MvPolynomial.diagonalForm_eq_diagonalPoly`,
  `MvPolynomial.abs_natCard_projectiveZeroSet_diagonalForm_sub_le_card_tuples`,
  `MvPolynomial.abs_natCard_projectiveZeroSet_diagonalForm_sub_le`,
  `MvPolynomial.abs_natCard_projectiveZeroSet_diagonalForm_three_sub_le`,
  `projectiveHypersurface.abs_numberOfRationalPoints_diagonalForm_sub_le_card_tuples`,
  `projectiveHypersurface.abs_numberOfRationalPoints_diagonalForm_sub_le`,
  `projectiveHypersurface.abs_numberOfRationalPoints_diagonalForm_three_sub_le`.
- `MvPolynomial.hermitianCurvePoly`, `MvPolynomial.isAbsolutelyIrreducible_hermitianCurvePoly`,
  `MvPolynomial.natCard_projectiveZeroSet_hermitianCurvePoly`,
  `MvPolynomial.natCard_projectiveZeroSet_hermitianCurvePoly_eq_hasseWeil`,
  `projectiveHypersurface.numberOfRationalPoints_hermitianCurvePoly`,
  `projectiveHypersurface.numberOfRationalPoints_hermitianCurvePoly_eq_hasseWeil`.
- `MvPolynomial.nonempty_projectiveZeroSet_diagonalForm_of_pow_le`,
  `projectiveHypersurface.one_le_numberOfRationalPoints_diagonalForm_of_pow_le`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Projective geometric integrality, smooth diagonal bounds, and Hermitian sharpness -/

namespace TauCeti.AlgebraicGeometry.projectiveHypersurface

universe u

section GeometricallyIntegral

variable {R : Type u} [CommRing R] {n d : ℕ} {G : MvPolynomial (Fin (n + 1)) R}

private noncomputable def quotientMapAlgHom (S : Type u) [CommRing S] [Algebra R S]
    (hG : G.IsHomogeneous d) :
    (MvPolynomial (Fin (n + 1)) R ⧸ (ideal hG).toIdeal) →ₐ[R]
      (MvPolynomial (Fin (n + 1)) S ⧸ (ideal (hG.map (algebraMap R S))).toIdeal) :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom (Algebra.ofId R S)) (by
    rw [toIdeal_ideal, toIdeal_ideal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.subset_span rfl)

private noncomputable def quotientGradedMap (S : Type u) [CommRing S] [Algebra R S]
    (hG : G.IsHomogeneous d) :
    (ideal hG).quotientGrading →+*ᵍ (ideal (hG.map (algebraMap R S))).quotientGrading where
  __ := (quotientMapAlgHom S hG).toRingHom
  map_mem hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      (((mem_homogeneousSubmodule _ p).mp hp).map (algebraMap R S))

private theorem isBaseChange_quotientMapAlgHom (S : Type u) [CommRing S] [Algebra R S]
    (hG : G.IsHomogeneous d) : IsBaseChange S (quotientMapAlgHom S hG).toLinearMap := by
  let I := (ideal hG).toIdeal
  let J := (ideal (hG.map (algebraMap R S))).toIdeal
  let A := MvPolynomial (Fin (n + 1)) R ⧸ I
  let B := MvPolynomial (Fin (n + 1)) S ⧸ J
  let fwd : S ⊗[R] A →ₐ[S] B :=
    Algebra.TensorProduct.lift (Algebra.ofId S B) (quotientMapAlgHom S hG) fun _ _ ↦ mul_comm _ _
  let evalS : MvPolynomial (Fin (n + 1)) S →ₐ[S] S ⊗[R] A :=
    MvPolynomial.aeval fun j ↦ (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I (X j)
  have heval_map : (evalS.restrictScalars R).comp (MvPolynomial.mapAlgHom (Algebra.ofId R S)) =
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ R I) := by
    ext j; simp [evalS]
  have hker : J ≤ RingHom.ker evalS.toRingHom := by
    have hI : I = Ideal.span {G} := toIdeal_ideal _
    have hJ : J = Ideal.span {G.map (algebraMap R S)} := toIdeal_ideal _
    have hmkG : Ideal.Quotient.mk I G = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ Ideal.subset_span rfl)
    rw [hJ, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    simpa [hmkG] using DFunLike.congr_fun heval_map G
  let inv : B →ₐ[S] S ⊗[R] A := Ideal.Quotient.liftₐ J evalS hker
  have hinv_mk (q : MvPolynomial (Fin (n + 1)) S) : inv (Ideal.Quotient.mk J q) = evalS q := rfl
  have hfwd_one (a : A) : fwd (1 ⊗ₜ[R] a) = quotientMapAlgHom S hG a :=
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 a).trans (by rw [map_one, one_mul])
  have h1 : fwd.comp inv = AlgHom.id S B := by
    refine AlgHom.toRingHom_injective (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
      (fun s ↦ by simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
        ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]) fun j ↦ ?_))
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply]
    rw [hinv_mk, aeval_X, hfwd_one, quotientMapAlgHom, Ideal.quotient_map_mkₐ,
      Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.mapAlgHom_apply, map_X, AlgHom.id_apply]
  have h2 : inv.comp fwd = AlgHom.id S (S ⊗[R] A) := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
    refine AlgHom.toRingHom_injective (Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext
      (fun r ↦ by simp only [RingHom.comp_apply, AlgHom.coe_toRingHom,
        ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]) fun j ↦ ?_))
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, AlgHom.id_apply, Algebra.TensorProduct.includeRight_apply]
    rw [hfwd_one, quotientMapAlgHom, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.mapAlgHom_apply, map_X, hinv_mk, aeval_X]
  let e : S ⊗[R] A ≃ₐ[S] B := AlgEquiv.ofAlgHom fwd inv h1 h2
  exact IsBaseChange.of_equiv e.toLinearEquiv hfwd_one

private noncomputable def baseChangeMap (S : Type u) [CommRing S] [Algebra R S]
    (hG : G.IsHomogeneous d) :
    projectiveHypersurface (hG.map (algebraMap R S)) ⟶ projectiveHypersurface hG :=
  Proj.map (quotientGradedMap S hG) (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange _
    (quotientGradedMap S hG) (quotientMapAlgHom S hG).commutes
    (isBaseChange_quotientMapAlgHom S hG))

private theorem isPullback_baseChangeMap (S : Type u) [CommRing S] [Algebra R S]
    (hG : G.IsHomogeneous d) :
    IsPullback (baseChangeMap S hG)
      (projectiveHypersurface (hG.map (algebraMap R S)) ↘ Spec (.of S))
      (projectiveHypersurface hG ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (ideal hG).quotientGrading (quotientGradedMap S hG)
    (quotientMapAlgHom S hG).commutes (isBaseChange_quotientMapAlgHom S hG)

end GeometricallyIntegral

section FieldIntegrality

variable {k : Type u} [Field k] {n d : ℕ} {G : MvPolynomial (Fin (n + 1)) k}

private theorem exists_not_dvd_X_of_irreducible (hn : 1 ≤ n) (hirr : Irreducible G) :
    ∃ i : Fin (n + 1), ¬ G ∣ X i := by
  by_contra! h
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h₀ := hirr.associated_of_dvd (prime_X (R := k) (i := i₀)).irreducible (h i₀)
  have h₁ := hirr.associated_of_dvd (prime_X (R := k) (i := i₁)).irreducible (h i₁)
  exact hi₀₁ (X_dvd_X.mp (h₀.symm.trans h₁).dvd)

/-- Over a field `k`, for `1 ≤ n` and an irreducible homogeneous polynomial
`G ∈ k[X_0, …, X_n]` of degree `d`, the projective hypersurface `projectiveHypersurface hG` is an
integral scheme. -/
theorem isIntegral_of_irreducible (hn : 1 ≤ n) (hG : G.IsHomogeneous d) (hirr : Irreducible G) :
    IsIntegral (projectiveHypersurface hG) := by
  have hdom : IsDomain (MvPolynomial (Fin (n + 1)) k ⧸ (ideal hG).toIdeal) := by
    rw [toIdeal_ideal, Ideal.Quotient.isDomain_iff_prime, Ideal.span_singleton_prime hirr.ne_zero]
    exact hirr.prime
  obtain ⟨i, hi⟩ := exists_not_dvd_X_of_irreducible hn hirr
  refine Proj.isIntegral_of_isDomain _ fun hbot ↦ hi ?_
  have hmem :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos ((ideal hG).mk_X_mem_quotientGrading i)
  rw [hbot, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot,
    Ideal.Quotient.eq_zero_iff_mem, toIdeal_ideal, Ideal.mem_span_singleton] at hmem
  exact hmem

/-- Over a field `k`, for `1 ≤ n` and an absolutely irreducible homogeneous polynomial
`G ∈ k[X_0, …, X_n]` of degree `d`, the structural morphism
`projectiveHypersurface hG ↘ Spec (.of k)` is geometrically integral. -/
theorem geometricallyIntegral (hn : 1 ≤ n) (hG : G.IsHomogeneous d)
    [habs : G.IsAbsolutelyIrreducible] :
    GeometricallyIntegral (projectiveHypersurface hG ↘ Spec (.of k)) := by
  have hclosed : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{u}) IsIntegral :=
    ⟨fun {X Y} e _ ↦ @IsIntegral.of_isIso X Y ‹_› e.hom inferInstance⟩
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro L _ _
  have hint : IsIntegral (projectiveHypersurface (hG.map (algebraMap k L))) :=
    isIntegral_of_irreducible hn (hG.map (algebraMap k L)) (habs.irreducible_map L)
  exact @IsIntegral.of_isIso _ _ hint (isPullback_baseChangeMap L hG).isoPullback.hom inferInstance

end FieldIntegrality

end TauCeti.AlgebraicGeometry.projectiveHypersurface

namespace MvPolynomial

section ProjectiveDiagonalBound

/-- Uniform-degree `diagonalForm c d` on `Fin m` coincides with `diagonalPoly c (fun _ ↦ d)`. -/
@[simp, grind =]
theorem diagonalForm_eq_diagonalPoly {R : Type*} [CommSemiring R] {m : ℕ} (c : Fin m → R)
    (d : ℕ) : diagonalForm c d = diagonalPoly c (fun _ ↦ d) :=
  (diagonalForm_def c d).trans (diagonalPoly_def c (fun _ ↦ d)).symm

private lemma card_sub_one_mul_projectiveZeroSet_sub_geom_sum {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) (c : Fin (n + 1) → F) :
    ((Fintype.card F : ℝ) - 1) *
        ((Nat.card ((diagonalForm c d).projectiveZeroSet F) : ℝ) -
          ∑ j ∈ Finset.range n, (Fintype.card F : ℝ) ^ j) =
      (Nat.card {x : Fin (n + 1) → F // eval x (diagonalPoly c (fun _ ↦ d)) = 0} : ℝ) -
        (Fintype.card F : ℝ) ^ n := by
  have hcone := (isHomogeneous_diagonalForm c d).natCard_affineZero_eq F hd
  simp only [aeval_eq_eval, diagonalForm_eq_diagonalPoly,
    ← Fintype.card_eq_nat_card (α := F)] at hcone
  have hq_one : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcone_real :
      (Nat.card {x : Fin (n + 1) → F // eval x (diagonalPoly c (fun _ ↦ d)) = 0} : ℝ) =
        1 + ((Fintype.card F : ℝ) - 1) *
          (Nat.card ((diagonalPoly c (fun _ ↦ d)).projectiveZeroSet F) : ℝ) := by
    rw [hcone]; push_cast; rw [Nat.cast_sub hq_one, Nat.cast_one]
  have hgeom : (∑ j ∈ Finset.range n, (Fintype.card F : ℝ) ^ j) * ((Fintype.card F : ℝ) - 1) =
      (Fintype.card F : ℝ) ^ n - 1 := geom_sum_mul (Fintype.card F : ℝ) n
  rw [diagonalForm_eq_diagonalPoly, hcone_real]
  linear_combination -hgeom

/-- Sharp `diagonalCharTuples` projective Weil–Deligne–Lang–Weil bound for a diagonal hypersurface
`diagonalForm c d` over a finite field `F` (`Fintype` form). -/
theorem abs_natCard_projectiveZeroSet_diagonalForm_sub_le_card_tuples {F : Type*} [Field F]
    [Fintype F] {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0) :
    |(Nat.card ((diagonalForm c d).projectiveZeroSet F) : ℝ) -
        ∑ j ∈ Finset.range n, (Fintype.card F : ℝ) ^ j| ≤
      ((MulChar.diagonalCharTuples F (fun _ : Fin (n + 1) ↦ d)).card : ℝ) *
        Real.sqrt (Fintype.card F) ^ (n - 1) := by
  classical
  have hq_gt : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq_pos : 0 < (Fintype.card F : ℝ) - 1 := sub_pos.mpr hq_gt
  have hcone := MulChar.abs_card_diagonal_eq_zero_sub_pow_le_card_tuples hn hc
    (d := fun _ ↦ d) (fun _ ↦ hd)
  rw [Fintype.card_eq_nat_card] at hcone
  have hid := card_sub_one_mul_projectiveZeroSet_sub_geom_sum hd c
  have habs : ((Fintype.card F : ℝ) - 1) *
      |(Nat.card ((diagonalForm c d).projectiveZeroSet F) : ℝ) -
        ∑ j ∈ Finset.range n, (Fintype.card F : ℝ) ^ j| ≤
      ((Fintype.card F : ℝ) - 1) *
        (((MulChar.diagonalCharTuples F (fun _ : Fin (n + 1) ↦ d)).card : ℝ) *
          Real.sqrt (Fintype.card F) ^ (n - 1)) := by
    rw [← abs_of_pos hq_pos, ← abs_mul, abs_of_pos hq_pos, hid, ← mul_assoc]
    exact hcone
  exact le_of_mul_le_mul_left habs hq_pos

/-- Projective Weil–Deligne–Lang–Weil bound `≤ (d - 1) ^ n * q ^ ((n - 1) / 2)` for the projective
zero set of a diagonal hypersurface `diagonalForm c d` over a finite field `F`. -/
theorem abs_natCard_projectiveZeroSet_diagonalForm_sub_le {F : Type*} [Field F] [Finite F]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0) :
    |(Nat.card ((diagonalForm c d).projectiveZeroSet F) : ℝ) -
        ∑ j ∈ Finset.range n, (Nat.card F : ℝ) ^ j| ≤
      ((d - 1 : ℝ) ^ n) * Real.sqrt (Nat.card F) ^ (n - 1) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Nat.card F = Fintype.card F := (Fintype.card_eq_nat_card (α := F)).symm
  rw [hcardF]
  refine (abs_natCard_projectiveZeroSet_diagonalForm_sub_le_card_tuples hn hd hc).trans ?_
  have hcard : ((MulChar.diagonalCharTuples F (fun _ : Fin (n + 1) ↦ d)).card : ℝ) ≤
      (d - 1 : ℝ) ^ n := by
    have hle := MulChar.card_diagonalCharTuples_le_prod_sub_one F
      (d := fun _ : Fin (n + 1) ↦ d) (fun _ ↦ hd)
    rw [Finset.prod_const, Finset.card_fin] at hle
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    rw [← hsub, ← Nat.cast_pow]
    exact_mod_cast hle
  gcongr

/-- Sharp Hasse–Weil bound `≤ (d - 1) * (d - 2) * √q` for a plane diagonal curve (`n = 2`) over a
finite field `F`. -/
theorem abs_natCard_projectiveZeroSet_diagonalForm_three_sub_le {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd : 1 ≤ d) {c : Fin 3 → F} (hc : ∀ i, c i ≠ 0) :
    |(Nat.card ((diagonalForm c d).projectiveZeroSet F) : ℝ) - ((Nat.card F : ℝ) + 1)| ≤
      (((d - 1 : ℝ) * (d - 2 : ℝ))) * Real.sqrt (Nat.card F) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Nat.card F = Fintype.card F := (Fintype.card_eq_nat_card (α := F)).symm
  rw [hcardF]
  have hsum : ∑ j ∈ Finset.range 2, (Fintype.card F : ℝ) ^ j = (Fintype.card F : ℝ) + 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]
  have hbase := abs_natCard_projectiveZeroSet_diagonalForm_sub_le_card_tuples
    (F := F) (n := 2) (by decide) hd hc
  rw [hsum, show 2 - 1 = 1 from rfl, pow_one] at hbase
  refine hbase.trans ?_
  have hcard : ((MulChar.diagonalCharTuples F (fun _ : Fin 3 ↦ d)).card : ℝ) ≤
      (d - 1 : ℝ) * (d - 2 : ℝ) := by
    rw [MulChar.card_diagonalCharTuples_three_const F hd]
    set e := Nat.gcd d (Fintype.card F - 1)
    have hle : e ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have he1 : e - 1 = 0 := Nat.sub_eq_zero_of_le hle
      rw [he1, zero_mul]; norm_num
    · have hnat : (e - 1) * (e - 2) ≤ (d - 1) * (d - 2) :=
        Nat.mul_le_mul (Nat.sub_le_sub_right hle 1) (Nat.sub_le_sub_right hle 2)
      have hcast : (((d - 1) * (d - 2) : ℕ) : ℝ) = (d - 1 : ℝ) * (d - 2 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_sub hd2]; norm_num
      rw [← hcast]; exact_mod_cast hnat
  gcongr

end ProjectiveDiagonalBound

section HermitianAndSolvability

/-- The homogeneous Hermitian plane curve polynomial
`X 0 ^ (q + 1) + X 1 ^ (q + 1) + X 2 ^ (q + 1)` of degree `q + 1` in `R[X_0, X_1, X_2]`. -/
@[expose] noncomputable def hermitianCurvePoly (R : Type*) [CommSemiring R] (q : ℕ) :
    MvPolynomial (Fin 3) R :=
  diagonalForm (fun _ ↦ 1) (q + 1)

/-- Unfolding formula for `MvPolynomial.hermitianCurvePoly`. -/
theorem hermitianCurvePoly_def (R : Type*) [CommSemiring R] (q : ℕ) :
    hermitianCurvePoly R q = diagonalForm (fun _ ↦ 1) (q + 1) := rfl

/-- Pointwise evaluation of `MvPolynomial.hermitianCurvePoly`. -/
@[simp, grind =]
theorem eval_hermitianCurvePoly {R : Type*} [CommSemiring R] (q : ℕ) (v : Fin 3 → R) :
    eval v (hermitianCurvePoly R q) = v 0 ^ (q + 1) + v 1 ^ (q + 1) + v 2 ^ (q + 1) := by
  rw [hermitianCurvePoly_def, eval_diagonalForm, Fin.sum_univ_three]
  simp

/-- Algebra evaluation of `MvPolynomial.hermitianCurvePoly`. -/
@[simp, grind =]
theorem aeval_hermitianCurvePoly {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (q : ℕ) (v : Fin 3 → S) :
    aeval v (hermitianCurvePoly R q) = v 0 ^ (q + 1) + v 1 ^ (q + 1) + v 2 ^ (q + 1) := by
  rw [hermitianCurvePoly_def, aeval_diagonalForm, Fin.sum_univ_three]
  simp

/-- `hermitianCurvePoly R q` is homogeneous of degree `q + 1`. -/
theorem isHomogeneous_hermitianCurvePoly (R : Type*) [CommSemiring R] (q : ℕ) :
    (hermitianCurvePoly R q).IsHomogeneous (q + 1) :=
  isHomogeneous_diagonalForm (fun _ ↦ 1) (q + 1)

private lemma natCard_eq_sq_of_finrank_eq_two {K E : Type*} [Field K] [Finite K] [Field E]
    [Algebra K E] (hfin : Module.finrank K E = 2) :
    Nat.card E = Nat.card K ^ 2 := by
  have : Module.Finite K E := Module.finite_of_finrank_pos (by omega)
  have : Finite E := Module.finite_of_finite K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype E := Fintype.ofFinite E
  have h := Module.card_eq_pow_finrank (K := K) (V := E)
  simpa only [Fintype.card_eq_nat_card, hfin] using h

private lemma natCast_card_add_one_ne_zero (K E : Type*) [Field K] [Finite K] [Field E]
    [Algebra K E] : ((Nat.card K + 1 : ℕ) : E) ≠ 0 := by
  let _ : Fintype K := Fintype.ofFinite K
  have hcastK : ((Nat.card K : ℕ) : K) = 0 := by
    rw [← Fintype.card_eq_nat_card]; exact Nat.cast_card_eq_zero K
  have hcastE : ((Nat.card K : ℕ) : E) = 0 := by
    rw [← map_natCast (algebraMap K E), hcastK, map_zero]
  rw [Nat.cast_add, hcastE, zero_add, Nat.cast_one]
  exact one_ne_zero

/-- Over any extension `E / K` of a finite field `K`, the Hermitian curve polynomial
`hermitianCurvePoly E (Nat.card K)` of degree `|K| + 1` is absolutely irreducible over `E`. -/
theorem isAbsolutelyIrreducible_hermitianCurvePoly (K E : Type*) [Field K] [Finite K] [Field E]
    [Algebra K E] : (hermitianCurvePoly E (Nat.card K)).IsAbsolutelyIrreducible :=
  isAbsolutelyIrreducible_diagonalForm (by decide) (Nat.succ_pos _)
    (natCast_card_add_one_ne_zero K E) (fun _ ↦ one_ne_zero)

private lemma natCard_pow_card_add_one_fiber {K E : Type*} [Field K] [Finite K] [Field E]
    [Algebra K E] (hfin : Module.finrank K E = 2) {a : K} (ha : a ≠ 0) :
    Nat.card {x : E // x ^ (Nat.card K + 1) = algebraMap K E a} = Nat.card K + 1 := by
  have hcardE := natCard_eq_sq_of_finrank_eq_two hfin
  have : Finite E := Nat.finite_of_card_ne_zero
    (by rw [hcardE]; exact pow_ne_zero 2 Nat.card_pos.ne')
  have hq_gt : 1 < Nat.card K := Finite.one_lt_card
  have hq2 : 1 ≤ Nat.card K ^ 2 := by nlinarith
  have hsq_sub : Nat.card K ^ 2 - 1 = (Nat.card K - 1) * (Nat.card K + 1) := by
    zify [Nat.one_le_of_lt hq_gt, hq2]; ring
  have hdiv : (Nat.card E - 1) / (Nat.card K - 1) = Nat.card K + 1 := by
    rw [hcardE, hsq_sub]; exact Nat.mul_div_right _ (by omega)
  have hpow (x : E) : x ^ (Nat.card K + 1) = algebraMap K E (Algebra.norm K x) := by
    rw [FiniteField.algebraMap_norm_eq_pow, hdiv]
  obtain ⟨u₀, hu₀⟩ := FiniteField.unitsMap_norm_surjective K E (Units.mk0 a ha)
  have hu₀_val : (u₀ : E) ^ (Nat.card K + 1) = algebraMap K E a := by
    rw [hpow]; exact congrArg (algebraMap K E) (congrArg Units.val hu₀)
  have haE : algebraMap K E a ≠ 0 := (map_ne_zero (algebraMap K E)).mpr ha
  let e : {x : E // x ^ (Nat.card K + 1) = algebraMap K E a} ≃
      (powMonoidHom (Nat.card K + 1) : Eˣ →* Eˣ).ker :=
    { toFun := fun ⟨x, hx⟩ ↦
        have hx0 : x ≠ 0 := by
          rintro rfl; rw [zero_pow (Nat.succ_ne_zero _)] at hx; exact haE hx.symm
        ⟨Units.mk0 x hx0 * u₀⁻¹, by
          rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_pow, inv_pow, Units.ext_iff]
          simp [Units.val_pow_eq_pow_val, hx, hu₀_val, mul_inv_cancel₀ haE]⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨((z * u₀ : Eˣ) : E), by
        rw [Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val,
          show z ^ (Nat.card K + 1) = 1 from hz, Units.val_one, one_mul, hu₀_val]⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext; simp
      right_inv := fun ⟨_, _⟩ ↦ by ext; simp }
  rw [Nat.card_congr e, IsCyclic.card_powMonoidHom_ker, Nat.card_units, hcardE, hsq_sub,
    mul_comm (Nat.card K - 1)]
  exact Nat.gcd_mul_right_left (Nat.card K - 1) (Nat.card K + 1)

/-- **Hermitian maximal plane curve point count.** For any quadratic extension `E / K` of a finite
field `K` (`[Module.Finite K E]` with `Module.finrank K E = 2`), the projective zero set of
`hermitianCurvePoly E (Nat.card K)` over `E` has exact cardinality `Nat.card K ^ 3 + 1`. -/
theorem natCard_projectiveZeroSet_hermitianCurvePoly {K E : Type*} [Field K] [Finite K] [Field E]
    [Algebra K E] [Module.Finite K E] (hfin : Module.finrank K E = 2) :
    Nat.card ((hermitianCurvePoly E (Nat.card K)).projectiveZeroSet E) =
      Nat.card K ^ 3 + 1 := by
  classical
  have hcardE := natCard_eq_sq_of_finrank_eq_two hfin
  have : Finite E := Module.finite_of_finite K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype E := Fintype.ofFinite E
  set q := Nat.card K
  have hq_card : Fintype.card K = q := Fintype.card_eq_nat_card
  have hq_gt : 1 < q := Finite.one_lt_card
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hdiv : (Nat.card E - 1) / (Nat.card K - 1) = q + 1 := by
    rw [hcardE, show q ^ 2 - 1 = (q - 1) * (q + 1) by zify [Nat.one_le_of_lt hq_gt, hq2]; ring]
    exact Nat.mul_div_right _ (by omega)
  have hpow (x : E) : x ^ (q + 1) = algebraMap K E (Algebra.norm K x) := by
    rw [FiniteField.algebraMap_norm_eq_pow, hdiv]
  have hfib_card (a : K) :
      Fintype.card {x : E // Algebra.norm K x = a} = if a = 0 then 1 else q + 1 := by
    have heq : Fintype.card {x : E // Algebra.norm K x = a} =
        Nat.card {x : E // x ^ (q + 1) = algebraMap K E a} := by
      rw [← Fintype.card_eq_nat_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ by
        rw [hpow, (algebraMap K E).injective.eq_iff])
    rw [heq]
    split_ifs with ha
    · subst ha; rw [map_zero]
      have : Unique {x : E // x ^ (q + 1) = 0} :=
        ⟨⟨⟨0, zero_pow (Nat.succ_ne_zero _)⟩⟩,
          fun ⟨x, hx⟩ ↦ Subtype.ext ((pow_eq_zero_iff (Nat.succ_ne_zero _)).mp hx)⟩
      exact Nat.card_unique
    · exact natCard_pow_card_add_one_fiber hfin ha
  have hcone_card : Nat.card {v : Fin 3 → E // eval v (hermitianCurvePoly E q) = 0} =
      1 + (q ^ 2 - 1) * (q ^ 3 + 1) := by
    have hcard_cone : Nat.card {v : Fin 3 → E // eval v (hermitianCurvePoly E q) = 0} =
        Fintype.card {v : Fin 3 → E // eval v (hermitianCurvePoly E q) = 0} :=
      Fintype.card_eq_nat_card.symm
    rw [hcard_cone]
    have heval_iff (v : Fin 3 → E) :
        eval v (hermitianCurvePoly E q) = 0 ↔
          Algebra.norm K (v 2) = -(Algebra.norm K (v 0) + Algebra.norm K (v 1)) := by
      rw [eval_hermitianCurvePoly, hpow, hpow, hpow, ← map_add, ← map_add,
        map_eq_zero_iff _ (algebraMap K E).injective]
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    let eqvSigma : {v : Fin 3 → E // eval v (hermitianCurvePoly E q) = 0} ≃
        Σ ab : K × K, {x₀ : E // Algebra.norm K x₀ = ab.1} ×
          {x₁ : E // Algebra.norm K x₁ = ab.2} ×
          {x₂ : E // Algebra.norm K x₂ = -(ab.1 + ab.2)} :=
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨(Algebra.norm K (v 0), Algebra.norm K (v 1)),
            ⟨v 0, rfl⟩, ⟨v 1, rfl⟩, ⟨v 2, (heval_iff v).mp hv⟩⟩
        invFun := fun ⟨_, ⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦
          ⟨![x₀, x₁, x₂], (heval_iff ![x₀, x₁, x₂]).mpr (by simpa [hx₀, hx₁] using hx₂)⟩
        left_inv := fun ⟨v, _⟩ ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr eqvSigma, Fintype.card_sigma]
    simp_rw [Fintype.card_prod, hfib_card, Fintype.sum_prod_type]
    have hinner (a : K) :
        (∑ b : K, (if a = 0 then 1 else q + 1) * ((if b = 0 then 1 else q + 1) *
            (if -(a + b) = 0 then 1 else q + 1))) =
          if a = 0 then 1 + (q - 1) * (q + 1) ^ 2
          else 2 * (q + 1) ^ 2 + (q - 2) * (q + 1) ^ 3 := by
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, one_mul, zero_add, neg_eq_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
        simp only [↓reduceIte, mul_one]
        have herase : ∀ b ∈ Finset.univ.erase (0 : K),
            (if b = 0 then 1 else q + 1) * (if b = 0 then 1 else q + 1) = (q + 1) ^ 2 := by
          intro b hb; rw [Finset.mem_erase] at hb; simp [hb.1, sq]
        rw [Finset.sum_congr rfl herase, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq_card, smul_eq_mul]
      · simp only [ha, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
        have h0_val : (q + 1) * ((if (0 : K) = 0 then 1 else q + 1) *
            (if -(a + 0) = 0 then 1 else q + 1)) = (q + 1) ^ 2 := by
          simp [ha, sq]
        have hna_mem : -a ∈ Finset.univ.erase (0 : K) :=
          Finset.mem_erase.mpr ⟨neg_ne_zero.mpr ha, Finset.mem_univ _⟩
        rw [h0_val, ← Finset.add_sum_erase _ _ hna_mem]
        have hna_val : (q + 1) * ((if (-a : K) = 0 then 1 else q + 1) *
            (if -(a + -a) = 0 then 1 else q + 1)) = (q + 1) ^ 2 := by
          simp [neg_eq_zero.not.mpr ha, sq]
        have hrest : ∀ b ∈ (Finset.univ.erase (0 : K)).erase (-a),
            (q + 1) * ((if b = 0 then 1 else q + 1) * (if -(a + b) = 0 then 1 else q + 1)) =
              (q + 1) ^ 3 := by
          intro b hb
          rw [Finset.mem_erase, Finset.mem_erase] at hb
          have hab0 : -(a + b) ≠ 0 := by
            rw [neg_ne_zero]; intro h0; exact hb.1 (eq_neg_of_add_eq_zero_right h0)
          rw [ite_eq_right hb.2.1, ite_eq_right hab0]; ring
        rw [hna_val, Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem hna_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hq_card, smul_eq_mul, Nat.sub_sub]
        ring
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    simp only [↓reduceIte]
    have hrestA : ∀ a ∈ Finset.univ.erase (0 : K),
        (if a = 0 then 1 + (q - 1) * (q + 1) ^ 2 else 2 * (q + 1) ^ 2 + (q - 2) * (q + 1) ^ 3) =
          2 * (q + 1) ^ 2 + (q - 2) * (q + 1) ^ 3 := by
      intro a ha; simp [(Finset.mem_erase.mp ha).1]
    rw [Finset.sum_congr rfl hrestA, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq_card, smul_eq_mul]
    have hq_two : 2 ≤ q := hq_gt
    zify [Nat.one_le_of_lt hq_gt, hq_two, hq2]
    ring
  have hcone_eq := (isHomogeneous_hermitianCurvePoly E q).natCard_affineZero_eq E (Nat.succ_pos q)
  simp only [aeval_eq_eval, hcardE] at hcone_eq
  rw [hcone_eq] at hcone_card
  have hq2_gt : 1 < q ^ 2 := by nlinarith
  have hq2_pos : 0 < q ^ 2 - 1 := Nat.sub_pos_of_lt hq2_gt
  exact Nat.eq_of_mul_eq_mul_left hq2_pos (Nat.add_left_cancel hcone_card)

/-- **Hermitian Hasse–Weil / Lang–Weil equality.** For any quadratic extension `E / K` of a finite
field `K` (`[Module.Finite K E]` with `Module.finrank K E = 2`), the Hermitian curve of degree
`d = Nat.card K + 1` over `E` achieves exact equality in the Hasse–Weil / Lang–Weil upper bound:
`|V_ℙ(H_q)(E)| = (|E| + 1) + (d - 1)(d - 2)√|E|`. -/
theorem natCard_projectiveZeroSet_hermitianCurvePoly_eq_hasseWeil {K E : Type*} [Field K]
    [Finite K] [Field E] [Algebra K E] [Module.Finite K E] (hfin : Module.finrank K E = 2) :
    (Nat.card ((hermitianCurvePoly E (Nat.card K)).projectiveZeroSet E) : ℝ) =
      ((Nat.card E : ℝ) + 1) +
        (((Nat.card K + 1 : ℝ) - 1) * ((Nat.card K + 1 : ℝ) - 2)) * Real.sqrt (Nat.card E) := by
  rw [natCard_projectiveZeroSet_hermitianCurvePoly hfin, natCard_eq_sq_of_finrank_eq_two hfin]
  push_cast
  rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

/-- **Quantitative projective diagonal solvability beyond Chevalley–Warning.** Over a finite field
`F`, for `2 ≤ n`, `1 ≤ d`, and `c : Fin (n + 1) → F` with `∀ i, c i ≠ 0`, whenever
`(d - 1) ^ (2 * n) ≤ Nat.card F ^ (n - 1)`, the projective diagonal hypersurface `diagonalForm c d`
possesses at least one `F`-rational point (`(diagonalForm c d).projectiveZeroSet F` is nonempty). -/
theorem nonempty_projectiveZeroSet_diagonalForm_of_pow_le {F : Type*} [Field F] [Finite F]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0)
    (hsolv : (d - 1) ^ (2 * n) ≤ Nat.card F ^ (n - 1)) :
    ((diagonalForm c d).projectiveZeroSet F).Nonempty := by
  have hcard_pos : 0 < Nat.card ((diagonalForm c d).projectiveZeroSet F) := by
    by_contra! hle
    have hzero : Nat.card ((diagonalForm c d).projectiveZeroSet F) = 0 := Nat.le_zero.mp hle
    have hbound := abs_natCard_projectiveZeroSet_diagonalForm_sub_le (by omega : 1 ≤ n) hd hc
    rw [hzero, Nat.cast_zero, zero_sub, abs_neg] at hbound
    have hq_nonneg : (0 : ℝ) ≤ Nat.card F := Nat.cast_nonneg _
    have hsum_pos : 0 ≤ ∑ j ∈ Finset.range n, (Nat.card F : ℝ) ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_nonneg _
    rw [abs_of_nonneg hsum_pos] at hbound
    have herr_nonneg : 0 ≤ ((d - 1 : ℝ) ^ n) * Real.sqrt (Nat.card F) ^ (n - 1) :=
      mul_nonneg (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) _)
        (pow_nonneg (Real.sqrt_nonneg _) _)
    have hsq_err : (((d - 1 : ℝ) ^ n) * Real.sqrt (Nat.card F) ^ (n - 1)) ^ 2 ≤
        ((Nat.card F : ℝ) ^ (n - 1)) ^ 2 := by
      have hsqrt_sq : (Real.sqrt (Nat.card F) ^ (n - 1)) ^ 2 = (Nat.card F : ℝ) ^ (n - 1) := by
        rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt hq_nonneg]
      rw [mul_pow, ← pow_mul, mul_comm n 2, hsqrt_sq]
      have hcast : ((d - 1 : ℝ) ^ (2 * n)) = (((d - 1) ^ (2 * n) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_sub hd, Nat.cast_one]
      have h1 : (((d - 1) ^ (2 * n) : ℕ) : ℝ) ≤ (Nat.card F : ℝ) ^ (n - 1) := by
        exact_mod_cast hsolv
      rw [hcast, sq]
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_nonneg (n - 1))
    have herr_le : ((d - 1 : ℝ) ^ n) * Real.sqrt (Nat.card F) ^ (n - 1) ≤
        (Nat.card F : ℝ) ^ (n - 1) := by
      nlinarith [pow_nonneg hq_nonneg (n - 1)]
    have hsum_gt : (Nat.card F : ℝ) ^ (n - 1) + 1 ≤
        ∑ j ∈ Finset.range n, (Nat.card F : ℝ) ^ j := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [Finset.sum_range_succ, show k + 2 - 1 = k + 1 from rfl, Finset.sum_range_succ', pow_zero]
      have hrest_nonneg : 0 ≤ ∑ x ∈ Finset.range k, (Nat.card F : ℝ) ^ (x + 1) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq_nonneg _
      linarith
    linarith
  have hne : Nonempty ((diagonalForm c d).projectiveZeroSet F) :=
    (Nat.card_pos_iff.mp hcard_pos).1
  exact Set.nonempty_coe_sort.mp hne

end HermitianAndSolvability

end MvPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveHypersurface

universe u

/-- Sharp `diagonalCharTuples` projective Weil–Deligne–Lang–Weil bound on
`numberOfRationalPoints F` of a diagonal hypersurface scheme over `Spec (.of F)`. -/
theorem abs_numberOfRationalPoints_diagonalForm_sub_le_card_tuples {F : Type u} [Field F]
    [Fintype F] {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0) :
    |((projectiveHypersurface (isHomogeneous_diagonalForm c d) ↘ Spec (.of F)
          ).numberOfRationalPoints F : ℝ) -
        ∑ j ∈ Finset.range n, (Fintype.card F : ℝ) ^ j| ≤
      ((MulChar.diagonalCharTuples F (fun _ : Fin (n + 1) ↦ d)).card : ℝ) *
        Real.sqrt (Fintype.card F) ^ (n - 1) := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet]
  exact abs_natCard_projectiveZeroSet_diagonalForm_sub_le_card_tuples hn hd hc

/-- Projective Weil–Deligne–Lang–Weil bound `≤ (d - 1) ^ n * q ^ ((n - 1) / 2)` on
`numberOfRationalPoints F` of a diagonal hypersurface scheme over `Spec (.of F)`. -/
theorem abs_numberOfRationalPoints_diagonalForm_sub_le {F : Type u} [Field F] [Finite F]
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0) :
    |((projectiveHypersurface (isHomogeneous_diagonalForm c d) ↘ Spec (.of F)
          ).numberOfRationalPoints F : ℝ) -
        ∑ j ∈ Finset.range n, (Nat.card F : ℝ) ^ j| ≤
      ((d - 1 : ℝ) ^ n) * Real.sqrt (Nat.card F) ^ (n - 1) := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet]
  exact abs_natCard_projectiveZeroSet_diagonalForm_sub_le hn hd hc

/-- Sharp Hasse–Weil bound `≤ (d - 1) * (d - 2) * √q` on `numberOfRationalPoints F` of a plane
diagonal curve (`n = 2`) over `Spec (.of F)`. -/
theorem abs_numberOfRationalPoints_diagonalForm_three_sub_le {F : Type u} [Field F] [Finite F]
    {d : ℕ} (hd : 1 ≤ d) {c : Fin 3 → F} (hc : ∀ i, c i ≠ 0) :
    |((projectiveHypersurface (isHomogeneous_diagonalForm c d) ↘ Spec (.of F)
          ).numberOfRationalPoints F : ℝ) - ((Nat.card F : ℝ) + 1)| ≤
      ((d - 1 : ℝ) * (d - 2 : ℝ)) * Real.sqrt (Nat.card F) := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet]
  exact abs_natCard_projectiveZeroSet_diagonalForm_three_sub_le hd hc

/-- **Hermitian maximal plane curve scheme point count.** For any quadratic extension `E / K` of a
finite field `K` (`[Module.Finite K E]` with `Module.finrank K E = 2`), the projective hypersurface
scheme of `hermitianCurvePoly E (Nat.card K)` over `Spec (.of E)` has `Nat.card K ^ 3 + 1`
`E`-rational points. -/
theorem numberOfRationalPoints_hermitianCurvePoly {K : Type*} {E : Type u} [Field K] [Finite K]
    [Field E] [Algebra K E] [Module.Finite K E] (hfin : Module.finrank K E = 2) :
    (projectiveHypersurface (isHomogeneous_hermitianCurvePoly E (Nat.card K)) ↘ Spec (.of E)
      ).numberOfRationalPoints E = Nat.card K ^ 3 + 1 := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet]
  exact natCard_projectiveZeroSet_hermitianCurvePoly hfin

/-- **Hermitian Hasse–Weil / Lang–Weil scheme equality.** For any quadratic extension `E / K` of a
finite field `K` (`[Module.Finite K E]` with `Module.finrank K E = 2`), the projective hypersurface
scheme of `hermitianCurvePoly E (Nat.card K)` achieves exact equality in the Hasse–Weil / Lang–Weil
bound. -/
theorem numberOfRationalPoints_hermitianCurvePoly_eq_hasseWeil {K : Type*} {E : Type u} [Field K]
    [Finite K] [Field E] [Algebra K E] [Module.Finite K E] (hfin : Module.finrank K E = 2) :
    ((projectiveHypersurface (isHomogeneous_hermitianCurvePoly E (Nat.card K)) ↘ Spec (.of E)
        ).numberOfRationalPoints E : ℝ) =
      ((Nat.card E : ℝ) + 1) +
        (((Nat.card K + 1 : ℝ) - 1) * ((Nat.card K + 1 : ℝ) - 2)) * Real.sqrt (Nat.card E) := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet]
  exact natCard_projectiveZeroSet_hermitianCurvePoly_eq_hasseWeil hfin

/-- **Quantitative projective diagonal scheme solvability beyond Chevalley–Warning.** Over a finite
field `F`, for `2 ≤ n`, `1 ≤ d`, and `c : Fin (n + 1) → F` with `∀ i, c i ≠ 0`, whenever
`(d - 1) ^ (2 * n) ≤ Nat.card F ^ (n - 1)`, the projective diagonal hypersurface scheme has at least
one `F`-rational point. -/
theorem one_le_numberOfRationalPoints_diagonalForm_of_pow_le {F : Type u} [Field F] [Finite F]
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) {c : Fin (n + 1) → F} (hc : ∀ i, c i ≠ 0)
    (hsolv : (d - 1) ^ (2 * n) ≤ Nat.card F ^ (n - 1)) :
    1 ≤ (projectiveHypersurface (isHomogeneous_diagonalForm c d) ↘ Spec (.of F)
      ).numberOfRationalPoints F := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet]
  have hne := nonempty_projectiveZeroSet_diagonalForm_of_pow_le hn hd hc hsolv
  have : Nonempty ((diagonalForm c d).projectiveZeroSet F) := hne.to_subtype
  have : Finite ((diagonalForm c d).projectiveZeroSet F) := inferInstance
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

end TauCeti.AlgebraicGeometry.projectiveHypersurface

end
