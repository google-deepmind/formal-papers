/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.PopovReduction

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Big-Cell Openness and Hypersurface Avoidance

This module proves the **Master Big-Cell and Hypersurface-Avoidance Theorem**
`TauCeti.PopovProof.exists_unipotent_surjective_avoiding`:

If `G(K)` acts generically `(r + 2)`-transitively on `G(K) / P_J(K)` over an algebraically closed
field `K` of characteristic zero, then for any enumeration
`ord : Fin m ≃ {γ // γ ∉ parabolicRoots t ht J}` of the opposite unipotent roots and any nonzero
polynomial `P : MvPolynomial (Fin r × Fin m) K`, there exists `coords : Fin r → Fin m → K` such
that `P(coords) ≠ 0` and the `(1, w₀)` quotient differential
`h ↦ (fun k ↦ π_{𝔲_J^-}(Ad(u(coords k))⁻¹ h))` is surjective from `𝔮_{J, K}` onto `(𝔲_J^-)^r`.

## Main declarations

- **Ordered opposite-unipotent products & big-cell tuples**: `unipotentProd`,
  `unipotentProd_eq_list_prod`, `unipotentProd_zero`, `bigCellTuple`, `bigCellTuple_eq_cons`,
  `bigCellTuple_zero`, `bigCellTuple_one`, `bigCellTuple_succ_succ`.
- **Big-cell hypersurface avoidance**: `exists_unipotent_surjective_avoiding`.
- **Orbit-invariant rational obstruction**: `not_isGenericallyTransitiveOnFlag_of_orbit_invariant`.
-/

public section

open scoped TensorProduct MatrixGroups
open TauCeti.DynkinType.ChevalleyDatum WithConv
open PaperLib.AlgebraicGeometry.SphericalFlagVariety.ChevalleyParabolic

namespace TauCeti.PopovProof

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable abbrev gaHopf (K : Type u) [Field K] : _root_.CommHopfAlgCat.{u} K :=
  AdditiveGroup.coordinateHopfAlgebra K

section BigCellAvoidance

variable {t : DynkinType} {ht : t.Valid} (D : DynkinType.ChevalleyDatum t ht)
variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]

omit [IsAlgClosed K] [CharZero K] in
/-- Ordered product of opposite root subgroup points along an enumeration `ord`. -/
noncomputable def unipotentProd {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin m → K) : D.points K :=
  ((List.finRange m).map fun s ↦
    D.rootSubgroupPoints (ord s).val K (Multiplicative.ofAdd (coords s))).prod

omit [IsAlgClosed K] [CharZero K] in
/-- Unfolding lemma expressing `unipotentProd` as an ordered list product along `ord`. -/
theorem unipotentProd_eq_list_prod {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin m → K) :
    unipotentProd D K ord coords =
      ((List.finRange m).map fun s ↦
        D.rootSubgroupPoints (ord s).val K (Multiplicative.ofAdd (coords s))).prod := by
  rfl

omit [IsAlgClosed K] [CharZero K] in
/-- Evaluating `unipotentProd` at the zero coordinate vector yields the identity `1`. -/
theorem unipotentProd_zero {J : Set (Fin t.rank)} {m : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J}) :
    unipotentProd D K ord 0 = 1 := by
  rw [unipotentProd_eq_list_prod]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  simp

private noncomputable abbrev bigCellDomain (J : Set (Fin t.rank)) (m r : ℕ) :
    _root_.CommHopfAlgCat.{u} K :=
  _root_.CommHopfAlgCat.of K
    (domainHopfAlgebra D K J (r + 2) ⊗[K] hopfPow K (hopfPow K (gaHopf K) m) r)

private instance bigCellDomain_finiteType (J : Set (Fin t.rank)) (m r : ℕ) :
    Algebra.FiniteType K (bigCellDomain D K J m r) :=
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K (domainHopfAlgebra D K J (r + 2)))
    (inferInstance : Algebra.FiniteType (domainHopfAlgebra D K J (r + 2))
      (domainHopfAlgebra D K J (r + 2) ⊗[K] hopfPow K (hopfPow K (gaHopf K) m) r))

private instance bigCellDomain_connected (J : Set (Fin t.rank)) (m r : ℕ) :
    ConnectedSpace (PrimeSpectrum (bigCellDomain D K J m r)) := by
  have hgc1 := (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K
    (domainHopfAlgebra D K J (r + 2))).mpr inferInstance
  have hgc2 := (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K
    (hopfPow K (hopfPow K (gaHopf K) m) r)).mpr inferInstance
  exact (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace K _).mp
    (TauCeti.geometricallyConnectedCommHopfAlgProperty.tensorProduct _ _ hgc1 hgc2)

private instance bigCellDomain_isDomain (J : Set (Fin t.rank)) (m r : ℕ) :
    IsDomain (bigCellDomain D K J m r) :=
  isDomain_of_connectedSpace_charZero (bigCellDomain D K J m r)

private noncomputable abbrev bcInclDom (J : Set (Fin t.rank)) (m r : ℕ) :
    domainHopfAlgebra D K J (r + 2) →ₐc[K] bigCellDomain D K J m r :=
  TauCeti.Bialgebra.TensorProduct.includeLeft (R := K)
    (H₁ := domainHopfAlgebra D K J (r + 2)) (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r)

private noncomputable abbrev bcInclU (J : Set (Fin t.rank)) (m r : ℕ) :
    hopfPow K (hopfPow K (gaHopf K) m) r →ₐc[K] bigCellDomain D K J m r :=
  TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
    (H₁ := domainHopfAlgebra D K J (r + 2)) (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r)

private noncomputable abbrev bcInclG (J : Set (Fin t.rank)) (m r : ℕ) :
    D.chevalleyHopfAlgebra K →ₐc[K] bigCellDomain D K J m r :=
  (bcInclDom D K J m r).comp
    (TauCeti.Bialgebra.TensorProduct.includeLeft (R := K)
      (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2)))

private noncomputable abbrev bcInclP (J : Set (Fin t.rank)) (m r : ℕ) (j : Fin (r + 2)) :
    D.parabolicHopfAlgebra K J →ₐc[K] bigCellDomain D K J m r :=
  (bcInclDom D K J m r).comp
    ((TauCeti.Bialgebra.TensorProduct.includeRight (R := K)
      (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2))).comp
      (hopfPowIn K (D.parabolicHopfAlgebra K J) j))

private noncomputable abbrev bcInclGA (J : Set (Fin t.rank)) (m r : ℕ)
    (k : Fin r) (s : Fin m) :
    gaHopf K →ₐc[K] bigCellDomain D K J m r :=
  (bcInclU D K J m r).comp
    ((hopfPowIn K (hopfPow K (gaHopf K) m) k).comp (hopfPowIn K (gaHopf K) s))

/-- The big-cell coordinate morphism dual to
`(a, p, t) ↦ (a p_0, a w_0 p_1, a u(t_0) p_2, ..., a u(t_{r-1}) p_{r+1})`. -/
private noncomputable def bigCellHom {J : Set (Fin t.rank)} {m : ℕ} (r : ℕ)
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J}) :
    hopfPow K (D.chevalleyHopfAlgebra K) (r + 2) →ₐ[K] bigCellDomain D K J m r :=
  let Q := D.chevalleyHopfAlgebra K
  let B := bigCellDomain D K J m r
  let πJ : Q →ₐc[K] D.parabolicHopfAlgebra K J :=
    (CommHopfAlgCat.mkQuotient Q (D.parabolicHopfIdeal K J)).hom
  let ptG : WithConv (Q →ₐ[K] B) := toConv (bcInclG D K J m r).toAlgHom
  let ptP (j : Fin (r + 2)) : WithConv (Q →ₐ[K] B) :=
    toConv ((bcInclP D K J m r j).comp πJ).toAlgHom
  let ptW0 : WithConv (Q →ₐ[K] B) :=
    AlgHom.mapValue (Algebra.ofId K B) ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))
  let ptU (k : Fin r) : WithConv (Q →ₐ[K] B) :=
    ((List.finRange m).map fun s ↦
      toConv ((bcInclGA D K J m r k s).comp
        (D.rootSubgroupBaseChangeMap K (ord s).val).hom).toAlgHom).prod
  let slot : Fin (r + 2) → (Q →ₐ[K] B) :=
    Fin.cons (ptG * ptP 0).ofConv
      (Fin.cons (ptG * ptW0 * ptP 1).ofConv
        (fun k ↦ (ptG * ptU k * ptP k.succ.succ).ofConv))
  hopfPowLift slot

omit [IsAlgClosed K] [CharZero K] in
private theorem mapDomain_comp_bigCellHom {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (y : WithConv (bigCellDomain D K J m r →ₐ[K] K)) :
    let πJ := (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K)
      (D.parabolicHopfIdeal K J)).hom
    let a := D.chevalleyPointsMulEquiv K (BialgHom.mapDomain (bcInclG D K J m r) y)
    let p (j : Fin (r + 2)) := D.chevalleyPointsMulEquiv K
      (BialgHom.mapDomain ((bcInclP D K J m r j).comp πJ) y)
    let coords (k : Fin r) (s : Fin m) : K :=
      Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
        (BialgHom.mapDomain (bcInclGA D K J m r k s) y))
    pointsAEquiv D K (r + 2) (toConv (y.ofConv.comp (bigCellHom D K r ord))) =
      Fin.cons (a * p 0)
        (Fin.cons (a * longestWeylPoint D K * p 1)
          (fun k ↦ a * unipotentProd D K ord (coords k) * p k.succ.succ)) := by
  let Q := D.chevalleyHopfAlgebra K
  let B := bigCellDomain D K J m r
  have hslot (j : Fin (r + 2)) :
      pointsAEquiv D K (r + 2) (toConv (y.ofConv.comp (bigCellHom D K r ord))) j =
        D.chevalleyPointsMulEquiv K
          (toConv ((y.ofConv.comp (bigCellHom D K r ord)).comp (hopfPowIn K Q j).toAlgHom)) := by
    rw [pointsAEquiv_apply]
    congr 1
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [BialgHom.mapDomain_apply]
    rfl
  funext j
  rw [hslot j]
  have hcomp_in : (y.ofConv.comp (bigCellHom D K r ord)).comp (hopfPowIn K Q j).toAlgHom =
      y.ofConv.comp ((bigCellHom D K r ord).comp (hopfPowIn K Q j).toAlgHom) := by
    ext x; rfl
  rw [hcomp_in, bigCellHom, hopfPowLift_comp_hopfPowIn]
  have hmv (f : WithConv (Q →ₐ[K] B)) :
      toConv (y.ofConv.comp f.ofConv) = AlgHom.mapValue (H := Q) y.ofConv f := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [AlgHom.mapValue_apply]
  have hmv_bialg (f : Q →ₐc[K] B) :
      AlgHom.mapValue (H := Q) y.ofConv (toConv f.toAlgHom) = BialgHom.mapDomain f y := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  have hmv_const :
      AlgHom.mapValue (H := Q) y.ofConv
        (AlgHom.mapValue (Algebra.ofId K B)
          ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))) =
        (D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K) := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply]
    rw [AlgHom.commutes]
    rfl
  refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun k ↦ ?_) j') j
  · simp only [Fin.cons_zero]
    rw [hmv, map_mul, map_mul, hmv_bialg, hmv_bialg]
  · simp only [Fin.cons_succ, Fin.cons_zero]
    rw [hmv]
    simp only [map_mul, hmv_bialg]
    congr 2
    rw [show y.ofConv.mapValue ((Algebra.ofId K _).mapValue
          ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))) =
        (D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K) from hmv_const,
      MulEquiv.apply_symm_apply]
  · simp only [Fin.cons_succ]
    rw [hmv]
    simp only [map_mul, map_list_prod, hmv_bialg]
    congr 2
    rw [unipotentProd, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ ↦ ?_
    change D.chevalleyPointsMulEquiv K
      (AlgHom.mapValue (H := Q) y.ofConv
        (toConv ((bcInclGA D K J m r k s).comp
          (D.rootSubgroupBaseChangeMap K (ord s).val).hom).toAlgHom)) = _
    rw [hmv_bialg, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    exact (D.chevalleyPointsMulEquiv_rootSubgroupBaseChangeMap K (ord s).val _).trans
      (congrArg (D.rootSubgroupPoints (ord s).val K) (ofAdd_toAdd _).symm)

omit [IsAlgClosed K] [CharZero K] in
private theorem dualNumberPoint_list_prod {H : Type u} [CommRing H] [HopfAlgebra K H]
    (l : List (Derivation K H (Bialgebra.CounitAlgebra K H K))) :
    (l.map Derivation.dualNumberPoint).prod = l.sum.dualNumberPoint := by
  induction l with
  | nil => simp [Derivation.dualNumberPoint_zero]
  | cons d l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.sum_cons, Derivation.dualNumberPoint_add]

omit [IsAlgClosed K] [CharZero K] in
private noncomputable abbrev bcQuotHom (J : Set (Fin t.rank)) :
    D.chevalleyHopfAlgebra K →ₐc[K] D.parabolicHopfAlgebra K J :=
  (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K) (D.parabolicHopfIdeal K J)).hom

omit [IsAlgClosed K] [CharZero K] in
private theorem dualNumberPoint_derivationComp_bigCellHom_slot
    {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (dB : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K))
    (j : Fin (r + 2)) :
    (derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) j)
      (derivationPrecomp (translatedAlgHom (bigCellHom D K r ord) 1)
        (counitAlgHom_comp_translatedAlgHom (bigCellHom D K r ord) 1) dB)).dualNumberPoint =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K))
        (AlgHom.mapValue (H := D.chevalleyHopfAlgebra K)
          (1 : WithConv (bigCellDomain D K J m r →ₐ[K] K)).ofConv
          (toConv ((bigCellHom D K r ord).comp
            (hopfPowIn K (D.chevalleyHopfAlgebra K) j).toAlgHom)))⁻¹ *
      AlgHom.mapValue (H := D.chevalleyHopfAlgebra K) dB.dualNumberPoint.ofConv
        (toConv ((bigCellHom D K r ord).comp
          (hopfPowIn K (D.chevalleyHopfAlgebra K) j).toAlgHom)) := by
  let Q := D.chevalleyHopfAlgebra K
  let B := bigCellDomain D K J m r
  let φ := bigCellHom D K r ord
  let φ_tr := translatedAlgHom φ 1
  let hφ_tr := counitAlgHom_comp_translatedAlgHom φ 1
  let pt0 : WithConv (hopfPow K Q (r + 2) →ₐ[K] K) :=
    toConv ((1 : WithConv (B →ₐ[K] K)).ofConv.comp φ)
  rw [← Derivation.mapDomain_dualNumberPoint, ← comp_dualNumberPoint φ_tr hφ_tr dB]
  have htr_eq : toConv (dB.dualNumberPoint.ofConv.comp φ_tr) =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K)) pt0⁻¹ *
        toConv (dB.dualNumberPoint.ofConv.comp φ) := by
    have hL1 := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv (1 : WithConv (B →ₐ[K] K))
      dB.dualNumberPoint
    rw [map_one, one_mul] at hL1
    have hL1' : dB.dualNumberPoint.ofConv.comp
        (HopfAlgebra.leftTranslationAlgEquiv (1 : WithConv (B →ₐ[K] K))).toAlgHom =
        dB.dualNumberPoint.ofConv := congrArg WithConv.ofConv hL1
    have hL2 := HopfAlgebra.toConv_comp_leftTranslationAlgEquiv pt0⁻¹
      (toConv (dB.dualNumberPoint.ofConv.comp φ))
    rw [ofConv_toConv] at hL2
    dsimp only [φ_tr]
    rw [translatedAlgHom_eq φ 1, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hL1', hL2]
  rw [htr_eq, map_mul]
  congr 1
  · rw [map_inv, map_inv, map_inv]
    congr 1
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [pt0, φ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
  · apply WithConv.ext; apply AlgHom.ext; intro x
    simp [φ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]

omit [IsAlgClosed K] [CharZero K] in
private theorem mapValue_one_bialg {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (f : H →ₐc[K] B) :
    AlgHom.mapValue (H := H) (1 : WithConv (B →ₐ[K] K)).ofConv (toConv f.toAlgHom) = 1 := by
  apply WithConv.ext; apply AlgHom.ext; intro x
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    AlgHom.convOne_apply]
  exact CoalgHomClass.counit_comp_apply f x

omit [IsAlgClosed K] [CharZero K] in
private theorem mapValue_dualNumberPoint_bialg {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (f : H →ₐc[K] B)
    (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
    AlgHom.mapValue (H := H) dB.dualNumberPoint.ofConv (toConv f.toAlgHom) =
      (derivationComp (B := K) f dB).dualNumberPoint := by
  rw [← Derivation.mapDomain_dualNumberPoint]
  apply WithConv.ext; apply AlgHom.ext; intro x
  simp [AlgHom.mapValue_apply, BialgHom.mapDomain_apply]

omit [IsAlgClosed K] [CharZero K] in
private theorem dualNumberPoint_conj_mul {H : Type u} [CommRing H] [HopfAlgebra K H]
    (w : WithConv (H →ₐ[K] K))
    (d₁ d₂ : Derivation K H (Bialgebra.CounitAlgebra K H K)) :
    AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w⁻¹ *
        (d₁.dualNumberPoint * AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w *
          d₂.dualNumberPoint) =
      (Derivation.adDerivation K (Derivation.pointInCounitAlgebra K w⁻¹) d₁ +
        d₂).dualNumberPoint := by
  have hinv : AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w =
      (AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w⁻¹)⁻¹ := by
    rw [map_inv, inv_inv]
  rw [← mul_assoc, ← mul_assoc, hinv, constDual_mul_dualNumberPoint_mul_inv,
    Derivation.dualNumberPoint_add]

omit [IsAlgClosed K] [CharZero K] in
private theorem mapValue_one_list_prod {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (l : List (H →ₐc[K] B)) :
    AlgHom.mapValue (H := H) (1 : WithConv (B →ₐ[K] K)).ofConv
      (l.map fun f ↦ toConv f.toAlgHom).prod = 1 := by
  rw [map_list_prod]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
  exact mapValue_one_bialg K f

omit [IsAlgClosed K] [CharZero K] in
private theorem mapValue_dualNumberPoint_list_prod {H B : Type u} [CommRing H] [HopfAlgebra K H]
    [CommRing B] [HopfAlgebra K B] (l : List (H →ₐc[K] B))
    (dB : Derivation K B (Bialgebra.CounitAlgebra K B K)) :
    AlgHom.mapValue (H := H) dB.dualNumberPoint.ofConv
      (l.map fun f ↦ toConv f.toAlgHom).prod =
      (l.map fun f ↦ derivationComp (B := K) f dB).sum.dualNumberPoint := by
  rw [map_list_prod, ← dualNumberPoint_list_prod, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun f _ ↦ mapValue_dualNumberPoint_bialg K f dB

omit [IsAlgClosed K] [CharZero K] in
private theorem derivationComp_bigCellHom_zero {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (dB : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K)) :
    derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 0)
        (derivationPrecomp (translatedAlgHom (bigCellHom D K r ord) 1)
          (counitAlgHom_comp_translatedAlgHom (bigCellHom D K r ord) 1) dB) =
      derivationComp (B := K) (bcInclG D K J m r) dB +
        derivationComp (B := K) ((bcInclP D K J m r 0).comp (bcQuotHom D K J)) dB := by
  have hslot : toConv ((bigCellHom D K r ord).comp
        (hopfPowIn K (D.chevalleyHopfAlgebra K) 0).toAlgHom) =
      toConv (bcInclG D K J m r).toAlgHom *
        toConv ((bcInclP D K J m r 0).comp (bcQuotHom D K J)).toAlgHom := by
    rw [bigCellHom, hopfPowLift_comp_hopfPowIn, Fin.cons_zero, toConv_ofConv]
  apply Derivation.dualNumberPoint_injective
  rw [dualNumberPoint_derivationComp_bigCellHom_slot D K ord dB 0, hslot]
  simp only [map_mul, mapValue_one_bialg, mul_one, inv_one, map_one, one_mul,
    mapValue_dualNumberPoint_bialg, Derivation.dualNumberPoint_add]

omit [IsAlgClosed K] [CharZero K] in
private theorem derivationComp_bigCellHom_one {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (dB : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K)) :
    derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) 1)
        (derivationPrecomp (translatedAlgHom (bigCellHom D K r ord) 1)
          (counitAlgHom_comp_translatedAlgHom (bigCellHom D K r ord) 1) dB) =
      Derivation.adDerivation K
        (Derivation.pointInCounitAlgebra K
          ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))⁻¹)
        (derivationComp (B := K) (bcInclG D K J m r) dB) +
        derivationComp (B := K) ((bcInclP D K J m r 1).comp (bcQuotHom D K J)) dB := by
  let w0 : WithConv (D.chevalleyHopfAlgebra K →ₐ[K] K) :=
    (D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K)
  have hslot : toConv ((bigCellHom D K r ord).comp
        (hopfPowIn K (D.chevalleyHopfAlgebra K) 1).toAlgHom) =
      toConv (bcInclG D K J m r).toAlgHom *
        AlgHom.mapValue (Algebra.ofId K (bigCellDomain D K J m r)) w0 *
        toConv ((bcInclP D K J m r 1).comp (bcQuotHom D K J)).toAlgHom := by
    have h1 : (1 : Fin (r + 2)) = Fin.succ 0 := rfl
    rw [bigCellHom, hopfPowLift_comp_hopfPowIn, h1, Fin.cons_succ, Fin.cons_zero, toConv_ofConv]
  have hc1 : AlgHom.mapValue (H := D.chevalleyHopfAlgebra K)
      (1 : WithConv (bigCellDomain D K J m r →ₐ[K] K)).ofConv
      (AlgHom.mapValue (Algebra.ofId K (bigCellDomain D K J m r)) w0) = w0 := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp [AlgHom.mapValue_apply]
  have hcd : AlgHom.mapValue (H := D.chevalleyHopfAlgebra K) dB.dualNumberPoint.ofConv
      (AlgHom.mapValue (Algebra.ofId K (bigCellDomain D K J m r)) w0) =
      AlgHom.mapValue (Algebra.ofId K (DualNumber K)) w0 := by
    apply WithConv.ext; apply AlgHom.ext; intro x
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, Algebra.ofId_apply]
    rw [AlgHom.commutes]
  apply Derivation.dualNumberPoint_injective
  rw [dualNumberPoint_derivationComp_bigCellHom_slot D K ord dB 1, hslot]
  simp only [map_mul, mapValue_one_bialg, one_mul, mul_one, hc1, hcd,
    mapValue_dualNumberPoint_bialg]
  exact dualNumberPoint_conj_mul K w0 _ _

omit [IsAlgClosed K] [CharZero K] in
private theorem derivationComp_bigCellHom_succ_succ {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (dB : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K)) (k : Fin r) :
    derivationComp (B := K) (hopfPowIn K (D.chevalleyHopfAlgebra K) k.succ.succ)
        (derivationPrecomp (translatedAlgHom (bigCellHom D K r ord) 1)
          (counitAlgHom_comp_translatedAlgHom (bigCellHom D K r ord) 1) dB) =
      derivationComp (B := K) (bcInclG D K J m r) dB +
        ((List.finRange m).map fun s ↦
          derivationComp (B := K)
            ((bcInclGA D K J m r k s).comp (D.rootSubgroupBaseChangeMap K
                (ord s).val).hom) dB).sum +
        derivationComp (B := K) ((bcInclP D K J m r k.succ.succ).comp (bcQuotHom D K J)) dB := by
  let l : List (D.chevalleyHopfAlgebra K →ₐc[K] bigCellDomain D K J m r) :=
    (List.finRange m).map fun s ↦
      (bcInclGA D K J m r k s).comp (D.rootSubgroupBaseChangeMap K (ord s).val).hom
  have hslot : toConv ((bigCellHom D K r ord).comp
        (hopfPowIn K (D.chevalleyHopfAlgebra K) k.succ.succ).toAlgHom) =
      toConv (bcInclG D K J m r).toAlgHom *
        (l.map fun f ↦ toConv f.toAlgHom).prod *
        toConv ((bcInclP D K J m r k.succ.succ).comp (bcQuotHom D K J)).toAlgHom := by
    rw [bigCellHom, hopfPowLift_comp_hopfPowIn, Fin.cons_succ, Fin.cons_succ, toConv_ofConv]
    simp only [l, List.map_map, Function.comp_def]
  apply Derivation.dualNumberPoint_injective
  rw [dualNumberPoint_derivationComp_bigCellHom_slot D K ord dB k.succ.succ, hslot]
  simp only [map_mul, mapValue_one_bialg, mapValue_one_list_prod, mul_one, inv_one, map_one,
    one_mul, mapValue_dualNumberPoint_bialg, mapValue_dualNumberPoint_list_prod,
    Derivation.dualNumberPoint_add]
  simp only [l, List.map_map, Function.comp_def]

private theorem rootSubgroup_tangent (γ : Fin t.numRoots) (c : K) :
    (chevalleyTangentEquiv D K).symm
        (derivationComp (B := K) (D.rootSubgroupBaseChangeMap K γ).hom
          ((AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c)) =
      c • ((1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
  apply (chevalleyTangentEquiv D K).injective
  rw [LinearEquiv.apply_symm_apply]
  apply HopfIdeal.quotientLieHom_injective (B := K) (D.chevalleyHopfIdeal K)
  apply (GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim).injective
  change GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _ =
    GeneralLinear.tangentLieEquivMatrix (R := K) (B := K) D.dim _
  rw [GeneralLinear.tangentLieEquivMatrix_apply, GeneralLinear.tangentLieEquivMatrix_apply,
    tangentMatrix_quotientLieHom_chevalleyTangentEquiv, map_smul]
  have hsc : (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm c =
      c • (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hsc, map_smul, map_smul, map_smul, tangentMatrix_quotientLieHom_rootSubgroupBaseChangeMap]

private noncomputable def bigCellDerivEquiv (J : Set (Fin t.rank)) (m r : ℕ) :
    Derivation K (bigCellDomain D K J m r)
        (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K) ≃ₗ[K]
      (Derivation K (D.chevalleyHopfAlgebra K)
          (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K) ×
        (Fin (r + 2) → Derivation K (D.parabolicHopfAlgebra K J)
          (Bialgebra.CounitAlgebra K (D.parabolicHopfAlgebra K J) K))) ×
      (Fin r → Fin m → K) :=
  ((Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J (r + 2))
    (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r)).toLinearEquiv).trans
    (LinearEquiv.prodCongr
      (((Derivation.tensorProductLieEquiv (R := K) (B := K)
          (H₁ := D.chevalleyHopfAlgebra K)
          (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2))).toLinearEquiv).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl K _)
          (hopfPowDerivEquiv K (D.parabolicHopfAlgebra K J) (r + 2))))
      ((hopfPowDerivEquiv K (hopfPow K (gaHopf K) m) r).trans
        (LinearEquiv.piCongrRight fun _ ↦
          (hopfPowDerivEquiv K (gaHopf K) m).trans
            (LinearEquiv.piCongrRight fun _ ↦
              AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)))))

omit [IsAlgClosed K] [CharZero K] in
private theorem bigCellDerivEquiv_G {J : Set (Fin t.rank)} {m r : ℕ}
    (d : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K)) :
    (bigCellDerivEquiv D K J m r d).1.1 = derivationComp (B := K) (bcInclG D K J m r) d := by
  let d1 := (Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J (r + 2))
    (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r) d).1
  have hd1 : d1 = derivationComp (B := K) (bcInclDom D K J m r) d :=
    congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
      (H₁ := domainHopfAlgebra D K J (r + 2))
      (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r) d)
  have hfst : (bigCellDerivEquiv D K J m r d).1.1 =
      (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := D.chevalleyHopfAlgebra K)
        (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2)) d1).1 := rfl
  rw [hfst, congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
    (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2)) d1),
    hd1]
  exact Derivation.ext fun a ↦ by
    simp only [derivationComp_apply, bcInclG]
    rfl

omit [IsAlgClosed K] [CharZero K] in
private theorem bigCellDerivEquiv_P {J : Set (Fin t.rank)} {m r : ℕ}
    (d : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K)) (j : Fin (r + 2)) :
    (bigCellDerivEquiv D K J m r d).1.2 j = derivationComp (B := K) (bcInclP D K J m r j) d := by
  let d1 := (Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J (r + 2))
    (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r) d).1
  have hd1 : d1 = derivationComp (B := K) (bcInclDom D K J m r) d :=
    congrArg Prod.fst (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
      (H₁ := domainHopfAlgebra D K J (r + 2))
      (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r) d)
  have hsnd : (bigCellDerivEquiv D K J m r d).1.2 j =
      hopfPowDerivEquiv K (D.parabolicHopfAlgebra K J) (r + 2)
        (Derivation.tensorProductLieEquiv (R := K) (B := K) (H₁ := D.chevalleyHopfAlgebra K)
          (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2)) d1).2 j := rfl
  rw [hsnd, congrArg Prod.snd (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
    (H₁ := D.chevalleyHopfAlgebra K) (H₂ := hopfPow K (D.parabolicHopfAlgebra K J) (r + 2)) d1),
    hopfPowDerivEquiv_apply, hd1]
  exact Derivation.ext fun a ↦ by
    simp only [derivationComp_apply, bcInclP]
    rfl

omit [IsAlgClosed K] [CharZero K] in
private theorem bigCellDerivEquiv_GA {J : Set (Fin t.rank)} {m r : ℕ}
    (d : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K)) (k : Fin r) (s : Fin m) :
    (bigCellDerivEquiv D K J m r d).2 k s = AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)
      (derivationComp (B := K) (bcInclGA D K J m r k s) d) := by
  let d2 := (Derivation.tensorProductLieEquiv (R := K) (B := K)
    (H₁ := domainHopfAlgebra D K J (r + 2))
    (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r) d).2
  have hd2 : d2 = derivationComp (B := K) (bcInclU D K J m r) d :=
    congrArg Prod.snd (Derivation.tensorProductLieEquiv_apply (R := K) (B := K)
      (H₁ := domainHopfAlgebra D K J (r + 2))
      (H₂ := hopfPow K (hopfPow K (gaHopf K) m) r) d)
  have hga : (bigCellDerivEquiv D K J m r d).2 k s =
      AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)
        (hopfPowDerivEquiv K (gaHopf K) m
          (hopfPowDerivEquiv K (hopfPow K (gaHopf K) m) r d2 k) s) := rfl
  rw [hga, hopfPowDerivEquiv_apply, hopfPowDerivEquiv_apply, hd2]
  exact congrArg (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K))
    (Derivation.ext fun a ↦ by
      simp only [derivationComp_apply, bcInclGA]
      rfl)

private theorem bigCellHom_sum_negUnipotent {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (dB : Derivation K (bigCellDomain D K J m r)
      (Bialgebra.CounitAlgebra K (bigCellDomain D K J m r) K))
    (k : Fin r) (v : K ⊗[ℚ] t.lieAlgebra ht)
    (hdGA : ∀ s : Fin m,
      derivationComp (B := K) (bcInclGA D K J m r k s) dB =
        (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm
          (((chevalleyLieBasis t ht).baseChange K).repr v (.inr (ord s).val))) :
    (chevalleyTangentEquiv D K).symm
        (((List.finRange m).map fun s ↦
          derivationComp (B := K)
            ((bcInclGA D K J m r k s).comp (D.rootSubgroupBaseChangeMap K (ord s).val).hom)
            dB).sum) = (projNegUnipotent t ht J K v).val := by
  classical
  let b := (chevalleyLieBasis t ht).baseChange K
  let f : Derivation K (D.chevalleyHopfAlgebra K)
      (Bialgebra.CounitAlgebra K (D.chevalleyHopfAlgebra K) K) →+ K ⊗[ℚ] t.lieAlgebra ht :=
    (chevalleyTangentEquiv D K).symm.toLinearMap.toAddMonoidHom
  change f _ = _
  rw [AddMonoidHom.map_list_sum, List.map_map, projNegUnipotent_val_eq_sum]
  have hterm (s : Fin m) :
      f (derivationComp (B := K)
          ((bcInclGA D K J m r k s).comp (D.rootSubgroupBaseChangeMap K (ord s).val).hom) dB) =
        b.repr v (.inr (ord s).val) • b (.inr (ord s).val) := by
    have hcomp : derivationComp (B := K)
        ((bcInclGA D K J m r k s).comp (D.rootSubgroupBaseChangeMap K (ord s).val).hom) dB =
        derivationComp (B := K) (D.rootSubgroupBaseChangeMap K (ord s).val).hom
          (derivationComp (B := K) (bcInclGA D K J m r k s) dB) :=
      Derivation.ext fun a ↦ by simp only [derivationComp_apply]; rfl
    change (chevalleyTangentEquiv D K).symm _ = _
    rw [hcomp, hdGA s, rootSubgroup_tangent]
    simp [b, Module.Basis.baseChange_apply]
  have hlist : (List.map
      (f ∘ fun s : Fin m ↦
        derivationComp (B := K)
          ((bcInclGA D K J m r k s).comp (D.rootSubgroupBaseChangeMap K (ord s).val).hom) dB)
      (List.finRange m)).sum =
      ∑ s : Fin m, b.repr v (.inr (ord s).val) • b (.inr (ord s).val) := by
    rw [← Fin.sum_univ_def]
    congr 1
    exact funext hterm
  rw [hlist, ← Finset.sum_coe_sort (Finset.univ.filter (fun γ : Fin t.numRoots ↦
    γ ∉ parabolicRoots t ht J))]
  exact Fintype.sum_equiv (ord.trans (Equiv.subtypeEquivRight fun γ ↦ by simp)) _ _ fun _ ↦ rfl

private theorem symm_chevalleyTangentEquiv_adDerivation_longestWeyl (X : K ⊗[ℚ] t.lieAlgebra ht) :
    (chevalleyTangentEquiv D K).symm
        (Derivation.adDerivation K
          (Derivation.pointInCounitAlgebra K
            ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))⁻¹)
          (chevalleyTangentEquiv D K X)) =
      adjointLieEquiv D K (longestWeylPoint D K)⁻¹ X := by
  apply (chevalleyTangentEquiv D K).injective
  rw [LinearEquiv.apply_symm_apply]
  have hpt : D.chevalleyPointsMulEquiv K
      ((D.chevalleyPointsMulEquiv K).symm (longestWeylPoint D K))⁻¹ =
      (longestWeylPoint D K)⁻¹ := by
    rw [map_inv, MulEquiv.apply_symm_apply]
  rw [← hpt, chevalleyTangentEquiv_adjointLieEquiv]

private theorem bigCellHom_injective {J : Set (Fin t.rank)} {m : ℕ} (r : ℕ)
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J}) :
    Function.Injective (bigCellHom D K r ord) := by
  classical
  let Q := D.chevalleyHopfAlgebra K
  let B := bigCellDomain D K J m r
  let φ_tr := translatedAlgHom (bigCellHom D K r ord) 1
  let hφ_tr := counitAlgHom_comp_translatedAlgHom (bigCellHom D K r ord) 1
  rw [← injective_translatedAlgHom_iff (bigCellHom D K r ord) 1]
  refine injective_of_injective_cotangent (hopfPow K Q (r + 2)) B φ_tr hφ_tr ?_
  rw [injective_cotangentMap_iff_surjective_derivationPrecomp]
  let eA : Derivation K (hopfPow K Q (r + 2)) (Bialgebra.CounitAlgebra K (hopfPow K Q (r + 2)) K)
      ≃ₗ[K] (Fin (r + 2) → K ⊗[ℚ] t.lieAlgebra ht) :=
    (hopfPowDerivEquiv K Q (r + 2)).trans
      (LinearEquiv.piCongrRight fun _ ↦ (chevalleyTangentEquiv D K).symm)
  intro dA
  let Z := eA dA
  obtain ⟨y0, hy0, y1, hy1, h01⟩ :=
    exists_add_adjoint_longestWeylPoint_eq D K J
      (adjointLieEquiv D K (longestWeylPoint D K) (Z 1) - Z 0)
  let X := Z 0 + y0
  have hY_mem (j : Fin (r + 2)) :
      ∃ dPj : Derivation K (D.parabolicHopfAlgebra K J)
          (Bialgebra.CounitAlgebra K (D.parabolicHopfAlgebra K J) K),
        (chevalleyTangentEquiv D K).symm (derivationComp (B := K) (bcQuotHom D K J) dPj) =
          (Fin.cons (α := fun _ ↦ K ⊗[ℚ] t.lieAlgebra ht) (-y0)
            (Fin.cons (α := fun _ ↦ K ⊗[ℚ] t.lieAlgebra ht) y1 (fun k ↦ Z k.succ.succ - X -
              (projNegUnipotent t ht J K (Z k.succ.succ - X)).val)) j) := by
    have hmem : (Fin.cons (α := fun _ ↦ K ⊗[ℚ] t.lieAlgebra ht) (-y0)
        (Fin.cons (α := fun _ ↦ K ⊗[ℚ] t.lieAlgebra ht) y1 (fun k ↦ Z k.succ.succ - X -
          (projNegUnipotent t ht J K (Z k.succ.succ - X)).val)) j) ∈
        LinearMap.range ((chevalleyTangentEquiv D K).symm.toLinearMap.comp
          (derivationComp (B := K) (bcQuotHom D K J))) := by
      rw [range_derivationComp_parabolic_eq D K J]
      refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun k ↦ ?_) j') j
      · exact (parabolicLieSubalgebra t ht J K).neg_mem hy0
      · exact hy1
      · exact sub_projNegUnipotent_mem_parabolic K J _
    exact hmem
  choose dP hdP using hY_mem
  let b := (chevalleyLieBasis t ht).baseChange K
  let c : Fin r → Fin m → K := fun k s ↦ b.repr (Z k.succ.succ - X) (.inr (ord s).val)
  let eB := bigCellDerivEquiv D K J m r
  let dB := eB.symm ((chevalleyTangentEquiv D K X, dP), c)
  have hdG : derivationComp (B := K) (bcInclG D K J m r) dB = chevalleyTangentEquiv D K X :=
    (bigCellDerivEquiv_G D K dB).symm.trans
      (congrArg (fun p ↦ p.1.1) (eB.apply_symm_apply ((chevalleyTangentEquiv D K X, dP), c)))
  have hdP_eval (j : Fin (r + 2)) :
      derivationComp (B := K) (bcInclP D K J m r j) dB = dP j :=
    (bigCellDerivEquiv_P D K dB j).symm.trans
      (congrArg (fun p ↦ p.1.2 j) (eB.apply_symm_apply ((chevalleyTangentEquiv D K X, dP), c)))
  have hdGA_eval (k : Fin r) (s : Fin m) :
      derivationComp (B := K) (bcInclGA D K J m r k s) dB =
        (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).symm (c k s) :=
    (AdditiveGroup.gaTangentLinearEquiv (R := K) (B := K)).injective
      (((bigCellDerivEquiv_GA D K dB k s).symm.trans
        (congrArg (fun p ↦ p.2 k s)
          (eB.apply_symm_apply ((chevalleyTangentEquiv D K X, dP), c)))).trans
        (LinearEquiv.apply_symm_apply _ _).symm)
  have hdP_comp (j : Fin (r + 2)) :
      derivationComp (B := K) ((bcInclP D K J m r j).comp (bcQuotHom D K J)) dB =
        derivationComp (B := K) (bcQuotHom D K J) (dP j) := by
    rw [← hdP_eval j]
    exact Derivation.ext fun a ↦ by simp only [derivationComp_apply]; rfl
  refine ⟨dB, eA.injective (funext fun j ↦ ?_)⟩
  change (chevalleyTangentEquiv D K).symm
    (hopfPowDerivEquiv K Q (r + 2) (derivationPrecomp φ_tr hφ_tr dB) j) = Z j
  rw [hopfPowDerivEquiv_apply]
  refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun k ↦ ?_) j') j
  · rw [derivationComp_bigCellHom_zero D K ord dB, map_add, hdG, LinearEquiv.symm_apply_apply,
      hdP_comp 0, hdP 0]
    simp [X]
  · have h1_idx : (Fin.succ 0 : Fin (r + 2)) = 1 := rfl
    rw [h1_idx, derivationComp_bigCellHom_one D K ord dB, map_add, hdG,
      symm_chevalleyTangentEquiv_adDerivation_longestWeyl, hdP_comp 1, hdP 1, ← h1_idx]
    simp only [Fin.cons_succ, Fin.cons_zero]
    apply (adjointLieEquiv D K (longestWeylPoint D K)).injective
    rw [map_add]
    change adjointLieEquiv D K (longestWeylPoint D K)
        (adjointLieEquiv D K (longestWeylPoint D K)⁻¹ X) +
        adjointLieEquiv D K (longestWeylPoint D K) y1 =
      adjointLieEquiv D K (longestWeylPoint D K) (Z (Fin.succ 0))
    rw [adjointLieEquiv_apply_inv, h1_idx]
    calc X + adjointLieEquiv D K (longestWeylPoint D K) y1
        = Z 0 + (y0 + adjointLieEquiv D K (longestWeylPoint D K) y1) := by dsimp only [X]; abel
      _ = Z 0 + (adjointLieEquiv D K (longestWeylPoint D K) (Z 1) - Z 0) := by rw [h01]
      _ = adjointLieEquiv D K (longestWeylPoint D K) (Z 1) := by abel
  · rw [derivationComp_bigCellHom_succ_succ D K ord dB k, map_add, map_add, hdG,
      LinearEquiv.symm_apply_apply, hdP_comp k.succ.succ, hdP k.succ.succ,
      bigCellHom_sum_negUnipotent D K ord dB k (Z k.succ.succ - X) (hdGA_eval k)]
    simp only [Fin.cons_succ]
    abel

omit [IsAlgClosed K] [CharZero K] in
/-- Evaluation of a polynomial in `MvPolynomial (Fin r × Fin m) K` embedded into `bigCellDomain`. -/
private noncomputable def mvPolyToBigCell {J : Set (Fin t.rank)} {m r : ℕ} :
    MvPolynomial (Fin r × Fin m) K →ₐ[K] bigCellDomain D K J m r :=
  MvPolynomial.aeval fun p : Fin r × Fin m ↦
    bcInclGA D K J m r p.1 p.2 (SymmetricAlgebra.ι K K 1)

omit [IsAlgClosed K] [CharZero K] in
private theorem eval_mvPolyToBigCell {J : Set (Fin t.rank)} {m r : ℕ}
    (y : WithConv (bigCellDomain D K J m r →ₐ[K] K)) (P : MvPolynomial (Fin r × Fin m) K) :
    y.ofConv (mvPolyToBigCell D K (J := J) P) =
      MvPolynomial.eval (fun p : Fin r × Fin m ↦
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
          (BialgHom.mapDomain (bcInclGA D K J m r p.1 p.2) y))) P := by
  have hcomp : y.ofConv.comp (mvPolyToBigCell D K (J := J)) =
      MvPolynomial.aeval (fun p : Fin r × Fin m ↦
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
          (BialgHom.mapDomain (bcInclGA D K J m r p.1 p.2) y))) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [mvPolyToBigCell, BialgHom.mapDomain_apply, AdditiveGroup.toAdd_gaPointsMulEquiv]
  exact DFunLike.congr_fun hcomp P

omit [IsAlgClosed K] in
private theorem mvPolyToBigCell_ne_zero {J : Set (Fin t.rank)} {m r : ℕ}
    {P : MvPolynomial (Fin r × Fin m) K} (hP : P ≠ 0) :
    mvPolyToBigCell D K (J := J) P ≠ 0 := by
  have hex : ∃ c : Fin r × Fin m → K, MvPolynomial.eval c P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun c ↦ by rw [h c, map_zero])
  obtain ⟨c, hc⟩ := hex
  let ptU : WithConv (hopfPow K (hopfPow K (gaHopf K) m) r →ₐ[K] K) :=
    (hopfPowPointsMulEquiv K (hopfPow K (gaHopf K) m) K r).symm fun k ↦
      (hopfPowPointsMulEquiv K (gaHopf K) K m).symm fun s ↦
        (AdditiveGroup.gaPointsMulEquiv (R := K) (A := K)).symm (Multiplicative.ofAdd (c (k, s)))
  let y : WithConv (bigCellDomain D K J m r →ₐ[K] K) :=
    toConv (Algebra.TensorProduct.lift
      (1 : WithConv (domainHopfAlgebra D K J (r + 2) →ₐ[K] K)).ofConv
      ptU.ofConv fun _ _ ↦ Commute.all _ _)
  intro h0
  apply hc
  have hy := congrArg y.ofConv h0
  rw [map_zero, eval_mvPolyToBigCell] at hy
  have hcoord : (fun p : Fin r × Fin m ↦
      Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
        (BialgHom.mapDomain (bcInclGA D K J m r p.1 p.2) y))) = c := by
    funext ⟨k, s⟩
    rw [AdditiveGroup.toAdd_gaPointsMulEquiv, BialgHom.mapDomain_apply]
    change y.ofConv (bcInclGA D K J m r k s (SymmetricAlgebra.ι K K 1)) = c (k, s)
    have h1 : y.ofConv (bcInclU D K J m r
        (hopfPowIn K (hopfPow K (gaHopf K) m) k
          (hopfPowIn K (gaHopf K) s (SymmetricAlgebra.ι K K 1)))) =
        ptU.ofConv (hopfPowIn K (hopfPow K (gaHopf K) m) k
          (hopfPowIn K (gaHopf K) s (SymmetricAlgebra.ι K K 1))) := by
      rw [bcInclU, TauCeti.Bialgebra.TensorProduct.includeRight_apply]
      change Algebra.TensorProduct.lift
        (1 : WithConv (domainHopfAlgebra D K J (r + 2) →ₐ[K] K)).ofConv
        ptU.ofConv (fun _ _ ↦ Commute.all _ _) (1 ⊗ₜ[K] _) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rw [bcInclGA, BialgHom.comp_apply, BialgHom.comp_apply, h1]
    have h2 := congrFun
      ((hopfPowPointsMulEquiv K (hopfPow K (gaHopf K) m) K r).apply_symm_apply
        (fun k' ↦ (hopfPowPointsMulEquiv K (gaHopf K) K m).symm fun s' ↦
          (AdditiveGroup.gaPointsMulEquiv (R := K) (A := K)).symm
            (Multiplicative.ofAdd (c (k', s'))))) k
    rw [hopfPowPointsMulEquiv_apply] at h2
    have h3 := congrFun (congrArg (hopfPowPointsMulEquiv K (gaHopf K) K m) h2) s
    rw [MulEquiv.apply_symm_apply, hopfPowPointsMulEquiv_apply] at h3
    have h4 := congrArg (fun u ↦ Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv u)) h3
    simpa [BialgHom.mapDomain_apply, AdditiveGroup.toAdd_gaPointsMulEquiv] using h4
  rwa [hcoord] at hy

omit [IsAlgClosed K] [CharZero K] in
/-- Standard `(r + 2)`-tuple `(1, w₀, u(coords 0), ..., u(coords (r - 1)))` on the big cell. -/
noncomputable def bigCellTuple {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin r → Fin m → K) : Fin (r + 2) → D.points K :=
  Fin.cons (α := fun _ ↦ D.points K) 1
    (Fin.cons (α := fun _ ↦ D.points K) (longestWeylPoint D K)
      (fun k ↦ unipotentProd D K ord (coords k)))

omit [IsAlgClosed K] [CharZero K] in
/-- Unfolding lemma expressing `bigCellTuple` via iterated `Fin.cons` on `1`, `w₀`, and
`unipotentProd`. -/
theorem bigCellTuple_eq_cons {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin r → Fin m → K) :
    bigCellTuple D K ord coords =
      Fin.cons (α := fun _ ↦ D.points K) 1
        (Fin.cons (α := fun _ ↦ D.points K) (longestWeylPoint D K)
          (fun k ↦ unipotentProd D K ord (coords k))) := by
  rfl

omit [IsAlgClosed K] [CharZero K] in
/-- The zeroth entry of `bigCellTuple` is the identity `1`. -/
theorem bigCellTuple_zero {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin r → Fin m → K) :
    bigCellTuple D K ord coords 0 = 1 := by
  rw [bigCellTuple_eq_cons, Fin.cons_zero]

omit [IsAlgClosed K] [CharZero K] in
/-- The first entry of `bigCellTuple` is the longest Weyl representative `longestWeylPoint`. -/
theorem bigCellTuple_one {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin r → Fin m → K) :
    bigCellTuple D K ord coords 1 = longestWeylPoint D K := by
  rw [bigCellTuple_eq_cons]
  rfl

omit [IsAlgClosed K] [CharZero K] in
/-- Entry `k.succ.succ` of `bigCellTuple` is `unipotentProd D K ord (coords k)`. -/
theorem bigCellTuple_succ_succ {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (coords : Fin r → Fin m → K) (k : Fin r) :
    bigCellTuple D K ord coords k.succ.succ = unipotentProd D K ord (coords k) := by
  rw [bigCellTuple_eq_cons, Fin.cons_succ, Fin.cons_succ]

private theorem exists_bigCell_orbit_avoiding {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    {g : Fin (r + 2) → D.points K}
    (hinj : Function.Injective (psiAlgHom D K J g))
    (P : MvPolynomial (Fin r × Fin m) K) (hP : P ≠ 0) :
    ∃ (coords : Fin r → Fin m → K) (aPt cG : D.points K)
      (pPt qPt : Fin (r + 2) → D.points K),
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) P ≠ 0 ∧
      (∀ j, pPt j ∈ D.standardParabolic K J) ∧
      (∀ j, qPt j ∈ D.standardParabolic K J) ∧
      (∀ j, aPt * bigCellTuple D K ord coords j * pPt j = cG * g j * qPt j) := by
  let A := hopfPow K (D.chevalleyHopfAlgebra K) (r + 2)
  let B0 := domainHopfAlgebra D K J (r + 2)
  let B := bigCellDomain D K J m r
  obtain ⟨a, ha_ne, hcov⟩ :=
    (injective_iff_exists_nonempty_basicOpen_subset_range_points A B0 (psiAlgHom D K J g)).mp hinj
  have hba_ne : bigCellHom D K r ord a ≠ 0 := fun h0 ↦
    ha_ne ((bigCellHom_injective D K r ord) (h0.trans (map_zero _).symm))
  have hprod_ne : bigCellHom D K r ord a * mvPolyToBigCell D K (J := J) P ≠ 0 :=
    mul_ne_zero hba_ne (mvPolyToBigCell_ne_zero D K hP)
  obtain ⟨y, hy_ne⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) hprod_ne
  rw [map_mul] at hy_ne
  have hya : y (bigCellHom D K r ord a) ≠ 0 := left_ne_zero_of_mul hy_ne
  have hyP : y (mvPolyToBigCell D K (J := J) P) ≠ 0 := right_ne_zero_of_mul hy_ne
  let yC : WithConv (B →ₐ[K] K) := toConv y
  let πJ := (CommHopfAlgCat.mkQuotient (D.chevalleyHopfAlgebra K) (D.parabolicHopfIdeal K J)).hom
  let aPt := D.chevalleyPointsMulEquiv K (BialgHom.mapDomain (bcInclG D K J m r) yC)
  let pPt (j : Fin (r + 2)) := D.chevalleyPointsMulEquiv K
    (BialgHom.mapDomain ((bcInclP D K J m r j).comp πJ) yC)
  let coords (k : Fin r) (s : Fin m) : K :=
    Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv
      (BialgHom.mapDomain (bcInclGA D K J m r k s) yC))
  have hp_mem (j : Fin (r + 2)) : pPt j ∈ D.standardParabolic K J := by
    rw [← D.map_quotientPointsSubgroup_parabolicHopfIdeal K J]
    exact ⟨BialgHom.mapDomain ((bcInclP D K J m r j).comp πJ) yC,
      ⟨BialgHom.mapDomain (bcInclP D K J m r j) yC,
        (DFunLike.congr_fun (BialgHom.mapDomain_comp (bcInclP D K J m r j) πJ) yC).symm⟩, rfl⟩
  let hPt : Fin (r + 2) → D.points K :=
    pointsAEquiv D K (r + 2) (toConv (y.comp (bigCellHom D K r ord)))
  have hz_cov :
      ∃ y' : B0 →ₐ[K] K, y'.comp (psiAlgHom D K J g) = y.comp (bigCellHom D K r ord) :=
    hcov (y.comp (bigCellHom D K r ord)) hya
  have horb : (fun j ↦ (hPt j : D.points K ⧸ D.standardParabolic K J)) ∈
      MulAction.orbit (D.points K) (fun j ↦ (g j : D.points K ⧸ D.standardParabolic K J)) := by
    rw [← exists_comp_psiAlgHom_iff D K g hPt]
    obtain ⟨y', hy'⟩ := hz_cov
    refine ⟨y', ?_⟩
    have hEq : ((pointsAEquiv D K (r + 2)).symm hPt).ofConv = y.comp (bigCellHom D K r ord) := by
      simp [hPt]
    rwa [hEq]
  obtain ⟨cG, hcG⟩ := horb
  have hcoset (j : Fin (r + 2)) : ∃ qj ∈ D.standardParabolic K J, hPt j = cG * g j * qj := by
    have hj := congrFun hcG j
    change ((cG * g j : D.points K) : D.points K ⧸ D.standardParabolic K J) =
      (hPt j : D.points K ⧸ D.standardParabolic K J) at hj
    rw [QuotientGroup.eq] at hj
    refine ⟨(cG * g j)⁻¹ * hPt j, hj, ?_⟩
    group
  choose qPt hq_mem hq_eq using hcoset
  have hPt_eq (j : Fin (r + 2)) : hPt j = aPt * bigCellTuple D K ord coords j * pPt j := by
    have hmap := mapDomain_comp_bigCellHom D K ord yC
    have hj := congrFun hmap j
    change hPt j = _ at hj
    rw [hj]
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun k ↦ ?_) j') j
    · simp only [bigCellTuple, Fin.cons_zero, mul_one]; rfl
    · simp only [bigCellTuple, Fin.cons_succ, Fin.cons_zero]; rfl
    · simp only [bigCellTuple, Fin.cons_succ]; rfl
  refine ⟨coords, aPt, cG, pPt, qPt, ?_, hp_mem, hq_mem, fun j ↦ (hPt_eq j).symm.trans (hq_eq j)⟩
  rwa [← eval_mvPolyToBigCell D K yC P]

/-- **Master Big-Cell and Hypersurface-Avoidance Theorem**:
if `G(K)` acts generically `(r + 2)`-transitively on `G(K) / P_J(K)`, then for any enumeration
`ord : Fin m ≃ {γ // γ ∉ parabolicRoots t ht J}` and any nonzero polynomial
`P : MvPolynomial (Fin r × Fin m) K`, there exists a tuple `coords : Fin r → Fin m → K` such that
`P(coords) ≠ 0` and the `(1, w₀)` quotient differential
`h ↦ (fun k ↦ π_{𝔲_J^-}(Ad(u(coords k))⁻¹ h))` is surjective from `𝔮_{J, K}` onto `(𝔲_J^-)^r`. -/
theorem exists_unipotent_surjective_avoiding {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (hgen : IsGenericallyTransitiveOnFlag D K J (r + 2))
    (P : MvPolynomial (Fin r × Fin m) K) (hP : P ≠ 0) :
    ∃ coords : Fin r → Fin m → K,
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) P ≠ 0 ∧
      Function.Surjective
        (fun h : parabolicIntersectOpp D K J ↦ fun k : Fin r ↦
          projNegUnipotent t ht J K
            (adjointLieEquiv D K (unipotentProd D K ord (coords k))⁻¹ h.val)) := by
  let A := hopfPow K (D.chevalleyHopfAlgebra K) (r + 2)
  let B0 := domainHopfAlgebra D K J (r + 2)
  obtain ⟨g, hinj⟩ :=
    (isGenericallyTransitiveOnFlag_iff_exists_injective_psiAlgHom D K J (r + 2)).mp hgen
  obtain ⟨y0, hcot⟩ := exists_point_injective_cotangent_of_injective A B0 (psiAlgHom D K J g) hinj
  have hsurj_g : IsSurjectiveAdjoint D K J g :=
    (injective_cotangent_translated_psiAlgHom_iff D K g y0).mp hcot
  obtain ⟨coords, aPt, cG, pPt, qPt, hP_ne, hp_mem, hq_mem, heq⟩ :=
    exists_bigCell_orbit_avoiding D K ord hinj P hP
  have hsurj_h : IsSurjectiveAdjoint D K J
      (fun j ↦ aPt * bigCellTuple D K ord coords j * pPt j) := by
    have h1 : (fun j ↦ aPt * bigCellTuple D K ord coords j * pPt j) =
        fun j ↦ (cG * g j) * qPt j := funext heq
    rw [h1, isSurjectiveAdjoint_right_mul D K _ qPt hq_mem, isSurjectiveAdjoint_left_mul]
    exact hsurj_g
  rw [isSurjectiveAdjoint_right_mul D K _ pPt hp_mem, isSurjectiveAdjoint_left_mul] at hsurj_h
  exact ⟨coords, hP_ne, (isSurjectiveAdjoint_cons_one_longest_iff K D J _).mp hsurj_h⟩

/-- **Zero-Derivative Orbit-Invariant Rational Obstruction**:
if a function `I : (Fin (r + 2) → D.points K) → K` is invariant under left diagonal `G(K)`-action
and right `P_J(K)^{r+2}`-action, and on the big cell coincides with a non-constant rational
function `N / D_poly` away from `W_poly * D_poly = 0`, then `G(K)` cannot act generically
`(r + 2)`-transitively on `G(K) / P_J(K)`. -/
theorem not_isGenericallyTransitiveOnFlag_of_orbit_invariant {J : Set (Fin t.rank)} {m r : ℕ}
    (ord : Fin m ≃ {γ : Fin t.numRoots // γ ∉ parabolicRoots t ht J})
    (I : (Fin (r + 2) → D.points K) → K)
    (hinv : ∀ (g : Fin (r + 2) → D.points K) (a : D.points K) (p : Fin (r + 2) → D.points K),
      (∀ j, p j ∈ D.standardParabolic K J) → I (fun j ↦ a * g j * p j) = I g)
    (N D_poly W_poly : MvPolynomial (Fin r × Fin m) K)
    (hW : W_poly ≠ 0) (hD : D_poly ≠ 0)
    (heval : ∀ coords : Fin r → Fin m → K,
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W_poly ≠ 0 →
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) D_poly ≠ 0 →
      I (bigCellTuple D K ord coords) =
        MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) N /
          MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) D_poly)
    (hnonconst : ∃ c₁ c₂ : Fin r × Fin m → K,
      MvPolynomial.eval c₁ N * MvPolynomial.eval c₂ D_poly ≠
        MvPolynomial.eval c₂ N * MvPolynomial.eval c₁ D_poly) :
    ¬ IsGenericallyTransitiveOnFlag D K J (r + 2) := by
  intro hgen
  obtain ⟨g, hinj⟩ :=
    (isGenericallyTransitiveOnFlag_iff_exists_injective_psiAlgHom D K J (r + 2)).mp hgen
  let Q : MvPolynomial (Fin r × Fin m) K := N - MvPolynomial.C (I g) * D_poly
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    obtain ⟨c₁, c₂, hne⟩ := hnonconst
    have he1 : MvPolynomial.eval c₁ N = I g * MvPolynomial.eval c₁ D_poly := by
      have h := congrArg (MvPolynomial.eval c₁) hQ0
      simp only [Q, map_sub, map_mul, MvPolynomial.eval_C, map_zero, sub_eq_zero] at h
      exact h
    have he2 : MvPolynomial.eval c₂ N = I g * MvPolynomial.eval c₂ D_poly := by
      have h := congrArg (MvPolynomial.eval c₂) hQ0
      simp only [Q, map_sub, map_mul, MvPolynomial.eval_C, map_zero, sub_eq_zero] at h
      exact h
    apply hne
    rw [he1, he2]
    ring
  have hR_ne : W_poly * D_poly * Q ≠ 0 := mul_ne_zero (mul_ne_zero hW hD) hQ_ne
  obtain ⟨coords, aPt, cG, pPt, qPt, hR_eval, hp_mem, hq_mem, heq⟩ :=
    exists_bigCell_orbit_avoiding D K ord hinj (W_poly * D_poly * Q) hR_ne
  simp only [map_mul] at hR_eval
  have hWD : MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W_poly *
      MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) D_poly ≠ 0 :=
    left_ne_zero_of_mul hR_eval
  have hW_ev : MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) W_poly ≠ 0 :=
    left_ne_zero_of_mul hWD
  have hD_ev : MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) D_poly ≠ 0 :=
    right_ne_zero_of_mul hWD
  have hQ_ev : MvPolynomial.eval (fun p : Fin r × Fin m ↦ coords p.1 p.2) Q ≠ 0 :=
    right_ne_zero_of_mul hR_eval
  have hI_eq : I (bigCellTuple D K ord coords) = I g := by
    have h1 := hinv (bigCellTuple D K ord coords) aPt pPt hp_mem
    have h2 := hinv g cG qPt hq_mem
    rw [← h1, ← h2]
    exact congrArg I (funext heq)
  have hfrac := hI_eq.symm.trans (heval coords hW_ev hD_ev)
  apply hQ_ev
  simp only [Q, map_sub, map_mul, MvPolynomial.eval_C, sub_eq_zero]
  exact (eq_div_iff hD_ev).mp hfrac |>.symm

end BigCellAvoidance

end TauCeti.PopovProof
