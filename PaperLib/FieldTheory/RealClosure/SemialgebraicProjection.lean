module

public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine

import PaperLib.FieldTheory.IsRealClosed.Basic
import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import PaperLib.ModelTheory.OMinimality.RealClosedField
import TauCeti.FieldTheory.RealClosure.Hom
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Abstract Tarski–Seidenberg Theorem, Quantifier Elimination, Model Completeness, and O-Minimality

This module proves semialgebraic projection closure, quantifier elimination, o-minimality, and
Robinson's model-completeness and transfer theorems over arbitrary ordered real closed fields—with
no Archimedean, metric, or Dedekind-completeness hypothesis—building on
`TauCeti.Geometry.RealAlgebraic.Semialgebraic`, `TauCeti.Geometry.RealAlgebraic.SignDetermination`,
`PaperLib.FieldTheory.IsRealClosed`, and `PaperLib.ModelTheory.Geometric.OMinimal`.

## Main declarations

- `IsRealClosed.instHasSemialgebraicProjections`, `isSemialgebraic_image_comp_inr`,
  `isSemialgebraic_image_eval`
- `IsRealClosed.exists_isQF_formula_realize_iff`, `exists_isQF_formula_realize_iff_canonical`,
  `exists_isQF_boundedFormula_realize_iff`, `exists_isQF_boundedFormula_realize_iff_canonical`,
  `isSemialgebraic_iff_definable_orderRing`, `isSemialgebraic_iff_definable_orderRing_canonical`,
  `isSemialgebraic_iff_definable_ring`, `isSemialgebraic_iff_definable_ring_canonical`
- `IsRealClosed.isSemialgebraic_fin_one_iff_isFiniteUnionOfPointsAndIntervals`,
  `isSemialgebraic_unit_iff_isFiniteUnionOfPointsAndIntervals`, `instIsOMinimalOrderRing`,
  `instIsOMinimalRing`, `isOMinimal_orderRing_canonical`, `isOMinimal_ring_canonical`
- `IsRealClosed.toOrderRingElementaryEmbedding`, `toRingElementaryEmbedding`,
  `elementarilyEquivalent_orderRing`, `elementarilyEquivalent_orderRing_canonical`,
  `elementarilyEquivalent_ring`, `elementarilyEquivalent_ring_canonical`
- `Hyperreal.isOMinimal_and_elementarilyEquivalent_real`, `not_exists_isLUB_archimedeanSubring`,
  `not_definable₁_archimedeanSubring`,
  `IsRealClosed.rat_definable_isSquare_and_not_hasSemialgebraicProjections`
-/

@[expose] public section

universe u v w

open Polynomial SignType Set TauCeti TauCeti.SignDetermination FirstOrder FirstOrder.Language
open scoped Matrix


private structure RingSignCond (B : Type*) where
  (len : ℕ) (elem : Fin len → B) (pred : (Fin len → SignType) → Prop)

private def RingSignCond.Holds {B R : Type*} [LinearOrder R] [Zero R]
    (C : RingSignCond B) (φ : B → R) : Prop := C.pred fun i ↦ sign (φ (C.elem i))

private def RingSignCond.const (B : Type*) (P : Prop) : RingSignCond B :=
  ⟨0, finZeroElim, fun _ ↦ P⟩

private def RingSignCond.signEq {B : Type*} (b : B) (s : SignType) : RingSignCond B :=
  ⟨1, ![b], fun v ↦ v 0 = s⟩

private def RingSignCond.not {B : Type*} (C : RingSignCond B) : RingSignCond B :=
  ⟨C.len, C.elem, fun v ↦ ¬ C.pred v⟩

private def RingSignCond.and {B : Type*} (C₁ C₂ : RingSignCond B) : RingSignCond B :=
  ⟨C₁.len + C₂.len, Fin.append C₁.elem C₂.elem, fun v ↦
    C₁.pred (fun i ↦ v (Fin.castAdd C₂.len i)) ∧ C₂.pred (fun j ↦ v (Fin.natAdd C₁.len j))⟩

private def RingSignCond.or {B : Type*} (C₁ C₂ : RingSignCond B) : RingSignCond B :=
  ⟨C₁.len + C₂.len, Fin.append C₁.elem C₂.elem, fun v ↦
    C₁.pred (fun i ↦ v (Fin.castAdd C₂.len i)) ∨ C₂.pred (fun j ↦ v (Fin.natAdd C₁.len j))⟩

private noncomputable def RingSignCond.ofFinsetAll {B ι : Type*} (s : Finset ι)
    (f : ι → RingSignCond B) : RingSignCond B :=
  (s.toList.map f).foldr RingSignCond.and (.const B True)

private noncomputable def RingSignCond.ofFinsetAny {B ι : Type*} (s : Finset ι)
    (f : ι → RingSignCond B) : RingSignCond B :=
  (s.toList.map f).foldr RingSignCond.or (.const B False)

section RingSignCondLemmas
variable {B R : Type*} [LinearOrder R] [Zero R] {φ : B → R}

private lemma RingSignCond.holds_const (P : Prop) : (RingSignCond.const B P).Holds φ ↔ P := Iff.rfl

private lemma RingSignCond.holds_signEq (b : B) (s : SignType) :
    (RingSignCond.signEq b s).Holds φ ↔ sign (φ b) = s := by simp [Holds, signEq]

private lemma RingSignCond.holds_not (C : RingSignCond B) : C.not.Holds φ ↔ ¬ C.Holds φ := Iff.rfl

private lemma RingSignCond.holds_and (C₁ C₂ : RingSignCond B) :
    (C₁.and C₂).Holds φ ↔ C₁.Holds φ ∧ C₂.Holds φ := by
  simp [Holds, RingSignCond.and, Fin.append_left, Fin.append_right]

private lemma RingSignCond.holds_or (C₁ C₂ : RingSignCond B) :
    (C₁.or C₂).Holds φ ↔ C₁.Holds φ ∨ C₂.Holds φ := by
  simp [Holds, RingSignCond.or, Fin.append_left, Fin.append_right]

private lemma RingSignCond.holds_ofFinsetAll {ι : Type*} (s : Finset ι) (f : ι → RingSignCond B) :
    (RingSignCond.ofFinsetAll s f).Holds φ ↔ ∀ i ∈ s, (f i).Holds φ := by
  rw [ofFinsetAll]; simp_rw [← Finset.mem_toList]
  induction s.toList <;> simp [holds_const, holds_and, *]

private lemma RingSignCond.holds_ofFinsetAny {ι : Type*} (s : Finset ι) (f : ι → RingSignCond B) :
    (RingSignCond.ofFinsetAny s f).Holds φ ↔ ∃ i ∈ s, (f i).Holds φ := by
  rw [ofFinsetAny]; simp_rw [← Finset.mem_toList]
  induction s.toList <;> simp [holds_const, holds_or, *]
end RingSignCondLemmas

section PolyOverCommRing
variable {B : Type*} [CommRing B]

private noncomputable def RingSignCond.coeffZeroIf (P : B[X]) (q : ℕ → Bool) : RingSignCond B :=
  .ofFinsetAll (P.support.filter (q ·)) fun n ↦ .signEq (P.coeff n) 0

private noncomputable def RingSignCond.polyEqZero (P : B[X]) : RingSignCond B :=
  .coeffZeroIf P fun _ ↦ true

private noncomputable def RingSignCond.natDegreeLe (P : B[X]) (d : ℕ) : RingSignCond B :=
  .coeffZeroIf P (decide <| d < ·)

private noncomputable def RingSignCond.natDegreeEq (P : B[X]) : ℕ → RingSignCond B
  | 0 => .natDegreeLe P 0
  | d + 1 => (RingSignCond.natDegreeLe P (d + 1)).and (RingSignCond.natDegreeLe P d).not

private def RingSignCond.pmvEq (l : List B) (c : ℤ) : RingSignCond B :=
  ⟨l.length, fun i ↦ l[i], fun v ↦ (List.ofFn v).permanencesMinusVariations = c⟩

private lemma RingSignCond.holds_coeffZeroIf {R : Type*} [CommRing R] [LinearOrder R]
    (P : B[X]) (q : ℕ → Bool) (φ : B →+* R) :
    (RingSignCond.coeffZeroIf P q).Holds φ ↔ ∀ n, q n = true → (P.map φ).coeff n = 0 := by
  simp only [coeffZeroIf, holds_ofFinsetAll, Finset.mem_filter, holds_signEq, sign_eq_zero_iff,
    Polynomial.coeff_map]
  exact ⟨fun h n hn ↦ if hs : n ∈ P.support then h n ⟨hs, hn⟩
    else by rw [Polynomial.notMem_support_iff.mp hs, map_zero], fun h n ⟨_, hn⟩ ↦ h n hn⟩

private lemma RingSignCond.holds_polyEqZero {R : Type*} [CommRing R] [LinearOrder R]
    (P : B[X]) (φ : B →+* R) : (RingSignCond.polyEqZero P).Holds φ ↔ P.map φ = 0 := by
  simp [polyEqZero, holds_coeffZeroIf, AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]

private lemma RingSignCond.holds_natDegreeLe {R : Type*} [CommRing R] [LinearOrder R]
    (P : B[X]) (d : ℕ) (φ : B →+* R) :
    (RingSignCond.natDegreeLe P d).Holds φ ↔ (P.map φ).natDegree ≤ d := by
  simp [natDegreeLe, holds_coeffZeroIf, natDegree_le_iff_coeff_eq_zero]

private lemma RingSignCond.holds_natDegreeEq {R : Type*} [CommRing R] [LinearOrder R]
    (P : B[X]) (d : ℕ) (φ : B →+* R) :
    (RingSignCond.natDegreeEq P d).Holds φ ↔ (P.map φ).natDegree = d := by
  cases d with
  | zero => simp [natDegreeEq, holds_natDegreeLe]
  | succ d => simp only [natDegreeEq, holds_and, holds_not, holds_natDegreeLe]; omega

private lemma RingSignCond.holds_pmvEq {R : Type*} [CommRing R] [LinearOrder R]
    (l : List B) (c : ℤ) (φ : B →+* R) :
    (RingSignCond.pmvEq l c).Holds φ ↔ (l.map φ).permanencesMinusVariations = c := by
  simp only [Holds, pmvEq]
  rw [← List.permanencesMinusVariations_map_sign (l.map φ), List.map_map,
    ← List.ofFn_getElem_eq_map l]; rfl

private noncomputable def RingSignCond.tarskiQueryMonicEq (P Q : B[X]) (c : ℤ) : RingSignCond B :=
  let H : B[X] := (P.derivative * Q) %ₘ P
  .ofFinsetAny (Finset.Iic H.natDegree) fun e ↦ (RingSignCond.natDegreeEq H e).and
    (.pmvEq ((List.range (P.natDegree + 1)).reverse.map
      (signedPsc P (H.reductum (e + 1)) P.natDegree e)) c)

private lemma RingSignCond.holds_tarskiQueryMonicEq {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R]
    (P Q : B[X]) (hP : P.Monic) (c : ℤ) (φ : B →+* R) :
    (RingSignCond.tarskiQueryMonicEq P Q c).Holds φ ↔ tarskiQuery (P.map φ) (Q.map φ) = c := by
  let H : B[X] := (P.derivative * Q) %ₘ P
  let s : ℕ → ℕ → B := fun e ↦ signedPsc P (H.reductum (e + 1)) P.natDegree e
  have hH : H.map φ = ((P.map φ).derivative * Q.map φ) % P.map φ := by
    dsimp only [H]
    rw [map_modByMonic _ hP, modByMonic_eq_mod _ (hP.map φ), Polynomial.map_mul, derivative_map]
  have hquery {e : ℕ} (he : (H.map φ).natDegree = e) :
      tarskiQuery (P.map φ) (Q.map φ) =
        (((List.range (P.natDegree + 1)).reverse.map (s e)).map φ).permanencesMinusVariations := by
    rw [tarskiQuery_eq_permanencesMinusVariations_signedPsc, hP.natDegree_map, ← hH, he]
    have hred := map_reductum_natDegree_map_add_one φ H; rw [he] at hred; rw [← hred]
    have hs : signedPsc (P.map φ) ((H.reductum (e + 1)).map φ) P.natDegree e = fun j ↦ φ (s e j) :=
      funext fun j ↦ signedPsc_map_map _ _ _ _ _ _
    rw [hs, List.map_map]; rfl
  rw [tarskiQueryMonicEq, holds_ofFinsetAny]
  simp only [Finset.mem_Iic, holds_and, holds_natDegreeEq, holds_pmvEq]
  exact ⟨fun ⟨e, _, he, hc⟩ ↦ (hquery he).trans hc,
    fun hc ↦ ⟨_, natDegree_map_le, rfl, (hquery rfl).symm.trans hc⟩⟩

private noncomputable def RingSignCond.tarskiQueryEq (P Q : B[X]) (c : ℤ) : RingSignCond B :=
  ((RingSignCond.polyEqZero P).and (.const B (c = 0))).or
    (.ofFinsetAny (Finset.Iic P.natDegree) fun d ↦
      let a := (P.reductum (d + 1)).leadingCoeff
      ((RingSignCond.polyEqZero P).not.and (.natDegreeEq P d)).and
        (.tarskiQueryMonicEq (P.reductum (d + 1)).integralNormalization
          (Polynomial.C (a ^ Q.natDegree) * Q.scaleRoots a) c))

private lemma RingSignCond.holds_tarskiQueryEq {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R]
    (P Q : B[X]) (c : ℤ) (φ : B →+* R) :
    (RingSignCond.tarskiQueryEq P Q c).Holds φ ↔ tarskiQuery (P.map φ) (Q.map φ) = c := by
  rw [tarskiQueryEq, holds_or, holds_and, holds_polyEqZero, holds_const, holds_ofFinsetAny]
  simp only [Finset.mem_Iic, holds_and, holds_not, holds_polyEqZero, holds_natDegreeEq]
  by_cases hx : P.map φ = 0
  · simp [hx, eq_comm (a := c)]
  · simp only [hx, not_false_eq_true, true_and, false_and, false_or]
    have hnorm {d : ℕ} (hd : (P.map φ).natDegree = d) :
        P.reductum (d + 1) ≠ 0 ∧
          tarskiQuery (P.map φ) (Q.map φ) =
            tarskiQuery ((P.reductum (d + 1)).integralNormalization.map φ)
              ((Polynomial.C ((P.reductum (d + 1)).leadingCoeff ^ Q.natDegree) *
                Q.scaleRoots (P.reductum (d + 1)).leadingCoeff).map φ) := by
      have hmap : (P.reductum (d + 1)).map φ = P.map φ := by
        simpa only [hd] using map_reductum_natDegree_map_add_one φ P
      have hPd : P.reductum (d + 1) ≠ 0 := fun h0 ↦ hx (by rw [← hmap, h0, Polynomial.map_zero])
      set a := (P.reductum (d + 1)).leadingCoeff
      have hdeg : ((P.reductum (d + 1)).map φ).natDegree = (P.reductum (d + 1)).natDegree := by
        have h := natDegree_reductum_natDegree_map_add_one φ P; rw [hd] at h; rw [h, hmap, hd]
      have hlc : (P.map φ).leadingCoeff = φ a := by
        simp only [← hmap, a, leadingCoeff, Polynomial.coeff_map, hdeg]
      have ha : φ a ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr hx
      refine ⟨hPd, ?_⟩
      rw [← integralNormalization_map _ _ ha, hmap, tarskiQuery_integralNormalization fun z _ ↦ ?_]
      rw [hlc, Polynomial.eval_map, sign_eval₂_C_pow_mul_scaleRoots _ _ ha, Polynomial.eval_map]
    refine ⟨fun ⟨d, _, hd, hq⟩ ↦ ?_, fun hc ↦ ?_⟩
    · obtain ⟨hPd, heq⟩ := hnorm hd
      exact heq.trans ((holds_tarskiQueryMonicEq _ _ (monic_integralNormalization hPd) c φ).mp hq)
    · obtain ⟨hPd, heq⟩ := hnorm (rfl : (P.map φ).natDegree = (P.map φ).natDegree)
      exact ⟨_, natDegree_map_le, rfl, (holds_tarskiQueryMonicEq _ _
        (monic_integralNormalization hPd) c φ).mpr (heq.symm.trans hc)⟩

private noncomputable def RingSignCond.signCountRootsPos {m : ℕ}
    (F : B[X]) (P : Fin m → B[X]) (ε : Fin m → SignType) : RingSignCond B :=
  let box := Fintype.piFinset fun _ : Fin m → Fin 3 ↦
    Finset.Icc (-(F.natDegree : ℤ)) (F.natDegree : ℤ)
  .ofFinsetAny (@Finset.filter _ (fun v ↦ 0 < (fullInverse (Fin m) *ᵥ fun e ↦ (v e : ℚ)) ε)
      (Classical.decPred _) box)
    fun v ↦ .ofFinsetAll Finset.univ fun e ↦
      .tarskiQueryEq F (∏ j : Fin m, P j ^ (e j).val) (v e)

private lemma RingSignCond.holds_signCountRootsPos {R : Type*} {m : ℕ}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (F : B[X]) (P : Fin m → B[X]) (ε : Fin m → SignType) (φ : B →+* R) :
    (RingSignCond.signCountRootsPos F P ε).Holds φ ↔
      0 < Finset.signCount (F.map φ).roots.toFinset (fun j ↦ (P j).map φ) ε := by
  classical
  have hm := congrFun (fullInverse_mulVec_tarskiQuery (F.map φ) (fun j ↦ (P j).map φ)) ε
  rw [signCountRootsPos, holds_ofFinsetAny]
  simp only [Finset.mem_filter, holds_ofFinsetAll, Finset.mem_univ, forall_true_left,
    holds_tarskiQueryEq, Polynomial.map_prod, Polynomial.map_pow, ← Nat.cast_pos (α := ℚ), ← hm]
  refine ⟨fun ⟨v, ⟨_, hv⟩, heq⟩ ↦ ?_, fun hpos ↦ ⟨_, ⟨Fintype.mem_piFinset.mpr fun e ↦ ?_, hpos⟩,
    fun _ ↦ rfl⟩⟩
  · convert hv using 2; funext e; exact congrArg Int.cast (heq e)
  · have h := Polynomial.tarskiQuery_mem_Icc_natDegree (F.map φ)
      (∏ j : Fin m, (P j).map φ ^ (e j).val)
    have hle : ((F.map φ).natDegree : ℤ) ≤ F.natDegree := by exact_mod_cast natDegree_map_le
    exact Finset.mem_Icc.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private noncomputable def RingSignCond.signLeadingCoeffAt (P : B[X]) (c : ℕ → B)
    (s : SignType) : RingSignCond B :=
  .ofFinsetAny (Finset.Iic P.natDegree) fun d ↦
    (RingSignCond.natDegreeEq P d).and (.signEq (P.coeff d * c d) s)

private lemma RingSignCond.holds_signLeadingCoeffAt {R : Type*} [CommRing R] [LinearOrder R]
    (P : B[X]) (c : ℕ → B) (s : SignType) (φ : B →+* R) :
    (RingSignCond.signLeadingCoeffAt P c s).Holds φ ↔
      sign ((P.map φ).leadingCoeff * φ (c (P.map φ).natDegree)) = s := by
  rw [signLeadingCoeffAt, holds_ofFinsetAny]
  simp only [Finset.mem_Iic, holds_and, holds_natDegreeEq, holds_signEq, map_mul]
  refine ⟨fun ⟨d, _, hd, hs⟩ ↦ ?_, fun hs ↦ ⟨_, natDegree_map_le, rfl, ?_⟩⟩
  · simpa only [leadingCoeff, hd, Polynomial.coeff_map] using hs
  · simpa only [leadingCoeff, Polynomial.coeff_map] using hs

private noncomputable def RingSignCond.existsSignPred {m : ℕ}
    (P : Fin m → B[X]) (Φ : (Fin m → SignType) → Prop) : RingSignCond B :=
  .ofFinsetAny (@Finset.filter _ Φ (Classical.decPred Φ) Finset.univ) fun ε ↦
    .ofFinsetAny Finset.univ fun A : Finset (Fin m) ↦
      let F : B[X] := ∏ j ∈ A, P j
      let D := (RingSignCond.ofFinsetAll A fun j ↦ (RingSignCond.polyEqZero (P j)).not).and
        (.ofFinsetAll Aᶜ fun j ↦ .polyEqZero (P j))
      let br₁ := RingSignCond.signCountRootsPos (F * F.derivative) P ε
      let br₂ := RingSignCond.ofFinsetAll Finset.univ fun j ↦
        .signLeadingCoeffAt (P j) (fun _ ↦ 1) (ε j)
      let br₃ := RingSignCond.ofFinsetAll Finset.univ fun j ↦
        .signLeadingCoeffAt (P j) (fun d ↦ (-1) ^ d) (ε j)
      D.and ((br₁.or br₂).or br₃)

private lemma RingSignCond.holds_existsSignPred {R : Type*} {m : ℕ}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (P : Fin m → B[X]) (Φ : (Fin m → SignType) → Prop) (φ : B →+* R) :
    (RingSignCond.existsSignPred P Φ).Holds φ ↔
      ∃ t : R, Φ fun j : Fin m ↦ sign (((P j).map φ).eval t) := by
  classical
  have hprod {A : Finset (Fin m)}
      (hA : (∀ j ∈ A, ¬ (P j).map φ = 0) ∧ ∀ j, j ∉ A → (P j).map φ = 0) :
      sampleProduct (fun j : Fin m ↦ (P j).map φ) = (∏ j ∈ A, P j).map φ := by
    rw [sampleProduct_def, Polynomial.map_prod]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj ↦ by_contra fun hnot ↦ hj (hA.2 j hnot), fun hj ↦ hA.1 j hj⟩
  rw [existsSignPred, holds_ofFinsetAny]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_ofFinsetAny, forall_true_left,
    holds_and, holds_or, holds_ofFinsetAll, holds_not, holds_polyEqZero, holds_signCountRootsPos,
    holds_signLeadingCoeffAt, map_one, mul_one, map_pow, map_neg, Finset.mem_compl, or_assoc,
    Polynomial.map_mul, Finset.signCount_pos]
  refine ⟨fun ⟨ε, hε, A, hA, hbr⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · have hex : ∃ t : R, ∀ j : Fin m, sign (((P j).map φ).eval t) = ε j := by
      rw [exists_sign_eval_eq_iff, hprod hA, derivative_map]; exact hbr
    obtain ⟨t, ht⟩ := hex; exact ⟨t, by simpa only [funext ht] using hε⟩
  · let ε : Fin m → SignType := fun j ↦ sign (((P j).map φ).eval t)
    let A := Finset.univ.filter fun j : Fin m ↦ (P j).map φ ≠ 0
    have hA : (∀ j ∈ A, ¬ (P j).map φ = 0) ∧ ∀ j, j ∉ A → (P j).map φ = 0 := by simp [A]
    have hex : ∃ t' : R, ∀ j : Fin m, sign (((P j).map φ).eval t') = ε j := ⟨t, fun _ ↦ rfl⟩
    rw [exists_sign_eval_eq_iff, hprod hA, derivative_map] at hex
    exact ⟨ε, ht, A, hA, hex⟩

end PolyOverCommRing


private noncomputable def splitLastVar {α : Type w} (k : ℕ) :
    MvPolynomial (α ⊕ Fin (k + 1)) ℤ →+* (MvPolynomial (α ⊕ Fin k) ℤ)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim (fun a ↦ Polynomial.C (MvPolynomial.X (Sum.inl a)))
      (Fin.lastCases Polynomial.X fun j ↦ Polynomial.C (MvPolynomial.X (Sum.inr j))))

private noncomputable def formulaToSignCond {α : Type w} :
    ∀ {n : ℕ}, (Language.ring.sum Language.order).BoundedFormula α n →
      RingSignCond (MvPolynomial (α ⊕ Fin n) ℤ)
  | _, .falsum => RingSignCond.const _ False
  | _, .equal t₁ t₂ => RingSignCond.signEq (t₁.toMvPolynomial - t₂.toMvPolynomial) 0
  | _, .rel r ts =>
    match r with
    | .inl f => nomatch f
    | .inr .le => (RingSignCond.signEq ((ts 0).toMvPolynomial - (ts 1).toMvPolynomial) 1).not
  | _, .imp φ₁ φ₂ => (formulaToSignCond φ₁).not.or (formulaToSignCond φ₂)
  | k, .all φ =>
    let C := formulaToSignCond φ
    (RingSignCond.existsSignPred (fun i ↦ splitLastVar k (C.elem i)) (fun v ↦ ¬ C.pred v)).not

private lemma holds_formulaToSignCond {α : Type w} {n : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula α n)
    (R : Type u) [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
    [LinearOrder R] [IsStrictOrderedRing R]
    [(Language.ring.sum Language.order).OrderedStructure R] [IsRealClosed R]
    (v : α → R) (xs : Fin n → R) :
    (formulaToSignCond φ).Holds (MvPolynomial.aeval (Sum.elim v xs)).toRingHom ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => simp [formulaToSignCond, RingSignCond.holds_const, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    change (RingSignCond.signEq (t₁.toMvPolynomial - t₂.toMvPolynomial) 0).Holds _ ↔
      (t₁.bdEqual t₂).Realize v xs
    rw [RingSignCond.holds_signEq, BoundedFormula.realize_bdEqual]
    simp [Term.realize_eq_aeval_toMvPolynomial, sub_eq_zero]
  | rel r ts =>
    rcases r with r | r
    · exact nomatch r
    · cases r
      refine Iff.trans ?_ (relMap_leSymb (L := Language.ring.sum Language.order) _).symm
      change (RingSignCond.signEq ((ts 0).toMvPolynomial - (ts 1).toMvPolynomial) 1).not.Holds _ ↔ _
      rw [RingSignCond.holds_not, RingSignCond.holds_signEq]
      simp [Term.realize_eq_aeval_toMvPolynomial, sign_eq_one_iff]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [formulaToSignCond, RingSignCond.holds_or, RingSignCond.holds_not,
      BoundedFormula.realize_imp, ih₁, ih₂, imp_iff_not_or]
  | @all k φ ih =>
    simp only [formulaToSignCond, BoundedFormula.realize_all]
    set C := formulaToSignCond φ
    change (RingSignCond.existsSignPred (fun i ↦ splitLastVar k (C.elem i))
        (fun s ↦ ¬ C.pred s)).not.Holds (MvPolynomial.aeval (Sum.elim v xs)).toRingHom ↔ _
    rw [RingSignCond.holds_not, RingSignCond.holds_existsSignPred]
    have heval (i : Fin C.len) (t : R) :
        ((splitLastVar k (C.elem i)).map (MvPolynomial.aeval (Sum.elim v xs)).toRingHom).eval t =
          MvPolynomial.aeval (Sum.elim v (Fin.snoc xs t)) (C.elem i) := by
      rw [Polynomial.eval_map]
      let g₁ : MvPolynomial (α ⊕ Fin (k + 1)) ℤ →+* R :=
        (Polynomial.eval₂RingHom (MvPolynomial.aeval (Sum.elim v xs)).toRingHom t).comp
          (splitLastVar k)
      let g₂ : MvPolynomial (α ⊕ Fin (k + 1)) ℤ →+* R :=
        (MvPolynomial.aeval (Sum.elim v (Fin.snoc xs t))).toRingHom
      change g₁ (C.elem i) = g₂ (C.elem i); congr 1; apply MvPolynomial.ringHom_ext
      · intro z; simp [g₁, g₂, splitLastVar]
      · rintro (a | j)
        · simp [g₁, g₂, splitLastVar]
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> simp [g₁, g₂, splitLastVar]
    simp only [heval, not_exists, Classical.not_not]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)


namespace IsRealClosed
section ProjectionClosure
variable {R σ τ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

variable (R) in
/-- **Abstract Tarski–Seidenberg projection theorem**: every ordered real closed field `R` has
semialgebraic projection closure (`TauCeti.HasSemialgebraicProjections R`). -/
instance instHasSemialgebraicProjections : HasSemialgebraicProjections R where
  isSemialgebraic_image_tail {n s} hs := by
    obtain ⟨m, p, Φ, rfl⟩ := hs.exists_eq_setOf_sign_eval
    let P : Fin m → (MvPolynomial (Fin n) R)[X] := fun j ↦ MvPolynomial.finSuccEquiv R n (p j)
    let C := RingSignCond.existsSignPred P Φ
    convert isSemialgebraic_setOf_sign_eval C.elem C.pred using 1
    ext x; simp only [mem_image, mem_ofPred_eq]
    refine Iff.trans ?_ (RingSignCond.holds_existsSignPred P Φ (MvPolynomial.eval x)).symm
    refine ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y 0, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨Fin.cons t x, ?_, by simp⟩⟩
    · subst hx; convert hy using 1; funext j
      have hev := MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail y) (y 0) (p j)
      rw [Fin.cons_self_tail] at hev; exact congrArg sign hev.symm
    · convert ht using 1; funext j
      exact congrArg sign (MvPolynomial.eval_eq_eval_mv_eval' x t (p j))

/-- Forgetting finitely many coordinates `σ` maps semialgebraic subsets of `σ ⊕ τ → R` to
semialgebraic subsets of `τ → R` over any ordered real closed field `R`. -/
theorem isSemialgebraic_image_comp_inr [Finite σ] {s : Set (σ ⊕ τ → R)} (hs : IsSemialgebraic s) :
    IsSemialgebraic ((fun z : σ ⊕ τ → R ↦ z ∘ Sum.inr) '' s) := hs.image_comp_inr

/-- Direct images of semialgebraic sets under polynomial maps between finite-coordinate spaces are
semialgebraic over any ordered real closed field `R`. -/
theorem isSemialgebraic_image_eval [Finite σ] [Finite τ] {s : Set (σ → R)}
    (hs : IsSemialgebraic s) (p : τ → MvPolynomial σ R) :
    IsSemialgebraic ((fun x i ↦ MvPolynomial.eval x (p i)) '' s) := hs.image_eval p
end ProjectionClosure

section QuantifierElimination

/-- **Parameter-free quantifier elimination**: every bounded formula `φ` of
`Language.ring.sum Language.order` has a quantifier-free equivalent uniformly across all ordered
real closed fields `R`. -/
theorem exists_isQF_boundedFormula_realize_iff {α : Type w} {n : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    ∃ ψ : (Language.ring.sum Language.order).BoundedFormula α n, ψ.IsQF ∧
      ∀ (R : Type u) [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
        [LinearOrder R] [IsStrictOrderedRing R]
        [(Language.ring.sum Language.order).OrderedStructure R] [IsRealClosed R]
        (v : α → R) (xs : Fin n → R), φ.Realize v xs ↔ ψ.Realize v xs := by
  let C := formulaToSignCond φ
  obtain ⟨ψ, hψ, hreal⟩ := BoundedFormula.exists_isQF_realize_iff_sign.{u, w, 0} C.elem C.pred
  exact ⟨ψ, hψ, fun R _ _ _ _ _ _ _ v xs ↦
    (holds_formulaToSignCond φ R v xs).symm.trans (hreal R v xs).symm⟩

section OrderRingParametric
variable {R σ : Type*} [Field R] [Ring.CompatibleRing R] [Language.order.Structure R]
  [LinearOrder R] [IsStrictOrderedRing R]
  [(Language.ring.sum Language.order).OrderedStructure R] [IsRealClosed R]

/-- **Quantifier elimination with parameters**: over `R`, every `(Language.ring.sum Language.order)`
formula with parameters from `R` is equivalent to a quantifier-free formula with parameters. -/
theorem exists_isQF_formula_realize_iff (φ : (Language.ring.sum Language.order).Formula (R ⊕ σ)) :
    ∃ ψ : (Language.ring.sum Language.order).Formula (R ⊕ σ), ψ.IsQF ∧
      ∀ v : σ → R, φ.Realize (Sum.elim id v) ↔ ψ.Realize (Sum.elim id v) :=
  TauCeti.exists_isQF_realize_iff φ

/-- Over an ordered real closed field `R`, `s ⊆ σ → R` is semialgebraic iff definable with
parameters from `R` in `Language.ring.sum Language.order`. -/
theorem isSemialgebraic_iff_definable_orderRing {s : Set (σ → R)} :
    IsSemialgebraic s ↔ (Set.univ : Set R).Definable (Language.ring.sum Language.order) s :=
  TauCeti.isSemialgebraic_iff_definable
end OrderRingParametric

/-- Over an ordered real closed field `R`, `s ⊆ σ → R` is semialgebraic iff definable with
parameters from `R` in `Language.ring`. -/
theorem isSemialgebraic_iff_definable_ring {R σ : Type*} [Field R] [Ring.CompatibleRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {s : Set (σ → R)} :
    IsSemialgebraic s ↔ (Set.univ : Set R).Definable Language.ring s :=
  TauCeti.isSemialgebraic_iff_definable_ring

section CanonicalQE
variable {R σ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Canonical-structure specialization of `IsRealClosed.exists_isQF_formula_realize_iff`. -/
theorem exists_isQF_formula_realize_iff_canonical
    (φ : (Language.ring.sum Language.order).Formula (R ⊕ σ)) :
    let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
    ∃ ψ : (Language.ring.sum Language.order).Formula (R ⊕ σ), ψ.IsQF ∧
      ∀ v : σ → R, φ.Realize (Sum.elim id v) ↔ ψ.Realize (Sum.elim id v) := by
  let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
  exact exists_isQF_formula_realize_iff φ

/-- Canonical-structure specialization of `IsRealClosed.isSemialgebraic_iff_definable_orderRing`. -/
theorem isSemialgebraic_iff_definable_orderRing_canonical {s : Set (σ → R)} :
    IsSemialgebraic s ↔ (let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
      (Set.univ : Set R).Definable (Language.ring.sum Language.order) s) := by
  let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
  exact isSemialgebraic_iff_definable_orderRing

/-- Canonical-structure specialization of `IsRealClosed.isSemialgebraic_iff_definable_ring`. -/
theorem isSemialgebraic_iff_definable_ring_canonical {s : Set (σ → R)} : IsSemialgebraic s ↔
    (let _ := Ring.compatibleRingOfRing R; (Set.univ : Set R).Definable Language.ring s) := by
  let _ := Ring.compatibleRingOfRing R; exact isSemialgebraic_iff_definable_ring
end CanonicalQE

/-- Canonical-structure specialization of `IsRealClosed.exists_isQF_boundedFormula_realize_iff`. -/
theorem exists_isQF_boundedFormula_realize_iff_canonical (R : Type u) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {α : Type w} {n : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula α n) :
    let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
    ∃ ψ : (Language.ring.sum Language.order).BoundedFormula α n, ψ.IsQF ∧
      ∀ (v : α → R) (xs : Fin n → R), φ.Realize v xs ↔ ψ.Realize v xs := by
  let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
  obtain ⟨ψ, hψ, h⟩ := exists_isQF_boundedFormula_realize_iff.{u, w} φ; exact ⟨ψ, hψ, h R⟩
end QuantifierElimination

section OMinimality
section UnarySemialgebraic
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- A unary subset `s : Set R` (viewed in `Fin 1 → R`) is semialgebraic if and only if it is
a finite union of singletons and open intervals or rays in `R`. -/
theorem isSemialgebraic_fin_one_iff_isFiniteUnionOfPointsAndIntervals {s : Set R} :
    IsSemialgebraic {v : Fin 1 → R | v 0 ∈ s} ↔ s.IsFiniteUnionOfPointsAndIntervals := by
  refine ⟨fun hs ↦ by simpa using hs.isFiniteUnionOfPointsAndIntervals_fin_one, ?_⟩
  rintro ⟨P, ℐ, hP, hℐ, hopen, rfl⟩
  have heq : {v : Fin 1 → R | v 0 ∈ P ∪ ⋃₀ ℐ} =
      (⋃ a ∈ P, {v : Fin 1 → R | v 0 = a}) ∪ (⋃ I ∈ ℐ, {v : Fin 1 → R | v 0 ∈ I}) := by
    ext v; simp [mem_sUnion]
  have hlt (b : R) : IsSemialgebraic {v : Fin 1 → R | v 0 < b} := by
    simpa using isSemialgebraic_eval_lt (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C b)
  have hgt (a : R) : IsSemialgebraic {v : Fin 1 → R | a < v 0} := by
    simpa using isSemialgebraic_eval_lt (MvPolynomial.C a) (MvPolynomial.X (0 : Fin 1))
  rw [heq]
  refine (IsSemialgebraic.biUnion hP fun a _ ↦ ?_).union (IsSemialgebraic.biUnion hℐ fun I hI ↦ ?_)
  · simpa using isSemialgebraic_eval_eq (MvPolynomial.X (0 : Fin 1)) (MvPolynomial.C a)
  · rcases hopen I hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · simp
    · simp
    · exact hlt b
    · exact hgt a
    · exact (hgt a).inter (hlt b)

/-- A unary subset `s : Set R` (viewed in `Unit → R`) is semialgebraic if and only if it is
a finite union of singletons and open intervals or rays in `R`. -/
theorem isSemialgebraic_unit_iff_isFiniteUnionOfPointsAndIntervals {s : Set R} :
    IsSemialgebraic {v : Unit → R | v () ∈ s} ↔ s.IsFiniteUnionOfPointsAndIntervals :=
  ⟨fun hs ↦ isSemialgebraic_fin_one_iff_isFiniteUnionOfPointsAndIntervals.mp
      (hs.preimage_comp fun _ : Unit ↦ (0 : Fin 1)),
    fun hs ↦ (isSemialgebraic_fin_one_iff_isFiniteUnionOfPointsAndIntervals.mpr hs).preimage_comp
      fun _ : Fin 1 ↦ ()⟩

end UnarySemialgebraic

/-- **O-minimality in the language of ordered rings**: every ordered real closed field `R` is
o-minimal in `Language.ring.sum Language.order`. -/
instance instIsOMinimalOrderRing (R : Type*) [Field R] [Ring.CompatibleRing R]
    [Language.order.Structure R] [LinearOrder R] [IsStrictOrderedRing R]
    [(Language.ring.sum Language.order).OrderedStructure R] [IsRealClosed R] :
    IsOMinimal (Language.ring.sum Language.order) R :=
  isOMinimal_orderedRing_of_isRealClosed R

/-- **O-minimality in the pure language of rings**: every ordered real closed field `R` is o-minimal
in `Language.ring`. -/
instance instIsOMinimalRing (R : Type*) [Field R] [Ring.CompatibleRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] :
    IsOMinimal Language.ring R :=
  isOMinimal_ring_of_isRealClosed R

section CanonicalOMinimal
variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- Canonical-structure specialization of `IsRealClosed.instIsOMinimalOrderRing`. -/
theorem isOMinimal_orderRing_canonical :
    let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R
    IsOMinimal (Language.ring.sum Language.order) R := by
  let _ := Ring.compatibleRingOfRing R; let _ := Language.orderStructure R; exact inferInstance

/-- Canonical-structure specialization of `IsRealClosed.instIsOMinimalRing`. -/
theorem isOMinimal_ring_canonical :
    let _ := Ring.compatibleRingOfRing R; IsOMinimal Language.ring R := by
  let _ := Ring.compatibleRingOfRing R; exact inferInstance
end CanonicalOMinimal
end OMinimality

section ModelCompleteness
section OrderRingElementary
variable {R₁ : Type u} {R₂ : Type v}
  [Field R₁] [Ring.CompatibleRing R₁] [Language.order.Structure R₁]
  [LinearOrder R₁] [IsStrictOrderedRing R₁]
  [(Language.ring.sum Language.order).OrderedStructure R₁] [IsRealClosed R₁]
  [Field R₂] [Ring.CompatibleRing R₂] [Language.order.Structure R₂]
  [LinearOrder R₂] [IsStrictOrderedRing R₂]
  [(Language.ring.sum Language.order).OrderedStructure R₂] [IsRealClosed R₂]

/-- **Robinson's model-completeness theorem (ordered-ring language)**: every `f : R₁ →+* R₂`
between ordered real closed fields is an elementary embedding. -/
noncomputable def toOrderRingElementaryEmbedding (f : R₁ →+* R₂) :
    R₁ ↪ₑ[Language.ring.sum Language.order] R₂ where
  toFun := f
  map_formula' n φ x := by
    have h₁ := holds_formulaToSignCond φ R₁ x default
    have h₂ := holds_formulaToSignCond φ R₂ (f ∘ x) default
    rw [Formula.Realize, Formula.Realize, ← h₁, ← h₂]; dsimp only [RingSignCond.Holds]
    congr! 2 with i
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← f.strictMono_of_isRealClosed.sign_comp]
    congr 1
    rw [MvPolynomial.map_aeval,
      Subsingleton.elim (f.comp (algebraMap ℤ R₁)) (algebraMap ℤ R₂)]
    exact MvPolynomial.eval₂Hom_congr rfl (by ext (a | j) <;> [rfl; exact Fin.elim0 j]) rfl

/-- The underlying map of `IsRealClosed.toOrderRingElementaryEmbedding f` is `f`. -/
theorem toOrderRingElementaryEmbedding_def (f : R₁ →+* R₂) :
    (toOrderRingElementaryEmbedding f : R₁ → R₂) = f := rfl

/-- Evaluation formula for `IsRealClosed.toOrderRingElementaryEmbedding`. -/
@[simp, grind =]
theorem toOrderRingElementaryEmbedding_apply (f : R₁ →+* R₂) (x : R₁) :
    toOrderRingElementaryEmbedding f x = f x := rfl

variable (R₁ R₂) in
/-- **Completeness of `RCF` (ordered-ring language)**: any two ordered real closed fields
`R₁ : Type u` and `R₂ : Type v` are elementarily equivalent. -/
theorem elementarilyEquivalent_orderRing :
    ElementarilyEquivalent (Language.ring.sum Language.order) R₁ R₂ := by
  rw [elementarilyEquivalent_iff]
  intro φ
  have h₁ := holds_formulaToSignCond φ R₁ default default
  have h₂ := holds_formulaToSignCond φ R₂ default default
  rw [Sentence.Realize, Sentence.Realize, Formula.Realize, Formula.Realize, ← h₁, ← h₂]
  dsimp only [RingSignCond.Holds]
  congr! 2 with i
  let e : MvPolynomial (Empty ⊕ Fin 0) ℤ →+* ℤ :=
    MvPolynomial.eval₂Hom (RingHom.id ℤ) (Sum.elim Empty.elim Fin.elim0)
  have he₁ : (MvPolynomial.aeval (R := ℤ)
      (Sum.elim (default : Empty → R₁) (default : Fin 0 → R₁))).toRingHom =
      (Int.castRingHom R₁).comp e :=
    MvPolynomial.ringHom_ext (fun z ↦ by simp [e]) fun x ↦ x.elim Empty.elim Fin.elim0
  have he₂ : (MvPolynomial.aeval (R := ℤ)
      (Sum.elim (default : Empty → R₂) (default : Fin 0 → R₂))).toRingHom =
      (Int.castRingHom R₂).comp e :=
    MvPolynomial.ringHom_ext (fun z ↦ by simp [e]) fun x ↦ x.elim Empty.elim Fin.elim0
  rw [he₁, he₂]
  simp only [RingHom.comp_apply]
  have hs₁ : StrictMono (Int.castRingHom R₁) := Int.cast_strictMono
  have hs₂ : StrictMono (Int.castRingHom R₂) := Int.cast_strictMono
  rw [hs₁.sign_comp, hs₂.sign_comp]
end OrderRingElementary

/-- Canonical-structure specialization of `IsRealClosed.elementarilyEquivalent_orderRing`. -/
theorem elementarilyEquivalent_orderRing_canonical (R₁ : Type u) (R₂ : Type v)
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂] :
    let _ := Ring.compatibleRingOfRing R₁; let _ := Language.orderStructure R₁
    let _ := Ring.compatibleRingOfRing R₂; let _ := Language.orderStructure R₂
    ElementarilyEquivalent (Language.ring.sum Language.order) R₁ R₂ := by
  let _ := Ring.compatibleRingOfRing R₁; let _ := Ring.compatibleRingOfRing R₂
  let _ := Language.orderStructure R₁; let _ := Language.orderStructure R₂
  exact elementarilyEquivalent_orderRing R₁ R₂

section PureRingElementary
variable {R₁ : Type u} {R₂ : Type v}
  [Field R₁] [Ring.CompatibleRing R₁] [IsRealClosed R₁]
  [Field R₂] [Ring.CompatibleRing R₂] [IsRealClosed R₂]

/-- **Robinson's model-completeness theorem (pure ring language)**: every ring homomorphism
`f : R₁ →+* R₂` between real closed fields is an elementary embedding in `Language.ring`. -/
noncomputable def toRingElementaryEmbedding (f : R₁ →+* R₂) : R₁ ↪ₑ[Language.ring] R₂ where
  toFun := f
  map_formula' _ φ x := by
    let _ := IsRealClosed.linearOrder R₁; let _ := IsRealClosed.linearOrder R₂
    have := IsRealClosed.isStrictOrderedRing R₁; have := IsRealClosed.isStrictOrderedRing R₂
    let _ := Language.orderStructure R₁; let _ := Language.orderStructure R₂
    simpa only [LHom.realize_onFormula, toOrderRingElementaryEmbedding_def] using
      (toOrderRingElementaryEmbedding f).map_formula
        ((LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onFormula φ) x

/-- The underlying map of `IsRealClosed.toRingElementaryEmbedding f` is `f`. -/
theorem toRingElementaryEmbedding_def (f : R₁ →+* R₂) :
    (toRingElementaryEmbedding f : R₁ → R₂) = f := rfl

/-- Evaluation formula for `IsRealClosed.toRingElementaryEmbedding`. -/
@[simp, grind =]
theorem toRingElementaryEmbedding_apply (f : R₁ →+* R₂) (x : R₁) :
    toRingElementaryEmbedding f x = f x := rfl

variable (R₁ R₂) in
/-- **Completeness of `RCF` (pure ring language)**: any two real closed fields `R₁ : Type u` and
`R₂ : Type v` are elementarily equivalent in `Language.ring`. -/
theorem elementarilyEquivalent_ring : ElementarilyEquivalent Language.ring R₁ R₂ := by
  let _ := IsRealClosed.linearOrder R₁; let _ := IsRealClosed.linearOrder R₂
  have := IsRealClosed.isStrictOrderedRing R₁; have := IsRealClosed.isStrictOrderedRing R₂
  let _ := Language.orderStructure R₁; let _ := Language.orderStructure R₂
  rw [elementarilyEquivalent_iff]; intro φ
  simpa only [LHom.realize_onSentence] using
    (elementarilyEquivalent_orderRing R₁ R₂).realize_sentence
      ((LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence φ)
end PureRingElementary

/-- Canonical-structure specialization of `IsRealClosed.elementarilyEquivalent_ring`. -/
theorem elementarilyEquivalent_ring_canonical (R₁ : Type u) (R₂ : Type v)
    [Field R₁] [IsRealClosed R₁] [Field R₂] [IsRealClosed R₂] :
    let _ := Ring.compatibleRingOfRing R₁; let _ := Ring.compatibleRingOfRing R₂
    ElementarilyEquivalent Language.ring R₁ R₂ := by
  let _ := Ring.compatibleRingOfRing R₁; let _ := Ring.compatibleRingOfRing R₂
  exact elementarilyEquivalent_ring R₁ R₂
end ModelCompleteness
end IsRealClosed

namespace Hyperreal

/-- Non-Archimedean real closed witness: `ℝ*` is nontrivial, non-Archimedean, o-minimal in both
`Language.ring.sum Language.order` and `Language.ring`, and elementarily equivalent to `ℝ`. -/
theorem isOMinimal_and_elementarilyEquivalent_real :
    Nontrivial ℝ* ∧ ¬ Archimedean ℝ* ∧
      (let _ := Ring.compatibleRingOfRing ℝ*; let _ := Language.orderStructure ℝ*
       let _ := Ring.compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
       IsOMinimal (Language.ring.sum Language.order) ℝ* ∧ IsOMinimal Language.ring ℝ* ∧
         ElementarilyEquivalent (Language.ring.sum Language.order) ℝ* ℝ ∧
         ElementarilyEquivalent Language.ring ℝ* ℝ) := by
  let _ := Ring.compatibleRingOfRing ℝ*; let _ := Language.orderStructure ℝ*
  let _ := Ring.compatibleRingOfRing ℝ; let _ := Language.orderStructure ℝ
  exact ⟨inferInstance, not_archimedean, inferInstance, inferInstance,
    IsRealClosed.elementarilyEquivalent_orderRing ℝ* ℝ,
    IsRealClosed.elementarilyEquivalent_ring ℝ* ℝ⟩

/-- In `ℝ*`, `{x : ℝ* | ∃ n : ℕ, |x| ≤ n}` is nonempty and bounded above (by `Hyperreal.omega`),
yet admits no least upper bound in `ℝ*`. -/
theorem not_exists_isLUB_archimedeanSubring :
    ({x : ℝ* | ∃ n : ℕ, |x| ≤ n}).Nonempty ∧ BddAbove {x : ℝ* | ∃ n : ℕ, |x| ≤ n} ∧
      ¬ ∃ c : ℝ*, IsLUB {x : ℝ* | ∃ n : ℕ, |x| ≤ n} c := by
  let S : Set ℝ* := {x : ℝ* | ∃ n : ℕ, |x| ≤ n}
  have hmem_nat (n : ℕ) : (n : ℝ*) ∈ S := ⟨n, by rw [abs_of_nonneg (Nat.cast_nonneg n)]⟩
  refine ⟨⟨(0 : ℕ), hmem_nat 0⟩, ⟨omega, fun x ⟨n, hn⟩ ↦ ?_⟩, ?_⟩
  · have hlt : (n : ℝ*) < omega := map_natCast coeRingHom n ▸ coe_lt_omega (n : ℝ)
    exact (le_abs_self x).trans (hn.trans hlt.le)
  · rintro ⟨c, hc⟩
    have hc_sub : c - 1 ∉ upperBounds S := fun hub ↦ by have := hc.2 hub; linarith
    simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at hc_sub
    obtain ⟨x, ⟨n, hn⟩, hcx⟩ := hc_sub
    have hsucc : (↑(n + 1 : ℕ) : ℝ*) ≤ c := hc.1 (hmem_nat (n + 1))
    push_cast at hsucc; linarith [le_abs_self x]

/-- By definable Dedekind completeness of o-minimal structures, `{x : ℝ* | ∃ n : ℕ, |x| ≤ n}` is
not definable with parameters in `ℝ*` in `Language.ring.sum Language.order` or `Language.ring`. -/
theorem not_definable₁_archimedeanSubring :
    let _ := Ring.compatibleRingOfRing ℝ*; let _ := Language.orderStructure ℝ*
    ¬ (Set.univ : Set ℝ*).Definable₁ (Language.ring.sum Language.order)
        {x : ℝ* | ∃ n : ℕ, |x| ≤ n} ∧
      ¬ (Set.univ : Set ℝ*).Definable₁ Language.ring {x : ℝ* | ∃ n : ℕ, |x| ≤ n} := by
  let _ := Ring.compatibleRingOfRing ℝ*; let _ := Language.orderStructure ℝ*
  obtain ⟨hne, hbdd, hno_lub⟩ := not_exists_isLUB_archimedeanSubring
  have hnot (hdef : (Set.univ : Set ℝ*).Definable₁ (Language.ring.sum Language.order) _) :=
    hno_lub (exists_isLUB_of_definable₁ hdef hne hbdd)
  exact ⟨hnot, fun hr ↦ hnot (hr.map_expansion LHom.sumInl)⟩

end Hyperreal

namespace IsRealClosed

/-- Separating witness on `ℚ`: `{f : Unit → ℚ | IsSquare (f ())}` is definable in `Language.ring`
over `ℚ`, yet is not semialgebraic, so `¬ TauCeti.HasSemialgebraicProjections ℚ`. -/
theorem rat_definable_isSquare_and_not_hasSemialgebraicProjections :
    Nontrivial ℚ ∧
      (let _ := Ring.compatibleRingOfRing ℚ
       (Set.univ : Set ℚ).Definable Language.ring {f : Unit → ℚ | IsSquare (f ())}) ∧
      ¬ IsSemialgebraic {f : Unit → ℚ | IsSquare (f ())} ∧ ¬ HasSemialgebraicProjections ℚ := by
  have hnot_sa : ¬ IsSemialgebraic {f : Unit → ℚ | IsSquare (f ())} := by
    intro hs
    obtain ⟨m, p, Φ, heq⟩ := hs.exists_eq_setOf_sign_eval
    let Q : Fin m → ℚ[X] := fun i ↦ MvPolynomial.uniqueAlgEquiv ℚ Unit (p i)
    obtain ⟨B, hB⟩ := List.exists_signs_atTop (Finset.univ.toList.map Q)
    obtain ⟨n, hn⟩ := exists_nat_gt (max B 1)
    have hn1 : (1 : ℚ) < n := (le_max_right B 1).trans_lt hn
    have hsq1 : B < (n : ℚ) ^ 2 := by have := (le_max_left B 1).trans_lt hn; nlinarith
    have hsq2 : B < 2 * (n : ℚ) ^ 2 := by nlinarith
    have hmem1 : (fun _ : Unit ↦ (n : ℚ) ^ 2) ∈ {f : Unit → ℚ | IsSquare (f ())} := ⟨n, by ring⟩
    have hmem2 : (fun _ : Unit ↦ 2 * (n : ℚ) ^ 2) ∈ {f : Unit → ℚ | IsSquare (f ())} := by
      have hev (i : Fin m) (a : ℚ) :
          MvPolynomial.eval (fun _ : Unit ↦ a) (p i) = (Q i).eval a := by
        simpa only [MvPolynomial.eval₂_id, Polynomial.eval₂_id] using
          (MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℚ) (σ := Unit)
            (f := p i) (φ := RingHom.id ℚ) (a := a)).symm
      rw [heq] at hmem1 ⊢; simp only [mem_ofPred_eq, hev] at hmem1 ⊢
      have hfn : (fun i ↦ sign ((Q i).eval (2 * (n : ℚ) ^ 2))) =
          (fun i ↦ sign ((Q i).eval ((n : ℚ) ^ 2))) := funext fun i ↦ by
        have hi := List.mem_map_of_mem (f := Q) (Finset.mem_toList.mpr (Finset.mem_univ i))
        rw [hB (Q i) hi _ hsq2, hB (Q i) hi _ hsq1]
      rwa [hfn]
    obtain ⟨r, hr⟩ := hmem2
    have hn0 : (n : ℚ) ≠ 0 := by linarith
    exact Nat.prime_two.not_isSquare <| (Rat.isSquare_natCast_iff (n := 2)).mp
      ⟨r / n, by push_cast; field_simp; linarith⟩
  refine ⟨inferInstance, ?_, hnot_sa, fun hproj ↦ ?_⟩
  · let _ := Ring.compatibleRingOfRing ℚ
    let q : MvPolynomial (Unit ⊕ Unit) ℚ :=
      MvPolynomial.X (Sum.inl ()) - MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inr ())
    have hzero : (Set.univ : Set ℚ).Definable Language.ring
        {z : Unit ⊕ Unit → ℚ | MvPolynomial.eval z q = 0} := by
      simpa [MvPolynomial.zeroLocus_span] using
        (Ring.mvPolynomial_zeroLocus_definable ({q} : Finset (MvPolynomial (Unit ⊕ Unit) ℚ))).mono
          (subset_univ _)
    convert hzero.exists_of_finite (β := Unit) using 1
    ext f; simp only [q, mem_ofPred_eq, map_sub, map_mul, MvPolynomial.eval_X, Sum.elim_inl,
      Sum.elim_inr, sub_eq_zero, IsSquare]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, hr⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩
  · let p₀ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 1
    have hparab := isSemialgebraic_eval_eq_zero p₀
    have himg := (hproj.isSemialgebraic_image_tail hparab).preimage_comp (fun _ : Fin 1 ↦ ())
    refine hnot_sa ?_; convert himg using 1
    ext f; simp only [p₀, mem_ofPred_eq, mem_preimage, mem_image, map_sub, map_mul,
      MvPolynomial.eval_X, sub_eq_zero, IsSquare]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨Fin.cons r (fun _ ↦ f ()), by simp [hr], rfl⟩, fun ⟨y, hy, hyf⟩ ↦
      ⟨y 0, by simpa [Fin.tail] using (congrFun hyf 0).symm.trans hy.symm⟩⟩

end IsRealClosed

end
