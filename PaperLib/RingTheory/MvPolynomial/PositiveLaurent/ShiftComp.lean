module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.CertComp

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Saturation, Face Extraction, and `GL_m(ℤ)` Shift Transformations

This module completes the computable certificate bridge started in `CertComp`:

- `polyRenameSucc`, `polyToZLinear`, `e0SatElimGensList` (Rabinowitsch saturation ideal),
- `expZDeg`, `expDiffHyperplane`, `hyperplaneEqP`, `facePolyList`, `polyToEvalX0OneTuple`, and
  `cellSubGensList` (Gröbner-fan face polynomials and `x₀ ↦ 1` reduction),
- `ofIntMat`, `isGLPairP`, `validShiftP`, `shiftGenList`, `exists_validShift`, and
  `laurentSpanRealOfLists_shiftGenList` (`GL_m(ℤ)` monomial change of variables with positive
  Laurent-unit clearing).

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonomialOrder Matrix

namespace PaperLib

/-! ### 1. Computable Saturation Ideal, Difference Hyperplanes, and Face Extraction -/

section SatAndFaceComp

private lemma normExp_getD (m : ℕ) (e : List ℕ) (i : ℕ) (hi : i < m) :
    (normExp m e).getD i 0 = e.getD i 0 := by
  have h := congr_arg (fun d : Fin m →₀ ℕ ↦ d ⟨i, hi⟩) (ofExpList_normExp m e)
  simpa [ofExpList_apply] using h

/-- Shift all variable indices up by `1`, matching `MvPolynomial.rename Fin.succ`. -/
def polyRenameSucc (m : ℕ) (p : RatPoly) : RatPoly :=
  p.map fun t ↦ (0 :: normExp m t.1, t.2)

theorem ofExpList_cons_normExp (m : ℕ) (e : List ℕ) :
    ofExpList (m + 1) (0 :: normExp m e) = Finsupp.mapDomain Fin.succ (ofExpList m e) := by
  ext idx
  cases idx using Fin.cases with
  | zero =>
    rw [ofExpList_apply]
    simp only [Fin.val_zero, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    exact (Finsupp.mapDomain_of_notMem_range _ 0 fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j hj).symm
  | succ j =>
    rw [ofExpList_apply, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _),
      ofExpList_apply]
    simpa [List.getD_eq_getElem?_getD] using normExp_getD m e j.val j.isLt

theorem ofMonomialList_polyRenameSucc (m : ℕ) (p : RatPoly) :
    MvPolynomial.ofMonomialList (m + 1) (polyRenameSucc m p) =
      MvPolynomial.rename Fin.succ (MvPolynomial.ofMonomialList m p) := by
  induction p with
  | nil => simp [polyRenameSucc, MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    simp only [polyRenameSucc, List.map_cons] at ih ⊢
    rw [ofMonomialList_cons_ofExpList, ofMonomialList_cons_ofExpList, map_add,
      MvPolynomial.rename_monomial, ofExpList_cons_normExp, ih]

@[simp]
theorem polyRenameSucc_nil (m : ℕ) : polyRenameSucc m [] = [] := by
  simp [polyRenameSucc]

theorem computable_polyRenameSucc : Computable₂ polyRenameSucc := by
  have hnorm : Computable fun q : (ℕ × RatPoly) × (List ℕ × ℚ) ↦ normExp q.1.1 q.2.1 :=
    computable_comp_of_eq computable_normExp
      (Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hbody : Computable fun q : (ℕ × RatPoly) × (List ℕ × ℚ) ↦
      (0 :: normExp q.1.1 q.2.1, q.2.2) :=
    Computable.pair (Computable.list_cons.comp (Computable.const 0) hnorm)
      (Computable.snd.comp Computable.snd)
  exact (Computable.list_map Computable.snd hbody.to₂).of_eq fun _ ↦ rfl

/-- Embed an `n`-tuple of `(k + 1)`-variable polynomials into `Fin (k + 1 + n)` as a `z`-linear
polynomial, matching `toZLinearFin`. -/
def polyToZLinear (k n : ℕ) (g : RatTuple) : RatPoly :=
  (List.range n).flatMap fun i ↦
    (g.getD i []).map fun t ↦
      (normExp (k + 1) t.1 ++ (List.range n).map (fun j ↦ if j = i then 1 else 0), t.2)

private lemma toZLinearFin_eq_sum {k n : ℕ} (f : Fin n → MvPolynomial (Fin (k + 1)) ℚ) :
    toZLinearFin f =
      ∑ i : Fin n, MvPolynomial.rename (Fin.castAdd n) (f i) *
        MvPolynomial.X (Fin.natAdd (k + 1) i) := by
  classical
  let P : MvPolynomial (Fin (k + 1 + n)) ℚ :=
    ∑ i : Fin n, MvPolynomial.rename (Fin.castAdd n) (f i) * MvPolynomial.X (Fin.natAdd (k + 1) i)
  have hterm_deg : ∀ (i : Fin n) (β : Fin (k + 1 + n) →₀ ℕ),
      (MvPolynomial.rename (Fin.castAdd n) (f i) *
        MvPolynomial.X (Fin.natAdd (k + 1) i)).coeff β ≠ 0 →
      zDegFin k n β = 1 ∧ β (Fin.natAdd (k + 1) i) = 1 := by
    intro i β hne
    rw [MvPolynomial.coeff_mul_X'] at hne
    split_ifs at hne with hmem
    · have hex : ∃ d : Fin (k + 1) →₀ ℕ,
          Finsupp.mapDomain (Fin.castAdd n) d = β - Finsupp.single (Fin.natAdd (k + 1) i) 1 := by
        by_contra h
        push Not at h
        exact hne (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu ↦ (h u hu).elim)
      obtain ⟨d, hd⟩ := hex
      have hsub0 : ∀ j : Fin n,
          ((β - Finsupp.single (Fin.natAdd (k + 1) i) 1 : Fin (k + 1 + n) →₀ ℕ)
            (Fin.natAdd (k + 1) j)) = 0 := fun j ↦ by
        rw [← hd]
        exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨r, hr⟩ ↦ by
          have := congr_arg Fin.val hr; simp at this; omega
      have hi1 : β (Fin.natAdd (k + 1) i) = 1 := by
        have hpos : 0 < β (Fin.natAdd (k + 1) i) :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have h0 := hsub0 i
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
        omega
      refine ⟨?_, hi1⟩
      rw [zDegFin_eq_sum, Finset.sum_eq_single i]
      · exact hi1
      · intro j _ hji
        have h0 := hsub0 j
        rw [Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (fun h ↦ hji ((Fin.natAdd_inj _).mp h)),
          Nat.sub_zero] at h0
        exact h0
      · intro h; exact (h (Finset.mem_univ i)).elim
    · exact (hne rfl).elim
  have hP_hom : MvPolynomial.IsWeightedHomogeneous (zWeightFin k n) P 1 := by
    intro β hβ
    rw [← zDegFin_def]
    rw [MvPolynomial.coeff_sum] at hβ
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    exact (hterm_deg i β hi).1
  have hP_from : fromZLinearFin P = f := by
    funext i
    ext m
    rw [coeff_fromZLinearFin, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single i]
    · rw [MvPolynomial.coeff_mul_X']
      have hmem : Fin.natAdd (k + 1) i ∈
          (Finsupp.mapDomain (Fin.castAdd n) m +
            Finsupp.single (Fin.natAdd (k + 1) i) 1 : Fin (k + 1 + n) →₀ ℕ).support := by
        rw [Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]
        omega
      simp only [hmem, ↓reduceIte, add_tsub_cancel_right,
        MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective (k + 1) n)]
    · intro j _ hji
      by_contra hne
      have hj1 := (hterm_deg j _ hne).2
      have h0 : ((Finsupp.mapDomain (Fin.castAdd n) m +
          Finsupp.single (Fin.natAdd (k + 1) i) 1 : Fin (k + 1 + n) →₀ ℕ)
          (Fin.natAdd (k + 1) j)) = 0 := by
        rw [add_apply,
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨r, hr⟩ ↦ by
            have := congr_arg Fin.val hr; simp at this; omega),
          Finsupp.single_eq_of_ne (fun h ↦ hji ((Fin.natAdd_inj _).mp h)), add_zero]
      omega
    · intro h; exact (h (Finset.mem_univ i)).elim
  change toZLinearFin f = P
  rw [← hP_from, toZLinearFin_fromZLinearFin hP_hom]

theorem ofMonomialList_polyToZLinear (k n : ℕ) (g : RatTuple) :
    MvPolynomial.ofMonomialList (k + 1 + n) (polyToZLinear k n g) =
      toZLinearFin (MvPolynomial.tupleOfMonomialLists (k + 1) n g) := by
  have hsingle : ∀ (i : Fin n) (p : RatPoly),
      MvPolynomial.ofMonomialList (k + 1 + n)
        (p.map fun t ↦
          (normExp (k + 1) t.1 ++ (List.range n).map (fun j ↦ if j = i.val then 1 else 0), t.2)) =
      MvPolynomial.rename (Fin.castAdd n) (MvPolynomial.ofMonomialList (k + 1) p) *
        MvPolynomial.X (Fin.natAdd (k + 1) i) := by
    intro i p
    induction p with
    | nil => simp [MvPolynomial.ofMonomialList_nil]
    | cons t ps ih =>
      rw [List.map_cons, ofMonomialList_cons_ofExpList, ofMonomialList_cons_ofExpList, map_add,
        add_mul, ih, MvPolynomial.rename_monomial]
      congr 1
      rw [show (MvPolynomial.X (Fin.natAdd (k + 1) i) : MvPolynomial (Fin (k + 1 + n)) ℚ) =
        MvPolynomial.monomial (Finsupp.single (Fin.natAdd (k + 1) i) 1) 1 from rfl,
        MvPolynomial.monomial_mul_monomial, mul_one]
      refine congr_arg (fun d ↦ MvPolynomial.monomial d t.2) ?_
      ext idx
      rw [ofExpList_apply, add_apply, Finsupp.single_apply]
      by_cases hlt : idx.val < k + 1
      · let j : Fin (k + 1) := ⟨idx.val, hlt⟩
        have hidx : idx = Fin.castAdd n j := Fin.ext rfl
        have hne : Fin.castAdd n j ≠ Fin.natAdd (k + 1) i := fun h ↦ by
          have := congr_arg Fin.val h; simp at this; omega
        rw [hidx, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (k + 1) n),
          ofExpList_apply]
        have hlen : j.val < (normExp (k + 1) t.1).length := by
          rw [normExp_length]; exact hlt
        have hget : (normExp (k + 1) t.1).getD j.val 0 = t.1.getD j.val 0 :=
          normExp_getD (k + 1) t.1 j.val hlt
        rw [Fin.val_castAdd, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
          ← List.getD_eq_getElem?_getD, hget]
        simp [hne]
      · let i' : Fin n := ⟨idx.val - (k + 1), by omega⟩
        have hidx : idx = Fin.natAdd (k + 1) i' := Fin.ext (by simp [i']; omega)
        have h0 : Finsupp.mapDomain (Fin.castAdd n) (ofExpList (k + 1) t.1) idx = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ ↦ by
            have := congr_arg Fin.val hj; simp at this; omega
        rw [h0, zero_add, hidx]
        have hge : (normExp (k + 1) t.1).length ≤ (Fin.natAdd (k + 1) i').val := by
          simp [normExp_length]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, normExp_length,
          Fin.val_natAdd, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range i'.isLt,
          Option.map_some, Option.getD_some]
        by_cases heq : i' = i
        · subst heq; simp
        · have hne_val : i'.val ≠ i.val := fun h ↦ heq (Fin.ext h)
          simp [hne_val, heq]
  have hflat : ∀ l : List ℕ,
      MvPolynomial.ofMonomialList (k + 1 + n)
        (l.flatMap fun i ↦ (g.getD i []).map fun t ↦
          (normExp (k + 1) t.1 ++ (List.range n).map (fun j ↦ if j = i then 1 else 0), t.2)) =
      (l.map fun i ↦ MvPolynomial.ofMonomialList (k + 1 + n)
        ((g.getD i []).map fun t ↦
          (normExp (k + 1) t.1 ++
            (List.range n).map (fun j ↦ if j = i then 1 else 0), t.2))).sum := by
    intro l
    induction l with
    | nil => simp [MvPolynomial.ofMonomialList_nil]
    | cons a as ih =>
      rw [List.flatMap_cons, MvPolynomial.ofMonomialList_append, ih, List.map_cons, List.sum_cons]
  rw [polyToZLinear, hflat, list_map_range_sum, toZLinearFin_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsingle i (g.getD i.val []), MvPolynomial.tupleOfMonomialLists_apply]

theorem computable_polyToZLinear :
    Computable fun p : (ℕ × ℕ) × RatTuple ↦ polyToZLinear p.1.1 p.1.2 p.2 := by
  let α := (ℕ × ℕ) × RatTuple
  let β := α × ℕ
  let γ := β × (List ℕ × ℚ)
  have hgi : Computable fun q : β ↦ q.1.2.getD q.2 [] :=
    computable_list_getD (Computable.snd.comp Computable.fst) Computable.snd (Computable.const [])
  have hnorm : Computable fun r : γ ↦ normExp (r.1.1.1.1 + 1) r.2.1 :=
    computable_comp_of_eq computable_normExp
      (Computable.pair
        (Computable.add (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))) (Computable.const 1))
        (Computable.fst.comp Computable.snd))
  have hunit : Computable fun r : γ ↦
      (List.range r.1.1.1.2).map fun j ↦ if j = r.1.2 then 1 else 0 := by
    have hrng : Computable fun r : γ ↦ List.range r.1.1.1.2 :=
      computable_list_range (Computable.snd.comp (Computable.fst.comp
        (Computable.fst.comp Computable.fst)))
    have hbit : Computable fun s : γ × ℕ ↦ if s.2 = s.1.1.2 then 1 else 0 :=
      computable_ite
        (Computable.computablePred_eq Computable.snd
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.const 1) (Computable.const 0)
    exact (Computable.list_map hrng hbit.to₂).of_eq fun _ ↦ rfl
  have hterm : Computable fun r : γ ↦
      (normExp (r.1.1.1.1 + 1) r.2.1 ++
        (List.range r.1.1.1.2).map (fun j ↦ if j = r.1.2 then 1 else 0), r.2.2) :=
    Computable.pair (Computable.list_append.comp hnorm hunit) (Computable.snd.comp Computable.snd)
  have hcoord : Computable fun q : β ↦
      (q.1.2.getD q.2 []).map fun t ↦
        (normExp (q.1.1.1 + 1) t.1 ++
          (List.range q.1.1.2).map (fun j ↦ if j = q.2 then 1 else 0), t.2) :=
    (Computable.list_map hgi hterm.to₂).of_eq fun _ ↦ rfl
  exact (computable_list_flatMap (computable_list_range (Computable.snd.comp Computable.fst))
    hcoord.to₂).of_eq fun _ ↦ rfl

/-- Sparse rational polynomial encoding `e0SatElimPoly k n = (∏ j, x_j) * t_sat - 1`. -/
def e0SatElimPolyList (k n : ℕ) : RatPoly :=
  [((List.range (k + 1 + n + 1)).map fun i ↦ if i < k + 2 then 1 else 0, 1), ([], -1)]

theorem ofMonomialList_e0SatElimPolyList (k n : ℕ) :
    MvPolynomial.ofMonomialList (k + 1 + n + 1) (e0SatElimPolyList k n) =
      e0SatElimPoly k n (R := ℚ) := by
  rw [e0SatElimPolyList, ofMonomialList_cons_ofExpList, ofMonomialList_cons_ofExpList,
    MvPolynomial.ofMonomialList_nil, add_zero, e0SatElimPoly_eq_sub, sub_eq_add_neg]
  congr 1
  · refine congr_arg (fun d ↦ MvPolynomial.monomial d (1 : ℚ)) ?_
    ext idx
    simp [List.getD_eq_getElem?_getD, idx.isLt]
  · rw [← map_neg]
    refine congr_arg (fun d ↦ MvPolynomial.monomial d (-1 : ℚ)) ?_
    ext idx; simp

theorem computable_e0SatElimPolyList : Computable₂ e0SatElimPolyList := by
  have hlen : Computable fun p : ℕ × ℕ ↦ p.1 + 1 + p.2 + 1 :=
    Computable.add (Computable.add (Computable.add Computable.fst (Computable.const 1))
      Computable.snd) (Computable.const 1)
  have hbit : Computable fun q : (ℕ × ℕ) × ℕ ↦ if q.2 < q.1.1 + 2 then 1 else 0 :=
    computable_ite
      (computablePred_nat_lt Computable.snd
        (Computable.add (Computable.fst.comp Computable.fst) (Computable.const 2)))
      (Computable.const 1) (Computable.const 0)
  have hexp : Computable fun p : ℕ × ℕ ↦
      (List.range (p.1 + 1 + p.2 + 1)).map fun i ↦ if i < p.1 + 2 then 1 else 0 :=
    (Computable.list_map (computable_list_range hlen) hbit.to₂).of_eq fun _ ↦ rfl
  exact (Computable.list_cons.comp (Computable.pair hexp (Computable.const (1 : ℚ)))
    (Computable.const [(([] : List ℕ), (-1 : ℚ))])).of_eq fun _ ↦ rfl

/-- Sparse rational polynomial list encoding `e0SatElimGens`. -/
def e0SatElimGensList (k n : ℕ) (G : List RatTuple) : List RatPoly :=
  (G.map fun g ↦ polyRenameSucc (k + 1 + n) (polyToZLinear k n g)) ++ [e0SatElimPolyList k n]

theorem map_ofMonomialList_e0SatElimGensList (k n : ℕ) (G : List RatTuple) :
    (e0SatElimGensList k n G).map (MvPolynomial.ofMonomialList (k + 1 + n + 1)) =
      e0SatElimGens (G.map (MvPolynomial.tupleOfMonomialLists (k + 1) n)) := by
  rw [e0SatElimGensList, e0SatElimGens_def, List.map_append, List.map_map, List.map_map,
    List.map_singleton, ofMonomialList_e0SatElimPolyList]
  congr 1
  refine List.map_congr_left fun g _ ↦ ?_
  simp only [Function.comp_apply, ofMonomialList_polyRenameSucc, ofMonomialList_polyToZLinear]

theorem computable_e0SatElimGensList :
    Computable fun p : (ℕ × ℕ) × List RatTuple ↦ e0SatElimGensList p.1.1 p.1.2 p.2 := by
  let α := (ℕ × ℕ) × List RatTuple
  have hm : Computable fun q : α × RatTuple ↦ q.1.1.1 + 1 + q.1.1.2 :=
    Computable.add
      (Computable.add (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.const 1))
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have htoZ : Computable fun q : α × RatTuple ↦ polyToZLinear q.1.1.1 q.1.1.2 q.2 :=
    computable_comp_of_eq computable_polyToZLinear
      (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)
  have hren : Computable fun q : α × RatTuple ↦
      polyRenameSucc (q.1.1.1 + 1 + q.1.1.2) (polyToZLinear q.1.1.1 q.1.1.2 q.2) :=
    computable_comp_of_eq computable_polyRenameSucc (Computable.pair hm htoZ)
  have hmap : Computable fun p : α ↦
      p.2.map fun g ↦ polyRenameSucc (p.1.1 + 1 + p.1.2) (polyToZLinear p.1.1 p.1.2 g) :=
    (Computable.list_map Computable.snd hren.to₂).of_eq fun _ ↦ rfl
  have helim : Computable fun p : α ↦ [e0SatElimPolyList p.1.1 p.1.2] :=
    Computable.list_cons.comp
      (computable_comp_of_eq computable_e0SatElimPolyList Computable.fst)
      (Computable.const ([] : List RatPoly))
  exact (Computable.list_append.comp hmap helim).of_eq fun _ ↦ rfl

/-- Total `z`-degree of an exponent list in `Fin (k + 1 + n)`, matching `zDegFin`. -/
def expZDeg (k n : ℕ) (e : List ℕ) : ℕ :=
  ((List.range n).map fun i ↦ e.getD (k + 1 + i) 0).sum

theorem expZDeg_eq_zDegFin (k n : ℕ) (e : List ℕ) :
    expZDeg k n e = zDegFin k n (ofExpList (k + 1 + n) e) := by
  rw [expZDeg, list_map_range_sum, zDegFin_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

theorem computable_expZDeg :
    Computable fun p : (ℕ × ℕ) × List ℕ ↦ expZDeg p.1.1 p.1.2 p.2 := by
  have hidx : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.1.1.1 + 1 + q.2 :=
    Computable.add
      (Computable.add (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.const 1))
      Computable.snd
  have hget : Computable fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ q.1.2.getD (q.1.1.1 + 1 + q.2) 0 :=
    computable_list_getD (Computable.snd.comp Computable.fst) hidx (Computable.const 0)
  exact (Computable.list_sum
    (Computable.list_map (computable_list_range (Computable.snd.comp Computable.fst))
      hget.to₂)).of_eq fun _ ↦ rfl

/-- Affine difference hyperplane `(z(e₂) - z(e₁), e₂(0) - e₁(0))` matching `diffHyperplane`. -/
def expDiffHyperplane (k n : ℕ) (e₁ e₂ : List ℕ) : IntHyperplane :=
  ((List.range n).map fun i ↦
      (e₂.getD (k + 1 + i) 0 : ℤ) - (e₁.getD (k + 1 + i) 0 : ℤ),
    (e₂.getD 0 0 : ℤ) - (e₁.getD 0 0 : ℤ))

theorem ofHyperplane_expDiffHyperplane (k n : ℕ) (e₁ e₂ : List ℕ) :
    ofHyperplane n (expDiffHyperplane k n e₁ e₂) =
      diffHyperplane k n (ofExpList (k + 1 + n) e₁) (ofExpList (k + 1 + n) e₂) := by
  rw [diffHyperplane_def, ofHyperplane_def]
  ext i
  · simp [expDiffHyperplane, List.getD_eq_getElem?_getD]
  · simp [expDiffHyperplane]

theorem computable_expDiffHyperplane :
    Computable fun p : (ℕ × ℕ) × List ℕ × List ℕ ↦ expDiffHyperplane p.1.1 p.1.2 p.2.1 p.2.2 := by
  let α := (ℕ × ℕ) × List ℕ × List ℕ
  let β := α × ℕ
  have hidx : Computable fun q : β ↦ q.1.1.1 + 1 + q.2 :=
    Computable.add
      (Computable.add (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.const 1))
      Computable.snd
  have hg1 : Computable fun q : β ↦ (q.1.2.1.getD (q.1.1.1 + 1 + q.2) 0 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
        hidx (Computable.const 0))
  have hg2 : Computable fun q : β ↦ (q.1.2.2.getD (q.1.1.1 + 1 + q.2) 0 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (computable_list_getD (Computable.snd.comp (Computable.snd.comp Computable.fst))
        hidx (Computable.const 0))
  have hvec : Computable fun p : α ↦
      (List.range p.1.2).map fun i ↦
        (p.2.2.getD (p.1.1 + 1 + i) 0 : ℤ) - (p.2.1.getD (p.1.1 + 1 + i) 0 : ℤ) :=
    (Computable.list_map (computable_list_range (Computable.snd.comp Computable.fst))
      (Computable.sub hg2 hg1).to₂).of_eq fun _ ↦ rfl
  have hc1 : Computable fun p : α ↦ (p.2.1.getD 0 0 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (computable_list_getD (Computable.fst.comp Computable.snd) (Computable.const 0)
        (Computable.const 0))
  have hc2 : Computable fun p : α ↦ (p.2.2.getD 0 0 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (computable_list_getD (Computable.snd.comp Computable.snd) (Computable.const 0)
        (Computable.const 0))
  exact (Computable.pair hvec (Computable.sub hc2 hc1)).of_eq fun _ ↦ rfl

/-- Decidable equality of `n`-variable affine integer hyperplanes. -/
def hyperplaneEqP (n : ℕ) (h₁ h₂ : IntHyperplane) : Prop :=
  (∀ i < n, h₁.1.getD i 0 = h₂.1.getD i 0) ∧ h₁.2 = h₂.2

theorem hyperplaneEqP_iff (n : ℕ) (h₁ h₂ : IntHyperplane) :
    hyperplaneEqP n h₁ h₂ ↔ ofHyperplane n h₁ = ofHyperplane n h₂ := by
  rw [hyperplaneEqP, ofHyperplane_def, ofHyperplane_def, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i ↦ h1 i.val i.isLt, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ h1 ⟨i, hi⟩, h2⟩

theorem computablePred_hyperplaneEqP :
    ComputablePred fun p : ℕ × IntHyperplane × IntHyperplane ↦ hyperplaneEqP p.1 p.2.1 p.2.2 := by
  let α := ℕ × IntHyperplane × IntHyperplane
  have hg1 : Computable fun q : α × ℕ ↦ q.1.2.1.1.getD q.2 0 :=
    computable_list_getD
      (Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
      Computable.snd (Computable.const (0 : ℤ))
  have hg2 : Computable fun q : α × ℕ ↦ q.1.2.2.1.getD q.2 0 :=
    computable_list_getD
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      Computable.snd (Computable.const (0 : ℤ))
  have h1 := (computablePred_forall_lt_nat Computable.fst
    (Computable.computablePred_eq hg1 hg2)).of_eq fun _ ↦ Iff.rfl
  have h2 : ComputablePred fun p : α ↦ p.2.1.2 = p.2.2.2 :=
    Computable.computablePred_eq
      (Computable.snd.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (computablePred_and h1 h2).of_eq fun _ ↦ Iff.rfl

/-- Boolean test matching the term-retention condition in `facePoly`. -/
def faceKeepBool (k n : ℕ) (H : List IntHyperplane) (code : ℕ) (d e : List ℕ) : Bool :=
  (normExp (k + 1 + n) e == normExp (k + 1 + n) d) ||
    (List.range H.length).any fun j ↦
      let h₁ := H.getD j ([], 0)
      let h₂ := expDiffHyperplane k n d e
      ((List.range n).all fun i ↦ h₁.1.getD i 0 == h₂.1.getD i 0) &&
        (h₁.2 == h₂.2) && (signCode code j == 1)

theorem faceKeepBool_eq_true_iff (k n : ℕ) (H : List IntHyperplane) (code : ℕ) (d e : List ℕ) :
    faceKeepBool k n H code d e = true ↔
      ofExpList (k + 1 + n) e = ofExpList (k + 1 + n) d ∨
        ∃ j : Fin (H.map (ofHyperplane n)).length,
          (H.map (ofHyperplane n)).get j =
            diffHyperplane k n (ofExpList (k + 1 + n) d) (ofExpList (k + 1 + n) e) ∧
          signCode code j.val = 1 := by
  simp only [faceKeepBool, Bool.or_eq_true, beq_iff_eq, normExp_eq_iff, List.any_eq_true,
    List.mem_range, Bool.and_eq_true, List.all_eq_true]
  refine or_congr_right ?_
  constructor
  · rintro ⟨j, hj, ⟨hvec, hconst⟩, hsc⟩
    refine ⟨⟨j, by simpa using hj⟩, ?_, hsc⟩
    have heq : hyperplaneEqP n (H.getD j ([], 0)) (expDiffHyperplane k n d e) := ⟨hvec, hconst⟩
    rw [hyperplaneEqP_iff, ofHyperplane_expDiffHyperplane] at heq
    simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, hj] using heq
  · rintro ⟨j, hjH, hsc⟩
    have hj : j.val < H.length := by simpa using j.isLt
    refine ⟨j.val, hj, ?_, hsc⟩
    have heq : ofHyperplane n (H.getD j.val ([], 0)) =
        ofHyperplane n (expDiffHyperplane k n d e) := by
      rw [ofHyperplane_expDiffHyperplane]
      simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, hj] using hjH
    exact (hyperplaneEqP_iff n _ _).mpr heq

theorem computable_faceKeepBool :
    Computable fun p : ((ℕ × ℕ) × List IntHyperplane × ℕ) × List ℕ × List ℕ ↦
      faceKeepBool p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  classical
  let α := ((ℕ × ℕ) × List IntHyperplane × ℕ) × List ℕ × List ℕ
  have hP : ComputablePred fun p : α ↦
      normExp (p.1.1.1 + 1 + p.1.1.2) p.2.2 = normExp (p.1.1.1 + 1 + p.1.1.2) p.2.1 ∨
        ∃ j < p.1.2.1.length,
          hyperplaneEqP p.1.1.2 (p.1.2.1.getD j ([], 0))
            (expDiffHyperplane p.1.1.1 p.1.1.2 p.2.1 p.2.2) ∧
          signCode p.1.2.2 j = 1 := by
    have hm : Computable fun p : α ↦ p.1.1.1 + 1 + p.1.1.2 :=
      Computable.add
        (Computable.add (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.const 1))
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hn1 : Computable fun p : α ↦ normExp (p.1.1.1 + 1 + p.1.1.2) p.2.2 :=
      computable_comp_of_eq computable_normExp
        (Computable.pair hm (Computable.snd.comp Computable.snd))
    have hn2 : Computable fun p : α ↦ normExp (p.1.1.1 + 1 + p.1.1.2) p.2.1 :=
      computable_comp_of_eq computable_normExp
        (Computable.pair hm (Computable.fst.comp Computable.snd))
    have h1 := Computable.computablePred_eq hn1 hn2
    have hdiff : Computable fun q : α × ℕ ↦
        expDiffHyperplane q.1.1.1.1 q.1.1.1.2 q.1.2.1 q.1.2.2 :=
      computable_comp_of_eq computable_expDiffHyperplane
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
    have hHj : Computable fun q : α × ℕ ↦ q.1.1.2.1.getD q.2 ([], 0) :=
      computable_list_getD
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const (([] : List ℤ), (0 : ℤ)))
    have hheq : ComputablePred fun q : α × ℕ ↦
        hyperplaneEqP q.1.1.1.2 (q.1.1.2.1.getD q.2 ([], 0))
          (expDiffHyperplane q.1.1.1.1 q.1.1.1.2 q.1.2.1 q.1.2.2) :=
      computablePred_comp_of_eq computablePred_hyperplaneEqP
        (Computable.pair
          (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
          (Computable.pair hHj hdiff))
    have hsc : Computable fun q : α × ℕ ↦ signCode q.1.1.2.2 q.2 :=
      computable_comp_of_eq computable_signCode
        (Computable.pair
          (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
          Computable.snd)
    have h2 : ComputablePred fun p : α ↦ ∃ j < p.1.2.1.length,
        hyperplaneEqP p.1.1.2 (p.1.2.1.getD j ([], 0))
          (expDiffHyperplane p.1.1.1 p.1.1.2 p.2.1 p.2.2) ∧
        signCode p.1.2.2 j = 1 :=
      (computablePred_exists_lt_nat
        (computable_list_length (Computable.fst.comp (Computable.snd.comp Computable.fst)))
        (computablePred_and hheq (Computable.computablePred_eq hsc (Computable.const 1)))).of_eq
        fun _ ↦ Iff.rfl
    exact computablePred_or h1 h2
  refine hP.decide.of_eq fun p ↦ ?_
  have hiff : (normExp (p.1.1.1 + 1 + p.1.1.2) p.2.2 = normExp (p.1.1.1 + 1 + p.1.1.2) p.2.1 ∨
      ∃ j < p.1.2.1.length,
        hyperplaneEqP p.1.1.2 (p.1.2.1.getD j ([], 0))
          (expDiffHyperplane p.1.1.1 p.1.1.2 p.2.1 p.2.2) ∧
        signCode p.1.2.2 j = 1) ↔
      faceKeepBool p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2 = true := by
    simp only [faceKeepBool, hyperplaneEqP, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, List.all_eq_true]
  by_cases h : faceKeepBool p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2 = true
  · rw [decide_eq_true (hiff.mpr h), h]
  · rw [decide_eq_false (mt hiff.mp h), Bool.eq_false_iff.mpr h]

/-- Sparse rational polynomial matching `facePoly`. -/
def facePolyList (k n : ℕ) (H : List IntHyperplane) (code : ℕ) (d : List ℕ)
    (b : RatPoly) : RatPoly :=
  b.filter fun t ↦ faceKeepBool k n H code d t.1

theorem ofMonomialList_facePolyList (k n : ℕ) (H : List IntHyperplane) (code : ℕ)
    (d : List ℕ) (b : RatPoly) :
    MvPolynomial.ofMonomialList (k + 1 + n) (facePolyList k n H code d b) =
      facePoly k n (H.map (ofHyperplane n)) code (ofExpList (k + 1 + n) d)
        (MvPolynomial.ofMonomialList (k + 1 + n) b) := by
  classical
  ext β
  rw [coeff_facePoly]
  induction b with
  | nil => simp [facePolyList, MvPolynomial.ofMonomialList_nil]
  | cons t ps ih =>
    simp only [facePolyList, List.filter_cons] at ih ⊢
    by_cases hkeep : faceKeepBool k n H code d t.1 = true
    · simp only [hkeep, ↓reduceIte, ofMonomialList_cons_ofExpList, AddMonoidAlgebra.coeff_add,
        add_apply, MvPolynomial.coeff_monomial]
      rw [ih]
      by_cases hβ : β = ofExpList (k + 1 + n) t.1
      · subst hβ
        have hcond := (faceKeepBool_eq_true_iff k n H code d t.1).mp hkeep
        simp only [↓reduceIte, hcond]
      · simp only [hβ, ↓reduceIte, zero_add]; congr 1
    · have hfalse : faceKeepBool k n H code d t.1 = false := Bool.eq_false_iff.mpr hkeep
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ofMonomialList_cons_ofExpList,
        AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_monomial]
      rw [ih]
      by_cases hβ : β = ofExpList (k + 1 + n) t.1
      · subst hβ
        have hcond : ¬ (ofExpList (k + 1 + n) t.1 = ofExpList (k + 1 + n) d ∨
            ∃ j : Fin (H.map (ofHyperplane n)).length,
              (H.map (ofHyperplane n)).get j =
                diffHyperplane k n (ofExpList (k + 1 + n) d) (ofExpList (k + 1 + n) t.1) ∧
              signCode code j.val = 1) :=
          mt (faceKeepBool_eq_true_iff k n H code d t.1).mpr hkeep
        simp only [hcond, ↓reduceIte]
      · simp only [hβ, ↓reduceIte, zero_add]; congr 1

theorem computable_facePolyList :
    Computable fun p : (((ℕ × ℕ) × List IntHyperplane × ℕ) × List ℕ) × RatPoly ↦
      facePolyList p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 := by
  let α := (((ℕ × ℕ) × List IntHyperplane × ℕ) × List ℕ) × RatPoly
  have hkeep : ComputablePred fun q : α × (List ℕ × ℚ) ↦
      faceKeepBool q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.2.1 = true :=
    Computable.computablePred_eq
      (computable_comp_of_eq computable_faceKeepBool
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.pair (Computable.snd.comp (Computable.fst.comp Computable.fst))
            (Computable.fst.comp Computable.snd))))
      (Computable.const true)
  refine (computable_list_filter
    (P := fun p : α ↦ fun t : List ℕ × ℚ ↦
      faceKeepBool p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 t.1 = true)
    (dP := fun _ _ ↦ inferInstance) Computable.snd hkeep).of_eq fun p ↦ ?_
  simp only [facePolyList, Bool.decide_eq_true]

/-- Extract the `k`-variable `x₀ ↦ 1` tuple from a polynomial in `Fin (k + 1 + n)`, matching
`fun i ↦ evalX0OnePoly (fromZLinearFin P i)`. -/
def polyToEvalX0OneTuple (k n : ℕ) (p : RatPoly) : RatTuple :=
  (List.range n).map fun i ↦
    (p.filter fun t ↦ (t.1.getD (k + 1 + i) 0 == 1) && (expZDeg k n t.1 == 1)).map fun t ↦
      ((List.range k).map fun j ↦ t.1.getD (j + 1) 0, t.2)

theorem tupleOfMonomialLists_polyToEvalX0OneTuple (k n : ℕ) (p : RatPoly) :
    MvPolynomial.tupleOfMonomialLists k n (polyToEvalX0OneTuple k n p) =
      fun i ↦ evalX0OnePoly (fromZLinearFin (MvPolynomial.ofMonomialList (k + 1 + n) p) i) := by
  classical
  funext i
  rw [MvPolynomial.tupleOfMonomialLists_apply]
  have hget : (polyToEvalX0OneTuple k n p).getD i.val [] =
      (p.filter fun t ↦ (t.1.getD (k + 1 + i.val) 0 == 1) && (expZDeg k n t.1 == 1)).map fun t ↦
        ((List.range k).map fun j ↦ t.1.getD (j + 1) 0, t.2) := by
    simp [polyToEvalX0OneTuple, List.getD_eq_getElem?_getD, i.isLt]
  rw [hget]
  clear hget
  have hfrom_zero : fromZLinearFin (0 : MvPolynomial (Fin (k + 1 + n)) ℚ) i = 0 := by
    ext m; simp [coeff_fromZLinearFin]
  have hfrom_add : ∀ P Q : MvPolynomial (Fin (k + 1 + n)) ℚ,
      fromZLinearFin (P + Q) i = fromZLinearFin P i + fromZLinearFin Q i := fun P Q ↦ by
    ext m
    simp [coeff_fromZLinearFin]
  have hfrom_mon : ∀ (α : Fin (k + 1 + n) →₀ ℕ) (c : ℚ),
      evalX0OnePoly (fromZLinearFin (MvPolynomial.monomial α c) i) =
        if α (Fin.natAdd (k + 1) i) = 1 ∧ zDegFin k n α = 1 then
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ α (Fin.castAdd n j.succ)) c
        else 0 := by
    intro α c
    have hfr : fromZLinearFin (MvPolynomial.monomial α c) i =
        if α (Fin.natAdd (k + 1) i) = 1 ∧ zDegFin k n α = 1 then
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) c
        else 0 := by
      ext m
      rw [coeff_fromZLinearFin, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h3
      · rw [MvPolynomial.coeff_monomial]
        have hmeq :
            (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) = m := by
          ext j
          have := congr_arg (fun d : Fin (k + 1 + n) →₀ ℕ ↦ d (Fin.castAdd n j)) h1
          simpa [add_apply, Finsupp.mapDomain_apply_of_injective
            (Fin.castAdd_injective (k + 1) n), Finsupp.single_apply,
            show Fin.castAdd n j ≠ Fin.natAdd (k + 1) i from fun h ↦ by
              have := congr_arg Fin.val h; simp at this; omega] using this.symm
        simp [hmeq]
      · exfalso
        apply h2
        refine ⟨?_, ?_⟩
        · have := congr_arg (fun d : Fin (k + 1 + n) →₀ ℕ ↦ d (Fin.natAdd (k + 1) i)) h1
          have h0 : Finsupp.mapDomain (Fin.castAdd n) m (Fin.natAdd (k + 1) i) = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ fun ⟨r, hr⟩ ↦ by
              have := congr_arg Fin.val hr; simp at this; omega
          simpa [add_apply, h0] using this.symm
        · rw [← h1, zDegFin_eq_sum]
          rw [Finset.sum_eq_single i]
          · have h0 : Finsupp.mapDomain (Fin.castAdd n) m (Fin.natAdd (k + 1) i) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ fun ⟨r, hr⟩ ↦ by
                have := congr_arg Fin.val hr; simp at this; omega
            simp [add_apply, h0]
          · intro j _ hne
            have h0 : Finsupp.mapDomain (Fin.castAdd n) m (Fin.natAdd (k + 1) j) = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ fun ⟨r, hr⟩ ↦ by
                have := congr_arg Fin.val hr; simp at this; omega
            rw [add_apply, h0, zero_add]
            exact Finsupp.single_eq_of_ne (fun h ↦ hne ((Fin.natAdd_inj _).mp h))
          · intro h; exact (h (Finset.mem_univ i)).elim
      · rw [MvPolynomial.coeff_monomial]
        have hne :
            m ≠ (Finsupp.equivFunOnFinite.symm fun j : Fin (k + 1) ↦ α (Fin.castAdd n j)) := by
          intro hmeq
          apply h1
          ext idx
          rw [add_apply, Finsupp.single_apply]
          by_cases hlt : idx.val < k + 1
          · let j : Fin (k + 1) := ⟨idx.val, hlt⟩
            have hidx : idx = Fin.castAdd n j := Fin.ext rfl
            have hne' : Fin.castAdd n j ≠ Fin.natAdd (k + 1) i := fun h ↦ by
              have := congr_arg Fin.val h; simp at this; omega
            rw [hidx, Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective (k + 1) n),
              hmeq]
            simp [hne']
          · let j : Fin n := ⟨idx.val - (k + 1), by omega⟩
            have hidx : idx = Fin.natAdd (k + 1) j := Fin.ext (by simp [j]; omega)
            have h0 : Finsupp.mapDomain (Fin.castAdd n) m idx = 0 :=
              Finsupp.mapDomain_of_notMem_range _ _ fun ⟨r, hr⟩ ↦ by
                have := congr_arg Fin.val hr; simp at this; omega
            rw [h0, zero_add, hidx]
            by_cases hji : j = i
            · rw [hji]; simp [h3.1]
            · have hzero : α (Fin.natAdd (k + 1) j) = 0 := by
                have hsum := h3.2
                rw [zDegFin_eq_sum] at hsum
                have hadd := Finset.add_sum_erase Finset.univ
                  (fun r ↦ α (Fin.natAdd (k + 1) r)) (Finset.mem_univ i)
                have hrest : ∑ r ∈ Finset.univ.erase i, α (Fin.natAdd (k + 1) r) = 0 := by omega
                exact (Finset.sum_eq_zero_iff.mp hrest) j
                  (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
              simp [hji, hzero]
        simp [hne]
      · simp
    rw [hfr]
    split_ifs with hcond
    · rw [evalX0OnePoly_monomial]
      refine congr_arg (fun d ↦ MvPolynomial.monomial d c) ?_
      ext j; simp
    · exact evalX0OnePoly_zero
  induction p with
  | nil =>
    rw [List.filter_nil, List.map_nil, MvPolynomial.ofMonomialList_nil,
      MvPolynomial.ofMonomialList_nil, hfrom_zero, evalX0OnePoly_zero]
  | cons t ps ih =>
    rw [ofMonomialList_cons_ofExpList, hfrom_add, evalX0OnePoly_add, hfrom_mon, ← ih,
      List.filter_cons]
    by_cases hcond : (ofExpList (k + 1 + n) t.1 (Fin.natAdd (k + 1) i) = 1 ∧
        zDegFin k n (ofExpList (k + 1 + n) t.1) = 1)
    · have hcond' : t.1.getD (k + 1 + i.val) 0 = 1 ∧ expZDeg k n t.1 = 1 := by
        rw [expZDeg_eq_zDegFin]
        simpa [ofExpList_apply] using hcond
      have hbool : ((t.1.getD (k + 1 + i.val) 0 == 1) && (expZDeg k n t.1 == 1)) = true := by
        simp only [hcond'.1, hcond'.2, beq_self_eq_true, Bool.and_self]
      simp only [hbool, ↓reduceIte, hcond, List.map_cons, ofMonomialList_cons_ofExpList]
      congr 1
      refine congr_arg (fun d ↦ MvPolynomial.monomial d t.2) ?_
      ext j
      rw [ofExpList_apply]
      simp [List.getD_eq_getElem?_getD, j.isLt]
    · have hbool : ((t.1.getD (k + 1 + i.val) 0 == 1) && (expZDeg k n t.1 == 1)) = false := by
        simp only [Bool.eq_false_iff, ne_eq, Bool.and_eq_true, beq_iff_eq, expZDeg_eq_zDegFin]
        simpa [ofExpList_apply] using hcond
      simp only [hbool, Bool.false_eq_true, ↓reduceIte, hcond, zero_add]

theorem computable_polyToEvalX0OneTuple :
    Computable fun p : (ℕ × ℕ) × RatPoly ↦ polyToEvalX0OneTuple p.1.1 p.1.2 p.2 := by
  let α := (ℕ × ℕ) × RatPoly
  let β := α × ℕ
  let γ := β × (List ℕ × ℚ)
  have hkeep : ComputablePred fun r : γ ↦
      r.2.1.getD (r.1.1.1.1 + 1 + r.1.2) 0 = 1 ∧ expZDeg r.1.1.1.1 r.1.1.1.2 r.2.1 = 1 := by
    have hidx : Computable fun r : γ ↦ r.1.1.1.1 + 1 + r.1.2 :=
      Computable.add
        (Computable.add (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))) (Computable.const 1))
        (Computable.snd.comp Computable.fst)
    have hget : Computable fun r : γ ↦ r.2.1.getD (r.1.1.1.1 + 1 + r.1.2) 0 :=
      computable_list_getD (Computable.fst.comp Computable.snd) hidx (Computable.const 0)
    have hzdeg : Computable fun r : γ ↦ expZDeg r.1.1.1.1 r.1.1.1.2 r.2.1 :=
      computable_comp_of_eq computable_expZDeg
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.fst.comp Computable.snd))
    exact computablePred_and
      (Computable.computablePred_eq hget (Computable.const 1))
      (Computable.computablePred_eq hzdeg (Computable.const 1))
  have hfilt : Computable fun q : β ↦
      q.1.2.filter fun t ↦
        (t.1.getD (q.1.1.1 + 1 + q.2) 0 == 1) && (expZDeg q.1.1.1 q.1.1.2 t.1 == 1) := by
    refine (computable_list_filter
      (P := fun q : β ↦ fun t : List ℕ × ℚ ↦
        t.1.getD (q.1.1.1 + 1 + q.2) 0 = 1 ∧ expZDeg q.1.1.1 q.1.1.2 t.1 = 1)
      (dP := fun _ _ ↦ inferInstance)
      (Computable.snd.comp Computable.fst) hkeep).of_eq fun q ↦ ?_
    congr 1
  have hdrop : Computable fun r : γ ↦
      ((List.range r.1.1.1.1).map fun j ↦ r.2.1.getD (j + 1) 0, r.2.2) := by
    have hrng : Computable fun r : γ ↦ List.range r.1.1.1.1 :=
      computable_list_range (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp Computable.fst)))
    have hg : Computable fun s : γ × ℕ ↦ s.1.2.1.getD (s.2 + 1) 0 :=
      computable_list_getD (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.add Computable.snd (Computable.const 1)) (Computable.const 0)
    exact Computable.pair (Computable.list_map hrng hg.to₂) (Computable.snd.comp Computable.snd)
  have hcoord : Computable fun q : β ↦
      (q.1.2.filter fun t ↦ (t.1.getD (q.1.1.1 + 1 + q.2) 0 == 1) &&
          (expZDeg q.1.1.1 q.1.1.2 t.1 == 1)).map fun t ↦
        ((List.range q.1.1.1).map fun j ↦ t.1.getD (j + 1) 0, t.2) :=
    (Computable.list_map hfilt hdrop.to₂).of_eq fun _ ↦ rfl
  exact (Computable.list_map (computable_list_range (Computable.snd.comp Computable.fst))
    hcoord.to₂).of_eq fun _ ↦ rfl

/-- Boolean test checking whether every term in the support of `b` has `z`-degree `1`. -/
def isZDeg1Bool (k n : ℕ) (b : RatPoly) : Bool :=
  b.all fun t ↦ (evalCoeff (k + 1 + n) b t.1 == 0) || (expZDeg k n t.1 == 1)

theorem isZDeg1Bool_eq_true_iff (k n : ℕ) (b : RatPoly) :
    isZDeg1Bool k n b = true ↔
      ∀ β ∈ (MvPolynomial.ofMonomialList (k + 1 + n) b).support, zDegFin k n β = 1 := by
  simp only [isZDeg1Bool, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, evalCoeff_eq_coeff,
    expZDeg_eq_zDegFin]
  constructor
  · intro h β hβ
    obtain ⟨t, ht, rfl⟩ := mem_support_ofMonomialList_exists_mem (k + 1 + n) b hβ
    rcases h t ht with h0 | h1
    · exact ((MvPolynomial.mem_support_iff.mp hβ) h0).elim
    · exact h1
  · intro h t _
    by_cases h0 : (MvPolynomial.ofMonomialList (k + 1 + n) b).coeff (ofExpList (k + 1 + n) t.1) = 0
    · exact Or.inl h0
    · exact Or.inr (h _ (MvPolynomial.mem_support_iff.mpr h0))

theorem computablePred_isZDeg1Bool :
    ComputablePred fun p : (ℕ × ℕ) × RatPoly ↦ isZDeg1Bool p.1.1 p.1.2 p.2 = true := by
  let α := (ℕ × ℕ) × RatPoly
  have hm : Computable fun q : α × (List ℕ × ℚ) ↦ q.1.1.1 + 1 + q.1.1.2 :=
    Computable.add
      (Computable.add (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.const 1))
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hev : Computable fun q : α × (List ℕ × ℚ) ↦
      evalCoeff (q.1.1.1 + 1 + q.1.1.2) q.1.2 q.2.1 :=
    computable_comp_of_eq computable_evalCoeff
      (Computable.pair hm (Computable.pair (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)))
  have hz : Computable fun q : α × (List ℕ × ℚ) ↦ expZDeg q.1.1.1 q.1.1.2 q.2.1 :=
    computable_comp_of_eq computable_expZDeg
      (Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hP := ComputablePred.forall_mem_list Computable.snd
    (computablePred_or (Computable.computablePred_eq hev (Computable.const (0 : ℚ)))
      (Computable.computablePred_eq hz (Computable.const 1)))
  refine hP.of_eq fun p ↦ ?_
  simp [isZDeg1Bool, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- Computable extraction of the `k`-variable generator list for a Gröbner-fan cell `(W, B)` at
sign code `code`, matching `cellSubGens`. -/
def cellSubGensList (k n : ℕ) (H : List IntHyperplane) (code : ℕ) (W : List ℕ)
    (B : List RatPoly) : List RatTuple :=
  (B.filter (isZDeg1Bool k n)).map fun b ↦
    polyToEvalX0OneTuple k n
      (facePolyList k n H code (polyDegList (k + 1 + n) W b) b)

theorem map_tupleOfMonomialLists_cellSubGensList (k n : ℕ) (H : List IntHyperplane)
    (code : ℕ) (W : List ℕ) (B : List RatPoly) :
    (cellSubGensList k n H code W B).map (MvPolynomial.tupleOfMonomialLists k n) =
      cellSubGens k n (H.map (ofHyperplane n)) code (ofWeightList (k + 1 + n) W)
        (B.map (MvPolynomial.ofMonomialList (k + 1 + n))) := by
  classical
  rw [cellSubGensList, cellSubGens_def, List.map_map, List.filter_map]
  have hfilt : B.filter (isZDeg1Bool k n) =
      B.filter ((fun b : MvPolynomial (Fin (k + 1 + n)) ℚ ↦
          @decide (∀ β ∈ b.support, zDegFin k n β = 1) (Classical.propDecidable _)) ∘
        MvPolynomial.ofMonomialList (k + 1 + n)) := by
    congr 1; funext b
    by_cases h : ∀ β ∈ (MvPolynomial.ofMonomialList (k + 1 + n) b).support, zDegFin k n β = 1
    · rw [(isZDeg1Bool_eq_true_iff k n b).mpr h, Function.comp_apply,
        @decide_eq_true _ (Classical.propDecidable _) h]
    · rw [Bool.eq_false_iff.mpr (mt (isZDeg1Bool_eq_true_iff k n b).mp h), Function.comp_apply,
        @decide_eq_false _ (Classical.propDecidable _) h]
  rw [hfilt, List.map_map]
  refine List.map_congr_left fun b _ ↦ ?_
  simp only [Function.comp_apply, tupleOfMonomialLists_polyToEvalX0OneTuple,
    ofMonomialList_facePolyList, ofExpList_polyDegList]

theorem computable_cellSubGensList :
    Computable fun p : (((ℕ × ℕ) × List IntHyperplane × ℕ) × List ℕ) × List RatPoly ↦
      cellSubGensList p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 := by
  let α := (((ℕ × ℕ) × List IntHyperplane × ℕ) × List ℕ) × List RatPoly
  have hfilt : Computable fun p : α ↦ p.2.filter (isZDeg1Bool p.1.1.1.1 p.1.1.1.2) := by
    have hP : ComputablePred fun q : α × RatPoly ↦
        isZDeg1Bool q.1.1.1.1.1 q.1.1.1.1.2 q.2 = true :=
      computablePred_comp_of_eq computablePred_isZDeg1Bool
        (Computable.pair (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))) Computable.snd)
    refine (computable_list_filter
      (P := fun p : α ↦ fun b : RatPoly ↦ isZDeg1Bool p.1.1.1.1 p.1.1.1.2 b = true)
      (dP := fun _ _ ↦ inferInstance) Computable.snd hP).of_eq fun p ↦ ?_
    simp [Bool.decide_eq_true]
  have hdeg : Computable fun q : α × RatPoly ↦
      polyDegList (q.1.1.1.1.1 + 1 + q.1.1.1.1.2) q.1.1.2 q.2 := by
    have hm : Computable fun q : α × RatPoly ↦ q.1.1.1.1.1 + 1 + q.1.1.1.1.2 :=
      Computable.add
        (Computable.add
          (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
            (Computable.fst.comp Computable.fst))))
          (Computable.const 1))
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst))))
    exact computable_comp_of_eq computable_polyDegList
      (Computable.pair
        (Computable.pair hm (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd)
  have hface : Computable fun q : α × RatPoly ↦
      facePolyList q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2
        (polyDegList (q.1.1.1.1.1 + 1 + q.1.1.1.1.2) q.1.1.2 q.2) q.2 :=
    computable_comp_of_eq computable_facePolyList
      (Computable.pair
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) hdeg)
        Computable.snd)
  have htup : Computable fun q : α × RatPoly ↦
      polyToEvalX0OneTuple q.1.1.1.1.1 q.1.1.1.1.2
        (facePolyList q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2
          (polyDegList (q.1.1.1.1.1 + 1 + q.1.1.1.1.2) q.1.1.2 q.2) q.2) :=
    computable_comp_of_eq computable_polyToEvalX0OneTuple
      (Computable.pair
        (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        hface)
  exact (Computable.list_map hfilt htup.to₂).of_eq fun _ ↦ rfl

end SatAndFaceComp

/-! ### 2. Computable `GL_m(ℤ)` Matrix Action and Laurent-Unit Shift -/

section GLShiftComp

/-- Convert a list-of-rows `IntMat` to an `m × m` integer matrix. -/
def ofIntMat (m : ℕ) (A : IntMat) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦ (A.getD i.val []).getD j.val 0

/-- Convert an `m × m` integer matrix to a list-of-rows `IntMat`. -/
def toIntMat (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) : IntMat :=
  (List.range m).map fun i ↦
    (List.range m).map fun j ↦
      if hi : i < m then if hj : j < m then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem ofIntMat_toIntMat (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    ofIntMat m (toIntMat m A) = A := by
  ext i j
  simp [ofIntMat, toIntMat, List.getD_eq_getElem?_getD]

/-- Decidable check that `A * B = I` and `B * A = I` in `Matrix (Fin m) (Fin m) ℤ`. -/
def isGLPairP (m : ℕ) (A B : IntMat) : Prop :=
  (∀ i < m, ∀ j < m,
    ((List.range m).map fun r ↦ (A.getD i []).getD r 0 * (B.getD r []).getD j 0).sum =
      if i = j then 1 else 0) ∧
  (∀ i < m, ∀ j < m,
    ((List.range m).map fun r ↦ (B.getD i []).getD r 0 * (A.getD r []).getD j 0).sum =
      if i = j then 1 else 0)

theorem isGLPairP_iff (m : ℕ) (A B : IntMat) :
    isGLPairP m A B ↔ ofIntMat m A * ofIntMat m B = 1 ∧ ofIntMat m B * ofIntMat m A = 1 := by
  have hmul : ∀ X Y : IntMat,
      (∀ i < m, ∀ j < m,
        ((List.range m).map fun r ↦ (X.getD i []).getD r 0 * (Y.getD r []).getD j 0).sum =
          if i = j then 1 else 0) ↔
      ofIntMat m X * ofIntMat m Y = 1 := by
    intro X Y
    constructor
    · intro h
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [ofIntMat, Matrix.of_apply, Fin.ext_iff]
      rw [← list_map_range_sum
        (f := fun r ↦ (X.getD i.val []).getD r 0 * (Y.getD r []).getD j.val 0)]
      exact h i.val i.isLt j.val j.isLt
    · intro h i hi j hj
      have hij := congr_fun (congr_fun h ⟨i, hi⟩) ⟨j, hj⟩
      rw [Matrix.mul_apply, Matrix.one_apply] at hij
      simp only [ofIntMat, Matrix.of_apply, Fin.ext_iff] at hij
      rwa [← list_map_range_sum
        (f := fun r ↦ (X.getD i []).getD r 0 * (Y.getD r []).getD j 0)] at hij
  exact and_congr (hmul A B) (hmul B A)

theorem computablePred_isGLPairP :
    ComputablePred fun p : ℕ × IntMat × IntMat ↦ isGLPairP p.1 p.2.1 p.2.2 := by
  have hhalf : ComputablePred fun p : ℕ × IntMat × IntMat ↦
      ∀ i < p.1, ∀ j < p.1,
        ((List.range p.1).map fun r ↦
          (p.2.1.getD i []).getD r 0 * (p.2.2.getD r []).getD j 0).sum =
          if i = j then 1 else 0 := by
    let α := ℕ × IntMat × IntMat
    let β := α × ℕ
    let γ := β × ℕ
    let δ := γ × ℕ
    have hXir : Computable fun s : δ ↦ (s.1.1.1.2.1.getD s.1.1.2 []).getD s.2 0 :=
      computable_list_getD
        (computable_list_getD
          (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp
            (Computable.fst.comp Computable.fst))))
          (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.const []))
        Computable.snd (Computable.const (0 : ℤ))
    have hYrj : Computable fun s : δ ↦ (s.1.1.1.2.2.getD s.2 []).getD s.1.2 0 :=
      computable_list_getD
        (computable_list_getD
          (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp
            (Computable.fst.comp Computable.fst))))
          Computable.snd (Computable.const []))
        (Computable.snd.comp Computable.fst) (Computable.const (0 : ℤ))
    have hrng : Computable fun r : γ ↦ List.range r.1.1.1 :=
      computable_list_range (Computable.fst.comp (Computable.fst.comp Computable.fst))
    have hsum := Computable.list_sum (Computable.list_map hrng (Computable.mul hXir hYrj).to₂)
    have hdelta : Computable fun r : γ ↦ if r.1.2 = r.2 then (1 : ℤ) else 0 :=
      computable_ite
        (Computable.computablePred_eq (Computable.snd.comp Computable.fst) Computable.snd)
        (Computable.const (1 : ℤ)) (Computable.const (0 : ℤ))
    have hforj := (computablePred_forall_lt_nat
      (Computable.fst.comp Computable.fst) (Computable.computablePred_eq hsum hdelta)).of_eq
      fun _ ↦ Iff.rfl
    exact (computablePred_forall_lt_nat Computable.fst hforj).of_eq fun _ ↦ Iff.rfl
  have hswap := computablePred_comp_of_eq hhalf
    (Computable.pair Computable.fst
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)))
  exact (computablePred_and hhalf hswap).of_eq fun _ ↦ Iff.rfl

/-- Matrix-vector product `A * e` on an exponent list `e` in `ℤ^m`. -/
def matMulExpZ (m : ℕ) (A : IntMat) (e : List ℕ) : List ℤ :=
  (List.range m).map fun i ↦
    ((List.range m).map fun j ↦ (A.getD i []).getD j 0 * (e.getD j 0 : ℤ)).sum

theorem matMulExpZ_getD (m : ℕ) (A : IntMat) (e : List ℕ) (i : Fin m) :
    (matMulExpZ m A e).getD i.val 0 =
      intMatrixExpHom (ofIntMat m A) (natToIntExp m (ofExpList m e)) i := by
  rw [intMatrixExpHom_apply, matMulExpZ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.isLt, Option.map_some, Option.getD_some, list_map_range_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [ofIntMat, natToIntExp_apply]

theorem computable_matMulExpZ :
    Computable fun p : ℕ × IntMat × List ℕ ↦ matMulExpZ p.1 p.2.1 p.2.2 := by
  let α := ℕ × IntMat × List ℕ
  let β := α × ℕ
  let γ := β × ℕ
  have hAij : Computable fun r : γ ↦ (r.1.1.2.1.getD r.1.2 []).getD r.2 0 :=
    computable_list_getD
      (computable_list_getD
        (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.snd.comp Computable.fst) (Computable.const []))
      Computable.snd (Computable.const (0 : ℤ))
  have hej : Computable fun r : γ ↦ (r.1.1.2.2.getD r.2 0 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (computable_list_getD
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd (Computable.const 0))
  have hrow := Computable.list_sum
    (Computable.list_map (computable_list_range (Computable.fst.comp Computable.fst))
      (Computable.mul hAij hej).to₂)
  exact (Computable.list_map (computable_list_range Computable.fst) hrow.to₂).of_eq fun _ ↦ rfl

/-- Check that shifting every exponent `A * e` of `G` by `+(D, ..., D)` yields nonnegative
exponents in every coordinate `i < m`. -/
def validShiftP (m : ℕ) (A : IntMat) (D : ℕ) (G : List RatTuple) : Prop :=
  ∀ g ∈ G, ∀ p ∈ g, ∀ t ∈ p, ∀ i < m, 0 ≤ (matMulExpZ m A t.1).getD i 0 + (D : ℤ)

theorem computablePred_validShiftP :
    ComputablePred fun p : (ℕ × IntMat × ℕ) × List RatTuple ↦
      validShiftP p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let α := (ℕ × IntMat × ℕ) × List RatTuple
  let β := α × RatTuple
  let γ := β × RatPoly
  let δ := γ × (List ℕ × ℚ)
  let ε := δ × ℕ
  have hm : Computable fun s : ε ↦ s.1.1.1.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have hA : Computable fun s : ε ↦ s.1.1.1.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
  have hD : Computable fun s : ε ↦ (s.1.1.1.1.1.2.2 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))))))
  have hmul : Computable fun s : ε ↦ matMulExpZ s.1.1.1.1.1.1 s.1.1.1.1.1.2.1 s.1.2.1 :=
    computable_comp_of_eq computable_matMulExpZ
      (Computable.pair hm (Computable.pair hA
        (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have hcoord : Computable fun s : ε ↦
      (matMulExpZ s.1.1.1.1.1.1 s.1.1.1.1.1.2.1 s.1.2.1).getD s.2 0 + (s.1.1.1.1.1.2.2 : ℤ) :=
    Computable.add (computable_list_getD hmul Computable.snd (Computable.const (0 : ℤ))) hD
  have hfori := (computablePred_forall_lt_nat
    (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp Computable.fst))))
    (computablePred_int_le (Computable.const (0 : ℤ)) hcoord)).of_eq fun _ ↦ Iff.rfl
  have hfort := ComputablePred.forall_mem_list Computable.snd hfori
  have hforp := ComputablePred.forall_mem_list Computable.snd hfort
  exact (ComputablePred.forall_mem_list Computable.snd hforp).of_eq fun _ ↦ Iff.rfl

/-- Apply monomial matrix `A` and uniform positive shift `D` to a sparse rational polynomial. -/
def shiftPolyList (m : ℕ) (A : IntMat) (D : ℕ) (p : RatPoly) : RatPoly :=
  p.map fun t ↦
    ((List.range m).map fun i ↦ ((matMulExpZ m A t.1).getD i 0 + (D : ℤ)).toNat, t.2)

/-- Apply monomial matrix `A` and uniform positive shift `D` to every generator in `G`. -/
def shiftGenList (m : ℕ) (A : IntMat) (D : ℕ) (G : List RatTuple) : List RatTuple :=
  G.map fun g ↦ g.map (shiftPolyList m A D)

theorem computable_shiftGenList :
    Computable fun p : (ℕ × IntMat × ℕ) × List RatTuple ↦
      shiftGenList p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  let α := (ℕ × IntMat × ℕ) × List RatTuple
  let β := α × RatTuple
  let γ := β × RatPoly
  let δ := γ × (List ℕ × ℚ)
  let ε := δ × ℕ
  have hm : Computable fun s : ε ↦ s.1.1.1.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))))
  have hA : Computable fun s : ε ↦ s.1.1.1.1.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
  have hD : Computable fun s : ε ↦ (s.1.1.1.1.1.2.2 : ℤ) :=
    Computability.primrec_int_ofNat.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
        (Computable.fst.comp (Computable.fst.comp Computable.fst))))))
  have hmul : Computable fun s : ε ↦ matMulExpZ s.1.1.1.1.1.1 s.1.1.1.1.1.2.1 s.1.2.1 :=
    computable_comp_of_eq computable_matMulExpZ
      (Computable.pair hm (Computable.pair hA
        (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have hentry : Computable fun s : ε ↦
      ((matMulExpZ s.1.1.1.1.1.1 s.1.1.1.1.1.2.1 s.1.2.1).getD s.2 0 +
        (s.1.1.1.1.1.2.2 : ℤ)).toNat :=
    computable_int_toNat
      (Computable.add (computable_list_getD hmul Computable.snd (Computable.const (0 : ℤ))) hD)
  have hexp : Computable fun d : δ ↦
      ((List.range d.1.1.1.1.1).map fun i ↦
        ((matMulExpZ d.1.1.1.1.1 d.1.1.1.1.2.1 d.2.1).getD i 0 +
          (d.1.1.1.1.2.2 : ℤ)).toNat, d.2.2) :=
    Computable.pair
      (Computable.list_map
        (computable_list_range (Computable.fst.comp (Computable.fst.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
        hentry.to₂)
      (Computable.snd.comp Computable.snd)
  have hp : Computable fun r : γ ↦ shiftPolyList r.1.1.1.1 r.1.1.1.2.1 r.1.1.1.2.2 r.2 :=
    (Computable.list_map Computable.snd hexp.to₂).of_eq fun _ ↦ rfl
  have hg : Computable fun q : β ↦ q.2.map (shiftPolyList q.1.1.1 q.1.1.2.1 q.1.1.2.2) :=
    (Computable.list_map Computable.snd hp.to₂).of_eq fun _ ↦ rfl
  exact (Computable.list_map Computable.snd hg.to₂).of_eq fun _ ↦ rfl

theorem exists_validShift (m : ℕ) (A : IntMat) (G : List RatTuple) :
    ∃ D : ℕ, validShiftP m A D G := by
  let vals : List ℕ :=
    G.flatMap fun g ↦ g.flatMap fun p ↦ p.flatMap fun t ↦
      (List.range m).map fun i ↦ (-(matMulExpZ m A t.1).getD i 0).toNat
  refine ⟨vals.foldr max 0, fun g hg p hp t ht i hi ↦ ?_⟩
  have hmem : (-(matMulExpZ m A t.1).getD i 0).toNat ∈ vals := by
    simp only [vals, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨g, hg, p, hp, t, ht, i, hi, rfl⟩
  have hle : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact le_max_left _ _
      · exact le_trans (ih hxs) (le_max_right _ _)
  have hbound := hle vals _ hmem
  omega

theorem laurentSpanRealOfLists_shiftGenList {m n : ℕ} {A B : IntMat} {D : ℕ}
    {G : List RatTuple}
    (hAB : ofIntMat m A * ofIntMat m B = 1)
    (hvalid : validShiftP m A D G) :
    AddMonoidAlgebra.laurentSpanRealOfLists m n (shiftGenList m A D G) =
      laurentMatrixSubmodule (ofIntMat m A) (AddMonoidAlgebra.laurentSpanRealOfLists m n G) := by
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  let μD : Fin m →₀ ℤ := Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (D : ℤ)
  have hshift_poly : ∀ (p : RatPoly),
      (∀ t ∈ p, ∀ i < m, 0 ≤ (matMulExpZ m A t.1).getD i 0 + (D : ℤ)) →
      polyToLaurent m (MvPolynomial.map φ (MvPolynomial.ofMonomialList m (shiftPolyList m A D p))) =
        AddMonoidAlgebra.single μD (1 : ℝ) *
          laurentMatrixRingHom (ofIntMat m A)
            (polyToLaurent m (MvPolynomial.map φ (MvPolynomial.ofMonomialList m p))) := by
    intro p hp
    induction p with
    | nil => simp [shiftPolyList, MvPolynomial.ofMonomialList_nil]
    | cons t ps ih =>
      simp only [shiftPolyList, List.map_cons] at ih ⊢
      rw [ofMonomialList_cons_ofExpList, ofMonomialList_cons_ofExpList, map_add, map_add,
        map_add, map_add, map_add, mul_add, ih (fun s hs ↦ hp s (List.mem_cons_of_mem t hs))]
      congr 1
      rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, polyToLaurent_monomial,
        polyToLaurent_monomial, laurentMatrixRingHom_single, AddMonoidAlgebra.single_mul_single,
        one_mul]
      refine congr_arg (fun d ↦ AddMonoidAlgebra.single d (φ t.2)) ?_
      ext i
      rw [natToIntExp_apply, ofExpList_apply, add_apply, ← matMulExpZ_getD]
      have hnn := hp t (List.mem_cons_self ..) i.val i.isLt
      simp only [μD, Finsupp.coe_equivFunOnFinite_symm, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some] at hnn ⊢
      omega
  have hgen_eq : ∀ (r : Fin G.length) (i : Fin n),
      MvPolynomial.toLaurentHom
        (MvPolynomial.map φ (MvPolynomial.tupleOfMonomialLists m n
          ((shiftGenList m A D G)[r.val]'(by simp [shiftGenList])) i)) =
      AddMonoidAlgebra.single μD (1 : ℝ) *
        laurentMatrixRingHom (ofIntMat m A)
          (MvPolynomial.toLaurentHom
            (MvPolynomial.map φ (MvPolynomial.tupleOfMonomialLists m n (G[r.val]) i))) := by
    intro r i
    rw [← polyToLaurent_eq_toLaurentHom, ← polyToLaurent_eq_toLaurentHom]
    rw [MvPolynomial.tupleOfMonomialLists_apply, MvPolynomial.tupleOfMonomialLists_apply]
    simp only [shiftGenList, List.getElem_map]
    by_cases hi : i.val < (G[r.val]).length
    · have hget1 : (G[r.val].map (shiftPolyList m A D)).getD i.val [] =
          shiftPolyList m A D (G[r.val].getD i.val []) := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget1]
      exact hshift_poly (G[r.val].getD i.val []) (fun t ht ↦ by
        have hp_mem : G[r.val].getD i.val [] ∈ G[r.val] := by
          simp [List.getD_eq_getElem?_getD, hi]
        exact hvalid G[r.val] (List.getElem_mem _) _ hp_mem t ht)
    · have hget1 : (G[r.val].map (shiftPolyList m A D)).getD i.val [] = [] := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hget2 : G[r.val].getD i.val [] = [] := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget1, hget2]
      simp [MvPolynomial.ofMonomialList_nil]
  have hunit : AddMonoidAlgebra.single (-μD) (1 : ℝ) * AddMonoidAlgebra.single μD (1 : ℝ) = 1 := by
    rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl
  ext f
  rw [AddMonoidAlgebra.laurentSpanRealOfLists_def, AddMonoidAlgebra.laurentSpanRealOfLists_def,
    mem_laurentMatrixSubmodule_iff hAB,
    AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum]
  constructor
  · rintro ⟨c, rfl⟩
    let L_G := G.map fun t i ↦ MvPolynomial.map φ (MvPolynomial.tupleOfMonomialLists m n t i)
    let L_S := (shiftGenList m A D G).map fun t i ↦
      MvPolynomial.map φ (MvPolynomial.tupleOfMonomialLists m n t i)
    have hlen_SG : L_S.length = L_G.length := by simp [L_S, L_G, shiftGenList]
    refine ⟨∑ r : Fin L_G.length,
        laurentMatrixRingHom (ofIntMat m B)
          (c (r.cast hlen_SG.symm) * AddMonoidAlgebra.single μD 1) •
          (fun i ↦ MvPolynomial.toLaurentHom (L_G.get r i)), ?_, ?_⟩
    · rw [AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum]
      exact ⟨fun r ↦ laurentMatrixRingHom (ofIntMat m B)
        (c (r.cast hlen_SG.symm) * AddMonoidAlgebra.single μD 1), rfl⟩
    · funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        laurentMatrixRingHom_comp, hAB, laurentMatrixRingHom_one]
      refine Fintype.sum_equiv (finCongr hlen_SG) _ _ fun r ↦ ?_
      have hrG : r.val < G.length := by simpa [L_S, shiftGenList] using r.isLt
      have hgr := hgen_eq ⟨r.val, hrG⟩ i
      have hcast : (finCongr hlen_SG r).cast hlen_SG.symm = r := Fin.ext rfl
      rw [hcast]
      change c r * MvPolynomial.toLaurentHom (L_S.get r i) =
        c r * AddMonoidAlgebra.single μD 1 *
          laurentMatrixRingHom (ofIntMat m A)
            (MvPolynomial.toLaurentHom (L_G.get (finCongr hlen_SG r) i))
      simp only [L_S, L_G, List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast]
      rw [hgr, mul_assoc]
  · rintro ⟨g, hg, rfl⟩
    rw [AddMonoidAlgebra.mem_laurentSpanOfList_iff_exists_sum] at hg
    obtain ⟨c, rfl⟩ := hg
    let L_G := G.map fun t i ↦ MvPolynomial.map φ (MvPolynomial.tupleOfMonomialLists m n t i)
    let L_S := (shiftGenList m A D G).map fun t i ↦
      MvPolynomial.map φ (MvPolynomial.tupleOfMonomialLists m n t i)
    have hlen_SG : L_S.length = L_G.length := by simp [L_S, L_G, shiftGenList]
    refine ⟨fun r ↦ laurentMatrixRingHom (ofIntMat m A) (c (r.cast hlen_SG)) *
        AddMonoidAlgebra.single (-μD) 1, ?_⟩
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Fintype.sum_equiv (finCongr hlen_SG) _ _ fun r ↦ ?_
    have hrG : r.val < G.length := by simpa [L_S, shiftGenList] using r.isLt
    have hgr := hgen_eq ⟨r.val, hrG⟩ i
    change laurentMatrixRingHom (ofIntMat m A) (c (r.cast hlen_SG)) *
        AddMonoidAlgebra.single (-μD) 1 * MvPolynomial.toLaurentHom (L_S.get r i) =
      laurentMatrixRingHom (ofIntMat m A) (c (finCongr hlen_SG r)) *
        laurentMatrixRingHom (ofIntMat m A)
          (MvPolynomial.toLaurentHom (L_G.get (finCongr hlen_SG r) i))
    simp only [L_S, L_G, List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast]
    rw [hgr, mul_assoc, ← mul_assoc (AddMonoidAlgebra.single (-μD) (1 : ℝ)), hunit, one_mul]

end GLShiftComp

end PaperLib
