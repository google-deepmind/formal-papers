/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# Maximum Weight Matching and Simple b-Matching

Defines `PaperLib.Complexity.MaxWeightMatching` and `PaperLib.Complexity.MaxWeightSimpleBMatching`,
proves polynomial-time rational summation (`PaperLib.Complexity.computableInPolyTime_ratSum`),
establishes `InNP encMaxWeightMatching MaxWeightMatching` with exact `K₃` witnesses, and proves
Tutte's polynomial-time many-one reduction from `MaxWeightSimpleBMatching` to `MaxWeightMatching`
under standard Lean axioms.

## Main definitions

* `PaperLib.Complexity.WeightedEdge`, `MaxWeightMatchingInstance`, `encMaxWeightMatching`,
  `MaxWeightMatching`, `SimpleBMatchingInstance`, `MaxWeightSimpleBMatching`.

## Main results

* `PaperLib.Complexity.computableInPolyTime_ratSum`, `MaxWeightMatching_mem_NP`,
  `polyTimeReducible_simpleBMatching_maxWeightMatching`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* W. T. Tutte, *A short proof of the factor theorem for finite graphs*,
  Canad. J. Math. **6** (1954), 347–352.
-/

public section

namespace PaperLib.Complexity

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### Carriers and exposed binary encodings -/

/-- Canonical 2-element zigzag natural serialization `[intToNatCode q.num, q.den]` of `q : ℚ`. -/
@[expose] def ratToNats (q : ℚ) : List ℕ := [intToNatCode q.num, q.den]
/-- Exposed binary encoding of `ℚ` via `[intToNatCode q.num, q.den]`. -/
@[expose] def encRat : ℚ ↪ List Bool where
  toFun q := encodeBinaryNatList (ratToNats q)
  inj' a b h := by
    have hl := encodeBinaryNatList_injective h
    simp only [ratToNats, List.cons.injEq, and_true] at hl
    exact Rat.ext (by simpa [natCodeToInt_intToNatCode] using congrArg natCodeToInt hl.1) hl.2
/-- Exposed binary encoding of `List ℚ` via flattened `[intToNatCode q.num, q.den]` pairs. -/
@[expose] def encRatList : List ℚ ↪ List Bool where
  toFun qs := encodeBinaryNatList (qs.flatMap ratToNats)
  inj' xs ys h := by
    have hinj : ∀ l₁ l₂ : List ℚ, l₁.flatMap ratToNats = l₂.flatMap ratToNats → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ h'; cases l₂ with | nil => rfl | cons _ _ => simp [ratToNats] at h'
      | cons a as ih =>
        intro l₂ h'; cases l₂ with
        | nil => simp [ratToNats] at h'
        | cons b bs =>
          simp only [List.flatMap_cons, ratToNats, List.cons_append, List.nil_append,
            List.cons.injEq] at h'
          exact congrArg₂ List.cons (Rat.ext
            (by simpa [natCodeToInt_intToNatCode] using congrArg natCodeToInt h'.1) h'.2.1)
            (ih bs h'.2.2)
    exact hinj xs ys (encodeBinaryNatList_injective h)

/-- An undirected edge between vertices `u` and `v` with rational weight `weight`. -/
@[ext] structure WeightedEdge where
  /-- First endpoint. -/
  u : ℕ
  /-- Second endpoint. -/
  v : ℕ
  /-- Edge weight. -/
  weight : ℚ
  deriving DecidableEq, Repr
/-- Canonical 4-element natural serialization `[u, v, intToNatCode weight.num, weight.den]`. -/
@[expose] def edgeToNats (e : WeightedEdge) : List ℕ :=
  [e.u, e.v, intToNatCode e.weight.num, e.weight.den]
/-- Exposed binary encoding of a `WeightedEdge`. -/
@[expose] def encWeightedEdge : WeightedEdge ↪ List Bool where
  toFun e := encodeBinaryNatList (edgeToNats e)
  inj' a b h := by
    have hl := encodeBinaryNatList_injective h
    simp only [edgeToNats, List.cons.injEq, and_true] at hl
    exact WeightedEdge.ext hl.1 hl.2.1 (Rat.ext
      (by simpa [natCodeToInt_intToNatCode] using congrArg natCodeToInt hl.2.2.1) hl.2.2.2)

/-- Exposed binary list encoding of weighted edges. -/
@[expose] def encWeightedEdgeList : List WeightedEdge ↪ List Bool where
  toFun es := encodeBinaryNatList (es.flatMap edgeToNats)
  inj' xs ys h := by
    have hinj : ∀ l₁ l₂ : List WeightedEdge,
        l₁.flatMap edgeToNats = l₂.flatMap edgeToNats → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ h'; cases l₂ with | nil => rfl | cons _ _ => simp [edgeToNats] at h'
      | cons a as ih =>
        intro l₂ h'; cases l₂ with
        | nil => simp [edgeToNats] at h'
        | cons b bs =>
          simp only [List.flatMap_cons, edgeToNats, List.cons_append, List.nil_append,
            List.cons.injEq] at h'
          exact congrArg₂ List.cons (WeightedEdge.ext h'.1 h'.2.1 (Rat.ext
            (by simpa [natCodeToInt_intToNatCode] using congrArg natCodeToInt h'.2.2.1)
            h'.2.2.2.1)) (ih bs h'.2.2.2.2)
    exact hinj xs ys (encodeBinaryNatList_injective h)

/-- An instance of the maximum-weight matching decision problem on `{0, …, numVertices - 1}`. -/
@[ext] structure MaxWeightMatchingInstance where
  /-- Number of vertices (encoded in unary so graph size bounds `numVertices`). -/
  numVertices : ℕ
  /-- List of weighted undirected edges. -/
  edges : List WeightedEdge
  /-- Target total matching weight. -/
  threshold : ℚ
  deriving DecidableEq, Repr
/-- Exposed encoding of `MaxWeightMatchingInstance` with unary `numVertices` and binary weights. -/
@[expose] def encMaxWeightMatching : MaxWeightMatchingInstance ↪ List Bool where
  toFun x := encPair encUnary (encPair encWeightedEdgeList encRat)
    (x.numVertices, x.edges, x.threshold)
  inj' a b h := by
    have hr := (encPair encUnary (encPair encWeightedEdgeList encRat)).injective h
    simp only [Prod.mk.injEq] at hr
    exact MaxWeightMatchingInstance.ext hr.1 hr.2.1 hr.2.2
/-- Canonical unordered endpoint key of a weighted edge. -/
@[expose] def WeightedEdge.pairKey (e : WeightedEdge) : ℕ × ℕ := (min e.u e.v, max e.u e.v)
theorem WeightedEdge.pairKey_eq (e : WeightedEdge) :
    e.pairKey = (min e.u e.v, max e.u e.v) := rfl
/-- Two edges are vertex-disjoint if they share no endpoint. -/
@[expose] def WeightedEdge.Disjoint (e₁ e₂ : WeightedEdge) : Prop :=
  e₁.u ≠ e₂.u ∧ e₁.u ≠ e₂.v ∧ e₁.v ≠ e₂.u ∧ e₁.v ≠ e₂.v
theorem WeightedEdge.disjoint_iff (e₁ e₂ : WeightedEdge) :
    e₁.Disjoint e₂ ↔ e₁.u ≠ e₂.u ∧ e₁.u ≠ e₂.v ∧ e₁.v ≠ e₂.u ∧ e₁.v ≠ e₂.v := Iff.rfl
/-- A `MaxWeightMatchingInstance` is well-formed when all edges are loopless, stay within
`{0, …, numVertices - 1}`, have nonnegative rational weights, and define a simple graph (no
duplicate unordered pairs). -/
@[expose] def MaxWeightMatchingInstance.IsWellFormed (x : MaxWeightMatchingInstance) : Prop :=
  (∀ e ∈ x.edges, e.u < x.numVertices ∧ e.v < x.numVertices ∧ e.u ≠ e.v ∧ 0 ≤ e.weight) ∧
    (x.edges.map WeightedEdge.pairKey).Nodup
theorem MaxWeightMatchingInstance.isWellFormed_iff (x : MaxWeightMatchingInstance) :
    x.IsWellFormed ↔
      (∀ e ∈ x.edges, e.u < x.numVertices ∧ e.v < x.numVertices ∧ e.u ≠ e.v ∧ 0 ≤ e.weight) ∧
        (x.edges.map WeightedEdge.pairKey).Nodup := Iff.rfl
/-- `M` is a matching in `x` if every edge of `M` belongs to `x.edges` and distinct edges of `M`
are pairwise vertex-disjoint. -/
@[expose] def MaxWeightMatchingInstance.IsMatching (x : MaxWeightMatchingInstance)
    (M : Finset WeightedEdge) : Prop :=
  (∀ e ∈ M, e ∈ x.edges) ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.Disjoint e₂
/-- Total weight of a finite set of weighted edges. -/
@[expose] def matchingWeight (M : Finset WeightedEdge) : ℚ := ∑ e ∈ M, e.weight
@[simp] theorem matchingWeight_empty : matchingWeight ∅ = 0 := by simp [matchingWeight]
theorem matchingWeight_eq_sum (M : Finset WeightedEdge) :
    matchingWeight M = ∑ e ∈ M, e.weight := rfl

/-- The **Maximum Weight Matching** decision problem: well-formed simple weighted graphs
admitting a matching of total weight at least `threshold`. -/
@[expose] def MaxWeightMatching : Set MaxWeightMatchingInstance :=
  {x | x.IsWellFormed ∧ ∃ M : Finset WeightedEdge, x.IsMatching M ∧ x.threshold ≤ matchingWeight M}

/-! ### Polynomial-time rational arithmetic and list summation -/

private def ratAddRaw (p q : List ℕ) : List ℕ :=
  let aN := natCodeToInt (p.getD 0 0); let aD := p.getD 1 0
  let bN := natCodeToInt (q.getD 0 0); let bD := q.getD 1 0
  let rawN := aN * (bD : ℤ) + bN * (aD : ℤ); let rawD := aD * bD
  let g := extGcdG rawN.natAbs rawD
  [intToNatCode (rawN / (g : ℤ)), rawD / g]

private theorem ratAddRaw_spec (a b : ℚ) :
    ratAddRaw (ratToNats a) (ratToNats b) = ratToNats (a + b) ∧
    (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den ∧
    (a + b).den ≤ a.den * b.den := by
  unfold ratAddRaw ratToNats
  simp only [List.getD_cons_zero, List.getD_cons_succ, natCodeToInt_intToNatCode]
  set rawN : ℤ := a.num * (b.den : ℤ) + b.num * (a.den : ℤ)
  set rawD : ℕ := a.den * b.den
  set g : ℕ := extGcdG rawN.natAbs rawD
  have hg : g = Nat.gcd rawN.natAbs rawD := extGcdG_eq_gcd rawN.natAbs rawD
  have hrawD_pos : 0 < rawD := Nat.mul_pos a.den_pos b.den_pos
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ hrawD_pos
  have hgdvdN : (g : ℤ) ∣ rawN := hg ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_left rawN.natAbs rawD)
  have hgdvdD : g ∣ rawD := hg ▸ Nat.gcd_dvd_right rawN.natAbs rawD
  have hnumAbs : (rawN / (g : ℤ)).natAbs = rawN.natAbs / g := by
    obtain ⟨k, hk⟩ := hgdvdN
    rw [hk, Int.mul_ediv_cancel_left _ (by omega : (g : ℤ) ≠ 0), Int.natAbs_mul,
      Int.natAbs_natCast, Nat.mul_div_cancel_left _ hg_pos]
  have hcop : Nat.Coprime (rawN / (g : ℤ)).natAbs (rawD / g) := by
    rw [hnumAbs, hg]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hg_pos)
  have hden_ne : rawD / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hrawD_pos hgdvdD) hg_pos).ne'
  let q' : ℚ := ⟨rawN / (g : ℤ), rawD / g, hden_ne, hcop⟩
  have hq' : a + b = q' := by
    have hqN : ((q'.num : ℚ)) * (g : ℚ) = (rawN : ℚ) := by exact_mod_cast Int.ediv_mul_cancel hgdvdN
    have hqD : ((q'.den : ℚ)) * (g : ℚ) = (rawD : ℚ) := by exact_mod_cast Nat.div_mul_cancel hgdvdD
    have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hqd : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, ← Rat.num_div_den q',
      div_add_div _ _ ha hb, div_eq_div_iff (mul_ne_zero ha hb) hqd]
    rw [show (a.num : ℚ) * (b.den : ℚ) + (a.den : ℚ) * (b.num : ℚ) = (rawN : ℚ) by
        simp only [rawN]; push_cast; ring,
      show (a.den : ℚ) * (b.den : ℚ) = (rawD : ℚ) by simp only [rawD]; push_cast; ring,
      ← hqN, ← hqD]; ring
  rw [hq']
  refine ⟨rfl, ?_, Nat.div_le_self _ _⟩
  calc q'.num.natAbs = rawN.natAbs / g := hnumAbs
    _ ≤ rawN.natAbs := Nat.div_le_self _ _
    _ ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
    _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by simp [Int.natAbs_mul]

private theorem computableInPolyTime_ratAddRaw :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      encodeBinaryNatList (fun p ↦ ratAddRaw p.1 p.2) := by
  let E := encodeProdList encodeBinaryNatList encodeBinaryNatList
  have haN := (((pfst : ComputableInPolyTime E _ _).prodMk (pconst 0)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have haD := ((pfst : ComputableInPolyTime E _ _).prodMk (pconst 1)).comp
    computableInPolyTime_getD_binNatList
  have hbN := (((psnd : ComputableInPolyTime E _ _).prodMk (pconst 0)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have hbD := ((psnd : ComputableInPolyTime E _ _).prodMk (pconst 1)).comp
    computableInPolyTime_getD_binNatList
  have hrawN := (((haN.prodMk (hbD.comp computableInPolyTime_natCast_int)).comp
    computableInPolyTime_mul_int).prodMk ((hbN.prodMk
    (haD.comp computableInPolyTime_natCast_int)).comp computableInPolyTime_mul_int)).comp
    computableInPolyTime_add_int
  have hrawD := (haD.prodMk hbD).comp computableInPolyTime_mul_nat_binary
  have hg := ((hrawN.comp computableInPolyTime_natAbs_int).prodMk hrawD).comp
    computableInPolyTime_extGcdG
  exact ((((hrawN.prodMk (hg.comp computableInPolyTime_natCast_int)).comp
    computableInPolyTime_ediv_int).comp computableInPolyTime_intToNatCode).prodMk
    (((hrawD.prodMk hg).comp computableInPolyTime_div_nat_binary).comp
      computableInPolyTime_singleton_binNatList)).comp computableInPolyTime_cons_binNatList

private theorem computableInPolyTime_ratToNats {α αΓ : Type} {ea : α → List αΓ} {f : α → ℚ}
    (hf : ComputableInPolyTime ea encRat f) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ ratToNats (f x)) :=
  hf.comp (computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryNatList)
    ratToNats (fun _ ↦ rfl) (fun _ ↦ rfl))
private theorem computableInPolyTime_rat_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea encRat f) (hg : ComputableInPolyTime ea encRat g) :
    ComputableInPolyTime ea encRat (fun x ↦ f x + g x) :=
  computableInPolyTime_of_raw
    ((((computableInPolyTime_ratToNats hf).prodMk (computableInPolyTime_ratToNats hg)).comp
      computableInPolyTime_ratAddRaw).comp computableInPolyTime_encodeBinaryNatList_raw)
    fun x ↦ congrArg encodeBinaryNatList (ratAddRaw_spec (f x) (g x)).1
private theorem computableInPolyTime_rat_le {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → ℚ} (hf : ComputableInPolyTime ea encRat f) (hg : ComputableInPolyTime ea encRat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) := by
  have hf' := computableInPolyTime_ratToNats hf
  have hg' := computableInPolyTime_ratToNats hg
  have haN := ((hf'.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCodeToInt
  have haD := ((hf'.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCast_int
  have hbN := ((hg'.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCodeToInt
  have hbD := ((hg'.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCast_int
  exact ((((haN.prodMk hbD).comp computableInPolyTime_mul_int).prodMk
    ((hbN.prodMk haD).comp computableInPolyTime_mul_int)).comp computableInPolyTime_le_int).of_eq
    fun x ↦ by
      simp only [Function.comp_apply, ratToNats, List.getD_cons_zero, List.getD_cons_succ,
        natCodeToInt_intToNatCode]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      conv_rhs =>
        rw [← Rat.num_div_den (f x), ← Rat.num_div_den (g x),
          div_le_div_iff₀ (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)]
      exact_mod_cast Iff.rfl

private theorem length_encodeBinaryNat_le_of_mem {d : ℕ} {ds : List ℕ} (hd : d ∈ ds) :
    (encodeBinaryNat d).length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => cases hd
  | cons x xs ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    rcases List.mem_cons.mp hd with rfl | hmem
    · have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦
        by induction bs with | nil => rfl | cons _ _ h => simp; omega
      rw [hfm]; omega
    · have := ih hmem; omega

private theorem length_le_encodeBinaryNatList (ds : List ℕ) :
    ds.length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => simp
  | cons _ _ ih => rw [encodeBinaryNatList_cons]; simp; omega
private theorem length_encodeBinaryNatList_le_of_lt (ds : List ℕ) (B : ℕ)
    (h : ∀ v ∈ ds, v < 2 ^ B) : (encodeBinaryNatList ds).length ≤ ds.length * (2 * B + 2) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm, List.length_cons,
      Nat.add_one_mul]
    have h1 := length_encodeBinaryNat_le_of_lt_two_pow d B (h d List.mem_cons_self)
    have h2 := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    simp only [List.length_cons, List.length_nil]; nlinarith
private theorem flatMap_ratToNats_getD (qs : List ℚ) (i : ℕ) (hi : i < qs.length) :
    (qs.flatMap ratToNats).getD (2 * i) 0 = intToNatCode (qs[i]'hi).num ∧
    (qs.flatMap ratToNats).getD (2 * i + 1) 0 = (qs[i]'hi).den := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q rest ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i' =>
      have h1 : 2 * (i' + 1) = 2 * i' + 2 := by omega
      have h2 : 2 * i' + 2 + 1 = (2 * i' + 1) + 2 := by omega
      rw [h1, h2]; exact ih i' (by simp at hi; omega)
private def ratSumStep (p : (List ℚ × ℕ) × List ℕ) : List ℕ :=
  let L := p.1.1.flatMap ratToNats
  ratAddRaw p.2 [L.getD (2 * p.1.2) 0, L.getD (2 * p.1.2 + 1) 0]
private theorem iterNatList_ratSumStep_eq (qs : List ℚ) (k : ℕ) (hk : k ≤ qs.length) :
    iterNatList ratSumStep (fun _ ↦ [0, 1]) qs k = ratToNats ((qs.take k).foldl (· + ·) 0) := by
  induction k with
  | zero => simp [ratToNats]
  | succ k ih =>
    have hk' : k < qs.length := by omega
    rw [iterNatList_succ, ih (by omega), List.take_succ_eq_append_getElem hk', List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    unfold ratSumStep; dsimp only
    rw [(flatMap_ratToNats_getD qs k hk').1, (flatMap_ratToNats_getD qs k hk').2]
    exact (ratAddRaw_spec _ _).1

/-- Rational list summation `List.sum` is computable in polynomial time under `encRatList`. -/
theorem computableInPolyTime_ratSum :
    ComputableInPolyTime encRatList encRat (fun l : List ℚ ↦ l.sum) := by
  have hL : ComputableInPolyTime encRatList encodeBinaryNatList
      (fun l : List ℚ ↦ l.flatMap ratToNats) :=
    computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryNatList)
      (fun l : List ℚ ↦ l.flatMap ratToNats) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hlen : ComputableInPolyTime encRatList unaryUnit List.length :=
    (pdiv (hL.comp computableInPolyTime_length_binNatList) (pconst 2)).of_eq fun l ↦ by
      dsimp only [Function.comp_apply]
      rw [length_flatMap_const (f := ratToNats) (m := 2) (fun _ ↦ rfl)]; omega
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encRatList unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList ratSumStep := by
    let E := encodeProdList (encodeProdList encRatList unaryUnit) encodeBinaryNatList
    have hl : ComputableInPolyTime E encodeBinaryNatList (fun p ↦ p.1.1.flatMap ratToNats) :=
      (pfst.comp pfst).comp hL
    have hk : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
    have he0 := (hl.prodMk (pmul (pconst 2) hk)).comp computableInPolyTime_getD_binNatList
    have he1 := (hl.prodMk (padd (pmul (pconst 2) hk) (pconst 1))).comp
      computableInPolyTime_getD_binNatList
    have hq := (he0.prodMk (he1.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
    exact (psnd.prodMk hq).comp computableInPolyTime_ratAddRaw
  have hiter := computableInPolyTime_iterate_natList hlen (pconst [0, 1]) hstep
    (Polynomial.C 4 * (Polynomial.X * (Polynomial.X + Polynomial.C 2) + Polynomial.C 4))
    fun l i hi ↦ by
      rw [iterNatList_ratSumStep_eq l i hi]
      set M := (encRatList l).length
      have hM_elem : ∀ q ∈ l.take i, q.num.natAbs < 2 ^ M ∧ q.den < 2 ^ M := by
        intro q hq
        have hql : q ∈ l := List.mem_of_mem_take hq
        have h1 : intToNatCode q.num < 2 ^ M := (lt_two_pow_length_encodeBinaryNat _).trans_le
          (Nat.pow_le_pow_right (by omega) (length_encodeBinaryNat_le_of_mem
            (List.mem_flatMap.mpr ⟨q, hql, by simp [ratToNats]⟩)))
        have h2 : q.den < 2 ^ M := (lt_two_pow_length_encodeBinaryNat _).trans_le
          (Nat.pow_le_pow_right (by omega) (length_encodeBinaryNat_le_of_mem
            (List.mem_flatMap.mpr ⟨q, hql, by simp [ratToNats]⟩)))
        have hna : q.num.natAbs ≤ intToNatCode q.num := by
          simpa [natCodeToInt_intToNatCode] using natAbs_natCodeToInt_le (intToNatCode q.num)
        exact ⟨hna.trans_lt h1, h2⟩
      have hrev : ∀ (t : List ℚ) (acc : ℚ) (k : ℕ),
          (∀ q ∈ t, q.num.natAbs < 2 ^ M ∧ q.den < 2 ^ M) →
          acc.num.natAbs ≤ k * 2 ^ (M * (k + 1)) → acc.den ≤ 2 ^ (M * k) →
          (t.foldl (· + ·) acc).num.natAbs ≤ (k + t.length) * 2 ^ (M * (k + t.length + 1)) ∧
            (t.foldl (· + ·) acc).den ≤ 2 ^ (M * (k + t.length)) := by
        intro t; induction t with
        | nil => intro acc k _ hnum hden; simpa using ⟨hnum, hden⟩
        | cons q qs ih =>
          intro acc k hqs hnum hden
          have hq := hqs q List.mem_cons_self; have hadd := (ratAddRaw_spec acc q).2
          have hden' : (acc + q).den ≤ 2 ^ (M * (k + 1)) :=
            (hadd.2.trans (Nat.mul_le_mul hden hq.2.le)).trans_eq (by rw [← pow_add]; ring_nf)
          have hnum' : (acc + q).num.natAbs ≤ (k + 1) * 2 ^ (M * (k + 1 + 1)) := by
            have hp1 : 2 ^ (M * (k + 1)) * 2 ^ M = 2 ^ (M * (k + 2)) := by rw [← pow_add]; ring_nf
            have hp2 : 2 ^ M * 2 ^ (M * k) ≤ 2 ^ (M * (k + 2)) := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
            calc (acc + q).num.natAbs ≤ acc.num.natAbs * q.den + q.num.natAbs * acc.den := hadd.1
              _ ≤ (k * 2 ^ (M * (k + 1))) * 2 ^ M + 2 ^ M * 2 ^ (M * k) :=
                Nat.add_le_add (Nat.mul_le_mul hnum hq.2.le) (Nat.mul_le_mul hq.1.le hden)
              _ = k * (2 ^ (M * (k + 1)) * 2 ^ M) + 2 ^ M * 2 ^ (M * k) := by ring
              _ ≤ k * 2 ^ (M * (k + 2)) + 2 ^ (M * (k + 2)) := by
                rw [hp1]; exact Nat.add_le_add_left hp2 _
              _ = (k + 1) * 2 ^ (M * (k + 1 + 1)) := by ring
          simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
            ih (acc + q) (k + 1) (fun x hx ↦ hqs x (List.mem_cons_of_mem _ hx)) hnum' hden'
      have htake : ((l.take i).foldl (· + ·) 0).num.natAbs ≤
          (l.take i).length * 2 ^ (M * ((l.take i).length + 1)) ∧
          ((l.take i).foldl (· + ·) 0).den ≤ 2 ^ (M * (l.take i).length) := by
        simpa using hrev (l.take i) 0 0 hM_elem (by simp) (by simp)
      have hlen_le : (l.take i).length ≤ M := by
        have h1 := length_le_encodeBinaryNatList (l.flatMap ratToNats)
        rw [length_flatMap_const (f := ratToNats) (m := 2) (fun _ ↦ rfl)] at h1
        have hlM : l.length ≤ M := by
          change l.length ≤ (encodeBinaryNatList (l.flatMap ratToNats)).length; omega
        rw [List.length_take]; exact (Nat.min_le_right _ _).trans hlM
      have h1 : (l.take i).length ≤ 2 ^ M := Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by omega) hlen_le)
      have h2 : (l.take i).length * 2 ^ (M * ((l.take i).length + 1)) ≤ 2 ^ (M * (M + 2)) :=
        (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega)
          (show M * ((l.take i).length + 1) ≤ M * (M + 1) by nlinarith))).trans_eq
          (by rw [← pow_add]; ring_nf)
      have hB : ∀ v ∈ ratToNats ((l.take i).foldl (· + ·) 0), v < 2 ^ (M * (M + 2) + 3) := by
        intro v hv
        have hnum_lt : ((l.take i).foldl (· + ·) 0).num.natAbs < 2 ^ (M * (M + 2) + 1) :=
          lt_of_le_of_lt (htake.1.trans h2) (Nat.pow_lt_pow_right (by omega) (by omega))
        have hden_lt : ((l.take i).foldl (· + ·) 0).den < 2 ^ (M * (M + 2) + 3) :=
          lt_of_le_of_lt (htake.2.trans (Nat.pow_le_pow_right (by omega)
            (show M * (l.take i).length ≤ M * (M + 2) + 2 by nlinarith)))
            (Nat.pow_lt_pow_right (by omega) (by omega))
        simp only [ratToNats, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · have hzz := intToNatCode_le ((l.take i).foldl (· + ·) 0).num
          have hpow3 : 2 ^ (M * (M + 2) + 3) = 4 * 2 ^ (M * (M + 2) + 1) := by ring
          have hpos1 : 1 ≤ 2 ^ (M * (M + 2) + 1) := Nat.one_le_two_pow; omega
        · exact hden_lt
      have hle := length_encodeBinaryNatList_le_of_lt _ _ hB
      rw [show (ratToNats ((l.take i).foldl (· + ·) 0)).length = 2 from rfl] at hle
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_of_raw (hiter.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun l ↦ by
      dsimp only [Function.comp_apply]
      rw [iterNatList_ratSumStep_eq l l.length le_rfl, List.take_length, List.sum_eq_foldl]; rfl

/-! ### Non-degenerate benchmarks, list helpers, and NP membership -/

private theorem list_sum_range_eq_finset (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = ∑ idx ∈ Finset.range m, f idx := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
private theorem nodup_getD_inj {α : Type*} {l : List α} (hnd : l.Nodup) (d : α)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l.getD i d = l.getD j d) :
    i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
private def triangleInstance (t : ℚ) : MaxWeightMatchingInstance :=
  ⟨3, [⟨0, 1, 3⟩, ⟨1, 2, 4⟩, ⟨0, 2, 5⟩], t⟩
private theorem triangleInstance_five_mem : triangleInstance 5 ∈ MaxWeightMatching := by
  refine ⟨⟨fun e he ↦ ?_, by decide⟩, {⟨0, 2, 5⟩},
    ⟨fun e he ↦ by rw [Finset.mem_singleton] at he; subst he; simp [triangleInstance],
     fun e₁ h₁ e₂ h₂ hne ↦ absurd ((Finset.mem_singleton.mp h₁).trans
       (Finset.mem_singleton.mp h₂).symm) hne⟩,
    by simp [matchingWeight, triangleInstance]⟩
  simp only [triangleInstance, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
  rcases he with rfl | rfl | rfl <;> norm_num
private theorem triangleInstance_six_notMem : triangleInstance 6 ∉ MaxWeightMatching := by
  rintro ⟨-, M, ⟨hMsub, hMdisj⟩, hwt⟩
  have hle1 : M.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
    by_contra hne
    have hd := hMdisj e₁ h₁ e₂ h₂ hne
    have m₁ := hMsub e₁ h₁; have m₂ := hMsub e₂ h₂
    simp only [triangleInstance, List.mem_cons, List.not_mem_nil, or_false] at m₁ m₂
    rcases m₁ with rfl | rfl | rfl <;> rcases m₂ with rfl | rfl | rfl <;>
      simp [WeightedEdge.Disjoint] at hd hne
  have hle5 : matchingWeight M ≤ 5 := by
    rcases M.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · rw [matchingWeight_empty]; norm_num
    · have hM : M = {e} := Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_singleton.mpr
        (Finset.card_le_one.mp hle1 x hx e he), fun hx ↦ (Finset.mem_singleton.mp hx) ▸ he⟩
      rw [hM, matchingWeight, Finset.sum_singleton]
      have hm := hMsub e he
      simp only [triangleInstance, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> norm_num
  simp only [triangleInstance] at hwt; linarith

private theorem flatMap_edgeToNats_getD (es : List WeightedEdge) (i : ℕ) (hi : i < es.length) :
    (es.flatMap edgeToNats).getD (4 * i) 0 = (es[i]'hi).u ∧
    (es.flatMap edgeToNats).getD (4 * i + 1) 0 = (es[i]'hi).v ∧
    (es.flatMap edgeToNats).getD (4 * i + 2) 0 = intToNatCode (es[i]'hi).weight.num ∧
    (es.flatMap edgeToNats).getD (4 * i + 3) 0 = (es[i]'hi).weight.den := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ i' =>
      have h0 : 4 * (i' + 1) = 4 * i' + 4 := by omega
      have h1 : 4 * i' + 4 + 1 = (4 * i' + 1) + 4 := by omega
      have h2 : 4 * i' + 4 + 2 = (4 * i' + 2) + 4 := by omega
      have h3 : 4 * i' + 4 + 3 = (4 * i' + 3) + 4 := by omega
      rw [h0, h1, h2, h3]; exact ih i' (by simp at hi; omega)

private abbrev MWMRaw : Type := ℕ × List ℕ × List ℕ
private abbrev encMWMProd : MWMRaw → List (Unit ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList encodeBinaryNatList encodeBinaryNatList)
private abbrev encMWMEmb : MWMRaw ↪ List Bool :=
  encPair encUnary (encPair ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
    ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩)

private lemma hasCslib_mwmRaw : HasCslibEncoding encMWMProd encMWMEmb := by
  let _ : HasCslibEncoding encodeBinaryNatList
      ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩ := HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance
private def toMWMRaw (x : MaxWeightMatchingInstance) : MWMRaw :=
  (x.numVertices, x.edges.flatMap edgeToNats, ratToNats x.threshold)
private lemma encMaxWeightMatching_eq_raw (x : MaxWeightMatchingInstance) :
    encMaxWeightMatching x = encMWMEmb (toMWMRaw x) := by
  simp only [encMaxWeightMatching, encMWMEmb, toMWMRaw, Function.Embedding.coeFn_mk, encPair_apply]
  rfl
private theorem computableInPolyTime_toMWMRaw :
    ComputableInPolyTime encMaxWeightMatching encMWMProd toMWMRaw :=
  computableInPolyTime_reencode_along hasCslib_mwmRaw.of_cslib toMWMRaw
    encMaxWeightMatching_eq_raw (fun _ ↦ rfl)

private def mwmWellFormedBool (x : MaxWeightMatchingInstance) : Bool :=
  let m := x.edges.length
  ((List.range m).all fun i ↦
    let e := x.edges.getD i ⟨0, 0, 0⟩
    decide (e.u < x.numVertices) && decide (e.v < x.numVertices) &&
      decide (e.u ≠ e.v) && decide (0 ≤ e.weight)) &&
  ((List.range m).all fun i ↦ (List.range m).all fun j ↦
    decide (i = j) || decide ((x.edges.getD i ⟨0, 0, 0⟩).pairKey ≠
      (x.edges.getD j ⟨0, 0, 0⟩).pairKey))

private theorem mwmWellFormedBool_iff (x : MaxWeightMatchingInstance) :
    mwmWellFormedBool x = true ↔ x.IsWellFormed := by
  simp only [mwmWellFormedBool, MaxWeightMatchingInstance.IsWellFormed, Bool.and_eq_true,
    Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ ?_, List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩⟩
  · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
    have := h1 idx hidx; rw [List.getD_eq_getElem _ _ hidx] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · have hi : i.val < x.edges.length := by simpa using i.isLt
    have hj : j.val < x.edges.length := by simpa using j.isLt
    rcases h2 i.val hi j.val hj with heq | hne
    · exact Fin.ext heq
    · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hne
      simp only [List.getElem_map] at hij; exact (hne hij).elim
  · rw [List.getD_eq_getElem _ _ hi]; have h := h1 _ (List.getElem_mem hi)
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩
  · by_cases hij : i = j
    · exact Or.inl hij
    · right; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact fun hpk ↦ hij (congrArg Fin.val (List.nodup_iff_injective_getElem.mp h2
        (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using hpk)))

private theorem computableInPolyTime_mwmWellFormedBool :
    ComputableInPolyTime encMaxWeightMatching encodeBool mwmWellFormedBool := by
  have hnB := (computableInPolyTime_toMWMRaw.comp pfst).comp computableInPolyTime_unary_to_binary
  have hE : ComputableInPolyTime encMaxWeightMatching encodeBinaryNatList
      (fun x ↦ x.edges.flatMap edgeToNats) :=
    (computableInPolyTime_toMWMRaw.comp psnd).comp pfst
  have hm : ComputableInPolyTime encMaxWeightMatching unaryUnit (fun x ↦ x.edges.length) :=
    (pdiv (hE.comp computableInPolyTime_length_binNatList) (pconst 4)).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [length_flatMap_const (f := edgeToNats) (m := 4) (fun _ ↦ rfl)]; omega
  let E1 := encodeProdList encMaxWeightMatching unaryUnit
  have hE1 : ComputableInPolyTime E1 encodeBinaryNatList (fun p ↦ p.1.edges.flatMap edgeToNats) :=
    pfst.comp hE
  have hu1 := (hE1.prodMk (pmul (pconst 4) psnd)).comp computableInPolyTime_getD_binNatList
  have hv1 := (hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 1))).comp
    computableInPolyTime_getD_binNatList
  have hwN1 := ((hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 2))).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have hall1 : ComputableInPolyTime encMaxWeightMatching encodeBool
      (fun x ↦ (List.range x.edges.length).all fun i ↦
        let e := x.edges.getD i ⟨0, 0, 0⟩
        decide (e.u < x.numVertices) && decide (e.v < x.numVertices) &&
          decide (e.u ≠ e.v) && decide (0 ≤ e.weight)) :=
    (hm.forall_lt (((((hu1.prodMk (pfst.comp hnB)).comp computableInPolyTime_lt_nat_binary).and
      ((hv1.prodMk (pfst.comp hnB)).comp computableInPolyTime_lt_nat_binary)).and
      ((hu1.prodMk hv1).comp computableInPolyTime_eq_nat_binary).not).and
      (((pconst (0 : ℤ)).prodMk hwN1).comp computableInPolyTime_le_int))).of_eq fun x ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
      dsimp only [Function.comp_apply, toMWMRaw, id_eq]
      have hg := flatMap_edgeToNats_getD x.edges i hi
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        List.getD_eq_getElem _ _ hi, hg.1, hg.2.1, hg.2.2.1, natCodeToInt_intToNatCode,
        Rat.num_nonneg]
  let E2 := encodeProdList E1 unaryUnit
  have hE2 : ComputableInPolyTime E2 encodeBinaryNatList
      (fun q ↦ q.1.1.edges.flatMap edgeToNats) := (pfst.comp pfst).comp hE
  have hi2 : ComputableInPolyTime E2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime E2 unaryUnit Prod.snd := psnd
  have hui := (hE2.prodMk (pmul (pconst 4) hi2)).comp computableInPolyTime_getD_binNatList
  have hvi := (hE2.prodMk (padd (pmul (pconst 4) hi2) (pconst 1))).comp
    computableInPolyTime_getD_binNatList
  have huj := (hE2.prodMk (pmul (pconst 4) hj2)).comp computableInPolyTime_getD_binNatList
  have hvj := (hE2.prodMk (padd (pmul (pconst 4) hj2) (pconst 1))).comp
    computableInPolyTime_getD_binNatList
  have hle_i := (hui.prodMk hvi).comp computableInPolyTime_le_nat_binary
  have hle_j := (huj.prodMk hvj).comp computableInPolyTime_le_nat_binary
  have hstep2 := (peq hi2 hj2).or
    (((((ComputableInPolyTime.ite hle_i hui hvi).prodMk
        (ComputableInPolyTime.ite hle_j huj hvj)).comp computableInPolyTime_eq_nat_binary).and
      (((ComputableInPolyTime.ite hle_i hvi hui).prodMk
        (ComputableInPolyTime.ite hle_j hvj huj)).comp computableInPolyTime_eq_nat_binary)).not)
  have hall2 : ComputableInPolyTime encMaxWeightMatching encodeBool
      (fun x ↦ (List.range x.edges.length).all fun i ↦ (List.range x.edges.length).all fun j ↦
        decide (i = j) || decide ((x.edges.getD i ⟨0, 0, 0⟩).pairKey ≠
          (x.edges.getD j ⟨0, 0, 0⟩).pairKey)) :=
    (hm.forall_lt ((pfst.comp hm).forall_lt hstep2)).of_eq fun x ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun i ↦ imp_congr_right fun hi ↦
        forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
      dsimp only [Function.comp_apply]
      have hgi := flatMap_edgeToNats_getD x.edges i hi
      have hgj := flatMap_edgeToNats_getD x.edges j hj
      have hmin_eq : ∀ a b : ℕ, (if a ≤ b then a else b) = min a b := fun a b ↦ by
        by_cases h : a ≤ b <;> simp [h, le_of_not_ge]
      have hmax_eq : ∀ a b : ℕ, (if a ≤ b then b else a) = max a b := fun a b ↦ by
        by_cases h : a ≤ b <;> simp [h, le_of_not_ge]
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hgi.1, hgi.2.1, hgj.1,
        hgj.2.1, decide_eq_true_eq, decide_eq_false_iff_not, hmin_eq, hmax_eq,
        WeightedEdge.pairKey, ne_eq, Prod.mk.injEq, not_and_or]
  exact hall1.and hall2

/-- **Maximum Weight Matching is in NP**. -/
theorem MaxWeightMatching_mem_NP : InNP encMaxWeightMatching MaxWeightMatching := by
  let EIw := encodeProdList encMaxWeightMatching (id : List Bool → List Bool)
  let maskedWeights (p : MaxWeightMatchingInstance × List Bool) : List ℚ :=
    (List.range p.1.edges.length).map fun i ↦
      if p.2.getD i false then (p.1.edges.getD i ⟨0, 0, 0⟩).weight else 0
  let check (p : MaxWeightMatchingInstance × List Bool) : Bool :=
    mwmWellFormedBool p.1 &&
      ((List.range p.1.edges.length).all fun i ↦ (List.range p.1.edges.length).all fun j ↦
        decide (i = j) || !(p.2.getD i false) || !(p.2.getD j false) ||
          (let e₁ := p.1.edges.getD i ⟨0, 0, 0⟩; let e₂ := p.1.edges.getD j ⟨0, 0, 0⟩
           decide (e₁.u ≠ e₂.u) && decide (e₁.u ≠ e₂.v) &&
             decide (e₁.v ≠ e₂.u) && decide (e₁.v ≠ e₂.v))) &&
      decide (p.1.threshold ≤ (maskedWeights p).sum)
  have hE : ComputableInPolyTime EIw encodeBinaryNatList (fun p ↦ p.1.edges.flatMap edgeToNats) :=
    ((pfst.comp computableInPolyTime_toMWMRaw).comp psnd).comp pfst
  have hm : ComputableInPolyTime EIw unaryUnit (fun p ↦ p.1.edges.length) :=
    (pdiv (hE.comp computableInPolyTime_length_binNatList) (pconst 4)).of_eq fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [length_flatMap_const (f := edgeToNats) (m := 4) (fun _ ↦ rfl)]; omega
  have hthr : ComputableInPolyTime EIw encRat (fun p ↦ p.1.threshold) :=
    computableInPolyTime_of_raw
      ((((pfst.comp computableInPolyTime_toMWMRaw).comp psnd).comp psnd).comp
        computableInPolyTime_encodeBinaryNatList_raw) fun _ ↦ rfl
  have hdisj : ComputableInPolyTime EIw encodeBool
      (fun p ↦ (List.range p.1.edges.length).all fun i ↦ (List.range p.1.edges.length).all fun j ↦
        decide (i = j) || !(p.2.getD i false) || !(p.2.getD j false) ||
          (let e₁ := p.1.edges.getD i ⟨0, 0, 0⟩; let e₂ := p.1.edges.getD j ⟨0, 0, 0⟩
           decide (e₁.u ≠ e₂.u) && decide (e₁.u ≠ e₂.v) &&
             decide (e₁.v ≠ e₂.u) && decide (e₁.v ≠ e₂.v))) := by
    let E2 := encodeProdList (encodeProdList EIw unaryUnit) unaryUnit
    have hE2 : ComputableInPolyTime E2 encodeBinaryNatList
        (fun q ↦ q.1.1.1.edges.flatMap edgeToNats) := (pfst.comp pfst).comp hE
    have hw2 : ComputableInPolyTime E2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hi2 : ComputableInPolyTime E2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hj2 : ComputableInPolyTime E2 unaryUnit Prod.snd := psnd
    have hui := (hE2.prodMk (pmul (pconst 4) hi2)).comp computableInPolyTime_getD_binNatList
    have hvi := (hE2.prodMk (padd (pmul (pconst 4) hi2) (pconst 1))).comp
      computableInPolyTime_getD_binNatList
    have huj := (hE2.prodMk (pmul (pconst 4) hj2)).comp computableInPolyTime_getD_binNatList
    have hvj := (hE2.prodMk (padd (pmul (pconst 4) hj2) (pconst 1))).comp
      computableInPolyTime_getD_binNatList
    have hne := ((((hui.prodMk huj).comp computableInPolyTime_eq_nat_binary).not.and
      ((hui.prodMk hvj).comp computableInPolyTime_eq_nat_binary).not).and
      ((hvi.prodMk huj).comp computableInPolyTime_eq_nat_binary).not).and
      ((hvi.prodMk hvj).comp computableInPolyTime_eq_nat_binary).not
    exact (hm.forall_lt ((pfst.comp hm).forall_lt
      ((((peq hi2 hj2).or (pget_d hw2 hi2).not).or (pget_d hw2 hj2).not).or hne))).of_eq fun p ↦ by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range]
      refine forall_congr' fun i ↦ imp_congr_right fun hi ↦
        forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
      dsimp only [Function.comp_apply]
      have hgi := flatMap_edgeToNats_getD p.1.edges i hi
      have hgj := flatMap_edgeToNats_getD p.1.edges j hj
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hgi.1, hgi.2.1, hgj.1, hgj.2.1]
  have hmw : ComputableInPolyTime EIw encRatList maskedWeights := by
    let E1 := encodeProdList EIw unaryUnit
    have hE1 : ComputableInPolyTime E1 encodeBinaryNatList
        (fun q ↦ q.1.1.edges.flatMap edgeToNats) := pfst.comp hE
    have hwn := (hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 2))).comp
      computableInPolyTime_getD_binNatList
    have hwd := (hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 3))).comp
      computableInPolyTime_getD_binNatList
    have hpair := (hwn.prodMk (hwd.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
    have hflat := computableInPolyTime_build_flatMap_binNatList hm
      (ComputableInPolyTime.ite (pget_d (pfst.comp psnd) psnd) hpair (pconst [0, 1]))
    exact computableInPolyTime_of_raw (hflat.comp computableInPolyTime_encodeBinaryNatList_raw)
      fun p ↦ congrArg encodeBinaryNatList (by
        dsimp only [Function.comp_apply, maskedWeights]; rw [List.flatMap_map]
        refine List.flatMap_congr fun i hi ↦ ?_
        have hi' := List.mem_range.mp hi
        have hg := flatMap_edgeToNats_getD p.1.edges i hi'
        rw [List.getD_eq_getElem _ _ hi', hg.2.2.1, hg.2.2.2]
        have hite : ∀ b : Bool,
            (if b = true then [intToNatCode (p.1.edges[i]'hi').weight.num,
              (p.1.edges[i]'hi').weight.den] else [0, 1]) =
              ratToNats (if b = true then (p.1.edges[i]'hi').weight else 0) := by
          intro b; cases b <;> simp [ratToNats]
        exact hite _)
  have hcheck : ComputableInPolyTime EIw encodeBool check :=
    ((pfst.comp computableInPolyTime_mwmWellFormedBool).and hdisj).and
      (computableInPolyTime_rat_le hthr (hmw.comp computableInPolyTime_ratSum))
  refine inNP_iff.mpr ⟨Polynomial.X, check, hcheck, fun x ↦ ?_⟩
  constructor
  · rintro ⟨hwf, M, ⟨hMsub, hMdisj⟩, hMwt⟩
    classical
    let w : List Bool := (List.range x.edges.length).map fun i ↦
      decide (x.edges.getD i ⟨0, 0, 0⟩ ∈ M)
    have hE_nodup : x.edges.Nodup := List.Nodup.of_map _ hwf.2
    refine ⟨w, ?_, ?_⟩
    · simp only [Polynomial.eval_X, w, List.length_map, List.length_range]
      have h1 := length_le_encodeBinaryNatList (x.edges.flatMap edgeToNats)
      rw [length_flatMap_const (f := edgeToNats) (m := 4) (fun _ ↦ rfl)] at h1
      have h2 : (encWeightedEdgeList x.edges).length ≤ (encMaxWeightMatching x).length := by
        simp only [encMaxWeightMatching, Function.Embedding.coeFn_mk, encPair_apply,
          List.length_append]
        have hf : ∀ bs : List Bool, bs.length ≤ (frameBits bs).length := fun bs ↦ by
          induction bs with | nil => simp | cons _ _ ih => rw [frameBits_cons]; simp; omega
        have := hf (encWeightedEdgeList x.edges); omega
      change (encodeBinaryNatList (x.edges.flatMap edgeToNats)).length ≤ _ at h2; omega
    · simp only [check, Bool.and_eq_true, mwmWellFormedBool_iff, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨⟨hwf, fun i hi j hj ↦ ?_⟩, ?_⟩
      · by_cases hij : i = j
        · exact Or.inl (Or.inl (Or.inl hij))
        · by_cases hiM : x.edges.getD i ⟨0, 0, 0⟩ ∈ M
          · by_cases hjM : x.edges.getD j ⟨0, 0, 0⟩ ∈ M
            · right
              have hd := hMdisj _ hiM _ hjM (fun h ↦ hij (nodup_getD_inj hE_nodup _ hi hj h))
              exact ⟨⟨⟨hd.1, hd.2.1⟩, hd.2.2.1⟩, hd.2.2.2⟩
            · exact Or.inl (Or.inr (by simpa [w, hj, List.getD_eq_getElem _ _ hj] using hjM))
          · exact Or.inl (Or.inl (Or.inr (by simpa [w, hi, List.getD_eq_getElem _ _ hi] using hiM)))
      · have hsum_eq : (maskedWeights (x, w)).sum = matchingWeight M := by
          dsimp only [maskedWeights]; rw [list_sum_range_eq_finset]
          have hcongr : ∑ i ∈ Finset.range x.edges.length,
              (if w.getD i false = true then (x.edges.getD i ⟨0, 0, 0⟩).weight else 0) =
              ∑ i ∈ (Finset.range x.edges.length).filter (fun i ↦ x.edges.getD i ⟨0, 0, 0⟩ ∈ M),
                (x.edges.getD i ⟨0, 0, 0⟩).weight := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun i hi ↦ by simp [w, Finset.mem_range.mp hi]
          have hbij : ((Finset.range x.edges.length).filter
              (fun i ↦ x.edges.getD i ⟨0, 0, 0⟩ ∈ M)).image (fun i ↦ x.edges.getD i ⟨0, 0, 0⟩) =
              M := by
            ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h, fun he ↦ by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hMsub e he)
              exact ⟨i, ⟨hi, by rw [List.getD_eq_getElem _ _ hi]; exact he⟩,
                List.getD_eq_getElem _ _ hi⟩⟩
          rw [hcongr]; conv_rhs => rw [matchingWeight, ← hbij]
          exact (Finset.sum_image fun i hi j hj heq ↦ nodup_getD_inj hE_nodup _
            (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
            (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq).symm
        rwa [hsum_eq]
  · rintro ⟨w, _, hV⟩
    classical
    simp only [check, Bool.and_eq_true, mwmWellFormedBool_iff, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hV
    obtain ⟨⟨hwf, hdisj⟩, hwt⟩ := hV
    have hE_nodup : x.edges.Nodup := List.Nodup.of_map _ hwf.2
    let sel := (Finset.range x.edges.length).filter fun i ↦ w.getD i false = true
    let M : Finset WeightedEdge := sel.image fun i ↦ x.edges.getD i ⟨0, 0, 0⟩
    refine ⟨hwf, M, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he₂
      rcases hdisj i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) with ((h | h) | h) | hd
      · exact (hne (h ▸ rfl)).elim
      · exact Bool.noConfusion (h.symm.trans (Finset.mem_filter.mp hi).2)
      · exact Bool.noConfusion (h.symm.trans (Finset.mem_filter.mp hj).2)
      · exact ⟨hd.1.1.1, hd.1.1.2, hd.1.2, hd.2⟩
    · have hsum_eq : (maskedWeights (x, w)).sum = matchingWeight M := by
        dsimp only [maskedWeights]
        rw [list_sum_range_eq_finset, ← Finset.sum_filter, matchingWeight]
        exact (Finset.sum_image fun i hi j hj heq ↦ nodup_getD_inj hE_nodup _
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq).symm
      rwa [← hsum_eq]

/-! ### Capacitated simple b-matching and Tutte's reduction -/

/-- An instance of **Maximum Weight Simple b-Matching**: vertices `0, …, numVertices - 1`,
capacities `cap[v]` (for `v < numVertices`), simple weighted edges, and a weight threshold. -/
@[ext] structure SimpleBMatchingInstance where
  /-- Number of vertices (encoded in unary). -/
  numVertices : ℕ
  /-- Vertex degree capacities `cap[v]` for `v < numVertices`. -/
  cap : List ℕ
  /-- List of weighted undirected edges. -/
  edges : List WeightedEdge
  /-- Target total matching weight. -/
  threshold : ℚ
  deriving DecidableEq, Repr
/-- Exposed list encoding of unary natural numbers. -/
@[expose] def encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- Exposed encoding of `SimpleBMatchingInstance`. -/
@[expose] def encSimpleBMatching : SimpleBMatchingInstance ↪ List Bool where
  toFun x := encPair encUnary (encPair encUnaryList (encPair encWeightedEdgeList encRat))
    (x.numVertices, x.cap, x.edges, x.threshold)
  inj' a b h := by
    have hr := (encPair encUnary (encPair encUnaryList
      (encPair encWeightedEdgeList encRat))).injective h
    simp only [Prod.mk.injEq] at hr
    exact SimpleBMatchingInstance.ext hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
/-- A `SimpleBMatchingInstance` is well-formed when the underlying weighted graph is well-formed
and `cap` has length `numVertices` with every capacity at most `numVertices`. -/
@[expose] def SimpleBMatchingInstance.IsWellFormed (x : SimpleBMatchingInstance) : Prop :=
  (⟨x.numVertices, x.edges, x.threshold⟩ : MaxWeightMatchingInstance).IsWellFormed ∧
    x.cap.length = x.numVertices ∧ ∀ v < x.numVertices, x.cap.getD v 0 ≤ x.numVertices

/-- `M` is a simple `b`-matching in `x` if `M ⊆ x.edges` and every vertex `v < x.numVertices` is
incident to at most `cap[v]` edges of `M`. -/
@[expose] def SimpleBMatchingInstance.IsSimpleBMatching (x : SimpleBMatchingInstance)
    (M : Finset WeightedEdge) : Prop :=
  (∀ e ∈ M, e ∈ x.edges) ∧
    ∀ v < x.numVertices, (M.filter fun e ↦ e.u = v ∨ e.v = v).card ≤ x.cap.getD v 0

/-- The **Maximum Weight Simple b-Matching** decision problem. -/
@[expose] def MaxWeightSimpleBMatching : Set SimpleBMatchingInstance :=
  {x | x.IsWellFormed ∧
    ∃ M : Finset WeightedEdge, x.IsSimpleBMatching M ∧ x.threshold ≤ matchingWeight M}

private def sbWellFormedBool (x : SimpleBMatchingInstance) : Bool :=
  mwmWellFormedBool ⟨x.numVertices, x.edges, x.threshold⟩ &&
    (x.cap.length == x.numVertices) && x.cap.all (fun c ↦ decide (c ≤ x.numVertices))

private theorem sbWellFormedBool_iff (x : SimpleBMatchingInstance) :
    sbWellFormedBool x = true ↔ x.IsWellFormed := by
  simp only [sbWellFormedBool, SimpleBMatchingInstance.IsWellFormed, Bool.and_eq_true,
    mwmWellFormedBool_iff, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨hm, hlen⟩, hall⟩ ↦ ⟨hm, hlen, fun v hv ↦
      hall _ (by simp [List.getD_eq_getElem?_getD, hlen, hv])⟩,
    fun ⟨hm, hlen, hall⟩ ↦ ⟨⟨hm, hlen⟩, fun c hc ↦ by
      obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hc
      simpa [List.getD_eq_getElem?_getD, hv] using hall v (hlen ▸ hv)⟩⟩

private def mwmNoInstance : MaxWeightMatchingInstance := ⟨0, [], 1⟩

private theorem mwmNoInstance_notMem : mwmNoInstance ∉ MaxWeightMatching := by
  rintro ⟨-, M, ⟨hM, _⟩, hwt⟩
  have hE : M = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
    simpa [mwmNoInstance] using hM e he
  rw [hE, matchingWeight_empty] at hwt; simp [mwmNoInstance] at hwt; norm_num at hwt

/-- Tutte's gadget reducing a `SimpleBMatchingInstance` to a `MaxWeightMatchingInstance`:
each original vertex `v` gets `cap[v] ≤ n` port copies `v * n + i`, and each edge `e_idx`
gets two gadget vertices `a_e = n * n + 2 * idx`, `b_e = n * n + 2 * idx + 1` connected by
an edge of weight `e.weight` plus edges of weight `e.weight` from `a_e` to all copies of `e.u`
and from `b_e` to all copies of `e.v`. -/
def tutteReduce (x : SimpleBMatchingInstance) : MaxWeightMatchingInstance :=
  if sbWellFormedBool x then
    let n := x.numVertices; let base := n * n
    let gadgetEdges := (List.range x.edges.length).flatMap fun idx ↦
      let e := x.edges.getD idx ⟨0, 0, 0⟩
      let ae := base + 2 * idx; let be := base + 2 * idx + 1
      ⟨ae, be, e.weight⟩ ::
        (((List.range (x.cap.getD e.u 0)).map fun i ↦ ⟨e.u * n + i, ae, e.weight⟩) ++
         ((List.range (x.cap.getD e.v 0)).map fun j ↦ ⟨e.v * n + j, be, e.weight⟩))
    ⟨base + 2 * x.edges.length, gadgetEdges, (x.edges.map WeightedEdge.weight).sum + x.threshold⟩
  else mwmNoInstance

theorem tutteReduce_mem_iff (x : SimpleBMatchingInstance) :
    tutteReduce x ∈ MaxWeightMatching ↔ x ∈ MaxWeightSimpleBMatching := by
  classical
  by_cases hwfB : sbWellFormedBool x = true
  · have hwf : x.IsWellFormed := (sbWellFormedBool_iff x).mp hwfB
    set n := x.numVertices; set base := n * n
    let gadgetOf (idx : ℕ) : List WeightedEdge :=
      let e := x.edges.getD idx ⟨0, 0, 0⟩
      let ae := base + 2 * idx; let be := base + 2 * idx + 1
      ⟨ae, be, e.weight⟩ ::
        (((List.range (x.cap.getD e.u 0)).map fun i ↦ ⟨e.u * n + i, ae, e.weight⟩) ++
         ((List.range (x.cap.getD e.v 0)).map fun j ↦ ⟨e.v * n + j, be, e.weight⟩))
    have hred : tutteReduce x = ⟨base + 2 * x.edges.length,
        (List.range x.edges.length).flatMap gadgetOf,
        (x.edges.map WeightedEdge.weight).sum + x.threshold⟩ := by
      simp [tutteReduce, hwfB, n, base, gadgetOf]
    have hE_nodup : x.edges.Nodup := List.Nodup.of_map _ hwf.1.2
    have hport_lt : ∀ v < n, ∀ r < x.cap.getD v 0, v * n + r < base := fun v hv r hr ↦ by
      have hcv := hwf.2.2 v hv; have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hv)
      dsimp only [base]; nlinarith
    have htotal : (x.edges.map WeightedEdge.weight).sum =
        ∑ idx ∈ Finset.range x.edges.length, (x.edges.getD idx ⟨0, 0, 0⟩).weight := by
      have hmg : (List.range x.edges.length).map (fun idx ↦ x.edges.getD idx ⟨0, 0, 0⟩) = x.edges :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          have hi' : i < x.edges.length := by simpa using hi
          simp [List.getElem?_eq_getElem hi']
      conv_lhs => rw [← hmg, List.map_map]
      exact list_sum_range_eq_finset _ _
    have hmax_of : ∀ {idx : ℕ} {ge : WeightedEdge}, idx < x.edges.length → ge ∈ gadgetOf idx →
        (max ge.u ge.v = base + 2 * idx ∨ max ge.u ge.v = base + 2 * idx + 1) ∧
          ge.weight = (x.edges.getD idx ⟨0, 0, 0⟩).weight ∧
          (ge.v = base + 2 * idx ∨ ge.v = base + 2 * idx + 1) := by
      intro idx ge hidx hge
      simp only [gadgetOf, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hge
      set e := x.edges.getD idx ⟨0, 0, 0⟩
      have he_wf := hwf.1.1 e (by simp [e, List.getD_eq_getElem?_getD, hidx])
      rcases hge with rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨Or.inr (by dsimp only; omega), rfl, Or.inr rfl⟩
      · have := hport_lt e.u he_wf.1 i hi
        exact ⟨Or.inl (by dsimp only; omega), rfl, Or.inl rfl⟩
      · have := hport_lt e.v he_wf.2.1 j hj
        exact ⟨Or.inr (by dsimp only; omega), rfl, Or.inr rfl⟩
    have hred_wf : (tutteReduce x).IsWellFormed := by
      rw [hred]; refine ⟨?_, ?_⟩
      · intro ge hge
        obtain ⟨idx, hidx, hge_idx⟩ := List.mem_flatMap.mp hge
        rw [List.mem_range] at hidx
        simp only [gadgetOf, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_range] at hge_idx
        set e := x.edges.getD idx ⟨0, 0, 0⟩
        have he_wf := hwf.1.1 e (by simp [e, List.getD_eq_getElem?_getD, hidx])
        rcases hge_idx with rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, he_wf.2.2.2⟩
        · have := hport_lt e.u he_wf.1 i hi
          exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, he_wf.2.2.2⟩
        · have := hport_lt e.v he_wf.2.1 j hj
          exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, he_wf.2.2.2⟩
      · rw [List.map_flatMap, List.nodup_flatMap]
        refine ⟨fun idx hidx ↦ ?_, List.pairwise_iff_getElem.mpr fun i j hi hj hij p hp1 hp2 ↦ ?_⟩
        · rw [List.mem_range] at hidx
          simp only [gadgetOf, List.map_cons, List.map_append, List.map_map, List.nodup_cons,
            List.mem_append, List.mem_map, List.mem_range, not_or, not_exists, not_and]
          set e := x.edges.getD idx ⟨0, 0, 0⟩
          have he_wf := hwf.1.1 e (by simp [e, List.getD_eq_getElem?_getD, hidx])
          refine ⟨⟨fun i hi h ↦ ?_, fun j hj h ↦ ?_⟩, List.nodup_append.mpr ⟨?_, ?_, ?_⟩⟩
          · have := hport_lt e.u he_wf.1 i hi
            simp only [Function.comp_apply, WeightedEdge.pairKey, Prod.mk.injEq] at h; omega
          · have := hport_lt e.v he_wf.2.1 j hj
            simp only [Function.comp_apply, WeightedEdge.pairKey, Prod.mk.injEq] at h; omega
          · refine List.nodup_range.map_on fun i hi j hj h ↦ ?_
            have := hport_lt e.u he_wf.1 i (List.mem_range.mp hi)
            have := hport_lt e.u he_wf.1 j (List.mem_range.mp hj)
            simp only [Function.comp_apply, WeightedEdge.pairKey, Prod.mk.injEq] at h; omega
          · refine List.nodup_range.map_on fun i hi j hj h ↦ ?_
            have := hport_lt e.v he_wf.2.1 i (List.mem_range.mp hi)
            have := hport_lt e.v he_wf.2.1 j (List.mem_range.mp hj)
            simp only [Function.comp_apply, WeightedEdge.pairKey, Prod.mk.injEq] at h; omega
          · intro p hp q hq heq; subst heq
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; obtain ⟨j, hj, h2⟩ := List.mem_map.mp hq
            have := hport_lt e.u he_wf.1 i (List.mem_range.mp hi)
            have := hport_lt e.v he_wf.2.1 j (List.mem_range.mp hj)
            simp only [Function.comp_apply, WeightedEdge.pairKey, Prod.mk.injEq] at h2; omega
        · simp only [List.getElem_range] at hp1 hp2
          obtain ⟨ge1, hge1, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨ge2, hge2, hpk⟩ := List.mem_map.mp hp2
          have h1 := (hmax_of (by simpa using hi) hge1).1
          have h2 := (hmax_of (by simpa using hj) hge2).1
          have hmax_eq : max ge2.u ge2.v = max ge1.u ge1.v := congrArg Prod.snd hpk
          omega
    constructor
    · rintro ⟨_, M, ⟨hMsub, hMdisj⟩, hwt⟩
      rw [hred] at hMsub hwt
      let Midx (idx : ℕ) : Finset WeightedEdge :=
        M.filter fun ge ↦ decide (max ge.u ge.v = base + 2 * idx ∨
          max ge.u ge.v = base + 2 * idx + 1)
      let selIdx := (Finset.range x.edges.length).filter fun idx ↦ (Midx idx).card = 2
      let M0 : Finset WeightedEdge := selIdx.image fun idx ↦ x.edges.getD idx ⟨0, 0, 0⟩
      have hge_idx : ∀ ge ∈ M, ∃ idx < x.edges.length, ge ∈ gadgetOf idx := fun ge hge ↦ by
        obtain ⟨idx, hidx, hmem⟩ := List.mem_flatMap.mp (hMsub ge hge)
        exact ⟨idx, List.mem_range.mp hidx, hmem⟩
      have hMidx_mem : ∀ {idx} {ge}, ge ∈ Midx idx → ge ∈ M ∧ ge ∈ gadgetOf idx := by
        intro idx ge hge
        have hgeM := (Finset.mem_filter.mp hge).1
        have hmax := decide_eq_true_eq.mp (Finset.mem_filter.mp hge).2
        obtain ⟨idx', hidx', hmem⟩ := hge_idx ge hgeM
        have hmax' := (hmax_of hidx' hmem).1
        have heq : idx' = idx := by omega
        exact ⟨hgeM, heq ▸ hmem⟩
      have hM_part : M = (Finset.range x.edges.length).biUnion Midx := by
        ext ge; simp only [Finset.mem_biUnion, Finset.mem_range, Midx, Finset.mem_filter,
          decide_eq_true_eq]
        exact ⟨fun hge ↦ by obtain ⟨idx, hidx, hm⟩ := hge_idx ge hge
                            exact ⟨idx, hidx, hge, (hmax_of hidx hm).1⟩,
          fun ⟨_, _, hge, _⟩ ↦ hge⟩
      have hM_disj_idx : Set.PairwiseDisjoint (↑(Finset.range x.edges.length)) Midx :=
        fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun ge h1 h2 ↦ by
          simp only [Midx, Finset.mem_filter, decide_eq_true_eq] at h1 h2; omega
      have hMidx_card_le2 : ∀ idx < x.edges.length, (Midx idx).card ≤ 2 ∧
          ∑ ge ∈ Midx idx, ge.weight =
            ((Midx idx).card : ℚ) * (x.edges.getD idx ⟨0, 0, 0⟩).weight := fun idx hidx ↦ by
          have hwt_each : ∀ ge ∈ Midx idx, ge.weight = (x.edges.getD idx ⟨0, 0, 0⟩).weight :=
            fun ge hge ↦ (hmax_of hidx (hMidx_mem hge).2).2.1
          have hcard : (Midx idx).card ≤ 2 := by
            let f : WeightedEdge → Fin 2 := fun ge ↦ if ge.v = base + 2 * idx then 0 else 1
            have hinj : Set.InjOn f ↑(Midx idx) := fun g1 hg1 g2 hg2 hfeq ↦ by
              by_contra hne
              have hd := hMdisj g1 (hMidx_mem hg1).1 g2 (hMidx_mem hg2).1 hne
              rcases (hmax_of hidx (hMidx_mem hg1).2).2.2 with h1 | h1 <;>
                rcases (hmax_of hidx (hMidx_mem hg2).2).2.2 with h2 | h2
              · exact hd.2.2.2 (h1.trans h2.symm)
              · simp [f, h1, h2] at hfeq
              · simp [f, h1, h2] at hfeq
              · exact hd.2.2.2 (h1.trans h2.symm)
            calc (Midx idx).card = ((Midx idx).image f).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_card (Finset.subset_univ _)
              _ = 2 := by simp
          exact ⟨hcard, by rw [Finset.sum_congr rfl hwt_each, Finset.sum_const, nsmul_eq_mul]⟩
      have hcard2_ep : ∀ idx ∈ selIdx,
          (∃ i < x.cap.getD (x.edges.getD idx ⟨0, 0, 0⟩).u 0,
            ⟨(x.edges.getD idx ⟨0, 0, 0⟩).u * n + i, base + 2 * idx,
              (x.edges.getD idx ⟨0, 0, 0⟩).weight⟩ ∈ M) ∧
          (∃ j < x.cap.getD (x.edges.getD idx ⟨0, 0, 0⟩).v 0,
            ⟨(x.edges.getD idx ⟨0, 0, 0⟩).v * n + j, base + 2 * idx + 1,
              (x.edges.getD idx ⟨0, 0, 0⟩).weight⟩ ∈ M) := by
        intro idx hidx_sel
        obtain ⟨g1, g2, hne, hpair⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hidx_sel).2
        have hg1 := hMidx_mem (hpair ▸ Finset.mem_insert_self g1 {g2})
        have hg2 := hMidx_mem (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self g2))
        have hd := hMdisj g1 hg1.1 g2 hg2.1 hne
        simp only [gadgetOf, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_range] at hg1 hg2
        rcases hg1.2 with rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;>
          rcases hg2.2 with rfl | ⟨i', hi', rfl⟩ | ⟨j', hj', rfl⟩ <;>
          first
            | exact ⟨⟨i, hi, hg1.1⟩, ⟨j', hj', hg2.1⟩⟩ | exact ⟨⟨i', hi', hg2.1⟩, ⟨j, hj, hg1.1⟩⟩
            | exact absurd rfl hne | exact absurd rfl hd.2.1 | exact absurd rfl hd.2.2.1
            | exact absurd rfl hd.2.2.2
      refine ⟨hwf, M0, ⟨?_, ?_⟩, ?_⟩
      · intro e he
        obtain ⟨idx, hidx_sel, rfl⟩ := Finset.mem_image.mp he
        simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp (Finset.mem_filter.mp hidx_sel).1]
      · intro v hv
        have hcond : ∀ e ∈ M0.filter (fun e ↦ e.u = v ∨ e.v = v),
            ∃ idx ∈ selIdx, x.edges.getD idx ⟨0, 0, 0⟩ = e ∧
              ∃ i < x.cap.getD v 0,
                (e.u = v ∧ ⟨v * n + i, base + 2 * idx, e.weight⟩ ∈ M) ∨
                (e.v = v ∧ ⟨v * n + i, base + 2 * idx + 1, e.weight⟩ ∈ M) := by
          intro e he
          obtain ⟨idx, hidx_sel, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
          obtain ⟨⟨i, hi, hMi⟩, ⟨j, hj, hMj⟩⟩ := hcard2_ep idx hidx_sel
          rcases (Finset.mem_filter.mp he).2 with huv | hvv
          · exact ⟨idx, hidx_sel, rfl, i, huv ▸ hi, Or.inl ⟨huv, huv ▸ hMi⟩⟩
          · exact ⟨idx, hidx_sel, rfl, j, hvv ▸ hj, Or.inr ⟨hvv, hvv ▸ hMj⟩⟩
        let portOf (e : WeightedEdge) : ℕ :=
          if h : ∃ idx ∈ selIdx, x.edges.getD idx ⟨0, 0, 0⟩ = e ∧
              ∃ i < x.cap.getD v 0,
                (e.u = v ∧ ⟨v * n + i, base + 2 * idx, e.weight⟩ ∈ M) ∨
                (e.v = v ∧ ⟨v * n + i, base + 2 * idx + 1, e.weight⟩ ∈ M)
          then h.choose_spec.2.2.choose else 0
        have hinj : Set.InjOn portOf ↑(M0.filter (fun e ↦ e.u = v ∨ e.v = v)) := by
          intro e1 he1 e2 he2 hpeq
          have hc1 := hcond e1 he1; have hc2 := hcond e2 he2
          simp only [portOf, hc1, hc2, ↓reduceDIte] at hpeq
          have hp1 := hc1.choose_spec.2.2.choose_spec.2
          have hp2 := hc2.choose_spec.2.2.choose_spec.2
          rw [hpeq] at hp1
          have hidx_eq : hc1.choose = hc2.choose := by
            by_contra hne_idx
            rcases hp1 with ⟨_, hm1⟩ | ⟨_, hm1⟩ <;> rcases hp2 with ⟨_, hm2⟩ | ⟨_, hm2⟩ <;>
              exact (hMdisj _ hm1 _ hm2 (fun h ↦ by
                simp only [WeightedEdge.mk.injEq] at h; omega)).1 rfl
          rw [← hc1.choose_spec.2.1, ← hc2.choose_spec.2.1, hidx_eq]
        calc (M0.filter (fun e ↦ e.u = v ∨ e.v = v)).card
            = ((M0.filter (fun e ↦ e.u = v ∨ e.v = v)).image portOf).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (x.cap.getD v 0)).card := Finset.card_le_card fun p hp ↦ by
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
              have hc := hcond e he
              simp only [portOf, hc, ↓reduceDIte, Finset.mem_range]
              exact hc.choose_spec.2.2.choose_spec.1
          _ = x.cap.getD v 0 := Finset.card_range _
      · have hM_sum : matchingWeight M =
            ∑ idx ∈ Finset.range x.edges.length, ∑ ge ∈ Midx idx, ge.weight := by
          rw [matchingWeight, hM_part, Finset.sum_biUnion hM_disj_idx]
        have hM0_sum : matchingWeight M0 =
            ∑ idx ∈ selIdx, (x.edges.getD idx ⟨0, 0, 0⟩).weight := by
          rw [matchingWeight, Finset.sum_image]
          intro i hi j hj heq
          exact nodup_getD_inj hE_nodup _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
            (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq
        have hbound_sum :
            ∑ idx ∈ Finset.range x.edges.length, ∑ ge ∈ Midx idx, ge.weight ≤
              (∑ idx ∈ Finset.range x.edges.length, (x.edges.getD idx ⟨0, 0, 0⟩).weight) +
                ∑ idx ∈ selIdx, (x.edges.getD idx ⟨0, 0, 0⟩).weight := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range x.edges.length)
            (fun idx ↦ (Midx idx).card = 2)]
          have h1 : ∑ idx ∈ selIdx, ∑ ge ∈ Midx idx, ge.weight =
              ∑ idx ∈ selIdx, ((x.edges.getD idx ⟨0, 0, 0⟩).weight +
                (x.edges.getD idx ⟨0, 0, 0⟩).weight) :=
            Finset.sum_congr rfl fun idx hidx ↦ by
              rw [(hMidx_card_le2 idx (Finset.mem_range.mp (Finset.mem_filter.mp hidx).1)).2,
                (Finset.mem_filter.mp hidx).2]; ring
          have h2 : ∑ idx ∈ (Finset.range x.edges.length).filter (fun idx ↦ ¬(Midx idx).card = 2),
                ∑ ge ∈ Midx idx, ge.weight ≤
              ∑ idx ∈ (Finset.range x.edges.length).filter (fun idx ↦ ¬(Midx idx).card = 2),
                (x.edges.getD idx ⟨0, 0, 0⟩).weight :=
            Finset.sum_le_sum fun idx hidx ↦ by
              have hl := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
              have hne2 := (Finset.mem_filter.mp hidx).2
              have hle1 : ((Midx idx).card : ℚ) ≤ 1 := by
                have : (Midx idx).card ≤ 1 := by have := (hMidx_card_le2 idx hl).1; omega
                exact_mod_cast this
              have hw0 := (hwf.1.1 (x.edges.getD idx ⟨0, 0, 0⟩)
                (by simp [List.getD_eq_getElem?_getD, hl])).2.2.2
              rw [(hMidx_card_le2 idx hl).2]; nlinarith
          have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range x.edges.length)
            (fun idx ↦ (Midx idx).card = 2) fun idx ↦ (x.edges.getD idx ⟨0, 0, 0⟩).weight).symm
          change ∑ idx ∈ selIdx, _ + _ ≤ _; rw [h1, Finset.sum_add_distrib]; linarith
        rw [hM_sum, htotal] at hwt; linarith
    · rintro ⟨_, M0, ⟨hM0sub, hM0cap⟩, hM0wt⟩
      let rankAt (v : ℕ) (e : WeightedEdge) : ℕ :=
        (x.edges.filter fun e' ↦ decide (e' ∈ M0 ∧ (e'.u = v ∨ e'.v = v))).idxOf e
      have hrank_lt : ∀ v < n, ∀ e ∈ M0, e.u = v ∨ e.v = v → rankAt v e < x.cap.getD v 0 := by
        intro v hv e he hinc
        have hlt_len : rankAt v e <
            (x.edges.filter fun e' ↦ decide (e' ∈ M0 ∧ (e'.u = v ∨ e'.v = v))).length :=
          List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨hM0sub e he, decide_eq_true ⟨he, hinc⟩⟩)
        have hlen_eq : (x.edges.filter fun e' ↦ decide (e' ∈ M0 ∧ (e'.u = v ∨ e'.v = v))).length =
            (M0.filter fun e' ↦ e'.u = v ∨ e'.v = v).card := by
          rw [← List.toFinset_card_of_nodup (hE_nodup.filter _)]
          congr 1; ext e'
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
          exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hM0sub e' h1, h1, h2⟩⟩
        rw [hlen_eq] at hlt_len; exact lt_of_lt_of_le hlt_len (hM0cap v hv)
      have hrank_inj : ∀ v, ∀ e1 ∈ M0, ∀ e2 ∈ M0, (e1.u = v ∨ e1.v = v) → (e2.u = v ∨ e2.v = v) →
          rankAt v e1 = rankAt v e2 → e1 = e2 := fun v e1 he1 _ _ hi1 _ heq ↦
        (List.idxOf_inj (List.mem_filter.mpr ⟨hM0sub e1 he1, decide_eq_true ⟨he1, hi1⟩⟩)).mp heq
      let edgeSet (idx : ℕ) : Finset WeightedEdge :=
        let e := x.edges.getD idx ⟨0, 0, 0⟩
        if e ∈ M0 then
          {⟨e.u * n + rankAt e.u e, base + 2 * idx, e.weight⟩,
           ⟨e.v * n + rankAt e.v e, base + 2 * idx + 1, e.weight⟩}
        else {⟨base + 2 * idx, base + 2 * idx + 1, e.weight⟩}
      let M := (Finset.range x.edges.length).biUnion edgeSet
      have hM_sub : ∀ ge ∈ M, ge ∈ (tutteReduce x).edges := by
        intro ge hge; rw [hred]
        obtain ⟨idx, hidx, hge_e⟩ := Finset.mem_biUnion.mp hge
        rw [Finset.mem_range] at hidx
        refine List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩
        set e := x.edges.getD idx ⟨0, 0, 0⟩ with he_def
        have he_wf := hwf.1.1 e (by simp [e, List.getD_eq_getElem?_getD, hidx])
        dsimp only [edgeSet] at hge_e; rw [← he_def] at hge_e
        by_cases heM0 : e ∈ M0
        · simp only [heM0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hge_e
          rcases hge_e with rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
              ⟨rankAt e.u e, List.mem_range.mpr (hrank_lt e.u he_wf.1 e heM0 (Or.inl rfl)), rfl⟩))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
              ⟨rankAt e.v e, List.mem_range.mpr (hrank_lt e.v he_wf.2.1 e heM0 (Or.inr rfl)), rfl⟩))
        · simp only [heM0, ↓reduceIte, Finset.mem_singleton] at hge_e; subst hge_e
          exact List.mem_cons_self
      have hM_disj : ∀ g1 ∈ M, ∀ g2 ∈ M, g1 ≠ g2 → g1.Disjoint g2 := by
        intro g1 hg1 g2 hg2 hne
        obtain ⟨i1, hi1, hg1_e⟩ := Finset.mem_biUnion.mp hg1
        obtain ⟨i2, hi2, hg2_e⟩ := Finset.mem_biUnion.mp hg2
        rw [Finset.mem_range] at hi1 hi2
        set e1 := x.edges.getD i1 ⟨0, 0, 0⟩ with he1_def
        set e2 := x.edges.getD i2 ⟨0, 0, 0⟩ with he2_def
        have he1_wf := hwf.1.1 e1 (by simp [e1, List.getD_eq_getElem?_getD, hi1])
        have he2_wf := hwf.1.1 e2 (by simp [e2, List.getD_eq_getElem?_getD, hi2])
        have hport_eq : ∀ {v1 v2 r1 r2 : ℕ}, r1 < n → r2 < n →
            v1 * n + r1 = v2 * n + r2 → v1 = v2 ∧ r1 = r2 := by
          intro v1 v2 r1 r2 hr1 hr2 h
          have hn0 : 0 < n := by omega
          have hq : (v1 * n + r1) / n = (v2 * n + r2) / n := congrArg (· / n) h
          have hm : (v1 * n + r1) % n = (v2 * n + r2) % n := congrArg (· % n) h
          rw [Nat.mul_comm v1 n, Nat.mul_comm v2 n, Nat.mul_add_div hn0, Nat.mul_add_div hn0,
            Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2] at hq
          rw [Nat.mul_comm v1 n, Nat.mul_comm v2 n, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hm
          exact ⟨by omega, hm⟩
        have hport_ne : ∀ {v1 v2 : ℕ} {e1' e2' : WeightedEdge} (hv1 : v1 < n) (hv2 : v2 < n)
            (h1m : e1' ∈ M0) (h2m : e2' ∈ M0) (hi1' : e1'.u = v1 ∨ e1'.v = v1)
            (hi2' : e2'.u = v2 ∨ e2'.v = v2) (hne' : e1' ≠ e2' ∨ v1 ≠ v2),
            v1 * n + rankAt v1 e1' ≠ v2 * n + rankAt v2 e2' := by
          intro v1 v2 e1' e2' hv1 hv2 h1m h2m hi1' hi2' hne' h
          obtain ⟨hv, hr⟩ := hport_eq
            ((hrank_lt v1 hv1 e1' h1m hi1').trans_le (hwf.2.2 v1 hv1))
            ((hrank_lt v2 hv2 e2' h2m hi2').trans_le (hwf.2.2 v2 hv2)) h
          rcases hne' with hene | hvne
          · exact hene (hrank_inj v1 e1' h1m e2' h2m hi1' (hv ▸ hi2') (hv ▸ hr))
          · exact hvne hv
        dsimp only [edgeSet] at hg1_e hg2_e; rw [← he1_def] at hg1_e; rw [← he2_def] at hg2_e
        by_cases heq_i : i1 = i2
        · subst heq_i
          have he21 : e2 = e1 := rfl
          rw [he21] at hg2_e
          by_cases heM0 : e1 ∈ M0
          · simp only [heM0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hg1_e hg2_e
            have := hport_lt e1.u he1_wf.1 _ (hrank_lt e1.u he1_wf.1 e1 heM0 (Or.inl rfl))
            have := hport_lt e1.v he1_wf.2.1 _ (hrank_lt e1.v he1_wf.2.1 e1 heM0 (Or.inr rfl))
            rcases hg1_e with rfl | rfl <;> rcases hg2_e with rfl | rfl
            · exact absurd rfl hne
            · exact ⟨hport_ne he1_wf.1 he1_wf.2.1 heM0 heM0 (Or.inl rfl) (Or.inr rfl)
                (Or.inr he1_wf.2.2.1), by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
            · exact ⟨hport_ne he1_wf.2.1 he1_wf.1 heM0 heM0 (Or.inr rfl) (Or.inl rfl)
                (Or.inr he1_wf.2.2.1.symm), by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
            · exact absurd rfl hne
          · simp only [heM0, ↓reduceIte, Finset.mem_singleton] at hg1_e hg2_e
            exact absurd (hg1_e.trans hg2_e.symm) hne
        · have he12_ne : e1 ≠ e2 := fun h ↦ heq_i (nodup_getD_inj hE_nodup _ hi1 hi2 h)
          by_cases hm1 : e1 ∈ M0 <;> by_cases hm2 : e2 ∈ M0
          · simp only [hm1, hm2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hg1_e hg2_e
            have := hport_lt e1.u he1_wf.1 _ (hrank_lt e1.u he1_wf.1 e1 hm1 (Or.inl rfl))
            have := hport_lt e1.v he1_wf.2.1 _ (hrank_lt e1.v he1_wf.2.1 e1 hm1 (Or.inr rfl))
            have := hport_lt e2.u he2_wf.1 _ (hrank_lt e2.u he2_wf.1 e2 hm2 (Or.inl rfl))
            have := hport_lt e2.v he2_wf.2.1 _ (hrank_lt e2.v he2_wf.2.1 e2 hm2 (Or.inr rfl))
            rcases hg1_e with rfl | rfl <;> rcases hg2_e with rfl | rfl <;>
              exact ⟨hport_ne (by first | exact he1_wf.1 | exact he1_wf.2.1)
                (by first | exact he2_wf.1 | exact he2_wf.2.1) hm1 hm2
                (by first | exact Or.inl rfl | exact Or.inr rfl)
                (by first | exact Or.inl rfl | exact Or.inr rfl) (Or.inl he12_ne),
                by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
          · simp only [hm1, hm2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hg1_e hg2_e
            have := hport_lt e1.u he1_wf.1 _ (hrank_lt e1.u he1_wf.1 e1 hm1 (Or.inl rfl))
            have := hport_lt e1.v he1_wf.2.1 _ (hrank_lt e1.v he1_wf.2.1 e1 hm1 (Or.inr rfl))
            rcases hg1_e with rfl | rfl <;>
              (subst hg2_e; refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp; omega))
          · simp only [hm1, hm2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hg1_e hg2_e
            have := hport_lt e2.u he2_wf.1 _ (hrank_lt e2.u he2_wf.1 e2 hm2 (Or.inl rfl))
            have := hport_lt e2.v he2_wf.2.1 _ (hrank_lt e2.v he2_wf.2.1 e2 hm2 (Or.inr rfl))
            rcases hg2_e with rfl | rfl <;>
              (subst hg1_e; refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp; omega))
          · simp only [hm1, hm2, ↓reduceIte, Finset.mem_singleton] at hg1_e hg2_e
            subst hg1_e; subst hg2_e; refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp; omega)
      have hM_wt : matchingWeight M =
          (x.edges.map WeightedEdge.weight).sum + matchingWeight M0 := by
        have hdisj_e : Set.PairwiseDisjoint (↑(Finset.range x.edges.length)) edgeSet :=
          fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun ge h1 h2 ↦ by
            dsimp only [edgeSet] at h1 h2
            split_ifs at h1 h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            · rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (simp at h; omega)
            · rcases h1 with rfl | rfl <;> (simp at h2; omega)
            · rcases h2 with rfl | rfl <;> (simp at h1; omega)
            · rw [h1] at h2; simp at h2; omega
        rw [matchingWeight, Finset.sum_biUnion hdisj_e, htotal]
        have hper : ∀ idx ∈ Finset.range x.edges.length, ∑ ge ∈ edgeSet idx, ge.weight =
            (x.edges.getD idx ⟨0, 0, 0⟩).weight +
              if x.edges.getD idx ⟨0, 0, 0⟩ ∈ M0 then (x.edges.getD idx ⟨0, 0, 0⟩).weight else 0 :=
          fun idx _ ↦ by
            dsimp only [edgeSet]; by_cases hm : x.edges.getD idx ⟨0, 0, 0⟩ ∈ M0
            · simp only [hm, ↓reduceIte]
              rw [Finset.sum_pair (fun h ↦ by simp only [WeightedEdge.mk.injEq] at h; omega)]
            · simp only [hm, ↓reduceIte, Finset.sum_singleton, add_zero]
        rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib, ← Finset.sum_filter]
        congr 1
        have hbij : ((Finset.range x.edges.length).filter
            (fun idx ↦ x.edges.getD idx ⟨0, 0, 0⟩ ∈ M0)).image
            (fun idx ↦ x.edges.getD idx ⟨0, 0, 0⟩) = M0 := by
          ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h, fun he ↦ by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hM0sub e he)
            exact ⟨idx, ⟨hidx, by rw [List.getD_eq_getElem _ _ hidx]; exact he⟩,
              List.getD_eq_getElem _ _ hidx⟩⟩
        conv_rhs => rw [matchingWeight, ← hbij]
        exact (Finset.sum_image fun i hi j hj heq ↦ nodup_getD_inj hE_nodup _
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq).symm
      refine ⟨hred_wf, M, ⟨hM_sub, hM_disj⟩, ?_⟩
      rw [hred, hM_wt]; dsimp only; linarith
  · have hwf : ¬ x.IsWellFormed := by rwa [← sbWellFormedBool_iff]
    simp only [tutteReduce, hwfB]
    exact ⟨fun h ↦ absurd h mwmNoInstance_notMem, fun h ↦ absurd h.1 hwf⟩

private abbrev SBMRaw : Type := ℕ × List ℕ × List ℕ × List ℕ
private abbrev encUnaryListFramed : List ℕ → List Bool :=
  fun cs ↦ encodeFramedBoolLists (cs.map fun c ↦ encUnary c)
private abbrev encSBMProd : SBMRaw → List (Unit ⊕ Bool ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList encUnaryListFramed
    (encodeProdList encodeBinaryNatList encodeBinaryNatList))
private abbrev encSBMEmb : SBMRaw ↪ List Bool :=
  encPair encUnary (encPair encUnaryList
    (encPair ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩
      ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩))
private lemma hasCslib_sbmRaw : HasCslibEncoding encSBMProd encSBMEmb := by
  let _ : HasCslibEncoding encUnaryListFramed encUnaryList :=
    HasCslibEncoding.of_framedList fun cs ↦ by
      simp [encUnaryListFramed, encodeFramedBoolLists_def, List.flatMap_map]
  let _ : HasCslibEncoding encodeBinaryNatList
      ⟨encodeBinaryNatList, encodeBinaryNatList_injective⟩ := HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance
private def toSBMRaw (x : SimpleBMatchingInstance) : SBMRaw :=
  (x.numVertices, x.cap, x.edges.flatMap edgeToNats, ratToNats x.threshold)
private lemma encSimpleBMatching_eq_raw (x : SimpleBMatchingInstance) :
    encSimpleBMatching x = encSBMEmb (toSBMRaw x) := by
  simp only [encSimpleBMatching, encSBMEmb, toSBMRaw, Function.Embedding.coeFn_mk, encPair_apply]
  rfl

private lemma capGetD_eq_framedLen (cs : List ℕ) (v : ℕ) :
    cs.getD v 0 =
      if v < cs.length then
        ((cs.map fun c ↦ encUnary c).getD (clampBinToUnary cs.length v) []).length
      else 0 := by
  by_cases hv : v < cs.length
  · simp only [hv, ↓reduceIte, clampBinToUnary_eq_min, Nat.min_eq_left hv.le]
    rw [List.getD_eq_getElem _ _ hv, List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map,
      encUnary_apply, List.length_replicate]
  · simp only [hv, ↓reduceIte]; exact List.getD_eq_default cs 0 (Nat.le_of_not_lt hv)

private theorem computableInPolyTime_mk4 {α αΓ : Type} {ea : α → List αΓ}
    {f1 f2 f3 f4 : α → ℕ}
    (h1 : ComputableInPolyTime ea encodeBinaryNat f1)
    (h2 : ComputableInPolyTime ea encodeBinaryNat f2)
    (h3 : ComputableInPolyTime ea encodeBinaryNat f3)
    (h4 : ComputableInPolyTime ea encodeBinaryNat f4) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ [f1 x, f2 x, f3 x, f4 x]) :=
  (h1.prodMk ((h2.prodMk ((h3.prodMk (h4.comp computableInPolyTime_singleton_binNatList)).comp
    computableInPolyTime_cons_binNatList)).comp computableInPolyTime_cons_binNatList)).comp
    computableInPolyTime_cons_binNatList

/-- Tutte's reduction `tutteReduce` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_tutteReduce :
    ComputableInPolyTime encSimpleBMatching encMaxWeightMatching tutteReduce := by
  have hraw : ComputableInPolyTime encSimpleBMatching encSBMProd toSBMRaw :=
    computableInPolyTime_reencode_along hasCslib_sbmRaw.of_cslib toSBMRaw
      encSimpleBMatching_eq_raw (fun _ ↦ rfl)
  have hn : ComputableInPolyTime encSimpleBMatching unaryUnit (fun x ↦ x.numVertices) :=
    hraw.comp pfst
  have hcapF : ComputableInPolyTime encSimpleBMatching encodeFramedBoolLists
      (fun x ↦ x.cap.map fun c ↦ encUnary c) :=
    ((hraw.comp psnd).comp pfst).comp
      (computableInPolyTime_reencode_along (computableInPolyTime_id encodeFramedBoolLists)
        (fun cs : List ℕ ↦ cs.map fun c ↦ encUnary c) (fun _ ↦ rfl) (fun _ ↦ rfl))
  have hcapLen : ComputableInPolyTime encSimpleBMatching unaryUnit (fun x ↦ x.cap.length) :=
    (hcapF.comp computableInPolyTime_framedBoolLists_length).of_eq fun x ↦ by simp
  have hE : ComputableInPolyTime encSimpleBMatching encodeBinaryNatList
      (fun x ↦ x.edges.flatMap edgeToNats) := (((hraw.comp psnd).comp psnd).comp pfst)
  have hm : ComputableInPolyTime encSimpleBMatching unaryUnit (fun x ↦ x.edges.length) :=
    (pdiv (hE.comp computableInPolyTime_length_binNatList) (pconst 4)).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [length_flatMap_const (f := edgeToNats) (m := 4) (fun _ ↦ rfl)]; omega
  have hthrN : ComputableInPolyTime encSimpleBMatching encodeBinaryNatList
      (fun x ↦ ratToNats x.threshold) := (((hraw.comp psnd).comp psnd).comp psnd)
  have hthr : ComputableInPolyTime encSimpleBMatching encRat (fun x ↦ x.threshold) :=
    computableInPolyTime_of_raw (hthrN.comp computableInPolyTime_encodeBinaryNatList_raw)
      fun _ ↦ rfl
  have hwf : ComputableInPolyTime encSimpleBMatching encodeBool sbWellFormedBool := by
    have hmwm : ComputableInPolyTime encSimpleBMatching encMaxWeightMatching
        (fun x ↦ ⟨x.numVertices, x.edges, x.threshold⟩) :=
      computableInPolyTime_of_raw
        ((((hn.prodMk (hE.prodMk hthrN)).comp hasCslib_mwmRaw.to_cslib)).comp
          (computableInPolyTime_encode_raw encMWMEmb))
        fun x ↦ (encMaxWeightMatching_eq_raw ⟨x.numVertices, x.edges, x.threshold⟩).symm
    have h3 : ComputableInPolyTime encSimpleBMatching encodeBool
        (fun x ↦ (List.range x.cap.length).all fun v ↦
          decide (((x.cap.map fun c ↦ encUnary c).getD v []).length ≤ x.numVertices)) :=
      hcapLen.forall_lt (ple (plen (((pfst.comp hcapF).prodMk psnd).comp
        computableInPolyTime_framedBoolLists_getD)) (pfst.comp hn))
    exact (((hmwm.comp computableInPolyTime_mwmWellFormedBool).and (peq hcapLen hn)).and h3).of_eq
      fun x ↦ by
        dsimp only [Function.comp_apply, sbWellFormedBool]; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        exact ⟨fun h c hc ↦ by
            obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hc
            have hspec := h v hv
            rwa [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, encUnary_apply,
              List.length_replicate] at hspec,
          fun h v hv ↦ by
            rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_map, encUnary_apply,
              List.length_replicate]
            exact h _ (List.getElem_mem hv)⟩
  let E1 := encodeProdList encSimpleBMatching unaryUnit
  have hE1 : ComputableInPolyTime E1 encodeBinaryNatList
      (fun p ↦ p.1.edges.flatMap edgeToNats) := pfst.comp hE
  have hwn := (hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 2))).comp
    computableInPolyTime_getD_binNatList
  have hwd := (hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 3))).comp
    computableInPolyTime_getD_binNatList
  have htot : ComputableInPolyTime encSimpleBMatching encRat
      (fun x ↦ (x.edges.map WeightedEdge.weight).sum + x.threshold) := by
    have hpair := (hwn.prodMk (hwd.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
    have hws : ComputableInPolyTime encSimpleBMatching encRatList
        (fun x ↦ x.edges.map WeightedEdge.weight) :=
      computableInPolyTime_of_raw
        ((computableInPolyTime_build_flatMap_binNatList hm hpair).comp
          computableInPolyTime_encodeBinaryNatList_raw) fun x ↦ congrArg encodeBinaryNatList (by
            dsimp only [Function.comp_apply]
            have hcl : x.edges = (List.finRange x.edges.length).map fun j ↦ x.edges[j.val]'j.isLt :=
              List.ext_getElem (by simp) fun _ _ _ ↦ by simp
            have hrf : List.range x.edges.length = (List.finRange x.edges.length).map Fin.val :=
              List.ext_getElem (by simp) fun _ _ _ ↦ by simp
            conv_rhs => rw [hcl, List.map_map, List.flatMap_map]
            rw [hrf, List.flatMap_map]; congr 1; funext j
            have hg := flatMap_edgeToNats_getD x.edges j.val j.isLt
            rw [hg.2.2.1, hg.2.2.2]; rfl)
    exact computableInPolyTime_rat_add (hws.comp computableInPolyTime_ratSum) hthr
  have hgadget : ComputableInPolyTime encSimpleBMatching encodeBinaryNatList
      (fun x ↦ ((List.range x.edges.length).flatMap fun idx ↦
        let e := x.edges.getD idx ⟨0, 0, 0⟩
        let ae := x.numVertices * x.numVertices + 2 * idx
        let be := x.numVertices * x.numVertices + 2 * idx + 1
        (⟨ae, be, e.weight⟩ : WeightedEdge) ::
          (((List.range (x.cap.getD e.u 0)).map fun i ↦ ⟨e.u * x.numVertices + i, ae, e.weight⟩) ++
           ((List.range (x.cap.getD e.v 0)).map fun j ↦ ⟨e.v * x.numVertices + j, be, e.weight⟩)))
        |>.flatMap edgeToNats) := by
    have hn1B : ComputableInPolyTime E1 encodeBinaryNat (fun p ↦ p.1.numVertices) :=
      (pfst.comp hn).comp computableInPolyTime_unary_to_binary
    have hidxB : ComputableInPolyTime E1 encodeBinaryNat Prod.snd :=
      psnd.comp computableInPolyTime_unary_to_binary
    have hu := (hE1.prodMk (pmul (pconst 4) psnd)).comp computableInPolyTime_getD_binNatList
    have hv := (hE1.prodMk (padd (pmul (pconst 4) psnd) (pconst 1))).comp
      computableInPolyTime_getD_binNatList
    have hae := (((hn1B.prodMk hn1B).comp computableInPolyTime_mul_nat_binary).prodMk
      (((pconst 2).prodMk hidxB).comp computableInPolyTime_mul_nat_binary)).comp
      computableInPolyTime_add_nat_binary
    have hbe := (hae.prodMk (pconst 1)).comp computableInPolyTime_add_nat_binary
    let capLookup {fv : SimpleBMatchingInstance × ℕ → ℕ}
        (hfv : ComputableInPolyTime E1 encodeBinaryNat fv) :
        ComputableInPolyTime E1 unaryUnit (fun p ↦ p.1.cap.getD (fv p) 0) :=
      (ComputableInPolyTime.ite
        ((hfv.prodMk ((pfst.comp hcapLen).comp computableInPolyTime_unary_to_binary)).comp
          computableInPolyTime_lt_nat_binary)
        (plen (((pfst.comp hcapF).prodMk
          (computableInPolyTime_clampBinToUnary (pfst.comp hcapLen) hfv)).comp
          computableInPolyTime_framedBoolLists_getD))
        (pconst 0)).of_eq fun p ↦ by
          simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
          exact (capGetD_eq_framedLen p.1.cap (fv p)).symm
    have hhead := computableInPolyTime_mk4 hae hbe hwn hwd
    let E2 := encodeProdList E1 unaryUnit
    have hi2B : ComputableInPolyTime E2 encodeBinaryNat Prod.snd :=
      (psnd : ComputableInPolyTime E2 unaryUnit Prod.snd).comp
        computableInPolyTime_unary_to_binary
    have huPort := (((((pfst.comp hu).prodMk (pfst.comp hn1B)).comp
      computableInPolyTime_mul_nat_binary).prodMk hi2B).comp computableInPolyTime_add_nat_binary)
    have hvPort := (((((pfst.comp hv).prodMk (pfst.comp hn1B)).comp
      computableInPolyTime_mul_nat_binary).prodMk hi2B).comp computableInPolyTime_add_nat_binary)
    have hlistU := computableInPolyTime_build_flatMap_binNatList (capLookup hu)
      (computableInPolyTime_mk4 huPort (pfst.comp hae) (pfst.comp hwn) (pfst.comp hwd))
    have hlistV := computableInPolyTime_build_flatMap_binNatList (capLookup hv)
      (computableInPolyTime_mk4 hvPort (pfst.comp hbe) (pfst.comp hwn) (pfst.comp hwd))
    have hblk := (hhead.prodMk ((hlistU.prodMk hlistV).comp
      computableInPolyTime_append_binNatList)).comp computableInPolyTime_append_binNatList
    exact (computableInPolyTime_build_flatMap_binNatList hm hblk).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]; rw [List.flatMap_assoc]
      refine List.flatMap_congr fun idx hidx ↦ ?_
      have hidx' := List.mem_range.mp hidx
      have hg := flatMap_edgeToNats_getD x.edges idx hidx'
      rw [List.getD_eq_getElem _ _ hidx', hg.1, hg.2.1, hg.2.2.1, hg.2.2.2]
      simp [List.flatMap_cons, List.flatMap_append, List.flatMap_map, edgeToNats]
  have hmain : ComputableInPolyTime encSimpleBMatching encMaxWeightMatching
      (fun x ↦ ⟨x.numVertices * x.numVertices + 2 * x.edges.length,
        (List.range x.edges.length).flatMap fun idx ↦
          let e := x.edges.getD idx ⟨0, 0, 0⟩
          let ae := x.numVertices * x.numVertices + 2 * idx
          let be := x.numVertices * x.numVertices + 2 * idx + 1
          ⟨ae, be, e.weight⟩ ::
            (((List.range (x.cap.getD e.u 0)).map fun i ↦ ⟨e.u * x.numVertices + i, ae, e.weight⟩)
              ++ ((List.range (x.cap.getD e.v 0)).map
                fun j ↦ ⟨e.v * x.numVertices + j, be, e.weight⟩)),
        (x.edges.map WeightedEdge.weight).sum + x.threshold⟩) :=
    computableInPolyTime_of_raw
      ((((padd (pmul hn hn) (pmul (pconst 2) hm)).prodMk
        (hgadget.prodMk (computableInPolyTime_ratToNats htot))).comp hasCslib_mwmRaw.to_cslib).comp
        (computableInPolyTime_encode_raw encMWMEmb))
      fun _ ↦ by
        dsimp only [Function.comp_apply, id_eq]; exact (encMaxWeightMatching_eq_raw ⟨_, _, _⟩).symm
  exact (ComputableInPolyTime.ite hwf hmain (pconst mwmNoInstance)).of_eq fun _ ↦ rfl

/-- **Tutte's reduction**: `MaxWeightSimpleBMatching` reduces in polynomial time to
`MaxWeightMatching`. -/
theorem polyTimeReducible_simpleBMatching_maxWeightMatching :
    PolyTimeManyOneReducible encSimpleBMatching encMaxWeightMatching
      MaxWeightSimpleBMatching MaxWeightMatching :=
  polyTimeManyOneReducible_iff.mpr
    ⟨tutteReduce, computableInPolyTime_tutteReduce, fun x ↦ (tutteReduce_mem_iff x).symm⟩

end PaperLib.Complexity
