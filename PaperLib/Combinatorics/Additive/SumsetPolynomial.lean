module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.PiLex
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sumset Polynomials in Commutative Monoids (Nathanson–Ruzsa Theorem)

This module formalizes the Nathanson–Ruzsa polynomiality theorem (2002) for iterated sumsets
`h • A` in an arbitrary additive commutative monoid `M`, together with algebraic invariances and
elementary evaluations:

1. **Lexicographic minimal representations and Dickson's lemma**: for any finite subset
   `A : Finset M`, `Finset.khovanskiiPoly A : ℚ[X]` is the unique rational polynomial of degree
   at most `#A - 1` agreeing with `#(h • A)` for all sufficiently large `h : ℕ`. Existence is
   proved via lexicographically minimal multiplicity vectors on `Fin k → ℕ`, Dickson's lemma
   (`Pi.wellQuasiOrderedLE`), inclusion–exclusion over shifted coordinate orthants, and
   `Polynomial.preHilbertPoly`.
2. **Elementary evaluations and algebraic invariances**: empty and singleton formulas,
   nonvanishing and strict positivity of the leading coefficient when `A.Nonempty`, invariance
   under injective additive monoid homomorphisms, translation and negation invariance in
   cancellative commutative monoids and abelian groups, and the benchmark
   `({0, 1} : Finset ℕ).khovanskiiPoly = X + 1`.

For integer-lattice Ehrhart bounds and Khovanskii's full-rank leading-coefficient volume theorem,
see `PaperLib.Combinatorics.Additive.Khovanskii`.

## Main declarations

- `Finset.weightSimplex`, `Finset.mem_weightSimplex`, `Finset.card_weightSimplex`,
  `Finset.preHilbertPoly_eval_eq_choose_add_sub`
- `Finset.exists_poly_eventually_card_nsmul`, `Finset.khovanskiiPoly`,
  `Finset.khovanskiiPoly_def`, `Finset.khovanskiiPoly_natDegree_le_pred_card`,
  `Finset.exists_eventually_card_nsmul_eq_khovanskiiPoly`,
  `Finset.eq_khovanskiiPoly_of_eventually_eval`
- `Finset.khovanskiiPoly_empty`, `Finset.khovanskiiPoly_singleton`,
  `Finset.khovanskiiPoly_ne_zero_iff`, `Finset.leadingCoeff_khovanskiiPoly_pos`,
  `Finset.khovanskiiPoly_image_of_injective`, `Finset.nsmul_vadd_finset`,
  `Finset.khovanskiiPoly_vadd`, `Finset.khovanskiiPoly_image_add_left`,
  `Finset.khovanskiiPoly_sub_const`, `Finset.khovanskiiPoly_neg`,
  `Finset.khovanskiiPoly_zero_one`

## References

* Michael J. Curran, Leo Goldmakher, *Khovanskii's theorem and effective results on sumset
  structure*, arXiv:2009.02140 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Polynomial

namespace Finset

/-! ### 1. Lexicographic minimal representations and Nathanson–Ruzsa polynomiality -/

section NathansonRuzsa

private lemma lex_add_right {k : ℕ} {v u : Fin k → ℕ} (w : Fin k → ℕ)
    (hvu : toLex v < toLex u) : toLex (v + w) < toLex (u + w) := by
  rcases hvu with ⟨j, hprefix, hj⟩
  refine ⟨j, fun i hi ↦ ?_, ?_⟩
  · simpa only [Pi.toLex_apply, Pi.add_apply] using congrArg (· + w i) (hprefix i hi)
  · simpa only [Pi.toLex_apply, Pi.add_apply] using Nat.add_lt_add_right hj (w j)

private def sumCoords {k : ℕ} (u : Fin k → ℕ) : ℕ := ∑ i, u i

private lemma sumCoords_add {k : ℕ} (u v : Fin k → ℕ) :
    sumCoords (u + v) = sumCoords u + sumCoords v := by
  simp [sumCoords, Finset.sum_add_distrib]

private def evalVec {M : Type*} [AddCommMonoid M] {k : ℕ} (e : Fin k → M) (u : Fin k → ℕ) : M :=
  ∑ i, u i • e i

private lemma evalVec_add {M : Type*} [AddCommMonoid M] {k : ℕ} (e : Fin k → M)
    (u v : Fin k → ℕ) : evalVec e (u + v) = evalVec e u + evalVec e v := by
  simp only [evalVec, Pi.add_apply, add_nsmul, Finset.sum_add_distrib]

private lemma evalVec_zero {M : Type*} [AddCommMonoid M] {k : ℕ} (e : Fin k → M) :
    evalVec e 0 = 0 := by
  simp [evalVec]

private def RedundantVec {M : Type*} [AddCommMonoid M] {k : ℕ} (e : Fin k → M)
    (u : Fin k → ℕ) : Prop :=
  ∃ v : Fin k → ℕ, sumCoords v = sumCoords u ∧ evalVec e v = evalVec e u ∧ toLex v < toLex u

private lemma mem_redundantVecs_upward {M : Type*} [AddCommMonoid M] {k : ℕ} (e : Fin k → M)
    {u u' : Fin k → ℕ} (hu : RedundantVec e u) (huu' : u ≤ u') : RedundantVec e u' := by
  rcases hu with ⟨v, hsum, heval, hlex⟩
  let w : Fin k → ℕ := u' - u
  have huw : u + w = u' := by
    ext i
    exact Nat.add_sub_cancel' (huu' i)
  refine ⟨v + w, ?_, ?_, ?_⟩
  · rw [← huw, sumCoords_add, sumCoords_add, hsum]
  · rw [← huw, evalVec_add, evalVec_add, heval]
  · rw [← huw]
    exact lex_add_right w hlex

private lemma finite_minimal_redundantVecs {M : Type*} [AddCommMonoid M] {k : ℕ}
    (e : Fin k → M) :
    {m : Fin k → ℕ | Minimal (RedundantVec e) m}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain (RedundantVec e))

private lemma mem_redundantVecs_iff_exists_minimal_le {M : Type*} [AddCommMonoid M] {k : ℕ}
    (e : Fin k → M) (u : Fin k → ℕ) :
    RedundantVec e u ↔ ∃ m : Fin k → ℕ, Minimal (RedundantVec e) m ∧ m ≤ u := by
  refine ⟨fun hu ↦ ?_, fun ⟨m, hm, hmu⟩ ↦ mem_redundantVecs_upward e hm.prop hmu⟩
  obtain ⟨m, hmu, hm⟩ := exists_minimal_le_of_wellFoundedLT (RedundantVec e) u hu
  exact ⟨m, hm, hmu⟩

private lemma nsmul_eq_image_evalVec {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {A : Finset M} {k : ℕ} (e : Fin k ≃ A) (h : ℕ) (x : M) :
    x ∈ h • A ↔ ∃ u : Fin k → ℕ, sumCoords u = h ∧ evalVec (fun i ↦ (e i).val) u = x := by
  induction h generalizing x with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    constructor
    · rintro rfl
      exact ⟨0, by simp [sumCoords], evalVec_zero _⟩
    · rintro ⟨u, hu, rfl⟩
      have hu0 : u = 0 := by
        ext i
        exact Nat.le_zero.mp ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans_eq hu)
      subst hu0
      exact evalVec_zero _
  | succ h ih =>
    rw [succ_nsmul, mem_add]
    constructor
    · rintro ⟨y, hy, a, haA, rfl⟩
      obtain ⟨u, husum, rfl⟩ := (ih y).mp hy
      let j : Fin k := e.symm ⟨a, haA⟩
      let dj : Fin k → ℕ := Pi.single j 1
      refine ⟨u + dj, ?_, ?_⟩
      · rw [sumCoords_add, husum]
        simp [sumCoords, dj]
      · rw [evalVec_add]
        congr 1
        simp [evalVec, dj, j]
    · rintro ⟨u, husum, rfl⟩
      have hpos : 0 < ∑ i, u i := by
        rw [show ∑ i, u i = sumCoords u from rfl, husum]
        exact Nat.succ_pos h
      obtain ⟨j, -, hjpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      let u' : Fin k → ℕ := Function.update u j (u j - 1)
      have hu_eq : u = u' + Pi.single j 1 := by
        ext i
        by_cases hi : i = j
        · subst hi
          simp only [u', Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [u', hi]
      have hu'sum : sumCoords u' = h := by
        have := congrArg sumCoords hu_eq
        rw [sumCoords_add, husum] at this
        have hdj : sumCoords (Pi.single j (1 : ℕ)) = 1 := by simp [sumCoords]
        omega
      refine ⟨evalVec (fun i ↦ (e i).val) u', (ih _).mpr ⟨u', hu'sum, rfl⟩,
        (e j).val, (e j).property, ?_⟩
      rw [hu_eq, evalVec_add]
      congr 1
      simp [evalVec]

/-- The finite simplex `{u : Fin k → ℕ | ∑ i, u i = h}` of multiplicity vectors of total
weight `h`. -/
def weightSimplex (k h : ℕ) : Finset (Fin k → ℕ) :=
  let box : Finset (Fin k → ℕ) := Fintype.piFinset fun _ ↦ Finset.range (h + 1)
  box.filter fun u ↦ ∑ i, u i = h

/-- Membership characterization for `Finset.weightSimplex`. -/
@[simp]
theorem mem_weightSimplex {k h : ℕ} {u : Fin k → ℕ} :
    u ∈ weightSimplex k h ↔ ∑ i, u i = h := by
  simp only [weightSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun H ↦ H.2, fun hu ↦ ⟨fun i ↦ ?_, hu⟩⟩
  exact Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hu)

private lemma card_nsmul_eq_card_canonicalRep {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {A : Finset M} {k : ℕ} (e : Fin k ≃ A)
    [DecidablePred (RedundantVec (fun i ↦ (e i).val))] (h : ℕ) :
    #(h • A) =
      #((weightSimplex k h).filter fun u ↦ ¬ RedundantVec (fun i ↦ (e i).val) u) := by
  let f : Fin k → M := fun i ↦ (e i).val
  let fiber (x : M) : Finset (Fin k → ℕ) := (weightSimplex k h).filter fun u ↦ evalVec f u = x
  have hfiber_ne : ∀ x ∈ h • A, (fiber x).Nonempty := by
    intro x hx
    obtain ⟨u, husum, huev⟩ := (nsmul_eq_image_evalVec e h x).mp hx
    exact ⟨u, Finset.mem_filter.mpr ⟨mem_weightSimplex.mpr husum, huev⟩⟩
  let lexMin (x : M) (hx : x ∈ h • A) : Fin k → ℕ :=
    ofLex ((fiber x).image toLex |>.min' ((hfiber_ne x hx).image toLex))
  have hlexMin_mem : ∀ x hx, lexMin x hx ∈ fiber x := by
    intro x hx
    have hmem := Finset.min'_mem ((fiber x).image toLex) ((hfiber_ne x hx).image toLex)
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
    change ofLex (toLex u) = _ at heq
    have hux : lexMin x hx = u := by
      simp only [lexMin]
      exact congrArg ofLex heq.symm
    rwa [hux]
  have hlexMin_le : ∀ x hx (u : Fin k → ℕ), u ∈ fiber x → toLex (lexMin x hx) ≤ toLex u := by
    intro x hx u hu
    simpa [lexMin] using Finset.min'_le ((fiber x).image toLex) (toLex u)
      (Finset.mem_image_of_mem _ hu)
  have hlexMin_nred : ∀ x hx, ¬ RedundantVec f (lexMin x hx) := by
    intro x hx ⟨v, hvsum, hvev, hvlt⟩
    have hv_mem : v ∈ fiber x := Finset.mem_filter.mpr
      ⟨mem_weightSimplex.mpr (hvsum.trans (mem_weightSimplex.mp (Finset.mem_filter.mp
        (hlexMin_mem x hx)).1)), hvev.trans (Finset.mem_filter.mp (hlexMin_mem x hx)).2⟩
    exact hvlt.not_ge (hlexMin_le x hx v hv_mem)
  refine (Finset.card_bij (t := h • A) (fun u _ ↦ evalVec f u) ?_ ?_ ?_).symm
  · intro u hu
    rw [Finset.mem_filter, mem_weightSimplex] at hu
    exact (nsmul_eq_image_evalVec e h _).mpr ⟨u, hu.1, rfl⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter, mem_weightSimplex] at hu₁ hu₂
    rcases lt_trichotomy (toLex u₁) (toLex u₂) with hlt | heqlex | hgt
    · exact False.elim (hu₂.2 ⟨u₁, hu₁.1.trans hu₂.1.symm, heq, hlt⟩)
    · exact toLex.injective heqlex
    · exact False.elim (hu₁.2 ⟨u₂, hu₂.1.trans hu₁.1.symm, heq.symm, hgt⟩)
  · intro x hx
    refine ⟨lexMin x hx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hlexMin_mem x hx)).1,
      hlexMin_nred x hx⟩, (Finset.mem_filter.mp (hlexMin_mem x hx)).2⟩

/-- Exact cardinality of `Finset.weightSimplex (d + 1) h` via stars and bars: `(h + d).choose d`.
-/
theorem card_weightSimplex (d h : ℕ) :
    #(weightSimplex (d + 1) h) = (h + d).choose d := by
  induction d generalizing h with
  | zero =>
    have hsing : weightSimplex 1 h = {fun _ ↦ h} := by
      ext u
      rw [mem_weightSimplex, Finset.mem_singleton]
      constructor
      · intro hu
        ext i
        rw [Fin.fin_one_eq_zero i]
        simpa using hu
      · rintro rfl
        simp
    rw [hsing, Finset.card_singleton, Nat.choose_zero_right]
  | succ d ih =>
    let lift : ℕ → (Fin (d + 1) → ℕ) → (Fin (d + 2) → ℕ) := fun a v ↦
      Fin.cons (α := fun _ ↦ ℕ) a v
    have hlift_inj : ∀ a, Function.Injective (lift a) := fun a _ _ h12 ↦
      Fin.cons_right_injective (α := fun _ ↦ ℕ) a h12
    have hpart : weightSimplex (d + 2) h =
        (Finset.range (h + 1)).biUnion fun a ↦
          (weightSimplex (d + 1) (h - a)).image (lift a) := by
      ext u
      simp only [mem_weightSimplex, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro hu
        rw [Fin.sum_univ_succ] at hu
        have ha : u 0 < h + 1 := by omega
        refine ⟨u 0, ha, Fin.tail u, ?_, Fin.cons_self_tail u⟩
        have htail : ∑ i : Fin (d + 1), Fin.tail u i = ∑ i : Fin (d + 1), u i.succ := rfl
        rw [htail]
        omega
      · rintro ⟨a, ha, v, hv, rfl⟩
        rw [Fin.sum_univ_succ]
        simp only [lift, Fin.cons_zero, Fin.cons_succ]
        omega
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range (h + 1))
        fun a ↦ (weightSimplex (d + 1) (h - a)).image (lift a) := by
      intro a _ b _ hab
      change Disjoint ((weightSimplex (d + 1) (h - a)).image (lift a))
        ((weightSimplex (d + 1) (h - b)).image (lift b))
      rw [Finset.disjoint_left]
      intro u ha hb
      rw [Finset.mem_image] at ha hb
      rcases ha with ⟨v₁, _, rfl⟩
      rcases hb with ⟨v₂, _, hcons⟩
      exact hab (by simpa [lift] using (congrArg (fun g ↦ g 0) hcons).symm)
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ a ∈ Finset.range (h + 1), #((weightSimplex (d + 1) (h - a)).image (lift a)) =
        ∑ r ∈ Finset.range (h + 1), (r + d).choose d := by
      rw [← Finset.sum_range_reflect (fun a ↦ (a + d).choose d) (h + 1)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.card_image_of_injective _ (hlift_inj a), ih (h - a)]
      have ha_le : a ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      exact congrArg (fun n : ℕ ↦ n.choose d) (by omega)
    rw [hsum]
    clear hpart hdisj hsum
    induction h with
    | zero => simp
    | succ h ihh =>
      rw [Finset.sum_range_succ, ihh, show h + (d + 1) = h + d + 1 by omega,
        show h + 1 + d = h + d + 1 by omega,
        show h + 1 + (d + 1) = h + d + 2 by omega,
        add_comm ((h + d + 1).choose (d + 1)) ((h + d + 1).choose d),
        Nat.choose_succ_succ (h + d + 1) d]

private def shiftedWeightSimplex (k h : ℕ) (m : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (weightSimplex k h).filter fun u ↦ m ≤ u

private lemma mem_shiftedWeightSimplex {k h : ℕ} {m u : Fin k → ℕ} :
    u ∈ shiftedWeightSimplex k h m ↔ sumCoords u = h ∧ m ≤ u := by
  simp only [shiftedWeightSimplex, Finset.mem_filter, mem_weightSimplex, sumCoords]

private lemma card_shiftedWeightSimplex (d h : ℕ) {m : Fin (d + 1) → ℕ}
    (hm : sumCoords m ≤ h) :
    #(shiftedWeightSimplex (d + 1) h m) = (h + d - sumCoords m).choose d := by
  have himg : shiftedWeightSimplex (d + 1) h m =
      (weightSimplex (d + 1) (h - sumCoords m)).image (m + ·) := by
    ext u
    rw [mem_shiftedWeightSimplex, Finset.mem_image]
    constructor
    · rintro ⟨husum, hmu⟩
      refine ⟨u - m, mem_weightSimplex.mpr ?_, ?_⟩
      · have hsum_add : sumCoords (u - m) + sumCoords m = sumCoords u := by
          rw [← sumCoords_add]
          congr 1
          ext i
          exact Nat.sub_add_cancel (hmu i)
        change sumCoords (u - m) = h - sumCoords m
        omega
      · ext i
        exact Nat.add_sub_cancel' (hmu i)
    · rintro ⟨v, hv, rfl⟩
      rw [mem_weightSimplex] at hv
      refine ⟨?_, fun i ↦ Nat.le_add_right _ _⟩
      rw [sumCoords_add, show sumCoords v = h - sumCoords m from hv]
      omega
  rw [himg, Finset.card_image_of_injective _ (add_right_injective m), card_weightSimplex]
  exact congrArg (fun n : ℕ ↦ n.choose d) (by omega)

/-- Evaluation of `Polynomial.preHilbertPoly ℚ d s` at natural numbers `h ≥ s`. -/
theorem preHilbertPoly_eval_eq_choose_add_sub (d s h : ℕ) (hsh : s ≤ h) :
    (Polynomial.preHilbertPoly ℚ d s).eval (h : ℚ) = ((h + d - s).choose d : ℚ) := by
  simpa using Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d (k := s) (n := h) (by omega)

private lemma natDegree_preHilbertPoly_le (d s : ℕ) :
    (Polynomial.preHilbertPoly ℚ d s).natDegree ≤ d :=
  (Polynomial.natDegree_preHilbertPoly ℚ d s).le

private lemma shiftedWeightSimplex_iInter_eq {k h : ℕ} (I : Finset (Fin k → ℕ)) :
    (weightSimplex k h).filter (fun u ↦ ∀ m ∈ I, m ≤ u) =
      shiftedWeightSimplex k h (I.sup id) := by
  ext u
  simp only [Finset.mem_filter, mem_weightSimplex, mem_shiftedWeightSimplex, sumCoords,
    and_congr_right_iff]
  intro _
  exact ⟨fun hI ↦ Finset.sup_le hI, fun hsup m hm ↦ (Finset.le_sup (f := id) hm).trans hsup⟩

private lemma sumCoords_sup_le_sum {k : ℕ} (I B : Finset (Fin k → ℕ)) (hIB : I ⊆ B) :
    sumCoords (I.sup id) ≤ ∑ m ∈ B, sumCoords m := by
  unfold sumCoords
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    (I.sup id) i = I.sup fun m ↦ m i := by
      clear hIB
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s has ih => simp [Finset.sup_insert]
    _ ≤ ∑ m ∈ I, m i := by
      clear hIB
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sup_insert, Finset.sum_insert has]
        exact max_le (Nat.le_add_right _ _) (ih.trans (Nat.le_add_left _ _))
    _ ≤ ∑ m ∈ B, m i := Finset.sum_le_sum_of_subset hIB

/-- Existence of a rational polynomial of degree at most `#A - 1` agreeing eventually with
`#(h • A)` for any finite subset `A` of an additive commutative monoid `M`. -/
theorem exists_poly_eventually_card_nsmul {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (A : Finset M) :
    ∃ p : ℚ[X], p.natDegree ≤ #A - 1 ∧
      ∃ H : ℕ, ∀ h ≥ H, ((#(h • A) : ℕ) : ℚ) = p.eval (h : ℚ) := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨d, hcard⟩ := Nat.exists_eq_succ_of_ne_zero hA.card_pos.ne'
    have hk : #A = d + 1 := hcard
    let e : Fin (d + 1) ≃ A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hk)).symm
    let f : Fin (d + 1) → M := fun i ↦ (e i).val
    have hmin_fin : {m : Fin (d + 1) → ℕ | Minimal (RedundantVec f) m}.Finite :=
      finite_minimal_redundantVecs f
    let B : Finset (Fin (d + 1) → ℕ) := hmin_fin.toFinset
    let H : ℕ := ∑ m ∈ B, sumCoords m
    let p : ℚ[X] :=
      ∑ I ∈ B.powerset,
        Polynomial.C ((-1 : ℚ) ^ #I) * Polynomial.preHilbertPoly ℚ d (sumCoords (I.sup id))
    refine ⟨p, ?_, H, fun h hh ↦ ?_⟩
    · rw [hk, Nat.add_sub_cancel]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun I _ ↦ ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_preHilbertPoly_le d (sumCoords (I.sup id)))
    · have hcard_nsmul : #(h • A) =
          #((weightSimplex (d + 1) h) \
            B.biUnion fun m ↦ shiftedWeightSimplex (d + 1) h m) := by
        rw [card_nsmul_eq_card_canonicalRep e h]
        congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, B,
          hmin_fin.mem_toFinset, mem_shiftedWeightSimplex, not_exists, not_and]
        constructor
        · rintro ⟨hu, hnred⟩
          refine ⟨hu, fun m hm _ hmu ↦ hnred ((mem_redundantVecs_iff_exists_minimal_le f u).mpr
            ⟨m, hm, hmu⟩)⟩
        · rintro ⟨hu, hno⟩
          refine ⟨hu, fun hred ↦ ?_⟩
          obtain ⟨m, hm, hmu⟩ := (mem_redundantVecs_iff_exists_minimal_le f u).mp hred
          exact hno m hm (mem_weightSimplex.mp hu) hmu
      have hsub : B.biUnion (fun m ↦ shiftedWeightSimplex (d + 1) h m) ⊆
          weightSimplex (d + 1) h := by
        intro u hu
        rw [Finset.mem_biUnion] at hu
        rcases hu with ⟨m, _, hum⟩
        exact (Finset.mem_filter.mp hum).1
      have hsdiff_int : ((#(h • A) : ℕ) : ℤ) =
          (#(weightSimplex (d + 1) h) : ℤ) -
            (#(B.biUnion fun m ↦ shiftedWeightSimplex (d + 1) h m) : ℤ) := by
        rw [hcard_nsmul, Finset.card_sdiff_of_subset hsub,
          Nat.cast_sub (Finset.card_le_card hsub)]
      have hie := Finset.inclusion_exclusion_card_biUnion B
        (fun m ↦ shiftedWeightSimplex (d + 1) h m)
      rw [hie] at hsdiff_int
      have hterm : ∀ I : B.powerset.filter (·.Nonempty),
          #(I.val.inf' (Finset.mem_filter.mp I.property).2 fun m ↦ shiftedWeightSimplex (d +
            1) h m) =
            #(shiftedWeightSimplex (d + 1) h (I.val.sup id)) := by
        intro ⟨I, hI⟩
        have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
        rw [← shiftedWeightSimplex_iInter_eq]
        congr 1
        ext u
        simp only [Finset.mem_inf' hIne, Finset.mem_filter, mem_weightSimplex,
          mem_shiftedWeightSimplex, sumCoords]
        constructor
        · intro hall
          obtain ⟨m₀, hm₀⟩ := hIne
          exact ⟨(hall m₀ hm₀).1, fun m hm ↦ (hall m hm).2⟩
        · rintro ⟨hu, hall⟩ m hm
          exact ⟨hu, hall m hm⟩
      have hsum_split :
          ∑ I ∈ B.powerset, (-1 : ℤ) ^ #I * #(shiftedWeightSimplex (d + 1) h (I.sup id)) =
            (#(weightSimplex (d + 1) h) : ℤ) -
              ∑ I : B.powerset.filter (·.Nonempty),
                (-1 : ℤ) ^ (#I.val + 1) *
                  #(I.val.inf' (Finset.mem_filter.mp I.property).2 fun m ↦
                    shiftedWeightSimplex (d + 1) h m) := by
        have hpart := (Finset.sum_filter_add_sum_filter_not B.powerset (·.Nonempty)
          (fun I ↦ (-1 : ℤ) ^ #I * #(shiftedWeightSimplex (d + 1) h (I.sup id)))).symm
        have hnot : B.powerset.filter (fun I ↦ ¬ I.Nonempty) = {∅} := by
          ext I
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
            Finset.mem_singleton]
          exact ⟨fun H ↦ H.2, fun hI ↦ ⟨hI ▸ Finset.empty_subset B, hI⟩⟩
        have hempty_term : #(shiftedWeightSimplex (d + 1) h ((∅ : Finset _).sup id)) =
            #(weightSimplex (d + 1) h) := by
          congr 1
          ext u
          simp [mem_shiftedWeightSimplex, mem_weightSimplex, sumCoords]
        rw [hnot, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
          hempty_term] at hpart
        rw [hpart, add_comm, ← Finset.sum_attach (B.powerset.filter (·.Nonempty))]
        simp only [hterm, pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
        rw [← Finset.univ_eq_attach]
        ring
      rw [← hsum_split] at hsdiff_int
      have hsdiff_rat := congrArg (Int.cast (R := ℚ)) hsdiff_int
      push_cast at hsdiff_rat
      rw [hsdiff_rat, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hsup_le : sumCoords (I.sup id) ≤ h :=
        (sumCoords_sup_le_sum I B (Finset.mem_powerset.mp hI)).trans hh
      rw [card_shiftedWeightSimplex d h hsup_le,
        preHilbertPoly_eval_eq_choose_add_sub d (sumCoords (I.sup id)) h hsup_le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    refine ⟨0, by simp, 1, fun h hh ↦ ?_⟩
    rw [Finset.nsmul_empty (by omega), Finset.card_empty, Nat.cast_zero, Polynomial.eval_zero]

/-- **Khovanskii Polynomial (Nathanson–Ruzsa 2002)**: for any additive commutative monoid `M` and
any finite subset `A : Finset M`, `A.khovanskiiPoly : ℚ[X]` is the unique rational polynomial
whose values at all sufficiently large `h : ℕ` coincide with `#(h • A)`. -/
noncomputable def khovanskiiPoly {M : Type*} [AddCommMonoid M] (A : Finset M) : ℚ[X] :=
  @Exists.choose ℚ[X] _ (@exists_poly_eventually_card_nsmul M _ (Classical.decEq M) A)

/-- Definitional unfolding of `Finset.khovanskiiPoly`. -/
theorem khovanskiiPoly_def {M : Type*} [AddCommMonoid M] (A : Finset M) :
    A.khovanskiiPoly =
      @Exists.choose ℚ[X] _ (@exists_poly_eventually_card_nsmul M _ (Classical.decEq M) A) :=
  rfl

/-- The Khovanskii polynomial of `A` has degree at most `#A - 1`. -/
theorem khovanskiiPoly_natDegree_le_pred_card {M : Type*} [AddCommMonoid M] (A : Finset M) :
    (A.khovanskiiPoly).natDegree ≤ #A - 1 :=
  (@Exists.choose_spec ℚ[X] _ (@exists_poly_eventually_card_nsmul M _ (Classical.decEq M) A)).1

/-- **Nathanson–Ruzsa Sumset Polynomiality Theorem**: for every finite subset `A` of an additive
commutative monoid `M`, there exists `H : ℕ` such that `#(h • A) = (A.khovanskiiPoly).eval h`
for all `h ≥ H`. -/
theorem exists_eventually_card_nsmul_eq_khovanskiiPoly {M : Type*} [AddCommMonoid M]
    [DecidableEq M] (A : Finset M) :
    ∃ H : ℕ, ∀ h ≥ H, ((#(h • A) : ℕ) : ℚ) = (A.khovanskiiPoly).eval (h : ℚ) := by
  rename_i dec₁
  let dec : DecidableEq M := Classical.decEq M
  obtain ⟨H, hH⟩ :=
    (@Exists.choose_spec ℚ[X] _ (@exists_poly_eventually_card_nsmul M _ dec A)).2
  refine ⟨H, fun h hh ↦ ?_⟩
  rw [Finset.khovanskiiPoly_def, ← hH h hh]
  congr 2
  rw [Subsingleton.elim dec₁ dec]

/-- Uniqueness of `Finset.khovanskiiPoly`: any rational polynomial agreeing with `#(h • A)` for
all sufficiently large `h : ℕ` coincides with `A.khovanskiiPoly`. -/
theorem eq_khovanskiiPoly_of_eventually_eval {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {A : Finset M} {q : ℚ[X]}
    (hq : ∃ H : ℕ, ∀ h ≥ H, ((#(h • A) : ℕ) : ℚ) = q.eval (h : ℚ)) :
    q = A.khovanskiiPoly := by
  obtain ⟨H₁, h₁⟩ := hq
  obtain ⟨H₂, h₂⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
  refine Polynomial.eq_of_infinite_eval_eq q A.khovanskiiPoly ?_
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ ((max H₁ H₂ + n : ℕ) : ℚ))
    (fun a b hab ↦ Nat.add_left_cancel (Nat.cast_injective hab)) fun n ↦ ?_
  have hh₁ : H₁ ≤ max H₁ H₂ + n := le_trans (le_max_left _ _) (Nat.le_add_right _ _)
  have hh₂ : H₂ ≤ max H₁ H₂ + n := le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  exact (h₁ _ hh₁).symm.trans (h₂ _ hh₂)

end NathansonRuzsa

/-! ### 2. Elementary evaluations, algebraic invariances, and discrete interval benchmark -/

section Invariance

/-- The Khovanskii polynomial of the empty set is `0`. -/
@[simp]
theorem khovanskiiPoly_empty {M : Type*} [AddCommMonoid M] :
    (∅ : Finset M).khovanskiiPoly = 0 := by
  classical
  refine (eq_khovanskiiPoly_of_eventually_eval ⟨1, fun h hh ↦ ?_⟩).symm
  rw [Finset.nsmul_empty (by omega), Finset.card_empty, Nat.cast_zero, Polynomial.eval_zero]

/-- The Khovanskii polynomial of any singleton `{a}` is `1`. -/
@[simp]
theorem khovanskiiPoly_singleton {M : Type*} [AddCommMonoid M] (a : M) :
    ({a} : Finset M).khovanskiiPoly = 1 := by
  classical
  refine (eq_khovanskiiPoly_of_eventually_eval ⟨0, fun h _ ↦ ?_⟩).symm
  rw [Finset.nsmul_singleton, Finset.card_singleton, Nat.cast_one, Polynomial.eval_one]

/-- The Khovanskii polynomial of `A` is nonzero if and only if `A` is nonempty. -/
@[simp]
theorem khovanskiiPoly_ne_zero_iff {M : Type*} [AddCommMonoid M] {A : Finset M} :
    A.khovanskiiPoly ≠ 0 ↔ A.Nonempty := by
  classical
  constructor
  · intro hne
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (h ▸ khovanskiiPoly_empty)
  · intro hA hzero
    obtain ⟨H, hH⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
    have hcard : #(H • A) = 0 := by
      have hq := hH H le_rfl
      rw [hzero, Polynomial.eval_zero, Nat.cast_eq_zero] at hq
      exact hq
    exact (hA.nsmul (n := H)).ne_empty (Finset.card_eq_zero.mp hcard)

/-- For any nonempty finite set `A` in a commutative monoid, the leading coefficient of
`A.khovanskiiPoly` is strictly positive. -/
theorem leadingCoeff_khovanskiiPoly_pos {M : Type*} [AddCommMonoid M] {A : Finset M}
    (hA : A.Nonempty) : 0 < (A.khovanskiiPoly).leadingCoeff := by
  classical
  obtain ⟨H, hH⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
  set p := A.khovanskiiPoly
  have hpne : p ≠ 0 := khovanskiiPoly_ne_zero_iff.mpr hA
  have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
  by_contra! hle
  have hlc_neg : p.leadingCoeff < 0 := lt_of_le_of_ne hle hlc_ne
  rcases hdeg : p.natDegree with _ | d
  · have hpC : p = Polynomial.C p.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hev := hH H le_rfl
    rw [hpC, Polynomial.eval_C] at hev
    have h0 : (0 : ℚ) ≤ p.leadingCoeff := by
      rw [← hev]
      exact Nat.cast_nonneg _
    linarith
  · let C : ℚ := ∑ i ∈ Finset.range (d + 1), |p.coeff i|
    obtain ⟨N, hN⟩ := exists_nat_gt (C / (-p.leadingCoeff))
    let h : ℕ := max H (max 1 N)
    have hhH : H ≤ h := le_max_left _ _
    have hh1 : (1 : ℚ) ≤ (h : ℚ) := by
      exact_mod_cast le_trans (le_max_left 1 N) (le_max_right H _)
    have hhN : (N : ℚ) ≤ (h : ℚ) := by
      exact_mod_cast le_trans (le_max_right 1 N) (le_max_right H _)
    have hCN : C < (-p.leadingCoeff) * (h : ℚ) := by
      have hlt : C / (-p.leadingCoeff) < (h : ℚ) := hN.trans_le hhN
      rwa [div_lt_iff₀ (neg_pos.mpr hlc_neg), mul_comm] at hlt
    have hev_split : p.eval (h : ℚ) =
        (∑ i ∈ Finset.range (d + 1), p.coeff i * (h : ℚ) ^ i) +
          p.leadingCoeff * (h : ℚ) ^ (d + 1) := by
      rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ,
        Polynomial.leadingCoeff, hdeg]
    have hsum_le : ∑ i ∈ Finset.range (d + 1), p.coeff i * (h : ℚ) ^ i ≤ C * (h : ℚ) ^ d := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow_le : (h : ℚ) ^ i ≤ (h : ℚ) ^ d := pow_le_pow_right₀ hh1 hi_le
      calc
        p.coeff i * (h : ℚ) ^ i ≤ |p.coeff i| * (h : ℚ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |p.coeff i| * (h : ℚ) ^ d :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    have hev_neg : p.eval (h : ℚ) < 0 := by
      have hhd_pos : (0 : ℚ) < (h : ℚ) ^ d := by positivity
      calc
        p.eval (h : ℚ) ≤ C * (h : ℚ) ^ d + p.leadingCoeff * (h : ℚ) ^ (d + 1) := by
          linarith [hev_split, hsum_le]
        _ = (h : ℚ) ^ d * (C + p.leadingCoeff * (h : ℚ)) := by ring
        _ < (h : ℚ) ^ d * 0 := mul_lt_mul_of_pos_left (by linarith) hhd_pos
        _ = 0 := mul_zero _
    have hev_nonneg : (0 : ℚ) ≤ p.eval (h : ℚ) := by
      rw [← hH h hhH]
      exact Nat.cast_nonneg _
    linarith

/-- Injective additive monoid homomorphisms preserve `Finset.khovanskiiPoly`. -/
theorem khovanskiiPoly_image_of_injective {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [DecidableEq N] {f : M →+ N} (hf : Function.Injective f) (A : Finset M) :
    (A.image f).khovanskiiPoly = A.khovanskiiPoly := by
  classical
  obtain ⟨H, hH⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
  refine (eq_khovanskiiPoly_of_eventually_eval ⟨H, fun h hh ↦ ?_⟩).symm
  have himg : ∀ n : ℕ, n • (A.image f) = (n • A).image f := fun n ↦ by
    induction n with
    | zero =>
      rw [zero_nsmul, zero_nsmul]
      ext y
      simp only [Finset.mem_zero, Finset.mem_image]
      exact ⟨fun h ↦ ⟨0, rfl, by rw [h, map_zero]⟩,
        fun ⟨x, hx, hfx⟩ ↦ by rw [← hfx, hx, map_zero]⟩
    | succ n ih => rw [succ_nsmul, succ_nsmul, ih, ← Finset.image_add f]
  rw [himg h, Finset.card_image_of_injective _ hf, hH h hh]

/-- Pointwise identity `h • (a +ᵥ A) = (h • a) +ᵥ (h • A)` for iterated sumsets in an
additive commutative monoid. -/
theorem nsmul_vadd_finset {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (a : M) (A : Finset M) (h : ℕ) :
    h • (a +ᵥ A) = (h • a) +ᵥ (h • A) := by
  induction h with
  | zero =>
    rw [zero_nsmul, zero_nsmul, zero_nsmul]
    ext x
    simp only [Finset.mem_zero, Finset.mem_vadd_finset, vadd_eq_add]
    exact ⟨fun hx ↦ ⟨0, rfl, by rw [hx, add_zero]⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, hy, add_zero]⟩
  | succ h ih =>
    rw [succ_nsmul, succ_nsmul, succ_nsmul, ih]
    ext x
    simp only [Finset.mem_add, Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, w, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨z + u, ⟨z, hz, u, hu, rfl⟩, by abel⟩
    · rintro ⟨w, ⟨z, hz, u, hu, rfl⟩, rfl⟩
      exact ⟨h • a + z, ⟨z, hz, rfl⟩, a + u, ⟨u, hu, rfl⟩, by abel⟩

/-- Translation invariance of `Finset.khovanskiiPoly` in cancellative commutative monoids. -/
@[simp]
theorem khovanskiiPoly_vadd {M : Type*} [AddCancelCommMonoid M] [DecidableEq M]
    (a : M) (A : Finset M) :
    (a +ᵥ A).khovanskiiPoly = A.khovanskiiPoly := by
  obtain ⟨H, hH⟩ := exists_eventually_card_nsmul_eq_khovanskiiPoly A
  refine (eq_khovanskiiPoly_of_eventually_eval ⟨H, fun h hh ↦ ?_⟩).symm
  rw [nsmul_vadd_finset, Finset.vadd_finset_def]
  have hinj : Function.Injective (fun x : M ↦ (h • a) +ᵥ x) := add_right_injective _
  rw [Finset.card_image_of_injective _ hinj, hH h hh]

/-- Left-addition image invariance of `Finset.khovanskiiPoly` in cancellative commutative monoids.
-/
@[simp]
theorem khovanskiiPoly_image_add_left {M : Type*} [AddCancelCommMonoid M] [DecidableEq M]
    (a : M) (A : Finset M) :
    (A.image (a + ·)).khovanskiiPoly = A.khovanskiiPoly := by
  have heq : A.image (a + ·) = a +ᵥ A := rfl
  rw [heq]
  exact khovanskiiPoly_vadd a A

/-- Right-subtraction translation invariance of `Finset.khovanskiiPoly` in abelian groups. -/
@[simp]
theorem khovanskiiPoly_sub_const {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a : G) (A : Finset G) :
    (A.image (· - a)).khovanskiiPoly = A.khovanskiiPoly := by
  have heq : A.image (· - a) = (-a) +ᵥ A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_vadd_finset, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by subst hyx; abel⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by subst hyx; abel⟩⟩
  rw [heq]
  exact khovanskiiPoly_vadd (-a) A

/-- Negation invariance of `Finset.khovanskiiPoly` in abelian groups. -/
@[simp]
theorem khovanskiiPoly_neg {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    (-A).khovanskiiPoly = A.khovanskiiPoly := by
  have heq : (-A) = A.image (negAddMonoidHom : G →+ G) := by
    rw [← Finset.image_neg_eq_neg]
    rfl
  rw [heq]
  exact khovanskiiPoly_image_of_injective neg_injective A

private lemma nsmul_zero_one_nat (h : ℕ) :
    h • ({0, 1} : Finset ℕ) = Finset.range (h + 1) := by
  induction h with
  | zero =>
    rw [zero_nsmul]
    rfl
  | succ h ih =>
    rw [succ_nsmul, ih]
    ext x
    simp only [Finset.mem_add, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, rfl | rfl, rfl⟩ <;> omega
    · intro hx
      by_cases hlt : x < h + 1
      · exact ⟨x, hlt, 0, Or.inl rfl, add_zero x⟩
      · exact ⟨h, Nat.lt_succ_self h, 1, Or.inr rfl, by omega⟩

/-- Concrete evaluation for `{0, 1} : Finset ℕ`: every `h`-fold sumset is `Finset.range (h + 1)`
of cardinality `h + 1`, so `({0, 1} : Finset ℕ).khovanskiiPoly = X + 1`. -/
theorem khovanskiiPoly_zero_one :
    ({0, 1} : Finset ℕ).khovanskiiPoly = Polynomial.X + 1 := by
  refine (eq_khovanskiiPoly_of_eventually_eval ⟨0, fun h _ ↦ ?_⟩).symm
  rw [nsmul_zero_one_nat h, Finset.card_range]
  simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

end Invariance

end Finset
