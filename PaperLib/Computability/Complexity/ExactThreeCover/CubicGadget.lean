module

public import PaperLib.Computability.Complexity.ExactThreeCover.Cubic
public import PaperLib.Computability.Complexity.ExactThreeCover.Gadget

import Mathlib.Tactic.Ring

/-!
# Hypergraph-Dual Reduction Gadget from 3-SAT to Cubic X3C

Constructs the polynomial-size reduction `Computability.threeSATToCubicX3C` (Moore and Robson 2001,
*Discrete & Comput. Geom.* 26(4), 573–590, §3) mapping any `ThreeSATInstance` to a non-empty
`IsCubic` `ExactThreeCoverInstance`, via a 6-copy constant-0-supplied hypergraph dual of Cubic
Monotone 1-in-3 SAT. Proves positive triple count (`Computability.threeSATToCubicX3C_triples_pos`),
well-formedness, explicit 3-occurrence witness structure
(`CubicX3CGadget.cubicTriples_isCubic_and_iff`), and cubic regularity
(`Computability.threeSATToCubicX3C_isCubic`).

## Main declarations

- **Reduction & regularity**: `Computability.threeSATToCubicX3C`,
  `Computability.threeSATToCubicX3C_def`, `Computability.threeSATToCubicX3C_of_clauses_eq_zero`,
  `Computability.threeSATToCubicX3C_of_clauses_pos`, `Computability.threeSATToCubicX3C_triples_pos`,
  `Computability.threeSATToCubicX3C_isCubic`.
- **Gadget indexing & incidence API (`Computability.CubicX3CGadget`)**:
  `cubicUnits`, `cubicK`, `cubicSupBase`, `cubicNumElts`, `offX`, `offUnit`, `xIdx`, `cubicBounds`,
  `clT2`, `clT3`, `clA`, `clB`, `clUD`, `clPBar`, `clS1`, `clS2`, `qPrev`, `qNext`,
  `coreVarTriples`, `tripleX`, `tripleXBar`, `xPairTriples`, `unitVarTriples`, `cubicTriples`,
  `supplyZOwner`, `unitRow`, `clauseWitnessIndices`, `cubicTriples_length`,
  `cubicTriples_wellFormed`, `getElem_core`, `getElem_xPair`, `getElem_xIdx`, `getElem_unit`,
  `xIdx_lt_cubicTriples`, `tripleX_a`, `tripleXBar_a`, `core_c_hit`, `cw_clT2`, `cw_clT3`,
  `cw_clA`, `cw_clB`, `cw_clUD`, `cw_coreZ`, `cw_unit`, `cubicElt_cases`, `unitRow_mem`,
  `clauseWitnessIndices_spec`, `cubicTriples_isCubic_and_iff`.

## References

* Roberto Bruno, Ugo Vaccaro, *Wyner's Common Information and the Common Entropy are NP-Hard to
  Compute*, arXiv:2610.15402 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

namespace CubicX3CGadget

/-! ### Section 1: Arithmetic Helpers and Gadget Size Parameters -/

private lemma mul_add_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha)

private lemma div_lt_of_lt_mul' {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

private lemma div_mul_add_mod' (p D : ℕ) : (p / D) * D + p % D = p := by
  rw [Nat.mul_comm, Nat.div_add_mod]

private lemma add_mul_div_mod_lt {i q B : ℕ} (hq : q < B) :
    (i * B + q) / B = i ∧ (i * B + q) % B = q :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hq),
        Nat.div_eq_of_lt hq, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]⟩

private lemma ite_T {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private lemma ite_F {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private lemma length_flatMap_const {α β : Type*} (L : List β) (w : ℕ) (f : β → List α)
    (hf : ∀ b, (f b).length = w) : (L.flatMap f).length = L.length * w := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private lemma getElem_of_getElem? {α : Type*} {L : List α} {i : ℕ} {a : α}
    (hi : i < L.length) (h : L[i]? = some a) : L[i]'hi = a :=
  Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)

private lemma getElem?_flatMap_range {α : Type*} (N w : ℕ) (f : ℕ → List α)
    (hf : ∀ b, (f b).length = w) (s r : ℕ) (hs : s < N) (hr : r < w) :
    ((List.range N).flatMap f)[s * w + r]? = some ((f s)[r]'(by rw [hf]; exact hr)) := by
  have hgen : ∀ (L : List ℕ) (s : ℕ) (h : s < L.length),
      (L.flatMap f)[s * w + r]? = some ((f (L[s]'h))[r]'(by rw [hf]; exact hr)) := by
    intro L; induction L with
    | nil => exact fun s h0 ↦ absurd h0 (Nat.not_lt_zero s)
    | cons b bs ih =>
      intro s hlt; rw [List.flatMap_cons]; cases s with
      | zero =>
        rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hr)]
        exact List.getElem?_eq_getElem (by rw [hf]; exact hr)
      | succ s =>
        rw [List.getElem?_append_right (by rw [hf, Nat.succ_mul]; omega),
          show (s + 1) * w + r - (f b).length = s * w + r by rw [hf, Nat.succ_mul]; omega]
        simpa [List.getElem_cons_succ] using ih s (by simp only [List.length_cons] at hlt; omega)
  have h := hgen (List.range N) s (by simp [hs]); simp only [List.getElem_range] at h; exact h

/-- Number of constant-0 supply units `9 * m * (n + 1)`. -/
def cubicUnits (n m : ℕ) : ℕ := 9 * m * (n + 1)

/-- Unfolding of `cubicUnits`. -/
lemma cubicUnits_def (n m : ℕ) : cubicUnits n m = 9 * m * (n + 1) := rfl

/-- Total number of `z`-elements `54 * m * (n + 1) = 6 * cubicUnits n m`. -/
def cubicK (n m : ℕ) : ℕ := 54 * m * (n + 1)

/-- Unfolding of `cubicK`. -/
lemma cubicK_def (n m : ℕ) : cubicK n m = 54 * m * (n + 1) := rfl

/-- Base index of the constant-0 gadget universe block. -/
def cubicSupBase (n m : ℕ) : ℕ := 78 * m + 54 * (n * m)

/-- Unfolding of `cubicSupBase`. -/
lemma cubicSupBase_def (n m : ℕ) : cubicSupBase n m = 78 * m + 54 * (n * m) := rfl

/-- Total number of universe elements (and triples) in the Cubic X3C reduction gadget. -/
def cubicNumElts (n m : ℕ) : ℕ := cubicSupBase n m + 9 * cubicUnits n m

/-- Unfolding of `cubicNumElts`. -/
lemma cubicNumElts_def (n m : ℕ) : cubicNumElts n m = cubicSupBase n m + 9 * cubicUnits n m := rfl

/-- Triple-list offset of the variable-pair cycle block (`60 * m`). -/
def offX (m : ℕ) : ℕ := 60 * m

/-- Unfolding of `offX`. -/
lemma offX_def (m : ℕ) : offX m = 60 * m := rfl

/-- Triple-list offset of the constant-0 supply-unit block (`60 * m + 36 * (n * m)`). -/
def offUnit (n m : ℕ) : ℕ := 60 * m + 36 * (n * m)

/-- Unfolding of `offUnit`. -/
lemma offUnit_def (n m : ℕ) : offUnit n m = 60 * m + 36 * (n * m) := rfl

/-- Triple index for variable-cycle vertex `i`, copy slot `q`, polarity bit `b`. -/
def xIdx (m i q b : ℕ) : ℕ := offX m + (2 * (i * (18 * m) + q) + b)

/-- Unfolding of `xIdx`. -/
lemma xIdx_def (m i q b : ℕ) : xIdx m i q b = offX m + (2 * (i * (18 * m) + q) + b) := rfl

/-- Combined size identities for the Cubic X3C gadget. -/
lemma cubicBounds (n m : ℕ) :
    cubicK n m = 6 * cubicUnits n m ∧ cubicSupBase n m = 24 * m + cubicK n m ∧
    offX m + 36 * (n * m) = offUnit n m ∧ offUnit n m + 11 * cubicUnits n m = cubicNumElts n m ∧
    24 * m + 54 * (n * m) ≤ cubicSupBase n m ∧ cubicSupBase n m ≤ cubicNumElts n m :=
  ⟨by unfold cubicK cubicUnits; ring, by unfold cubicSupBase cubicK; ring, rfl,
   by unfold offUnit cubicNumElts cubicSupBase cubicUnits; ring,
   by unfold cubicSupBase; omega, by unfold cubicNumElts; omega⟩

/-- Element index `T2(c, k)` in `[0, 18 * m)`. -/
def clT2 (m c k : ℕ) : ℕ := c * (3 * m) + k

/-- Unfolding of `clT2`. -/
lemma clT2_def (m c k : ℕ) : clT2 m c k = c * (3 * m) + k := rfl

/-- Element index `T3(c, j)` in `[18 * m, 24 * m)`. -/
def clT3 (m c j : ℕ) : ℕ := 18 * m + c * m + j

/-- Unfolding of `clT3`. -/
lemma clT3_def (m c j : ℕ) : clT3 m c j = 18 * m + c * m + j := rfl

/-- Element index `A(i, q)` in `[24 * m, 24 * m + 18 * n * m)`. -/
def clA (m i q : ℕ) : ℕ := 24 * m + i * (18 * m) + q

/-- Unfolding of `clA`. -/
lemma clA_def (m i q : ℕ) : clA m i q = 24 * m + i * (18 * m) + q := rfl

/-- Element index `B(i, q)` in `[24 * m + 18 * n * m, 24 * m + 36 * n * m)`. -/
def clB (n m i q : ℕ) : ℕ := 24 * m + 18 * (n * m) + i * (18 * m) + q

/-- Unfolding of `clB`. -/
lemma clB_def (n m i q : ℕ) : clB n m i q = 24 * m + 18 * (n * m) + i * (18 * m) + q := rfl

/-- Element index `UD(i, q)` in `[24 * m + 36 * n * m, 24 * m + 54 * n * m)`. -/
def clUD (n m i q : ℕ) : ℕ := 24 * m + 36 * (n * m) + i * (18 * m) + q

/-- Unfolding of `clUD`. -/
lemma clUD_def (n m i q : ℕ) : clUD n m i q = 24 * m + 36 * (n * m) + i * (18 * m) + q := rfl

/-- Element index `PBar(c, k)` in `[24 * m + 54 * n * m, 42 * m + 54 * n * m)`. -/
def clPBar (n m c k : ℕ) : ℕ := 24 * m + 54 * (n * m) + c * (3 * m) + k

/-- Unfolding of `clPBar`. -/
lemma clPBar_def (n m c k : ℕ) : clPBar n m c k = 24 * m + 54 * (n * m) + c * (3 * m) + k := rfl

/-- Element index `S1(c, k)` in `[42 * m + 54 * n * m, 60 * m + 54 * n * m)`. -/
def clS1 (n m c k : ℕ) : ℕ := 42 * m + 54 * (n * m) + c * (3 * m) + k

/-- Unfolding of `clS1`. -/
lemma clS1_def (n m c k : ℕ) : clS1 n m c k = 42 * m + 54 * (n * m) + c * (3 * m) + k := rfl

/-- Element index `S2(c, k)` in `[60 * m + 54 * n * m, 78 * m + 54 * n * m)`. -/
def clS2 (n m c k : ℕ) : ℕ := 60 * m + 54 * (n * m) + c * (3 * m) + k

/-- Unfolding of `clS2`. -/
lemma clS2_def (n m c k : ℕ) : clS2 n m c k = 60 * m + 54 * (n * m) + c * (3 * m) + k := rfl

/-- Upper bound `clT2 m c k < 18 * m`. -/
lemma clT2_lt {m c k : ℕ} (hc : c < 6) (hk : k < 3 * m) : clT2 m c k < 18 * m := by
  have := mul_add_lt hc hk; unfold clT2; omega

/-- Range of `clT3 m c j`. -/
lemma clT3_range {m c j : ℕ} (hc : c < 6) (hj : j < m) :
    18 * m ≤ clT3 m c j ∧ clT3 m c j < 24 * m := by have := mul_add_lt hc hj; unfold clT3; omega

/-- Range of `clA m i q`. -/
lemma clA_range {n m i q : ℕ} (hi : i < n) (hq : q < 18 * m) :
    24 * m ≤ clA m i q ∧ clA m i q < 24 * m + 18 * (n * m) := by
  have := mul_add_lt hi hq; rw [Nat.mul_left_comm n 18 m] at this; unfold clA; omega

/-- Range of `clB n m i q`. -/
lemma clB_range {n m i q : ℕ} (hi : i < n) (hq : q < 18 * m) :
    24 * m + 18 * (n * m) ≤ clB n m i q ∧ clB n m i q < 24 * m + 36 * (n * m) := by
  have := mul_add_lt hi hq; rw [Nat.mul_left_comm n 18 m] at this; unfold clB; omega

/-- Range of `clUD n m i q`. -/
lemma clUD_range {n m i q : ℕ} (hi : i < n) (hq : q < 18 * m) :
    24 * m + 36 * (n * m) ≤ clUD n m i q ∧ clUD n m i q < 24 * m + 54 * (n * m) := by
  have := mul_add_lt hi hq; rw [Nat.mul_left_comm n 18 m] at this; unfold clUD; omega

private lemma clPBar_range {n m c k : ℕ} (hc : c < 6) (hk : k < 3 * m) :
    24 * m + 54 * (n * m) ≤ clPBar n m c k ∧ clPBar n m c k < 42 * m + 54 * (n * m) := by
  have := mul_add_lt hc hk; unfold clPBar; omega

private lemma clS1_range {n m c k : ℕ} (hc : c < 6) (hk : k < 3 * m) :
    42 * m + 54 * (n * m) ≤ clS1 n m c k ∧ clS1 n m c k < 60 * m + 54 * (n * m) := by
  have := mul_add_lt hc hk; unfold clS1; omega

private lemma clS2_range {n m c k : ℕ} (hc : c < 6) (hk : k < 3 * m) :
    60 * m + 54 * (n * m) ≤ clS2 n m c k ∧ clS2 n m c k < cubicSupBase n m := by
  have := mul_add_lt hc hk; unfold clS2 cubicSupBase; omega

private lemma clUD_lt_clUD {n m i q₁ q₂ : ℕ} (h : q₁ < q₂) : clUD n m i q₁ < clUD n m i q₂ := by
  unfold clUD; omega

/-- Cyclic predecessor in `Fin (18 * m)`. -/
def qPrev (m q : ℕ) : ℕ := if q = 0 then 18 * m - 1 else q - 1

/-- Unfolding of `qPrev`. -/
lemma qPrev_def (m q : ℕ) : qPrev m q = if q = 0 then 18 * m - 1 else q - 1 := rfl

/-- Cyclic successor in `Fin (18 * m)`. -/
def qNext (m q : ℕ) : ℕ := if q + 1 < 18 * m then q + 1 else 0

/-- Unfolding of `qNext`. -/
lemma qNext_def (m q : ℕ) : qNext m q = if q + 1 < 18 * m then q + 1 else 0 := rfl

/-- Bound `qPrev m q < 18 * m`. -/
lemma qPrev_lt {m q : ℕ} (hq : q < 18 * m) : qPrev m q < 18 * m := by
  unfold qPrev; split_ifs <;> omega

/-- Bound `qNext m q < 18 * m`. -/
lemma qNext_lt {m q : ℕ} (hm : 0 < m) : qNext m q < 18 * m := by unfold qNext; split_ifs <;> omega

/-- Inverse identity `qPrev m (qNext m q) = q`. -/
lemma qPrev_qNext {m q : ℕ} (hq : q < 18 * m) : qPrev m (qNext m q) = q := by
  by_cases h : q + 1 < 18 * m <;> [simp [qPrev, qNext, h]; (simp [qPrev, qNext, h]; omega)]

/-- Non-equality `qPrev m q ≠ q`. -/
lemma qPrev_ne {m q : ℕ} (hq : q < 18 * m) : qPrev m q ≠ q := by unfold qPrev; split_ifs <;> omega

/-- Non-equality `qNext m q ≠ q`. -/
lemma qNext_ne {m q : ℕ} (hq : q < 18 * m) : qNext m q ≠ q := by unfold qNext; split_ifs <;> omega

/-! ### Section 2: Gadget Triples and Well-Formedness -/

/-- The 10 triples of the core clause/splitter block for literal index `k' < 6 * m`. -/
def coreVarTriples (Φ : ThreeSATInstance) (k' : ℕ) : List ExactThreeCoverTriple :=
  let n := Φ.numVars; let m := Φ.clauses.length
  let h := k' / (3 * m); let k := k' % (3 * m); let v := clauseSlotVar Φ (k / 3) (k % 3)
  [ ⟨clT2 m (3 * h + 0) k, clT3 m (3 * h + 0) (k / 3), clPBar n m (3 * h + 0) k⟩,
    ⟨clT2 m (3 * h + 1) k, clT3 m (3 * h + 1) (k / 3), clPBar n m (3 * h + 1) k⟩,
    ⟨clT2 m (3 * h + 2) k, clT3 m (3 * h + 2) (k / 3), clPBar n m (3 * h + 2) k⟩,
    ⟨clPBar n m (3 * h + 0) k, clPBar n m (3 * h + 1) k, clPBar n m (3 * h + 2) k⟩,
    ⟨clT2 m (3 * h + 0) k, clS1 n m (3 * h + 0) k, clS2 n m (3 * h + 0) k⟩,
    ⟨clT2 m (3 * h + 1) k, clS1 n m (3 * h + 1) k, clS2 n m (3 * h + 1) k⟩,
    ⟨clT2 m (3 * h + 2) k, clS1 n m (3 * h + 2) k, clS2 n m (3 * h + 2) k⟩,
    ⟨clS1 n m (3 * h + 0) k, clS1 n m (3 * h + 1) k, clS1 n m (3 * h + 2) k⟩,
    ⟨clS2 n m (3 * h + 0) k, clS2 n m (3 * h + 1) k, clS2 n m (3 * h + 2) k⟩,
    ⟨clUD n m v (3 * k'), clUD n m v (3 * k' + 1), clUD n m v (3 * k' + 2)⟩ ]

/-- Unfolding of `coreVarTriples`. -/
lemma coreVarTriples_def (Φ : ThreeSATInstance) (k' : ℕ) :
    coreVarTriples Φ k' =
      (let n := Φ.numVars; let m := Φ.clauses.length
       let h := k' / (3 * m); let k := k' % (3 * m); let v := clauseSlotVar Φ (k / 3) (k % 3)
       [ ⟨clT2 m (3 * h + 0) k, clT3 m (3 * h + 0) (k / 3), clPBar n m (3 * h + 0) k⟩,
         ⟨clT2 m (3 * h + 1) k, clT3 m (3 * h + 1) (k / 3), clPBar n m (3 * h + 1) k⟩,
         ⟨clT2 m (3 * h + 2) k, clT3 m (3 * h + 2) (k / 3), clPBar n m (3 * h + 2) k⟩,
         ⟨clPBar n m (3 * h + 0) k, clPBar n m (3 * h + 1) k, clPBar n m (3 * h + 2) k⟩,
         ⟨clT2 m (3 * h + 0) k, clS1 n m (3 * h + 0) k, clS2 n m (3 * h + 0) k⟩,
         ⟨clT2 m (3 * h + 1) k, clS1 n m (3 * h + 1) k, clS2 n m (3 * h + 1) k⟩,
         ⟨clT2 m (3 * h + 2) k, clS1 n m (3 * h + 2) k, clS2 n m (3 * h + 2) k⟩,
         ⟨clS1 n m (3 * h + 0) k, clS1 n m (3 * h + 1) k, clS1 n m (3 * h + 2) k⟩,
         ⟨clS2 n m (3 * h + 0) k, clS2 n m (3 * h + 1) k, clS2 n m (3 * h + 2) k⟩,
         ⟨clUD n m v (3 * k'), clUD n m v (3 * k' + 1), clUD n m v (3 * k' + 2)⟩ ]) := rfl

/-- True-polarity variable-cycle triple for index `idx < n * (18 * m)`. -/
def tripleX (Φ : ThreeSATInstance) (idx : ℕ) : ExactThreeCoverTriple :=
  let n := Φ.numVars; let m := Φ.clauses.length
  let i := idx / (18 * m); let q := idx % (18 * m)
  let k' := q / 3; let c := q % 3; let h := k' / (3 * m); let k := k' % (3 * m)
  if i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = false then
    ⟨clT2 m (3 * h + c) k, clA m i q, clB n m i (qPrev m q)⟩
  else ⟨clA m i q, clB n m i (qPrev m q), clUD n m i q⟩

/-- Unfolding of `tripleX`. -/
lemma tripleX_def (Φ : ThreeSATInstance) (idx : ℕ) :
    tripleX Φ idx =
      (let n := Φ.numVars; let m := Φ.clauses.length
       let i := idx / (18 * m); let q := idx % (18 * m)
       let k' := q / 3; let c := q % 3; let h := k' / (3 * m); let k := k' % (3 * m)
       if i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = false then
         ⟨clT2 m (3 * h + c) k, clA m i q, clB n m i (qPrev m q)⟩
       else ⟨clA m i q, clB n m i (qPrev m q), clUD n m i q⟩) := rfl

/-- False-polarity variable-cycle triple for index `idx < n * (18 * m)`. -/
def tripleXBar (Φ : ThreeSATInstance) (idx : ℕ) : ExactThreeCoverTriple :=
  let n := Φ.numVars; let m := Φ.clauses.length
  let i := idx / (18 * m); let q := idx % (18 * m)
  let k' := q / 3; let c := q % 3; let h := k' / (3 * m); let k := k' % (3 * m)
  if i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = true then
    ⟨clT2 m (3 * h + c) k, clA m i q, clB n m i q⟩
  else ⟨clA m i q, clB n m i q, clUD n m i q⟩

/-- Unfolding of `tripleXBar`. -/
lemma tripleXBar_def (Φ : ThreeSATInstance) (idx : ℕ) :
    tripleXBar Φ idx =
      (let n := Φ.numVars; let m := Φ.clauses.length
       let i := idx / (18 * m); let q := idx % (18 * m)
       let k' := q / 3; let c := q % 3; let h := k' / (3 * m); let k := k' % (3 * m)
       if i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = true then
         ⟨clT2 m (3 * h + c) k, clA m i q, clB n m i q⟩
       else ⟨clA m i q, clB n m i q, clUD n m i q⟩) := rfl

/-- Variable-cycle pair `[tripleX Φ idx, tripleXBar Φ idx]`. -/
def xPairTriples (Φ : ThreeSATInstance) (idx : ℕ) : List ExactThreeCoverTriple :=
  [tripleX Φ idx, tripleXBar Φ idx]

/-- Unfolding of `xPairTriples`. -/
lemma xPairTriples_def (Φ : ThreeSATInstance) (idx : ℕ) :
    xPairTriples Φ idx = [tripleX Φ idx, tripleXBar Φ idx] := rfl

/-- Constant-0 supply gadget unit `s < cubicUnits n m` (11 triples covering 9 local elements
plus 6 supplied `z` elements `24 * m + 6 * s + rem`). -/
def unitVarTriples (n m s : ℕ) : List ExactThreeCoverTriple :=
  let cb := cubicSupBase n m + 9 * s; let z := fun rem ↦ 24 * m + 6 * s + rem
  [ ⟨cb + 0, cb + 3, cb + 6⟩, ⟨cb + 1, cb + 4, cb + 7⟩, ⟨cb + 2, cb + 5, cb + 8⟩,
    ⟨cb + 3, cb + 4, cb + 5⟩, ⟨cb + 3, cb + 4, cb + 5⟩,
    ⟨z 0, cb + 0, cb + 1⟩, ⟨z 1, cb + 0, cb + 2⟩, ⟨z 2, cb + 1, cb + 2⟩,
    ⟨z 3, cb + 6, cb + 7⟩, ⟨z 4, cb + 6, cb + 8⟩, ⟨z 5, cb + 7, cb + 8⟩ ]

/-- Unfolding of `unitVarTriples`. -/
lemma unitVarTriples_def (n m s : ℕ) :
    unitVarTriples n m s =
      (let cb := cubicSupBase n m + 9 * s; let z := fun rem ↦ 24 * m + 6 * s + rem
       [ ⟨cb + 0, cb + 3, cb + 6⟩, ⟨cb + 1, cb + 4, cb + 7⟩, ⟨cb + 2, cb + 5, cb + 8⟩,
         ⟨cb + 3, cb + 4, cb + 5⟩, ⟨cb + 3, cb + 4, cb + 5⟩,
         ⟨z 0, cb + 0, cb + 1⟩, ⟨z 1, cb + 0, cb + 2⟩, ⟨z 2, cb + 1, cb + 2⟩,
         ⟨z 3, cb + 6, cb + 7⟩, ⟨z 4, cb + 6, cb + 8⟩, ⟨z 5, cb + 7, cb + 8⟩ ]) := rfl

/-- Full list of triples in the Moore–Robson reduction for a non-empty `ThreeSATInstance`. -/
def cubicTriples (Φ : ThreeSATInstance) : List ExactThreeCoverTriple :=
  (List.range (6 * Φ.clauses.length)).flatMap (coreVarTriples Φ) ++
  (List.range (Φ.numVars * (18 * Φ.clauses.length))).flatMap (xPairTriples Φ) ++
  (List.range (cubicUnits Φ.numVars Φ.clauses.length)).flatMap
    (unitVarTriples Φ.numVars Φ.clauses.length)

/-- Unfolding of `cubicTriples`. -/
lemma cubicTriples_def (Φ : ThreeSATInstance) :
    cubicTriples Φ =
      (List.range (6 * Φ.clauses.length)).flatMap (coreVarTriples Φ) ++
      (List.range (Φ.numVars * (18 * Φ.clauses.length))).flatMap (xPairTriples Φ) ++
      (List.range (cubicUnits Φ.numVars Φ.clauses.length)).flatMap
        (unitVarTriples Φ.numVars Φ.clauses.length) := rfl

end CubicX3CGadget

open CubicX3CGadget

/-- Polynomial-time many-one reduction `threeSATToCubicX3C : ThreeSATInstance →
ExactThreeCoverInstance` mapping any 3-SAT formula `Φ` to a non-empty `IsCubic` X3C instance
via a 6-copy constant-0-supplied hypergraph dual of Cubic Monotone 1-in-3 SAT. -/
def threeSATToCubicX3C (Φ : ThreeSATInstance) : ExactThreeCoverInstance :=
  if Φ.clauses.length = 0 then yesWitnessCubicX3C
  else ⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩

/-- Definitional unfolding of `Computability.threeSATToCubicX3C`. -/
lemma threeSATToCubicX3C_def (Φ : ThreeSATInstance) :
    threeSATToCubicX3C Φ = if Φ.clauses.length = 0 then yesWitnessCubicX3C
      else ⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩ := by rfl

/-- On a 3-SAT formula with zero clauses, `threeSATToCubicX3C Φ` equals `yesWitnessCubicX3C`. -/
theorem threeSATToCubicX3C_of_clauses_eq_zero {Φ : ThreeSATInstance}
    (hm : Φ.clauses.length = 0) : threeSATToCubicX3C Φ = yesWitnessCubicX3C := by
  simp [threeSATToCubicX3C_def, hm]

/-- On a non-empty 3-SAT formula, `threeSATToCubicX3C Φ` equals the explicit gadget instance. -/
theorem threeSATToCubicX3C_of_clauses_pos {Φ : ThreeSATInstance}
    (hm : Φ.clauses.length ≠ 0) :
    threeSATToCubicX3C Φ = ⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩ := by
  simp [threeSATToCubicX3C_def, hm]

namespace CubicX3CGadget

@[simp] lemma coreVarTriples_length (Φ : ThreeSATInstance) (k' : ℕ) :
    (coreVarTriples Φ k').length = 10 := rfl

@[simp] lemma xPairTriples_length (Φ : ThreeSATInstance) (idx : ℕ) :
    (xPairTriples Φ idx).length = 2 := rfl

@[simp] lemma unitVarTriples_length (n m s : ℕ) :
    (unitVarTriples n m s).length = 11 := rfl

private lemma cubicTriples_sublens (Φ : ThreeSATInstance) :
    ((List.range (6 * Φ.clauses.length)).flatMap (coreVarTriples Φ)).length =
      60 * Φ.clauses.length ∧
    ((List.range (Φ.numVars * (18 * Φ.clauses.length))).flatMap (xPairTriples Φ)).length =
      36 * (Φ.numVars * Φ.clauses.length) ∧
    ((List.range (cubicUnits Φ.numVars Φ.clauses.length)).flatMap
      (unitVarTriples Φ.numVars Φ.clauses.length)).length =
      11 * cubicUnits Φ.numVars Φ.clauses.length :=
  ⟨by rw [length_flatMap_const _ 10 _ fun _ ↦ rfl, List.length_range]; ring,
   by rw [length_flatMap_const _ 2 _ fun _ ↦ rfl, List.length_range]; ring,
   by rw [length_flatMap_const _ 11 _ fun _ ↦ rfl, List.length_range]; ring⟩

/-- Total number of triples in `cubicTriples Φ` equals `cubicNumElts Φ.numVars Φ.clauses.length`. -/
@[simp] lemma cubicTriples_length (Φ : ThreeSATInstance) :
    (cubicTriples Φ).length = cubicNumElts Φ.numVars Φ.clauses.length := by
  obtain ⟨hC, hX, hU⟩ := cubicTriples_sublens Φ
  simp only [cubicTriples, List.length_append, hC, hX, hU]
  unfold cubicNumElts cubicSupBase cubicUnits; ring

end CubicX3CGadget

/-- For any 3-SAT instance `Φ`, `threeSATToCubicX3C Φ` has at least one triple. -/
theorem threeSATToCubicX3C_triples_pos (Φ : ThreeSATInstance) :
    1 ≤ (threeSATToCubicX3C Φ).triples.length := by
  by_cases hm : Φ.clauses.length = 0
  · rw [threeSATToCubicX3C_of_clauses_eq_zero hm, yesWitnessCubicX3C_def]; decide
  · rw [threeSATToCubicX3C_of_clauses_pos hm, cubicTriples_length, cubicNumElts_def,
      cubicSupBase_def]
    omega

namespace CubicX3CGadget

private lemma wf_mk {a b c N : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < N) :
    ExactThreeCoverTriple.WellFormed N ⟨a, b, c⟩ := ⟨h1, h2, h3⟩

private lemma coreVarTriples_wf {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) {k' : ℕ}
    (hk' : k' < 6 * Φ.clauses.length) :
    ∀ t ∈ coreVarTriples Φ k', t.WellFormed (cubicNumElts Φ.numVars Φ.clauses.length) := by
  let n := Φ.numVars; let m := Φ.clauses.length
  let h := k' / (3 * m); let k := k' % (3 * m); let v := clauseSlotVar Φ (k / 3) (k % 3)
  have hh : h < 2 := div_lt_of_lt_mul' (by omega)
  have hk : k < 3 * m := Nat.mod_lt _ (by omega)
  have hv := clauseSlotVar_lt (by omega : k / 3 < m) (k % 3)
  have hSup : 60 * m + 54 * (n * m) ≤ cubicNumElts n m ∧
      cubicSupBase n m ≤ cubicNumElts n m :=
    ⟨by unfold cubicNumElts cubicSupBase; omega, by unfold cubicNumElts; omega⟩
  have hwA : ∀ c < 3, ExactThreeCoverTriple.WellFormed (cubicNumElts n m)
      ⟨clT2 m (3 * h + c) k, clT3 m (3 * h + c) (k / 3), clPBar n m (3 * h + c) k⟩ := fun c hc ↦
    have := clT2_lt (m := m) (c := 3 * h + c) (by omega) hk
    have := clT3_range (m := m) (c := 3 * h + c) (j := k / 3) (by omega) (by omega)
    have := clPBar_range (n := n) (m := m) (c := 3 * h + c) (k := k) (by omega) hk
    wf_mk (by omega) (by omega) (by omega)
  have hwB : ∀ c < 3, ExactThreeCoverTriple.WellFormed (cubicNumElts n m)
      ⟨clT2 m (3 * h + c) k, clS1 n m (3 * h + c) k, clS2 n m (3 * h + c) k⟩ := fun c hc ↦
    have := clT2_lt (m := m) (c := 3 * h + c) (by omega) hk
    have := clS1_range (n := n) (m := m) (c := 3 * h + c) (k := k) (by omega) hk
    have := clS2_range (n := n) (m := m) (c := 3 * h + c) (k := k) (by omega) hk
    wf_mk (by omega) (by omega) (by omega)
  have hS01 := Nat.mul_lt_mul_of_pos_right
    (by omega : 3 * h + 0 < 3 * h + 1) (by omega : 0 < 3 * m)
  have hS12 := Nat.mul_lt_mul_of_pos_right
    (by omega : 3 * h + 1 < 3 * h + 2) (by omega : 0 < 3 * m)
  have hcP2 := (clPBar_range (n := n) (m := m) (c := 3 * h + 2) (k := k) (by omega) hk).2
  have hcS12 := (clS1_range (n := n) (m := m) (c := 3 * h + 2) (k := k) (by omega) hk).2
  have hcS22 := (clS2_range (n := n) (m := m) (c := 3 * h + 2) (k := k) (by omega) hk).2
  have hu2 := clUD_range hv (by omega : 3 * k' + 2 < 18 * m)
  dsimp only [n, m, h, k, v] at hSup hS01 hS12 hcP2 hcS12 hcS22 hu2
  intro t ht; simp only [coreVarTriples, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact hwA 0 (by omega) | exact hwA 1 (by omega) | exact hwA 2 (by omega)
    | exact hwB 0 (by omega) | exact hwB 1 (by omega) | exact hwB 2 (by omega)
    | exact wf_mk (by unfold clPBar; omega) (by unfold clPBar; omega) (by omega)
    | exact wf_mk (by unfold clS1; omega) (by unfold clS1; omega) (by omega)
    | exact wf_mk (by unfold clS2; omega) (by unfold clS2; omega) (by omega)
    | exact wf_mk (clUD_lt_clUD (by omega)) (clUD_lt_clUD (by omega)) (by omega)

/-- Every triple in `cubicTriples Φ` is well-formed over
`cubicNumElts Φ.numVars Φ.clauses.length`. -/
lemma cubicTriples_wellFormed {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    ∀ t ∈ cubicTriples Φ, t.WellFormed (cubicNumElts Φ.numVars Φ.clauses.length) := by
  obtain ⟨hK6, hSK, _, _, h24S, hSN⟩ := cubicBounds Φ.numVars Φ.clauses.length
  intro t ht; simp only [cubicTriples, List.mem_append, List.mem_flatMap, List.mem_range,
    or_assoc] at ht
  rcases ht with ⟨k', hk', htk⟩ | ⟨idx, hidx, htx⟩ | ⟨s, hs, htu⟩
  · exact coreVarTriples_wf hm hk' t htk
  · have hi := div_lt_of_lt_mul' hidx
    have hq := Nat.mod_lt idx (by omega : 0 < 18 * Φ.clauses.length)
    have hh : (idx % (18 * Φ.clauses.length) / 3) / (3 * Φ.clauses.length) < 2 :=
      div_lt_of_lt_mul' (by omega)
    have h1 := clT2_lt (m := Φ.clauses.length)
      (c := 3 * ((idx % (18 * Φ.clauses.length) / 3) / (3 * Φ.clauses.length)) +
        idx % (18 * Φ.clauses.length) % 3)
      (k := (idx % (18 * Φ.clauses.length) / 3) % (3 * Φ.clauses.length))
      (by omega) (Nat.mod_lt _ (by omega))
    have := clA_range (n := Φ.numVars) hi hq; have := clB_range hi (qPrev_lt hq)
    have := clB_range hi hq; have := clUD_range hi hq
    simp only [xPairTriples, List.mem_cons, List.not_mem_nil, or_false] at htx
    rcases htx with rfl | rfl <;> [unfold tripleX; unfold tripleXBar] <;> dsimp only <;>
      split_ifs <;> exact wf_mk (by omega) (by omega) (by omega)
  · simp only [unitVarTriples, List.mem_cons, List.not_mem_nil, or_false] at htu
    have hN : cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + 9 ≤
        cubicNumElts Φ.numVars Φ.clauses.length := by
      unfold cubicNumElts
      have := Nat.mul_le_mul_left 9 (by omega : s + 1 ≤ cubicUnits Φ.numVars Φ.clauses.length)
      omega
    have hz : 24 * Φ.clauses.length + 6 * s + 5 < cubicSupBase Φ.numVars Φ.clauses.length := by
      omega
    rcases htu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact wf_mk (by omega) (by omega) (by omega)

/-- Indexed lookup into the core clause/splitter block of `cubicTriples Φ`. -/
lemma getElem_core {Φ : ThreeSATInstance} {k' t : ℕ}
    (hk' : k' < 6 * Φ.clauses.length) (ht : t < 10)
    (hL : 10 * k' + t < (cubicTriples Φ).length) :
    (cubicTriples Φ)[10 * k' + t]'hL = (coreVarTriples Φ k')[t]'ht := by
  obtain ⟨hC, _⟩ := cubicTriples_sublens Φ; simp only [cubicTriples] at hL ⊢
  rw [List.getElem_append_left (by simp only [List.length_append, hC]; omega),
    List.getElem_append_left (by rw [hC]; omega)]
  exact getElem_of_getElem? (by rw [hC]; omega) (by
    rw [show 10 * k' + t = k' * 10 + t by omega]
    exact getElem?_flatMap_range _ 10 (coreVarTriples Φ) (fun _ ↦ rfl) k' t hk' ht)

/-- Indexed lookup into the variable-pair cycle block of `cubicTriples Φ`. -/
lemma getElem_xPair {Φ : ThreeSATInstance} {idx b : ℕ}
    (hidx : idx < Φ.numVars * (18 * Φ.clauses.length)) (hb : b < 2)
    (hL : offX Φ.clauses.length + (2 * idx + b) < (cubicTriples Φ).length) :
    (cubicTriples Φ)[offX Φ.clauses.length + (2 * idx + b)]'hL =
      (xPairTriples Φ idx)[b]'hb := by
  obtain ⟨hC, hX, _⟩ := cubicTriples_sublens Φ
  have hnm : Φ.numVars * (18 * Φ.clauses.length) = 18 * (Φ.numVars * Φ.clauses.length) := by
    ring
  have hlt := mul_add_lt hidx hb; simp only [cubicTriples] at hL ⊢
  rw [List.getElem_append_left (by simp only [List.length_append, hC, hX]; unfold offX; omega),
    List.getElem_append_right (by rw [hC]; unfold offX; omega)]
  exact getElem_of_getElem? (by rw [hX, hC]; unfold offX; omega) (by
    rw [show offX Φ.clauses.length + (2 * idx + b) - _ = idx * 2 + b by
      rw [hC]; unfold offX; omega]
    exact getElem?_flatMap_range _ 2 (xPairTriples Φ) (fun _ ↦ rfl) idx b hidx hb)

/-- Bound showing `xIdx Φ.clauses.length i q b < (cubicTriples Φ).length`. -/
lemma xIdx_lt_cubicTriples {Φ : ThreeSATInstance} {i q b : ℕ}
    (hi : i < Φ.numVars) (hq : q < 18 * Φ.clauses.length) (hb : b < 2) :
    xIdx Φ.clauses.length i q b < (cubicTriples Φ).length := by
  have hB := cubicBounds Φ.numVars Φ.clauses.length; have hlen := cubicTriples_length Φ
  have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this
  unfold xIdx; omega

/-- Indexed lookup directly at `xIdx Φ.clauses.length i q b` in `cubicTriples Φ`. -/
lemma getElem_xIdx {Φ : ThreeSATInstance} {i q b : ℕ}
    (hi : i < Φ.numVars) (hq : q < 18 * Φ.clauses.length) (hb : b < 2)
    (hL : xIdx Φ.clauses.length i q b < (cubicTriples Φ).length) :
    (cubicTriples Φ)[xIdx Φ.clauses.length i q b]'hL =
      (xPairTriples Φ (i * (18 * Φ.clauses.length) + q))[b]'hb :=
  getElem_xPair (mul_add_lt hi hq) hb hL

/-- Indexed lookup into the constant-0 supply unit block of `cubicTriples Φ`. -/
lemma getElem_unit {Φ : ThreeSATInstance} {s r : ℕ}
    (hs : s < cubicUnits Φ.numVars Φ.clauses.length) (hr : r < 11)
    (hL : offUnit Φ.numVars Φ.clauses.length + (11 * s + r) < (cubicTriples Φ).length) :
    (cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length + (11 * s + r)]'hL =
      (unitVarTriples Φ.numVars Φ.clauses.length s)[r]'hr := by
  obtain ⟨hC, hX, hU⟩ := cubicTriples_sublens Φ; have hsr := mul_add_lt hs hr
  simp only [cubicTriples] at hL ⊢
  rw [List.getElem_append_right
    (by simp only [List.length_append, hC, hX]; unfold offUnit; omega)]
  exact getElem_of_getElem?
    (by rw [hU]; simp only [List.length_append, hC, hX]; unfold offUnit; omega)
    (by
      rw [show offUnit Φ.numVars Φ.clauses.length + (11 * s + r) - _ = s * 11 + r by
        simp only [List.length_append, hC, hX]; unfold offUnit; omega]
      exact getElem?_flatMap_range _ 11 (unitVarTriples Φ.numVars Φ.clauses.length)
        (fun _ ↦ rfl) s r hs hr)

/-! ### Section 3: Witness Assignment and Proof of Cubic Regularity -/

/-- Triple index holding the forced-false supply copy of element `24 * m + p`. -/
def supplyZOwner (n m p : ℕ) : ℕ := offUnit n m + (11 * (p / 6) + (5 + p % 6))

/-- Unfolding of `supplyZOwner`. -/
lemma supplyZOwner_def (n m p : ℕ) :
    supplyZOwner n m p = offUnit n m + (11 * (p / 6) + (5 + p % 6)) := rfl

private lemma supplyZOwner_spec {Φ : ThreeSATInstance} {p : ℕ}
    (hp : p < cubicK Φ.numVars Φ.clauses.length) :
    offUnit Φ.numVars Φ.clauses.length ≤ supplyZOwner Φ.numVars Φ.clauses.length p ∧
      supplyZOwner Φ.numVars Φ.clauses.length p < (cubicTriples Φ).length ∧
      ∀ hL : supplyZOwner Φ.numVars Φ.clauses.length p < (cubicTriples Φ).length,
        24 * Φ.clauses.length + p =
          ((cubicTriples Φ)[supplyZOwner Φ.numVars Φ.clauses.length p]'hL).a₁ := by
  obtain ⟨hK6, _, _, hON, _⟩ := cubicBounds Φ.numVars Φ.clauses.length
  let s := p / 6; let rem := p % 6; have hdiv := Nat.div_add_mod p 6
  have hs : s < cubicUnits Φ.numVars Φ.clauses.length := by omega
  have hrem : rem < 6 := Nat.mod_lt p (by omega); have hlen := cubicTriples_length Φ
  refine ⟨by unfold supplyZOwner; omega, by unfold supplyZOwner; omega, fun hL ↦ ?_⟩
  have hL' : offUnit Φ.numVars Φ.clauses.length + (11 * s + (5 + rem)) <
      (cubicTriples Φ).length := hL
  change 24 * Φ.clauses.length + p =
    ((cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length + (11 * s + (5 + rem))]'hL').a₁
  rw [getElem_unit hs (by omega) hL']
  rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5) with
    h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0, unitVarTriples] <;> omega

/-- Triple indices inside a single constant-0 supply unit containing grid cell `t < 9`. -/
def unitRow (vBase t : ℕ) : ℕ × ℕ × ℕ :=
  if t = 0 then (vBase + 0, vBase + 5, vBase + 6)
  else if t = 1 then (vBase + 1, vBase + 5, vBase + 7)
  else if t = 2 then (vBase + 2, vBase + 6, vBase + 7)
  else if t = 3 then (vBase + 0, vBase + 3, vBase + 4)
  else if t = 4 then (vBase + 1, vBase + 3, vBase + 4)
  else if t = 5 then (vBase + 2, vBase + 3, vBase + 4)
  else if t = 6 then (vBase + 0, vBase + 8, vBase + 9)
  else if t = 7 then (vBase + 1, vBase + 8, vBase + 10)
  else (vBase + 2, vBase + 9, vBase + 10)

/-- Unfolding of `unitRow`. -/
lemma unitRow_def (vBase t : ℕ) :
    unitRow vBase t =
      (if t = 0 then (vBase + 0, vBase + 5, vBase + 6)
       else if t = 1 then (vBase + 1, vBase + 5, vBase + 7)
       else if t = 2 then (vBase + 2, vBase + 6, vBase + 7)
       else if t = 3 then (vBase + 0, vBase + 3, vBase + 4)
       else if t = 4 then (vBase + 1, vBase + 3, vBase + 4)
       else if t = 5 then (vBase + 2, vBase + 3, vBase + 4)
       else if t = 6 then (vBase + 0, vBase + 8, vBase + 9)
       else if t = 7 then (vBase + 1, vBase + 8, vBase + 10)
       else (vBase + 2, vBase + 9, vBase + 10)) := rfl

/-- The three distinct triple indices containing universe element `x` in `cubicTriples Φ`. -/
def clauseWitnessIndices (Φ : ThreeSATInstance) (x : ℕ) : ℕ × ℕ × ℕ :=
  let n := Φ.numVars; let m := Φ.clauses.length
  if x < 24 * m then
    if x < 18 * m then
      let c' := x / (3 * m); let k := x % (3 * m); let h := c' / 3; let c := c' % 3
      let k' := h * (3 * m) + k; let q := 3 * k' + c
      let v := clauseSlotVar Φ (k / 3) (k % 3)
      let b := if clauseSlotPol Φ (k / 3) (k % 3) then 1 else 0
      (10 * k' + c, 10 * k' + (4 + c), xIdx m v q b)
    else
      let d := x - 18 * m; let c' := d / m; let j := d % m; let h := c' / 3; let c := c' % 3
      (10 * (h * (3 * m) + 3 * j) + c, 10 * (h * (3 * m) + (3 * j + 1)) + c,
       10 * (h * (3 * m) + (3 * j + 2)) + c)
  else if x < cubicSupBase n m then
    let p := x - 24 * m; let j2 := supplyZOwner n m p
    if p < 18 * (n * m) then (offX m + (2 * p + 0), offX m + (2 * p + 1), j2)
    else if p < 36 * (n * m) then
      let p' := p - 18 * (n * m); let i := p' / (18 * m); let q := p' % (18 * m)
      (xIdx m i (qNext m q) 0, offX m + (2 * p' + 1), j2)
    else if p < 54 * (n * m) then
      let p' := p - 36 * (n * m); let i := p' / (18 * m); let q := p' % (18 * m)
      let k' := q / 3; let k := k' % (3 * m)
      if i ≠ clauseSlotVar Φ (k / 3) (k % 3) then
        (offX m + (2 * p' + 0), offX m + (2 * p' + 1), j2)
      else (10 * k' + 9, offX m + (2 * p' + if clauseSlotPol Φ (k / 3) (k % 3) then 0 else 1), j2)
    else
      let q' := p - 54 * (n * m); let blk := q' / (18 * m); let p' := q' % (18 * m)
      let c' := p' / (3 * m); let k := p' % (3 * m); let k' := (c' / 3) * (3 * m) + k
      let c := c' % 3
      if blk = 0 then (10 * k' + c, 10 * k' + 3, j2)
      else (10 * k' + (4 + c), 10 * k' + (if blk = 1 then 7 else 8), j2)
  else
    let d := x - cubicSupBase n m
    unitRow (offUnit n m + 11 * (d / 9)) (d % 9)

private abbrev WitnessOk (Φ : ThreeSATInstance)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length)) (w : ℕ × ℕ × ℕ) : Prop :=
  let L := cubicTriples Φ
  ∃ (h0 : w.1 < L.length) (h1 : w.2.1 < L.length) (h2 : w.2.2 < L.length),
    w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2 ∧
    x ∈ (L[w.1]'h0).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) ∧
    x ∈ (L[w.2.1]'h1).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) ∧
    x ∈ (L[w.2.2]'h2).toFinset (cubicNumElts Φ.numVars Φ.clauses.length)

/-- Helper converting disjunction of coordinate equalities into membership in `t.toFinset N`. -/
lemma mem_fin_of_coords {N : ℕ} {x : Fin N} {t : ExactThreeCoverTriple}
    (h : x.val = t.a₁ ∨ x.val = t.a₂ ∨ x.val = t.a₃) : x ∈ t.toFinset N :=
  ExactThreeCoverTriple.mem_toFinset_iff.mpr h

private lemma mem_cubic_core {Φ : ThreeSATInstance} (k' t : ℕ)
    (hk' : k' < 6 * Φ.clauses.length) (ht : t < (coreVarTriples Φ k').length)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length))
    (hx : let u := (coreVarTriples Φ k')[t]'ht; x.val = u.a₁ ∨ x.val = u.a₂ ∨ x.val = u.a₃) :
    ∃ hL : 10 * k' + t < (cubicTriples Φ).length,
      x ∈ ((cubicTriples Φ)[10 * k' + t]'hL).toFinset
        (cubicNumElts Φ.numVars Φ.clauses.length) := by
  obtain ⟨_, _, hOX, hON, _⟩ := cubicBounds Φ.numVars Φ.clauses.length
  have hlen := cubicTriples_length Φ
  have ht10 : t < 10 := by simpa [coreVarTriples] using ht
  refine ⟨by unfold offX at hOX; omega, ?_⟩
  rw [getElem_core hk' ht10]; exact mem_fin_of_coords hx

private lemma mem_cubic_xPair {Φ : ThreeSATInstance} (idx b : ℕ)
    (hidx : idx < Φ.numVars * (18 * Φ.clauses.length)) (hb : b < 2)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length))
    (hx : let u := (xPairTriples Φ idx)[b]'hb; x.val = u.a₁ ∨ x.val = u.a₂ ∨ x.val = u.a₃) :
    ∃ hL : offX Φ.clauses.length + (2 * idx + b) < (cubicTriples Φ).length,
      x ∈ ((cubicTriples Φ)[offX Φ.clauses.length + (2 * idx + b)]'hL).toFinset
        (cubicNumElts Φ.numVars Φ.clauses.length) := by
  obtain ⟨_, _, hOX, hON, _⟩ := cubicBounds Φ.numVars Φ.clauses.length
  have hlen := cubicTriples_length Φ
  have hnm : Φ.numVars * (18 * Φ.clauses.length) = 18 * (Φ.numVars * Φ.clauses.length) := by
    ring
  refine ⟨by omega, ?_⟩; rw [getElem_xPair hidx hb]; exact mem_fin_of_coords hx

/-- Coordinate equations for `tripleX Φ (i * (18 * m) + q)`. -/
lemma tripleX_a (Φ : ThreeSATInstance) {i q : ℕ} (hq : q < 18 * Φ.clauses.length) :
    let k' := q / 3; let k := k' % (3 * Φ.clauses.length); let h := k' / (3 * Φ.clauses.length)
    let t := tripleX Φ (i * (18 * Φ.clauses.length) + q)
    (t.a₁ = clA Φ.clauses.length i q ∨ t.a₂ = clA Φ.clauses.length i q) ∧
    (t.a₂ = clB Φ.numVars Φ.clauses.length i (qPrev Φ.clauses.length q) ∨
     t.a₃ = clB Φ.numVars Φ.clauses.length i (qPrev Φ.clauses.length q)) ∧
    ((i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = false) →
      t.a₁ = clT2 Φ.clauses.length (3 * h + q % 3) k) ∧
    (¬(i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = false) →
      t.a₃ = clUD Φ.numVars Φ.clauses.length i q) := by
  obtain ⟨hd, hm'⟩ := add_mul_div_mod_lt (i := i) hq
  dsimp only; unfold tripleX; dsimp only; rw [hd, hm']; split_ifs with h
  · exact ⟨Or.inr rfl, Or.inr rfl, fun _ ↦ rfl, fun h' ↦ absurd h h'⟩
  · exact ⟨Or.inl rfl, Or.inl rfl, fun h' ↦ absurd h' h, fun _ ↦ rfl⟩

/-- Coordinate equations for `tripleXBar Φ (i * (18 * m) + q)`. -/
lemma tripleXBar_a (Φ : ThreeSATInstance) {i q : ℕ} (hq : q < 18 * Φ.clauses.length) :
    let k' := q / 3; let k := k' % (3 * Φ.clauses.length); let h := k' / (3 * Φ.clauses.length)
    let t := tripleXBar Φ (i * (18 * Φ.clauses.length) + q)
    (t.a₁ = clA Φ.clauses.length i q ∨ t.a₂ = clA Φ.clauses.length i q) ∧
    (t.a₂ = clB Φ.numVars Φ.clauses.length i q ∨ t.a₃ = clB Φ.numVars Φ.clauses.length i q) ∧
    ((i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = true) →
      t.a₁ = clT2 Φ.clauses.length (3 * h + q % 3) k) ∧
    (¬(i = clauseSlotVar Φ (k / 3) (k % 3) ∧ clauseSlotPol Φ (k / 3) (k % 3) = true) →
      t.a₃ = clUD Φ.numVars Φ.clauses.length i q) := by
  obtain ⟨hd, hm'⟩ := add_mul_div_mod_lt (i := i) hq
  dsimp only; unfold tripleXBar; dsimp only; rw [hd, hm']; split_ifs with h
  · exact ⟨Or.inr rfl, Or.inr rfl, fun _ ↦ rfl, fun h' ↦ absurd h h'⟩
  · exact ⟨Or.inl rfl, Or.inl rfl, fun h' ↦ absurd h' h, fun _ ↦ rfl⟩

/-- Coordinate incidences in `coreVarTriples Φ (h * (3 * m) + k)` for `c < 3`. -/
lemma core_c_hit (Φ : ThreeSATInstance) {h c k : ℕ} (hc : c < 3)
    (hk : k < 3 * Φ.clauses.length) :
    let L := coreVarTriples Φ (h * (3 * Φ.clauses.length) + k)
    have hc10 : c < L.length := by simp only [L, coreVarTriples, List.length_cons]; omega
    have h4c : 4 + c < L.length := by simp only [L, coreVarTriples, List.length_cons]; omega
    have h3 : 3 < L.length := by simp only [L, coreVarTriples, List.length_cons]; omega
    have h7 : 7 < L.length := by simp only [L, coreVarTriples, List.length_cons]; omega
    have h8 : 8 < L.length := by simp only [L, coreVarTriples, List.length_cons]; omega
    (L[c]'hc10).a₁ = clT2 Φ.clauses.length (3 * h + c) k ∧
    (L[4 + c]'h4c).a₁ = clT2 Φ.clauses.length (3 * h + c) k ∧
    (L[c]'hc10).a₂ = clT3 Φ.clauses.length (3 * h + c) (k / 3) ∧
    (L[c]'hc10).a₃ = clPBar Φ.numVars Φ.clauses.length (3 * h + c) k ∧
    (clPBar Φ.numVars Φ.clauses.length (3 * h + c) k = (L[3]'h3).a₁ ∨
     clPBar Φ.numVars Φ.clauses.length (3 * h + c) k = (L[3]'h3).a₂ ∨
     clPBar Φ.numVars Φ.clauses.length (3 * h + c) k = (L[3]'h3).a₃) ∧
    (L[4 + c]'h4c).a₂ = clS1 Φ.numVars Φ.clauses.length (3 * h + c) k ∧
    (clS1 Φ.numVars Φ.clauses.length (3 * h + c) k = (L[7]'h7).a₁ ∨
     clS1 Φ.numVars Φ.clauses.length (3 * h + c) k = (L[7]'h7).a₂ ∨
     clS1 Φ.numVars Φ.clauses.length (3 * h + c) k = (L[7]'h7).a₃) ∧
    (L[4 + c]'h4c).a₃ = clS2 Φ.numVars Φ.clauses.length (3 * h + c) k ∧
    (clS2 Φ.numVars Φ.clauses.length (3 * h + c) k = (L[8]'h8).a₁ ∨
     clS2 Φ.numVars Φ.clauses.length (3 * h + c) k = (L[8]'h8).a₂ ∨
     clS2 Φ.numVars Φ.clauses.length (3 * h + c) k = (L[8]'h8).a₃) := by
  have hdm := add_mul_div_mod_lt (i := h) hk
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    simp [coreVarTriples, hdm.1, hdm.2]

private lemma mk_witness {Φ : ThreeSATInstance}
    {x : Fin (cubicNumElts Φ.numVars Φ.clauses.length)} {j0 j1 j2 : ℕ} (w : ℕ × ℕ × ℕ)
    (hw : w = (j0, j1, j2))
    (m0 : ∃ h0 : j0 < (cubicTriples Φ).length,
      x ∈ ((cubicTriples Φ)[j0]'h0).toFinset (cubicNumElts Φ.numVars Φ.clauses.length))
    (m1 : ∃ h1 : j1 < (cubicTriples Φ).length,
      x ∈ ((cubicTriples Φ)[j1]'h1).toFinset (cubicNumElts Φ.numVars Φ.clauses.length))
    (m2 : ∃ h2 : j2 < (cubicTriples Φ).length,
      x ∈ ((cubicTriples Φ)[j2]'h2).toFinset (cubicNumElts Φ.numVars Φ.clauses.length))
    (d01 : j0 ≠ j1) (d02 : j0 ≠ j2) (d12 : j1 ≠ j2) : WitnessOk Φ x w := by
  subst hw; exact ⟨m0.1, m1.1, m2.1, d01, d02, d12, m0.2, m1.2, m2.2⟩

/-- Evaluation of `clauseWitnessIndices` at `clT2 m (3 * h + c) k`. -/
lemma cw_clT2 (Φ : ThreeSATInstance) {h c k : ℕ}
    (hh : h < 2) (hc : c < 3) (hk : k < 3 * Φ.clauses.length) :
    let m := Φ.clauses.length; let k' := h * (3 * m) + k; let q := 3 * k' + c
    let v := clauseSlotVar Φ (k / 3) (k % 3)
    let b := if clauseSlotPol Φ (k / 3) (k % 3) then 1 else 0
    clauseWitnessIndices Φ (clT2 m (3 * h + c) k) =
      (10 * k' + c, 10 * k' + (4 + c), xIdx m v q b) := by
  dsimp only
  have h18 := clT2_lt (m := Φ.clauses.length) (c := 3 * h + c) (by omega) hk
  have hd1 := add_mul_div_mod_lt (i := 3 * h + c) hk
  have hd2 := add_mul_div_mod_lt (i := h) hc; rw [Nat.mul_comm h 3] at hd2
  unfold clauseWitnessIndices; rw [ite_T (by omega), ite_T h18]; dsimp only
  unfold clT2; rw [hd1.1, hd1.2, hd2.1, hd2.2]

/-- Evaluation of `clauseWitnessIndices` at `clT3 m (3 * h + c) j`. -/
lemma cw_clT3 (Φ : ThreeSATInstance) {h c j : ℕ}
    (hh : h < 2) (hc : c < 3) (hj : j < Φ.clauses.length) :
    let m := Φ.clauses.length
    clauseWitnessIndices Φ (clT3 m (3 * h + c) j) =
      (10 * (h * (3 * m) + 3 * j) + c, 10 * (h * (3 * m) + (3 * j + 1)) + c,
       10 * (h * (3 * m) + (3 * j + 2)) + c) := by
  dsimp only
  have hr := clT3_range (m := Φ.clauses.length) (c := 3 * h + c) (by omega) hj
  have hs : clT3 Φ.clauses.length (3 * h + c) j - 18 * Φ.clauses.length =
      (3 * h + c) * Φ.clauses.length + j := by unfold clT3; omega
  have hd1 := add_mul_div_mod_lt (i := 3 * h + c) hj
  have hd2 := add_mul_div_mod_lt (i := h) hc; rw [Nat.mul_comm h 3] at hd2
  unfold clauseWitnessIndices; rw [ite_T hr.2, ite_F (by omega)]; dsimp only
  rw [hs, hd1.1, hd1.2, hd2.1, hd2.2]

/-- Evaluation of `clauseWitnessIndices` at `clA m i q`. -/
lemma cw_clA (Φ : ThreeSATInstance) {i q : ℕ}
    (hi : i < Φ.numVars) (hq : q < 18 * Φ.clauses.length) :
    let n := Φ.numVars; let m := Φ.clauses.length
    clauseWitnessIndices Φ (clA m i q) =
      (xIdx m i q 0, xIdx m i q 1, supplyZOwner n m (i * (18 * m) + q)) := by
  dsimp only
  have hr := clA_range (n := Φ.numVars) hi hq
  have hs := (cubicBounds Φ.numVars Φ.clauses.length).2.2.2.2.1
  have hp : i * (18 * Φ.clauses.length) + q < 18 * (Φ.numVars * Φ.clauses.length) := by
    have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this; exact this
  unfold clauseWitnessIndices
  rw [ite_F (by omega), ite_T (by unfold clA at *; omega)]; dsimp only
  rw [ite_T (by unfold clA; omega)]
  rw [show clA Φ.clauses.length i q - 24 * Φ.clauses.length =
    i * (18 * Φ.clauses.length) + q by unfold clA; omega]
  simp [xIdx]

/-- Evaluation of `clauseWitnessIndices` at `clB n m i q`. -/
lemma cw_clB (Φ : ThreeSATInstance) {i q : ℕ}
    (hi : i < Φ.numVars) (hq : q < 18 * Φ.clauses.length) :
    let n := Φ.numVars; let m := Φ.clauses.length
    clauseWitnessIndices Φ (clB n m i q) =
      (xIdx m i (qNext m q) 0, xIdx m i q 1,
       supplyZOwner n m (18 * (n * m) + (i * (18 * m) + q))) := by
  dsimp only
  have hr := clB_range (n := Φ.numVars) hi hq
  have hs := (cubicBounds Φ.numVars Φ.clauses.length).2.2.2.2.1
  have hp : i * (18 * Φ.clauses.length) + q < 18 * (Φ.numVars * Φ.clauses.length) := by
    have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this; exact this
  have hd := add_mul_div_mod_lt (i := i) hq
  unfold clauseWitnessIndices
  rw [ite_F (by omega), ite_T (by unfold clB at *; omega)]; dsimp only
  rw [ite_F (by unfold clB; omega), ite_T (by unfold clB; omega)]
  rw [show clB Φ.numVars Φ.clauses.length i q - 24 * Φ.clauses.length =
    18 * (Φ.numVars * Φ.clauses.length) + (i * (18 * Φ.clauses.length) + q) by
    unfold clB; omega]
  simp only [Nat.add_sub_cancel_left, hd.1, hd.2, xIdx]

/-- Evaluation of `clauseWitnessIndices` at `clUD n m i q`. -/
lemma cw_clUD (Φ : ThreeSATInstance) {i q : ℕ}
    (hi : i < Φ.numVars) (hq : q < 18 * Φ.clauses.length) :
    let n := Φ.numVars; let m := Φ.clauses.length
    let p' := i * (18 * m) + q; let k' := q / 3; let k := k' % (3 * m)
    clauseWitnessIndices Φ (clUD n m i q) =
      if i ≠ clauseSlotVar Φ (k / 3) (k % 3) then
        (xIdx m i q 0, xIdx m i q 1, supplyZOwner n m (36 * (n * m) + p'))
      else
        (10 * k' + 9, xIdx m i q (if clauseSlotPol Φ (k / 3) (k % 3) then 0 else 1),
         supplyZOwner n m (36 * (n * m) + p')) := by
  dsimp only
  have hr := clUD_range (n := Φ.numVars) hi hq
  have hs := (cubicBounds Φ.numVars Φ.clauses.length).2.2.2.2.1
  have hp : i * (18 * Φ.clauses.length) + q < 18 * (Φ.numVars * Φ.clauses.length) := by
    have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this; exact this
  have hd := add_mul_div_mod_lt (i := i) hq
  unfold clauseWitnessIndices
  rw [ite_F (by omega), ite_T (by unfold clUD at *; omega)]; dsimp only
  rw [ite_F (by unfold clUD; omega), ite_F (by unfold clUD; omega),
    ite_T (by unfold clUD; omega)]
  rw [show clUD Φ.numVars Φ.clauses.length i q - 24 * Φ.clauses.length =
    36 * (Φ.numVars * Φ.clauses.length) + (i * (18 * Φ.clauses.length) + q) by
    unfold clUD; omega]
  simp only [Nat.add_sub_cancel_left, hd.1, hd.2, xIdx]

/-- Evaluation of `clauseWitnessIndices` on the core `PBar`, `S1`, `S2` blocks. -/
lemma cw_coreZ (Φ : ThreeSATInstance) {blk h c k : ℕ}
    (hblk : blk < 3) (hh : h < 2) (hc : c < 3) (hk : k < 3 * Φ.clauses.length) :
    let n := Φ.numVars; let m := Φ.clauses.length; let k' := h * (3 * m) + k
    let p := 54 * (n * m) + blk * (18 * m) + (3 * h + c) * (3 * m) + k
    clauseWitnessIndices Φ (24 * m + p) =
      if blk = 0 then (10 * k' + c, 10 * k' + 3, supplyZOwner n m p)
      else (10 * k' + (4 + c), 10 * k' + (if blk = 1 then 7 else 8), supplyZOwner n m p) := by
  dsimp only
  have h18 : (3 * h + c) * (3 * Φ.clauses.length) + k < 18 * Φ.clauses.length := by
    have := mul_add_lt (by omega : 3 * h + c < 6) hk; omega
  have hq : blk * (18 * Φ.clauses.length) + ((3 * h + c) * (3 * Φ.clauses.length) + k) <
      54 * Φ.clauses.length := by
    have := mul_add_lt hblk h18; omega
  have hdq := add_mul_div_mod_lt (i := blk) h18
  have hdp := add_mul_div_mod_lt (i := 3 * h + c) hk
  have hdc := add_mul_div_mod_lt (i := h) hc; rw [Nat.mul_comm h 3] at hdc
  unfold clauseWitnessIndices
  rw [ite_F (by omega), ite_T (by unfold cubicSupBase; omega)]; dsimp only
  rw [ite_F (by omega), ite_F (by omega), ite_F (by omega)]
  rw [Nat.add_sub_cancel_left,
    show 54 * (Φ.numVars * Φ.clauses.length) + blk * (18 * Φ.clauses.length) +
        (3 * h + c) * (3 * Φ.clauses.length) + k - 54 * (Φ.numVars * Φ.clauses.length) =
      blk * (18 * Φ.clauses.length) + ((3 * h + c) * (3 * Φ.clauses.length) + k) by omega,
    hdq.1, hdq.2, hdp.1, hdp.2, hdc.1, hdc.2]

/-- Evaluation of `clauseWitnessIndices` on a supply-unit grid cell `t < 9`. -/
lemma cw_unit (Φ : ThreeSATInstance) {s t : ℕ} (ht : t < 9) :
    clauseWitnessIndices Φ (cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + t) =
      unitRow (offUnit Φ.numVars Φ.clauses.length + 11 * s) t := by
  have hd := add_mul_div_mod_lt (i := s) ht
  unfold clauseWitnessIndices; rw [ite_F (by unfold cubicSupBase; omega), ite_F (by omega)]
  dsimp only
  rw [show cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + t -
    cubicSupBase Φ.numVars Φ.clauses.length = s * 9 + t by omega, hd.1, hd.2]

/-- Exhaustive partition of `x < cubicNumElts n m` across the seven gadget blocks. -/
lemma cubicElt_cases {n m x : ℕ} (hm : 0 < m) (hx : x < cubicNumElts n m) {P : Prop}
    (hT2 : ∀ h < 2, ∀ c < 3, ∀ k < 3 * m, x = clT2 m (3 * h + c) k → P)
    (hT3 : ∀ h < 2, ∀ c < 3, ∀ j < m, x = clT3 m (3 * h + c) j → P)
    (hA : ∀ i < n, ∀ q < 18 * m, x = clA m i q → P)
    (hB : ∀ i < n, ∀ q < 18 * m, x = clB n m i q → P)
    (hUD : ∀ i < n, ∀ q < 18 * m, x = clUD n m i q → P)
    (hZ : ∀ blk < 3, ∀ h < 2, ∀ c < 3, ∀ k < 3 * m,
      x = 24 * m + (54 * (n * m) + blk * (18 * m) + (3 * h + c) * (3 * m) + k) → P)
    (hU : ∀ s < cubicUnits n m, ∀ t < 9, x = cubicSupBase n m + 9 * s + t → P) : P := by
  by_cases h1 : x < 18 * m
  · let c' := x / (3 * m); let k := x % (3 * m)
    have hc' : c' < 6 := div_lt_of_lt_mul' (by omega)
    exact hT2 (c' / 3) (div_lt_of_lt_mul' hc') (c' % 3) (Nat.mod_lt _ (by omega)) k
      (Nat.mod_lt _ (by omega)) (by
        have hx' := div_mul_add_mod' x (3 * m); have hc'' := div_mul_add_mod' c' 3
        unfold clT2; rw [show 3 * (c' / 3) + c' % 3 = c' by omega]
        dsimp only [c', k] at hx' ⊢; exact hx'.symm)
  · by_cases h2 : x < 24 * m
    · let d := x - 18 * m; let c' := d / m; let j := d % m
      have hc' : c' < 6 := div_lt_of_lt_mul' (by omega)
      exact hT3 (c' / 3) (div_lt_of_lt_mul' hc') (c' % 3) (Nat.mod_lt _ (by omega)) j
        (Nat.mod_lt _ hm) (by
          have hd' := div_mul_add_mod' d m; have hc'' := div_mul_add_mod' c' 3
          unfold clT3; rw [show 3 * (c' / 3) + c' % 3 = c' by omega]
          dsimp only [c', j] at hd' ⊢; rw [Nat.add_assoc, hd']; dsimp only [d]; omega)
    · by_cases h3 : x < 24 * m + 18 * (n * m)
      · let p := x - 24 * m; let i := p / (18 * m); let q := p % (18 * m)
        have hi : i < n := div_lt_of_lt_mul' (by rw [Nat.mul_left_comm n 18]; omega)
        exact hA i hi q (Nat.mod_lt _ (by omega)) (by
          have hp' := div_mul_add_mod' p (18 * m); unfold clA
          dsimp only [i, q] at hp' ⊢; rw [Nat.add_assoc, hp']; dsimp only [p]; omega)
      · by_cases h4 : x < 24 * m + 36 * (n * m)
        · let p := x - (24 * m + 18 * (n * m)); let i := p / (18 * m); let q := p % (18 * m)
          have hi : i < n := div_lt_of_lt_mul' (by rw [Nat.mul_left_comm n 18]; omega)
          exact hB i hi q (Nat.mod_lt _ (by omega)) (by
            have hp' := div_mul_add_mod' p (18 * m); unfold clB
            dsimp only [i, q] at hp' ⊢
            rw [Nat.add_assoc (24 * m + 18 * (n * m)), hp']; dsimp only [p]; omega)
        · by_cases h5 : x < 24 * m + 54 * (n * m)
          · let p := x - (24 * m + 36 * (n * m)); let i := p / (18 * m); let q := p % (18 * m)
            have hi : i < n := div_lt_of_lt_mul' (by rw [Nat.mul_left_comm n 18]; omega)
            exact hUD i hi q (Nat.mod_lt _ (by omega)) (by
              have hp' := div_mul_add_mod' p (18 * m); unfold clUD
              dsimp only [i, q] at hp' ⊢
              rw [Nat.add_assoc (24 * m + 36 * (n * m)), hp']; dsimp only [p]; omega)
          · by_cases h6 : x < cubicSupBase n m
            · let q' := x - (24 * m + 54 * (n * m)); let blk := q' / (18 * m)
              let p' := q' % (18 * m); let c' := p' / (3 * m); let k := p' % (3 * m)
              have hq' : q' < 54 * m := by unfold cubicSupBase at h6; dsimp only [q']; omega
              have hpm : p' < 18 * m := Nat.mod_lt q' (by omega)
              have hc' : c' < 6 := div_lt_of_lt_mul' (by dsimp only [p'] at hpm; omega)
              exact hZ blk (div_lt_of_lt_mul' (by omega : q' < 3 * (18 * m)))
                (c' / 3) (div_lt_of_lt_mul' hc') (c' % 3) (Nat.mod_lt _ (by omega)) k
                (Nat.mod_lt _ (by omega)) (by
                  have hq'' := div_mul_add_mod' q' (18 * m)
                  have hp'' := div_mul_add_mod' p' (3 * m)
                  have hc'' := div_mul_add_mod' c' 3
                  have hr1 : 3 * (c' / 3) + c' % 3 = c' := by omega
                  rw [hr1]; dsimp only [blk, p', c', k] at hq'' hp'' ⊢
                  calc x = 24 * m + (54 * (n * m) + q') := by dsimp only [q']; omega
                    _ = 24 * m + (54 * (n * m) + ((q' / (18 * m)) * (18 * m) +
                          ((q' % (18 * m) / (3 * m)) * (3 * m) +
                            q' % (18 * m) % (3 * m)))) := by rw [hp'', hq'']
                    _ = _ := by ring)
            · let d := x - cubicSupBase n m; let s := d / 9; let t := d % 9
              have hs : s < cubicUnits n m := div_lt_of_lt_mul'
                (by unfold cubicNumElts at hx; rw [Nat.mul_comm]; dsimp only [d]; omega)
              exact hU s hs t (Nat.mod_lt _ (by omega)) (by
                have hd'' := div_mul_add_mod' d 9
                dsimp only [s, t] at hd'' ⊢
                rw [Nat.add_assoc, Nat.mul_comm 9, hd'']; dsimp only [d]; omega)

/-- Membership and distinctness of the three triples in `unitRow` for grid cell `t < 9`. -/
lemma unitRow_mem (n m s t : ℕ) (ht : t < 9) :
    let u := unitRow 0 t; let vBase := offUnit n m + 11 * s; let L := unitVarTriples n m s
    u.1 < 3 ∧ 3 ≤ u.2.1 ∧ u.2.1 < 11 ∧ 3 ≤ u.2.2 ∧ u.2.2 < 11 ∧
      u.1 ≠ u.2.1 ∧ u.1 ≠ u.2.2 ∧ u.2.1 ≠ u.2.2 ∧
      unitRow vBase t = (vBase + u.1, vBase + u.2.1, vBase + u.2.2) ∧
      ∀ (hr0 : u.1 < 11) (hr1 : u.2.1 < 11) (hr2 : u.2.2 < 11) (x : Fin (cubicNumElts n m)),
        x.val = cubicSupBase n m + 9 * s + t →
        x ∈ (L[u.1]'hr0).toFinset (cubicNumElts n m) ∧
        x ∈ (L[u.2.1]'hr1).toFinset (cubicNumElts n m) ∧
        x ∈ (L[u.2.2]'hr2).toFinset (cubicNumElts n m) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by simp [unitRow], fun _ _ _ x hx ↦ ?_⟩ <;>
    simp [ExactThreeCoverTriple.mem_toFinset_iff, unitRow, unitVarTriples, hx]

/-- Every element `x` lies in the three distinct triples given by `clauseWitnessIndices Φ x.1`. -/
lemma clauseWitnessIndices_spec {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length)) :
    let L := cubicTriples Φ; let w := clauseWitnessIndices Φ x.val
    ∃ (h0 : w.1 < L.length) (h1 : w.2.1 < L.length) (h2 : w.2.2 < L.length),
      w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2 ∧
      x ∈ (L[w.1]'h0).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) ∧
      x ∈ (L[w.2.1]'h1).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) ∧
      x ∈ (L[w.2.2]'h2).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) := by
  have hB := cubicBounds Φ.numVars Φ.clauses.length
  have h60U : 60 * Φ.clauses.length ≤ offUnit Φ.numVars Φ.clauses.length := by
    have := hB.2.2.1; unfold offX at this; omega
  have hOX := hB.2.2.1
  have hnm : Φ.numVars * (18 * Φ.clauses.length) = 18 * (Φ.numVars * Φ.clauses.length) := by ring
  have hz_ok : ∀ p < cubicK Φ.numVars Φ.clauses.length, x.val = 24 * Φ.clauses.length + p →
      ∃ hL : supplyZOwner Φ.numVars Φ.clauses.length p < (cubicTriples Φ).length,
        x ∈ ((cubicTriples Φ)[supplyZOwner Φ.numVars Φ.clauses.length p]'hL).toFinset
          (cubicNumElts Φ.numVars Φ.clauses.length) := fun p hp hxp ↦
    let ⟨_, hz_lt, hz_mem⟩ := supplyZOwner_spec (Φ := Φ) hp
    ⟨hz_lt, mem_fin_of_coords (Or.inl (hxp.trans (hz_mem hz_lt)))⟩
  refine cubicElt_cases hm x.isLt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h hh c hc k hk hx
    let k' := h * (3 * Φ.clauses.length) + k; let q := 3 * k' + c
    let v := clauseSlotVar Φ (k / 3) (k % 3)
    let b := if clauseSlotPol Φ (k / 3) (k % 3) then 1 else 0
    have hk' : k' < 6 * Φ.clauses.length := by have := mul_add_lt hh hk; omega
    have hk'm := add_mul_div_mod_lt (i := h) hk
    have hq : q < 18 * Φ.clauses.length := by omega
    have hq3 : q / 3 = k' ∧ q % 3 = c := by
      simpa [Nat.mul_comm, q] using add_mul_div_mod_lt (i := k') hc
    have hvq := mul_add_lt (clauseSlotVar_lt (by omega : k / 3 < Φ.clauses.length) (k % 3)) hq
    have hhit := core_c_hit Φ (h := h) hc hk
    have hcL : c < (coreVarTriples Φ k').length := by simp [coreVarTriples]; omega
    have h4cL : 4 + c < (coreVarTriples Φ k').length := by simp [coreVarTriples]; omega
    have m0 := mem_cubic_core k' c hk' hcL x (Or.inl (hx.trans hhit.1.symm))
    have m1 := mem_cubic_core k' (4 + c) hk' h4cL x (Or.inl (hx.trans hhit.2.1.symm))
    have m2 : ∃ hL : xIdx Φ.clauses.length v q b < (cubicTriples Φ).length,
        x ∈ ((cubicTriples Φ)[xIdx Φ.clauses.length v q b]'hL).toFinset _ := by
      by_cases hpol : clauseSlotPol Φ (k / 3) (k % 3) = true
      · have ha := (tripleXBar_a Φ (i := v) hq).2.2.1
          (by rw [hq3.1, hk'm.2]; exact ⟨rfl, hpol⟩)
        simpa [xIdx, b, hpol] using mem_cubic_xPair _ 1 hvq (by omega) x (Or.inl (by
          simp only [xPairTriples, List.getElem_cons_succ, List.getElem_cons_zero]
          rw [ha, hq3.1, hq3.2, hk'm.1, hk'm.2, hx]))
      · have ha := (tripleX_a Φ (i := v) hq).2.2.1
          (by rw [hq3.1, hk'm.2]; exact ⟨rfl, Bool.eq_false_iff.mpr hpol⟩)
        simpa [xIdx, b, hpol] using mem_cubic_xPair _ 0 hvq (by omega) x (Or.inl (by
          simp only [xPairTriples, List.getElem_cons_zero]
          rw [ha, hq3.1, hq3.2, hk'm.1, hk'm.2, hx]))
    exact mk_witness _ (by rw [hx, cw_clT2 Φ hh hc hk]) m0 m1 m2 (by omega)
      (by unfold xIdx offX; omega) (by unfold xIdx offX; omega)
  · intro h hh c hc j hj hx
    have cl3m : ∀ a < 3, ∃ hL : 10 * (h * (3 * Φ.clauses.length) + (3 * j + a)) + c <
        (cubicTriples Φ).length,
        x ∈ ((cubicTriples Φ)[10 * (h * (3 * Φ.clauses.length) +
          (3 * j + a)) + c]'hL).toFinset
          (cubicNumElts Φ.numVars Φ.clauses.length) := fun a ha ↦ by
      have hklt : 3 * j + a < 3 * Φ.clauses.length := by omega
      have hlt6 : h * (3 * Φ.clauses.length) + (3 * j + a) < 6 * Φ.clauses.length := by
        have := mul_add_lt hh hklt; omega
      have hhit := (core_c_hit Φ (h := h) hc hklt).2.2.1
      have hcL : c < (coreVarTriples Φ (h * (3 * Φ.clauses.length) + (3 * j + a))).length := by
        simp [coreVarTriples]; omega
      exact mem_cubic_core _ c hlt6 hcL x
        (Or.inr (Or.inl (by
          rw [hx, hhit, Nat.mul_comm 3 j, (add_mul_div_mod_lt (i := j) ha).1])))
    exact mk_witness _ (by rw [hx, cw_clT3 Φ hh hc hj]; simp only [Nat.add_zero])
      (cl3m 0 (by omega)) (cl3m 1 (by omega)) (cl3m 2 (by omega))
      (by omega) (by omega) (by omega)
  · intro i hi q hq hx
    have hiq := mul_add_lt hi hq
    have hpA : i * (18 * Φ.clauses.length) + q < cubicK Φ.numVars Φ.clauses.length := by
      have := hB.2.1; unfold cubicSupBase cubicK at *; omega
    have m0 := mem_cubic_xPair (i * (18 * Φ.clauses.length) + q) 0 hiq (by omega) x (by
      rcases (tripleX_a Φ (i := i) hq).1 with h | h <;> simp [xPairTriples, hx, h])
    have m1 := mem_cubic_xPair (i * (18 * Φ.clauses.length) + q) 1 hiq (by omega) x (by
      rcases (tripleXBar_a Φ (i := i) hq).1 with h | h <;> simp [xPairTriples, hx, h])
    have m2 := hz_ok _ hpA (by rw [hx]; unfold clA; omega)
    exact mk_witness _ (by rw [hx, cw_clA Φ hi hq]; rfl) m0 m1 m2 (by omega)
      (by unfold offX supplyZOwner offUnit; omega)
      (by unfold offX supplyZOwner offUnit; omega)
  · intro i hi q hq hx
    have hiq := mul_add_lt hi hq; have hqn := qNext_lt (q := q) hm; have hiqN := mul_add_lt hi hqn
    have hpB : 18 * (Φ.numVars * Φ.clauses.length) + (i * (18 * Φ.clauses.length) + q) <
        cubicK Φ.numVars Φ.clauses.length := by
      have := hB.2.1; unfold cubicSupBase cubicK at *; omega
    have m0 := mem_cubic_xPair (i * (18 * Φ.clauses.length) + qNext Φ.clauses.length q) 0
      hiqN (by omega) x (by
        have htx := (tripleX_a Φ (i := i) hqn).2.1; rw [qPrev_qNext hq] at htx
        rcases htx with h | h <;> simp [xPairTriples, hx, h])
    have m1 := mem_cubic_xPair (i * (18 * Φ.clauses.length) + q) 1 hiq (by omega) x (by
      rcases (tripleXBar_a Φ (i := i) hq).2.1 with h | h <;> simp [xPairTriples, hx, h])
    have m2 := hz_ok _ hpB (by rw [hx]; unfold clB; omega)
    exact mk_witness _ (by rw [hx, cw_clB Φ hi hq]; rfl) m0 m1 m2 (by omega)
      (by unfold offX supplyZOwner offUnit; omega)
      (by unfold offX supplyZOwner offUnit; omega)
  · intro i hi q hq hx
    let p' := i * (18 * Φ.clauses.length) + q; let k' := q / 3
    let k := k' % (3 * Φ.clauses.length)
    have hiq := mul_add_lt hi hq; have hk' : k' < 6 * Φ.clauses.length := by omega
    have hpUD : 36 * (Φ.numVars * Φ.clauses.length) + p' < cubicK Φ.numVars Φ.clauses.length := by
      have := hB.2.1; unfold cubicSupBase cubicK at *; omega
    have m2 := hz_ok _ hpUD (by rw [hx]; unfold clUD; omega)
    by_cases hiv : i ≠ clauseSlotVar Φ (k / 3) (k % 3)
    · have m0 := mem_cubic_xPair p' 0 hiq (by omega) x (Or.inr (Or.inr (by
        have htx := (tripleX_a Φ (i := i) hq).2.2.2 (fun h ↦ hiv h.1)
        simpa [xPairTriples] using hx.trans htx.symm)))
      have m1 := mem_cubic_xPair p' 1 hiq (by omega) x (Or.inr (Or.inr (by
        have htx := (tripleXBar_a Φ (i := i) hq).2.2.2 (fun h ↦ hiv h.1)
        simpa [xPairTriples] using hx.trans htx.symm)))
      exact mk_witness _ (by rw [hx, cw_clUD Φ hi hq, ite_T hiv]; rfl) m0 m1 m2
        (by omega) (by unfold offX supplyZOwner offUnit; omega)
        (by unfold offX supplyZOwner offUnit; omega)
    · have hivEq : clauseSlotVar Φ (k / 3) (k % 3) = i := (not_not.mp hiv).symm
      have h9L : 9 < (coreVarTriples Φ k').length := by simp [coreVarTriples]
      have mU := mem_cubic_core k' 9 hk' h9L x (by
        simp only [coreVarTriples, List.getElem_cons_succ, List.getElem_cons_zero]
        change _ = clUD _ _ (clauseSlotVar Φ (k / 3) (k % 3)) _ ∨ _; rw [hivEq]
        rcases (by omega : q = 3 * k' ∨ q = 3 * k' + 1 ∨ q = 3 * k' + 2) with h0 | h0 | h0 <;>
          simp [hx, h0])
      let b := if clauseSlotPol Φ (k / 3) (k % 3) = true then 0 else 1
      have hb : b < 2 := by dsimp only [b]; split_ifs <;> omega
      have mX : ∃ hL : xIdx Φ.clauses.length i q b < (cubicTriples Φ).length,
          x ∈ ((cubicTriples Φ)[xIdx Φ.clauses.length i q b]'hL).toFinset _ := by
        by_cases hpol : clauseSlotPol Φ (k / 3) (k % 3) = true
        · have htx := (tripleX_a Φ (i := i) hq).2.2.2
            (fun h ↦ Bool.noConfusion (hpol.symm.trans h.2))
          simpa [b, hpol, xIdx] using mem_cubic_xPair p' 0 hiq (by omega) x (Or.inr (Or.inr (by
            simp only [xPairTriples, List.getElem_cons_zero]; rw [htx, hx])))
        · have hpolF := Bool.eq_false_iff.mpr hpol
          have htx := (tripleXBar_a Φ (i := i) hq).2.2.2
            (fun h ↦ Bool.noConfusion (hpolF.symm.trans h.2))
          simpa [b, hpol, xIdx] using mem_cubic_xPair p' 1 hiq (by omega) x (Or.inr (Or.inr (by
            simp only [xPairTriples, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [htx, hx])))
      exact mk_witness _ (by rw [hx, cw_clUD Φ hi hq, ite_F hiv]) mU mX m2
        (by unfold xIdx offX; omega) (by unfold supplyZOwner offUnit; omega)
        (by unfold xIdx offX supplyZOwner offUnit; omega)
  · intro blk hblk h hh c hc k hk hx
    let k' := h * (3 * Φ.clauses.length) + k
    let p := 54 * (Φ.numVars * Φ.clauses.length) + blk * (18 * Φ.clauses.length) +
      (3 * h + c) * (3 * Φ.clauses.length) + k
    have hk' : k' < 6 * Φ.clauses.length := by have := mul_add_lt hh hk; omega
    have hpK : p < cubicK Φ.numVars Φ.clauses.length := by
      have h18 : (3 * h + c) * (3 * Φ.clauses.length) + k < 18 * Φ.clauses.length := by
        have := mul_add_lt (by omega : 3 * h + c < 6) hk; omega
      have h54 : blk * (18 * Φ.clauses.length) +
          ((3 * h + c) * (3 * Φ.clauses.length) + k) < 54 * Φ.clauses.length := by
        have := mul_add_lt hblk h18; omega
      have hmul : 54 * Φ.clauses.length * (Φ.numVars + 1) =
          54 * (Φ.numVars * Φ.clauses.length) + 54 * Φ.clauses.length := by ring
      unfold cubicK; dsimp only [p]; omega
    have m2 := hz_ok p hpK hx
    have hhit := core_c_hit Φ (h := h) hc hk
    have hcL : ∀ u < 10, u < (coreVarTriples Φ k').length := fun u hu ↦ by
      simp [coreVarTriples]; omega
    have coreZ : ∀ (s1 s2 : ℕ) (hs1 : s1 < 10) (hs2 : s2 < 10), s1 ≠ s2 →
        clauseWitnessIndices Φ x.val =
          (10 * k' + s1, 10 * k' + s2, supplyZOwner Φ.numVars Φ.clauses.length p) →
        (let u := (coreVarTriples Φ k')[s1]'(hcL s1 hs1); x.val = u.a₁ ∨ x.val = u.a₂ ∨
            x.val = u.a₃) →
        (let u := (coreVarTriples Φ k')[s2]'(hcL s2 hs2); x.val = u.a₁ ∨ x.val = u.a₂ ∨
            x.val = u.a₃) →
        WitnessOk Φ x (clauseWitnessIndices Φ x.val) := fun s1 s2 hs1 hs2 hne hw m0 m1 ↦
      mk_witness _ hw (mem_cubic_core k' s1 hk' (hcL s1 hs1) x m0)
        (mem_cubic_core k' s2 hk' (hcL s2 hs2) x m1) m2 (by omega)
        (by unfold supplyZOwner offUnit; omega) (by unfold supplyZOwner offUnit; omega)
    rcases (by omega : blk = 0 ∨ blk = 1 ∨ blk = 2) with rfl | rfl | rfl
    · have hxp : x.val = clPBar Φ.numVars Φ.clauses.length (3 * h + c) k := by
        rw [hx]; unfold clPBar; ring
      exact coreZ c 3 (by omega) (by omega) (by omega) (by rw [hx, cw_coreZ Φ hblk hh hc hk]; rfl)
        (Or.inr (Or.inr (hxp.trans hhit.2.2.2.1.symm))) (by rw [hxp]; exact hhit.2.2.2.2.1)
    · have hxp : x.val = clS1 Φ.numVars Φ.clauses.length (3 * h + c) k := by
        rw [hx]; unfold clS1; ring
      exact coreZ (4 + c) 7 (by omega) (by omega) (by omega)
        (by rw [hx, cw_coreZ Φ hblk hh hc hk]; rfl)
        (Or.inr (Or.inl (hxp.trans hhit.2.2.2.2.2.1.symm)))
        (by rw [hxp]; exact hhit.2.2.2.2.2.2.1)
    · have hxp : x.val = clS2 Φ.numVars Φ.clauses.length (3 * h + c) k := by
        rw [hx]; unfold clS2; ring
      exact coreZ (4 + c) 8 (by omega) (by omega) (by omega)
        (by rw [hx, cw_coreZ Φ hblk hh hc hk]; rfl)
        (Or.inr (Or.inr (hxp.trans hhit.2.2.2.2.2.2.2.1.symm)))
        (by rw [hxp]; exact hhit.2.2.2.2.2.2.2.2)
  · intro s hs t ht hx
    have hlen := cubicTriples_length Φ; have hON := hB.2.2.2.1
    obtain ⟨hu0, _, hr1, _, hr2, d01, d02, d12, hrow, hmem⟩ :=
      unitRow_mem Φ.numVars Φ.clauses.length s t ht
    obtain ⟨hm0, hm1, hm2⟩ := hmem (by omega) hr1 hr2 x hx
    have hL0 : offUnit Φ.numVars Φ.clauses.length + (11 * s + (unitRow 0 t).1) <
        (cubicTriples Φ).length := by omega
    have hL1 : offUnit Φ.numVars Φ.clauses.length + (11 * s + (unitRow 0 t).2.1) <
        (cubicTriples Φ).length := by omega
    have hL2 : offUnit Φ.numVars Φ.clauses.length + (11 * s + (unitRow 0 t).2.2) <
        (cubicTriples Φ).length := by omega
    have hm0' : x ∈ ((cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length +
        (11 * s + (unitRow 0 t).1)]'hL0).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) := by
      rw [getElem_unit hs (by omega) hL0]; exact hm0
    have hm1' : x ∈ ((cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length +
        (11 * s + (unitRow 0 t).2.1)]'hL1).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) := by
      rw [getElem_unit hs hr1 hL1]; exact hm1
    have hm2' : x ∈ ((cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length +
        (11 * s + (unitRow 0 t).2.2)]'hL2).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) := by
      rw [getElem_unit hs hr2 hL2]; exact hm2
    exact mk_witness _ (by rw [hx, cw_unit Φ ht, hrow]; simp only [Nat.add_assoc])
      ⟨hL0, hm0'⟩ ⟨hL1, hm1'⟩ ⟨hL2, hm2'⟩ (by omega) (by omega) (by omega)

/-- Cubic regularity and exact incidence characterization for `cubicTriples Φ` (`0 < m`). -/
lemma cubicTriples_isCubic_and_iff {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length) :
    let I : ExactThreeCoverInstance := ⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩
    I.IsCubic ∧ ∀ (x : Fin I.numElts) (j : Fin I.triples.length),
      x ∈ (I.triples[j.val]'j.isLt).toFinset I.numElts ↔
        j.val = (clauseWitnessIndices Φ x.val).1 ∨
        j.val = (clauseWitnessIndices Φ x.val).2.1 ∨
        j.val = (clauseWitnessIndices Φ x.val).2.2 := by
  let I : ExactThreeCoverInstance := ⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩
  let w : Fin I.numElts → Fin I.triples.length × Fin I.triples.length × Fin I.triples.length :=
    fun x ↦
      ⟨⟨(clauseWitnessIndices Φ x.val).1, (clauseWitnessIndices_spec hm x).1⟩,
       ⟨(clauseWitnessIndices Φ x.val).2.1, (clauseWitnessIndices_spec hm x).2.1⟩,
       ⟨(clauseWitnessIndices Φ x.val).2.2, (clauseWitnessIndices_spec hm x).2.2.1⟩⟩
  obtain ⟨hcub, hiff⟩ := ExactThreeCoverInstance.isCubic_and_witnesses_of_three I
    (cubicTriples_length Φ).symm (cubicTriples_wellFormed hm) w
    (fun x ↦ let ⟨_, _, _, d01, d02, d12, _⟩ := clauseWitnessIndices_spec hm x
      ⟨Fin.ne_of_val_ne d01, Fin.ne_of_val_ne d02, Fin.ne_of_val_ne d12⟩)
    (fun x ↦ let ⟨_, _, _, _, _, _, m0, m1, m2⟩ := clauseWitnessIndices_spec hm x; ⟨m0, m1, m2⟩)
  exact ⟨hcub, fun x j ↦ by rw [hiff x j]; simp only [w, Fin.ext_iff]⟩

end CubicX3CGadget

/-- Every instance produced by `threeSATToCubicX3C` is cubic (`IsCubic`). -/
theorem threeSATToCubicX3C_isCubic (Φ : ThreeSATInstance) : (threeSATToCubicX3C Φ).IsCubic := by
  by_cases hm : Φ.clauses.length = 0
  · rw [threeSATToCubicX3C_of_clauses_eq_zero hm]; exact yesWitnessCubicX3C_isCubic
  · rw [threeSATToCubicX3C_of_clauses_pos hm]
    exact (CubicX3CGadget.cubicTriples_isCubic_and_iff (Nat.pos_of_ne_zero hm)).1

end Computability
