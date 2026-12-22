module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.ThreePartition

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Reduction from 3-SAT to Restricted 3-Partition

Defines the closed-form Karp reduction `Computability.threeSATToRestrictedThreePartition` from
canonical 3-SAT (`Computability.threeSATLanguage` under `Computability.encodeThreeSAT`) to
`Computability.restrictedThreePartitionLanguage`
(`Computability.encodeRestrictedThreePartition`), via
degree-$\{2, 3\}$ 3DM and 6-digit radix-packed weights (Garey--Johnson 1979;
Hulett--Will--Woeginger 2008), and proves `threeSATToRestrictedThreePartition_wellFormed` under
standard Lean axioms. Soundness, completeness, polynomial-time computability, and unconditional
$\mathrm{NP}$-completeness follow in `PaperLib.Computability.Complexity.ThreePartitionNP`.

## Main declarations

- `Computability.threeSATToRestrictedThreePartition`: explicit reduction mapping
  `Φ : ThreeSATInstance` to `List ℕ`.
- `Computability.threeSATToRestrictedThreePartition_def`: closed-form unfolding lemma.
- `Computability.threeSATToRestrictedThreePartition_wellFormed`: every output list is a
  well-formed `Restricted-3-Partition` instance.

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

namespace Computability

/-! ### Section 1: Packed Radix Arithmetic and Diophantine Cancellation -/

/-- Six-digit mixed-radix packing over `(V, m)` for `ℕ` digits. -/
def digitPack (V m d5 d4 d3 d2 d1 d0 : ℕ) : ℕ :=
  let m0 := 20; let m1 := m0 * (15 * m + 5); let m2 := m1 * (15 * m ^ 2 + 5)
  let m3 := m2 * (10 * V + 5); let m4 := m3 * (10 * V ^ 2 + 5)
  d5 * m4 + d4 * m3 + d3 * m2 + d2 * m1 + d1 * m0 + d0

/-- Six-digit mixed-radix packing over `(V, m)` for `ℤ` digits. -/
def digitPackZ (V m d5 d4 d3 d2 d1 d0 : ℤ) : ℤ :=
  let m0 : ℤ := 20; let m1 := m0 * (15 * m + 5); let m2 := m1 * (15 * m ^ 2 + 5)
  let m3 := m2 * (10 * V + 5); let m4 := m3 * (10 * V ^ 2 + 5)
  d5 * m4 + d4 * m3 + d3 * m2 + d2 * m1 + d1 * m0 + d0

lemma natCast_digitPack (V m a5 a4 a3 a2 a1 a0 : ℕ) :
    (digitPack V m a5 a4 a3 a2 a1 a0 : ℤ) = digitPackZ V m a5 a4 a3 a2 a1 a0 := by
  dsimp [digitPack, digitPackZ]

lemma digitPackZ_sum (V m : ℤ) (s : Finset ℕ) (f5 f4 f3 f2 f1 f0 : ℕ → ℤ) :
    ∑ i ∈ s, digitPackZ V m (f5 i) (f4 i) (f3 i) (f2 i) (f1 i) (f0 i) = digitPackZ V m
      (∑ i ∈ s, f5 i) (∑ i ∈ s, f4 i) (∑ i ∈ s, f3 i) (∑ i ∈ s, f2 i)
      (∑ i ∈ s, f1 i) (∑ i ∈ s, f0 i) := by
  simp only [digitPackZ, Finset.sum_add_distrib, ← Finset.sum_mul]

lemma digitPackZ_add2 (V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 : ℤ) :
    digitPackZ V m a5 a4 a3 a2 a1 a0 + digitPackZ V m b5 b4 b3 b2 b1 b0 =
      digitPackZ V m (a5 + b5) (a4 + b4) (a3 + b3) (a2 + b2) (a1 + b1) (a0 + b0) := by
  dsimp [digitPackZ]; ring

lemma digitPack_add3 (V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 c5 c4 c3 c2 c1 c0 : ℕ) :
    digitPack V m a5 a4 a3 a2 a1 a0 + digitPack V m b5 b4 b3 b2 b1 b0 +
        digitPack V m c5 c4 c3 c2 c1 c0 = digitPack V m (a5 + b5 + c5) (a4 + b4 + c4)
      (a3 + b3 + c3) (a2 + b2 + c2) (a1 + b1 + c1) (a0 + b0 + c0) := by dsimp [digitPack]; ring

private lemma horner_eq_iff {b a₁ r₁ a₂ r₂ : ℕ} (ha₁ : a₁ < b) (ha₂ : a₂ < b) :
    a₁ + b * r₁ = a₂ + b * r₂ ↔ a₁ = a₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hm := congrArg (· % b) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hm
  subst hm; exact ⟨rfl, Nat.mul_left_cancel (Nat.zero_lt_of_lt ha₁) (Nat.add_left_cancel h)⟩

/-- No-carry digit bounds for `digitPack V m`. -/
def digitBounds (V m d4 d3 d2 d1 d0 : ℕ) : Prop :=
  d0 < 20 ∧ d1 < 15 * m + 5 ∧ d2 < 15 * m ^ 2 + 5 ∧ d3 < 10 * V + 5 ∧ d4 < 10 * V ^ 2 + 5

lemma digitBounds_of_le {V m d4 d3 d2 d1 d0 : ℕ} (h4 : d4 ≤ 3 * V ^ 2) (h3 : d3 ≤ 3 * V)
    (h2 : d2 ≤ 5 * m ^ 2) (h1 : d1 ≤ 5 * m) (h0 : d0 ≤ 5) : digitBounds V m d4 d3 d2 d1 d0 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma digitPack_eq_iff {V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 : ℕ}
    (ha : digitBounds V m a4 a3 a2 a1 a0) (hb : digitBounds V m b4 b3 b2 b1 b0) :
    digitPack V m a5 a4 a3 a2 a1 a0 = digitPack V m b5 b4 b3 b2 b1 b0 ↔
      a5 = b5 ∧ a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have heq (c5 c4 c3 c2 c1 c0 : ℕ) : digitPack V m c5 c4 c3 c2 c1 c0 = c0 + 20 * (c1 + (15 * m +
      5) * (c2 + (15 * m ^ 2 + 5) * (c3 + (10 * V + 5) * (c4 + (10 * V ^ 2 + 5) * c5)))) := by
    dsimp [digitPack]; ring
  rw [heq, heq, horner_eq_iff ha.1 hb.1, horner_eq_iff ha.2.1 hb.2.1,
    horner_eq_iff ha.2.2.1 hb.2.2.1, horner_eq_iff ha.2.2.2.1 hb.2.2.2.1,
    horner_eq_iff ha.2.2.2.2 hb.2.2.2.2]; tauto

lemma digitPack_bounds {V m d5 d4 d3 d2 d1 d0 : ℕ} (hb : digitBounds V m d4 d3 d2 d1 d0) :
    let m4 := 20 * (15 * m + 5) * (15 * m ^ 2 + 5) * (10 * V + 5) * (10 * V ^ 2 + 5)
    d5 * m4 ≤ digitPack V m d5 d4 d3 d2 d1 d0 ∧
      digitPack V m d5 d4 d3 d2 d1 d0 < (d5 + 1) * m4 := by
  intro m4
  have mul_lt {a b c d : ℕ} (ha : a < b) (hc : c < d) : a + b * c < b * d :=
    calc a + b * c < b + b * c := Nat.add_lt_add_right ha _
      _ = b * (c + 1) := by ring
      _ ≤ b * d := Nat.mul_le_mul_left b hc
  have s4 := mul_lt hb.1 (mul_lt hb.2.1 (mul_lt hb.2.2.1 (mul_lt hb.2.2.2.1 hb.2.2.2.2)))
  have hm4 : 20 * ((15 * m + 5) * ((15 * m ^ 2 + 5) * ((10 * V + 5) * (10 * V ^ 2 + 5)))) = m4 :=
    by dsimp [m4]; ring
  rw [hm4] at s4
  have hs : digitPack V m d5 d4 d3 d2 d1 d0 = d5 * m4 + (d0 + 20 * (d1 + (15 * m + 5) *
      (d2 + (15 * m ^ 2 + 5) * (d3 + (10 * V + 5) * d4)))) := by dsimp [digitPack, m4]; ring
  have hsucc : (d5 + 1) * m4 = d5 * m4 + m4 := by ring
  rw [hs, hsucc]; exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left s4 _⟩

/-- Class weight `5, 6, 8` for vertex class `c ∈ {0, 1, 2}`. -/
def clsVal (c : ℕ) : ℕ := if c = 0 then 5 else if c = 1 then 6 else 8

lemma clsVal_sum_19 {a b c : ℕ} (ha : a = 5 ∨ a = 6 ∨ a = 8)
    (hb : b = 5 ∨ b = 6 ∨ b = 8) (hc : c = 5 ∨ c = 6 ∨ c = 8) (hsum : a + b + c = 19) :
    (a = 5 ∨ b = 5 ∨ c = 5) ∧ (a = 6 ∨ b = 6 ∨ c = 6) ∧ (a = 8 ∨ b = 8 ∨ c = 8) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> omega

lemma pythagoras_three_cancel {x y z sx sy sz : ℤ} (hlin : x + y + z = 0)
    (hsq : sx + sy + sz = 0)
    (hx : (x = 0 ∧ sx = 0) ∨ (0 < x ∧ sx = x ^ 2) ∨ (x < 0 ∧ sx = -(x ^ 2)))
    (hy : (y = 0 ∧ sy = 0) ∨ (0 < y ∧ sy = y ^ 2) ∨ (y < 0 ∧ sy = -(y ^ 2)))
    (hz : (z = 0 ∧ sz = 0) ∨ (0 < z ∧ sz = z ^ 2) ∨ (z < 0 ∧ sz = -(z ^ 2))) :
    (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 0 ∧ y = -z ∧ y ≠ 0) ∨
      (y = 0 ∧ x = -z ∧ x ≠ 0) ∨ (z = 0 ∧ x = -y ∧ x ≠ 0) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩ <;>
    rcases hz with ⟨rfl, rfl⟩ | ⟨hz, rfl⟩ | ⟨hz, rfl⟩
  all_goals first
    | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)) | omega
    | (have hp : (x + y + z) ^ 2 = 0 := by rw [hlin]; norm_num
       exfalso; nlinarith)

lemma cs_three_L_eq {a b c : ℤ} (h1 : a + b - 2 * c = 0)
    (h2 : a ^ 2 + b ^ 2 - 2 * c ^ 2 = 0) : a = b ∧ b = c := by
  have hc : 2 * c = a + b := by omega
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by have := congrArg (· ^ 2) hc; linarith))
  exact ⟨hab, by omega⟩

lemma cs_pair_cancel {t e0 e1 e2 : ℤ} (h1 : t + e0 = e1 + e2)
    (h2 : t ^ 2 + e0 ^ 2 = e1 ^ 2 + e2 ^ 2) : (t = e1 ∧ e0 = e2) ∨ (t = e2 ∧ e0 = e1) := by
  have hsq : (t - e0) ^ 2 = (e1 - e2) ^ 2 := by have := congrArg (· ^ 2) h1; linarith
  rcases mul_eq_zero.mp (by linarith : ((t - e0) - (e1 - e2)) * ((t - e0) + (e1 - e2)) = 0) with
    h | h <;> [left; right] <;> omega

/-! ### Section 2: Degree-{2, 3} 3DM Gadget, Closed-Form Incidence, and Balance -/

lemma div_mod_mul_left {a b E : ℕ} (hb : b < E) :
    (a * E + b) / E = a ∧ (a * E + b) % E = b := by
  rw [Nat.mul_comm a E, Nat.mul_add_div (by omega : 0 < E), Nat.div_eq_of_lt hb, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

private lemma div_mod_mul_right {a b E : ℕ} (hb : b < E) :
    (E * a + b) / E = a ∧ (E * a + b) % E = b := by
  rw [Nat.mul_comm]; exact div_mod_mul_left hb

/-- Total literal occurrence count `3 * Φ.clauses.length`. -/
def edgeCnt (Φ : ThreeSATInstance) : ℕ := 3 * Φ.clauses.length
/-- Half-ring vertex/edge block size `Φ.numVars * edgeCnt Φ`. -/
def ringHalf (Φ : ThreeSATInstance) : ℕ := Φ.numVars * edgeCnt Φ
/-- Number of triples `m` in the intermediate 3DM gadget. -/
def numTriples (Φ : ThreeSATInstance) : ℕ := (6 * Φ.numVars + 16) * Φ.clauses.length
/-- Number of vertices `V` in the intermediate 3DM gadget. -/
def numVerts (Φ : ThreeSATInstance) : ℕ := (9 * Φ.numVars + 18) * Φ.clauses.length

lemma numTriples_eq (Φ : ThreeSATInstance) :
    numTriples Φ = 2 * ringHalf Φ + 16 * Φ.clauses.length := by
  dsimp [numTriples, ringHalf, edgeCnt]; ring

lemma numVerts_eq (Φ : ThreeSATInstance) :
    numVerts Φ = 3 * ringHalf Φ + edgeCnt Φ + 15 * Φ.clauses.length := by
  dsimp [numVerts, ringHalf, edgeCnt]; ring

lemma mul_edge_lt_ringHalf {Φ : ThreeSATInstance} {v e : ℕ} (hv : v < Φ.numVars)
    (he : e < edgeCnt Φ) : v * edgeCnt Φ + e < ringHalf Φ := by
  have h1 := Nat.mul_le_mul_right (edgeCnt Φ) hv
  rw [Nat.succ_mul] at h1; dsimp [ringHalf]; omega

/-- Variable index appearing at literal slot `e` (`e / 3`-th clause, `(e % 3)`-th literal). -/
def slotVar (Φ : ThreeSATInstance) (e : ℕ) : ℕ := match e % 3 with
  | 0 => clauseLit1Var Φ (e / 3) | 1 => clauseLit2Var Φ (e / 3) | _ => clauseLit3Var Φ (e / 3)

/-- Polarity bit appearing at literal slot `e`. -/
def slotPol (Φ : ThreeSATInstance) (e : ℕ) : Bool := match e % 3 with
  | 0 => clauseLit1Pol Φ (e / 3) | 1 => clauseLit2Pol Φ (e / 3) | _ => clauseLit3Pol Φ (e / 3)

lemma slotVar_lt {Φ : ThreeSATInstance} {e : ℕ} (he : e < edgeCnt Φ) :
    slotVar Φ e < Φ.numVars := by
  have hj : e / 3 < Φ.clauses.length := by dsimp [edgeCnt] at he; omega
  dsimp [slotVar]; match hm : e % 3 with
  | 0 => rw [clauseLit1Var_of_lt hj]; exact (Φ.clauses[e / 3]'hj).1.1.isLt
  | 1 => rw [clauseLit2Var_of_lt hj]; exact (Φ.clauses[e / 3]'hj).2.1.1.isLt
  | 2 => rw [clauseLit3Var_of_lt hj]; exact (Φ.clauses[e / 3]'hj).2.2.1.isLt
  | _ + 3 => omega

lemma slot_eval_eq_satisfies {Φ : ThreeSATInstance} (j : ℕ) (hj : j < Φ.clauses.length)
    (τ : Fin Φ.numVars → Bool) : (Φ.clauses[j]'hj).Satisfies τ ↔ ∃ s : Fin 3,
      τ ⟨slotVar Φ (3 * j + s.val), slotVar_lt (have := s.isLt; show 3 * j + s.val < edgeCnt Φ by
        dsimp [edgeCnt]; omega)⟩ = slotPol Φ (3 * j + s.val) := by
  rw [ThreeSATClause.satisfies_iff]; constructor
  · rintro (h | h | h)
    · exact ⟨0, by simpa [slotVar, slotPol, show (3 * j + 0) / 3 = j by omega, hj] using h⟩
    · exact ⟨1, by simpa [slotVar, slotPol, show (3 * j + 1) / 3 = j by omega,
        show (3 * j + 1) % 3 = 1 by omega, hj] using h⟩
    · exact ⟨2, by simpa [slotVar, slotPol, show (3 * j + 2) / 3 = j by omega,
        show (3 * j + 2) % 3 = 2 by omega, hj] using h⟩
  · rintro ⟨s, hs⟩; fin_cases s <;> simp [slotVar, slotPol, hj,
      show (3 * j + 1) / 3 = j by omega, show (3 * j + 2) / 3 = j by omega] at hs <;> tauto

/-- Vertex class `c ∈ {0, 1, 2}` of vertex `u`. -/
def vcls (n mcl u : ℕ) : ℕ :=
  let E := 3 * mcl; let nE := n * E
  if u < nE then 2 else if u < 2 * nE then (if ((u - nE) % E) % 3 = 0 then 1 else 0)
  else if u < 3 * nE then (if ((u - 2 * nE) % E) % 3 = 0 then 0 else 1)
  else if u < 3 * nE + E then (if (u - 3 * nE) % 3 = 0 then 0 else 1)
  else let k := (u - (3 * nE + E)) % 15; if k < 5 then 0 else if k < 9 then 1 else 2

lemma vcls_lt_three (n mcl u : ℕ) : vcls n mcl u < 3 := by dsimp [vcls]; split_ifs <;> omega

lemma vcls_r0 {Φ : ThreeSATInstance} {u : ℕ} (h : u < ringHalf Φ) :
    vcls Φ.numVars Φ.clauses.length u = 2 := by
  dsimp [vcls, ringHalf, edgeCnt] at *; simp only [h, ↓reduceIte]
lemma vcls_r1 {Φ : ThreeSATInstance} {u : ℕ} (h1 : ringHalf Φ ≤ u)
    (h2 : u < 2 * ringHalf Φ) :
    vcls Φ.numVars Φ.clauses.length u =
      if ((u - ringHalf Φ) % edgeCnt Φ) % 3 = 0 then 1 else 0 := by
  dsimp [vcls, ringHalf, edgeCnt] at *
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega, h2, ↓reduceIte]; rfl
lemma vcls_r2 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * ringHalf Φ ≤ u)
    (h2 : u < 3 * ringHalf Φ) :
    vcls Φ.numVars Φ.clauses.length u =
      if ((u - 2 * ringHalf Φ) % edgeCnt Φ) % 3 = 0 then 0 else 1 := by
  dsimp [vcls, ringHalf, edgeCnt] at *
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by omega, h2, ↓reduceIte]; rfl
lemma vcls_r3 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * ringHalf Φ ≤ u)
    (h2 : u < 3 * ringHalf Φ + edgeCnt Φ) :
    vcls Φ.numVars Φ.clauses.length u = if (u - 3 * ringHalf Φ) % 3 = 0 then 0 else 1 := by
  dsimp [vcls, ringHalf, edgeCnt] at *
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) by omega, h2, ↓reduceIte]; rfl
lemma vcls_r4 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * ringHalf Φ + edgeCnt Φ ≤ u) :
    vcls Φ.numVars Φ.clauses.length u = let k := (u - (3 * ringHalf Φ + edgeCnt Φ)) % 15
      if k < 5 then 0 else if k < 9 then 1 else 2 := by
  dsimp [vcls, ringHalf, edgeCnt] at *
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) by omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) + 3 * Φ.clauses.length by omega, ↓reduceIte]

/-- Local vertex triple `(v₀, v₁, v₂)` for the `r`-th triple inside each clause gadget. -/
def clauseTripleLocal (r : Fin 16) : ℕ × ℕ × ℕ := match r.val with
  | 0 => (0, 2, 15)  | 1 => (0, 3, 16)  | 2 => (1, 2, 17)  | 3 => (1, 3, 18)
  | 4 => (6, 11, 20) | 5 => (6, 11, 15) | 6 => (8, 13, 18) | 7 => (8, 13, 19)
  | 8 => (7, 12, 16) | 9 => (9, 14, 17) | 10 => (7, 14, 19)| 11 => (9, 12, 17)
  | 12 => (9, 12, 16)| 13 => (10, 4, 20)| 14 => (10, 5, 19)| _ => (10, 5, 20)

/-- Incident local triple indices for local vertex `k < 21` in a clause gadget. -/
def clauseIncLocal (k : ℕ) : List ℕ := match k with
  | 0 => [0, 1]      | 1 => [2, 3]      | 2 => [0, 2]      | 3 => [1, 3]
  | 4 => [13]        | 5 => [14, 15]    | 6 => [4, 5]      | 7 => [8, 10]
  | 8 => [6, 7]      | 9 => [9, 11, 12] | 10 => [13, 14, 15]| 11 => [4, 5]
  | 12 => [8, 11, 12]| 13 => [6, 7]     | 14 => [9, 10]    | 15 => [0, 5]
  | 16 => [1, 8, 12] | 17 => [2, 9, 11] | 18 => [3, 6]     | 19 => [7, 10, 14] | _ => [4, 13, 15]

/-- Class index `{0, 1, 2}` of local vertex `k < 21` in a clause gadget. -/
def clauseLocalCls (k : ℕ) : ℕ :=
  if k ∈ ([0, 1, 6, 7, 8, 9, 10] : List ℕ) then 0
  else if k ∈ ([2, 3, 4, 5, 11, 12, 13, 14] : List ℕ) then 1 else 2

lemma clauseTripleLocal_mem_iff : ∀ (r : Fin 16) (k : Fin 21), r.val ∈ clauseIncLocal k.val ↔
    k.val = (clauseTripleLocal r).1 ∨ k.val = (clauseTripleLocal r).2.1 ∨
      k.val = (clauseTripleLocal r).2.2 := by decide

lemma clauseTripleLocal_props : ∀ r : Fin 16, (clauseTripleLocal r).1 < 21 ∧
    (clauseTripleLocal r).2.1 < 21 ∧ (clauseTripleLocal r).2.2 < 21 ∧
    clauseLocalCls (clauseTripleLocal r).1 = 0 ∧ clauseLocalCls (clauseTripleLocal r).2.1 = 1 ∧
    clauseLocalCls (clauseTripleLocal r).2.2 = 2 := by decide

lemma clauseIncLocal_props : ∀ k : Fin 21, (clauseIncLocal k.val).Nodup ∧
    (∀ r ∈ clauseIncLocal k.val, r < 16) ∧
    (k.val < 6 → k.val % 2 = 0 →
        (clauseIncLocal k.val).length = 1 ∨ (clauseIncLocal k.val).length = 2) ∧
    (k.val < 6 → k.val % 2 ≠ 0 → (clauseIncLocal k.val).length = 2) ∧
    (6 ≤ k.val → (clauseIncLocal k.val).length = 2 ∨ (clauseIncLocal k.val).length = 3) := by decide

lemma clauseLocalCls_spec : ∀ k : Fin 21,
    (k.val < 6 → clauseLocalCls k.val = if k.val / 2 = 0 then 0 else 1) ∧ (6 ≤ k.val →
        clauseLocalCls k.val =
      let r := k.val - 6; if r < 5 then 0 else if r < 9 then 1 else 2) := by decide

/-- Satisfying local triple selection for clause literals `(b0, b1, b2)`. -/
def clauseCover (b0 b1 b2 : Bool) : List ℕ := match b0, b1, b2 with
  | false, false, true => [0, 4, 6, 8, 9, 14]   | false, true, false => [1, 5, 6, 10, 11, 13]
  | false, true, true => [1, 5, 6, 10, 11, 15]  | true, false, false => [2, 5, 6, 10, 12, 13]
  | true, false, true => [2, 5, 6, 10, 12, 15]  | true, true, false => [3, 5, 7, 8, 9, 13]
  | true, true, true => [3, 5, 7, 8, 9, 15]     | false, false, false => []

lemma clause_gadget_complete : ∀ b0 b1 b2 : Bool, (b0 || b1 || b2) = true →
    (∀ k : Fin 21, 6 ≤ k.val →
        ((clauseIncLocal k.val).filter (· ∈ clauseCover b0 b1 b2)).length = 1)
    ∧ ((clauseIncLocal 0).filter (· ∈ clauseCover b0 b1 b2)).length = (if !b0 then 1 else 0) ∧
    ((clauseIncLocal 1).filter (· ∈ clauseCover b0 b1 b2)).length = (if b0 then 1 else 0) ∧
    ((clauseIncLocal 2).filter (· ∈ clauseCover b0 b1 b2)).length = (if !b1 then 1 else 0) ∧
    ((clauseIncLocal 3).filter (· ∈ clauseCover b0 b1 b2)).length = (if b1 then 1 else 0) ∧
    ((clauseIncLocal 4).filter (· ∈ clauseCover b0 b1 b2)).length = (if !b2 then 1 else 0) ∧
    ((clauseIncLocal 5).filter (· ∈ clauseCover b0 b1 b2)).length = (if b2 then 1 else 0) := by
  decide

private def clIncList : List (Bool × ℕ × ℕ × ℕ) :=
  [(false,4,5,0),(false,8,10,0),(false,6,7,0),(true,9,11,12),(true,13,14,15),(false,4,5,0),
   (true,8,11,12),(false,6,7,0),(false,9,10,0),(false,0,5,0),(true,1,8,12),(true,2,9,11),
   (false,3,6,0),(true,7,10,14),(true,4,13,15)]
private lemma clIncList_spec : ∀ k0 : Fin 15, let info := clIncList.getD k0.val (false, 0, 0, 0)
    (if info.1 then [info.2.1, info.2.2.1, info.2.2.2] else [info.2.1, info.2.2.1]) =
      clauseIncLocal (6 + k0.val) := by decide

/-- Compact `(deg3?, e0, e1, e2)` incidence descriptor for vertex `u`. -/
def vertEdgeInfo (Φ : ThreeSATInstance) (u : ℕ) : Bool × ℕ × ℕ × ℕ :=
  let E := edgeCnt Φ; let nE := ringHalf Φ
  if u < nE then let v := u / E; let e := u % E
    (false, 2 * u, 2 * (v * E + (if e = 0 then E - 1 else e - 1)) + 1, 0)
  else if u < 2 * nE then let u' := u - nE; (false, 2 * u', 2 * u' + 1, 0)
  else if u < 3 * nE then let u' := u - 2 * nE; let v := u' / E; let e := u' % E
    if v ≠ slotVar Φ e then (false, 2 * u', 2 * u' + 1, 0)
    else let re := 2 * u' + (if slotPol Φ e then 0 else 1); let cb := 2 * nE + 16 * (e / 3)
      if e % 3 = 0 then (true, re, cb, cb + 1)
      else if e % 3 = 1 then (true, re, cb, cb + 2) else (false, re, cb + 13, 0)
  else if u < 3 * nE + E then
    let e := u - 3 * nE; let re := 2 * (slotVar Φ e * E + e) + (if slotPol Φ e then 1 else 0)
    let cb := 2 * nE + 16 * (e / 3)
    if e % 3 = 0 then (true, re, cb + 2, cb + 3)
    else if e % 3 = 1 then (true, re, cb + 1, cb + 3) else (true, re, cb + 14, cb + 15)
  else let u' := u - (3 * nE + E); let cb := 2 * nE + 16 * (u' / 15)
    let info := clIncList.getD (u' % 15) (false, 0, 0, 0)
    (info.1, cb + info.2.1, cb + info.2.2.1, cb + info.2.2.2)

/-- List of triple indices incident to vertex `u`. -/
def vertInc (Φ : ThreeSATInstance) (u : ℕ) : List ℕ :=
  let info := vertEdgeInfo Φ u
  if info.1 then [info.2.1, info.2.2.1, info.2.2.2] else [info.2.1, info.2.2.1]

lemma vertInc_r0 {Φ : ThreeSATInstance} {u : ℕ} (h : u < ringHalf Φ) :
    vertInc Φ u = [2 * u, 2 * (u / edgeCnt Φ * edgeCnt Φ +
      (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1)) + 1] := by
  dsimp [vertInc, vertEdgeInfo]; simp only [h, ↓reduceIte, Bool.false_eq_true]

lemma vertInc_r1 {Φ : ThreeSATInstance} {u : ℕ} (h1 : ringHalf Φ ≤ u)
    (h2 : u < 2 * ringHalf Φ) :
    vertInc Φ u = [2 * (u - ringHalf Φ), 2 * (u - ringHalf Φ) + 1] := by
  dsimp [vertInc, vertEdgeInfo]
  simp only [show ¬u < ringHalf Φ by omega, h2, ↓reduceIte, Bool.false_eq_true]

lemma vertInc_r2_neq {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * ringHalf Φ ≤ u)
    (h2 : u < 3 * ringHalf Φ)
    (hne : (u - 2 * ringHalf Φ) / edgeCnt Φ ≠ slotVar Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)) :
    vertInc Φ u = [2 * (u - 2 * ringHalf Φ), 2 * (u - 2 * ringHalf Φ) + 1] := by
  dsimp [vertInc, vertEdgeInfo]; simp only [show ¬u < ringHalf Φ by omega,
    show ¬u < 2 * ringHalf Φ by omega, h2, hne, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]

lemma vertInc_r2_eq {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * ringHalf Φ ≤ u)
    (h2 : u < 3 * ringHalf Φ)
    (heq : (u - 2 * ringHalf Φ) / edgeCnt Φ = slotVar Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)) :
    let u' := u - 2 * ringHalf Φ; let e := u' % edgeCnt Φ
    vertInc Φ u = (2 * u' + (if slotPol Φ e then 0 else 1)) ::
      (clauseIncLocal (2 * (e % 3))).map fun r ↦ 2 * ringHalf Φ + 16 * (e / 3) + r := by
  dsimp [vertInc, vertEdgeInfo]; simp only [show ¬u < ringHalf Φ by omega,
    show ¬u < 2 * ringHalf Φ by omega, h2, heq, not_true_eq_false, ↓reduceIte]
  rcases (by omega : (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 0 ∨
      (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 1 ∨
      (u - 2 * ringHalf Φ) % edgeCnt Φ % 3 = 2) with hm | hm | hm <;>
    simp [hm, clauseIncLocal]

lemma vertInc_r3 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * ringHalf Φ ≤ u)
    (h2 : u < 3 * ringHalf Φ + edgeCnt Φ) : let e := u - 3 * ringHalf Φ
    vertInc Φ u = (2 * (slotVar Φ e * edgeCnt Φ + e) + (if slotPol Φ e then 1 else 0)) ::
      (clauseIncLocal (2 * (e % 3) + 1)).map fun r ↦ 2 * ringHalf Φ + 16 * (e / 3) + r := by
  dsimp [vertInc, vertEdgeInfo]; simp only [show ¬u < ringHalf Φ by omega,
    show ¬u < 2 * ringHalf Φ by omega, show ¬u < 3 * ringHalf Φ by omega, h2, ↓reduceIte]
  rcases (by omega : (u - 3 * ringHalf Φ) % 3 = 0 ∨ (u - 3 * ringHalf Φ) % 3 = 1 ∨
    (u - 3 * ringHalf Φ) % 3 = 2) with hm | hm | hm <;> simp [hm, clauseIncLocal]

lemma vertInc_r4 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * ringHalf Φ + edgeCnt Φ ≤ u) :
    let u' := u - (3 * ringHalf Φ + edgeCnt Φ)
    vertInc Φ u =
      (clauseIncLocal (6 + u' % 15)).map fun r ↦ 2 * ringHalf Φ + 16 * (u' / 15) + r := by
  dsimp [vertInc, vertEdgeInfo]; simp only [show ¬u < ringHalf Φ by omega,
    show ¬u < 2 * ringHalf Φ by omega, show ¬u < 3 * ringHalf Φ by omega,
    show ¬u < 3 * ringHalf Φ + edgeCnt Φ by omega, ↓reduceIte]
  let u' := u - (3 * ringHalf Φ + edgeCnt Φ)
  have hsp := congrArg (List.map fun x ↦ 2 * ringHalf Φ + 16 * (u' / 15) + x)
    (clIncList_spec ⟨u' % 15, Nat.mod_lt _ (by decide)⟩)
  change (if (clIncList.getD (u' % 15) (false, 0, 0, 0)).1 then _ else _) = _
  split_ifs at hsp ⊢ <;> simpa using hsp

/-- Global vertex index corresponding to clause `j` and local gadget vertex `k < 21`. -/
def localVertToGlobal (Φ : ThreeSATInstance) (j k : ℕ) : ℕ :=
  if k < 6 then let e := 3 * j + k / 2
    if k % 2 = 0 then 2 * ringHalf Φ + slotVar Φ e * edgeCnt Φ + e else 3 * ringHalf Φ + e
  else 3 * ringHalf Φ + edgeCnt Φ + 15 * j + (k - 6)

/-- Ordered `(v₀, v₁, v₂)` vertex triple (in classes `0, 1, 2`) for global triple `t`. -/
def tripleVerts (Φ : ThreeSATInstance) (t : ℕ) : ℕ × ℕ × ℕ :=
  if t < 2 * ringHalf Φ then
    let q := t / 2; let b := t % 2; let v := q / edgeCnt Φ; let e := q % edgeCnt Φ
    let aV := v * edgeCnt Φ + (if b = 0 then e else (e + 1) % edgeCnt Φ)
    let bV := ringHalf Φ + q; let sV := 2 * ringHalf Φ + q; let tV := 3 * ringHalf Φ + e
    let zV := if v = slotVar Φ e then (if (b == 0) == slotPol Φ e then sV else tV) else sV
    if e % 3 = 0 then (zV, bV, aV) else (bV, zV, aV)
  else let t' := t - 2 * ringHalf Φ
    let loc := clauseTripleLocal ⟨t' % 16, Nat.mod_lt _ (by decide)⟩
    (localVertToGlobal Φ (t' / 16) loc.1, localVertToGlobal Φ (t' / 16) loc.2.1,
      localVertToGlobal Φ (t' / 16) loc.2.2)

lemma localVertToGlobal_props {Φ : ThreeSATInstance} {j k : ℕ} (hj : j < Φ.clauses.length)
    (hk : k < 21) : localVertToGlobal Φ j k < numVerts Φ ∧
      vcls Φ.numVars Φ.clauses.length (localVertToGlobal Φ j k) = clauseLocalCls k := by
  have hE_eq : edgeCnt Φ = 3 * Φ.clauses.length := rfl
  have ⟨hs1, hs2⟩ := clauseLocalCls_spec ⟨k, hk⟩; dsimp only at hs1 hs2
  rw [numVerts_eq]; dsimp [localVertToGlobal]; split_ifs with h6 h2
  · have he : 3 * j + k / 2 < edgeCnt Φ := by omega
    have hsv := mul_edge_lt_ringHalf (slotVar_lt he) he; refine ⟨by omega, ?_⟩
    rw [vcls_r2 (by omega) (by omega), show 2 * ringHalf Φ + slotVar Φ (3 * j + k / 2) *
      edgeCnt Φ + (3 * j + k / 2) - 2 * ringHalf Φ = slotVar Φ (3 * j + k / 2) * edgeCnt Φ +
      (3 * j + k / 2) by omega, (div_mod_mul_left he).2,
      (div_mod_mul_right (show k / 2 < 3 by omega)).2, hs1 h6]
  · have he : 3 * j + k / 2 < edgeCnt Φ := by omega
    refine ⟨by omega, ?_⟩
    rw [vcls_r3 (by omega) (by omega), show 3 * ringHalf Φ + (3 * j + k / 2) - 3 * ringHalf Φ =
      3 * j + k / 2 by omega, (div_mod_mul_right (show k / 2 < 3 by omega)).2, hs1 h6]
  · refine ⟨by omega, ?_⟩
    rw [vcls_r4 (by omega), show 3 * ringHalf Φ + edgeCnt Φ + 15 * j + (k - 6) -
      (3 * ringHalf Φ + edgeCnt Φ) = 15 * j + (k - 6) by omega]
    dsimp only; rw [(div_mod_mul_right (show k - 6 < 15 by omega)).2, hs2 (by omega)]

lemma tripleVerts_props {Φ : ThreeSATInstance} {t : ℕ} (ht : t < numTriples Φ) :
    let tv := tripleVerts Φ t
    tv.1 < numVerts Φ ∧ tv.2.1 < numVerts Φ ∧ tv.2.2 < numVerts Φ ∧
    vcls Φ.numVars Φ.clauses.length tv.1 = 0 ∧ vcls Φ.numVars Φ.clauses.length tv.2.1 = 1 ∧
    vcls Φ.numVars Φ.clauses.length tv.2.2 = 2 := by
  have hE_eq : edgeCnt Φ = 3 * Φ.clauses.length := rfl
  rw [numTriples_eq] at ht; have hV := numVerts_eq Φ; by_cases hring : t < 2 * ringHalf Φ
  · dsimp [tripleVerts]; simp only [hring, ↓reduceIte]
    have hmcl : 0 < Φ.clauses.length := by
      by_contra hz; simp [ringHalf, edgeCnt, show Φ.clauses.length = 0 by omega] at hring
    have hE : 0 < edgeCnt Φ := by omega
    have hq : t / 2 < ringHalf Φ := by omega
    have hv : (t / 2) / edgeCnt Φ < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by dsimp [ringHalf] at hq; rw [Nat.mul_comm]; exact hq)
    have ha_lt := mul_edge_lt_ringHalf hv (by split_ifs <;> exact Nat.mod_lt _ hE :
      (if t % 2 = 0 then (t / 2) % edgeCnt Φ else ((t / 2) % edgeCnt Φ + 1) % edgeCnt Φ) <
        edgeCnt Φ)
    have hca := vcls_r0 ha_lt; have he := Nat.mod_lt (t / 2) hE
    have hcb : vcls Φ.numVars Φ.clauses.length (ringHalf Φ + t / 2) =
        if ((t / 2) % edgeCnt Φ) % 3 = 0 then 1 else 0 := by
      rw [vcls_r1 (by omega) (by omega), show ringHalf Φ + t / 2 - ringHalf Φ = t / 2 by omega]
    have hcs : vcls Φ.numVars Φ.clauses.length (2 * ringHalf Φ + t / 2) =
        if ((t / 2) % edgeCnt Φ) % 3 = 0 then 0 else 1 := by
      rw [vcls_r2 (by omega) (by omega),
        show 2 * ringHalf Φ + t / 2 - 2 * ringHalf Φ = t / 2 by omega]
    have hct : vcls Φ.numVars Φ.clauses.length (3 * ringHalf Φ + (t / 2) % edgeCnt Φ) =
        if ((t / 2) % edgeCnt Φ) % 3 = 0 then 0 else 1 := by
      rw [vcls_r3 (by omega) (by omega), show 3 * ringHalf Φ + (t / 2) % edgeCnt Φ -
        3 * ringHalf Φ = (t / 2) % edgeCnt Φ by omega,
        Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, hE_eq⟩]
    by_cases hsv : (t / 2) / edgeCnt Φ = slotVar Φ ((t / 2) % edgeCnt Φ) <;>
      by_cases hpol : ((t % 2 == 0) == slotPol Φ ((t / 2) % edgeCnt Φ)) = true <;>
      by_cases hm3 : ((t / 2) % edgeCnt Φ) % 3 = 0
    all_goals
      simp only [hm3, ↓reduceIte] at hcb hcs hct
      simp only [hsv, hpol, hm3, ↓reduceIte, Bool.false_eq_true] at ha_lt hca ⊢
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
        first | exact hca | exact hcb | exact hcs | exact hct
  · dsimp [tripleVerts]; simp only [hring, ↓reduceIte]
    have hj : (t - 2 * ringHalf Φ) / 16 < Φ.clauses.length := by omega
    have ⟨h1, h2, h3, c1, c2, c3⟩ :=
      clauseTripleLocal_props ⟨(t - 2 * ringHalf Φ) % 16, Nat.mod_lt _ (by decide)⟩
    have p1 := localVertToGlobal_props hj h1; have p2 := localVertToGlobal_props hj h2
    have p3 := localVertToGlobal_props hj h3
    exact ⟨p1.1, p2.1, p3.1, p1.2.trans c1, p2.2.trans c2, p3.2.trans c3⟩

lemma vertInc_props {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ) :
    (vertInc Φ u).Nodup ∧ ((vertInc Φ u).length = 2 ∨ (vertInc Φ u).length = 3) ∧
      ∀ t ∈ vertInc Φ u, t < numTriples Φ := by
  have hmcl : 0 < Φ.clauses.length := Nat.pos_of_ne_zero fun h ↦ by simp [numVerts, h] at hu
  have hE_eq : edgeCnt Φ = 3 * Φ.clauses.length := rfl; have hE : 0 < edgeCnt Φ := by omega
  have hm_eq := numTriples_eq Φ; have hV_eq := numVerts_eq Φ
  have pok {a b : ℕ} (ha : a < numTriples Φ) (hb : b < numTriples Φ) (hne : a ≠ b) :
      [a, b].Nodup ∧ ([a, b].length = 2 ∨ [a, b].length = 3) ∧ ∀ t ∈ [a, b], t < numTriples Φ :=
    ⟨by simp [hne], Or.inl rfl, fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption⟩
  have cmap (cb : ℕ) (k : Fin 21) (hcb : cb + 16 ≤ numTriples Φ) :
      ((clauseIncLocal k.val).map (cb + ·)).Nodup ∧
        ∀ t ∈ (clauseIncLocal k.val).map (cb + ·), cb ≤ t ∧ t < numTriples Φ := by
    refine ⟨(clauseIncLocal_props k).1.map fun _ _ h ↦ by omega, fun t ht ↦ ?_⟩
    rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩; have := (clauseIncLocal_props k).2.1 r hr; omega
  by_cases h1 : u < ringHalf Φ
  · rw [vertInc_r0 h1]
    have hpe : (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1) < edgeCnt Φ := by
      have := Nat.mod_lt u hE; split_ifs <;> omega
    have hlt2 := mul_edge_lt_ringHalf
      (Nat.div_lt_of_lt_mul (by dsimp [ringHalf] at h1; rw [Nat.mul_comm]; exact h1)) hpe
    exact pok (by omega) (by omega) (by omega)
  · by_cases h2 : u < 2 * ringHalf Φ
    · rw [vertInc_r1 (by omega) h2]; exact pok (by omega) (by omega) (by omega)
    · by_cases h3 : u < 3 * ringHalf Φ
      · by_cases hne : (u - 2 * ringHalf Φ) / edgeCnt Φ ≠
            slotVar Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)
        · rw [vertInc_r2_neq (by omega) h3 hne]; exact pok (by omega) (by omega) (by omega)
        · rw [not_ne_iff] at hne; rw [vertInc_r2_eq (by omega) h3 hne]
          have he : (u - 2 * ringHalf Φ) % edgeCnt Φ < edgeCnt Φ := Nat.mod_lt _ hE
          let kF : Fin 21 := ⟨2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3), by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * ringHalf Φ + 16 * ((u - 2 * ringHalf Φ) % edgeCnt Φ / 3))
            kF (by omega)
          have hlen := (clauseIncLocal_props kF).2.2.1 (by dsimp [kF]; omega) (by dsimp [kF]; omega)
          have hre : 2 * (u - 2 * ringHalf Φ) + (if slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)
              then 0 else 1) < 2 * ringHalf Φ := by split_ifs <;> omega
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ by have := (hbd _ hm).1; omega, hnd⟩,
            by simp only [List.length_cons, List.length_map]
               rw [show 2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3) = kF.val from rfl]; omega,
            fun t ht ↦ by rcases List.mem_cons.mp ht with rfl | ht <;> [omega; exact (hbd _ ht).2]⟩
      · by_cases h4 : u < 3 * ringHalf Φ + edgeCnt Φ
        · rw [vertInc_r3 (by omega) h4]; have he : u - 3 * ringHalf Φ < edgeCnt Φ := by omega
          have hsv := mul_edge_lt_ringHalf (slotVar_lt he) he
          have hre : 2 * (slotVar Φ (u - 3 * ringHalf Φ) * edgeCnt Φ + (u - 3 * ringHalf Φ)) +
              (if slotPol Φ (u - 3 * ringHalf Φ) then 1 else 0) < 2 * ringHalf Φ := by
            split_ifs <;> omega
          let kT : Fin 21 := ⟨2 * ((u - 3 * ringHalf Φ) % 3) + 1, by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * ringHalf Φ + 16 * ((u - 3 * ringHalf Φ) / 3)) kT (by omega)
          have hlen := (clauseIncLocal_props kT).2.2.2.1 (by dsimp [kT]; omega)
            (by dsimp [kT]; omega)
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ by have := (hbd _ hm).1; omega, hnd⟩,
            Or.inr (by simp only [List.length_cons, List.length_map]
                       rw [show 2 * ((u - 3 * ringHalf Φ) % 3) + 1 = kT.val from rfl, hlen]),
            fun t ht ↦ by rcases List.mem_cons.mp ht with rfl | ht <;> [omega; exact (hbd _ ht).2]⟩
        · rw [vertInc_r4 (by omega)]
          let kF : Fin 21 := ⟨6 + (u - (3 * ringHalf Φ + edgeCnt Φ)) % 15, by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * ringHalf Φ + 16 * ((u - (3 * ringHalf Φ + edgeCnt Φ)) / 15))
            kF (by omega)
          refine ⟨hnd, ?_, fun t ht ↦ (hbd _ ht).2⟩
          simpa [List.length_map] using (clauseIncLocal_props kF).2.2.2.2 (by dsimp [kF]; omega)

/-- Class-`c` component of `tripleVerts Φ t`. -/
def tvByCls (Φ : ThreeSATInstance) (t c : ℕ) : ℕ :=
  if c = 0 then (tripleVerts Φ t).1
  else if c = 1 then (tripleVerts Φ t).2.1 else (tripleVerts Φ t).2.2

lemma localVertToGlobal_ge (Φ : ThreeSATInstance) (j k : ℕ) :
    2 * ringHalf Φ ≤ localVertToGlobal Φ j k := by dsimp [localVertToGlobal]; split_ifs <;> omega

lemma localVertToGlobal_inj {Φ : ThreeSATInstance} {j₁ j₂ k₁ k₂ : ℕ}
    (hj₁ : j₁ < Φ.clauses.length) (hj₂ : j₂ < Φ.clauses.length) (hk₁ : k₁ < 21) (hk₂ : k₂ < 21)
    (heq : localVertToGlobal Φ j₁ k₁ = localVertToGlobal Φ j₂ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hE_eq : edgeCnt Φ = 3 * Φ.clauses.length := rfl
  have rg {j k : ℕ} (hj : j < Φ.clauses.length) (hk : k < 21) :
      (k < 6 ∧ k % 2 = 0 → localVertToGlobal Φ j k < 3 * ringHalf Φ) ∧
      (k < 6 ∧ k % 2 ≠ 0 → 3 * ringHalf Φ ≤ localVertToGlobal Φ j k ∧
        localVertToGlobal Φ j k < 3 * ringHalf Φ + edgeCnt Φ) ∧
      (6 ≤ k → 3 * ringHalf Φ + edgeCnt Φ ≤ localVertToGlobal Φ j k) := by
    dsimp [localVertToGlobal]; split_ifs with h6 h2
    · have he : 3 * j + k / 2 < edgeCnt Φ := by omega
      have := mul_edge_lt_ringHalf (slotVar_lt he) he; exact ⟨fun _ ↦ by omega, by omega, by omega⟩
    · exact ⟨by omega, fun _ ↦ by omega, by omega⟩
    · exact ⟨by omega, by omega, fun _ ↦ by omega⟩
  have b1 := rg hj₁ hk₁; have b2 := rg hj₂ hk₂
  by_cases h61 : k₁ < 6 <;> by_cases h62 : k₂ < 6
  · by_cases hp1 : k₁ % 2 = 0 <;> by_cases hp2 : k₂ % 2 = 0
    · have h1 := b1.1 ⟨h61, hp1⟩; have h2 := b2.1 ⟨h62, hp2⟩
      dsimp [localVertToGlobal] at heq; simp only [h61, h62, hp1, hp2, ↓reduceIte] at heq
      have he1 : 3 * j₁ + k₁ / 2 < edgeCnt Φ := by omega
      have he2 : 3 * j₂ + k₂ / 2 < edgeCnt Φ := by omega
      have hm := congrArg (· % edgeCnt Φ) (show slotVar Φ (3 * j₁ + k₁ / 2) * edgeCnt Φ +
        (3 * j₁ + k₁ / 2) = slotVar Φ (3 * j₂ + k₂ / 2) * edgeCnt Φ + (3 * j₂ + k₂ / 2) by omega)
      rw [(div_mod_mul_left he1).2, (div_mod_mul_left he2).2] at hm; omega
    · have := b1.1 ⟨h61, hp1⟩; have := b2.2.1 ⟨h62, hp2⟩; omega
    · have := b1.2.1 ⟨h61, hp1⟩; have := b2.1 ⟨h62, hp2⟩; omega
    · dsimp [localVertToGlobal] at heq; simp only [h61, h62, hp1, hp2, ↓reduceIte] at heq; omega
  · by_cases hp1 : k₁ % 2 = 0 <;> [have := b1.1 ⟨h61, hp1⟩; have := b1.2.1 ⟨h61, hp1⟩] <;>
      have := b2.2.2 (by omega) <;> omega
  · by_cases hp2 : k₂ % 2 = 0 <;> [have := b2.1 ⟨h62, hp2⟩; have := b2.2.1 ⟨h62, hp2⟩] <;>
      have := b1.2.2 (by omega) <;> omega
  · dsimp [localVertToGlobal] at heq; simp only [h61, h62, ↓reduceIte] at heq; omega

lemma mem_vertInc_iff {Φ : ThreeSATInstance} {u t : ℕ} (hu : u < numVerts Φ)
    (ht : t < numTriples Φ) :
    t ∈ vertInc Φ u ↔ tvByCls Φ t (vcls Φ.numVars Φ.clauses.length u) = u := by
  have hmcl : 0 < Φ.clauses.length := Nat.pos_of_ne_zero fun h ↦ by simp [numVerts, h] at hu
  have hE_eq : edgeCnt Φ = 3 * Φ.clauses.length := rfl; have hE : 0 < edgeCnt Φ := by omega
  have hV_eq := numVerts_eq Φ; have hm_eq := numTriples_eq Φ
  have ⟨_, _, _, hc0, hc1, hc2⟩ := tripleVerts_props ht
  rw [show tvByCls Φ t (vcls Φ.numVars Φ.clauses.length u) = u ↔ (tripleVerts Φ t).1 = u ∨
      (tripleVerts Φ t).2.1 = u ∨ (tripleVerts Φ t).2.2 = u from ⟨fun h ↦ by
    dsimp [tvByCls] at h; split_ifs at h <;> tauto, fun h ↦ by
    rcases h with rfl | rfl | rfl <;> simp [tvByCls, hc0, hc1, hc2]⟩]
  have hcl_iff (j0 : ℕ) (hj0 : j0 < Φ.clauses.length) (k0 : Fin 21)
      (hu_eq : u = localVertToGlobal Φ j0 k0.val) (ht2 : 2 * ringHalf Φ ≤ t) :
      t ∈ (clauseIncLocal k0.val).map (fun r ↦ 2 * ringHalf Φ + 16 * j0 + r) ↔
        (tripleVerts Φ t).1 = u ∨ (tripleVerts Φ t).2.1 = u ∨ (tripleVerts Φ t).2.2 = u := by
    let j := (t - 2 * ringHalf Φ) / 16
    let r : Fin 16 := ⟨(t - 2 * ringHalf Φ) % 16, Nat.mod_lt _ (by decide)⟩
    have hj : j < Φ.clauses.length := by dsimp [j]; omega
    dsimp [tripleVerts]; simp only [show ¬t < 2 * ringHalf Φ by omega, ↓reduceIte]
    have hltp := clauseTripleLocal_props r; constructor
    · intro hmem; rcases List.mem_map.mp hmem with ⟨r', hr', hteq⟩
      have hr'_lt := (clauseIncLocal_props k0).2.1 r' hr'
      have hdm := div_mod_mul_right (a := j0) hr'_lt
      have hj' : j = j0 := by dsimp [j]; rw [← hteq, show 2 * ringHalf Φ + 16 * j0 + r' -
        2 * ringHalf Φ = 16 * j0 + r' by omega, hdm.1]
      have hr_val : (t - 2 * ringHalf Φ) % 16 = r' := by
        rw [← hteq, show 2 * ringHalf Φ + 16 * j0 + r' - 2 * ringHalf Φ = 16 * j0 + r' by omega,
          hdm.2]
      have hfin : (⟨(t - 2 * ringHalf Φ) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) =
          ⟨r', hr'_lt⟩ := Fin.ext hr_val
      rw [show (t - 2 * ringHalf Φ) / 16 = j0 from hj', hfin]
      rcases (clauseTripleLocal_mem_iff ⟨r', hr'_lt⟩ k0).mp hr' with h | h | h <;>
        rw [← h, ← hu_eq] <;> tauto
    · intro hor; rcases hor with h | h | h <;> rw [hu_eq] at h <;>
        obtain ⟨rfl, hk⟩ := localVertToGlobal_inj hj hj0 (by first | exact hltp.1 | exact hltp.2.1 |
          exact hltp.2.2.1) k0.isLt h <;>
        exact List.mem_map.mpr ⟨r.val, (clauseTripleLocal_mem_iff r k0).mpr (by
          dsimp [r]; simp [hk.symm]), by dsimp [j, r]; omega⟩
  by_cases ht2 : t < 2 * ringHalf Φ
  · let q := t / 2; let v := q / edgeCnt Φ; let e := q % edgeCnt Φ
    let aV := v * edgeCnt Φ + (if t % 2 = 0 then e else (e + 1) % edgeCnt Φ)
    let bV := ringHalf Φ + q
    let zV := if v = slotVar Φ e then (if ((t % 2 == 0) == slotPol Φ e) = true
      then 2 * ringHalf Φ + q else 3 * ringHalf Φ + e) else 2 * ringHalf Φ + q
    have hq : q < ringHalf Φ := by omega
    have hv : v < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by dsimp [ringHalf] at hq; rw [Nat.mul_comm]; exact hq)
    have ha_lt : aV < ringHalf Φ := mul_edge_lt_ringHalf hv (by split_ifs <;> exact Nat.mod_lt _ hE)
    have hz_bd : 2 * ringHalf Φ ≤ zV ∧ zV < 3 * ringHalf Φ + edgeCnt Φ := by
      have he := Nat.mod_lt q hE; dsimp [zV]; split_ifs <;> omega
    have hring_tv : tripleVerts Φ t = if e % 3 = 0 then (zV, bV, aV) else (bV, zV, aV) := by
      dsimp only [tripleVerts]; simp only [ht2, ↓reduceIte]; rfl
    have hring_or : ((tripleVerts Φ t).1 = u ∨ (tripleVerts Φ t).2.1 = u ∨
        (tripleVerts Φ t).2.2 = u) ↔ (aV = u ∨ bV = u ∨ zV = u) := by
      rw [hring_tv]; by_cases hm : e % 3 = 0 <;> simp only [hm, ↓reduceIte] <;> tauto
    rw [hring_or]
    by_cases h1 : u < ringHalf Φ
    · rw [vertInc_r0 h1, show (aV = u ∨ bV = u ∨ zV = u) ↔ aV = u by omega]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hdm1 := Nat.div_add_mod q (edgeCnt Φ); rw [Nat.mul_comm] at hdm1
      have hdm2 := Nat.div_add_mod u (edgeCnt Φ); rw [Nat.mul_comm] at hdm2
      have hpe : (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1) < edgeCnt Φ := by
        have := Nat.mod_lt u hE; split_ifs <;> omega
      constructor
      · rintro (rfl | rfl)
        · have hq0 : (2 * u) / 2 = u := by omega
          have hm0 : (2 * u) % 2 = 0 := by omega
          dsimp [aV, v, e, q]; rw [hq0, hm0]; simp only [↓reduceIte, hdm2]
        · have hq' : (2 * (u / edgeCnt Φ * edgeCnt Φ + (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1
              else u % edgeCnt Φ - 1)) + 1) / 2 = u / edgeCnt Φ * edgeCnt Φ +
              (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1) := by omega
          have hm' : (2 * (u / edgeCnt Φ * edgeCnt Φ + (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1
              else u % edgeCnt Φ - 1)) + 1) % 2 = 1 := by omega
          have hd := div_mod_mul_left (a := u / edgeCnt Φ) hpe
          dsimp [aV, v, e, q]; rw [hq', hd.1, hd.2, hm']; simp only [one_ne_zero, ↓reduceIte]
          split_ifs with hz
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ edgeCnt Φ), Nat.mod_self, ← hz, hdm2]
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ u % edgeCnt Φ),
              Nat.mod_eq_of_lt (Nat.mod_lt u hE), hdm2]
      · intro ha; by_cases hb0 : t % 2 = 0
        · left; dsimp [aV, v, e] at ha; simp only [hb0, ↓reduceIte, hdm1] at ha
          dsimp [q] at ha; omega
        · right; dsimp [aV, v, e] at ha; simp only [hb0, ↓reduceIte] at ha
          have hm1 := div_mod_mul_left (a := v) (Nat.mod_lt (e + 1) hE)
          have hm2 := div_mod_mul_left (a := u / edgeCnt Φ) (Nat.mod_lt u hE)
          have hd : v = u / edgeCnt Φ := by rw [← hm1.1, ← hm2.1, ha, hdm2]
          have hm : (e + 1) % edgeCnt Φ = u % edgeCnt Φ := by rw [← hm1.2, ← hm2.2, ha, hdm2]
          have he_lt : e < edgeCnt Φ := Nat.mod_lt q hE; have hu_lt := Nat.mod_lt u hE
          have he_eq : e = if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1 := by
            by_cases hwrap : e + 1 = edgeCnt Φ
            · rw [hwrap, Nat.mod_self] at hm; simp [hm.symm]; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hm; split_ifs <;> omega
          have hq_eq : q = v * edgeCnt Φ + e := hdm1.symm
          have ht_eq : t = 2 * q + 1 := by dsimp [q]; omega
          rw [ht_eq, hq_eq, hd, he_eq]
    · by_cases h2 : u < 2 * ringHalf Φ
      · rw [vertInc_r1 (by omega) h2, show (aV = u ∨ bV = u ∨ zV = u) ↔ bV = u by omega]
        simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp [bV, q]; omega
      · by_cases h3 : u < 3 * ringHalf Φ
        · by_cases hne : (u - 2 * ringHalf Φ) / edgeCnt Φ ≠
              slotVar Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)
          · rw [vertInc_r2_neq (by omega) h3 hne,
              show (aV = u ∨ bV = u ∨ zV = u) ↔ zV = u by omega]
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro (ht_eq | ht_eq) <;>
                (have hq' : q = u - 2 * ringHalf Φ := by dsimp [q]; omega) <;>
                (dsimp only [zV, v, e]; split_ifs with hsv <;>
                  [exact absurd (hq' ▸ hsv) hne; exact absurd (hq' ▸ hsv) hne; omega])
            · intro h; dsimp only [zV, v, e] at h; split_ifs at h <;> dsimp [q] at h <;> omega
          · rw [not_ne_iff] at hne; rw [vertInc_r2_eq (by omega) h3 hne,
              show (aV = u ∨ bV = u ∨ zV = u) ↔ zV = u by omega, List.mem_cons]
            have hmem : ¬t ∈ (clauseIncLocal (2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3))).map
                fun r ↦ 2 * ringHalf Φ + 16 * ((u - 2 * ringHalf Φ) % edgeCnt Φ / 3) + r := by
              intro hm; rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            simp only [hmem, or_false]; constructor
            · intro h; have hq' : q = u - 2 * ringHalf Φ := by
                cases hsp : slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;> (dsimp [q]; omega)
              dsimp only [zV, v, e]; split_ifs with hsv hpol
              · omega
              · exfalso; apply hpol; rw [hq']
                cases hsp : slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;>
                  simp [h, show ∀ k, (2 * k) % 2 = 0 from fun _ ↦ by omega,
                    show ∀ k, (2 * k + 1) % 2 = 1 from fun _ ↦ by omega]
              · omega
            · intro h; dsimp only [zV, v, e] at h; split_ifs at h with hsv hpol
              · have hq' : t / 2 = u - 2 * ringHalf Φ := by dsimp [q] at h; omega
                dsimp [q] at hpol; rw [hq'] at hpol
                rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht0 <;>
                  cases hsp : slotPol Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ) <;>
                  simp [ht0, hsp] at hpol ⊢ <;> omega
              · omega
              · exfalso; apply hsv; rw [show q = u - 2 * ringHalf Φ by dsimp [q] at h ⊢; omega]
                exact hne
        · by_cases h4 : u < 3 * ringHalf Φ + edgeCnt Φ
          · rw [vertInc_r3 (by omega) h4, show (aV = u ∨ bV = u ∨ zV = u) ↔ zV = u by omega,
              List.mem_cons]
            have hmem : ¬t ∈ (clauseIncLocal (2 * ((u - 3 * ringHalf Φ) % 3) + 1)).map
                fun r ↦ 2 * ringHalf Φ + 16 * ((u - 3 * ringHalf Φ) / 3) + r := by
              intro hm; rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            simp only [hmem, or_false]
            have hdiv := Nat.div_add_mod (t / 2) (edgeCnt Φ); rw [Nat.mul_comm] at hdiv
            constructor
            · intro h; have he : u - 3 * ringHalf Φ < edgeCnt Φ := by omega
              have hlt := mul_edge_lt_ringHalf (slotVar_lt he) he
              have hm := div_mod_mul_left (a := slotVar Φ (u - 3 * ringHalf Φ)) he
              have hq' : q = slotVar Φ (u - 3 * ringHalf Φ) * edgeCnt Φ +
                  (u - 3 * ringHalf Φ) := by
                cases hsp : slotPol Φ (u - 3 * ringHalf Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;> (dsimp [q]; omega)
              dsimp only [zV, v, e]; split_ifs with hsv hpol
              · cases hsp : slotPol Φ (u - 3 * ringHalf Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;>
                  (rw [hq', hm.2, h, hsp] at hpol; simp at hpol)
              · rw [hq', hm.2]; omega
              · exfalso; apply hsv; rw [hq', hm.1, hm.2]
            · intro h; dsimp only [zV, v, e] at h; split_ifs at h with hsv hpol <;> try omega
              have heq : q % edgeCnt Φ = u - 3 * ringHalf Φ := by omega
              have hq_eq : t / 2 = slotVar Φ (u - 3 * ringHalf Φ) * edgeCnt Φ +
                  (u - 3 * ringHalf Φ) := by dsimp [q] at *; rw [← hdiv, hsv, heq]
              rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht0 <;>
                cases hsp : slotPol Φ (u - 3 * ringHalf Φ) <;>
                simp [ht0, heq, hsp] at hpol ⊢ <;> omega
          · rw [vertInc_r4 (by omega)]; constructor
            · intro hm; rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            · rintro (rfl | rfl | rfl) <;> have := hz_bd.2 <;> dsimp [bV] at * <;> omega
  · have hge := localVertToGlobal_ge Φ ((t - 2 * ringHalf Φ) / 16)
    have htv_ge : 2 * ringHalf Φ ≤ (tripleVerts Φ t).1 ∧
        2 * ringHalf Φ ≤ (tripleVerts Φ t).2.1 ∧ 2 * ringHalf Φ ≤ (tripleVerts Φ t).2.2 := by
      dsimp [tripleVerts]; simp only [ht2, ↓reduceIte]; exact ⟨hge _, hge _, hge _⟩
    by_cases h1 : u < ringHalf Φ
    · rw [vertInc_r0 h1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hpe : (if u % edgeCnt Φ = 0 then edgeCnt Φ - 1 else u % edgeCnt Φ - 1) < edgeCnt Φ := by
        have := Nat.mod_lt u hE; split_ifs <;> omega
      have hlt2 := mul_edge_lt_ringHalf
        (Nat.div_lt_of_lt_mul (by dsimp [ringHalf] at h1; rw [Nat.mul_comm]; exact h1)) hpe
      constructor <;> [rintro (rfl | rfl) <;> omega; rintro (h | h | h) <;> omega]
    · by_cases h2 : u < 2 * ringHalf Φ
      · rw [vertInc_r1 (by omega) h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor <;> [rintro (rfl | rfl) <;> omega; rintro (h | h | h) <;> omega]
      · by_cases h3 : u < 3 * ringHalf Φ
        · by_cases hne : (u - 2 * ringHalf Φ) / edgeCnt Φ ≠
              slotVar Φ ((u - 2 * ringHalf Φ) % edgeCnt Φ)
          · rw [vertInc_r2_neq (by omega) h3 hne]
            simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor
            · rintro (rfl | rfl) <;> omega
            · intro hor; exfalso
              have hp := clauseTripleLocal_props
                ⟨(t - 2 * ringHalf Φ) % 16, Nat.mod_lt _ (by decide)⟩
              have hbad : ∀ k < 21, localVertToGlobal Φ ((t - 2 * ringHalf Φ) / 16) k ≠ u := by
                intro k hk h; dsimp [localVertToGlobal] at h; split_ifs at h with h6 hp2
                · have he : 3 * ((t - 2 * ringHalf Φ) / 16) + k / 2 < edgeCnt Φ := by omega
                  have hdm := div_mod_mul_left
                    (a := slotVar Φ (3 * ((t - 2 * ringHalf Φ) / 16) + k / 2)) he
                  have hs : u - 2 * ringHalf Φ = slotVar Φ (3 * ((t - 2 * ringHalf Φ) / 16) +
                    k / 2) * edgeCnt Φ + (3 * ((t - 2 * ringHalf Φ) / 16) + k / 2) := by omega
                  apply hne; rw [hs, hdm.1, hdm.2]
                · omega
                · omega
              dsimp [tripleVerts] at hor; simp only [ht2, ↓reduceIte] at hor
              rcases hor with h | h | h
              · exact hbad _ hp.1 h
              · exact hbad _ hp.2.1 h
              · exact hbad _ hp.2.2.1 h
          · rw [not_ne_iff] at hne; rw [vertInc_r2_eq (by omega) h3 hne, List.mem_cons]
            have hne_t : t ≠ 2 * (u - 2 * ringHalf Φ) + (if slotPol Φ ((u - 2 * ringHalf Φ) %
                edgeCnt Φ) then 0 else 1) := by split_ifs <;> omega
            simp only [hne_t, false_or]
            have he : (u - 2 * ringHalf Φ) % edgeCnt Φ < edgeCnt Φ := Nat.mod_lt _ hE
            refine hcl_iff _ (by omega) ⟨2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3), by omega⟩ ?_
              (by omega)
            dsimp [localVertToGlobal]
            simp only [
              show 2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3) < 6 by omega,
              show (2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3)) % 2 = 0 by omega, ↓reduceIte,
              show 3 * ((u - 2 * ringHalf Φ) % edgeCnt Φ / 3) +
                2 * ((u - 2 * ringHalf Φ) % edgeCnt Φ % 3) / 2 =
                (u - 2 * ringHalf Φ) % edgeCnt Φ by omega, ← hne]
            have hdm := Nat.div_add_mod (u - 2 * ringHalf Φ) (edgeCnt Φ)
            rw [Nat.mul_comm] at hdm; omega
        · by_cases h4 : u < 3 * ringHalf Φ + edgeCnt Φ
          · rw [vertInc_r3 (by omega) h4, List.mem_cons]
            have he : u - 3 * ringHalf Φ < edgeCnt Φ := by omega
            have hlt := mul_edge_lt_ringHalf (slotVar_lt he) he
            have hne_t : t ≠ 2 * (slotVar Φ (u - 3 * ringHalf Φ) * edgeCnt Φ +
                (u - 3 * ringHalf Φ)) + (if slotPol Φ (u - 3 * ringHalf Φ) then 1 else 0) := by
              split_ifs <;> omega
            simp only [hne_t, false_or]
            refine hcl_iff _ (by omega) ⟨2 * ((u - 3 * ringHalf Φ) % 3) + 1, by omega⟩ ?_
              (by omega)
            dsimp [localVertToGlobal]
            simp only [show 2 * ((u - 3 * ringHalf Φ) % 3) + 1 < 6 by omega,
              show ¬(2 * ((u - 3 * ringHalf Φ) % 3) + 1) % 2 = 0 by omega, ↓reduceIte]; omega
          · rw [vertInc_r4 (by omega)]
            refine hcl_iff _ (by omega) ⟨6 + (u - (3 * ringHalf Φ + edgeCnt Φ)) % 15, by omega⟩
              ?_ (by omega)
            dsimp [localVertToGlobal]
            simp only [show ¬6 + (u - (3 * ringHalf Φ + edgeCnt Φ)) % 15 < 6 by omega, ↓reduceIte]
            omega

lemma sum_vertInc_eq_sum_tripleVerts (Φ : ThreeSATInstance) (g : ℕ → ℕ → ℤ) :
    (∑ u ∈ Finset.range (numVerts Φ),
      ((vertInc Φ u).map fun t ↦ g (vcls Φ.numVars Φ.clauses.length u) t).sum) =
      ∑ t ∈ Finset.range (numTriples Φ), (g 0 t + g 1 t + g 2 t) := by
  have lsum (L : List ℕ) (hnd : L.Nodup) (hbd : ∀ t ∈ L, t < numTriples Φ) (f : ℕ → ℤ) :
      (L.map f).sum = ∑ t ∈ Finset.range (numTriples Φ), if t ∈ L then f t else 0 := by
    induction L with | nil => simp | cons a L ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons, ih hnd.2
        fun t ht ↦ hbd t (List.mem_cons_of_mem _ ht)]
      have ha := Finset.mem_range.mpr (hbd a (List.mem_cons_self ..))
      rw [← Finset.add_sum_erase (s := Finset.range (numTriples Φ))
          (f := fun t ↦ if t ∈ a :: L then f t else 0) ha,
        ← Finset.add_sum_erase (s := Finset.range (numTriples Φ))
          (f := fun t ↦ if t ∈ L then f t else 0) ha]
      simp only [List.mem_cons_self, ↓reduceIte, hnd.1, zero_add]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ a := (Finset.mem_erase.mp ht).1; simp only [List.mem_cons, hne, false_or]
  rw [Finset.sum_congr rfl fun u hu ↦ lsum _ (vertInc_props (Finset.mem_range.mp hu)).1
      (vertInc_props (Finset.mem_range.mp hu)).2.2 _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.mp ht; have ⟨h0, h1, h2, hc0, hc1, hc2⟩ := tripleVerts_props ht'
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (numVerts Φ)) (t := Finset.range 3)
    (fun u _ ↦ Finset.mem_range.mpr (vcls_lt_three Φ.numVars Φ.clauses.length u))
    (fun u ↦ if t ∈ vertInc Φ u then g (vcls Φ.numVars Φ.clauses.length u) t else 0)]
  have hS (c : ℕ) (hc : c < 3) : (∑ u ∈ (Finset.range (numVerts Φ)).filter
      (fun u ↦ vcls Φ.numVars Φ.clauses.length u = c),
      if t ∈ vertInc Φ u then g (vcls Φ.numVars Φ.clauses.length u) t else 0) = g c t := by
    rw [← Finset.sum_filter]
    have hset : ((Finset.range (numVerts Φ)).filter (fun u ↦ vcls Φ.numVars Φ.clauses.length u = c)
        ).filter (fun u ↦ t ∈ vertInc Φ u) = {tvByCls Φ t c} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hu, hcu⟩, hmem⟩ ↦ ((mem_vertInc_iff hu ht').mp hmem).symm.trans (by rw [hcu]),
        ?_⟩
      rintro rfl; obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact ⟨⟨h0, hc0⟩, (mem_vertInc_iff h0 ht').mpr (by simp [tvByCls, hc0])⟩
      · exact ⟨⟨h1, hc1⟩, (mem_vertInc_iff h1 ht').mpr (by simp [tvByCls, hc1])⟩
      · exact ⟨⟨h2, hc2⟩, (mem_vertInc_iff h2 ht').mpr (by simp [tvByCls, hc2])⟩
    rw [hset, Finset.sum_singleton]; obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    · simp [tvByCls, hc0]
    · simp [tvByCls, hc1]
    · simp [tvByCls, hc2]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, hS 0 (by omega), hS 1 (by omega), hS 2 (by omega)]

private lemma sum_mul_period (p k : ℕ) (f : ℕ → ℤ) (hf : ∀ x, f (x + p) = f x) :
    ∑ x ∈ Finset.range (k * p), f x = (k : ℤ) * ∑ r ∈ Finset.range p, f r := by
  have hq (q r : ℕ) : f (q * p + r) = f r := by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, add_right_comm, hf, ih]
  induction k with | zero => simp | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl fun r _ ↦ hq k r]
    push_cast; ring

private lemma vcls_balance_int (Φ : ThreeSATInstance) :
    ∑ u ∈ Finset.range (numVerts Φ),
      (if vcls Φ.numVars Φ.clauses.length u = 0 then (2 : ℤ) else -1) = 0 := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | _
  · simp [numVerts, hm0]
  let f : ℕ → ℤ := fun u ↦ if vcls Φ.numVars Φ.clauses.length u = 0 then 2 else -1
  have hV : numVerts Φ = ringHalf Φ + ringHalf Φ + (ringHalf Φ + edgeCnt Φ) +
      15 * Φ.clauses.length := by rw [numVerts_eq]; ring
  rw [hV, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ u ∈ Finset.range (ringHalf Φ), f u = -(3 * (Φ.numVars : ℤ) * Φ.clauses.length) := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f u = -1 by
        simp [f, vcls_r0 (Finset.mem_range.mp hu)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [ringHalf, edgeCnt]; ring
  have h1 : ∑ u ∈ Finset.range (ringHalf Φ), f (ringHalf Φ + u) =
      3 * (Φ.numVars : ℤ) * Φ.clauses.length := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f (ringHalf Φ + u) =
        if u % 3 = 0 then (-1 : ℤ) else 2 by
      have hu' := Finset.mem_range.mp hu; dsimp [f]
      rw [vcls_r1 (by omega) (by omega), show ringHalf Φ + u - ringHalf Φ = u by omega,
        Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, by dsimp [edgeCnt]⟩]
      by_cases hm : u % 3 = 0 <;> simp [hm],
      show ringHalf Φ = (Φ.numVars * Φ.clauses.length) * 3 by dsimp [ringHalf, edgeCnt]; ring,
      sum_mul_period 3 _ _ fun x ↦ by simp [Nat.add_mod_right]]
    simp [Finset.sum_range_succ]; ring
  have h23 : ∑ u ∈ Finset.range (ringHalf Φ + edgeCnt Φ),
      f (ringHalf Φ + ringHalf Φ + u) = 0 := by
    have hc : ∀ u ∈ Finset.range (ringHalf Φ + edgeCnt Φ),
        f (ringHalf Φ + ringHalf Φ + u) = if u % 3 = 0 then (2 : ℤ) else -1 := fun u hu ↦ by
      have hu' := Finset.mem_range.mp hu; dsimp [f]
      by_cases hu2 : u < ringHalf Φ
      · rw [vcls_r2 (by omega) (by omega), show ringHalf Φ + ringHalf Φ + u - 2 * ringHalf Φ = u
          by omega, Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, by dsimp [edgeCnt]⟩]
        by_cases hm : u % 3 = 0 <;> simp [hm]
      · rw [vcls_r3 (by omega) (by omega), show ringHalf Φ + ringHalf Φ + u - 3 * ringHalf Φ =
          u - ringHalf Φ by omega]
        have hm_eq : (u - ringHalf Φ) % 3 = u % 3 := by
          rcases (⟨Φ.numVars * Φ.clauses.length, by dsimp [ringHalf, edgeCnt]; ring⟩ :
            3 ∣ ringHalf Φ) with ⟨k, hk⟩; omega
        rw [hm_eq]; by_cases hm : u % 3 = 0 <;> simp [hm]
    rw [Finset.sum_congr rfl hc,
      show ringHalf Φ + edgeCnt Φ = ((Φ.numVars + 1) * Φ.clauses.length) * 3 by
        dsimp [ringHalf, edgeCnt]; ring,
      sum_mul_period 3 _ _ fun x ↦ by simp [Nat.add_mod_right]]; simp [Finset.sum_range_succ]
  have h4 : ∑ u ∈ Finset.range (15 * Φ.clauses.length),
      f (ringHalf Φ + ringHalf Φ + (ringHalf Φ + edgeCnt Φ) + u) = 0 := by
    rw [Finset.sum_congr rfl fun u _ ↦ show f (ringHalf Φ + ringHalf Φ + (ringHalf Φ +
          edgeCnt Φ) + u) = if u % 15 < 5 then (2 : ℤ) else -1 by
        dsimp [f]; rw [vcls_r4 (by omega), show ringHalf Φ + ringHalf Φ + (ringHalf Φ +
          edgeCnt Φ) + u - (3 * ringHalf Φ + edgeCnt Φ) = u by omega]; dsimp only
        split_ifs <;> omega,
      show 15 * Φ.clauses.length = Φ.clauses.length * 15 by ring,
      sum_mul_period 15 _ _ fun x ↦ by simp [Nat.add_mod_right],
      show (∑ r ∈ Finset.range 15, if r % 15 < 5 then (2 : ℤ) else -1) = 0 by decide, mul_zero]
  linarith

/-! ### Section 3: Closed-Form Reduction, Sum, Distinctness, and Well-Formedness -/

/-- Packed `L`-item (`true` = real, `false` = dummy) for class `c` and triple `t`. -/
def lItem (V m c t : ℕ) (isReal : Bool) : ℕ :=
  let t1 := t + 1; let al := if c < 2 then 3 * m + t1 else 3 * m - 2 * t1
  let as_ := if c < 2 then 3 * m ^ 2 + t1 ^ 2 else 3 * m ^ 2 - 2 * t1 ^ 2
  digitPack V m (clsVal c) (2 * V ^ 2) (2 * V) as_ al (if isReal then 2 else if c = 0 then 4 else 1)

/-- Packed vertex item `p₀` with zero triple-signature offset for vertex `u`. -/
def pItem0 (V m c u dt : ℕ) : ℕ :=
  let c1 := if c = 0 then 1 else 0; let u1 := u + 1
  digitPack V m (clsVal c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) (3 * m ^ 2) (3 * m) dt

/-- Packed vertex item `pDiff` bridging edge signatures `e0` and `e1` for vertex `u`. -/
def pItemDiff (V m c u e0 e1 dt : ℕ) : ℕ :=
  let c1 := if c = 0 then 1 else 0; let u1 := u + 1
  let al := if c < 2 then 3 * m + (e0 + 1) - (e1 + 1) else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)
  let as_ := if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
    else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2
  digitPack V m (clsVal c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) as_ al dt

/-- Packed vertex incidence item `q` for vertex `u` and incident triple `e`. -/
def qItem (V m c u e dt : ℕ) : ℕ :=
  let c2 := if c = 2 then 1 else 2; let u1 := u + 1; let e1 := e + 1
  let al := if c < 2 then 3 * m - e1 else 3 * m + 2 * e1
  let as_ := if c < 2 then 3 * m ^ 2 - e1 ^ 2 else 3 * m ^ 2 + 2 * e1 ^ 2
  digitPack V m (clsVal c2) (2 * V ^ 2 - u1 ^ 2) (2 * V - u1) as_ al dt

/-- Six `L`-items emitted for triple index `t`. -/
def lChunk (Φ : ThreeSATInstance) (t : ℕ) : List ℕ :=
  let V := numVerts Φ; let m := numTriples Φ
  [lItem V m 0 t true, lItem V m 0 t false, lItem V m 1 t true,
   lItem V m 1 t false, lItem V m 2 t true, lItem V m 2 t false]

/-- Vertex item chunk (`4` items for degree `2`, `6` items for degree `3`) emitted for `u`. -/
def vertChunk (Φ : ThreeSATInstance) (u : ℕ) : List ℕ :=
  let V := numVerts Φ; let m := numTriples Φ
  let c := vcls Φ.numVars Φ.clauses.length u; let info := vertEdgeInfo Φ u
  if info.1 then
    [pItem0 V m c u (if c = 0 then 0 else 1), pItem0 V m c u (if c = 0 then 2 else 0),
     pItemDiff V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
     qItem V m c u info.2.2.2 (if c = 0 then 2 else 4),
     qItem V m c u info.2.1 (if c = 0 then 2 else 4),
     qItem V m c u info.2.1 (if c = 0 then 0 else 5)]
  else [pItem0 V m c u (if c = 0 then 0 else 3), pItem0 V m c u 2,
     qItem V m c u info.2.1 2, qItem V m c u info.2.2.1 2]

/-- Closed-form polynomial-time reduction mapping a 3-SAT instance `Φ : ThreeSATInstance` to a
`Restricted-3-Partition` list instance via degree-`{2, 3}` 3DM and 6-digit packed radix weights. -/
public def threeSATToRestrictedThreePartition (Φ : ThreeSATInstance) : List ℕ :=
  if Φ.clauses.length = 0 then [10, 12, 17]
  else (List.range (numTriples Φ)).flatMap (lChunk Φ) ++
    (List.range (numVerts Φ)).flatMap (vertChunk Φ)

/-- Closed-form unfolding of `Computability.threeSATToRestrictedThreePartition`. -/
public lemma threeSATToRestrictedThreePartition_def (Φ : ThreeSATInstance) :
    threeSATToRestrictedThreePartition Φ =
      if Φ.clauses.length = 0 then [10, 12, 17]
      else let mcl := Φ.clauses.length; let n := Φ.numVars; let E := 3 * mcl
        let nE := n * E; let m := (6 * n + 16) * mcl; let V := (9 * n + 18) * mcl
        let pack (d5 d4 d3 d2 d1 d0 : ℕ) : ℕ :=
          let m0 := 20; let m1 := m0 * (15 * m + 5); let m2 := m1 * (15 * m ^ 2 + 5)
          let m3 := m2 * (10 * V + 5); let m4 := m3 * (10 * V ^ 2 + 5)
          d5 * m4 + d4 * m3 + d3 * m2 + d2 * m1 + d1 * m0 + d0
        let clsV (c : ℕ) : ℕ := if c = 0 then 5 else if c = 1 then 6 else 8
        let sVar (e : ℕ) : ℕ := match e % 3 with
          | 0 => clauseLit1Var Φ (e / 3) | 1 => clauseLit2Var Φ (e / 3)
          | _ => clauseLit3Var Φ (e / 3)
        let sPol (e : ℕ) : Bool := match e % 3 with
          | 0 => clauseLit1Pol Φ (e / 3) | 1 => clauseLit2Pol Φ (e / 3)
          | _ => clauseLit3Pol Φ (e / 3)
        let vc (u : ℕ) : ℕ := if u < nE then 2
          else if u < 2 * nE then (if ((u - nE) % E) % 3 = 0 then 1 else 0)
          else if u < 3 * nE then (if ((u - 2 * nE) % E) % 3 = 0 then 0 else 1)
          else if u < 3 * nE + E then (if (u - 3 * nE) % 3 = 0 then 0 else 1)
          else let k := (u - (3 * nE + E)) % 15; if k < 5 then 0 else if k < 9 then 1 else 2
        let clL : List (Bool × ℕ × ℕ × ℕ) :=
          [(false,4,5,0),(false,8,10,0),(false,6,7,0),(true,9,11,12),(true,13,14,15),
           (false,4,5,0),(true,8,11,12),(false,6,7,0),(false,9,10,0),(false,0,5,0),
           (true,1,8,12),(true,2,9,11),(false,3,6,0),(true,7,10,14),(true,4,13,15)]
        let ve (u : ℕ) : Bool × ℕ × ℕ × ℕ :=
          if u < nE then let v := u / E; let e := u % E;
            (false, 2 * u, 2 * (v * E + (if e = 0 then E - 1 else e - 1)) + 1, 0)
          else if u < 2 * nE then let u' := u - nE; (false, 2 * u', 2 * u' + 1, 0)
          else if u < 3 * nE then let u' := u - 2 * nE; let v := u' / E; let e := u' % E
            if v ≠ sVar e then (false, 2 * u', 2 * u' + 1, 0)
            else let re := 2 * u' + (if sPol e then 0 else 1); let cb := 2 * nE + 16 * (e / 3)
              if e % 3 = 0 then (true, re, cb, cb + 1)
              else if e % 3 = 1 then (true, re, cb, cb + 2) else (false, re, cb + 13, 0)
          else if u < 3 * nE + E then let e := u - 3 * nE
            let re := 2 * (sVar e * E + e) + (if sPol e then 1 else 0)
            let cb := 2 * nE + 16 * (e / 3)
            if e % 3 = 0 then (true, re, cb + 2, cb + 3)
            else if e % 3 = 1 then (true, re, cb + 1, cb + 3) else (true, re, cb + 14, cb + 15)
          else let u' := u - (3 * nE + E); let cb := 2 * nE + 16 * (u' / 15)
            let info := clL.getD (u' % 15) (false, 0, 0, 0)
            (info.1, cb + info.2.1, cb + info.2.2.1, cb + info.2.2.2)
        let lChk (t : ℕ) : List ℕ :=
          let lI (c : ℕ) (isReal : Bool) : ℕ :=
            let t1 := t + 1; let al := if c < 2 then 3 * m + t1 else 3 * m - 2 * t1
            let as_ := if c < 2 then 3 * m ^ 2 + t1 ^ 2 else 3 * m ^ 2 - 2 * t1 ^ 2
            pack (clsV c) (2 * V ^ 2) (2 * V) as_ al (if isReal then 2 else if c = 0 then 4 else 1)
          [lI 0 true, lI 0 false, lI 1 true, lI 1 false, lI 2 true, lI 2 false]
        let vChk (u : ℕ) : List ℕ := let c := vc u; let info := ve u
          let c1 := if c = 0 then 1 else 0; let c2 := if c = 2 then 1 else 2; let u1 := u + 1
          let p0 (dt : ℕ) := pack (clsV c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) (3 * m ^ 2) (3 * m) dt
          let pD (e0 e1 dt : ℕ) : ℕ :=
            let al := if c < 2 then 3 * m + (e0 + 1) - (e1 + 1)
              else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)
            let as_ := if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
              else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2
            pack (clsV c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) as_ al dt
          let qI (e dt : ℕ) : ℕ :=
            let al := if c < 2 then 3 * m - (e + 1) else 3 * m + 2 * (e + 1)
            let as_ := if c < 2 then 3 * m ^ 2 - (e + 1) ^ 2 else 3 * m ^ 2 + 2 * (e + 1) ^ 2
            pack (clsV c2) (2 * V ^ 2 - u1 ^ 2) (2 * V - u1) as_ al dt
          if info.1 then
            [p0 (if c = 0 then 0 else 1), p0 (if c = 0 then 2 else 0),
             pD info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
             qI info.2.2.2 (if c = 0 then 2 else 4), qI info.2.1 (if c = 0 then 2 else 4),
             qI info.2.1 (if c = 0 then 0 else 5)]
          else [p0 (if c = 0 then 0 else 3), p0 2, qI info.2.1 2, qI info.2.2.1 2]
        (List.range m).flatMap lChk ++ (List.range V).flatMap vChk := by rfl

/-- Empty-formula evaluation of `threeSATToRestrictedThreePartition` to `[10, 12, 17]`. -/
@[simp] public theorem threeSATToRestrictedThreePartition_nil (n : ℕ) :
    threeSATToRestrictedThreePartition ⟨n, []⟩ = [10, 12, 17] := by
  rw [threeSATToRestrictedThreePartition_def]; simp

/-- Target triple sum `T` encoded by `digitPack V m`. -/
def targetT (V m : ℕ) : ℕ :=
  digitPack V m 19 (6 * V ^ 2) (6 * V) (9 * m ^ 2) (9 * m) 6

private lemma list_flatMap_range_length (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
private lemma list_flatMap_range_sum (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).sum = ∑ i ∈ Finset.range n, (f i).sum := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
private lemma sum_vertInc_length (Φ : ThreeSATInstance) :
    ∑ u ∈ Finset.range (numVerts Φ), (vertInc Φ u).length = 3 * numTriples Φ := by
  have h := sum_vertInc_eq_sum_tripleVerts Φ (fun _ _ ↦ (1 : ℤ))
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    show (1 : ℤ) + 1 + 1 = 3 by norm_num, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [mul_comm] at h; exact_mod_cast h

lemma xs_length_eq {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).length = 12 * numTriples Φ := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  simp only [threeSATToRestrictedThreePartition, hm0, ↓reduceIte, List.length_append,
    list_flatMap_range_length]
  have hL : ∑ t ∈ Finset.range (numTriples Φ), (lChunk Φ t).length = 6 * numTriples Φ := by
    simp [lChunk, Finset.sum_const, mul_comm]
  have hV : ∑ u ∈ Finset.range (numVerts Φ), (vertChunk Φ u).length = 6 * numTriples Φ := by
    have hvc : ∀ u, (vertChunk Φ u).length = 2 * (vertInc Φ u).length := fun u ↦ by
      dsimp [vertChunk, vertInc]; cases (vertEdgeInfo Φ u).1 <;> rfl
    simp_rw [hvc, ← Finset.mul_sum, sum_vertInc_length]; ring
  rw [hL, hV]; ring

/-- Signed linear triple signature used in `lItem`, `pItemDiff`, and `qItem`. -/
def tValZ (c t : ℕ) : ℤ := if c < 2 then (t : ℤ) + 1 else -2 * ((t : ℤ) + 1)
/-- Signed quadratic triple signature used in `lItem`, `pItemDiff`, and `qItem`. -/
def tSqZ (c t : ℕ) : ℤ := if c < 2 then ((t : ℤ) + 1) ^ 2 else -2 * ((t : ℤ) + 1) ^ 2

lemma lItem_cast {V m c t : ℕ} (ht : t < m) (b : Bool) :
    (lItem V m c t b : ℤ) = digitPackZ V m (clsVal c) (2 * (V : ℤ) ^ 2) (2 * V)
      (3 * (m : ℤ) ^ 2 + tSqZ c t) (3 * m + tValZ c t) (if b then 2 else if c = 0 then 4 else 1)
    := by
  have hs : (t + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : t + 1 ≤ m) 2
  dsimp [lItem, tSqZ, tValZ]; rw [natCast_digitPack]
  cases b <;> by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · by_cases hc0 : c = 0 <;> simp only [hc0, ↓reduceIte] <;> push_cast <;> rfl
  · rw [Nat.cast_sub (by omega : 2 * (t + 1) ≤ 3 * m),
      Nat.cast_sub (by omega : 2 * (t + 1) ^ 2 ≤ 3 * m ^ 2)]
    simp only [show c ≠ 0 by omega, ↓reduceIte]; push_cast; congr 1
  · push_cast; rfl
  · rw [Nat.cast_sub (by omega : 2 * (t + 1) ≤ 3 * m),
      Nat.cast_sub (by omega : 2 * (t + 1) ^ 2 ≤ 3 * m ^ 2)]; push_cast; congr 1

lemma pItem0_cast (V m c u dt : ℕ) :
    (pItem0 V m c u dt : ℤ) = digitPackZ V m (clsVal (if c = 0 then 1 else 0))
      (2 * (V : ℤ) ^ 2 + ((u : ℤ) + 1) ^ 2) (2 * V + (u + 1)) (3 * m ^ 2) (3 * m) dt := by
  dsimp [pItem0]; rw [natCast_digitPack]; push_cast; rfl

lemma pItemDiff_cast {V m c u e0 e1 dt : ℕ} (he0 : e0 < m) (he1 : e1 < m) :
    (pItemDiff V m c u e0 e1 dt : ℤ) = digitPackZ V m (clsVal (if c = 0 then 1 else 0))
      (2 * (V : ℤ) ^ 2 + ((u : ℤ) + 1) ^ 2) (2 * V + (u + 1))
      (3 * (m : ℤ) ^ 2 + tSqZ c e0 - tSqZ c e1) (3 * m + tValZ c e0 - tValZ c e1) dt := by
  have hs0 : (e0 + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ m) 2
  have hs1 : (e1 + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ m) 2
  dsimp [pItemDiff, tSqZ, tValZ]; rw [natCast_digitPack]
  by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte]
  · rw [Nat.cast_sub (by omega : e1 + 1 ≤ 3 * m + (e0 + 1)),
      Nat.cast_sub (by omega : (e1 + 1) ^ 2 ≤ 3 * m ^ 2 + (e0 + 1) ^ 2)]
    push_cast; rfl
  · rw [Nat.cast_sub (by omega : 2 * (e0 + 1) ≤ 3 * m + 2 * (e1 + 1)),
      Nat.cast_sub (by omega : 2 * (e0 + 1) ^ 2 ≤ 3 * m ^ 2 + 2 * (e1 + 1) ^ 2)]
    push_cast; dsimp [digitPackZ]; ring

lemma qItem_cast {V m c u e dt : ℕ} (hu : u < V) (he : e < m) :
    (qItem V m c u e dt : ℤ) = digitPackZ V m (clsVal (if c = 2 then 1 else 2))
      (2 * (V : ℤ) ^ 2 - ((u : ℤ) + 1) ^ 2) (2 * V - (u + 1))
      (3 * (m : ℤ) ^ 2 - tSqZ c e) (3 * m - tValZ c e) dt := by
  have hus : (u + 1) ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have hes : (e + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : e + 1 ≤ m) 2
  dsimp [qItem, tSqZ, tValZ]; rw [natCast_digitPack]
  rw [Nat.cast_sub (by omega : u + 1 ≤ 2 * V), Nat.cast_sub (by omega : (u + 1) ^ 2 ≤ 2 * V ^ 2)]
  by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte]
  · rw [Nat.cast_sub (by omega : e + 1 ≤ 3 * m), Nat.cast_sub (by omega : (e + 1) ^ 2 ≤ 3 * m ^ 2)]
    push_cast; congr 1
  · push_cast; congr 1

private lemma vertChunk_sum_int {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ) :
    let c := vcls Φ.numVars Φ.clauses.length u; let d : ℤ := (vertInc Φ u).length
    ((vertChunk Φ u).sum : ℤ) = digitPackZ (numVerts Φ) (numTriples Φ)
      (d * (19 - (clsVal c : ℤ))) (d * (4 * (numVerts Φ : ℤ) ^ 2)) (d * (4 * (numVerts Φ : ℤ)))
      (d * (6 * (numTriples Φ : ℤ) ^ 2) - ((vertInc Φ u).map (tSqZ c)).sum)
      (d * (6 * (numTriples Φ : ℤ)) - ((vertInc Φ u).map (tValZ c)).sum)
      (d * (if c = 0 then (2 : ℤ) else 5) + (if c = 0 then 2 else -1)) := by
  have ⟨_, _, hbd⟩ := vertInc_props hu; have hc3 := vcls_lt_three Φ.numVars Φ.clauses.length u
  have hcp : (clsVal (if vcls Φ.numVars Φ.clauses.length u = 0 then 1 else 0) : ℤ) +
      clsVal (if vcls Φ.numVars Φ.clauses.length u = 2 then 1 else 2) =
      19 - clsVal (vcls Φ.numVars Φ.clauses.length u) := by
    rcases (by omega : vcls Φ.numVars Φ.clauses.length u = 0 ∨ vcls Φ.numVars Φ.clauses.length u =
      1 ∨ vcls Φ.numVars Φ.clauses.length u = 2) with h | h | h <;> simp [h, clsVal]
  dsimp only [vertChunk, vertInc]; rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
  · have hm0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd _ (by simp [vertInc, hinfo])
    have hm1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd _ (by simp [vertInc, hinfo])
    simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil]
    push_cast; rw [pItem0_cast, pItem0_cast, qItem_cast hu hm0, qItem_cast hu hm1]
    simp only [← add_assoc, digitPackZ_add2]; congr 1
    exacts [by rw [← hcp]; ring, by ring, by ring, by ring, by ring,
      by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]]
  · have hm0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd _ (by simp [vertInc, hinfo])
    have hm1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd _ (by simp [vertInc, hinfo])
    have hm2 : (vertEdgeInfo Φ u).2.2.2 < numTriples Φ := hbd _ (by simp [vertInc, hinfo])
    simp only [↓reduceIte, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil]
    push_cast; rw [pItem0_cast, pItem0_cast, pItemDiff_cast hm0 hm1, qItem_cast hu hm2,
      qItem_cast hu hm0, qItem_cast hu hm0]
    simp only [← add_assoc, digitPackZ_add2]; congr 1
    exacts [by rw [← hcp]; ring, by ring, by ring, by ring, by ring,
      by by_cases hc0 : vcls Φ.numVars Φ.clauses.length u = 0 <;> simp [hc0]]

lemma xs_sum_eq {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).sum =
      4 * numTriples Φ * targetT (numVerts Φ) (numTriples Φ) := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  suffices h : ((threeSATToRestrictedThreePartition Φ).sum : ℤ) =
      ((4 * numTriples Φ * targetT (numVerts Φ) (numTriples Φ) : ℕ) : ℤ) from
    Nat.cast_injective h
  rw [show threeSATToRestrictedThreePartition Φ = (List.range (numTriples Φ)).flatMap (lChunk Φ) ++
      (List.range (numVerts Φ)).flatMap (vertChunk Φ) by
    simp [threeSATToRestrictedThreePartition, hm0]]
  rw [List.sum_append, list_flatMap_range_sum, list_flatMap_range_sum, Nat.cast_add,
    Nat.cast_sum, Nat.cast_sum]
  have hsum_const (f : ℕ → ℤ) : ∑ u ∈ Finset.range (numVerts Φ),
      ((vertInc Φ u).length : ℤ) * f (vcls Φ.numVars Φ.clauses.length u) =
      ∑ t ∈ Finset.range (numTriples Φ), (f 0 + f 1 + f 2) := by
    simpa [List.map_const', List.sum_replicate, nsmul_eq_mul] using
      sum_vertInc_eq_sum_tripleVerts Φ (fun c _ ↦ f c)
  have hL : ∑ t ∈ Finset.range (numTriples Φ), ((lChunk Φ t).sum : ℤ) =
      digitPackZ (numVerts Φ) (numTriples Φ) (38 * numTriples Φ)
        (12 * numTriples Φ * (numVerts Φ : ℤ) ^ 2) (12 * numTriples Φ * numVerts Φ)
        (18 * (numTriples Φ : ℤ) ^ 3) (18 * (numTriples Φ : ℤ) ^ 2) (12 * numTriples Φ) := by
    have ht1 : ∀ t ∈ Finset.range (numTriples Φ), ((lChunk Φ t).sum : ℤ) =
        digitPackZ (numVerts Φ) (numTriples Φ) 38 (12 * (numVerts Φ : ℤ) ^ 2) (12 * numVerts Φ)
          (18 * (numTriples Φ : ℤ) ^ 2) (18 * numTriples Φ) 12 := fun t ht ↦ by
      have htm := Finset.mem_range.mp ht
      simp only [lChunk, List.sum_cons, List.sum_nil, add_zero]; push_cast
      rw [lItem_cast htm, lItem_cast htm, lItem_cast htm, lItem_cast htm, lItem_cast htm,
        lItem_cast htm]
      simp only [← add_assoc, digitPackZ_add2, clsVal, tSqZ, tValZ]; norm_num; congr 1 <;> ring
    rw [Finset.sum_congr rfl ht1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, digitPackZ]; ring
  have hV : ∑ u ∈ Finset.range (numVerts Φ), ((vertChunk Φ u).sum : ℤ) =
      digitPackZ (numVerts Φ) (numTriples Φ) (38 * numTriples Φ)
        (12 * numTriples Φ * (numVerts Φ : ℤ) ^ 2) (12 * numTriples Φ * numVerts Φ)
        (18 * (numTriples Φ : ℤ) ^ 3) (18 * (numTriples Φ : ℤ) ^ 2) (12 * numTriples Φ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ vertChunk_sum_int (Finset.mem_range.mp hu), digitPackZ_sum]
    have hdeg : ∑ u ∈ Finset.range (numVerts Φ), ((vertInc Φ u).length : ℤ) = 3 * numTriples Φ := by
      exact_mod_cast sum_vertInc_length Φ
    have h1 : ∑ u ∈ Finset.range (numVerts Φ), ((vertInc Φ u).length : ℤ) *
        (19 - (clsVal (vcls Φ.numVars Φ.clauses.length u) : ℤ)) = 38 * (numTriples Φ : ℤ) := by
      rw [hsum_const (fun c ↦ 19 - (clsVal c : ℤ))]; simp [clsVal]; ring
    have h2 : ∑ u ∈ Finset.range (numVerts Φ), (((vertInc Φ u).length : ℤ) *
        (4 * (numVerts Φ : ℤ) ^ 2)) = 12 * (numTriples Φ : ℤ) * (numVerts Φ : ℤ) ^ 2 := by
      rw [← Finset.sum_mul, hdeg]; ring
    have h3 : ∑ u ∈ Finset.range (numVerts Φ), (((vertInc Φ u).length : ℤ) *
        (4 * (numVerts Φ : ℤ))) = 12 * (numTriples Φ : ℤ) * (numVerts Φ : ℤ) := by
      rw [← Finset.sum_mul, hdeg]; ring
    have h4 : ∑ u ∈ Finset.range (numVerts Φ), (((vertInc Φ u).length : ℤ) *
        (6 * (numTriples Φ : ℤ) ^ 2) -
        ((vertInc Φ u).map (tSqZ (vcls Φ.numVars Φ.clauses.length u))).sum) =
        18 * (numTriples Φ : ℤ) ^ 3 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, sum_vertInc_eq_sum_tripleVerts Φ tSqZ,
        Finset.sum_eq_zero (fun t _ ↦ by dsimp [tSqZ]; norm_num; ring)]; ring
    have h5 : ∑ u ∈ Finset.range (numVerts Φ), (((vertInc Φ u).length : ℤ) *
        (6 * (numTriples Φ : ℤ)) -
        ((vertInc Φ u).map (tValZ (vcls Φ.numVars Φ.clauses.length u))).sum) =
        18 * (numTriples Φ : ℤ) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, sum_vertInc_eq_sum_tripleVerts Φ tValZ,
        Finset.sum_eq_zero (fun t _ ↦ by dsimp [tValZ]; norm_num; ring)]; ring
    have h6 : ∑ u ∈ Finset.range (numVerts Φ), (((vertInc Φ u).length : ℤ) *
        (if vcls Φ.numVars Φ.clauses.length u = 0 then (2 : ℤ) else 5) +
        (if vcls Φ.numVars Φ.clauses.length u = 0 then (2 : ℤ) else -1)) =
        12 * (numTriples Φ : ℤ) := by
      rw [Finset.sum_add_distrib, vcls_balance_int,
        hsum_const (fun c ↦ if c = 0 then (2 : ℤ) else 5)]; norm_num; ring
    rw [h1, h2, h3, h4, h5, h6]
  rw [hL, hV]; dsimp [targetT]; rw [natCast_digitPack, digitPackZ_add2]
  push_cast; dsimp [digitPackZ]; ring

lemma lItem_bounds {V m c t : ℕ} (ht : t < m) (b : Bool) : digitBounds V m (2 * V ^ 2)
    (2 * V) (if c < 2 then 3 * m ^ 2 + (t + 1) ^ 2 else 3 * m ^ 2 - 2 * (t + 1) ^ 2)
    (if c < 2 then 3 * m + (t + 1) else 3 * m - 2 * (t + 1))
    (if b then 2 else if c = 0 then 4 else 1) := by
  have : (t + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine digitBounds_of_le (by omega) (by omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
lemma p0_bounds {V m u dt : ℕ} (hu : u < V) (hdt : dt ≤ 5) :
    digitBounds V m (2 * V ^ 2 + (u + 1) ^ 2) (2 * V + (u + 1)) (3 * m ^ 2) (3 * m) dt := by
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  exact digitBounds_of_le (by omega) (by omega) (by omega) (by omega) hdt
lemma pItemDiff_bounds {V m c u e0 e1 dt : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (hdt : dt ≤ 5) : digitBounds V m (2 * V ^ 2 + (u + 1) ^ 2) (2 * V + (u + 1))
    (if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
      else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2)
    (if c < 2 then 3 * m + (e0 + 1) - (e1 + 1) else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)) dt := by
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ m) 2
  have := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ m) 2
  refine digitBounds_of_le (by omega) (by omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) hdt
lemma qItem_bounds {V m c u e dt : ℕ} (hu : u < V) (he : e < m) (hdt : dt ≤ 5) :
    digitBounds V m (2 * V ^ 2 - (u + 1) ^ 2) (2 * V - (u + 1))
      (if c < 2 then 3 * m ^ 2 - (e + 1) ^ 2 else 3 * m ^ 2 + 2 * (e + 1) ^ 2)
      (if c < 2 then 3 * m - (e + 1) else 3 * m + 2 * (e + 1)) dt := by
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have := Nat.pow_le_pow_left (by omega : e + 1 ≤ m) 2
  refine digitBounds_of_le (by omega) (by omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) hdt
lemma clsVal_mem (c : ℕ) : clsVal c = 5 ∨ clsVal c = 6 ∨ clsVal c = 8 := by
  dsimp [clsVal]; split_ifs <;> omega

lemma vertChunk_digits {Φ : ThreeSATInstance} {u : ℕ} (hu : u < numVerts Φ) {x : ℕ}
    (hx : x ∈ vertChunk Φ u) :
    let V := numVerts Φ; let m := numTriples Φ
    ∃ d5 d4 d3 d2 d1 d0 : ℕ, x = digitPack V m d5 d4 d3 d2 d1 d0 ∧
      (d5 = 5 ∨ d5 = 6 ∨ d5 = 8) ∧ d4 ≤ 3 * V ^ 2 ∧ d3 ≤ 3 * V ∧ d2 ≤ 5 * m ^ 2 ∧
      d1 ≤ 5 * m ∧ d0 ≤ 5 ∧ (d3 = 2 * V + (u + 1) ∨ d3 = 2 * V - (u + 1)) := by
  have ⟨_, _, hbd⟩ := vertInc_props hu
  have hus := Nat.pow_le_pow_left (by omega : u + 1 ≤ numVerts Φ) 2
  have hm_e (e : ℕ) (he : e ∈ vertInc Φ u) : e + 1 ≤ numTriples Φ ∧ (e + 1) ^ 2 ≤ numTriples Φ ^ 2
    := ⟨show e < numTriples Φ from hbd e he, Nat.pow_le_pow_left (hbd e he) 2⟩
  dsimp [vertChunk] at hx; rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
  · have ⟨he0, hs0⟩ := hm_e (vertEdgeInfo Φ u).2.1 (by simp [vertInc, hinfo])
    have ⟨he1, hs1⟩ := hm_e (vertEdgeInfo Φ u).2.2.1 (by simp [vertInc, hinfo])
    simp only [hinfo, Bool.false_eq_true, ↓reduceIte, pItem0, qItem, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, rfl, clsVal_mem _,
      by omega, by omega, by first | omega | (split_ifs <;> omega),
      by first | omega | (split_ifs <;> omega), by first | omega | (split_ifs <;> omega),
      by first | left; rfl | right; rfl⟩
  · have ⟨he0, hs0⟩ := hm_e (vertEdgeInfo Φ u).2.1 (by simp [vertInc, hinfo])
    have ⟨he1, hs1⟩ := hm_e (vertEdgeInfo Φ u).2.2.1 (by simp [vertInc, hinfo])
    have ⟨he2, hs2⟩ := hm_e (vertEdgeInfo Φ u).2.2.2 (by simp [vertInc, hinfo])
    simp only [hinfo, ↓reduceIte, pItem0, pItemDiff, qItem, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, rfl,
      clsVal_mem _, by omega, by omega, by first | omega | (split_ifs <;> omega),
      by first | omega | (split_ifs <;> omega), by first | omega | (split_ifs <;> omega),
      by first | left; rfl | right; rfl⟩

lemma mem_xs_digits {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) {a : ℕ}
    (ha : a ∈ threeSATToRestrictedThreePartition Φ) :
    let V := numVerts Φ; let m := numTriples Φ
    ∃ d5 d4 d3 d2 d1 d0 : ℕ, a = digitPack V m d5 d4 d3 d2 d1 d0 ∧
      (d5 = 5 ∨ d5 = 6 ∨ d5 = 8) ∧ d4 ≤ 3 * V ^ 2 ∧ d3 ≤ 3 * V ∧
      d2 ≤ 5 * m ^ 2 ∧ d1 ≤ 5 * m ∧ d0 ≤ 5 := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  simp only [threeSATToRestrictedThreePartition, hm0, ↓reduceIte, List.mem_append,
    List.mem_flatMap, List.mem_range] at ha
  rcases ha with ⟨t, ht, hmem⟩ | ⟨u, hu, hmem⟩
  · have hts := Nat.pow_le_pow_left (by omega : t + 1 ≤ numTriples Φ) 2
    simp only [lChunk, lItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, rfl,
      clsVal_mem _, by omega, by omega, by split_ifs <;> omega, by split_ifs <;> omega,
      by split_ifs <;> omega⟩
  · obtain ⟨d5, d4, d3, d2, d1, d0, h1, h2, h3, h4, h5, h6, h7, _⟩ := vertChunk_digits hu hmem
    exact ⟨d5, d4, d3, d2, d1, d0, h1, h2, h3, h4, h5, h6, h7⟩

private lemma nodup_flatMap_range {n : ℕ} {f : ℕ → List ℕ} (hf : ∀ i < n, (f i).Nodup)
    (hdisj : ∀ i < n, ∀ j < n, ∀ x ∈ f i, x ∈ f j → i = j) : ((List.range n).flatMap f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nodup_append]
    refine ⟨ih (fun i hi ↦ hf i (by omega)) (fun i hi j hj ↦ hdisj i (by omega) j (by omega)),
      hf n (Nat.lt_succ_self n), fun x hx1 y hy hxy ↦ ?_⟩
    subst hxy; rcases List.mem_flatMap.mp hx1 with ⟨i, hi, hxi⟩
    exact absurd (hdisj i (by have := List.mem_range.mp hi; omega) n (Nat.lt_succ_self n) x hxi hy)
      (by have := List.mem_range.mp hi; omega)

lemma lItem_eq_iff {V m c₁ t₁ c₂ t₂ : ℕ} (hc1 : c₁ < 3) (hc2 : c₂ < 3)
    (ht1 : t₁ < m) (ht2 : t₂ < m) {b₁ b₂ : Bool} :
    lItem V m c₁ t₁ b₁ = lItem V m c₂ t₂ b₂ ↔ c₁ = c₂ ∧ t₁ = t₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  rcases (digitPack_eq_iff (lItem_bounds ht1 b₁) (lItem_bounds ht2 b₂)).mp h with
    ⟨h5, _, _, _, h1, h0⟩
  have hcc : c₁ = c₂ := by
    rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2) with rfl | rfl | rfl <;>
      first | rfl | simp [clsVal] at h5
  subst hcc; have htt : t₁ = t₂ := by split_ifs at h1 <;> omega
  subst htt; refine ⟨rfl, rfl, ?_⟩
  cases b₁ <;> cases b₂ <;>
    first | rfl | (simp only [Bool.false_eq_true, ↓reduceIte] at h0; split_ifs at h0 <;> omega)

lemma p0_ne_p0 {V m c u d₁ d₂ : ℕ} (hu : u < V) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) (hn : d₁ ≠ d₂)
    : pItem0 V m c u d₁ ≠ pItem0 V m c u d₂ := fun h ↦
  hn ((digitPack_eq_iff (p0_bounds hu h1) (p0_bounds hu h2)).mp h).2.2.2.2.2
lemma p0_ne_pD {V m c u e0 e1 d₁ d₂ : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) (hn : e0 ≠ e1) :
    pItem0 V m c u d₁ ≠ pItemDiff V m c u e0 e1 d₂ := fun h ↦ by
  have hh := ((digitPack_eq_iff (p0_bounds hu h1) (pItemDiff_bounds hu he0 he1 h2)).mp h).2.2.2.2.1
  split_ifs at hh <;> omega
lemma q_ne_q_e {V m c u e₁ e₂ d₁ d₂ : ℕ} (hu : u < V) (he1 : e₁ < m) (he2 : e₂ < m)
    (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) (hn : e₁ ≠ e₂) : qItem V m c u e₁ d₁ ≠ qItem V m c u e₂ d₂ :=
  fun h ↦ by
    have hh := ((digitPack_eq_iff (qItem_bounds hu he1 h1) (qItem_bounds hu he2 h2)).mp h).2.2.2.2.1
    split_ifs at hh <;> omega
lemma q_ne_q_dt {V m c u e d₁ d₂ : ℕ} (hu : u < V) (he : e < m) (h1 : d₁ ≤ 5)
    (h2 : d₂ ≤ 5) (hn : d₁ ≠ d₂) : qItem V m c u e d₁ ≠ qItem V m c u e d₂ := fun h ↦
  hn ((digitPack_eq_iff (qItem_bounds hu he h1) (qItem_bounds hu he h2)).mp h).2.2.2.2.2
lemma p0_ne_q {V m c u e d₁ d₂ : ℕ} (hu : u < V) (he : e < m) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) :
    pItem0 V m c u d₁ ≠ qItem V m c u e d₂ := fun h ↦ by
  have hh := ((digitPack_eq_iff (p0_bounds hu h1) (qItem_bounds hu he h2)).mp h).2.2.1; omega
lemma pD_ne_q {V m c u e0 e1 e d₁ d₂ : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (he : e < m) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) :
    pItemDiff V m c u e0 e1 d₁ ≠ qItem V m c u e d₂ := fun h ↦ by
  have hh :=
    ((digitPack_eq_iff (pItemDiff_bounds hu he0 he1 h1) (qItem_bounds hu he h2)).mp h).2.2.1
  omega

lemma xs_nodup {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).Nodup := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  rw [show threeSATToRestrictedThreePartition Φ =
      (List.range (numTriples Φ)).flatMap (lChunk Φ) ++
      (List.range (numVerts Φ)).flatMap (vertChunk Φ) by
    simp [threeSATToRestrictedThreePartition, hm0], List.nodup_append]
  have hL_nd : ((List.range (numTriples Φ)).flatMap (lChunk Φ)).Nodup := by
    refine nodup_flatMap_range (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ x hx₁ hx₂ ↦ ?_)
    · simp only [lChunk, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
        have := (lItem_eq_iff (by omega) (by omega) ht ht).mp h <;> simp_all
    · simp only [lChunk, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hx₂ with h | h | h | h | h | h <;>
        exact ((lItem_eq_iff (by omega) (by omega) ht₁ ht₂).mp h).2.1
  have hV_nd : ((List.range (numVerts Φ)).flatMap (vertChunk Φ)).Nodup := by
    refine nodup_flatMap_range (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ x hx₁ hx₂ ↦ ?_)
    · have ⟨hnd_e, _, hbd_e⟩ := vertInc_props hu
      dsimp [vertChunk]; rcases hinfo : (vertEdgeInfo Φ u).1 with _ | _
      · have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by simp [vertInc, hinfo])
        have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd_e _ (by simp [vertInc, hinfo])
        have hne : (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.1 := by
          simpa [vertInc, hinfo] using hnd_e
        simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨p0_ne_p0 hu (by split_ifs <;> omega) (by omega) (by split_ifs <;> omega),
          p0_ne_q hu he0 (by split_ifs <;> omega) (by omega),
          p0_ne_q hu he1 (by split_ifs <;> omega) (by omega)⟩,
          ⟨p0_ne_q hu he0 (by omega) (by omega), p0_ne_q hu he1 (by omega) (by omega)⟩,
          q_ne_q_e hu he0 he1 (by omega) (by omega) hne⟩
      · have he0 : (vertEdgeInfo Φ u).2.1 < numTriples Φ := hbd_e _ (by simp [vertInc, hinfo])
        have he1 : (vertEdgeInfo Φ u).2.2.1 < numTriples Φ := hbd_e _ (by simp [vertInc, hinfo])
        have he2 : (vertEdgeInfo Φ u).2.2.2 < numTriples Φ := hbd_e _ (by simp [vertInc, hinfo])
        have h012 : (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.1 ∧
            (vertEdgeInfo Φ u).2.1 ≠ (vertEdgeInfo Φ u).2.2.2 ∧
            (vertEdgeInfo Φ u).2.2.1 ≠ (vertEdgeInfo Φ u).2.2.2 := by
          have := hnd_e; simp only [vertInc, hinfo, ↓reduceIte, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at this
          exact ⟨this.1.1, this.1.2, this.2⟩
        simp only [↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨p0_ne_p0 hu ?_ ?_ ?_, p0_ne_pD hu he0 he1 ?_ ?_ h012.1, p0_ne_q hu he2 ?_ ?_,
          p0_ne_q hu he0 ?_ ?_, p0_ne_q hu he0 ?_ ?_⟩,
          ⟨p0_ne_pD hu he0 he1 ?_ ?_ h012.1, p0_ne_q hu he2 ?_ ?_, p0_ne_q hu he0 ?_ ?_,
           p0_ne_q hu he0 ?_ ?_⟩,
          ⟨pD_ne_q hu he0 he1 he2 ?_ ?_, pD_ne_q hu he0 he1 he0 ?_ ?_,
           pD_ne_q hu he0 he1 he0 ?_ ?_⟩,
          ⟨q_ne_q_e hu he2 he0 ?_ ?_ h012.2.1.symm, q_ne_q_e hu he2 he0 ?_ ?_ h012.2.1.symm⟩,
          q_ne_q_dt hu he0 ?_ ?_ ?_⟩ <;> (split_ifs <;> omega)
    · obtain ⟨_, _, _, _, _, _, rfl, _, h4a, h3a, h2a, h1a, h0a, hda⟩ := vertChunk_digits hu₁ hx₁
      obtain ⟨_, _, _, _, _, _, heq, _, h4b, h3b, h2b, h1b, h0b, hdb⟩ := vertChunk_digits hu₂ hx₂
      rcases (digitPack_eq_iff (digitBounds_of_le h4a h3a h2a h1a h0a)
        (digitBounds_of_le h4b h3b h2b h1b h0b)).mp heq with ⟨_, _, h3, _⟩; omega
  refine ⟨hL_nd, hV_nd, fun x hx₁ y hy hxy ↦ ?_⟩
  subst hxy; rcases List.mem_flatMap.mp hx₁ with ⟨t, ht, hxt⟩
  rcases List.mem_flatMap.mp hy with ⟨u, hu, hxu⟩
  have ht' : t < numTriples Φ := List.mem_range.mp ht
  have hu' : u < numVerts Φ := List.mem_range.mp hu
  obtain ⟨_, _, _, _, _, _, heq, _, h4, h3, h2, h1, h0, hdV⟩ := vertChunk_digits hu' hxu
  simp only [lChunk, List.mem_cons, List.not_mem_nil, or_false] at hxt
  rcases hxt with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have h := (digitPack_eq_iff (lItem_bounds ht' _) (digitBounds_of_le h4 h3 h2 h1 h0)).mp heq
     omega)

lemma xs_bounds {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length)
    {a : ℕ} (ha : a ∈ threeSATToRestrictedThreePartition Φ) :
    RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ) < 4 * a ∧
      2 * a < RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ) := by
  have hm_pos : 0 < numTriples Φ := by dsimp [numTriples]; exact Nat.mul_pos (by omega) hpos
  have hT : RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ) =
      targetT (numVerts Φ) (numTriples Φ) := by
    rw [RestrictedThreePartition.targetSum_def, xs_length_eq hpos, xs_sum_eq hpos,
      show 12 * numTriples Φ / 3 = 4 * numTriples Φ by omega,
      Nat.mul_div_cancel_left _ (by omega)]
  rw [hT]; obtain ⟨d5, d4, d3, d2, d1, d0, rfl, h5, h4, h3, h2, h1, h0⟩ := mem_xs_digits hpos ha
  have hba := digitPack_bounds (d5 := d5) (digitBounds_of_le h4 h3 h2 h1 h0)
  have hbt := digitPack_bounds (V := numVerts Φ) (m := numTriples Φ) (d5 := 19)
    (d4 := 6 * (numVerts Φ) ^ 2) (d3 := 6 * numVerts Φ) (d2 := 9 * (numTriples Φ) ^ 2)
    (d1 := 9 * numTriples Φ) (d0 := 6) ⟨by omega, by omega, by omega, by omega, by omega⟩
  dsimp [targetT] at hba hbt ⊢
  rcases h5 with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩

/-- Well-formedness of `threeSATToRestrictedThreePartition Φ` for every `Φ : ThreeSATInstance`. -/
public theorem threeSATToRestrictedThreePartition_wellFormed (Φ : ThreeSATInstance) :
    RestrictedThreePartition.IsWellFormed (threeSATToRestrictedThreePartition Φ) := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | hpos
  · simp only [threeSATToRestrictedThreePartition, hm0, ↓reduceIte]; decide
  have hm_pos : 0 < numTriples Φ := by dsimp [numTriples]; exact Nat.mul_pos (by omega) hpos
  refine ⟨by rw [xs_length_eq hpos]; omega, by rw [xs_length_eq hpos]; omega, xs_nodup hpos, ?_,
    fun a ha ↦ xs_bounds hpos ha⟩
  rw [xs_length_eq hpos, xs_sum_eq hpos, show 12 * numTriples Φ / 3 = 4 * numTriples Φ by omega]
  exact dvd_mul_right _ _

end Computability
