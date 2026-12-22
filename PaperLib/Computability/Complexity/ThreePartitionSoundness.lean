module

public import PaperLib.Computability.Complexity.ThreePartitionDecode

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the 3-SAT to Restricted 3-Partition Reduction

Proves soundness of `Computability.xs3`: if the reduced list
belongs to `restrictedThreePartitionLanguage`, then the input `ThreeSATInstance` belongs to
`threeSATLanguage`.

## Main declarations

- `Computability.xs3_sound`: soundness of the closed-form reduction
  from `threeSATLanguage` to `restrictedThreePartitionLanguage`.

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-- Six-digit mixed-radix packing over `(V, m)` for `ℕ` digits. -/
private def dP (V m d5 d4 d3 d2 d1 d0 : ℕ) : ℕ :=
  let m0 := 20; let m1 := m0 * (15 * m + 5); let m2 := m1 * (15 * m ^ 2 + 5)
  let m3 := m2 * (10 * V + 5); let m4 := m3 * (10 * V ^ 2 + 5)
  d5 * m4 + d4 * m3 + d3 * m2 + d2 * m1 + d1 * m0 + d0
private def dPZ (V m d5 d4 d3 d2 d1 d0 : ℤ) : ℤ :=
  let m0 : ℤ := 20; let m1 := m0 * (15 * m + 5); let m2 := m1 * (15 * m ^ 2 + 5)
  let m3 := m2 * (10 * V + 5); let m4 := m3 * (10 * V ^ 2 + 5)
  d5 * m4 + d4 * m3 + d3 * m2 + d2 * m1 + d1 * m0 + d0
private lemma cast_dP (V m a5 a4 a3 a2 a1 a0 : ℕ) :
    (dP V m a5 a4 a3 a2 a1 a0 : ℤ) = dPZ V m a5 a4 a3 a2 a1 a0 := by dsimp [dP, dPZ]
private lemma dPZ_sum (V m : ℤ) (s : Finset ℕ) (f5 f4 f3 f2 f1 f0 : ℕ → ℤ) :
    ∑ i ∈ s, dPZ V m (f5 i) (f4 i) (f3 i) (f2 i) (f1 i) (f0 i) = dPZ V m (∑ i ∈ s, f5 i)
      (∑ i ∈ s, f4 i) (∑ i ∈ s, f3 i) (∑ i ∈ s, f2 i) (∑ i ∈ s, f1 i) (∑ i ∈ s, f0 i) := by
  simp only [dPZ, Finset.sum_add_distrib, ← Finset.sum_mul]
private lemma dPZ_add2 (V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 : ℤ) :
    dPZ V m a5 a4 a3 a2 a1 a0 + dPZ V m b5 b4 b3 b2 b1 b0 =
      dPZ V m (a5 + b5) (a4 + b4) (a3 + b3) (a2 + b2) (a1 + b1) (a0 + b0) := by
  dsimp [dPZ]; ring
private lemma dP_add3 (V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 c5 c4 c3 c2 c1 c0 : ℕ) :
    dP V m a5 a4 a3 a2 a1 a0 + dP V m b5 b4 b3 b2 b1 b0 + dP V m c5 c4 c3 c2 c1 c0 =
      dP V m (a5 + b5 + c5) (a4 + b4 + c4) (a3 + b3 + c3) (a2 + b2 + c2)
        (a1 + b1 + c1) (a0 + b0 + c0) := by dsimp [dP]; ring
private lemma horner_eq {b a₁ r₁ a₂ r₂ : ℕ} (ha₁ : a₁ < b) (ha₂ : a₂ < b) :
    a₁ + b * r₁ = a₂ + b * r₂ ↔ a₁ = a₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩; have hm := congrArg (· % b) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hm
  subst hm; exact ⟨rfl, Nat.mul_left_cancel (Nat.zero_lt_of_lt ha₁) (Nat.add_left_cancel h)⟩
private def dB (V m d4 d3 d2 d1 d0 : ℕ) : Prop :=
  d0 < 20 ∧ d1 < 15 * m + 5 ∧ d2 < 15 * m ^ 2 + 5 ∧ d3 < 10 * V + 5 ∧ d4 < 10 * V ^ 2 + 5
private lemma dB_le {V m d4 d3 d2 d1 d0 : ℕ} (h4 : d4 ≤ 3 * V ^ 2) (h3 : d3 ≤ 3 * V)
    (h2 : d2 ≤ 5 * m ^ 2) (h1 : d1 ≤ 5 * m) (h0 : d0 ≤ 5) : dB V m d4 d3 d2 d1 d0 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩
private lemma dP_eq {V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 : ℕ}
    (ha : dB V m a4 a3 a2 a1 a0) (hb : dB V m b4 b3 b2 b1 b0) :
    dP V m a5 a4 a3 a2 a1 a0 = dP V m b5 b4 b3 b2 b1 b0 ↔
      a5 = b5 ∧ a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have heq (c5 c4 c3 c2 c1 c0 : ℕ) : dP V m c5 c4 c3 c2 c1 c0 = c0 + 20 * (c1 + (15 * m +
      5) * (c2 + (15 * m ^ 2 + 5) * (c3 + (10 * V + 5) * (c4 + (10 * V ^ 2 + 5) * c5)))) := by
    dsimp [dP]; ring
  rw [heq, heq, horner_eq ha.1 hb.1, horner_eq ha.2.1 hb.2.1, horner_eq ha.2.2.1 hb.2.2.1,
    horner_eq ha.2.2.2.1 hb.2.2.2.1, horner_eq ha.2.2.2.2 hb.2.2.2.2]; tauto
private def clsVal (c : ℕ) : ℕ := if c = 0 then 5 else if c = 1 then 6 else 8
private lemma pyth3 {x y z sx sy sz : ℤ} (hlin : x + y + z = 0) (hsq : sx + sy + sz = 0)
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
private lemma cs_3L {a b c : ℤ} (h1 : a + b - 2 * c = 0) (h2 : a ^ 2 + b ^ 2 - 2 * c ^ 2 = 0) :
    a = b ∧ b = c := by
  have hc : 2 * c = a + b := by omega
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by have := congrArg (· ^ 2) hc; linarith))
  exact ⟨hab, by omega⟩
private lemma cs_pair {t e0 e1 e2 : ℤ} (h1 : t + e0 = e1 + e2) (h2 : t ^ 2 + e0 ^ 2 = e1 ^ 2 + e2 ^
    2) :
    (t = e1 ∧ e0 = e2) ∨ (t = e2 ∧ e0 = e1) := by
  have hsq : (t - e0) ^ 2 = (e1 - e2) ^ 2 := by have := congrArg (· ^ 2) h1; linarith
  rcases mul_eq_zero.mp (by linarith : ((t - e0) - (e1 - e2)) * ((t - e0) + (e1 - e2)) = 0) with
    h | h <;> [left; right] <;> omega
private lemma dm_left {a b E : ℕ} (hb : b < E) : (a * E + b) / E = a ∧ (a * E + b) % E = b := by
  rw [Nat.mul_comm a E, Nat.mul_add_div (by omega : 0 < E), Nat.div_eq_of_lt hb, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb]; exact ⟨rfl, rfl⟩
private lemma dm_right {a b E : ℕ} (hb : b < E) : (E * a + b) / E = a ∧ (E * a + b) % E = b := by
  rw [Nat.mul_comm]; exact dm_left hb
private def eC (Φ : ThreeSATInstance) : ℕ := 3 * Φ.clauses.length
private def rH (Φ : ThreeSATInstance) : ℕ := Φ.numVars * eC Φ
/-- Total number of `t`-blocks (literal/clause triples) in the reduced 3-partition instance. -/
def nT (Φ : ThreeSATInstance) : ℕ := (6 * Φ.numVars + 16) * Φ.clauses.length
/-- Total number of `v`-nodes in the reduced 3-partition instance. -/
def nV (Φ : ThreeSATInstance) : ℕ := (9 * Φ.numVars + 18) * Φ.clauses.length
private lemma nT_eq (Φ : ThreeSATInstance) : nT Φ = 2 * rH Φ + 16 * Φ.clauses.length := by
  dsimp [nT, rH, eC]; ring
private lemma nV_eq (Φ : ThreeSATInstance) : nV Φ = 3 * rH Φ + eC Φ + 15 * Φ.clauses.length := by
  dsimp [nV, rH, eC]; ring
private lemma mul_e_lt_rH {Φ : ThreeSATInstance} {v e : ℕ} (hv : v < Φ.numVars) (he : e < eC Φ) :
    v * eC Φ + e < rH Φ := by
  have h1 := Nat.mul_le_mul_right (eC Φ) hv; rw [Nat.succ_mul] at h1; dsimp [rH]; omega
private def sVF (Φ : ThreeSATInstance) (e : ℕ) : ℕ := match e % 3 with
  | 0 => clauseLit1Var Φ (e / 3) | 1 => clauseLit2Var Φ (e / 3) | _ => clauseLit3Var Φ (e / 3)
private def sPF (Φ : ThreeSATInstance) (e : ℕ) : Bool := match e % 3 with
  | 0 => clauseLit1Pol Φ (e / 3) | 1 => clauseLit2Pol Φ (e / 3) | _ => clauseLit3Pol Φ (e / 3)
private lemma sVF_lt {Φ : ThreeSATInstance} {e : ℕ} (he : e < eC Φ) : sVF Φ e < Φ.numVars := by
  have hj : e / 3 < Φ.clauses.length := by dsimp [eC] at he; omega
  dsimp [sVF]; match hm : e % 3 with
  | 0 => rw [clauseLit1Var_of_lt hj]; exact (Φ.clauses[e / 3]'hj).1.1.isLt
  | 1 => rw [clauseLit2Var_of_lt hj]; exact (Φ.clauses[e / 3]'hj).2.1.1.isLt
  | 2 => rw [clauseLit3Var_of_lt hj]; exact (Φ.clauses[e / 3]'hj).2.2.1.isLt
  | _ + 3 => omega
private lemma slot_sat {Φ : ThreeSATInstance} (j : ℕ) (hj : j < Φ.clauses.length)
    (τ : Fin Φ.numVars → Bool) : (Φ.clauses[j]'hj).Satisfies τ ↔ ∃ s : Fin 3,
      τ ⟨sVF Φ (3 * j + s.val), sVF_lt (have := s.isLt; show 3 * j + s.val < eC Φ by
        dsimp [eC]; omega)⟩ = sPF Φ (3 * j + s.val) := by
  rw [ThreeSATClause.satisfies_iff]; constructor
  · rintro (h | h | h)
    · exact ⟨0, by simpa [sVF, sPF, show (3 * j + 0) / 3 = j by omega, hj] using h⟩
    · exact ⟨1, by simpa [sVF, sPF, show (3 * j + 1) / 3 = j by omega,
        show (3 * j + 1) % 3 = 1 by omega, hj] using h⟩
    · exact ⟨2, by simpa [sVF, sPF, show (3 * j + 2) / 3 = j by omega,
        show (3 * j + 2) % 3 = 2 by omega, hj] using h⟩
  · rintro ⟨s, hs⟩; fin_cases s <;> simp [sVF, sPF, hj,
      show (3 * j + 1) / 3 = j by omega, show (3 * j + 2) / 3 = j by omega] at hs <;> tauto
private def vcls (n mcl u : ℕ) : ℕ :=
  let E := 3 * mcl; let nE := n * E
  if u < nE then 2 else if u < 2 * nE then (if ((u - nE) % E) % 3 = 0 then 1 else 0)
  else if u < 3 * nE then (if ((u - 2 * nE) % E) % 3 = 0 then 0 else 1)
  else if u < 3 * nE + E then (if (u - 3 * nE) % 3 = 0 then 0 else 1)
  else let k := (u - (3 * nE + E)) % 15; if k < 5 then 0 else if k < 9 then 1 else 2
private abbrev vcF (Φ : ThreeSATInstance) (u : ℕ) : ℕ := vcls Φ.numVars Φ.clauses.length u
private lemma vc_lt3 (n mcl u : ℕ) : vcls n mcl u < 3 := by dsimp [vcls]; split_ifs <;> omega
private lemma vc_r0 {Φ : ThreeSATInstance} {u : ℕ} (h : u < rH Φ) : vcF Φ u = 2 := by
  dsimp [vcF, vcls]; simp only [show u < Φ.numVars * (3 * Φ.clauses.length) from h, ↓reduceIte]
private lemma vc_r1 {Φ : ThreeSATInstance} {u : ℕ} (h1 : rH Φ ≤ u) (h2 : u < 2 * rH Φ) :
    vcF Φ u = if ((u - rH Φ) % eC Φ) % 3 = 0 then 1 else 0 := by
  dsimp [vcF, vcls]
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by dsimp [rH, eC] at h1; omega,
    show u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) from h2, ↓reduceIte]
  rfl
private lemma vc_r2 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * rH Φ ≤ u) (h2 : u < 3 * rH Φ) :
    vcF Φ u = if ((u - 2 * rH Φ) % eC Φ) % 3 = 0 then 0 else 1 := by
  dsimp [vcF, vcls]
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by dsimp [rH, eC] at h1; omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by dsimp [rH, eC] at h1; omega,
    show u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) from h2, ↓reduceIte]
  rfl
private lemma vc_r3 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * rH Φ ≤ u) (h2 : u < 3 * rH Φ + eC Φ) :
    vcF Φ u = if (u - 3 * rH Φ) % 3 = 0 then 0 else 1 := by
  dsimp [vcF, vcls]
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by dsimp [rH, eC] at h1; omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by dsimp [rH, eC] at h1; omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) by dsimp [rH, eC] at h1; omega,
    show u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) + 3 * Φ.clauses.length from h2, ↓reduceIte]
  rfl
private lemma vc_r4 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * rH Φ + eC Φ ≤ u) :
    vcF Φ u = let k := (u - (3 * rH Φ + eC Φ)) % 15; if k < 5 then 0 else if k < 9 then 1 else 2
    := by
  dsimp [vcF, vcls]
  simp only [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by dsimp [rH, eC] at h1; omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by dsimp [rH, eC] at h1; omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) by dsimp [rH, eC] at h1; omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) + 3 * Φ.clauses.length by
      dsimp [rH, eC] at h1; omega, ↓reduceIte]
  rfl
private def cTL (r : Fin 16) : ℕ × ℕ × ℕ := match r.val with
  | 0 => (0, 2, 15)  | 1 => (0, 3, 16)  | 2 => (1, 2, 17)  | 3 => (1, 3, 18)
  | 4 => (6, 11, 20) | 5 => (6, 11, 15) | 6 => (8, 13, 18) | 7 => (8, 13, 19)
  | 8 => (7, 12, 16) | 9 => (9, 14, 17) | 10 => (7, 14, 19)| 11 => (9, 12, 17)
  | 12 => (9, 12, 16)| 13 => (10, 4, 20)| 14 => (10, 5, 19)| _ => (10, 5, 20)
private def cIL (k : ℕ) : List ℕ := match k with
  | 0 => [0, 1]      | 1 => [2, 3]      | 2 => [0, 2]      | 3 => [1, 3]
  | 4 => [13]        | 5 => [14, 15]    | 6 => [4, 5]      | 7 => [8, 10]
  | 8 => [6, 7]      | 9 => [9, 11, 12] | 10 => [13, 14, 15]| 11 => [4, 5]
  | 12 => [8, 11, 12]| 13 => [6, 7]     | 14 => [9, 10]    | 15 => [0, 5]
  | 16 => [1, 8, 12] | 17 => [2, 9, 11] | 18 => [3, 6]     | 19 => [7, 10, 14] | _ => [4, 13, 15]
private def cLC (k : ℕ) : ℕ :=
  if k ∈ ([0, 1, 6, 7, 8, 9, 10] : List ℕ) then 0
  else if k ∈ ([2, 3, 4, 5, 11, 12, 13, 14] : List ℕ) then 1 else 2
private lemma cTL_mem : ∀ (r : Fin 16) (k : Fin 21),
    r.val ∈ cIL k.val ↔ k.val = (cTL r).1 ∨ k.val = (cTL r).2.1 ∨ k.val = (cTL r).2.2 := by decide
private lemma cTL_props : ∀ r : Fin 16, (cTL r).1 < 21 ∧ (cTL r).2.1 < 21 ∧ (cTL r).2.2 < 21 ∧
    cLC (cTL r).1 = 0 ∧ cLC (cTL r).2.1 = 1 ∧ cLC (cTL r).2.2 = 2 := by decide
private lemma cIL_props : ∀ k : Fin 21, (cIL k.val).Nodup ∧ (∀ r ∈ cIL k.val, r < 16) ∧
    (k.val < 6 → k.val % 2 = 0 → (cIL k.val).length = 1 ∨ (cIL k.val).length = 2) ∧
    (k.val < 6 → k.val % 2 ≠ 0 → (cIL k.val).length = 2) ∧
    (6 ≤ k.val → (cIL k.val).length = 2 ∨ (cIL k.val).length = 3) := by decide
private lemma cLC_spec : ∀ k : Fin 21, (k.val < 6 → cLC k.val = if k.val / 2 = 0 then 0 else 1) ∧
    (6 ≤ k.val → cLC k.val = let r := k.val - 6; if r < 5 then 0 else if r < 9 then 1 else 2) := by
  decide
private def cIL_info : List (Bool × ℕ × ℕ × ℕ) :=
  [(false,4,5,0),(false,8,10,0),(false,6,7,0),(true,9,11,12),(true,13,14,15),(false,4,5,0),
   (true,8,11,12),(false,6,7,0),(false,9,10,0),(false,0,5,0),(true,1,8,12),(true,2,9,11),
   (false,3,6,0),(true,7,10,14),(true,4,13,15)]
private lemma cIL_info_spec : ∀ k0 : Fin 15, let info := cIL_info.getD k0.val (false, 0, 0, 0)
    (if info.1 then [info.2.1, info.2.2.1, info.2.2.2] else [info.2.1, info.2.2.1]) =
      cIL (6 + k0.val) := by decide
private def vEI (Φ : ThreeSATInstance) (u : ℕ) : Bool × ℕ × ℕ × ℕ :=
  let E := eC Φ; let nE := rH Φ
  if u < nE then let v := u / E; let e := u % E
    (false, 2 * u, 2 * (v * E + (if e = 0 then E - 1 else e - 1)) + 1, 0)
  else if u < 2 * nE then let u' := u - nE; (false, 2 * u', 2 * u' + 1, 0)
  else if u < 3 * nE then let u' := u - 2 * nE; let v := u' / E; let e := u' % E
    if v ≠ sVF Φ e then (false, 2 * u', 2 * u' + 1, 0)
    else let re := 2 * u' + (if sPF Φ e then 0 else 1); let cb := 2 * nE + 16 * (e / 3)
      if e % 3 = 0 then (true, re, cb, cb + 1)
      else if e % 3 = 1 then (true, re, cb, cb + 2) else (false, re, cb + 13, 0)
  else if u < 3 * nE + E then
    let e := u - 3 * nE; let re := 2 * (sVF Φ e * E + e) + (if sPF Φ e then 1 else 0)
    let cb := 2 * nE + 16 * (e / 3)
    if e % 3 = 0 then (true, re, cb + 2, cb + 3)
    else if e % 3 = 1 then (true, re, cb + 1, cb + 3) else (true, re, cb + 14, cb + 15)
  else let u' := u - (3 * nE + E); let cb := 2 * nE + 16 * (u' / 15)
    let info := cIL_info.getD (u' % 15) (false, 0, 0, 0)
    (info.1, cb + info.2.1, cb + info.2.2.1, cb + info.2.2.2)
private def vI (Φ : ThreeSATInstance) (u : ℕ) : List ℕ :=
  let info := vEI Φ u; if info.1 then [info.2.1, info.2.2.1, info.2.2.2] else [info.2.1, info.2.2.1]
private lemma vI_r0 {Φ : ThreeSATInstance} {u : ℕ} (h : u < rH Φ) :
    vI Φ u = [2 * u, 2 * (u / eC Φ * eC Φ +
      (if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1)) + 1] := by
  dsimp [vI, vEI]; simp only [h, ↓reduceIte, Bool.false_eq_true]
private lemma vI_r1 {Φ : ThreeSATInstance} {u : ℕ} (h1 : rH Φ ≤ u) (h2 : u < 2 * rH Φ) :
    vI Φ u = [2 * (u - rH Φ), 2 * (u - rH Φ) + 1] := by
  dsimp [vI, vEI]; simp only [show ¬u < rH Φ by omega, h2, ↓reduceIte, Bool.false_eq_true]
private lemma vI_r2_ne {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * rH Φ ≤ u) (h2 : u < 3 * rH Φ)
    (hne : (u - 2 * rH Φ) / eC Φ ≠ sVF Φ ((u - 2 * rH Φ) % eC Φ)) :
    vI Φ u = [2 * (u - 2 * rH Φ), 2 * (u - 2 * rH Φ) + 1] := by
  dsimp [vI, vEI]; simp only [show ¬u < rH Φ by omega, show ¬u < 2 * rH Φ by omega, h2, hne,
    not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
private lemma vI_r2_eq {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * rH Φ ≤ u) (h2 : u < 3 * rH Φ)
    (heq : (u - 2 * rH Φ) / eC Φ = sVF Φ ((u - 2 * rH Φ) % eC Φ)) :
    let u' := u - 2 * rH Φ; let e := u' % eC Φ
    vI Φ u = (2 * u' + (if sPF Φ e then 0 else 1)) ::
      (cIL (2 * (e % 3))).map fun r ↦ 2 * rH Φ + 16 * (e / 3) + r := by
  dsimp [vI, vEI]; simp only [show ¬u < rH Φ by omega, show ¬u < 2 * rH Φ by omega, h2, heq,
    not_true_eq_false, ↓reduceIte]
  rcases (by omega : (u - 2 * rH Φ) % eC Φ % 3 = 0 ∨ (u - 2 * rH Φ) % eC Φ % 3 = 1 ∨
    (u - 2 * rH Φ) % eC Φ % 3 = 2) with hm | hm | hm <;> simp [hm, cIL]
private lemma vI_r3 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * rH Φ ≤ u) (h2 : u < 3 * rH Φ + eC Φ) :
    let e := u - 3 * rH Φ; vI Φ u = (2 * (sVF Φ e * eC Φ + e) + (if sPF Φ e then 1 else 0)) ::
      (cIL (2 * (e % 3) + 1)).map fun r ↦ 2 * rH Φ + 16 * (e / 3) + r := by
  dsimp [vI, vEI]; simp only [show ¬u < rH Φ by omega, show ¬u < 2 * rH Φ by omega,
    show ¬u < 3 * rH Φ by omega, h2, ↓reduceIte]
  rcases (by omega : (u - 3 * rH Φ) % 3 = 0 ∨ (u - 3 * rH Φ) % 3 = 1 ∨
    (u - 3 * rH Φ) % 3 = 2) with hm | hm | hm <;> simp [hm, cIL]
private lemma vI_r4 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * rH Φ + eC Φ ≤ u) :
    let u' := u - (3 * rH Φ + eC Φ)
    vI Φ u = (cIL (6 + u' % 15)).map fun r ↦ 2 * rH Φ + 16 * (u' / 15) + r := by
  dsimp [vI, vEI]; simp only [show ¬u < rH Φ by omega, show ¬u < 2 * rH Φ by omega,
    show ¬u < 3 * rH Φ by omega, show ¬u < 3 * rH Φ + eC Φ by omega, ↓reduceIte]
  let u' := u - (3 * rH Φ + eC Φ)
  have hsp := congrArg (List.map fun x ↦ 2 * rH Φ + 16 * (u' / 15) + x)
    (cIL_info_spec ⟨u' % 15, Nat.mod_lt _ (by decide)⟩)
  change (if (cIL_info.getD (u' % 15) (false, 0, 0, 0)).1 then _ else _) = _
  split_ifs at hsp ⊢ <;> simpa using hsp
private def lvG (Φ : ThreeSATInstance) (j k : ℕ) : ℕ :=
  if k < 6 then let e := 3 * j + k / 2
    if k % 2 = 0 then 2 * rH Φ + sVF Φ e * eC Φ + e else 3 * rH Φ + e
  else 3 * rH Φ + eC Φ + 15 * j + (k - 6)
private def tVF (Φ : ThreeSATInstance) (t : ℕ) : ℕ × ℕ × ℕ :=
  if t < 2 * rH Φ then
    let q := t / 2; let b := t % 2; let v := q / eC Φ; let e := q % eC Φ
    let aV := v * eC Φ + (if b = 0 then e else (e + 1) % eC Φ)
    let bV := rH Φ + q; let sV := 2 * rH Φ + q; let tV := 3 * rH Φ + e
    let zV := if v = sVF Φ e then (if (b == 0) == sPF Φ e then sV else tV) else sV
    if e % 3 = 0 then (zV, bV, aV) else (bV, zV, aV)
  else let t' := t - 2 * rH Φ; let loc := cTL ⟨t' % 16, Nat.mod_lt _ (by decide)⟩
    (lvG Φ (t' / 16) loc.1, lvG Φ (t' / 16) loc.2.1, lvG Φ (t' / 16) loc.2.2)
private lemma lvG_props {Φ : ThreeSATInstance} {j k : ℕ} (hj : j < Φ.clauses.length)
    (hk : k < 21) : lvG Φ j k < nV Φ ∧ vcF Φ (lvG Φ j k) = cLC k := by
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl
  have ⟨hs1, hs2⟩ := cLC_spec ⟨k, hk⟩; dsimp only at hs1 hs2; rw [nV_eq]; dsimp [lvG]
  split_ifs with h6 h2
  · have he : 3 * j + k / 2 < eC Φ := by omega
    have hsv := mul_e_lt_rH (sVF_lt he) he; refine ⟨by omega, ?_⟩
    rw [vc_r2 (by omega) (by omega), show 2 * rH Φ + sVF Φ (3 * j + k / 2) * eC Φ +
      (3 * j + k / 2) - 2 * rH Φ = sVF Φ (3 * j + k / 2) * eC Φ + (3 * j + k / 2) by omega,
      (dm_left he).2, (dm_right (show k / 2 < 3 by omega)).2, hs1 h6]
  · have he : 3 * j + k / 2 < eC Φ := by omega
    refine ⟨by omega, ?_⟩
    rw [vc_r3 (by omega) (by omega), show 3 * rH Φ + (3 * j + k / 2) - 3 * rH Φ = 3 * j + k / 2
      by omega, (dm_right (show k / 2 < 3 by omega)).2, hs1 h6]
  · refine ⟨by omega, ?_⟩
    rw [vc_r4 (by omega), show 3 * rH Φ + eC Φ + 15 * j + (k - 6) - (3 * rH Φ + eC Φ) =
      15 * j + (k - 6) by omega]; dsimp only
    rw [(dm_right (show k - 6 < 15 by omega)).2, hs2 (by omega)]
private lemma tVF_props {Φ : ThreeSATInstance} {t : ℕ} (ht : t < nT Φ) :
    let tv := tVF Φ t; tv.1 < nV Φ ∧ tv.2.1 < nV Φ ∧ tv.2.2 < nV Φ ∧
      vcF Φ tv.1 = 0 ∧ vcF Φ tv.2.1 = 1 ∧ vcF Φ tv.2.2 = 2 := by
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl; rw [nT_eq] at ht; have hV := nV_eq Φ
  by_cases hring : t < 2 * rH Φ
  · dsimp [tVF]; simp only [hring, ↓reduceIte]
    have hmcl : 0 < Φ.clauses.length := by
      by_contra hz; simp [rH, eC, show Φ.clauses.length = 0 by omega] at hring
    have hE : 0 < eC Φ := by omega
    have hq : t / 2 < rH Φ := by omega
    have hv : (t / 2) / eC Φ < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by dsimp [rH] at hq; rw [Nat.mul_comm]; exact hq)
    have ha_lt := mul_e_lt_rH hv (by split_ifs <;> exact Nat.mod_lt _ hE :
      (if t % 2 = 0 then (t / 2) % eC Φ else ((t / 2) % eC Φ + 1) % eC Φ) < eC Φ)
    have hca := vc_r0 ha_lt; have he := Nat.mod_lt (t / 2) hE
    have hcb : vcF Φ (rH Φ + t / 2) = if ((t / 2) % eC Φ) % 3 = 0 then 1 else 0 := by
      rw [vc_r1 (by omega) (by omega), show rH Φ + t / 2 - rH Φ = t / 2 by omega]
    have hcs : vcF Φ (2 * rH Φ + t / 2) = if ((t / 2) % eC Φ) % 3 = 0 then 0 else 1 := by
      rw [vc_r2 (by omega) (by omega), show 2 * rH Φ + t / 2 - 2 * rH Φ = t / 2 by omega]
    have hct : vcF Φ (3 * rH Φ + (t / 2) % eC Φ) =
        if ((t / 2) % eC Φ) % 3 = 0 then 0 else 1 := by
      rw [vc_r3 (by omega) (by omega), show 3 * rH Φ + (t / 2) % eC Φ - 3 * rH Φ =
        (t / 2) % eC Φ by omega, Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, hE_eq⟩]
    by_cases hsv : (t / 2) / eC Φ = sVF Φ ((t / 2) % eC Φ) <;>
      by_cases hpol : ((t % 2 == 0) == sPF Φ ((t / 2) % eC Φ)) = true <;>
      by_cases hm3 : ((t / 2) % eC Φ) % 3 = 0
    all_goals simp only [hm3, ↓reduceIte] at hcb hcs hct
    all_goals simp only [hsv, hpol, hm3, ↓reduceIte, Bool.false_eq_true] at ha_lt hca ⊢
    all_goals refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
      first | exact hca | exact hcb | exact hcs | exact hct
  · dsimp [tVF]; simp only [hring, ↓reduceIte]
    have hj : (t - 2 * rH Φ) / 16 < Φ.clauses.length := by omega
    have ⟨h1, h2, h3, c1, c2, c3⟩ :=
      cTL_props ⟨(t - 2 * rH Φ) % 16, Nat.mod_lt _ (by decide)⟩
    have p1 := lvG_props hj h1; have p2 := lvG_props hj h2; have p3 := lvG_props hj h3
    exact ⟨p1.1, p2.1, p3.1, p1.2.trans c1, p2.2.trans c2, p3.2.trans c3⟩
private lemma vI_props {Φ : ThreeSATInstance} {u : ℕ} (hu : u < nV Φ) : (vI Φ u).Nodup ∧
    ((vI Φ u).length = 2 ∨ (vI Φ u).length = 3) ∧ ∀ t ∈ vI Φ u, t < nT Φ := by
  have hmcl : 0 < Φ.clauses.length := Nat.pos_of_ne_zero fun h ↦ by simp [nV, h] at hu
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl; have hE : 0 < eC Φ := by omega
  have hm_eq := nT_eq Φ; have hV_eq := nV_eq Φ
  have pok {a b : ℕ} (ha : a < nT Φ) (hb : b < nT Φ) (hne : a ≠ b) :
      [a, b].Nodup ∧ ([a, b].length = 2 ∨ [a, b].length = 3) ∧ ∀ t ∈ [a, b], t < nT Φ :=
    ⟨by simp [hne], Or.inl rfl, fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption⟩
  have cmap (cb : ℕ) (k : Fin 21) (hcb : cb + 16 ≤ nT Φ) :
      ((cIL k.val).map (cb + ·)).Nodup ∧ ∀ t ∈ (cIL k.val).map (cb + ·), cb ≤ t ∧ t < nT Φ := by
    refine ⟨(cIL_props k).1.map fun _ _ h ↦ by omega, fun t ht ↦ ?_⟩
    rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩; have := (cIL_props k).2.1 r hr; omega
  by_cases h1 : u < rH Φ
  · rw [vI_r0 h1]; have := Nat.mod_lt u hE
    have hpe : (if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1) < eC Φ := by split_ifs <;> omega
    have hlt2 := mul_e_lt_rH
      (Nat.div_lt_of_lt_mul (by dsimp [rH] at h1; rw [Nat.mul_comm]; exact h1)) hpe
    exact pok (by omega) (by omega) (by omega)
  · by_cases h2 : u < 2 * rH Φ
    · rw [vI_r1 (by omega) h2]; exact pok (by omega) (by omega) (by omega)
    · by_cases h3 : u < 3 * rH Φ
      · by_cases hne : (u - 2 * rH Φ) / eC Φ ≠ sVF Φ ((u - 2 * rH Φ) % eC Φ)
        · rw [vI_r2_ne (by omega) h3 hne]; exact pok (by omega) (by omega) (by omega)
        · rw [not_ne_iff] at hne; rw [vI_r2_eq (by omega) h3 hne]
          have he := Nat.mod_lt (u - 2 * rH Φ) hE
          let kF : Fin 21 := ⟨2 * ((u - 2 * rH Φ) % eC Φ % 3), by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * rH Φ + 16 * ((u - 2 * rH Φ) % eC Φ / 3)) kF (by omega)
          have hlen := (cIL_props kF).2.2.1 (by dsimp [kF]; omega) (by dsimp [kF]; omega)
          have hre : 2 * (u - 2 * rH Φ) + (if sPF Φ ((u - 2 * rH Φ) % eC Φ) then 0 else 1) <
              2 * rH Φ := by split_ifs <;> omega
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ by have := (hbd _ hm).1; omega, hnd⟩,
            by simp only [List.length_cons, List.length_map]
               rw [show 2 * ((u - 2 * rH Φ) % eC Φ % 3) = kF.val from rfl]; omega,
            fun t ht ↦ by
              rcases List.mem_cons.mp ht with rfl | ht <;> [omega; exact (hbd _ ht).2]⟩
      · by_cases h4 : u < 3 * rH Φ + eC Φ
        · rw [vI_r3 (by omega) h4]; have he : u - 3 * rH Φ < eC Φ := by omega
          have hsv := mul_e_lt_rH (sVF_lt he) he
          have hre : 2 * (sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ)) +
              (if sPF Φ (u - 3 * rH Φ) then 1 else 0) < 2 * rH Φ := by split_ifs <;> omega
          let kT : Fin 21 := ⟨2 * ((u - 3 * rH Φ) % 3) + 1, by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * rH Φ + 16 * ((u - 3 * rH Φ) / 3)) kT (by omega)
          have hlen := (cIL_props kT).2.2.2.1 (by dsimp [kT]; omega) (by dsimp [kT]; omega)
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ by have := (hbd _ hm).1; omega, hnd⟩,
            Or.inr (by simp only [List.length_cons, List.length_map]
                       rw [show 2 * ((u - 3 * rH Φ) % 3) + 1 = kT.val from rfl, hlen]),
            fun t ht ↦ by
              rcases List.mem_cons.mp ht with rfl | ht <;> [omega; exact (hbd _ ht).2]⟩
        · rw [vI_r4 (by omega)]; let kF : Fin 21 := ⟨6 + (u - (3 * rH Φ + eC Φ)) % 15, by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * rH Φ + 16 * ((u - (3 * rH Φ + eC Φ)) / 15)) kF (by omega)
          refine ⟨hnd, ?_, fun t ht ↦ (hbd _ ht).2⟩
          simpa [List.length_map] using (cIL_props kF).2.2.2.2 (by dsimp [kF]; omega)
private def tvByCls (Φ : ThreeSATInstance) (t c : ℕ) : ℕ :=
  if c = 0 then (tVF Φ t).1 else if c = 1 then (tVF Φ t).2.1 else (tVF Φ t).2.2
private lemma lvG_ge (Φ : ThreeSATInstance) (j k : ℕ) : 2 * rH Φ ≤ lvG Φ j k := by
  dsimp [lvG]; split_ifs <;> omega
private lemma lvG_inj {Φ : ThreeSATInstance} {j₁ j₂ k₁ k₂ : ℕ} (hj₁ : j₁ < Φ.clauses.length)
    (hj₂ : j₂ < Φ.clauses.length) (hk₁ : k₁ < 21) (hk₂ : k₂ < 21)
    (heq : lvG Φ j₁ k₁ = lvG Φ j₂ k₂) : j₁ = j₂ ∧ k₁ = k₂ := by
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl
  have rg {j k : ℕ} (hj : j < Φ.clauses.length) (hk : k < 21) :
      (k < 6 ∧ k % 2 = 0 → lvG Φ j k < 3 * rH Φ) ∧
      (k < 6 ∧ k % 2 ≠ 0 → 3 * rH Φ ≤ lvG Φ j k ∧ lvG Φ j k < 3 * rH Φ + eC Φ) ∧
      (6 ≤ k → 3 * rH Φ + eC Φ ≤ lvG Φ j k) := by
    dsimp [lvG]; split_ifs with h6 h2
    · have he : 3 * j + k / 2 < eC Φ := by omega
      have := mul_e_lt_rH (sVF_lt he) he; exact ⟨fun _ ↦ by omega, by omega, by omega⟩
    · exact ⟨by omega, fun _ ↦ by omega, by omega⟩
    · exact ⟨by omega, by omega, fun _ ↦ by omega⟩
  have b1 := rg hj₁ hk₁; have b2 := rg hj₂ hk₂
  by_cases h61 : k₁ < 6 <;> by_cases h62 : k₂ < 6
  · by_cases hp1 : k₁ % 2 = 0 <;> by_cases hp2 : k₂ % 2 = 0
    · have := b1.1 ⟨h61, hp1⟩; have := b2.1 ⟨h62, hp2⟩
      dsimp [lvG] at heq; simp only [h61, h62, hp1, hp2, ↓reduceIte] at heq
      have hm := congrArg (· % eC Φ) (show sVF Φ (3 * j₁ + k₁ / 2) * eC Φ + (3 * j₁ + k₁ / 2) =
        sVF Φ (3 * j₂ + k₂ / 2) * eC Φ + (3 * j₂ + k₂ / 2) by omega)
      rw [(dm_left (by omega : 3 * j₁ + k₁ / 2 < eC Φ)).2,
        (dm_left (by omega : 3 * j₂ + k₂ / 2 < eC Φ)).2] at hm; omega
    · have := b1.1 ⟨h61, hp1⟩; have := b2.2.1 ⟨h62, hp2⟩; omega
    · have := b1.2.1 ⟨h61, hp1⟩; have := b2.1 ⟨h62, hp2⟩; omega
    · dsimp [lvG] at heq; simp only [h61, h62, hp1, hp2, ↓reduceIte] at heq; omega
  · by_cases hp1 : k₁ % 2 = 0 <;>
      [have := b1.1 ⟨h61, hp1⟩; have := b1.2.1 ⟨h61, hp1⟩] <;>
      have := b2.2.2 (by omega) <;> omega
  · by_cases hp2 : k₂ % 2 = 0 <;>
      [have := b2.1 ⟨h62, hp2⟩; have := b2.2.1 ⟨h62, hp2⟩] <;>
      have := b1.2.2 (by omega) <;> omega
  · dsimp [lvG] at heq; simp only [h61, h62, ↓reduceIte] at heq; omega
private lemma mem_vI_cl {Φ : ThreeSATInstance} {u t j0 : ℕ} (ht : t < nT Φ)
    (hj0 : j0 < Φ.clauses.length) (k0 : Fin 21) (hu_eq : u = lvG Φ j0 k0.val)
    (ht2 : 2 * rH Φ ≤ t) : t ∈ (cIL k0.val).map (fun r ↦ 2 * rH Φ + 16 * j0 + r) ↔
      (tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨ (tVF Φ t).2.2 = u := by
  have hm_eq := nT_eq Φ
  let j := (t - 2 * rH Φ) / 16; let r : Fin 16 := ⟨(t - 2 * rH Φ) % 16, Nat.mod_lt _ (by decide)⟩
  have hj : j < Φ.clauses.length := by dsimp [j]; omega
  dsimp [tVF]; simp only [show ¬t < 2 * rH Φ by omega, ↓reduceIte]; have hltp := cTL_props r
  constructor
  · intro hmem; rcases List.mem_map.mp hmem with ⟨r', hr', hteq⟩
    have hr'_lt := (cIL_props k0).2.1 r' hr'; have hdm := dm_right (a := j0) hr'_lt
    have hs : t - 2 * rH Φ = 16 * j0 + r' := by omega
    have hfin : (⟨(t - 2 * rH Φ) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = ⟨r', hr'_lt⟩ :=
      Fin.ext (by dsimp only; rw [hs, hdm.2])
    rw [show (t - 2 * rH Φ) / 16 = j0 by dsimp [j] at *; rw [hs, hdm.1], hfin]
    rcases (cTL_mem ⟨r', hr'_lt⟩ k0).mp hr' with h | h | h <;> rw [← h, ← hu_eq] <;> tauto
  · intro hor; rcases hor with h | h | h <;> rw [hu_eq] at h <;>
      obtain ⟨rfl, hk⟩ := lvG_inj hj hj0 (by first | exact hltp.1 | exact hltp.2.1 |
        exact hltp.2.2.1) k0.isLt h <;>
      exact List.mem_map.mpr ⟨r.val, (cTL_mem r k0).mpr (by dsimp [r]; simp [hk.symm]),
        by dsimp [j, r]; omega⟩
private lemma tVF_ge_of_ge {Φ : ThreeSATInstance} {t : ℕ} (ht2 : 2 * rH Φ ≤ t) :
    2 * rH Φ ≤ (tVF Φ t).1 ∧ 2 * rH Φ ≤ (tVF Φ t).2.1 ∧ 2 * rH Φ ≤ (tVF Φ t).2.2 := by
  dsimp [tVF]; simp only [show ¬t < 2 * rH Φ by omega, ↓reduceIte]
  exact ⟨lvG_ge .., lvG_ge .., lvG_ge ..⟩
private lemma tVF_ring_or {Φ : ThreeSATInstance} {u t : ℕ} (ht2 : t < 2 * rH Φ) :
    ((tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨ (tVF Φ t).2.2 = u) ↔
      let q := t / 2; let v := q / eC Φ; let e := q % eC Φ
      (v * eC Φ + (if t % 2 = 0 then e else (e + 1) % eC Φ) = u) ∨ (rH Φ + q = u) ∨
      ((if v = sVF Φ e then if ((t % 2 == 0) == sPF Φ e) = true then 2 * rH Φ + q
        else 3 * rH Φ + e else 2 * rH Φ + q) = u) := by
  dsimp only [tVF]; simp only [ht2, ↓reduceIte]
  by_cases hm : (t / 2) % eC Φ % 3 = 0 <;> simp only [hm, ↓reduceIte] <;> tauto
private lemma tVF_ring_bd {Φ : ThreeSATInstance} {t : ℕ} (hE : 0 < eC Φ) (ht2 : t < 2 * rH Φ) :
    let q := t / 2; let v := q / eC Φ; let e := q % eC Φ
    v * eC Φ + (if t % 2 = 0 then e else (e + 1) % eC Φ) < rH Φ ∧
    (if v = sVF Φ e then if ((t % 2 == 0) == sPF Φ e) = true then 2 * rH Φ + q
      else 3 * rH Φ + e else 2 * rH Φ + q) < 3 * rH Φ + eC Φ ∧
    2 * rH Φ ≤ (if v = sVF Φ e then if ((t % 2 == 0) == sPF Φ e) = true then 2 * rH Φ + q
      else 3 * rH Φ + e else 2 * rH Φ + q) := by
  have hq : t / 2 < rH Φ := by omega
  have hv : (t / 2) / eC Φ < Φ.numVars :=
    Nat.div_lt_of_lt_mul (by dsimp [rH] at hq; rw [Nat.mul_comm]; exact hq)
  have he := Nat.mod_lt (t / 2) hE
  refine ⟨mul_e_lt_rH hv (by split_ifs <;> exact Nat.mod_lt _ hE), ?_⟩; split_ifs <;> omega
private lemma tVF_ring_lt {Φ : ThreeSATInstance} {u t : ℕ} (hE : 0 < eC Φ) (ht2 : t < 2 * rH Φ)
    (hu1 : u < rH Φ) : ((tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨ (tVF Φ t).2.2 = u) ↔
      (t / 2) / eC Φ * eC Φ + (if t % 2 = 0 then (t / 2) % eC Φ
        else ((t / 2) % eC Φ + 1) % eC Φ) = u := by
  rw [tVF_ring_or ht2]; have ⟨_, _, hz⟩ := tVF_ring_bd hE ht2; omega
private lemma tVF_ring_ge2 {Φ : ThreeSATInstance} {u t : ℕ} (hE : 0 < eC Φ) (ht2 : t < 2 * rH Φ)
    (hu2 : 2 * rH Φ ≤ u) : ((tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨ (tVF Φ t).2.2 = u) ↔
      (if (t / 2) / eC Φ = sVF Φ ((t / 2) % eC Φ) then
        if ((t % 2 == 0) == sPF Φ ((t / 2) % eC Φ)) = true then 2 * rH Φ + t / 2
        else 3 * rH Φ + (t / 2) % eC Φ else 2 * rH Φ + t / 2) = u := by
  rw [tVF_ring_or ht2]; have ⟨ha, _, _⟩ := tVF_ring_bd hE ht2; omega
private lemma mem_vI {Φ : ThreeSATInstance} {u t : ℕ} (hu : u < nV Φ) (ht : t < nT Φ) :
    t ∈ vI Φ u ↔ tvByCls Φ t (vcF Φ u) = u := by
  have hmcl : 0 < Φ.clauses.length := Nat.pos_of_ne_zero fun h ↦ by simp [nV, h] at hu
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl; have hE : 0 < eC Φ := by omega
  have hV_eq := nV_eq Φ; have hm_eq := nT_eq Φ; have ⟨_, _, _, hc0, hc1, hc2⟩ := tVF_props ht
  rw [show tvByCls Φ t (vcF Φ u) = u ↔ (tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨
      (tVF Φ t).2.2 = u from ⟨fun h ↦ by dsimp [tvByCls] at h; split_ifs at h <;> tauto,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp [tvByCls, hc0, hc1, hc2]⟩]
  by_cases h1 : u < rH Φ
  · rw [vI_r0 h1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hpe : (if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1) < eC Φ := by
      have := Nat.mod_lt u hE; split_ifs <;> omega
    have hlt2 := mul_e_lt_rH
      (Nat.div_lt_of_lt_mul (by dsimp [rH] at h1; rw [Nat.mul_comm]; exact h1)) hpe
    by_cases ht2 : t < 2 * rH Φ
    · rw [tVF_ring_lt hE ht2 h1]
      have hdm1 := Nat.div_add_mod (t / 2) (eC Φ); rw [Nat.mul_comm] at hdm1
      have hdm2 := Nat.div_add_mod u (eC Φ); rw [Nat.mul_comm] at hdm2; constructor
      · rintro (rfl | rfl)
        · rw [show (2 * u) / 2 = u by omega, show (2 * u) % 2 = 0 by omega]; simp [hdm2]
        · have hd := dm_left (a := u / eC Φ) hpe
          have hq' : (2 * (u / eC Φ * eC Φ + (if u % eC Φ = 0 then eC Φ - 1
              else u % eC Φ - 1)) + 1) / 2 = u / eC Φ * eC Φ +
              (if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1) := by omega
          have hm' : (2 * (u / eC Φ * eC Φ + (if u % eC Φ = 0 then eC Φ - 1
              else u % eC Φ - 1)) + 1) % 2 = 1 := by omega
          rw [hq', hd.1, hd.2, hm']; simp only [one_ne_zero, ↓reduceIte]; split_ifs with hz0
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ eC Φ), Nat.mod_self, ← hz0, hdm2]
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ u % eC Φ),
              Nat.mod_eq_of_lt (Nat.mod_lt u hE), hdm2]
      · intro ha; by_cases hb0 : t % 2 = 0
        · left; simp only [hb0, ↓reduceIte, hdm1] at ha; omega
        · right; simp only [hb0, ↓reduceIte] at ha
          have hm1 := dm_left (a := (t / 2) / eC Φ) (Nat.mod_lt ((t / 2) % eC Φ + 1) hE)
          have hm2 := dm_left (a := u / eC Φ) (Nat.mod_lt u hE)
          have hd : (t / 2) / eC Φ = u / eC Φ := by rw [← hm1.1, ← hm2.1, ha, hdm2]
          have hm : ((t / 2) % eC Φ + 1) % eC Φ = u % eC Φ := by rw [← hm1.2, ← hm2.2, ha, hdm2]
          have he_lt := Nat.mod_lt (t / 2) hE; have hu_lt := Nat.mod_lt u hE
          have he_eq : (t / 2) % eC Φ = if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1 := by
            by_cases hw : (t / 2) % eC Φ + 1 = eC Φ
            · rw [hw, Nat.mod_self] at hm; simp [hm.symm]; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hm; split_ifs <;> omega
          rw [show t = 2 * (t / 2) + 1 by omega, hdm1.symm, hd, he_eq]
    · have := tVF_ge_of_ge (Nat.le_of_not_lt ht2); constructor <;> [rintro (h | h) <;> omega;
        rintro (h | h | h) <;> omega]
  · by_cases h2 : u < 2 * rH Φ
    · rw [vI_r1 (by omega) h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases ht2 : t < 2 * rH Φ
      · rw [tVF_ring_or ht2]; have ⟨ha, _, hz⟩ := tVF_ring_bd hE ht2; omega
      · have := tVF_ge_of_ge (Nat.le_of_not_lt ht2); constructor <;> [rintro (h | h) <;> omega;
          rintro (h | h | h) <;> omega]
    · by_cases h3 : u < 3 * rH Φ
      · by_cases hne : (u - 2 * rH Φ) / eC Φ ≠ sVF Φ ((u - 2 * rH Φ) % eC Φ)
        · rw [vI_r2_ne (by omega) h3 hne]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases ht2 : t < 2 * rH Φ
          · rw [tVF_ring_ge2 hE ht2 (by omega)]; constructor
            · rintro (ht_eq | ht_eq) <;> (have hq' : t / 2 = u - 2 * rH Φ := by omega) <;>
                (split_ifs with hsv <;> [exact absurd (hq' ▸ hsv) hne; exact absurd (hq' ▸ hsv) hne;
                  omega])
            · intro h; split_ifs at h <;> omega
          · constructor
            · rintro (h | h) <;> omega
            · intro hor; exfalso
              have hp := cTL_props ⟨(t - 2 * rH Φ) % 16, Nat.mod_lt _ (by decide)⟩
              have hbad : ∀ k < 21, lvG Φ ((t - 2 * rH Φ) / 16) k ≠ u := by
                intro k hk h; dsimp [lvG] at h; split_ifs at h with h6 hp2
                · have hdm := dm_left (a := sVF Φ (3 * ((t - 2 * rH Φ) / 16) + k / 2))
                    (by omega : 3 * ((t - 2 * rH Φ) / 16) + k / 2 < eC Φ)
                  have hs : u - 2 * rH Φ = sVF Φ (3 * ((t - 2 * rH Φ) / 16) + k / 2) * eC Φ +
                    (3 * ((t - 2 * rH Φ) / 16) + k / 2) := by omega
                  apply hne; rw [hs, hdm.1, hdm.2]
                · omega
                · omega
              dsimp [tVF] at hor; simp only [ht2, ↓reduceIte] at hor
              rcases hor with h | h | h <;> [exact hbad _ hp.1 h; exact hbad _ hp.2.1 h;
                exact hbad _ hp.2.2.1 h]
        · rw [not_ne_iff] at hne; rw [vI_r2_eq (by omega) h3 hne, List.mem_cons]
          by_cases ht2 : t < 2 * rH Φ
          · have hmem : ¬t ∈ (cIL (2 * ((u - 2 * rH Φ) % eC Φ % 3))).map
                fun r ↦ 2 * rH Φ + 16 * ((u - 2 * rH Φ) % eC Φ / 3) + r := by
              intro hm; rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            rw [tVF_ring_ge2 hE ht2 (by omega)]; simp only [hmem, or_false]
            constructor
            · intro h; have hq' : t / 2 = u - 2 * rH Φ := by
                cases hsp : sPF Φ ((u - 2 * rH Φ) % eC Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;> omega
              split_ifs with hsv hpol
              · omega
              · exfalso; apply hpol; rw [hq']
                cases hsp : sPF Φ ((u - 2 * rH Φ) % eC Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;>
                  simp [h, show ∀ k, (2 * k) % 2 = 0 from fun _ ↦ by omega,
                    show ∀ k, (2 * k + 1) % 2 = 1 from fun _ ↦ by omega]
              · omega
            · intro h; split_ifs at h with hsv hpol
              · rw [show t / 2 = u - 2 * rH Φ by omega] at hpol
                rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht0 <;>
                  cases hsp : sPF Φ ((u - 2 * rH Φ) % eC Φ) <;>
                  simp [ht0, hsp] at hpol ⊢ <;> omega
              · omega
              · exact absurd (by rw [show t / 2 = u - 2 * rH Φ by omega]; exact hne) hsv
          · have hne_t : t ≠ 2 * (u - 2 * rH Φ) + (if sPF Φ ((u - 2 * rH Φ) % eC Φ) then 0 else 1)
                := by split_ifs <;> omega
            simp only [hne_t, false_or]; have he := Nat.mod_lt (u - 2 * rH Φ) hE
            refine mem_vI_cl ht (by omega) ⟨2 * ((u - 2 * rH Φ) % eC Φ % 3), by omega⟩ ?_ (by omega)
            dsimp [lvG]; simp only [show 2 * ((u - 2 * rH Φ) % eC Φ % 3) < 6 by omega,
              show (2 * ((u - 2 * rH Φ) % eC Φ % 3)) % 2 = 0 by omega, ↓reduceIte,
              show 3 * ((u - 2 * rH Φ) % eC Φ / 3) + 2 * ((u - 2 * rH Φ) % eC Φ % 3) / 2 =
                (u - 2 * rH Φ) % eC Φ by omega, ← hne]
            have hdm := Nat.div_add_mod (u - 2 * rH Φ) (eC Φ); rw [Nat.mul_comm] at hdm; omega
      · by_cases h4 : u < 3 * rH Φ + eC Φ
        · rw [vI_r3 (by omega) h4, List.mem_cons]; have he : u - 3 * rH Φ < eC Φ := by omega
          have hlt := mul_e_lt_rH (sVF_lt he) he
          by_cases ht2 : t < 2 * rH Φ
          · have hmem : ¬t ∈ (cIL (2 * ((u - 3 * rH Φ) % 3) + 1)).map
                fun r ↦ 2 * rH Φ + 16 * ((u - 3 * rH Φ) / 3) + r := by
              intro hm; rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            rw [tVF_ring_ge2 hE ht2 (by omega)]; simp only [hmem, or_false]
            have hdiv := Nat.div_add_mod (t / 2) (eC Φ); rw [Nat.mul_comm] at hdiv; constructor
            · intro h; have hm := dm_left (a := sVF Φ (u - 3 * rH Φ)) he
              have hq' : t / 2 = sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ) := by
                cases hsp : sPF Φ (u - 3 * rH Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;> omega
              split_ifs with hsv hpol
              · cases hsp : sPF Φ (u - 3 * rH Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;>
                  (rw [hq', hm.2, h, hsp] at hpol; simp at hpol)
              · rw [hq', hm.2]; omega
              · exact absurd (by rw [hq', hm.1, hm.2]) hsv
            · intro h; split_ifs at h with hsv hpol <;> try omega
              have heq : (t / 2) % eC Φ = u - 3 * rH Φ := by omega
              have hq_eq : t / 2 = sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ) := by
                rw [← hdiv, hsv, heq]
              rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht0 <;>
                cases hsp : sPF Φ (u - 3 * rH Φ) <;> simp [ht0, heq, hsp] at hpol ⊢ <;> omega
          · have hne_t : t ≠ 2 * (sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ)) +
                (if sPF Φ (u - 3 * rH Φ) then 1 else 0) := by split_ifs <;> omega
            simp only [hne_t, false_or]
            refine mem_vI_cl ht (by omega) ⟨2 * ((u - 3 * rH Φ) % 3) + 1, by omega⟩ ?_ (by omega)
            dsimp [lvG]; simp only [show 2 * ((u - 3 * rH Φ) % 3) + 1 < 6 by omega,
              show ¬(2 * ((u - 3 * rH Φ) % 3) + 1) % 2 = 0 by omega, ↓reduceIte]; omega
        · rw [vI_r4 (by omega)]; by_cases ht2 : t < 2 * rH Φ
          · rw [tVF_ring_or ht2]; have ⟨ha, hz, _⟩ := tVF_ring_bd hE ht2; constructor
            · intro hm; rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            · rintro (h | h | h) <;> omega
          · refine mem_vI_cl ht (by omega) ⟨6 + (u - (3 * rH Φ + eC Φ)) % 15, by omega⟩ ?_
              (by omega)
            dsimp [lvG]; simp only [show ¬6 + (u - (3 * rH Φ + eC Φ)) % 15 < 6 by omega, ↓reduceIte]
            omega
private lemma sum_vI_tV (Φ : ThreeSATInstance) (g : ℕ → ℕ → ℤ) :
    (∑ u ∈ Finset.range (nV Φ), ((vI Φ u).map fun t ↦ g (vcF Φ u) t).sum) =
      ∑ t ∈ Finset.range (nT Φ), (g 0 t + g 1 t + g 2 t) := by
  have lsum (L : List ℕ) (hnd : L.Nodup) (hbd : ∀ t ∈ L, t < nT Φ) (f : ℕ → ℤ) :
      (L.map f).sum = ∑ t ∈ Finset.range (nT Φ), if t ∈ L then f t else 0 := by
    induction L with | nil => simp | cons a L ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.sum_cons, ih hnd.2
        fun t ht ↦ hbd t (List.mem_cons_of_mem _ ht)]
      have ha := Finset.mem_range.mpr (hbd a (List.mem_cons_self ..))
      rw [← Finset.add_sum_erase (s := Finset.range (nT Φ))
          (f := fun t ↦ if t ∈ a :: L then f t else 0) ha,
        ← Finset.add_sum_erase (s := Finset.range (nT Φ))
          (f := fun t ↦ if t ∈ L then f t else 0) ha]
      simp only [List.mem_cons_self, ↓reduceIte, hnd.1, zero_add]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ a := (Finset.mem_erase.mp ht).1; simp only [List.mem_cons, hne, false_or]
  rw [Finset.sum_congr rfl fun u hu ↦ lsum _ (vI_props (Finset.mem_range.mp hu)).1
      (vI_props (Finset.mem_range.mp hu)).2.2 _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.mp ht; have ⟨h0, h1, h2, hc0, hc1, hc2⟩ := tVF_props ht'
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (nV Φ)) (t := Finset.range 3)
    (fun u _ ↦ Finset.mem_range.mpr (vc_lt3 Φ.numVars Φ.clauses.length u))
    (fun u ↦ if t ∈ vI Φ u then g (vcF Φ u) t else 0)]
  have hS (c : ℕ) (hc : c < 3) : (∑ u ∈ (Finset.range (nV Φ)).filter (fun u ↦ vcF Φ u = c),
      if t ∈ vI Φ u then g (vcF Φ u) t else 0) = g c t := by
    rw [← Finset.sum_filter]
    have hset : ((Finset.range (nV Φ)).filter (fun u ↦ vcF Φ u = c)).filter
        (fun u ↦ t ∈ vI Φ u) = {tvByCls Φ t c} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hu, hcu⟩, hm⟩ ↦ ((mem_vI hu ht').mp hm).symm.trans (by rw [hcu]), ?_⟩
      rintro rfl; obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact ⟨⟨h0, hc0⟩, (mem_vI h0 ht').mpr (by simp [tvByCls, hc0])⟩
      · exact ⟨⟨h1, hc1⟩, (mem_vI h1 ht').mpr (by simp [tvByCls, hc1])⟩
      · exact ⟨⟨h2, hc2⟩, (mem_vI h2 ht').mpr (by simp [tvByCls, hc2])⟩
    rw [hset, Finset.sum_singleton]; obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals simp [tvByCls, hc0, hc1, hc2]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, hS 0 (by omega), hS 1 (by omega), hS 2 (by omega)]
private lemma sum_per (p k : ℕ) (f : ℕ → ℤ) (hf : ∀ x, f (x + p) = f x) :
    ∑ x ∈ Finset.range (k * p), f x = (k : ℤ) * ∑ r ∈ Finset.range p, f r := by
  have hq (q r : ℕ) : f (q * p + r) = f r := by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, add_right_comm, hf, ih]
  induction k with | zero => simp | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl fun r _ ↦ hq k r]
    push_cast; ring
private lemma vc_balZ (Φ : ThreeSATInstance) :
    ∑ u ∈ Finset.range (nV Φ), (if vcF Φ u = 0 then (2 : ℤ) else -1) = 0 := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | _
  · simp [nV, hm0]
  let f : ℕ → ℤ := fun u ↦ if vcF Φ u = 0 then 2 else -1
  have hV : nV Φ = rH Φ + rH Φ + (rH Φ + eC Φ) + 15 * Φ.clauses.length := by rw [nV_eq]; ring
  rw [hV, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ u ∈ Finset.range (rH Φ), f u = -(3 * (Φ.numVars : ℤ) * Φ.clauses.length) := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f u = -1 by
        simp [f, vc_r0 (Finset.mem_range.mp hu)], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [rH, eC]; ring
  have h1 : ∑ u ∈ Finset.range (rH Φ), f (rH Φ + u) = 3 * (Φ.numVars : ℤ) * Φ.clauses.length := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f (rH Φ + u) = if u % 3 = 0 then (-1 : ℤ) else 2 by
      have hu' := Finset.mem_range.mp hu; dsimp [f]
      rw [vc_r1 (by omega) (by omega), show rH Φ + u - rH Φ = u by omega,
        Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, by dsimp [eC]⟩]
      by_cases hm : u % 3 = 0 <;> simp [hm],
      show rH Φ = (Φ.numVars * Φ.clauses.length) * 3 by dsimp [rH, eC]; ring,
      sum_per 3 _ _ fun x ↦ by simp [Nat.add_mod_right]]; simp [Finset.sum_range_succ]; ring
  have h23 : ∑ u ∈ Finset.range (rH Φ + eC Φ), f (rH Φ + rH Φ + u) = 0 := by
    have hc : ∀ u ∈ Finset.range (rH Φ + eC Φ),
        f (rH Φ + rH Φ + u) = if u % 3 = 0 then (2 : ℤ) else -1 := fun u hu ↦ by
      have hu' := Finset.mem_range.mp hu; dsimp [f]; by_cases hu2 : u < rH Φ
      · rw [vc_r2 (by omega) (by omega), show rH Φ + rH Φ + u - 2 * rH Φ = u by omega,
          Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, by dsimp [eC]⟩]
        by_cases hm : u % 3 = 0 <;> simp [hm]
      · rw [vc_r3 (by omega) (by omega), show rH Φ + rH Φ + u - 3 * rH Φ = u - rH Φ by omega]
        have hm_eq : (u - rH Φ) % 3 = u % 3 := by
          rcases (⟨Φ.numVars * Φ.clauses.length, by dsimp [rH, eC]; ring⟩ : 3 ∣ rH Φ) with ⟨k, hk⟩
          omega
        rw [hm_eq]; by_cases hm : u % 3 = 0 <;> simp [hm]
    rw [Finset.sum_congr rfl hc, show rH Φ + eC Φ = ((Φ.numVars + 1) * Φ.clauses.length) * 3 by
      dsimp [rH, eC]; ring, sum_per 3 _ _ fun x ↦ by simp [Nat.add_mod_right]]
    simp [Finset.sum_range_succ]
  have h4 : ∑ u ∈ Finset.range (15 * Φ.clauses.length),
      f (rH Φ + rH Φ + (rH Φ + eC Φ) + u) = 0 := by
    rw [Finset.sum_congr rfl fun u _ ↦ show f (rH Φ + rH Φ + (rH Φ + eC Φ) + u) =
        if u % 15 < 5 then (2 : ℤ) else -1 by
        dsimp [f]; rw [vc_r4 (by omega), show rH Φ + rH Φ + (rH Φ + eC Φ) + u - (3 * rH Φ + eC Φ)
          = u by omega]; dsimp only; split_ifs <;> omega,
      show 15 * Φ.clauses.length = Φ.clauses.length * 15 by ring,
      sum_per 15 _ _ fun x ↦ by simp [Nat.add_mod_right],
      show (∑ r ∈ Finset.range 15, if r % 15 < 5 then (2 : ℤ) else -1) = 0 by decide, mul_zero]
  linarith
private def lI (V m c t : ℕ) (isReal : Bool) : ℕ :=
  let t1 := t + 1; let al := if c < 2 then 3 * m + t1 else 3 * m - 2 * t1
  let as_ := if c < 2 then 3 * m ^ 2 + t1 ^ 2 else 3 * m ^ 2 - 2 * t1 ^ 2
  dP V m (clsVal c) (2 * V ^ 2) (2 * V) as_ al (if isReal then 2 else if c = 0 then 4 else 1)
private def p0I (V m c u dt : ℕ) : ℕ :=
  let c1 := if c = 0 then 1 else 0; let u1 := u + 1
  dP V m (clsVal c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) (3 * m ^ 2) (3 * m) dt
private def pDI (V m c u e0 e1 dt : ℕ) : ℕ :=
  let c1 := if c = 0 then 1 else 0; let u1 := u + 1
  let al := if c < 2 then 3 * m + (e0 + 1) - (e1 + 1) else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)
  let as_ := if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
    else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2
  dP V m (clsVal c1) (2 * V ^ 2 + u1 ^ 2) (2 * V + u1) as_ al dt
private def qI (V m c u e dt : ℕ) : ℕ :=
  let c2 := if c = 2 then 1 else 2; let u1 := u + 1; let e1 := e + 1
  let al := if c < 2 then 3 * m - e1 else 3 * m + 2 * e1
  let as_ := if c < 2 then 3 * m ^ 2 - e1 ^ 2 else 3 * m ^ 2 + 2 * e1 ^ 2
  dP V m (clsVal c2) (2 * V ^ 2 - u1 ^ 2) (2 * V - u1) as_ al dt
private abbrev lIu (Φ : ThreeSATInstance) (u : ℕ) := lI (nV Φ) (nT Φ) (vcF Φ u)
private abbrev p0u (Φ : ThreeSATInstance) (u : ℕ) := p0I (nV Φ) (nT Φ) (vcF Φ u) u
private abbrev pDu (Φ : ThreeSATInstance) (u : ℕ) := pDI (nV Φ) (nT Φ) (vcF Φ u) u
private abbrev qIu (Φ : ThreeSATInstance) (u : ℕ) := qI (nV Φ) (nT Φ) (vcF Φ u) u
private def lC (Φ : ThreeSATInstance) (t : ℕ) : List ℕ :=
  let V := nV Φ; let m := nT Φ
  [lI V m 0 t true, lI V m 0 t false, lI V m 1 t true,
   lI V m 1 t false, lI V m 2 t true, lI V m 2 t false]
private def vC (Φ : ThreeSATInstance) (u : ℕ) : List ℕ :=
  let V := nV Φ; let m := nT Φ; let c := vcF Φ u; let info := vEI Φ u
  if info.1 then
    [p0I V m c u (if c = 0 then 0 else 1), p0I V m c u (if c = 0 then 2 else 0),
     pDI V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
     qI V m c u info.2.2.2 (if c = 0 then 2 else 4),
     qI V m c u info.2.1 (if c = 0 then 2 else 4), qI V m c u info.2.1 (if c = 0 then 0 else 5)]
  else [p0I V m c u (if c = 0 then 0 else 3), p0I V m c u 2,
     qI V m c u info.2.1 2, qI V m c u info.2.2.1 2]
private lemma xs_eq (Φ : ThreeSATInstance) :
    threeSATToRestrictedThreePartition Φ = if Φ.clauses.length = 0 then [10, 12, 17]
      else (List.range (nT Φ)).flatMap (lC Φ) ++ (List.range (nV Φ)).flatMap (vC Φ) := by
  rw [threeSATToRestrictedThreePartition_def]; rfl
/-- Target triple sum in the reduced 3-partition instance. -/
def tT (V m : ℕ) : ℕ := dP V m 19 (6 * V ^ 2) (6 * V) (9 * m ^ 2) (9 * m) 6
private lemma l_fm_len (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
private lemma l_fm_sum (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).sum = ∑ i ∈ Finset.range n, (f i).sum := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
private lemma sum_vI_len (Φ : ThreeSATInstance) :
    ∑ u ∈ Finset.range (nV Φ), (vI Φ u).length = 3 * nT Φ := by
  have h := sum_vI_tV Φ (fun _ _ ↦ (1 : ℤ))
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    show (1 : ℤ) + 1 + 1 = 3 by norm_num, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [mul_comm] at h; exact_mod_cast h
/-- Length of the reduced 3-partition list for a non-empty 3-SAT instance. -/
lemma xs_len {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).length = 12 * nT Φ := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  rw [xs_eq]; simp only [hm0, ↓reduceIte, List.length_append, l_fm_len]
  have hL : ∑ t ∈ Finset.range (nT Φ), (lC Φ t).length = 6 * nT Φ := by
    simp [lC, Finset.sum_const, mul_comm]
  have hV : ∑ u ∈ Finset.range (nV Φ), (vC Φ u).length = 6 * nT Φ := by
    have hvc : ∀ u, (vC Φ u).length = 2 * (vI Φ u).length := fun u ↦ by
      dsimp [vC, vI]; cases (vEI Φ u).1 <;> rfl
    simp_rw [hvc, ← Finset.mul_sum, sum_vI_len]; ring
  rw [hL, hV]; ring
private def tValZ (c t : ℕ) : ℤ := if c < 2 then (t : ℤ) + 1 else -2 * ((t : ℤ) + 1)
private def tSqZ (c t : ℕ) : ℤ :=
  if c < 2 then ((t : ℤ) + 1) ^ 2 else -2 * ((t : ℤ) + 1) ^ 2
private lemma lI_cast {V m c t : ℕ} (ht : t < m) (b : Bool) :
    (lI V m c t b : ℤ) = dPZ V m (clsVal c) (2 * (V : ℤ) ^ 2) (2 * V)
      (3 * (m : ℤ) ^ 2 + tSqZ c t) (3 * m + tValZ c t) (if b then 2 else if c = 0 then 4 else 1)
    := by
  have hs : (t + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : t + 1 ≤ m) 2
  dsimp [lI, tSqZ, tValZ]; rw [cast_dP]
  cases b <;> by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
  · by_cases hc0 : c = 0 <;> simp only [hc0, ↓reduceIte] <;> push_cast <;> rfl
  · rw [Nat.cast_sub (by omega : 2 * (t + 1) ≤ 3 * m),
      Nat.cast_sub (by omega : 2 * (t + 1) ^ 2 ≤ 3 * m ^ 2)]
    simp only [show c ≠ 0 by omega, ↓reduceIte]; push_cast; congr 1
  · push_cast; rfl
  · rw [Nat.cast_sub (by omega : 2 * (t + 1) ≤ 3 * m),
      Nat.cast_sub (by omega : 2 * (t + 1) ^ 2 ≤ 3 * m ^ 2)]; push_cast; congr 1
private lemma p0_cast (V m c u dt : ℕ) :
    (p0I V m c u dt : ℤ) = dPZ V m (clsVal (if c = 0 then 1 else 0))
      (2 * (V : ℤ) ^ 2 + ((u : ℤ) + 1) ^ 2) (2 * V + (u + 1)) (3 * m ^ 2) (3 * m) dt := by
  dsimp [p0I]; rw [cast_dP]; push_cast; rfl
private lemma pD_cast {V m c u e0 e1 dt : ℕ} (he0 : e0 < m) (he1 : e1 < m) :
    (pDI V m c u e0 e1 dt : ℤ) = dPZ V m (clsVal (if c = 0 then 1 else 0))
      (2 * (V : ℤ) ^ 2 + ((u : ℤ) + 1) ^ 2) (2 * V + (u + 1))
      (3 * (m : ℤ) ^ 2 + tSqZ c e0 - tSqZ c e1) (3 * m + tValZ c e0 - tValZ c e1) dt := by
  have hs0 : (e0 + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ m) 2
  have hs1 : (e1 + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ m) 2
  dsimp [pDI, tSqZ, tValZ]; rw [cast_dP]; by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte]
  · rw [Nat.cast_sub (by omega : e1 + 1 ≤ 3 * m + (e0 + 1)),
      Nat.cast_sub (by omega : (e1 + 1) ^ 2 ≤ 3 * m ^ 2 + (e0 + 1) ^ 2)]; push_cast; rfl
  · rw [Nat.cast_sub (by omega : 2 * (e0 + 1) ≤ 3 * m + 2 * (e1 + 1)),
      Nat.cast_sub (by omega : 2 * (e0 + 1) ^ 2 ≤ 3 * m ^ 2 + 2 * (e1 + 1) ^ 2)]
    push_cast; dsimp [dPZ]; ring
private lemma qI_cast {V m c u e dt : ℕ} (hu : u < V) (he : e < m) :
    (qI V m c u e dt : ℤ) = dPZ V m (clsVal (if c = 2 then 1 else 2))
      (2 * (V : ℤ) ^ 2 - ((u : ℤ) + 1) ^ 2) (2 * V - (u + 1))
      (3 * (m : ℤ) ^ 2 - tSqZ c e) (3 * m - tValZ c e) dt := by
  have hus : (u + 1) ^ 2 ≤ V ^ 2 := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have hes : (e + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega : e + 1 ≤ m) 2
  dsimp [qI, tSqZ, tValZ]; rw [cast_dP]
  rw [Nat.cast_sub (by omega : u + 1 ≤ 2 * V), Nat.cast_sub (by omega : (u + 1) ^ 2 ≤ 2 * V ^ 2)]
  by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte]
  · rw [Nat.cast_sub (by omega : e + 1 ≤ 3 * m),
      Nat.cast_sub (by omega : (e + 1) ^ 2 ≤ 3 * m ^ 2)]; push_cast; congr 1
  · push_cast; congr 1
private lemma vC_sumZ {Φ : ThreeSATInstance} {u : ℕ} (hu : u < nV Φ) :
    let c := vcF Φ u; let d : ℤ := (vI Φ u).length
    ((vC Φ u).sum : ℤ) = dPZ (nV Φ) (nT Φ) (d * (19 - (clsVal c : ℤ))) (d * (4 * (nV Φ : ℤ) ^ 2))
      (d * (4 * (nV Φ : ℤ))) (d * (6 * (nT Φ : ℤ) ^ 2) - ((vI Φ u).map (tSqZ c)).sum)
      (d * (6 * (nT Φ : ℤ)) - ((vI Φ u).map (tValZ c)).sum)
      (d * (if c = 0 then (2 : ℤ) else 5) + (if c = 0 then 2 else -1)) := by
  have ⟨_, _, hbd⟩ := vI_props hu; have hc3 : vcF Φ u < 3 := vc_lt3 Φ.numVars Φ.clauses.length u
  have hcp : (clsVal (if vcF Φ u = 0 then 1 else 0) : ℤ) +
      clsVal (if vcF Φ u = 2 then 1 else 2) = 19 - clsVal (vcF Φ u) := by
    rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with h | h | h <;> simp [h, clsVal]
  dsimp only [vC, vI]; rcases hinfo : (vEI Φ u).1 with _ | _
  · have hm0 : (vEI Φ u).2.1 < nT Φ := hbd _ (by simp [vI, hinfo])
    have hm1 : (vEI Φ u).2.2.1 < nT Φ := hbd _ (by simp [vI, hinfo])
    simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil]
    push_cast; rw [p0_cast, p0_cast, qI_cast hu hm0, qI_cast hu hm1]
    simp only [← add_assoc, dPZ_add2]; congr 1
    exacts [by rw [← hcp]; ring, by ring, by ring, by ring, by ring,
      by by_cases hc0 : vcF Φ u = 0 <;> simp [hc0]]
  · have hm0 : (vEI Φ u).2.1 < nT Φ := hbd _ (by simp [vI, hinfo])
    have hm1 : (vEI Φ u).2.2.1 < nT Φ := hbd _ (by simp [vI, hinfo])
    have hm2 : (vEI Φ u).2.2.2 < nT Φ := hbd _ (by simp [vI, hinfo])
    simp only [↓reduceIte, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
      List.length_nil, List.map_cons, List.map_nil]
    push_cast; rw [p0_cast, p0_cast, pD_cast hm0 hm1, qI_cast hu hm2, qI_cast hu hm0,
      qI_cast hu hm0]
    simp only [← add_assoc, dPZ_add2]; congr 1
    exacts [by rw [← hcp]; ring, by ring, by ring, by ring, by ring,
      by by_cases hc0 : vcF Φ u = 0 <;> simp [hc0]]
/-- Total sum of elements in the reduced 3-partition list for a non-empty 3-SAT instance. -/
lemma xs_sum {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).sum = 4 * nT Φ * tT (nV Φ) (nT Φ) := by
  have hm0 : Φ.clauses.length ≠ 0 := by omega
  suffices h : ((threeSATToRestrictedThreePartition Φ).sum : ℤ) =
      ((4 * nT Φ * tT (nV Φ) (nT Φ) : ℕ) : ℤ) from Nat.cast_injective h
  rw [show threeSATToRestrictedThreePartition Φ = (List.range (nT Φ)).flatMap (lC Φ) ++
      (List.range (nV Φ)).flatMap (vC Φ) by rw [xs_eq]; simp [hm0],
    List.sum_append, l_fm_sum, l_fm_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hsum_const (f : ℕ → ℤ) : ∑ u ∈ Finset.range (nV Φ), ((vI Φ u).length : ℤ) * f (vcF Φ u) =
      ∑ t ∈ Finset.range (nT Φ), (f 0 + f 1 + f 2) := by
    simpa [List.map_const', List.sum_replicate, nsmul_eq_mul] using sum_vI_tV Φ (fun c _ ↦ f c)
  have hL : ∑ t ∈ Finset.range (nT Φ), ((lC Φ t).sum : ℤ) = dPZ (nV Φ) (nT Φ) (38 * nT Φ)
      (12 * nT Φ * (nV Φ : ℤ) ^ 2) (12 * nT Φ * nV Φ) (18 * (nT Φ : ℤ) ^ 3)
      (18 * (nT Φ : ℤ) ^ 2) (12 * nT Φ) := by
    have ht1 : ∀ t ∈ Finset.range (nT Φ), ((lC Φ t).sum : ℤ) = dPZ (nV Φ) (nT Φ) 38
        (12 * (nV Φ : ℤ) ^ 2) (12 * nV Φ) (18 * (nT Φ : ℤ) ^ 2) (18 * nT Φ) 12 := fun t ht ↦ by
      have htm := Finset.mem_range.mp ht; simp only [lC, List.sum_cons, List.sum_nil, add_zero]
      push_cast; rw [lI_cast htm, lI_cast htm, lI_cast htm, lI_cast htm, lI_cast htm, lI_cast htm]
      simp only [← add_assoc, dPZ_add2, clsVal, tSqZ, tValZ]; norm_num; congr 1 <;> ring
    rw [Finset.sum_congr rfl ht1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dPZ]
    ring
  have hV : ∑ u ∈ Finset.range (nV Φ), ((vC Φ u).sum : ℤ) = dPZ (nV Φ) (nT Φ) (38 * nT Φ)
      (12 * nT Φ * (nV Φ : ℤ) ^ 2) (12 * nT Φ * nV Φ) (18 * (nT Φ : ℤ) ^ 3)
      (18 * (nT Φ : ℤ) ^ 2) (12 * nT Φ) := by
    rw [Finset.sum_congr rfl fun u hu ↦ vC_sumZ (Finset.mem_range.mp hu), dPZ_sum]
    have hdeg : ∑ u ∈ Finset.range (nV Φ), ((vI Φ u).length : ℤ) = 3 * nT Φ := by
      exact_mod_cast sum_vI_len Φ
    have h1 : ∑ u ∈ Finset.range (nV Φ), ((vI Φ u).length : ℤ) * (19 - (clsVal (vcF Φ u) : ℤ)) =
        38 * (nT Φ : ℤ) := by rw [hsum_const (fun c ↦ 19 - (clsVal c : ℤ))]; simp [clsVal]; ring
    have h2 : ∑ u ∈ Finset.range (nV Φ), (((vI Φ u).length : ℤ) * (4 * (nV Φ : ℤ) ^ 2)) =
        12 * (nT Φ : ℤ) * (nV Φ : ℤ) ^ 2 := by rw [← Finset.sum_mul, hdeg]; ring
    have h3 : ∑ u ∈ Finset.range (nV Φ), (((vI Φ u).length : ℤ) * (4 * (nV Φ : ℤ))) =
        12 * (nT Φ : ℤ) * (nV Φ : ℤ) := by rw [← Finset.sum_mul, hdeg]; ring
    have h4 : ∑ u ∈ Finset.range (nV Φ), (((vI Φ u).length : ℤ) * (6 * (nT Φ : ℤ) ^ 2) -
        ((vI Φ u).map (tSqZ (vcF Φ u))).sum) = 18 * (nT Φ : ℤ) ^ 3 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, sum_vI_tV Φ tSqZ,
        Finset.sum_eq_zero (fun t _ ↦ by dsimp [tSqZ]; norm_num; ring)]; ring
    have h5 : ∑ u ∈ Finset.range (nV Φ), (((vI Φ u).length : ℤ) * (6 * (nT Φ : ℤ)) -
        ((vI Φ u).map (tValZ (vcF Φ u))).sum) = 18 * (nT Φ : ℤ) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, sum_vI_tV Φ tValZ,
        Finset.sum_eq_zero (fun t _ ↦ by dsimp [tValZ]; norm_num; ring)]; ring
    have h6 : ∑ u ∈ Finset.range (nV Φ), (((vI Φ u).length : ℤ) *
        (if vcF Φ u = 0 then (2 : ℤ) else 5) + (if vcF Φ u = 0 then (2 : ℤ) else -1)) =
        12 * (nT Φ : ℤ) := by
      rw [Finset.sum_add_distrib, vc_balZ, hsum_const (fun c ↦ if c = 0 then (2 : ℤ) else 5)]
      norm_num; ring
    rw [h1, h2, h3, h4, h5, h6]
  rw [hL, hV]; dsimp [tT]; rw [cast_dP, dPZ_add2]; push_cast; dsimp [dPZ]; ring
private lemma lI_bd {V m c t : ℕ} (ht : t < m) (b : Bool) : dB V m (2 * V ^ 2) (2 * V)
    (if c < 2 then 3 * m ^ 2 + (t + 1) ^ 2 else 3 * m ^ 2 - 2 * (t + 1) ^ 2)
    (if c < 2 then 3 * m + (t + 1) else 3 * m - 2 * (t + 1))
    (if b then 2 else if c = 0 then 4 else 1) := by
  have : (t + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine dB_le (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
private lemma p0I_bd {V m u dt : ℕ} (hu : u < V) (hdt : dt ≤ 5) :
    dB V m (2 * V ^ 2 + (u + 1) ^ 2) (2 * V + (u + 1)) (3 * m ^ 2) (3 * m) dt := by
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  exact dB_le (by omega) (by omega) (by omega) (by omega) hdt
private lemma pDI_bd {V m c u e0 e1 dt : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (hdt : dt ≤ 5) : dB V m (2 * V ^ 2 + (u + 1) ^ 2) (2 * V + (u + 1))
    (if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
      else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2)
    (if c < 2 then 3 * m + (e0 + 1) - (e1 + 1) else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)) dt := by
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ m) 2
  have := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ m) 2
  refine dB_le (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hdt
private lemma qI_bd {V m c u e dt : ℕ} (hu : u < V) (he : e < m) (hdt : dt ≤ 5) :
    dB V m (2 * V ^ 2 - (u + 1) ^ 2) (2 * V - (u + 1))
      (if c < 2 then 3 * m ^ 2 - (e + 1) ^ 2 else 3 * m ^ 2 + 2 * (e + 1) ^ 2)
      (if c < 2 then 3 * m - (e + 1) else 3 * m + 2 * (e + 1)) dt := by
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have := Nat.pow_le_pow_left (by omega : e + 1 ≤ m) 2
  refine dB_le (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hdt
private lemma clsVal_m (c : ℕ) : clsVal c = 5 ∨ clsVal c = 6 ∨ clsVal c = 8 := by
  dsimp [clsVal]; split_ifs <;> omega
private lemma vC_dig {Φ : ThreeSATInstance} {u : ℕ} (hu : u < nV Φ) {x : ℕ} (hx : x ∈ vC Φ u) :
    let V := nV Φ; let m := nT Φ
    ∃ d5 d4 d3 d2 d1 d0 : ℕ, x = dP V m d5 d4 d3 d2 d1 d0 ∧ (d5 = 5 ∨ d5 = 6 ∨ d5 = 8) ∧
      d4 ≤ 3 * V ^ 2 ∧ d3 ≤ 3 * V ∧ d2 ≤ 5 * m ^ 2 ∧ d1 ≤ 5 * m ∧ d0 ≤ 5 ∧
      (d3 = 2 * V + (u + 1) ∨ d3 = 2 * V - (u + 1)) := by
  have ⟨_, _, hbd⟩ := vI_props hu; have hus := Nat.pow_le_pow_left (by omega : u + 1 ≤ nV Φ) 2
  have hm_e (e : ℕ) (he : e ∈ vI Φ u) : e + 1 ≤ nT Φ ∧ (e + 1) ^ 2 ≤ nT Φ ^ 2 :=
    ⟨show e < nT Φ from hbd e he, Nat.pow_le_pow_left (hbd e he) 2⟩
  dsimp [vC] at hx; rcases hinfo : (vEI Φ u).1 with _ | _
  · have ⟨he0, hs0⟩ := hm_e (vEI Φ u).2.1 (by simp [vI, hinfo])
    have ⟨he1, hs1⟩ := hm_e (vEI Φ u).2.2.1 (by simp [vI, hinfo])
    simp only [hinfo, Bool.false_eq_true, ↓reduceIte, p0I, qI, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, rfl, clsVal_m _, by omega,
      by omega, by first | omega | (split_ifs <;> omega), by first | omega | (split_ifs <;> omega),
      by first | omega | (split_ifs <;> omega), by first | left; rfl | right; rfl⟩
  · have ⟨he0, hs0⟩ := hm_e (vEI Φ u).2.1 (by simp [vI, hinfo])
    have ⟨he1, hs1⟩ := hm_e (vEI Φ u).2.2.1 (by simp [vI, hinfo])
    have ⟨he2, hs2⟩ := hm_e (vEI Φ u).2.2.2 (by simp [vI, hinfo])
    simp only [hinfo, ↓reduceIte, p0I, pDI, qI, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, _, rfl,
      clsVal_m _, by omega, by omega, by first | omega | (split_ifs <;> omega),
      by first | omega | (split_ifs <;> omega), by first | omega | (split_ifs <;> omega),
      by first | left; rfl | right; rfl⟩
private lemma lI_eq {V m c₁ t₁ c₂ t₂ : ℕ} (hc1 : c₁ < 3) (hc2 : c₂ < 3) (ht1 : t₁ < m)
    (ht2 : t₂ < m) {b₁ b₂ : Bool} : lI V m c₁ t₁ b₁ = lI V m c₂ t₂ b₂ ↔
      c₁ = c₂ ∧ t₁ = t₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  rcases (dP_eq (lI_bd ht1 b₁) (lI_bd ht2 b₂)).mp h with ⟨h5, _, _, _, h1, h0⟩
  have hcc : c₁ = c₂ := by
    rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2) with rfl | rfl | rfl <;>
      first | rfl | simp [clsVal] at h5
  subst hcc; have htt : t₁ = t₂ := by split_ifs at h1 <;> omega
  subst htt; refine ⟨rfl, rfl, ?_⟩
  cases b₁ <;> cases b₂ <;>
    first | rfl | (simp only [Bool.false_eq_true, ↓reduceIte] at h0; split_ifs at h0 <;> omega)
private lemma p0_ne_p0 {V m c u d₁ d₂ : ℕ} (hu : u < V) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) (hn : d₁ ≠ d₂) :
    p0I V m c u d₁ ≠ p0I V m c u d₂ := fun h ↦
  hn ((dP_eq (p0I_bd hu h1) (p0I_bd hu h2)).mp h).2.2.2.2.2
private lemma p0_ne_pD {V m c u e0 e1 d₁ d₂ : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) (hn : e0 ≠ e1) : p0I V m c u d₁ ≠ pDI V m c u e0 e1 d₂ := by
  intro h
  have hh := ((dP_eq (p0I_bd hu h1) (pDI_bd hu he0 he1 h2)).mp h).2.2.2.2.1
  split_ifs at hh <;> omega
private lemma q_ne_q_e {V m c u e₁ e₂ d₁ d₂ : ℕ} (hu : u < V) (he1 : e₁ < m) (he2 : e₂ < m)
    (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) (hn : e₁ ≠ e₂) : qI V m c u e₁ d₁ ≠ qI V m c u e₂ d₂ := by
  intro h
  have hh := ((dP_eq (qI_bd hu he1 h1) (qI_bd hu he2 h2)).mp h).2.2.2.2.1
  split_ifs at hh <;> omega
private lemma q_ne_q_dt {V m c u e d₁ d₂ : ℕ} (hu : u < V) (he : e < m) (h1 : d₁ ≤ 5)
    (h2 : d₂ ≤ 5) (hn : d₁ ≠ d₂) : qI V m c u e d₁ ≠ qI V m c u e d₂ := fun h ↦
  hn ((dP_eq (qI_bd hu he h1) (qI_bd hu he h2)).mp h).2.2.2.2.2
private lemma p0_ne_q {V m c u e d₁ d₂ : ℕ} (hu : u < V) (he : e < m) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) :
    p0I V m c u d₁ ≠ qI V m c u e d₂ := fun h ↦ by
  have hh := ((dP_eq (p0I_bd hu h1) (qI_bd hu he h2)).mp h).2.2.1; omega
private lemma pD_ne_q {V m c u e0 e1 e d₁ d₂ : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (he : e < m) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) : pDI V m c u e0 e1 d₁ ≠ qI V m c u e d₂ :=
  fun h ↦ by have hh := ((dP_eq (pDI_bd hu he0 he1 h1) (qI_bd hu he h2)).mp h).2.2.1; omega
private lemma dP_mod20 (V m d5 d4 d3 d2 d1 d0 : ℕ) (h : d0 < 20) :
    dP V m d5 d4 d3 d2 d1 d0 % 20 = d0 := by
  have hf : dP V m d5 d4 d3 d2 d1 d0 = d0 + 20 * (d1 + (15 * m + 5) * (d2 + (15 * m ^ 2 + 5) *
      (d3 + (10 * V + 5) * (d4 + (10 * V ^ 2 + 5) * d5)))) := by dsimp [dP]; ring
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
private lemma cg_sound (p : Fin 16 → Bool)
    (h6 : ∀ k : Fin 21, 6 ≤ k.val → ((cIL k.val).filter fun r ↦
      if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (h0 : ((cIL 0).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (_h1 : ((cIL 1).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0)
    (h3 : ((cIL 3).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0)
    (h4 : ((cIL 4).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (_h5 : ((cIL 5).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0) :
    False := by
  have hf15 := h6 ⟨15, by decide⟩ (by decide); have hf6 := h6 ⟨6, by decide⟩ (by decide)
  have hf20 := h6 ⟨20, by decide⟩ (by decide); dsimp [cIL] at h0 h3 h4 hf15 hf6 hf20
  simp only [List.filter_cons, List.filter_nil, show (0 : ℕ) < 16 by decide,
    show (1 : ℕ) < 16 by decide, show (4 : ℕ) < 16 by decide, show (5 : ℕ) < 16 by decide,
    show (13 : ℕ) < 16 by decide, show (15 : ℕ) < 16 by decide, ↓reduceDIte]
    at h0 h3 h4 hf15 hf6 hf20
  have hp13 : p 13 = true := by cases h : p 13 <;> simp [h] at h4 ⊢
  have hp1 : p 1 = false := by cases h : p 1 <;> simp [h] at h3 ⊢
  have hp0 : p 0 = true := by cases h : p 0 <;> simp [h, hp1] at h0 ⊢
  have hp5 : p 5 = false := by cases h : p 5 <;> simp [h, hp0] at hf15 ⊢
  have hp4 : p 4 = true := by cases h : p 4 <;> simp [h, hp5] at hf6 ⊢
  cases h : p 15 <;> simp [h, hp4, hp13] at hf20
end Computability
