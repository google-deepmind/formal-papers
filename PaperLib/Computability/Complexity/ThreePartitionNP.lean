module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.ThreePartition
public import PaperLib.Computability.Complexity.ThreePartitionReduction

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional NP-Completeness of Restricted and 4-Restricted 3-Partition

Proves soundness, completeness, and polynomial-time computability of
`Computability.threeSATToRestrictedThreePartition` from canonical 3-SAT to
`restrictedThreePartitionLanguage`, and deduces unconditional $\mathrm{NP}$-hardness and
$\mathrm{NP}$-completeness for `restrictedThreePartitionLanguage` and
`fourRestrictedThreePartitionLanguage` under standard Lean axioms.

## References

* Thomas Garrison, Marijn J. H. Heule, Bernardo Subercaseaux, *PackIt! Gamified Rectangle
  Packing*, arXiv:2403.12195 (2024) (source licensed under CC BY 4.0).
-/

public section

set_option linter.style.longFile 2700

namespace Computability

/-! ### Section 0: Internal Packing, Graph, and Item Algebra -/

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
      dPZ V m (a5 + b5) (a4 + b4) (a3 + b3) (a2 + b2) (a1 + b1) (a0 + b0) := by dsimp [dPZ]; ring
private lemma horner_eq {b a₁ r₁ a₂ r₂ : ℕ} (ha₁ : a₁ < b) (ha₂ : a₂ < b) :
    a₁ + b * r₁ = a₂ + b * r₂ ↔ a₁ = a₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := congrArg (· % b) h; have h2 := congrArg (· / b) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₁,
    Nat.mod_eq_of_lt ha₂] at h1; subst h1
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ha₁, zero_add, zero_add] at h2; exact ⟨rfl, h2⟩
private def dB (V m d4 d3 d2 d1 d0 : ℕ) : Prop :=
  d0 < 20 ∧ d1 < 15 * m + 5 ∧ d2 < 15 * m ^ 2 + 5 ∧ d3 < 10 * V + 5 ∧ d4 < 10 * V ^ 2 + 5
private lemma dB_le {V m d4 d3 d2 d1 d0 : ℕ} (h4 : d4 ≤ 3 * V ^ 2) (h3 : d3 ≤ 3 * V)
    (h2 : d2 ≤ 5 * m ^ 2) (h1 : d1 ≤ 5 * m) (h0 : d0 ≤ 5) : dB V m d4 d3 d2 d1 d0 :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩
private lemma dP_eq {V m a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 : ℕ}
    (ha : dB V m a4 a3 a2 a1 a0) (hb : dB V m b4 b3 b2 b1 b0) :
    dP V m a5 a4 a3 a2 a1 a0 = dP V m b5 b4 b3 b2 b1 b0 ↔
      a5 = b5 ∧ a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have heq (c5 c4 c3 c2 c1 c0 : ℕ) : dP V m c5 c4 c3 c2 c1 c0 = c0 + 20 * (c1 + (15 * m + 5) *
      (c2 + (15 * m ^ 2 + 5) * (c3 + (10 * V + 5) * (c4 + (10 * V ^ 2 + 5) * c5)))) := by
    dsimp [dP]; ring
  rw [heq, heq, horner_eq ha.1 hb.1, horner_eq ha.2.1 hb.2.1, horner_eq ha.2.2.1 hb.2.2.1,
    horner_eq ha.2.2.2.1 hb.2.2.2.1, horner_eq ha.2.2.2.2 hb.2.2.2.2]; tauto
private lemma dPZ_eq {V m : ℕ} {a5 a4 a3 a2 a1 a0 b5 b4 b3 b2 b1 b0 : ℤ}
    (h0 : 0 ≤ a5 ∧ 0 ≤ b5 ∧ 0 ≤ a4 ∧ a4 < 10 * (V : ℤ) ^ 2 + 5 ∧ 0 ≤ b4 ∧
      b4 < 10 * (V : ℤ) ^ 2 + 5 ∧ 0 ≤ a3 ∧ a3 < 10 * V + 5 ∧ 0 ≤ b3 ∧ b3 < 10 * V + 5 ∧
      0 ≤ a2 ∧ a2 < 15 * (m : ℤ) ^ 2 + 5 ∧ 0 ≤ b2 ∧ b2 < 15 * (m : ℤ) ^ 2 + 5 ∧
      0 ≤ a1 ∧ a1 < 15 * m + 5 ∧ 0 ≤ b1 ∧ b1 < 15 * m + 5 ∧ 0 ≤ a0 ∧ a0 < 20 ∧ 0 ≤ b0 ∧ b0 < 20)
    (h : dPZ V m a5 a4 a3 a2 a1 a0 = dPZ V m b5 b4 b3 b2 b1 b0) :
    a5 = b5 ∧ a4 = b4 ∧ a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  rcases h0 with ⟨ha5, hb5, ha4, ha4', hb4, hb4', ha3, ha3', hb3, hb3', ha2, ha2', hb2, hb2',
    ha1, ha1', hb1, hb1', ha0, ha0', hb0, hb0'⟩
  lift a5 to ℕ using ha5; lift b5 to ℕ using hb5; lift a4 to ℕ using ha4; lift b4 to ℕ using hb4
  lift a3 to ℕ using ha3; lift b3 to ℕ using hb3; lift a2 to ℕ using ha2; lift b2 to ℕ using hb2
  lift a1 to ℕ using ha1; lift b1 to ℕ using hb1; lift a0 to ℕ using ha0; lift b0 to ℕ using hb0
  rw [← cast_dP, ← cast_dP] at h
  have := (dP_eq ⟨by omega, by omega, by exact_mod_cast ha2', by omega, by exact_mod_cast ha4'⟩
    ⟨by omega, by omega, by exact_mod_cast hb2', by omega, by exact_mod_cast hb4'⟩).mp
    (Nat.cast_injective h)
  exact_mod_cast this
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
    | (have : (x + y + z) ^ 2 = 0 := by rw [hlin]; norm_num
       exfalso; nlinarith)
private lemma cs_3L {a b c : ℤ} (h1 : a + b - 2 * c = 0) (h2 : a ^ 2 + b ^ 2 - 2 * c ^ 2 = 0) :
    a = b ∧ b = c := by
  have hc : 2 * c = a + b := by omega
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by have := congrArg (· ^ 2) hc; linarith))
  exact ⟨hab, by omega⟩
private lemma cs_pair {t e0 e1 e2 : ℤ} (h1 : t + e0 = e1 + e2)
    (h2 : t ^ 2 + e0 ^ 2 = e1 ^ 2 + e2 ^ 2) : (t = e1 ∧ e0 = e2) ∨ (t = e2 ∧ e0 = e1) := by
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
private def mT (Φ : ThreeSATInstance) : ℕ := (6 * Φ.numVars + 16) * Φ.clauses.length
private def mV (Φ : ThreeSATInstance) : ℕ := (9 * Φ.numVars + 18) * Φ.clauses.length
private lemma mT_eq (Φ : ThreeSATInstance) : mT Φ = 2 * rH Φ + 16 * Φ.clauses.length := by
  dsimp [mT, rH, eC]; ring
private lemma mV_eq (Φ : ThreeSATInstance) : mV Φ = 3 * rH Φ + eC Φ + 15 * Φ.clauses.length := by
  dsimp [mV, rH, eC]; ring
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
  dsimp [vcF, vcls]; simp [show u < Φ.numVars * (3 * Φ.clauses.length) from h]
private lemma vc_r1 {Φ : ThreeSATInstance} {u : ℕ} (h1 : rH Φ ≤ u) (h2 : u < 2 * rH Φ) :
    vcF Φ u = if ((u - rH Φ) % eC Φ) % 3 = 0 then 1 else 0 := by
  dsimp [vcF, vcls, rH, eC] at *; simp [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega, h2]
private lemma vc_r2 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 2 * rH Φ ≤ u) (h2 : u < 3 * rH Φ) :
    vcF Φ u = if ((u - 2 * rH Φ) % eC Φ) % 3 = 0 then 0 else 1 := by
  dsimp [vcF, vcls, rH, eC] at *
  simp [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by omega, h2]
private lemma vc_r3 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * rH Φ ≤ u) (h2 : u < 3 * rH Φ + eC Φ) :
    vcF Φ u = if (u - 3 * rH Φ) % 3 = 0 then 0 else 1 := by
  dsimp [vcF, vcls, rH, eC] at *
  simp [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) by omega, h2]; rfl
private lemma vc_r4 {Φ : ThreeSATInstance} {u : ℕ} (h1 : 3 * rH Φ + eC Φ ≤ u) :
    vcF Φ u = let k := (u - (3 * rH Φ + eC Φ)) % 15; if k < 5 then 0 else if k < 9 then 1 else 2
    := by
  dsimp [vcF, vcls, rH, eC] at *
  simp [show ¬u < Φ.numVars * (3 * Φ.clauses.length) by omega,
    show ¬u < 2 * (Φ.numVars * (3 * Φ.clauses.length)) by omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) by omega,
    show ¬u < 3 * (Φ.numVars * (3 * Φ.clauses.length)) + 3 * Φ.clauses.length by omega]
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
private def cCover (b0 b1 b2 : Bool) : List ℕ := match b0, b1, b2 with
  | false, false, true => [0, 4, 6, 8, 9, 14]   | false, true, false => [1, 5, 6, 10, 11, 13]
  | false, true, true => [1, 5, 6, 10, 11, 15]  | true, false, false => [2, 5, 6, 10, 12, 13]
  | true, false, true => [2, 5, 6, 10, 12, 15]  | true, true, false => [3, 5, 7, 8, 9, 13]
  | true, true, true => [3, 5, 7, 8, 9, 15]     | false, false, false => []
private lemma cg_complete : ∀ b0 b1 b2 : Bool, (b0 || b1 || b2) = true →
    (∀ k : Fin 21, 6 ≤ k.val → ((cIL k.val).filter (· ∈ cCover b0 b1 b2)).length = 1) ∧
    (∀ s : Fin 3, let b := match s.val with | 0 => b0 | 1 => b1 | _ => b2
      ((cIL (2 * s.val)).filter (· ∈ cCover b0 b1 b2)).length = (if !b then 1 else 0) ∧
      ((cIL (2 * s.val + 1)).filter (· ∈ cCover b0 b1 b2)).length = (if b then 1 else 0)) := by
  decide
private lemma cg_sound (p : Fin 16 → Bool)
    (h6 : ∀ k : Fin 21, 6 ≤ k.val → ((cIL k.val).filter fun r ↦
      if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (h0 : ((cIL 0).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1)
    (h3 : ((cIL 3).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0)
    (h4 : ((cIL 4).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1) :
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
    (hk : k < 21) : lvG Φ j k < mV Φ ∧ vcF Φ (lvG Φ j k) = cLC k := by
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl
  have ⟨hs1, hs2⟩ := cLC_spec ⟨k, hk⟩; dsimp only at hs1 hs2; rw [mV_eq]; dsimp [lvG]
  split_ifs with h6 h2
  · have he : 3 * j + k / 2 < eC Φ := by omega
    have hsv := mul_e_lt_rH (sVF_lt he) he; refine ⟨by omega, ?_⟩
    rw [vc_r2 (by omega) (by omega), show 2 * rH Φ + sVF Φ (3 * j + k / 2) * eC Φ +
      (3 * j + k / 2) - 2 * rH Φ = sVF Φ (3 * j + k / 2) * eC Φ + (3 * j + k / 2) by omega,
      (dm_left he).2, (dm_right (show k / 2 < 3 by omega)).2, hs1 h6]
  · have he : 3 * j + k / 2 < eC Φ := by omega
    refine ⟨by omega, by rw [vc_r3 (by omega) (by omega), show 3 * rH Φ + (3 * j + k / 2) -
      3 * rH Φ = 3 * j + k / 2 by omega, (dm_right (show k / 2 < 3 by omega)).2, hs1 h6]⟩
  · refine ⟨by omega, ?_⟩
    rw [vc_r4 (by omega), show 3 * rH Φ + eC Φ + 15 * j + (k - 6) - (3 * rH Φ + eC Φ) =
      15 * j + (k - 6) by omega]; dsimp only
    rw [(dm_right (show k - 6 < 15 by omega)).2, hs2 (by omega)]
private lemma tVF_props {Φ : ThreeSATInstance} {t : ℕ} (ht : t < mT Φ) :
    let tv := tVF Φ t; tv.1 < mV Φ ∧ tv.2.1 < mV Φ ∧ tv.2.2 < mV Φ ∧
      vcF Φ tv.1 = 0 ∧ vcF Φ tv.2.1 = 1 ∧ vcF Φ tv.2.2 = 2 := by
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl; rw [mT_eq] at ht; have hV := mV_eq Φ
  by_cases hring : t < 2 * rH Φ
  · dsimp [tVF]; simp only [hring, ↓reduceIte]
    have hE : 0 < eC Φ := by
      by_contra hz; simp [rH, show eC Φ = 0 by omega] at hring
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
    all_goals exact ⟨by omega, by omega, by omega, by assumption, by assumption, by assumption⟩
  · dsimp [tVF]; simp only [hring, ↓reduceIte]
    have hj : (t - 2 * rH Φ) / 16 < Φ.clauses.length := by omega
    have ⟨h1, h2, h3, c1, c2, c3⟩ := cTL_props ⟨(t - 2 * rH Φ) % 16, Nat.mod_lt _ (by decide)⟩
    have p1 := lvG_props hj h1; have p2 := lvG_props hj h2; have p3 := lvG_props hj h3
    exact ⟨p1.1, p2.1, p3.1, p1.2.trans c1, p2.2.trans c2, p3.2.trans c3⟩
private lemma vI_props {Φ : ThreeSATInstance} {u : ℕ} (hu : u < mV Φ) : (vI Φ u).Nodup ∧
    ((vI Φ u).length = 2 ∨ (vI Φ u).length = 3) ∧ ∀ t ∈ vI Φ u, t < mT Φ := by
  have hmcl : 0 < Φ.clauses.length := Nat.pos_of_ne_zero fun h ↦ by simp [mV, h] at hu
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl; have hE : 0 < eC Φ := by omega
  have hm_eq := mT_eq Φ; have hV_eq := mV_eq Φ
  have pok {a b : ℕ} (ha : a < mT Φ) (hb : b < mT Φ) (hne : a ≠ b) :
      [a, b].Nodup ∧ ([a, b].length = 2 ∨ [a, b].length = 3) ∧ ∀ t ∈ [a, b], t < mT Φ :=
    ⟨by simp [hne], Or.inl rfl, fun t ht ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> assumption⟩
  have cmap (cb : ℕ) (k : Fin 21) (hcb : cb + 16 ≤ mT Φ) :
      ((cIL k.val).map (cb + ·)).Nodup ∧ ∀ t ∈ (cIL k.val).map (cb + ·), cb ≤ t ∧ t < mT Φ := by
    refine ⟨(cIL_props k).1.map fun _ _ h ↦ by omega, fun t ht ↦ ?_⟩
    rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩; have := (cIL_props k).2.1 r hr; omega
  by_cases h1 : u < rH Φ
  · rw [vI_r0 h1]; have := Nat.mod_lt u hE
    have hlt2 := mul_e_lt_rH
      (Nat.div_lt_of_lt_mul (by dsimp [rH] at h1; rw [Nat.mul_comm]; exact h1))
      (show (if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1) < eC Φ by split_ifs <;> omega)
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
            fun t ht ↦ by rcases List.mem_cons.mp ht with rfl | ht <;> [omega; exact (hbd _ ht).2]⟩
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
            fun t ht ↦ by rcases List.mem_cons.mp ht with rfl | ht <;> [omega; exact (hbd _ ht).2]⟩
        · rw [vI_r4 (by omega)]; let kF : Fin 21 := ⟨6 + (u - (3 * rH Φ + eC Φ)) % 15, by omega⟩
          have ⟨hnd, hbd⟩ := cmap (2 * rH Φ + 16 * ((u - (3 * rH Φ + eC Φ)) / 15)) kF (by omega)
          exact ⟨hnd,
            by simpa [List.length_map] using (cIL_props kF).2.2.2.2 (by dsimp [kF]; omega),
            fun t ht ↦ (hbd _ ht).2⟩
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
    · dsimp [lvG] at heq; simp only [h61, h62, hp1, hp2, ↓reduceIte] at heq
      have hm := congrArg (· % eC Φ) (show sVF Φ (3 * j₁ + k₁ / 2) * eC Φ + (3 * j₁ + k₁ / 2) =
        sVF Φ (3 * j₂ + k₂ / 2) * eC Φ + (3 * j₂ + k₂ / 2) by omega)
      rw [(dm_left (by omega : 3 * j₁ + k₁ / 2 < eC Φ)).2,
        (dm_left (by omega : 3 * j₂ + k₂ / 2 < eC Φ)).2] at hm; omega
    · have := b1.1 ⟨h61, hp1⟩; have := b2.2.1 ⟨h62, hp2⟩; omega
    · have := b1.2.1 ⟨h61, hp1⟩; have := b2.1 ⟨h62, hp2⟩; omega
    · dsimp [lvG] at heq; simp only [h61, h62, hp1, hp2, ↓reduceIte] at heq; omega
  · by_cases hp1 : k₁ % 2 = 0 <;> [have := b1.1 ⟨h61, hp1⟩; have := b1.2.1 ⟨h61, hp1⟩] <;>
      have := b2.2.2 (by omega) <;> omega
  · by_cases hp2 : k₂ % 2 = 0 <;> [have := b2.1 ⟨h62, hp2⟩; have := b2.2.1 ⟨h62, hp2⟩] <;>
      have := b1.2.2 (by omega) <;> omega
  · dsimp [lvG] at heq; simp only [h61, h62, ↓reduceIte] at heq; omega
private lemma mem_vI_cl {Φ : ThreeSATInstance} {u t j0 : ℕ} (ht : t < mT Φ)
    (hj0 : j0 < Φ.clauses.length) (k0 : Fin 21) (hu_eq : u = lvG Φ j0 k0.val)
    (ht2 : 2 * rH Φ ≤ t) : t ∈ (cIL k0.val).map (fun r ↦ 2 * rH Φ + 16 * j0 + r) ↔
      (tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨ (tVF Φ t).2.2 = u := by
  have hm_eq := mT_eq Φ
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
private lemma mem_vI {Φ : ThreeSATInstance} {u t : ℕ} (hu : u < mV Φ) (ht : t < mT Φ) :
    t ∈ vI Φ u ↔ tvByCls Φ t (vcF Φ u) = u := by
  have hmcl : 0 < Φ.clauses.length := Nat.pos_of_ne_zero fun h ↦ by simp [mV, h] at hu
  have hE_eq : eC Φ = 3 * Φ.clauses.length := rfl; have hE : 0 < eC Φ := by omega
  have hV_eq := mV_eq Φ; have hm_eq := mT_eq Φ; have ⟨_, _, _, hc0, hc1, hc2⟩ := tVF_props ht
  have hge_of (h : 2 * rH Φ ≤ t) :
      2 * rH Φ ≤ (tVF Φ t).1 ∧ 2 * rH Φ ≤ (tVF Φ t).2.1 ∧ 2 * rH Φ ≤ (tVF Φ t).2.2 := by
    dsimp [tVF]; simp only [show ¬t < 2 * rH Φ by omega, ↓reduceIte]
    exact ⟨lvG_ge .., lvG_ge .., lvG_ge ..⟩
  rw [show tvByCls Φ t (vcF Φ u) = u ↔ (tVF Φ t).1 = u ∨ (tVF Φ t).2.1 = u ∨
      (tVF Φ t).2.2 = u from ⟨fun h ↦ by dsimp [tvByCls] at h; split_ifs at h <;> tauto,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp [tvByCls, hc0, hc1, hc2]⟩]
  by_cases h1 : u < rH Φ
  · rw [vI_r0 h1]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    set pe := if u % eC Φ = 0 then eC Φ - 1 else u % eC Φ - 1
    have hpe : pe < eC Φ := by have := Nat.mod_lt u hE; dsimp [pe]; split_ifs <;> omega
    have hlt2 := mul_e_lt_rH
      (Nat.div_lt_of_lt_mul (by dsimp [rH] at h1; rw [Nat.mul_comm]; exact h1)) hpe
    by_cases ht2 : t < 2 * rH Φ
    · rw [tVF_ring_or ht2]; have ⟨_, _, hz⟩ := tVF_ring_bd hE ht2
      have hdm1 := Nat.div_add_mod (t / 2) (eC Φ); rw [Nat.mul_comm] at hdm1
      have hdm2 := Nat.div_add_mod u (eC Φ); rw [Nat.mul_comm] at hdm2; constructor
      · rintro (rfl | rfl) <;> left
        · rw [show (2 * u) / 2 = u by omega, show (2 * u) % 2 = 0 by omega]; simp [hdm2]
        · have hd := dm_left (a := u / eC Φ) hpe
          rw [show (2 * (u / eC Φ * eC Φ + pe) + 1) / 2 = u / eC Φ * eC Φ + pe by omega,
            hd.1, hd.2, show (2 * (u / eC Φ * eC Φ + pe) + 1) % 2 = 1 by omega]
          simp only [one_ne_zero, ↓reduceIte, pe]; split_ifs with hz0
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ eC Φ), Nat.mod_self, ← hz0, hdm2]
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ u % eC Φ), Nat.mod_eq_of_lt (Nat.mod_lt u hE),
              hdm2]
      · intro hor; have ha : (t / 2) / eC Φ * eC Φ + (if t % 2 = 0 then (t / 2) % eC Φ
            else ((t / 2) % eC Φ + 1) % eC Φ) = u := by omega
        by_cases hb0 : t % 2 = 0
        · left; simp only [hb0, ↓reduceIte, hdm1] at ha; omega
        · right; simp only [hb0, ↓reduceIte] at ha
          have hm1 := dm_left (a := (t / 2) / eC Φ) (Nat.mod_lt ((t / 2) % eC Φ + 1) hE)
          have hm2 := dm_left (a := u / eC Φ) (Nat.mod_lt u hE)
          have hd : (t / 2) / eC Φ = u / eC Φ := by rw [← hm1.1, ← hm2.1, ha, hdm2]
          have hm : ((t / 2) % eC Φ + 1) % eC Φ = u % eC Φ := by rw [← hm1.2, ← hm2.2, ha, hdm2]
          have he_lt := Nat.mod_lt (t / 2) hE; have hu_lt := Nat.mod_lt u hE
          have he_eq : (t / 2) % eC Φ = pe := by
            dsimp [pe]; by_cases hw : (t / 2) % eC Φ + 1 = eC Φ
            · rw [hw, Nat.mod_self] at hm; simp [hm.symm]; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hm; split_ifs <;> omega
          rw [show t = 2 * (t / 2) + 1 by omega, hdm1.symm, hd, he_eq]
    · have := hge_of (by omega); constructor <;>
        [rintro (h | h) <;> omega; rintro (h | h | h) <;> omega]
  · by_cases h2 : u < 2 * rH Φ
    · rw [vI_r1 (by omega) h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases ht2 : t < 2 * rH Φ
      · rw [tVF_ring_or ht2]; have ⟨ha, _, hz⟩ := tVF_ring_bd hE ht2; omega
      · have := hge_of (by omega); constructor <;>
          [rintro (h | h) <;> omega; rintro (h | h | h) <;> omega]
    · by_cases h3 : u < 3 * rH Φ
      · by_cases hne : (u - 2 * rH Φ) / eC Φ ≠ sVF Φ ((u - 2 * rH Φ) % eC Φ)
        · rw [vI_r2_ne (by omega) h3 hne]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          by_cases ht2 : t < 2 * rH Φ
          · rw [tVF_ring_or ht2]; have ⟨ha, _, _⟩ := tVF_ring_bd hE ht2; constructor
            · rintro (ht_eq | ht_eq) <;> right <;> right <;>
                (have hq' : t / 2 = u - 2 * rH Φ := by omega) <;>
                (split_ifs with hsv <;> [exact absurd (hq' ▸ hsv) hne;
                  exact absurd (hq' ▸ hsv) hne; omega])
            · rintro (h | h | h) <;> try omega
              split_ifs at h <;> omega
          · constructor
            · rintro (h | h) <;> omega
            · intro hor; exfalso
              have hp := cTL_props ⟨(t - 2 * rH Φ) % 16, Nat.mod_lt _ (by decide)⟩
              have hbad (k : ℕ) (hk : k < 21) (h : lvG Φ ((t - 2 * rH Φ) / 16) k = u) : False := by
                dsimp [lvG] at h; split_ifs at h with h6 hp2
                · have hdm := dm_left (a := sVF Φ (3 * ((t - 2 * rH Φ) / 16) + k / 2))
                    (by omega : 3 * ((t - 2 * rH Φ) / 16) + k / 2 < eC Φ)
                  have hs : u - 2 * rH Φ = sVF Φ (3 * ((t - 2 * rH Φ) / 16) + k / 2) * eC Φ +
                    (3 * ((t - 2 * rH Φ) / 16) + k / 2) := by omega
                  apply hne; rw [hs, hdm.1, hdm.2]
                · omega
                · omega
              dsimp [tVF] at hor; simp only [ht2, ↓reduceIte] at hor
              rcases hor with h | h | h <;>
                [exact hbad _ hp.1 h; exact hbad _ hp.2.1 h; exact hbad _ hp.2.2.1 h]
        · rw [not_ne_iff] at hne; rw [vI_r2_eq (by omega) h3 hne, List.mem_cons]
          by_cases ht2 : t < 2 * rH Φ
          · have hmem : ¬t ∈ (cIL (2 * ((u - 2 * rH Φ) % eC Φ % 3))).map
                fun r ↦ 2 * rH Φ + 16 * ((u - 2 * rH Φ) % eC Φ / 3) + r := fun hm ↦ by
              rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            rw [tVF_ring_or ht2]; have ⟨ha, _, _⟩ := tVF_ring_bd hE ht2
            simp only [hmem, or_false]; constructor
            · intro h; right; right
              have hq' : t / 2 = u - 2 * rH Φ := by
                cases hsp : sPF Φ ((u - 2 * rH Φ) % eC Φ) <;> simp [hsp] at h <;> omega
              split_ifs with hsv hpol
              · omega
              · exfalso; apply hpol; rw [hq']
                cases hsp : sPF Φ ((u - 2 * rH Φ) % eC Φ) <;> simp [hsp] at h <;>
                  simp [h, show ∀ k, (2 * k) % 2 = 0 from fun _ ↦ by omega,
                    show ∀ k, (2 * k + 1) % 2 = 1 from fun _ ↦ by omega]
              · omega
            · rintro (h | h | h) <;> try omega
              split_ifs at h with hsv hpol
              · rw [show t / 2 = u - 2 * rH Φ by omega] at hpol
                rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht0 <;>
                  cases hsp : sPF Φ ((u - 2 * rH Φ) % eC Φ) <;>
                  simp [ht0, hsp] at hpol ⊢ <;> omega
              · omega
              · exact absurd (by rw [show t / 2 = u - 2 * rH Φ by omega]; exact hne) hsv
          · simp only [show t ≠ 2 * (u - 2 * rH Φ) +
              (if sPF Φ ((u - 2 * rH Φ) % eC Φ) then 0 else 1) by split_ifs <;> omega, false_or]
            have he := Nat.mod_lt (u - 2 * rH Φ) hE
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
                fun r ↦ 2 * rH Φ + 16 * ((u - 3 * rH Φ) / 3) + r := fun hm ↦ by
              rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega
            rw [tVF_ring_or ht2]; have ⟨ha, _, _⟩ := tVF_ring_bd hE ht2
            simp only [hmem, or_false]
            have hdiv := Nat.div_add_mod (t / 2) (eC Φ); rw [Nat.mul_comm] at hdiv; constructor
            · intro h; right; right; have hm := dm_left (a := sVF Φ (u - 3 * rH Φ)) he
              have hq' : t / 2 = sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ) := by
                cases hsp : sPF Φ (u - 3 * rH Φ) <;> simp [hsp] at h <;> omega
              split_ifs with hsv hpol
              · cases hsp : sPF Φ (u - 3 * rH Φ) <;>
                  simp only [hsp, ↓reduceIte, Bool.false_eq_true] at h <;>
                  (rw [hq', hm.2, h, hsp] at hpol; simp at hpol)
              · rw [hq', hm.2]; omega
              · exact absurd (by rw [hq', hm.1, hm.2]) hsv
            · rintro (h | h | h) <;> try omega
              split_ifs at h with hsv hpol <;> try omega
              have heq : (t / 2) % eC Φ = u - 3 * rH Φ := by omega
              have hq_eq : t / 2 = sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ) := by
                rw [← hdiv, hsv, heq]
              rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht0 <;>
                cases hsp : sPF Φ (u - 3 * rH Φ) <;> simp [ht0, heq, hsp] at hpol ⊢ <;> omega
          · simp only [show t ≠ 2 * (sVF Φ (u - 3 * rH Φ) * eC Φ + (u - 3 * rH Φ)) +
              (if sPF Φ (u - 3 * rH Φ) then 1 else 0) by split_ifs <;> omega, false_or]
            refine mem_vI_cl ht (by omega) ⟨2 * ((u - 3 * rH Φ) % 3) + 1, by omega⟩ ?_ (by omega)
            dsimp [lvG]; simp only [show 2 * ((u - 3 * rH Φ) % 3) + 1 < 6 by omega,
              show ¬(2 * ((u - 3 * rH Φ) % 3) + 1) % 2 = 0 by omega, ↓reduceIte]; omega
        · rw [vI_r4 (by omega)]; by_cases ht2 : t < 2 * rH Φ
          · rw [tVF_ring_or ht2]; have ⟨ha, hz, _⟩ := tVF_ring_bd hE ht2
            exact ⟨fun hm ↦ by rcases List.mem_map.mp hm with ⟨r, _, hrt⟩; omega,
              by rintro (h | h | h) <;> omega⟩
          · refine mem_vI_cl ht (by omega) ⟨6 + (u - (3 * rH Φ + eC Φ)) % 15, by omega⟩ ?_
              (by omega)
            dsimp [lvG]; simp only [show ¬6 + (u - (3 * rH Φ + eC Φ)) % 15 < 6 by omega, ↓reduceIte]
            omega
private lemma sum_vI_tV (Φ : ThreeSATInstance) (g : ℕ → ℕ → ℤ) :
    (∑ u ∈ Finset.range (mV Φ), ((vI Φ u).map fun t ↦ g (vcF Φ u) t).sum) =
      ∑ t ∈ Finset.range (mT Φ), (g 0 t + g 1 t + g 2 t) := by
  have lsum (L : List ℕ) (hnd : L.Nodup) (hbd : ∀ t ∈ L, t < mT Φ) (f : ℕ → ℤ) :
      (L.map f).sum = ∑ t ∈ Finset.range (mT Φ), if t ∈ L then f t else 0 := by
    rw [← Finset.sum_filter, show (Finset.range (mT Φ)).filter (· ∈ L) = L.toFinset by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbd t h, h⟩⟩, List.sum_toFinset _ hnd]
  rw [Finset.sum_congr rfl fun u hu ↦ lsum _ (vI_props (Finset.mem_range.mp hu)).1
      (vI_props (Finset.mem_range.mp hu)).2.2 _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.mp ht; have ⟨h0, h1, h2, hc0, hc1, hc2⟩ := tVF_props ht'
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (mV Φ)) (t := Finset.range 3)
    (fun u _ ↦ Finset.mem_range.mpr (vc_lt3 Φ.numVars Φ.clauses.length u))
    (fun u ↦ if t ∈ vI Φ u then g (vcF Φ u) t else 0)]
  have hS (c : ℕ) (hc : c < 3) : (∑ u ∈ (Finset.range (mV Φ)).filter (fun u ↦ vcF Φ u = c),
      if t ∈ vI Φ u then g (vcF Φ u) t else 0) = g c t := by
    rw [← Finset.sum_filter, show ((Finset.range (mV Φ)).filter (fun u ↦ vcF Φ u = c)).filter
        (fun u ↦ t ∈ vI Φ u) = {tvByCls Φ t c} by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨⟨hu, hcu⟩, hm⟩ ↦ ((mem_vI hu ht').mp hm).symm.trans (by rw [hcu]), ?_⟩
      rintro rfl; obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      all_goals exact ⟨⟨by assumption, by assumption⟩, (mem_vI (by assumption) ht').mpr
        (by simp [tvByCls, hc0, hc1, hc2])⟩, Finset.sum_singleton]
    obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    all_goals simp [tvByCls, hc0, hc1, hc2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hS 0 (by omega),
    hS 1 (by omega), hS 2 (by omega)]
private lemma sum_per (p k : ℕ) (f : ℕ → ℤ) (hf : ∀ x, f (x + p) = f x) :
    ∑ x ∈ Finset.range (k * p), f x = (k : ℤ) * ∑ r ∈ Finset.range p, f r := by
  have hq (q r : ℕ) : f (q * p + r) = f r := by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, add_right_comm, hf, ih]
  induction k with | zero => simp | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_congr rfl fun r _ ↦ hq k r]
    push_cast; ring
private lemma vc_balZ (Φ : ThreeSATInstance) :
    ∑ u ∈ Finset.range (mV Φ), (if vcF Φ u = 0 then (2 : ℤ) else -1) = 0 := by
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | _; · simp [mV, hm0]
  let f : ℕ → ℤ := fun u ↦ if vcF Φ u = 0 then 2 else -1
  have hV : mV Φ = rH Φ + rH Φ + (rH Φ + eC Φ) + 15 * Φ.clauses.length := by rw [mV_eq]; ring
  rw [hV, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have h0 : ∑ u ∈ Finset.range (rH Φ), f u = -(3 * (Φ.numVars : ℤ) * Φ.clauses.length) := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f u = -1 by simp [f, vc_r0 (Finset.mem_range.mp hu)]]
    simp [rH, eC]; ring
  have h1 : ∑ u ∈ Finset.range (rH Φ), f (rH Φ + u) = 3 * (Φ.numVars : ℤ) * Φ.clauses.length := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f (rH Φ + u) = if u % 3 = 0 then (-1 : ℤ) else 2 by
      have hu' := Finset.mem_range.mp hu; dsimp [f]
      rw [vc_r1 (by omega) (by omega), show rH Φ + u - rH Φ = u by omega,
        Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, by dsimp [eC]⟩]
      by_cases hm : u % 3 = 0 <;> simp [hm],
      show rH Φ = (Φ.numVars * Φ.clauses.length) * 3 by dsimp [rH, eC]; ring,
      sum_per 3 _ _ fun x ↦ by simp [Nat.add_mod_right]]; simp [Finset.sum_range_succ]; ring
  have h23 : ∑ u ∈ Finset.range (rH Φ + eC Φ), f (rH Φ + rH Φ + u) = 0 := by
    rw [Finset.sum_congr rfl fun u hu ↦ show f (rH Φ + rH Φ + u) =
        if u % 3 = 0 then (2 : ℤ) else -1 by
      have hu' := Finset.mem_range.mp hu; dsimp [f]; by_cases hu2 : u < rH Φ
      · rw [vc_r2 (by omega) (by omega), show rH Φ + rH Φ + u - 2 * rH Φ = u by omega,
          Nat.mod_mod_of_dvd _ ⟨Φ.clauses.length, by dsimp [eC]⟩]
        by_cases hm : u % 3 = 0 <;> simp [hm]
      · rw [vc_r3 (by omega) (by omega), show rH Φ + rH Φ + u - 3 * rH Φ = u - rH Φ by omega,
          show (u - rH Φ) % 3 = u % 3 by
            rcases (⟨Φ.numVars * Φ.clauses.length, by dsimp [rH, eC]; ring⟩ : 3 ∣ rH Φ) with ⟨k, hk⟩
            omega]; by_cases hm : u % 3 = 0 <;> simp [hm],
      show rH Φ + eC Φ = ((Φ.numVars + 1) * Φ.clauses.length) * 3 by dsimp [rH, eC]; ring,
      sum_per 3 _ _ fun x ↦ by simp [Nat.add_mod_right]]; simp [Finset.sum_range_succ]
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
private abbrev lIu (Φ : ThreeSATInstance) (u : ℕ) := lI (mV Φ) (mT Φ) (vcF Φ u)
private abbrev p0u (Φ : ThreeSATInstance) (u : ℕ) := p0I (mV Φ) (mT Φ) (vcF Φ u) u
private abbrev pDu (Φ : ThreeSATInstance) (u : ℕ) := pDI (mV Φ) (mT Φ) (vcF Φ u) u
private abbrev qIu (Φ : ThreeSATInstance) (u : ℕ) := qI (mV Φ) (mT Φ) (vcF Φ u) u
private def lC (Φ : ThreeSATInstance) (t : ℕ) : List ℕ :=
  let V := mV Φ; let m := mT Φ
  [lI V m 0 t true, lI V m 0 t false, lI V m 1 t true,
   lI V m 1 t false, lI V m 2 t true, lI V m 2 t false]
private def vC (Φ : ThreeSATInstance) (u : ℕ) : List ℕ :=
  let V := mV Φ; let m := mT Φ; let c := vcF Φ u; let info := vEI Φ u
  if info.1 then
    [p0I V m c u (if c = 0 then 0 else 1), p0I V m c u (if c = 0 then 2 else 0),
     pDI V m c u info.2.1 info.2.2.1 (if c = 0 then 2 else 0),
     qI V m c u info.2.2.2 (if c = 0 then 2 else 4),
     qI V m c u info.2.1 (if c = 0 then 2 else 4), qI V m c u info.2.1 (if c = 0 then 0 else 5)]
  else [p0I V m c u (if c = 0 then 0 else 3), p0I V m c u 2,
     qI V m c u info.2.1 2, qI V m c u info.2.2.1 2]
private lemma xs_eq (Φ : ThreeSATInstance) :
    threeSATToRestrictedThreePartition Φ = if Φ.clauses.length = 0 then [10, 12, 17]
      else (List.range (mT Φ)).flatMap (lC Φ) ++ (List.range (mV Φ)).flatMap (vC Φ) := by
  rw [threeSATToRestrictedThreePartition_def]; rfl
private def tgtT (V m : ℕ) : ℕ := dP V m 19 (6 * V ^ 2) (6 * V) (9 * m ^ 2) (9 * m) 6
private lemma l_fm_len {α : Type} (n : ℕ) (f : ℕ → List α) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
private lemma l_fm_sum (n : ℕ) (f : ℕ → List ℕ) :
    ((List.range n).flatMap f).sum = ∑ i ∈ Finset.range n, (f i).sum := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
private lemma sum_vI_len (Φ : ThreeSATInstance) :
    ∑ u ∈ Finset.range (mV Φ), (vI Φ u).length = 3 * mT Φ := by
  have h := sum_vI_tV Φ (fun _ _ ↦ (1 : ℤ))
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    show (1 : ℤ) + 1 + 1 = 3 by norm_num, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [mul_comm] at h; exact_mod_cast h
private lemma xs_len {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).length = 12 * mT Φ := by
  rw [xs_eq]; simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.length_append,
    l_fm_len]
  have hvc (u : ℕ) : (vC Φ u).length = 2 * (vI Φ u).length := by
    dsimp [vC, vI]; cases (vEI Φ u).1 <;> rfl
  simp only [lC, List.length_cons, List.length_nil, Finset.sum_const, Finset.card_range,
    smul_eq_mul, hvc, ← Finset.mul_sum, sum_vI_len]; ring
private def tValZ (c t : ℕ) : ℤ := if c < 2 then (t : ℤ) + 1 else -2 * ((t : ℤ) + 1)
private def tSqZ (c t : ℕ) : ℤ := if c < 2 then ((t : ℤ) + 1) ^ 2 else -2 * ((t : ℤ) + 1) ^ 2
private lemma lI_cast {V m c t : ℕ} (ht : t < m) (b : Bool) :
    (lI V m c t b : ℤ) = dPZ V m (clsVal c) (2 * (V : ℤ) ^ 2) (2 * V)
      (3 * (m : ℤ) ^ 2 + tSqZ c t) (3 * m + tValZ c t) (if b then 2 else if c = 0 then 4 else 1)
    := by
  have hs := Nat.pow_le_pow_left (by omega : t + 1 ≤ m) 2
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
  have hs0 := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ m) 2
  have hs1 := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ m) 2
  dsimp [pDI, tSqZ, tValZ]; rw [cast_dP]; by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte]
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; dsimp [dPZ]; ring
private lemma qI_cast {V m c u e dt : ℕ} (hu : u < V) (he : e < m) :
    (qI V m c u e dt : ℤ) = dPZ V m (clsVal (if c = 2 then 1 else 2))
      (2 * (V : ℤ) ^ 2 - ((u : ℤ) + 1) ^ 2) (2 * V - (u + 1))
      (3 * (m : ℤ) ^ 2 - tSqZ c e) (3 * m - tValZ c e) dt := by
  have hus := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have hes := Nat.pow_le_pow_left (by omega : e + 1 ≤ m) 2
  dsimp [qI, tSqZ, tValZ]; rw [cast_dP]
  rw [Nat.cast_sub (by omega : u + 1 ≤ 2 * V), Nat.cast_sub (by omega : (u + 1) ^ 2 ≤ 2 * V ^ 2)]
  by_cases hc : c < 2 <;> simp only [hc, ↓reduceIte]
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; congr 1
  · push_cast; congr 1
private lemma xs_sum {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    (threeSATToRestrictedThreePartition Φ).sum = 4 * mT Φ * tgtT (mV Φ) (mT Φ) := by
  suffices h : ((threeSATToRestrictedThreePartition Φ).sum : ℤ) =
      ((4 * mT Φ * tgtT (mV Φ) (mT Φ) : ℕ) : ℤ) from Nat.cast_injective h
  rw [show threeSATToRestrictedThreePartition Φ = (List.range (mT Φ)).flatMap (lC Φ) ++
      (List.range (mV Φ)).flatMap (vC Φ) by rw [xs_eq]; simp [show Φ.clauses.length ≠ 0 by omega],
    List.sum_append, l_fm_sum, l_fm_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hsum_c (f : ℕ → ℤ) : ∑ u ∈ Finset.range (mV Φ), ((vI Φ u).length : ℤ) * f (vcF Φ u) =
      ∑ t ∈ Finset.range (mT Φ), (f 0 + f 1 + f 2) := by
    simpa [List.map_const', List.sum_replicate, nsmul_eq_mul] using sum_vI_tV Φ (fun c _ ↦ f c)
  have hL : ∑ t ∈ Finset.range (mT Φ), ((lC Φ t).sum : ℤ) = dPZ (mV Φ) (mT Φ) (38 * mT Φ)
      (12 * mT Φ * (mV Φ : ℤ) ^ 2) (12 * mT Φ * mV Φ) (18 * (mT Φ : ℤ) ^ 3)
      (18 * (mT Φ : ℤ) ^ 2) (12 * mT Φ) := by
    rw [Finset.sum_congr rfl fun t ht ↦ show ((lC Φ t).sum : ℤ) = dPZ (mV Φ) (mT Φ) 38
        (12 * (mV Φ : ℤ) ^ 2) (12 * mV Φ) (18 * (mT Φ : ℤ) ^ 2) (18 * mT Φ) 12 by
      have htm := Finset.mem_range.mp ht; simp only [lC, List.sum_cons, List.sum_nil, add_zero]
      push_cast; rw [lI_cast htm, lI_cast htm, lI_cast htm, lI_cast htm, lI_cast htm, lI_cast htm]
      simp only [← add_assoc, dPZ_add2, clsVal, tSqZ, tValZ]; norm_num; congr 1 <;> ring]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dPZ]; ring
  have hvc_s : ∀ u ∈ Finset.range (mV Φ), let c := vcF Φ u; let d : ℤ := (vI Φ u).length
      ((vC Φ u).sum : ℤ) = dPZ (mV Φ) (mT Φ) (d * (19 - (clsVal c : ℤ))) (d * (4 * (mV Φ : ℤ) ^ 2))
        (d * (4 * (mV Φ : ℤ))) (d * (6 * (mT Φ : ℤ) ^ 2) - ((vI Φ u).map (tSqZ c)).sum)
        (d * (6 * (mT Φ : ℤ)) - ((vI Φ u).map (tValZ c)).sum)
        (d * (if c = 0 then (2 : ℤ) else 5) + (if c = 0 then 2 else -1)) := fun u hu ↦ by
    have hu' := Finset.mem_range.mp hu; have ⟨_, _, hbd⟩ := vI_props hu'
    have hc3 : vcF Φ u < 3 := vc_lt3 Φ.numVars Φ.clauses.length u
    have hcp : (clsVal (if vcF Φ u = 0 then 1 else 0) : ℤ) +
        clsVal (if vcF Φ u = 2 then 1 else 2) = 19 - clsVal (vcF Φ u) := by
      rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with h | h | h <;>
        simp [h, clsVal]
    dsimp only [vC, vI]; rcases hinfo : (vEI Φ u).1 with _ | _
    · have hm0 := hbd (vEI Φ u).2.1 (by simp [vI, hinfo])
      have hm1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hinfo])
      simp only [Bool.false_eq_true, ↓reduceIte, List.sum_cons, List.sum_nil, add_zero,
        List.length_cons, List.length_nil, List.map_cons, List.map_nil]
      push_cast; rw [p0_cast, p0_cast, qI_cast hu' hm0, qI_cast hu' hm1]
      simp only [← add_assoc, dPZ_add2]; congr 1
      exacts [by rw [← hcp]; ring, by ring, by ring, by ring, by ring,
        by by_cases hc0 : vcF Φ u = 0 <;> simp [hc0]]
    · have hm0 := hbd (vEI Φ u).2.1 (by simp [vI, hinfo])
      have hm1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hinfo])
      have hm2 := hbd (vEI Φ u).2.2.2 (by simp [vI, hinfo])
      simp only [↓reduceIte, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
        List.length_nil, List.map_cons, List.map_nil]
      push_cast; rw [p0_cast, p0_cast, pD_cast hm0 hm1, qI_cast hu' hm2, qI_cast hu' hm0,
        qI_cast hu' hm0]
      simp only [← add_assoc, dPZ_add2]; congr 1
      exacts [by rw [← hcp]; ring, by ring, by ring, by ring, by ring,
        by by_cases hc0 : vcF Φ u = 0 <;> simp [hc0]]
  have hdeg : ∑ u ∈ Finset.range (mV Φ), ((vI Φ u).length : ℤ) = 3 * mT Φ := by
    exact_mod_cast sum_vI_len Φ
  have hV : ∑ u ∈ Finset.range (mV Φ), ((vC Φ u).sum : ℤ) = dPZ (mV Φ) (mT Φ) (38 * mT Φ)
      (12 * mT Φ * (mV Φ : ℤ) ^ 2) (12 * mT Φ * mV Φ) (18 * (mT Φ : ℤ) ^ 3)
      (18 * (mT Φ : ℤ) ^ 2) (12 * mT Φ) := by
    rw [Finset.sum_congr rfl hvc_s, dPZ_sum,
      show ∑ u ∈ Finset.range (mV Φ), ((vI Φ u).length : ℤ) * (19 - (clsVal (vcF Φ u) : ℤ)) =
        38 * mT Φ by rw [hsum_c (fun c ↦ 19 - (clsVal c : ℤ))]; simp [clsVal]; ring,
      show ∑ u ∈ Finset.range (mV Φ), ((vI Φ u).length : ℤ) * (4 * (mV Φ : ℤ) ^ 2) =
        12 * mT Φ * (mV Φ : ℤ) ^ 2 by rw [← Finset.sum_mul, hdeg]; ring,
      show ∑ u ∈ Finset.range (mV Φ), ((vI Φ u).length : ℤ) * (4 * (mV Φ : ℤ)) =
        12 * mT Φ * mV Φ by rw [← Finset.sum_mul, hdeg]; ring,
      show ∑ u ∈ Finset.range (mV Φ), (((vI Φ u).length : ℤ) * (6 * (mT Φ : ℤ) ^ 2) -
        ((vI Φ u).map (tSqZ (vcF Φ u))).sum) = 18 * (mT Φ : ℤ) ^ 3 by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, sum_vI_tV Φ tSqZ,
          Finset.sum_eq_zero fun t _ ↦ by simp [tSqZ]; ring]; ring,
      show ∑ u ∈ Finset.range (mV Φ), (((vI Φ u).length : ℤ) * (6 * (mT Φ : ℤ)) -
        ((vI Φ u).map (tValZ (vcF Φ u))).sum) = 18 * (mT Φ : ℤ) ^ 2 by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hdeg, sum_vI_tV Φ tValZ,
          Finset.sum_eq_zero fun t _ ↦ by simp [tValZ]; ring]; ring,
      show ∑ u ∈ Finset.range (mV Φ), (((vI Φ u).length : ℤ) *
        (if vcF Φ u = 0 then (2 : ℤ) else 5) + (if vcF Φ u = 0 then (2 : ℤ) else -1)) =
        12 * mT Φ by
        rw [Finset.sum_add_distrib, vc_balZ, hsum_c (fun c ↦ if c = 0 then (2 : ℤ) else 5)]
        simp; ring]
  rw [hL, hV]; dsimp [tgtT]; rw [cast_dP, dPZ_add2]; push_cast; dsimp [dPZ]; ring
private lemma targetSum_xs {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) :
    RestrictedThreePartition.targetSum (threeSATToRestrictedThreePartition Φ) =
      tgtT (mV Φ) (mT Φ) := by
  rw [RestrictedThreePartition.targetSum_def, xs_sum hpos, xs_len hpos,
    show 12 * mT Φ / 3 = 4 * mT Φ by omega]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hpos))
private lemma lI_bd {V m c t : ℕ} (ht : t < m) (b : Bool) : dB V m (2 * V ^ 2) (2 * V)
    (if c < 2 then 3 * m ^ 2 + (t + 1) ^ 2 else 3 * m ^ 2 - 2 * (t + 1) ^ 2)
    (if c < 2 then 3 * m + (t + 1) else 3 * m - 2 * (t + 1))
    (if b then 2 else if c = 0 then 4 else 1) :=
  have := Nat.pow_le_pow_left (by omega : t + 1 ≤ m) 2
  dB_le (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
private lemma p0I_bd {V m u dt : ℕ} (hu : u < V) (hdt : dt ≤ 5) :
    dB V m (2 * V ^ 2 + (u + 1) ^ 2) (2 * V + (u + 1)) (3 * m ^ 2) (3 * m) dt :=
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  dB_le (by omega) (by omega) (by omega) (by omega) hdt
private lemma pDI_bd {V m c u e0 e1 dt : ℕ} (hu : u < V) (he0 : e0 < m) (he1 : e1 < m)
    (hdt : dt ≤ 5) : dB V m (2 * V ^ 2 + (u + 1) ^ 2) (2 * V + (u + 1))
    (if c < 2 then 3 * m ^ 2 + (e0 + 1) ^ 2 - (e1 + 1) ^ 2
      else 3 * m ^ 2 + 2 * (e1 + 1) ^ 2 - 2 * (e0 + 1) ^ 2)
    (if c < 2 then 3 * m + (e0 + 1) - (e1 + 1) else 3 * m + 2 * (e1 + 1) - 2 * (e0 + 1)) dt :=
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have := Nat.pow_le_pow_left (by omega : e0 + 1 ≤ m) 2
  have := Nat.pow_le_pow_left (by omega : e1 + 1 ≤ m) 2
  dB_le (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hdt
private lemma qI_bd {V m c u e dt : ℕ} (hu : u < V) (he : e < m) (hdt : dt ≤ 5) :
    dB V m (2 * V ^ 2 - (u + 1) ^ 2) (2 * V - (u + 1))
      (if c < 2 then 3 * m ^ 2 - (e + 1) ^ 2 else 3 * m ^ 2 + 2 * (e + 1) ^ 2)
      (if c < 2 then 3 * m - (e + 1) else 3 * m + 2 * (e + 1)) dt :=
  have := Nat.pow_le_pow_left (by omega : u + 1 ≤ V) 2
  have := Nat.pow_le_pow_left (by omega : e + 1 ≤ m) 2
  dB_le (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hdt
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
private lemma p0_ne_q {V m c₁ c₂ u₁ u₂ e d₁ d₂ : ℕ} (hu1 : u₁ < V) (hu2 : u₂ < V) (he : e < m)
    (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) : p0I V m c₁ u₁ d₁ ≠ qI V m c₂ u₂ e d₂ := fun h ↦ by
  have := ((dP_eq (p0I_bd hu1 h1) (qI_bd hu2 he h2)).mp h).2.2.1; omega
private lemma pD_ne_q {V m c₁ c₂ u₁ u₂ e0 e1 e d₁ d₂ : ℕ} (hu1 : u₁ < V) (hu2 : u₂ < V)
    (he0 : e0 < m) (he1 : e1 < m) (he : e < m) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) :
    pDI V m c₁ u₁ e0 e1 d₁ ≠ qI V m c₂ u₂ e d₂ := fun h ↦ by
  have := ((dP_eq (pDI_bd hu1 he0 he1 h1) (qI_bd hu2 he h2)).mp h).2.2.1; omega
private lemma pD_ne_p0 {V m c₁ c₂ u₁ u₂ e0 e1 d₁ d₂ : ℕ} (hu1 : u₁ < V) (hu2 : u₂ < V)
    (he0 : e0 < m) (he1 : e1 < m) (hne : e0 ≠ e1) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5) :
    pDI V m c₁ u₁ e0 e1 d₁ ≠ p0I V m c₂ u₂ d₂ := fun h ↦ by
  have := ((dP_eq (pDI_bd hu1 he0 he1 h1) (p0I_bd hu2 h2)).mp h).2.2.2.2.1
  split_ifs at this <;> omega
private lemma qI_u_eq {V m c₁ c₂ u₁ u₂ e₁ e₂ d₁ d₂ : ℕ} (hu1 : u₁ < V) (hu2 : u₂ < V)
    (he1 : e₁ < m) (he2 : e₂ < m) (h1 : d₁ ≤ 5) (h2 : d₂ ≤ 5)
    (h : qI V m c₁ u₁ e₁ d₁ = qI V m c₂ u₂ e₂ d₂) : u₁ = u₂ := by
  have := ((dP_eq (qI_bd hu1 he1 h1) (qI_bd hu2 he2 h2)).mp h).2.2.1; omega
private lemma lI_ne_vC {Φ : ThreeSATInstance} {u c t : ℕ} (hu : u < mV Φ) (ht : t < mT Φ)
    (b : Bool) {x : ℕ} (hx : x ∈ vC Φ u) : lI (mV Φ) (mT Φ) c t b ≠ x := by
  have ⟨_, _, hbd⟩ := vI_props hu; dsimp only [vC] at hx; rcases hinfo : (vEI Φ u).1 with _ | _
  · have h0 := hbd (vEI Φ u).2.1 (by simp [vI, hinfo])
    have h1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hinfo])
    simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> intro h
    · have := ((dP_eq (lI_bd ht b) (p0I_bd hu (by split_ifs <;> omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (p0I_bd hu (by omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (qI_bd hu h0 (by omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (qI_bd hu h1 (by omega))).mp h).2.2.1; omega
  · have h0 := hbd (vEI Φ u).2.1 (by simp [vI, hinfo])
    have h1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hinfo])
    have h2 := hbd (vEI Φ u).2.2.2 (by simp [vI, hinfo])
    simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h
    · have := ((dP_eq (lI_bd ht b) (p0I_bd hu (by split_ifs <;> omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (p0I_bd hu (by split_ifs <;> omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (pDI_bd hu h0 h1 (by split_ifs <;> omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (qI_bd hu h2 (by split_ifs <;> omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (qI_bd hu h0 (by split_ifs <;> omega))).mp h).2.2.1; omega
    · have := ((dP_eq (lI_bd ht b) (qI_bd hu h0 (by split_ifs <;> omega))).mp h).2.2.1; omega
private lemma dP_mod20 (V m d5 d4 d3 d2 d1 d0 : ℕ) (h : d0 < 20) :
    dP V m d5 d4 d3 d2 d1 d0 % 20 = d0 := by
  have hf : dP V m d5 d4 d3 d2 d1 d0 = d0 + 20 * (d1 + (15 * m + 5) * (d2 + (15 * m ^ 2 + 5) *
      (d3 + (10 * V + 5) * (d4 + (10 * V ^ 2 + 5) * d5)))) := by dsimp [dP]; ring
  rw [hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

/-! ### Section 1: Soundness -/

private inductive Item (Φ : ThreeSATInstance) : Type
  | l (c t : ℕ) (b : Bool) (hc : c < 3) (ht : t < mT Φ)
  | p0 (u dt : ℕ) (hu : u < mV Φ) (hdt : dt ≤ 5) (hmem : p0u Φ u dt ∈ vC Φ u)
  | pD (u dt : ℕ) (hu : u < mV Φ) (hd3 : (vEI Φ u).1 = true) (hdt : dt ≤ 5)
      (hmem : pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 dt ∈ vC Φ u)
  | q (u e dt : ℕ) (hu : u < mV Φ) (he_inc : e ∈ vI Φ u) (he : e < mT Φ) (hdt : dt ≤ 5)
      (hmem : qIu Φ u e dt ∈ vC Φ u)
private def Item.val {Φ : ThreeSATInstance} : Item Φ → ℕ
  | .l c t b _ _ => lI (mV Φ) (mT Φ) c t b | .p0 u dt _ _ _ => p0u Φ u dt
  | .pD u dt _ _ _ _ => pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 dt
  | .q u e dt _ _ _ _ _ => qIu Φ u e dt
private def Item.d5 {Φ : ThreeSATInstance} : Item Φ → ℕ
  | .l c _ _ _ _ => clsVal c
  | .p0 u _ _ _ _ | .pD u _ _ _ _ _ => clsVal (if vcF Φ u = 0 then 1 else 0)
  | .q u _ _ _ _ _ _ _ => clsVal (if vcF Φ u = 2 then 1 else 2)
private def Item.d0 {Φ : ThreeSATInstance} : Item Φ → ℕ
  | .l c _ b _ _ => if b then 2 else if c = 0 then 4 else 1
  | .p0 _ dt _ _ _ | .pD _ dt _ _ _ _ | .q _ _ dt _ _ _ _ _ => dt
private def Item.d3Z {Φ : ThreeSATInstance} : Item Φ → ℤ
  | .l .. => 0 | .p0 u .. | .pD u .. => (u : ℤ) + 1 | .q u .. => -((u : ℤ) + 1)
private def Item.d4Z {Φ : ThreeSATInstance} : Item Φ → ℤ
  | .l .. => 0 | .p0 u .. | .pD u .. => ((u : ℤ) + 1) ^ 2 | .q u .. => -(((u : ℤ) + 1) ^ 2)
private def Item.linZ {Φ : ThreeSATInstance} : Item Φ → ℤ
  | .l c t .. => tValZ c t | .p0 .. => 0
  | .pD u .. => tValZ (vcF Φ u) (vEI Φ u).2.1 - tValZ (vcF Φ u) (vEI Φ u).2.2.1
  | .q u e .. => -(tValZ (vcF Φ u) e)
private def Item.sqZ {Φ : ThreeSATInstance} : Item Φ → ℤ
  | .l c t .. => tSqZ c t | .p0 .. => 0
  | .pD u .. => tSqZ (vcF Φ u) (vEI Φ u).2.1 - tSqZ (vcF Φ u) (vEI Φ u).2.2.1
  | .q u e .. => -(tSqZ (vcF Φ u) e)
private lemma Item.val_mod20 {Φ : ThreeSATInstance} (it : Item Φ) : it.val % 20 = it.d0 := by
  cases it with
  | l => exact dP_mod20 _ _ _ _ _ _ _ _ (by split_ifs <;> omega)
  | p0 _ _ _ hdt | pD _ _ _ _ hdt | q _ _ _ _ _ _ hdt => exact dP_mod20 _ _ _ _ _ _ _ _ (by omega)
private lemma Item.cast_bd {Φ : ThreeSATInstance} (it : Item Φ) :
    (it.val : ℤ) = dPZ (mV Φ) (mT Φ) it.d5 (2 * (mV Φ : ℤ) ^ 2 + it.d4Z) (2 * mV Φ + it.d3Z)
      (3 * (mT Φ : ℤ) ^ 2 + it.sqZ) (3 * mT Φ + it.linZ) it.d0 ∧
    0 ≤ 2 * (mV Φ : ℤ) ^ 2 + it.d4Z ∧ 2 * (mV Φ : ℤ) ^ 2 + it.d4Z ≤ 3 * (mV Φ : ℤ) ^ 2 ∧
    0 ≤ 2 * (mV Φ : ℤ) + it.d3Z ∧ 2 * (mV Φ : ℤ) + it.d3Z ≤ 3 * mV Φ ∧
    0 ≤ 3 * (mT Φ : ℤ) ^ 2 + it.sqZ ∧ 3 * (mT Φ : ℤ) ^ 2 + it.sqZ ≤ 5 * (mT Φ : ℤ) ^ 2 ∧
    0 ≤ 3 * (mT Φ : ℤ) + it.linZ ∧ 3 * (mT Φ : ℤ) + it.linZ ≤ 5 * mT Φ ∧ it.d0 ≤ 5 := by
  cases it with
  | l c t b hc ht =>
    have hs : ((t : ℤ) + 1) ^ 2 ≤ (mT Φ : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left ht 2
    refine ⟨by simpa [Item.val, Item.d5, Item.d4Z, Item.d3Z, Item.sqZ, Item.linZ, Item.d0] using
        lI_cast (V := mV Φ) (c := c) ht b, by dsimp [Item.d4Z]; positivity,
      by dsimp [Item.d4Z]; nlinarith, by dsimp [Item.d3Z]; omega, by dsimp [Item.d3Z]; omega,
      ?_, ?_, ?_, ?_, by dsimp [Item.d0]; split_ifs <;> omega⟩ <;>
      dsimp [Item.sqZ, Item.linZ, tSqZ, tValZ] <;> split_ifs <;> nlinarith
  | p0 u dt hu hdt _ =>
    have hs : ((u : ℤ) + 1) ^ 2 ≤ (mV Φ : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hu 2
    exact ⟨by simpa [Item.val, Item.d5, Item.d4Z, Item.d3Z, Item.sqZ, Item.linZ, Item.d0] using
        p0_cast (mV Φ) (mT Φ) (vcF Φ u) u dt, by dsimp [Item.d4Z]; positivity,
      by dsimp [Item.d4Z]; linarith, by dsimp [Item.d3Z]; omega, by dsimp [Item.d3Z]; omega,
      by dsimp [Item.sqZ]; positivity, by dsimp [Item.sqZ]; nlinarith,
      by dsimp [Item.linZ]; omega, by dsimp [Item.linZ]; omega, hdt⟩
  | pD u dt hu hd3 hdt _ =>
    have ⟨_, _, hbd⟩ := vI_props hu
    have he0 := hbd (vEI Φ u).2.1 (by simp [vI, hd3])
    have he1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hd3])
    have hsu : ((u : ℤ) + 1) ^ 2 ≤ (mV Φ : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hu 2
    have hs0 : (((vEI Φ u).2.1 : ℤ) + 1) ^ 2 ≤ (mT Φ : ℤ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left he0 2
    have hs1 : (((vEI Φ u).2.2.1 : ℤ) + 1) ^ 2 ≤ (mT Φ : ℤ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left he1 2
    refine ⟨by dsimp [Item.val, Item.d5, Item.d4Z, Item.d3Z, Item.sqZ, Item.linZ, Item.d0]
               rw [pD_cast he0 he1]; congr 1 <;> ring,
      by dsimp [Item.d4Z]; positivity, by dsimp [Item.d4Z]; linarith, by dsimp [Item.d3Z]; omega,
      by dsimp [Item.d3Z]; omega, ?_, ?_, ?_, ?_, hdt⟩ <;>
      dsimp [Item.sqZ, Item.linZ, tSqZ, tValZ] <;> split_ifs <;> nlinarith
  | q u e dt hu _ he hdt _ =>
    have hsu : ((u : ℤ) + 1) ^ 2 ≤ (mV Φ : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hu 2
    have hse : ((e : ℤ) + 1) ^ 2 ≤ (mT Φ : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left he 2
    refine ⟨by dsimp [Item.val, Item.d5, Item.d4Z, Item.d3Z, Item.sqZ, Item.linZ, Item.d0]
               rw [qI_cast hu he]; simp only [sub_eq_add_neg],
      by dsimp [Item.d4Z]; nlinarith, by dsimp [Item.d4Z]; nlinarith,
      by dsimp [Item.d3Z]; omega, by dsimp [Item.d3Z]; omega, ?_, ?_, ?_, ?_, hdt⟩ <;>
      dsimp [Item.sqZ, Item.linZ, tSqZ, tValZ] <;> split_ifs <;> nlinarith
private lemma mem_xs_item {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length) {a : ℕ}
    (ha : a ∈ threeSATToRestrictedThreePartition Φ) : ∃ it : Item Φ, it.val = a := by
  rw [xs_eq] at ha; simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.mem_append,
    List.mem_flatMap, List.mem_range] at ha
  rcases ha with ⟨t, ht, haL⟩ | ⟨u, hu, haV⟩
  · simp only [lC, List.mem_cons, List.not_mem_nil, or_false] at haL
    rcases haL with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨.l _ t _ (by omega) ht, rfl⟩
  · have ⟨_, _, hbd⟩ := vI_props hu; have haV' := haV; dsimp only [vC] at haV'
    rcases hinfo : (vEI Φ u).1 with _ | _
    · simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at haV'
      rcases haV' with rfl | rfl | rfl | rfl
      · exact ⟨.p0 u _ hu (by split_ifs <;> omega) haV, rfl⟩
      · exact ⟨.p0 u 2 hu (by omega) haV, rfl⟩
      · exact ⟨.q u _ 2 hu (by simp [vI, hinfo]) (hbd _ (by simp [vI, hinfo])) (by omega) haV, rfl⟩
      · exact ⟨.q u _ 2 hu (by simp [vI, hinfo]) (hbd _ (by simp [vI, hinfo])) (by omega) haV, rfl⟩
    · simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at haV'
      rcases haV' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨.p0 u _ hu (by split_ifs <;> omega) haV, rfl⟩
      · exact ⟨.p0 u _ hu (by split_ifs <;> omega) haV, rfl⟩
      · exact ⟨.pD u _ hu hinfo (by split_ifs <;> omega) haV, rfl⟩
      · exact ⟨.q u _ _ hu (by simp [vI, hinfo]) (hbd _ (by simp [vI, hinfo]))
          (by split_ifs <;> omega) haV, rfl⟩
      · exact ⟨.q u _ _ hu (by simp [vI, hinfo]) (hbd _ (by simp [vI, hinfo]))
          (by split_ifs <;> omega) haV, rfl⟩
      · exact ⟨.q u _ _ hu (by simp [vI, hinfo]) (hbd _ (by simp [vI, hinfo]))
          (by split_ifs <;> omega) haV, rfl⟩
private lemma item_pyth {Φ : ThreeSATInstance} (it : Item Φ) :
    (it.d3Z = 0 ∧ it.d4Z = 0) ∨ (0 < it.d3Z ∧ it.d4Z = it.d3Z ^ 2) ∨
      (it.d3Z < 0 ∧ it.d4Z = -(it.d3Z ^ 2)) := by
  cases it with
  | l => exact Or.inl ⟨rfl, rfl⟩
  | p0 | pD => exact Or.inr (Or.inl ⟨by dsimp [Item.d3Z]; omega, rfl⟩)
  | q => exact Or.inr (Or.inr ⟨by dsimp [Item.d3Z]; omega, by dsimp [Item.d3Z, Item.d4Z]; ring⟩)
private lemma bucket_digits {Φ : ThreeSATInstance} (it₁ it₂ it₃ : Item Φ)
    (hsum : it₁.val + it₂.val + it₃.val = tgtT (mV Φ) (mT Φ)) :
    it₁.d5 + it₂.d5 + it₃.d5 = 19 ∧ it₁.d3Z + it₂.d3Z + it₃.d3Z = 0 ∧
    it₁.d4Z + it₂.d4Z + it₃.d4Z = 0 ∧ it₁.linZ + it₂.linZ + it₃.linZ = 0 ∧
    it₁.sqZ + it₂.sqZ + it₃.sqZ = 0 ∧ it₁.d0 + it₂.d0 + it₃.d0 = 6 := by
  obtain ⟨e1, a4l, a4u, a3l, a3u, a2l, a2u, a1l, a1u, a0⟩ := it₁.cast_bd
  obtain ⟨e2, b4l, b4u, b3l, b3u, b2l, b2u, b1l, b1u, b0⟩ := it₂.cast_bd
  obtain ⟨e3, c4l, c4u, c3l, c3u, c2l, c2u, c1l, c1u, c0⟩ := it₃.cast_bd
  have hz : (it₁.val : ℤ) + it₂.val + it₃.val = (tgtT (mV Φ) (mT Φ) : ℤ) := by exact_mod_cast hsum
  rw [e1, e2, e3, dPZ_add2, dPZ_add2, tgtT, cast_dP] at hz; push_cast at hz
  have ⟨h5, h4, h3, h2, h1, h0⟩ := dPZ_eq ⟨by positivity, by omega, by linarith, by linarith,
    by positivity, by nlinarith, by linarith, by linarith, by positivity, by omega, by linarith,
    by linarith, by positivity, by nlinarith, by linarith, by linarith, by positivity, by omega,
    by positivity, by omega, by omega, by omega⟩ hz
  exact ⟨by exact_mod_cast h5, by linarith, by linarith, by linarith, by linarith,
    by exact_mod_cast h0⟩
private lemma set_rot (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, c, a} := by ext x; simp; tauto
private lemma set_sw12 (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {b, a, c} := by ext x; simp; tauto
private lemma set_sw23 (a b c : ℕ) : ({a, b, c} : Finset ℕ) = {a, c, b} := by ext x; simp; tauto
private lemma decode_L {Φ : ThreeSATInstance} (it₁ it₂ it₃ : Item Φ)
    (hz1 : it₁.d3Z = 0) (hz2 : it₂.d3Z = 0) (hz3 : it₃.d3Z = 0)
    (hs5 : it₁.d5 + it₂.d5 + it₃.d5 = 19) (hs1 : it₁.linZ + it₂.linZ + it₃.linZ = 0)
    (hs2 : it₁.sqZ + it₂.sqZ + it₃.sqZ = 0) (hs0 : it₁.d0 + it₂.d0 + it₃.d0 = 6) :
    ∃ t < mT Φ, ∃ b : Bool, ({it₁.val, it₂.val, it₃.val} : Finset ℕ) =
      {lI (mV Φ) (mT Φ) 0 t b, lI (mV Φ) (mT Φ) 1 t b, lI (mV Φ) (mT Φ) 2 t b} := by
  have isL {it : Item Φ} (hz : it.d3Z = 0) : ∃ c t b hc ht, it = .l c t b hc ht := by
    cases it with
    | l c t b hc ht => exact ⟨c, t, b, hc, ht, rfl⟩
    | _ => dsimp [Item.d3Z] at hz; omega
  obtain ⟨c₁, t₁, b₁, hc1, ht1, rfl⟩ := isL hz1; obtain ⟨c₂, t₂, b₂, hc2, ht2, rfl⟩ := isL hz2
  obtain ⟨c₃, t₃, b₃, hc3, ht3, rfl⟩ := isL hz3
  have l3 {a b c : ℕ} {ba bb bc : Bool} (h1 : tValZ 0 a + tValZ 1 b + tValZ 2 c = 0)
      (h2 : tSqZ 0 a + tSqZ 1 b + tSqZ 2 c = 0)
      (h0 : (if ba then 2 else 4) + (if bb then 2 else 1) + (if bc then 2 else 1) = 6) :
      a = b ∧ b = c ∧ ba = bb ∧ bb = bc := by
    simp only [tValZ, tSqZ, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
      show ¬(2 : ℕ) < 2 by decide, ↓reduceIte] at h1 h2
    have hcs := cs_3L (a := (a : ℤ) + 1) (b := (b : ℤ) + 1) (c := (c : ℤ) + 1)
      (by linarith) (by linarith)
    refine ⟨by omega, by omega, ?_⟩; cases ba <;> cases bb <;> cases bc <;> simp at h0 ⊢
  dsimp only [Item.d5, Item.linZ, Item.sqZ, Item.d0, clsVal] at hs5 hs1 hs2 hs0
  rcases (by omega : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c₃ = 0 ∨ c₃ = 1 ∨ c₃ = 2) with rfl | rfl | rfl <;> norm_num at hs5
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l3 (ba := b₁) (bb := b₂) (bc := b₃) hs1 hs2
      (by dsimp at hs0; omega); exact ⟨_, ht1, _, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l3 (ba := b₁) (bb := b₃) (bc := b₂) (by linarith) (by linarith)
      (by dsimp at hs0; omega); exact ⟨_, ht1, _, set_sw23 ..⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l3 (ba := b₂) (bb := b₁) (bc := b₃) (by linarith) (by linarith)
      (by dsimp at hs0; omega); exact ⟨_, ht1, _, set_sw12 ..⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l3 (ba := b₃) (bb := b₁) (bc := b₂) (by linarith) (by linarith)
      (by dsimp at hs0; omega); exact ⟨_, ht1, _, (set_rot ..).symm⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l3 (ba := b₂) (bb := b₃) (bc := b₁) (by linarith) (by linarith)
      (by dsimp at hs0; omega); exact ⟨_, ht1, _, set_rot ..⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := l3 (ba := b₃) (bb := b₂) (bc := b₁) (by linarith) (by linarith)
      (by dsimp at hs0; omega)
    have hrev : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ) = {c, b, a} := fun a b c ↦ by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨t₃, ht3, b₃, hrev ..⟩
private abbrev IsPQL (Φ : ThreeSATInstance) (B : Finset ℕ) : Prop :=
  ∃ (u : ℕ) (_ : u < mV Φ) (t : ℕ) (_ : t ∈ vI Φ u) (b : Bool) (xp xq : ℕ),
    xp ∈ vC Φ u ∧ xq ∈ vC Φ u ∧
    ((∃ dt ≤ 5, xq = qIu Φ u t dt ∧ ∃ dtp ≤ 5, xp = p0u Φ u dtp) ∨
      ((vEI Φ u).1 = true ∧ t = (vEI Φ u).2.2.1 ∧
        (∃ dtq ≤ 5, xq = qIu Φ u (vEI Φ u).2.1 dtq) ∧
        (∃ dtp ≤ 5, xp = pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 dtp))) ∧
    xp % 20 + xq % 20 + (lIu Φ u t b) % 20 = 6 ∧ B = {xp, xq, lIu Φ u t b}
private lemma decode_pql {Φ : ThreeSATInstance} (itL itP itQ : Item Φ)
    (hzL : itL.d3Z = 0) (hpP : 0 < itP.d3Z) (hnQ : itQ.d3Z < 0)
    (hs5 : itL.d5 + itP.d5 + itQ.d5 = 19) (hs3 : itL.d3Z + itP.d3Z + itQ.d3Z = 0)
    (hs1 : itL.linZ + itP.linZ + itQ.linZ = 0) (hs2 : itL.sqZ + itP.sqZ + itQ.sqZ = 0)
    (hs0 : itL.d0 + itP.d0 + itQ.d0 = 6) : IsPQL Φ {itL.val, itP.val, itQ.val} := by
  have isL : ∃ c t b hc ht, itL = .l c t b hc ht := by
    cases itL with
    | l c t b hc ht => exact ⟨c, t, b, hc, ht, rfl⟩
    | _ => dsimp [Item.d3Z] at hzL; omega
  have isQ : ∃ uq e dt huq he_inc he hdt hmem, itQ = .q uq e dt huq he_inc he hdt hmem := by
    cases itQ with
    | q u e dt hu hi he hdt hm => exact ⟨u, e, dt, hu, hi, he, hdt, hm, rfl⟩
    | _ => dsimp [Item.d3Z] at hnQ; omega
  obtain ⟨c, t, b, hc, ht, rfl⟩ := isL
  obtain ⟨uq, e, dtq, huq, he_inc, he, hdtq, hmemq, rfl⟩ := isQ
  have hmod : itP.val % 20 + (qIu Φ uq e dtq) % 20 + (lI (mV Φ) (mT Φ) c t b) % 20 = 6 := by
    have m1 := itP.val_mod20; have m2 := (Item.q uq e dtq huq he_inc he hdtq hmemq).val_mod20
    have m3 := (Item.l c t b hc ht).val_mod20; dsimp [Item.val] at m2 m3; omega
  have hce (u : ℕ) (h : clsVal c + clsVal (if vcF Φ u = 0 then 1 else 0) +
      clsVal (if vcF Φ u = 2 then 1 else 2) = 19) : c = vcF Φ u := by
    have : vcF Φ u < 3 := vc_lt3 Φ.numVars Φ.clauses.length u
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
      rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with hv | hv | hv <;>
      simp [clsVal, hv] at h ⊢
  cases itP with
  | l | q => dsimp [Item.d3Z] at hpP; omega
  | p0 up dtp hup hdtp hmemp =>
    obtain rfl : up = uq := by dsimp [Item.d3Z] at hs3; omega
    obtain rfl := hce up hs5; dsimp [Item.linZ, tValZ] at hs1
    obtain rfl : t = e := by split_ifs at hs1 <;> omega
    exact ⟨up, hup, t, he_inc, b, p0u Φ up dtp, qIu Φ up t dtq, hmemp, hmemq,
      Or.inl ⟨dtq, hdtq, rfl, dtp, hdtp, rfl⟩, hmod, set_rot ..⟩
  | pD up dtp hup hd3 hdtp hmemp =>
    obtain rfl : up = uq := by dsimp [Item.d3Z] at hs3; omega
    obtain rfl := hce up hs5
    have hnd := (vI_props hup).1; dsimp [vI] at hnd; simp only [hd3, ↓reduceIte] at hnd
    have hne : (vEI Φ up).2.1 ≠ (vEI Φ up).2.2.1 :=
      fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    dsimp [Item.linZ, Item.sqZ, tValZ, tSqZ] at hs1 hs2
    have hcs : ((t : ℤ) + 1 = ((vEI Φ up).2.2.1 : ℤ) + 1 ∧ ((vEI Φ up).2.1 : ℤ) + 1 = (e : ℤ) + 1)
        ∨ ((t : ℤ) + 1 = (e : ℤ) + 1 ∧ ((vEI Φ up).2.1 : ℤ) + 1 = ((vEI Φ up).2.2.1 : ℤ) + 1) := by
      split_ifs at hs1 hs2 <;> exact cs_pair (by linarith) (by linarith)
    rcases hcs with ⟨ht1, he0⟩ | ⟨_, he01⟩
    · obtain rfl : t = (vEI Φ up).2.2.1 := by omega
      obtain rfl : e = (vEI Φ up).2.1 := by omega
      exact ⟨up, hup, (vEI Φ up).2.2.1, by simp [vI, hd3], b,
        pDu Φ up (vEI Φ up).2.1 (vEI Φ up).2.2.1 dtp, qIu Φ up (vEI Φ up).2.1 dtq, hmemp, hmemq,
        Or.inr ⟨hd3, rfl, ⟨dtq, hdtq, rfl⟩, ⟨dtp, hdtp, rfl⟩⟩, hmod, set_rot ..⟩
    · omega
private lemma decode_bucket {Φ : ThreeSATInstance} (hpos : 0 < Φ.clauses.length)
    {B : Finset ℕ} (hsub : B ⊆ (threeSATToRestrictedThreePartition Φ).toFinset)
    (hcard : B.card = 3) (hsum : B.sum id = tgtT (mV Φ) (mT Φ)) :
    (∃ t < mT Φ, ∃ b : Bool,
      B = {lI (mV Φ) (mT Φ) 0 t b, lI (mV Φ) (mT Φ) 1 t b, lI (mV Φ) (mT Φ) 2 t b}) ∨
    IsPQL Φ B := by
  obtain ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨it₁, rfl⟩ := mem_xs_item hpos (a := a₁) (List.mem_toFinset.mp (hsub (by simp)))
  obtain ⟨it₂, rfl⟩ := mem_xs_item hpos (a := a₂) (List.mem_toFinset.mp (hsub (by simp)))
  obtain ⟨it₃, rfl⟩ := mem_xs_item hpos (a := a₃) (List.mem_toFinset.mp (hsub (by simp)))
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton] at hsum; dsimp only [id_eq] at hsum; rw [← add_assoc] at hsum
  obtain ⟨hs5, hs3, hs4, hs1, hs2, hs0⟩ := bucket_digits it₁ it₂ it₃ hsum
  have hpair (a b c : Item Φ)
      (heq : ({it₁.val, it₂.val, it₃.val} : Finset ℕ) = {a.val, b.val, c.val})
      (hz : a.d3Z = 0) (hnz : b.d3Z ≠ 0) (h5 : a.d5 + b.d5 + c.d5 = 19)
      (h3 : a.d3Z + b.d3Z + c.d3Z = 0) (h1 : a.linZ + b.linZ + c.linZ = 0)
      (h2 : a.sqZ + b.sqZ + c.sqZ = 0) (h0 : a.d0 + b.d0 + c.d0 = 6) :
      IsPQL Φ {it₁.val, it₂.val, it₃.val} := by
    rcases lt_trichotomy b.d3Z 0 with hb | hb | hb
    · obtain ⟨u, hu, t, ht, bl, xp, xq, hxp, hxq, hpr, hm, hB⟩ := decode_pql a c b hz (by omega) hb
        (by omega) (by linarith) (by linarith) (by linarith) (by omega)
      exact ⟨u, hu, t, ht, bl, xp, xq, hxp, hxq, hpr, hm, heq.trans ((set_sw23 ..).trans hB)⟩
    · exact absurd hb hnz
    · obtain ⟨u, hu, t, ht, bl, xp, xq, hxp, hxq, hpr, hm, hB⟩ :=
        decode_pql a b c hz hb (by omega) h5 h3 h1 h2 h0
      exact ⟨u, hu, t, ht, bl, xp, xq, hxp, hxq, hpr, hm, heq.trans hB⟩
  rcases pyth3 hs3 hs4 (item_pyth it₁) (item_pyth it₂) (item_pyth it₃) with
    ⟨z1, z2, z3⟩ | ⟨z1, _, nz2⟩ | ⟨z2, _, nz1⟩ | ⟨z3, _, nz1⟩
  · exact Or.inl (decode_L it₁ it₂ it₃ z1 z2 z3 hs5 hs1 hs2 hs0)
  · exact Or.inr (hpair it₁ it₂ it₃ rfl z1 nz2 hs5 hs3 hs1 hs2 hs0)
  · exact Or.inr (hpair it₂ it₁ it₃ (set_sw12 ..) z2 nz1 (by omega) (by linarith)
      (by linarith) (by linarith) (by omega))
  · exact Or.inr (hpair it₃ it₁ it₂ (set_rot ..).symm z3 nz1 (by omega) (by linarith)
      (by linarith) (by linarith) (by omega))
private lemma perm2 {x y a b : ℕ} (hxy : x ≠ y) (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) :
    x % 20 + y % 20 = a % 20 + b % 20 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact absurd rfl hxy | omega
private lemma perm3 {x y z a b c : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    x % 20 + y % 20 + z % 20 = a % 20 + b % 20 + c % 20 ∧ (x ≠ c → y = c ∨ z = c) := by
  have hsub : ({x, y, z} : Finset ℕ) ⊆ {a, b, c} := fun w hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl <;> assumption
  have hset : ({x, y, z} : Finset ℕ) = {a, b, c} := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton,
      Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton])
  refine ⟨?_, fun hxc ↦ ?_⟩
  · have hs := congrArg (fun s : Finset ℕ ↦ s.sum (· % 20)) hset
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton] at hs; omega
  · have hc : c ∈ ({x, y, z} : Finset ℕ) := by rw [hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc; tauto

/-- Soundness of `threeSATToRestrictedThreePartition`: if the reduced list belongs to
`restrictedThreePartitionLanguage`, then `Φ` is satisfiable. -/
theorem threeSATToRestrictedThreePartition_sound (Φ : ThreeSATInstance)
    (h : threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage) :
    Φ ∈ threeSATLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | hpos
  · exact ⟨fun _ ↦ false, fun c hc ↦ absurd (List.length_pos_of_mem hc) (by omega)⟩
  rw [mem_restrictedThreePartitionLanguage_iff] at h
  obtain ⟨hwf, S, hdisj, hS_prop, hcov⟩ := h
  have hdec := fun j ↦ decode_bucket hpos
    (fun x hx ↦ List.mem_toFinset.mpr ((hcov x).mpr ⟨j, hx⟩))
    (hS_prop j).1 ((hS_prop j).2.trans (targetSum_xs hpos))
  have hdisj_ne : ∀ {j₁ j₂ x}, x ∈ S j₁ → x ∈ S j₂ → j₁ = j₂ := fun hx1 hx2 ↦
    by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) hx1 hx2
  have hnd_vC : ∀ u < mV Φ, (vC Φ u).Nodup := fun u hu ↦ by
    have hnd := hwf.2.2.1; rw [xs_eq] at hnd
    simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.nodup_append,
      List.nodup_flatMap] at hnd; exact hnd.2.1.1 u (List.mem_range.mpr hu)
  have hq_bkt : ∀ u (hu : u < mV Φ) e (he : e < mT Φ) dt (hdt : dt ≤ 5),
      qIu Φ u e dt ∈ vC Φ u → ∃ j t b xp, t ∈ vI Φ u ∧ xp ∈ vC Φ u ∧
        ((t = e ∧ ∃ dtp ≤ 5, xp = p0u Φ u dtp) ∨
          ((vEI Φ u).1 = true ∧ t = (vEI Φ u).2.2.1 ∧ e = (vEI Φ u).2.1 ∧
            ∃ dtp ≤ 5, xp = pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 dtp)) ∧
        xp % 20 + dt + (lIu Φ u t b) % 20 = 6 ∧ S j = {xp, qIu Φ u e dt, lIu Φ u t b} := by
    intro u hu e he dt hdt hmem
    obtain ⟨j, hj⟩ := (hcov _).mp (by
      rw [xs_eq]; simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.mem_append,
        List.mem_flatMap, List.mem_range]; exact Or.inr ⟨u, hu, hmem⟩)
    rcases hdec j with ⟨t, ht, b, hSj⟩ | ⟨u', hu', t, ht_inc, b, xp, xq, hxp, _, hpr, hm, hSj⟩
    · rw [hSj] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h | h | h <;> exact absurd h.symm (lI_ne_vC hu ht b hmem)
    · have ht_lt := (vI_props hu').2.2 t ht_inc
      rw [hSj] at hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      have hne_l : qIu Φ u e dt ≠ lIu Φ u' t b := (lI_ne_vC hu ht_lt b hmem).symm
      have hne_p : qIu Φ u e dt ≠ xp := by
        rcases hpr with ⟨_, _, _, dtp, hdtp, rfl⟩ | ⟨hd3, _, _, dtp, hdtp, rfl⟩
        · exact (p0_ne_q hu' hu he hdtp hdt).symm
        · exact (pD_ne_q hu' hu ((vI_props hu').2.2 _ (by simp [vI, hd3]))
            ((vI_props hu').2.2 _ (by simp [vI, hd3])) he hdtp hdt).symm
      have hq_eq : qIu Φ u e dt = xq := by rcases hj with h | h | h <;> tauto
      have hdt_m : qIu Φ u e dt % 20 = dt := dP_mod20 _ _ _ _ _ _ _ _ (by omega)
      rcases hpr with ⟨dtq, hdtq, rfl, dtp, hdtp, rfl⟩ |
          ⟨hd3, ht_e1, ⟨dtq, hdtq, rfl⟩, ⟨dtp, hdtp, rfl⟩⟩
      · obtain rfl := qI_u_eq hu hu' he ht_lt hdt hdtq hq_eq
        have hte : t = e := by
          have := ((dP_eq (qI_bd hu he hdt) (qI_bd hu ht_lt hdtq)).mp hq_eq).2.2.2.2.1
          split_ifs at this <;> omega
        rw [← hq_eq] at hm hSj; rw [hdt_m] at hm
        exact ⟨j, t, b, p0u Φ u dtp, ht_inc, hxp, Or.inl ⟨hte, dtp, hdtp, rfl⟩, hm, hSj⟩
      · have he0_lt := (vI_props hu').2.2 (vEI Φ u').2.1 (by simp [vI, hd3])
        obtain rfl := qI_u_eq hu hu' he he0_lt hdt hdtq hq_eq
        have he_e0 : e = (vEI Φ u).2.1 := by
          have := ((dP_eq (qI_bd hu he hdt) (qI_bd hu he0_lt hdtq)).mp hq_eq).2.2.2.2.1
          split_ifs at this <;> omega
        rw [← hq_eq] at hm hSj; rw [hdt_m] at hm
        exact ⟨j, t, b, pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 dtp, ht_inc, hxp,
          Or.inr ⟨hd3, ht_e1, he_e0, dtp, hdtp, rfl⟩, hm, hSj⟩
  have hvert_spec : ∀ u (hu : u < mV Φ), ∃ bu : ℕ → Bool, ((vI Φ u).filter bu).length = 1 ∧
      (∀ t ∈ vI Φ u, ∃ j xp xq, xp ∈ vC Φ u ∧ S j = {xp, xq, lIu Φ u t (bu t)}) ∧
      (∀ j t b xp xq, t < mT Φ → xq ∈ vC Φ u → (∃ e < mT Φ, ∃ dt ≤ 5, xq = qIu Φ u e dt) →
        S j = {xp, xq, lIu Φ u t b} → b = bu t) := by
    intro u hu; have ⟨hnd_u, _, hbd_u⟩ := vI_props hu; have hndv := hnd_vC u hu
    have hl_mod (t : ℕ) (b : Bool) : lIu Φ u t b % 20 =
        if b then 2 else if vcF Φ u = 0 then 4 else 1 :=
      dP_mod20 _ _ _ _ _ _ _ _ (by split_ifs <;> omega)
    have hq_ne_j : ∀ {j₁ j₂ xp₁ xp₂ q₁ q₂ t₁ t₂ b₁ b₂}, q₁ ≠ q₂ → q₁ ∈ vC Φ u →
        (∃ e < mT Φ, ∃ dt ≤ 5, q₁ = qIu Φ u e dt) →
        (∃ dtp ≤ 5, xp₂ = p0u Φ u dtp ∨
          ((vEI Φ u).1 = true ∧ xp₂ = pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 dtp)) →
        t₂ < mT Φ → S j₁ = {xp₁, q₁, lIu Φ u t₁ b₁} → S j₂ = {xp₂, q₂, lIu Φ u t₂ b₂} →
        j₁ ≠ j₂ := by
      rintro j₁ j₂ xp₁ xp₂ q₁ q₂ t₁ t₂ b₁ b₂ hne hq1 ⟨e, he, dt, hdt, rfl⟩
        ⟨dtp, hdtp, rfl | ⟨hd3, rfl⟩⟩ ht2 hS1 hS2 rfl
      · have hm : qIu Φ u e dt ∈ S j₁ := by rw [hS1]; simp
        rw [hS2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact p0_ne_q hu hu he hdtp hdt h.symm
        · exact hne h
        · exact lI_ne_vC hu ht2 b₂ hq1 h.symm
      · have hm : qIu Φ u e dt ∈ S j₁ := by rw [hS1]; simp
        rw [hS2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact pD_ne_q hu hu (hbd_u _ (by simp [vI, hd3])) (hbd_u _ (by simp [vI, hd3]))
            he hdtp hdt h.symm
        · exact hne h
        · exact lI_ne_vC hu ht2 b₂ hq1 h.symm
    have hEq_b : ∀ {j xp₁ q₁ t₁ b₁ xp₂ q₂ t₂ b₂}, q₁ ∈ vC Φ u → t₁ < mT Φ → t₂ < mT Φ →
        xp₁ ∈ vC Φ u → S j = {xp₁, q₁, lIu Φ u t₁ b₁} → S j = {xp₂, q₂, lIu Φ u t₂ b₂} →
        t₁ = t₂ ∧ b₁ = b₂ := by
      intro j xp₁ q₁ t₁ b₁ xp₂ q₂ t₂ b₂ hq1 ht1 ht2 hxp1 hS1 hS2
      have hm : lIu Φ u t₂ b₂ ∈ ({xp₁, q₁, lIu Φ u t₁ b₁} : Finset ℕ) := by rw [← hS1, hS2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact absurd h (lI_ne_vC hu ht2 b₂ hxp1)
      · exact absurd h (lI_ne_vC hu ht2 b₂ hq1)
      · have := (lI_eq (vc_lt3 ..) (vc_lt3 ..) ht2 ht1).mp h; exact ⟨this.2.1.symm, this.2.2.symm⟩
    rcases hinfo : (vEI Φ u).1 with _ | _
    · set e0 := (vEI Φ u).2.1; set e1 := (vEI Φ u).2.2.1
      have he0 := hbd_u e0 (by simp [vI, hinfo, e0]); have he1 := hbd_u e1 (by simp [vI, hinfo, e1])
      have he01 : e0 ≠ e1 := by dsimp [vI] at hnd_u; simpa [hinfo] using hnd_u
      have hvc : vC Φ u = [p0u Φ u (if vcF Φ u = 0 then 0 else 3), p0u Φ u 2,
          qIu Φ u e0 2, qIu Φ u e1 2] := by dsimp [vC]; simp [hinfo, e0, e1]
      obtain ⟨j0, t0, b0, xp0, _, hxp0, hpr0, hm0, hS0⟩ :=
        hq_bkt u hu e0 he0 2 (by omega) (by rw [hvc]; simp)
      obtain ⟨j1, t1, b1, xp1, _, hxp1, hpr1, hm1, hS1⟩ :=
        hq_bkt u hu e1 he1 2 (by omega) (by rw [hvc]; simp)
      rcases hpr0 with ⟨rfl, d0, hd0, rfl⟩ | ⟨h', _⟩; swap; · simp [hinfo] at h'
      rcases hpr1 with ⟨rfl, d1, hd1, rfl⟩ | ⟨h', _⟩; swap; · simp [hinfo] at h'
      rw [hvc] at hndv; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hndv
      have hj01 : j0 ≠ j1 := hq_ne_j hndv.2.2.1 (by rw [hvc]; simp) ⟨e0, he0, 2, by omega, rfl⟩
        ⟨d1, hd1, Or.inl rfl⟩ he1 hS0 hS1
      have hp01 : p0u Φ u d0 ≠ p0u Φ u d1 := fun h ↦
        hj01 (hdisj_ne (x := p0u Φ u d0) (by rw [hS0]; simp) (by rw [hS1, h]; simp))
      have hinp (d : ℕ) (hd : d ≤ 5) (hm : p0u Φ u d ∈ vC Φ u) :
          p0u Φ u d = p0u Φ u (if vcF Φ u = 0 then 0 else 3) ∨ p0u Φ u d = p0u Φ u 2 := by
        rw [hvc] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (p0_ne_q hu hu he0 hd (by omega))
        · exact absurd h (p0_ne_q hu hu he1 hd (by omega))
      have ma : p0u Φ u (if vcF Φ u = 0 then 0 else 3) % 20 = if vcF Φ u = 0 then 0 else 3 :=
        dP_mod20 _ _ _ _ _ _ _ _ (by split_ifs <;> omega)
      have mb : p0u Φ u 2 % 20 = 2 := dP_mod20 _ _ _ _ _ _ _ _ (by omega)
      have hpsum := perm2 hp01 (hinp d0 hd0 hxp0) (hinp d1 hd1 hxp1); rw [ma, mb] at hpsum
      rw [hl_mod] at hm0; rw [hl_mod] at hm1
      have hb01 : b0 ≠ b1 := by
        cases b0 <;> cases b1 <;> first | decide | (split_ifs at hpsum hm0 hm1 <;> omega)
      refine ⟨fun t ↦ if t = e0 then b0 else b1, ?_, ?_, ?_⟩
      · dsimp [vI]; simp only [hinfo, Bool.false_eq_true, ↓reduceIte, e0, e1, List.filter_cons,
          List.filter_nil, he01.symm]; cases b0 <;> cases b1 <;> simp at hb01 ⊢
      · intro t ht; dsimp [vI] at ht; simp only [hinfo, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact ⟨j0, _, _, hxp0, by dsimp only; rw [show (vEI Φ u).2.1 = e0 from rfl,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hS0⟩
        · exact ⟨j1, _, _, hxp1, by dsimp only; rw [show (vEI Φ u).2.2.1 = e1 from rfl,
            ite_eq_right_iff.mpr fun h ↦ absurd h he01.symm]; exact hS1⟩
      · rintro j t b xp xq ht hxq ⟨e, he, dt, hdt, rfl⟩ hSj
        rw [hvc] at hxq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
        rcases hxq with h | h | h | h
        · exact absurd h.symm (p0_ne_q hu hu he (by split_ifs <;> omega) hdt)
        · exact absurd h.symm (p0_ne_q hu hu he (by omega) hdt)
        · obtain rfl := hdisj_ne (x := qIu Φ u e0 2) (by rw [hSj, h]; simp) (by rw [hS0]; simp)
          obtain ⟨rfl, rfl⟩ := hEq_b (by rw [hvc]; simp) he0 ht hxp0 hS0 hSj; simp
        · obtain rfl := hdisj_ne (x := qIu Φ u e1 2) (by rw [hSj, h]; simp) (by rw [hS1]; simp)
          obtain ⟨rfl, rfl⟩ := hEq_b (by rw [hvc]; simp) he1 ht hxp1 hS1 hSj; simp [he01.symm]
    · set e0 := (vEI Φ u).2.1; set e1 := (vEI Φ u).2.2.1; set e2 := (vEI Φ u).2.2.2
      have he0 := hbd_u e0 (by simp [vI, hinfo, e0]); have he1 := hbd_u e1 (by simp [vI, hinfo, e1])
      have he2 := hbd_u e2 (by simp [vI, hinfo, e2])
      dsimp [vI] at hnd_u; simp only [hinfo, ↓reduceIte, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnd_u
      have he01 : e0 ≠ e1 := hnd_u.1.1; have he02 : e0 ≠ e2 := hnd_u.1.2
      have he12 : e1 ≠ e2 := hnd_u.2.1
      set pa := p0u Φ u (if vcF Φ u = 0 then 0 else 1)
      set pb := p0u Φ u (if vcF Φ u = 0 then 2 else 0)
      set pd := pDu Φ u e0 e1 (if vcF Φ u = 0 then 2 else 0)
      set q2 := qIu Φ u e2 (if vcF Φ u = 0 then 2 else 4)
      set qa := qIu Φ u e0 (if vcF Φ u = 0 then 2 else 4)
      set qb := qIu Φ u e0 (if vcF Φ u = 0 then 0 else 5)
      have hvc : vC Φ u = [pa, pb, pd, q2, qa, qb] := by
        dsimp [vC]; simp [hinfo, pa, pb, pd, q2, qa, qb, e0, e1, e2]
      obtain ⟨j2, t2, b2, xp2, _, hxp2, hpr2, hm2, hS2⟩ := hq_bkt u hu e2 he2
        (if vcF Φ u = 0 then 2 else 4) (by split_ifs <;> omega) (by rw [hvc]; simp [q2])
      obtain ⟨ja, ta, ba, xpa, hta_i, hxpa, hpra, hma, hSa⟩ := hq_bkt u hu e0 he0
        (if vcF Φ u = 0 then 2 else 4) (by split_ifs <;> omega) (by rw [hvc]; simp [qa])
      obtain ⟨jb, tb, bb, xpb, htb_i, hxpb, hprb, hmb, hSb⟩ := hq_bkt u hu e0 he0
        (if vcF Φ u = 0 then 0 else 5) (by split_ifs <;> omega) (by rw [hvc]; simp [qb])
      rcases hpr2 with ⟨rfl, d2, hd2, rfl⟩ | ⟨_, _, h', _⟩; swap; · exact absurd h' he02.symm
      have hpa_f : ∃ d ≤ 5, xpa = p0u Φ u d ∨ ((vEI Φ u).1 = true ∧ xpa = pDu Φ u e0 e1 d) := by
        rcases hpra with ⟨_, d, hd, rfl⟩ | ⟨_, _, _, d, hd, rfl⟩ <;>
          [exact ⟨d, hd, Or.inl rfl⟩; exact ⟨d, hd, Or.inr ⟨hinfo, rfl⟩⟩]
      have hpb_f : ∃ d ≤ 5, xpb = p0u Φ u d ∨ ((vEI Φ u).1 = true ∧ xpb = pDu Φ u e0 e1 d) := by
        rcases hprb with ⟨_, d, hd, rfl⟩ | ⟨_, _, _, d, hd, rfl⟩ <;>
          [exact ⟨d, hd, Or.inl rfl⟩; exact ⟨d, hd, Or.inr ⟨hinfo, rfl⟩⟩]
      rw [hvc] at hndv; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hndv
      have hj2a : j2 ≠ ja := hq_ne_j hndv.2.2.2.1.1 (by rw [hvc]; simp)
        ⟨e2, he2, _, by split_ifs <;> omega, rfl⟩ hpa_f (hbd_u ta hta_i) hS2 hSa
      have hj2b : j2 ≠ jb := hq_ne_j hndv.2.2.2.1.2 (by rw [hvc]; simp)
        ⟨e2, he2, _, by split_ifs <;> omega, rfl⟩ hpb_f (hbd_u tb htb_i) hS2 hSb
      have hjab : ja ≠ jb := hq_ne_j hndv.2.2.2.2.1 (by rw [hvc]; simp)
        ⟨e0, he0, _, by split_ifs <;> omega, rfl⟩ hpb_f (hbd_u tb htb_i) hSa hSb
      have hne_2a : p0u Φ u d2 ≠ xpa := fun h ↦
        hj2a (hdisj_ne (x := xpa) (by rw [hS2, h]; simp) (by rw [hSa]; simp))
      have hne_2b : p0u Φ u d2 ≠ xpb := fun h ↦
        hj2b (hdisj_ne (x := xpb) (by rw [hS2, h]; simp) (by rw [hSb]; simp))
      have hne_ab : xpa ≠ xpb := fun h ↦
        hjab (hdisj_ne (x := xpb) (by rw [hSa, h]; simp) (by rw [hSb]; simp))
      have hinp (x : ℕ) (hx : x ∈ vC Φ u)
          (hf : ∃ d ≤ 5, x = p0u Φ u d ∨ ((vEI Φ u).1 = true ∧ x = pDu Φ u e0 e1 d)) :
          x = pa ∨ x = pb ∨ x = pd := by
        rw [hvc] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exfalso; rcases hf with ⟨d, hd, h | ⟨_, h⟩⟩
          · exact p0_ne_q hu hu he2 hd (by split_ifs <;> omega) h.symm
          · exact pD_ne_q hu hu he0 he1 he2 hd (by split_ifs <;> omega) h.symm
        · exfalso; rcases hf with ⟨d, hd, h | ⟨_, h⟩⟩
          · exact p0_ne_q hu hu he0 hd (by split_ifs <;> omega) h.symm
          · exact pD_ne_q hu hu he0 he1 he0 hd (by split_ifs <;> omega) h.symm
        · exfalso; rcases hf with ⟨d, hd, h | ⟨_, h⟩⟩
          · exact p0_ne_q hu hu he0 hd (by split_ifs <;> omega) h.symm
          · exact pD_ne_q hu hu he0 he1 he0 hd (by split_ifs <;> omega) h.symm
      have h2_ne_pd : p0u Φ u d2 ≠ pd :=
        (pD_ne_p0 hu hu he0 he1 he01 (by split_ifs <;> omega) hd2).symm
      have hpa_in := hinp _ hxpa hpa_f; have hpb_in := hinp _ hxpb hpb_f
      obtain ⟨hpsum, hpd_or⟩ := perm3 hne_2a hne_2b hne_ab hndv.1.1 hndv.1.2.1 hndv.2.1.1
        (hinp _ hxp2 ⟨d2, hd2, Or.inl rfl⟩) hpa_in hpb_in
      have mpa : pa % 20 = if vcF Φ u = 0 then 0 else 1 :=
        dP_mod20 _ _ _ _ _ _ _ _ (by split_ifs <;> omega)
      have mpb : pb % 20 = if vcF Φ u = 0 then 2 else 0 :=
        dP_mod20 _ _ _ _ _ _ _ _ (by split_ifs <;> omega)
      have mpd : pd % 20 = if vcF Φ u = 0 then 2 else 0 :=
        dP_mod20 _ _ _ _ _ _ _ _ (by split_ifs <;> omega)
      rw [mpa, mpb, mpd] at hpsum
      have hpd_iff {tx x : ℕ} (hin : x = pa ∨ x = pb ∨ x = pd)
          (hpr : (tx = e0 ∧ ∃ d ≤ 5, x = p0u Φ u d) ∨
            ((vEI Φ u).1 = true ∧ tx = e1 ∧ e0 = e0 ∧ ∃ d ≤ 5, x = pDu Φ u e0 e1 d)) :
          (x = pd → tx = e1) ∧ (x ≠ pd → tx = e0) := by
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · rcases hpr with ⟨_, d, hd, h⟩ | ⟨_, h, _⟩
          · exact absurd (h.symm.trans hx)
              (pD_ne_p0 hu hu he0 he1 he01 (by split_ifs <;> omega) hd).symm
          · exact h
        · rcases hpr with ⟨h, _⟩ | ⟨_, _, _, d, hd, h⟩
          · exact h
          · exfalso; rcases hin with h' | h' | h'
            · exact pD_ne_p0 hu hu he0 he1 he01 hd (by split_ifs <;> omega) (h.symm.trans h')
            · exact pD_ne_p0 hu hu he0 he1 he01 hd (by split_ifs <;> omega) (h.symm.trans h')
            · exact hx h'
      have htab : (ta = e1 ∧ tb = e0) ∨ (ta = e0 ∧ tb = e1) := by
        rcases hpd_or h2_ne_pd with h | h
        · exact Or.inl ⟨(hpd_iff hpa_in hpra).1 h,
            (hpd_iff hpb_in hprb).2 fun h' ↦ hne_ab (h.trans h'.symm)⟩
        · exact Or.inr ⟨(hpd_iff hpa_in hpra).2 fun h' ↦ hne_ab (h'.trans h.symm),
            (hpd_iff hpb_in hprb).1 h⟩
      rw [hl_mod] at hm2; rw [hl_mod] at hma; rw [hl_mod] at hmb
      have hbone : (b2 = true ∧ ba = false ∧ bb = false) ∨ (b2 = false ∧ ba = true ∧ bb = false) ∨
          (b2 = false ∧ ba = false ∧ bb = true) := by
        by_cases hc0 : vcF Φ u = 0 <;> simp only [hc0, ↓reduceIte] at hpsum hm2 hma hmb <;>
          cases b2 <;> cases ba <;> cases bb <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hm2 hma hmb <;> first | decide | omega
      refine ⟨fun t ↦ if t = ta then ba else if t = tb then bb else b2, ?_, ?_, ?_⟩
      · have hvI : vI Φ u = [e0, e1, e2] := by dsimp [vI]; simp [hinfo, e0, e1, e2]
        rw [hvI]; simp only [List.filter_cons, List.filter_nil]
        rcases htab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he01, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h he12.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h he02.symm]
          rcases hbone with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h he01.symm,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h he02.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h he12.symm]
          rcases hbone with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
      · intro t ht; have hvI : vI Φ u = [e0, e1, e2] := by dsimp [vI]; simp [hinfo, e0, e1, e2]
        rw [hvI] at ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases htab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht with rfl | rfl | rfl
        · exact ⟨jb, _, _, hxpb, by
            dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h he01,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hSb⟩
        · exact ⟨ja, _, _, hxpa, by
            dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hSa⟩
        · exact ⟨j2, _, _, hxp2, by
            dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h he12.symm,
              ite_eq_right_iff.mpr fun h ↦ absurd h he02.symm]; exact hS2⟩
        · exact ⟨ja, _, _, hxpa, by
            dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hSa⟩
        · exact ⟨jb, _, _, hxpb, by
            dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h he01.symm,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hSb⟩
        · exact ⟨j2, _, _, hxp2, by
            dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h he02.symm,
              ite_eq_right_iff.mpr fun h ↦ absurd h he12.symm]; exact hS2⟩
      · rintro j t b xp xq ht hxq ⟨e, he, dt, hdt, rfl⟩ hSj
        rw [hvc] at hxq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
        rcases hxq with h | h | h | h | h | h
        · exact absurd h.symm (p0_ne_q hu hu he (by split_ifs <;> omega) hdt)
        · exact absurd h.symm (p0_ne_q hu hu he (by split_ifs <;> omega) hdt)
        · exact absurd h.symm (pD_ne_q hu hu he0 he1 he (by split_ifs <;> omega) hdt)
        · obtain rfl := hdisj_ne (x := q2) (by rw [hSj, h]; simp) (by rw [hS2]; simp [q2])
          obtain ⟨rfl, rfl⟩ := hEq_b (by rw [hvc]; simp [q2]) he2 ht hxp2 hS2 hSj
          rcases htab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [he02.symm, he12.symm]
        · obtain rfl := hdisj_ne (x := qa) (by rw [hSj, h]; simp) (by rw [hSa]; simp [qa])
          obtain ⟨rfl, rfl⟩ := hEq_b (by rw [hvc]; simp [qa]) (hbd_u ta hta_i) ht hxpa hSa hSj; simp
        · obtain rfl := hdisj_ne (x := qb) (by rw [hSj, h]; simp) (by rw [hSb]; simp [qb])
          obtain ⟨rfl, rfl⟩ := hEq_b (by rw [hvc]; simp [qb]) (hbd_u tb htb_i) ht hxpb hSb hSj
          rcases htab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [he01, he01.symm]
  let chosen (t : ℕ) : Bool :=
    decide (¬∃ j, S j = {lI (mV Φ) (mT Φ) 0 t true, lI (mV Φ) (mT Φ) 1 t true,
      lI (mV Φ) (mT Φ) 2 t true})
  have hvert_one : ∀ u < mV Φ, ((vI Φ u).filter chosen).length = 1 := by
    intro u hu; obtain ⟨bu, hlen, hpql, huniq⟩ := hvert_spec u hu
    suffices ∀ t ∈ vI Φ u, chosen t = bu t by
      rw [List.filter_congr (by simpa using this)]; exact hlen
    intro t ht; have ht_lt := (vI_props hu).2.2 t ht
    obtain ⟨j, xp, xq, hxp, hSj⟩ := hpql t ht
    have hnot : ∀ b', (∃ j', S j' = {lI (mV Φ) (mT Φ) 0 t b', lI (mV Φ) (mT Φ) 1 t b',
        lI (mV Φ) (mT Φ) 2 t b'}) → b' ≠ bu t := by
      rintro b' ⟨j', hSj'⟩ rfl
      have hmem' : lIu Φ u t (bu t) ∈ S j' := by
        rw [hSj']; have hc3 : vcF Φ u < 3 := vc_lt3 Φ.numVars Φ.clauses.length u
        rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with h | h | h <;>
          simp [lIu, h]
      obtain rfl := hdisj_ne (x := lIu Φ u t (bu t)) (by rw [hSj]; simp) hmem'
      have hxp_in : xp ∈ ({lI (mV Φ) (mT Φ) 0 t (bu t), lI (mV Φ) (mT Φ) 1 t (bu t),
          lI (mV Φ) (mT Φ) 2 t (bu t)} : Finset ℕ) := by rw [← hSj', hSj]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp_in
      rcases hxp_in with h | h | h <;> exact lI_ne_vC hu ht_lt _ hxp h.symm
    have hneg : ∃ j', S j' = {lI (mV Φ) (mT Φ) 0 t (!bu t),
        lI (mV Φ) (mT Φ) 1 t (!bu t), lI (mV Φ) (mT Φ) 2 t (!bu t)} := by
      obtain ⟨j', hj'⟩ := (hcov (lIu Φ u t (!bu t))).mp (by
        rw [xs_eq]; simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.mem_append,
          List.mem_flatMap, List.mem_range]; left; refine ⟨t, ht_lt, ?_⟩
        have hc3 : vcF Φ u < 3 := vc_lt3 Φ.numVars Φ.clauses.length u
        rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with h | h | h <;>
          cases bu t <;> simp [lC, lIu, h])
      rcases hdec j' with ⟨t', ht', b', hSj'⟩ |
          ⟨u', hu', t', ht'_i, b', xp', xq', hxp', hxq', hpr', _, hSj'⟩
      · rw [hSj'] at hj'; simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
        rcases hj' with h | h | h <;>
          obtain ⟨_, rfl, rfl⟩ := (lI_eq (vc_lt3 ..) (by omega) ht_lt ht').mp h <;> exact ⟨j', hSj'⟩
      · exfalso; have ht'_lt := (vI_props hu').2.2 t' ht'_i
        rw [hSj'] at hj'; simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
        have heq_l : lIu Φ u t (!bu t) = lIu Φ u' t' b' := by
          rcases hj' with h | h | h
          · exact absurd h (lI_ne_vC hu' ht_lt _ hxp')
          · exact absurd h (lI_ne_vC hu' ht_lt _ hxq')
          · exact h
        obtain ⟨hcu, rfl, rfl⟩ := (lI_eq (vc_lt3 ..) (vc_lt3 ..) ht_lt ht'_lt).mp heq_l
        obtain rfl : u = u' := ((mem_vI hu ht_lt).mp ht).symm.trans
          (by dsimp only [vcF]; rw [hcu]; exact (mem_vI hu' ht_lt).mp ht'_i)
        have hqex : ∃ e < mT Φ, ∃ dt ≤ 5, xq' = qIu Φ u e dt := by
          rcases hpr' with ⟨dt, hdt, h, _⟩ | ⟨hd3, _, ⟨dt, hdt, h⟩, _⟩
          · exact ⟨t, ht_lt, dt, hdt, h⟩
          · exact ⟨_, (vI_props hu).2.2 _ (by simp [vI, hd3]), dt, hdt, h⟩
        have hb_eq := huniq j' t (!bu t) xp' xq' ht_lt hxq' hqex hSj'
        cases h : bu t <;> simp [h] at hb_eq
    dsimp only [chosen]; cases h : bu t
    · simp only [h, Bool.not_false] at hneg; simp [hneg]
    · simp only [decide_eq_true_eq]; exact fun h' ↦ hnot true h' h.symm
  have hE : 0 < eC Φ := by dsimp [eC]; omega
  have hring_c : ∀ v (hv : v < Φ.numVars) e (he : e < eC Φ),
      chosen (2 * (v * eC Φ + e)) = chosen (2 * (v * eC Φ)) ∧
      chosen (2 * (v * eC Φ + e) + 1) = !chosen (2 * (v * eC Φ)) := by
    intro v hv; have hstep (e : ℕ) (he : e < eC Φ) :
        chosen (2 * (v * eC Φ + e) + 1) = !chosen (2 * (v * eC Φ + e)) := by
      have hlt := mul_e_lt_rH hv he
      have h1 := hvert_one (rH Φ + (v * eC Φ + e)) (by rw [mV_eq]; omega)
      rw [vI_r1 (by omega) (by omega),
        show rH Φ + (v * eC Φ + e) - rH Φ = v * eC Φ + e by omega] at h1
      simp only [List.filter_cons, List.filter_nil] at h1
      cases c0 : chosen (2 * (v * eC Φ + e)) <;> cases c1 : chosen (2 * (v * eC Φ + e) + 1) <;>
        simp [c0, c1] at h1 ⊢
    intro e he; induction e with
    | zero => simpa using hstep 0 he
    | succ e ih =>
      have h1 := hvert_one (v * eC Φ + (e + 1)) (by rw [mV_eq]; have := mul_e_lt_rH hv he; omega)
      rw [vI_r0 (mul_e_lt_rH hv he), (dm_left he).1, (dm_left he).2] at h1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        List.filter_cons, List.filter_nil] at h1
      have ⟨ih0, ih1⟩ := ih (by omega)
      have heq : chosen (2 * (v * eC Φ + (e + 1))) = chosen (2 * (v * eC Φ)) := by
        rw [ih1] at h1; cases c0 : chosen (2 * (v * eC Φ)) <;>
          cases c1 : chosen (2 * (v * eC Φ + (e + 1))) <;> simp [c0, c1] at h1 ⊢
      exact ⟨heq, by rw [hstep (e + 1) he, heq]⟩
  refine ⟨fun v ↦ chosen (2 * (v.val * eC Φ)), fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [slot_sat j hj]; by_contra hns; push Not at hns
  let p : Fin 16 → Bool := fun r ↦ chosen (2 * rH Φ + 16 * j + r.val)
  have hflt (k : Fin 21) : ((cIL k.val).map fun r ↦ 2 * rH Φ + 16 * j + r).filter chosen =
      ((cIL k.val).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).map
        fun r ↦ 2 * rH Φ + 16 * j + r := by
    rw [List.filter_map]; congr 1
    refine List.filter_congr fun r hr ↦ by simp [p, (cIL_props k).2.1 r hr]
  have h6 (k : Fin 21) (hk : 6 ≤ k.val) : ((cIL k.val).filter fun r ↦
      if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1 := by
    have h1 := hvert_one (3 * rH Φ + eC Φ + 15 * j + (k.val - 6)) (by rw [mV_eq]; omega)
    rw [vI_r4 (by omega)] at h1
    rw [show 3 * rH Φ + eC Φ + 15 * j + (k.val - 6) - (3 * rH Φ + eC Φ) = 15 * j + (k.val - 6) by
      omega, (dm_right (show k.val - 6 < 15 by omega)).1,
      (dm_right (show k.val - 6 < 15 by omega)).2, show 6 + (k.val - 6) = k.val by omega,
      hflt k, List.length_map] at h1; exact h1
  have hslot (s : Fin 3) :
      ((cIL (2 * s.val)).filter fun r ↦ if hr : r < 16 then p ⟨r, hr⟩ else false).length = 1 ∧
      ((cIL (2 * s.val + 1)).filter fun r ↦
        if hr : r < 16 then p ⟨r, hr⟩ else false).length = 0 := by
    let e := 3 * j + s.val; have he : e < eC Φ := by dsimp [e, eC]; omega
    have hv := sVF_lt he; have hns' := hns s; have hrc := hring_c (sVF Φ e) hv e he
    have hns'' : chosen (2 * (sVF Φ e * eC Φ)) = !sPF Φ e := by
      cases hsp : sPF Φ e <;> cases hc0 : chosen (2 * (sVF Φ e * eC Φ)) <;>
        first | rfl | exact absurd (hc0.trans hsp.symm) hns'
    have hev : chosen (2 * (sVF Φ e * eC Φ + e) + (if sPF Φ e then 0 else 1)) = false := by
      cases hsp : sPF Φ e
      · simp only [Bool.false_eq_true, ↓reduceIte, hrc.2, hns'', hsp]; rfl
      · simp only [↓reduceIte, add_zero, hrc.1, hns'', hsp]; rfl
    have hod : chosen (2 * (sVF Φ e * eC Φ + e) + (if sPF Φ e then 1 else 0)) = true := by
      cases hsp : sPF Φ e
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hrc.1, hns'', hsp]; rfl
      · simp only [↓reduceIte, hrc.2, hns'', hsp]; rfl
    have hdm := dm_left (a := sVF Φ e) he; have hdm3 := dm_right (a := j) s.isLt
    have h2 := hvert_one (2 * rH Φ + (sVF Φ e * eC Φ + e))
      (by rw [mV_eq]; have := mul_e_lt_rH hv he; omega)
    rw [vI_r2_eq (by omega) (by have := mul_e_lt_rH hv he; omega)
      (by rw [show 2 * rH Φ + (sVF Φ e * eC Φ + e) - 2 * rH Φ = sVF Φ e * eC Φ + e by omega,
        hdm.1, hdm.2])] at h2
    rw [show 2 * rH Φ + (sVF Φ e * eC Φ + e) - 2 * rH Φ = sVF Φ e * eC Φ + e by omega,
      hdm.2, show e / 3 = j from hdm3.1, show e % 3 = s.val from hdm3.2,
      List.filter_cons, hev, hflt ⟨2 * s.val, by omega⟩] at h2
    have h3 := hvert_one (3 * rH Φ + e) (by rw [mV_eq]; omega)
    rw [vI_r3 (by omega) (by omega)] at h3
    rw [show 3 * rH Φ + e - 3 * rH Φ = e by omega, show e / 3 = j from hdm3.1,
      show e % 3 = s.val from hdm3.2, List.filter_cons, hod,
      hflt ⟨2 * s.val + 1, by omega⟩] at h3
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map] at h2 h3
    exact ⟨h2, by omega⟩
  exact cg_sound p h6 (hslot 0).1 (hslot 1).2 (hslot 2).1

/-! ### Section 2: Completeness and Exact Equivalence -/

private lemma disj_of_cov_card {n : ℕ} {S : Fin n → Finset ℕ} {U : Finset ℕ}
    (hsub : ∀ j, S j ⊆ U) (hcov : ∀ x ∈ U, ∃ j, x ∈ S j)
    (hsum : ∑ j, (S j).card = U.card) : Pairwise (fun j₁ j₂ ↦ Disjoint (S j₁) (S j₂)) := by
  intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro x hx1 hx2
  have hbi : Finset.univ.biUnion S = U :=
    Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun j _ ↦ hsub j)
      fun y hy ↦ let ⟨j, hj⟩ := hcov y hy; Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩
  have h1 : (S j₁ ∪ S j₂).card < (S j₁).card + (S j₂).card := by
    have := Finset.card_union_add_card_inter (S j₁) (S j₂)
    have : 0 < (S j₁ ∩ S j₂).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    omega
  have h2 := Finset.card_biUnion_le (s := (Finset.univ.erase j₁).erase j₂) (t := S)
  have hsp : Finset.univ.biUnion S = (S j₁ ∪ S j₂) ∪
      ((Finset.univ.erase j₁).erase j₂).biUnion S := by
    ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases c1 : j = j₁
      · subst c1; exact Or.inl (Or.inl hj)
      · by_cases c2 : j = j₂
        · subst c2; exact Or.inl (Or.inr hj)
        · exact Or.inr ⟨j, ⟨c2, c1, trivial⟩, hj⟩
    · rcases h with (h | h) | ⟨j, _, hj⟩; exacts [⟨j₁, h⟩, ⟨j₂, h⟩, ⟨j, hj⟩]
  have hsc : ∑ j, (S j).card = (S j₁).card + (S j₂).card +
      ∑ j ∈ (Finset.univ.erase j₁).erase j₂, (S j).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]; ring
  have h3 := Finset.card_union_le (S j₁ ∪ S j₂) (((Finset.univ.erase j₁).erase j₂).biUnion S)
  rw [← hbi, hsp] at hsum; omega

private lemma l3_bkt {V m t : ℕ} (ht : t < m) (b : Bool) :
    let B : Finset ℕ := {lI V m 0 t b, lI V m 1 t b, lI V m 2 t b}
    B.card = 3 ∧ B.sum id = tgtT V m := by
  have n01 : lI V m 0 t b ≠ lI V m 1 t b := fun h ↦ by
    have := ((lI_eq (by omega) (by omega) ht ht).mp h).1; omega
  have n02 : lI V m 0 t b ≠ lI V m 2 t b := fun h ↦ by
    have := ((lI_eq (by omega) (by omega) ht ht).mp h).1; omega
  have n12 : lI V m 1 t b ≠ lI V m 2 t b := fun h ↦ by
    have := ((lI_eq (by omega) (by omega) ht ht).mp h).1; omega
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [n01, n02]),
      Finset.card_insert_of_notMem (by simp [n12]), Finset.card_singleton], ?_⟩
  rw [Finset.sum_insert (by simp [n01, n02]), Finset.sum_insert (by simp [n12]),
    Finset.sum_singleton]; dsimp only [id_eq]; apply Nat.cast_injective (R := ℤ)
  push_cast; rw [lI_cast ht, lI_cast ht, lI_cast ht, ← add_assoc, dPZ_add2, dPZ_add2]
  dsimp [tgtT]; rw [cast_dP]; push_cast
  cases b <;> simp only [clsVal, tSqZ, tValZ, ↓reduceIte, Bool.false_eq_true] <;>
    norm_num <;> (congr 1 <;> ring)

private lemma lI_ne_p0 {V m c t u dt : ℕ} {b : Bool} (hu : u < V) (ht : t < m) (hdt : dt ≤ 5) :
    lI V m c t b ≠ p0I V m c u dt := fun h ↦ by
  have := ((dP_eq (lI_bd ht b) (p0I_bd hu hdt)).mp h).2.2.1; omega
private lemma lI_ne_pD {V m c t u e0 e1 dt : ℕ} {b : Bool} (hu : u < V) (ht : t < m)
    (he0 : e0 < m) (he1 : e1 < m) (hdt : dt ≤ 5) : lI V m c t b ≠ pDI V m c u e0 e1 dt := fun h ↦ by
  have := ((dP_eq (lI_bd ht b) (pDI_bd hu he0 he1 hdt)).mp h).2.2.1; omega
private lemma lI_ne_q {V m c t u e dt : ℕ} {b : Bool} (hu : u < V) (ht : t < m) (he : e < m)
    (hdt : dt ≤ 5) : lI V m c t b ≠ qI V m c u e dt := fun h ↦ by
  have := ((dP_eq (lI_bd ht b) (qI_bd hu he hdt)).mp h).2.2.1; omega

private lemma p0q_bkt {Φ : ThreeSATInstance} {u t dtp dtq : ℕ} {b : Bool} (hu : u < mV Φ)
    (ht : t < mT Φ) (hp : dtp ≤ 5) (hq : dtq ≤ 5)
    (h0 : dtp + dtq + (if b then 2 else if vcF Φ u = 0 then 4 else 1) = 6) :
    let B : Finset ℕ := {p0u Φ u dtp, qIu Φ u t dtq, lIu Φ u t b}
    B.card = 3 ∧ B.sum id = tgtT (mV Φ) (mT Φ) := by
  have n1 : p0u Φ u dtp ≠ qIu Φ u t dtq := p0_ne_q hu hu ht hp hq
  have n2 : p0u Φ u dtp ≠ lIu Φ u t b := (lI_ne_p0 hu ht hp).symm
  have n3 : qIu Φ u t dtq ≠ lIu Φ u t b := (lI_ne_q hu ht ht hq).symm
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [n1, n2]),
      Finset.card_insert_of_notMem (by simp [n3]), Finset.card_singleton], ?_⟩
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]),
    Finset.sum_singleton]; dsimp only [id_eq]; apply Nat.cast_injective (R := ℤ)
  push_cast; rw [p0_cast, qI_cast hu ht, lI_cast ht, ← add_assoc, dPZ_add2, dPZ_add2]
  dsimp [tgtT]; rw [cast_dP]; push_cast; have hc3 : vcF Φ u < 3 := vc_lt3 ..
  congr 1
  · rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with h | h | h <;>
      simp [h, clsVal]
  · ring
  · ring
  · ring
  · ring
  · exact_mod_cast h0

private lemma pDq_bkt {Φ : ThreeSATInstance} {u e0 e1 dtp dtq : ℕ} {b : Bool} (hu : u < mV Φ)
    (he0 : e0 < mT Φ) (he1 : e1 < mT Φ) (hp : dtp ≤ 5) (hq : dtq ≤ 5)
    (h0 : dtp + dtq + (if b then 2 else if vcF Φ u = 0 then 4 else 1) = 6) :
    let B : Finset ℕ := {pDu Φ u e0 e1 dtp, qIu Φ u e0 dtq, lIu Φ u e1 b}
    B.card = 3 ∧ B.sum id = tgtT (mV Φ) (mT Φ) := by
  have n1 : pDu Φ u e0 e1 dtp ≠ qIu Φ u e0 dtq := pD_ne_q hu hu he0 he1 he0 hp hq
  have n2 : pDu Φ u e0 e1 dtp ≠ lIu Φ u e1 b := (lI_ne_pD hu he1 he0 he1 hp).symm
  have n3 : qIu Φ u e0 dtq ≠ lIu Φ u e1 b := (lI_ne_q hu he1 he0 hq).symm
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [n1, n2]),
      Finset.card_insert_of_notMem (by simp [n3]), Finset.card_singleton], ?_⟩
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]),
    Finset.sum_singleton]; dsimp only [id_eq]; apply Nat.cast_injective (R := ℤ)
  push_cast; rw [pD_cast he0 he1, qI_cast hu he0, lI_cast he1, ← add_assoc, dPZ_add2, dPZ_add2]
  dsimp [tgtT]; rw [cast_dP]; push_cast; have hc3 : vcF Φ u < 3 := vc_lt3 ..
  congr 1
  · rcases (by omega : vcF Φ u = 0 ∨ vcF Φ u = 1 ∨ vcF Φ u = 2) with h | h | h <;>
      simp [h, clsVal]
  · ring
  · ring
  · ring
  · ring
  · exact_mod_cast h0

/-- Completeness of `threeSATToRestrictedThreePartition`: if `Φ` is satisfiable, then the reduced
list belongs to `restrictedThreePartitionLanguage`. -/
theorem threeSATToRestrictedThreePartition_complete (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) :
    threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage := by
  rw [mem_restrictedThreePartitionLanguage_iff]
  refine ⟨threeSATToRestrictedThreePartition_wellFormed Φ, ?_⟩
  rcases Nat.eq_zero_or_pos Φ.clauses.length with hm0 | hpos
  · rw [xs_eq]; simp only [hm0, ↓reduceIte]
    refine ⟨fun _ ↦ {10, 12, 17},
      fun i j hne ↦ absurd (Fin.ext (by have := i.isLt; have := j.isLt; norm_num at *)) hne,
      fun _ ↦ ⟨show ({10, 12, 17} : Finset ℕ).card = 3 by decide,
        show ({10, 12, 17} : Finset ℕ).sum id = RestrictedThreePartition.targetSum [10, 12, 17] by
          rw [RestrictedThreePartition.targetSum_def]; decide⟩,
      fun a ↦ ⟨fun ha ↦ ⟨⟨0, by decide⟩, by simpa using ha⟩, fun ⟨_, ha⟩ ↦ by simpa using ha⟩⟩
  obtain ⟨τ, hτ⟩ := ThreeSATInstance.isSatisfiable_iff.mp (mem_threeSATLanguage_iff.mp h)
  let slotT (j s : ℕ) : Bool :=
    if hv : sVF Φ (3 * j + s) < Φ.numVars then (τ ⟨sVF Φ (3 * j + s), hv⟩ == sPF Φ (3 * j + s))
    else false
  let chosen (t : ℕ) : Bool :=
    if t < 2 * rH Φ then
      let v := (t / 2) / eC Φ
      if hv : v < Φ.numVars then (decide (t % 2 = 0) == τ ⟨v, hv⟩) else false
    else
      let j := (t - 2 * rH Φ) / 16; let r := (t - 2 * rH Φ) % 16
      decide (r ∈ cCover (slotT j 0) (slotT j 1) (slotT j 2))
  have hch_r (v : ℕ) (hv : v < Φ.numVars) (e : ℕ) (he : e < eC Φ) :
      chosen (2 * (v * eC Φ + e)) = τ ⟨v, hv⟩ ∧
      chosen (2 * (v * eC Φ + e) + 1) = !τ ⟨v, hv⟩ := by
    have hlt := mul_e_lt_rH hv he; dsimp only [chosen]
    have d0 : 2 * (v * eC Φ + e) / 2 / eC Φ = v := by
      rw [Nat.mul_div_right _ (by omega), (dm_left he).1]
    have d1 : (2 * (v * eC Φ + e) + 1) / 2 / eC Φ = v := by
      rw [show (2 * (v * eC Φ + e) + 1) / 2 = v * eC Φ + e by omega, (dm_left he).1]
    refine ⟨?_, ?_⟩
    · simp only [show 2 * (v * eC Φ + e) < 2 * rH Φ by omega, ↓reduceIte, d0, hv, ↓reduceDIte,
        Nat.mul_mod_right, decide_true]; cases τ ⟨v, hv⟩ <;> rfl
    · simp only [show 2 * (v * eC Φ + e) + 1 < 2 * rH Φ by omega, ↓reduceIte, d1, hv, ↓reduceDIte,
        show (2 * (v * eC Φ + e) + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, decide_false]
      cases τ ⟨v, hv⟩ <;> rfl
  have hch_c (j r : ℕ) (hr : r < 16) :
      chosen (2 * rH Φ + 16 * j + r) =
        decide (r ∈ cCover (slotT j 0) (slotT j 1) (slotT j 2)) := by
    dsimp only [chosen]
    rw [ite_eq_right_iff.mpr (by omega),
      show 2 * rH Φ + 16 * j + r - 2 * rH Φ = 16 * j + r by omega,
      (dm_right hr).1, (dm_right hr).2]
  have hslot_or (j : ℕ) (hj : j < Φ.clauses.length) :
      (slotT j 0 || slotT j 1 || slotT j 2) = true := by
    obtain ⟨s, hs⟩ := (slot_sat j hj τ).mp (hτ _ (List.getElem_mem hj))
    have hlt : 3 * j + s.val < eC Φ := by dsimp [eC]; omega
    have hv := sVF_lt hlt
    have hst : slotT j s.val = true := by simp [slotT, hv, hs]
    fin_cases s <;> simp [hst]
  have hflt (j : ℕ) (k : Fin 21) :
      ((cIL k.val).map fun r ↦ 2 * rH Φ + 16 * j + r).filter chosen =
        ((cIL k.val).filter (· ∈ cCover (slotT j 0) (slotT j 1) (slotT j 2))).map
          fun r ↦ 2 * rH Φ + 16 * j + r := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun r hr ↦ hch_c j r ((cIL_props k).2.1 r hr)
  have hvert_one : ∀ u < mV Φ, ((vI Φ u).filter chosen).length = 1 := by
    intro u hu; have hE : 0 < eC Φ := by dsimp [eC]; omega
    by_cases h1 : u < rH Φ
    · rw [vI_r0 h1]; set v := u / eC Φ; set e := u % eC Φ
      have hv : v < Φ.numVars := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have he : e < eC Φ := Nat.mod_lt u hE
      have hu_eq : v * eC Φ + e = u := by rw [mul_comm]; exact Nat.div_add_mod u (eC Φ)
      have he' : (if e = 0 then eC Φ - 1 else e - 1) < eC Φ := by split_ifs <;> omega
      rw [show 2 * u = 2 * (v * eC Φ + e) by omega]
      simp only [List.filter_cons, List.filter_nil, (hch_r v hv e he).1, (hch_r v hv _ he').2]
      cases τ ⟨v, hv⟩ <;> rfl
    · by_cases h2 : u < 2 * rH Φ
      · rw [vI_r1 (by omega) h2]; set u' := u - rH Φ; set v := u' / eC Φ; set e := u' % eC Φ
        have hv : v < Φ.numVars := Nat.div_lt_of_lt_mul
          (by have : u' < Φ.numVars * eC Φ := by change u' < rH Φ; omega
              rw [mul_comm]; exact this)
        have he : e < eC Φ := Nat.mod_lt u' hE
        have hu_eq : v * eC Φ + e = u' := by rw [mul_comm]; exact Nat.div_add_mod u' (eC Φ)
        rw [show 2 * u' = 2 * (v * eC Φ + e) by omega]
        simp only [List.filter_cons, List.filter_nil, (hch_r v hv e he).1, (hch_r v hv e he).2]
        cases τ ⟨v, hv⟩ <;> rfl
      · by_cases h3 : u < 3 * rH Φ
        · set u' := u - 2 * rH Φ; set v := u' / eC Φ; set e := u' % eC Φ
          have hv : v < Φ.numVars := Nat.div_lt_of_lt_mul
            (by have : u' < Φ.numVars * eC Φ := by change u' < rH Φ; omega
                rw [mul_comm]; exact this)
          have he : e < eC Φ := Nat.mod_lt u' hE
          have hu_eq : v * eC Φ + e = u' := by rw [mul_comm]; exact Nat.div_add_mod u' (eC Φ)
          by_cases hveq : v = sVF Φ e
          · rw [vI_r2_eq (by omega) h3 hveq]
            have hj : e / 3 < Φ.clauses.length := by dsimp [eC] at he; omega
            have hs : e % 3 < 3 := Nat.mod_lt _ (by omega)
            have hcg := (cg_complete _ _ _ (hslot_or (e / 3) hj)).2 ⟨e % 3, hs⟩
            have hst : (match (⟨e % 3, hs⟩ : Fin 3).val with
                | 0 => slotT (e / 3) 0 | 1 => slotT (e / 3) 1 | _ => slotT (e / 3) 2) =
                (τ ⟨v, hv⟩ == sPF Φ e) := by
              rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with hm | hm | hm
              · simp [hm, slotT, show 3 * (e / 3) + 0 = e by omega, ← hveq, hv]
              · simp [hm, slotT, show 3 * (e / 3) + 1 = e by omega, ← hveq, hv]
              · simp [hm, slotT, show 3 * (e / 3) + 2 = e by omega, ← hveq, hv]
            have hch : chosen (2 * u' + if sPF Φ e then 0 else 1) = (τ ⟨v, hv⟩ == sPF Φ e) := by
              rw [show 2 * u' = 2 * (v * eC Φ + e) by omega]
              cases hsp : sPF Φ e <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero,
                (hch_r v hv e he).1, (hch_r v hv e he).2] <;> cases τ ⟨v, hv⟩ <;> rfl
            rw [List.filter_cons, hch, hflt (e / 3) ⟨2 * (e % 3), by omega⟩]
            cases hc : (τ ⟨v, hv⟩ == sPF Φ e) <;>
              simp [List.length_map, hcg.1, hst, hc]
          · rw [vI_r2_ne (by omega) h3 hveq, show 2 * (u - 2 * rH Φ) = 2 * (v * eC Φ + e) by omega]
            simp only [List.filter_cons, List.filter_nil, (hch_r v hv e he).1, (hch_r v hv e he).2]
            cases τ ⟨v, hv⟩ <;> rfl
        · by_cases h4 : u < 3 * rH Φ + eC Φ
          · rw [vI_r3 (by omega) h4]; set e := u - 3 * rH Φ; have he : e < eC Φ := by omega
            have hv := sVF_lt he; have hj : e / 3 < Φ.clauses.length := by dsimp [eC] at he; omega
            have hs : e % 3 < 3 := Nat.mod_lt _ (by omega)
            have hcg := (cg_complete _ _ _ (hslot_or (e / 3) hj)).2 ⟨e % 3, hs⟩
            have hst : (match (⟨e % 3, hs⟩ : Fin 3).val with
                | 0 => slotT (e / 3) 0 | 1 => slotT (e / 3) 1 | _ => slotT (e / 3) 2) =
                (τ ⟨sVF Φ e, hv⟩ == sPF Φ e) := by
              rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with hm | hm | hm
              · simp [hm, slotT, show 3 * (e / 3) + 0 = e by omega, hv]
              · simp [hm, slotT, show 3 * (e / 3) + 1 = e by omega, hv]
              · simp [hm, slotT, show 3 * (e / 3) + 2 = e by omega, hv]
            have hch : chosen (2 * (sVF Φ e * eC Φ + e) + if sPF Φ e then 1 else 0) =
                !(τ ⟨sVF Φ e, hv⟩ == sPF Φ e) := by
              cases hsp : sPF Φ e <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero,
                (hch_r _ hv e he).1, (hch_r _ hv e he).2] <;> cases τ ⟨sVF Φ e, hv⟩ <;> rfl
            rw [List.filter_cons, hch, hflt (e / 3) ⟨2 * (e % 3) + 1, by omega⟩]
            cases hc : (τ ⟨sVF Φ e, hv⟩ == sPF Φ e) <;>
              simp [List.length_map, hcg.2, hst, hc]
          · rw [vI_r4 (by omega)]; set u' := u - (3 * rH Φ + eC Φ)
            have hj : u' / 15 < Φ.clauses.length := by rw [mV_eq] at hu; omega
            have hk : 6 + u' % 15 < 21 := by omega
            rw [hflt (u' / 15) ⟨6 + u' % 15, hk⟩, List.length_map]
            exact (cg_complete _ _ _ (hslot_or (u' / 15) hj)).1 ⟨6 + u' % 15, hk⟩
              (show 6 ≤ 6 + u' % 15 by omega)
  let uBkts (u : ℕ) : List (Finset ℕ) :=
    let c := vcF Φ u; let info := vEI Φ u
    let e0 := info.2.1; let e1 := info.2.2.1; let e2 := info.2.2.2
    if info.1 then
      let pa := p0u Φ u (if c = 0 then 0 else 1); let pb := p0u Φ u (if c = 0 then 2 else 0)
      let pd := pDu Φ u e0 e1 (if c = 0 then 2 else 0)
      let q2 := qIu Φ u e2 (if c = 0 then 2 else 4); let qa := qIu Φ u e0 (if c = 0 then 2 else 4)
      let qb := qIu Φ u e0 (if c = 0 then 0 else 5)
      if chosen e0 then [{pb, qa, lIu Φ u e0 true}, {pd, qb, lIu Φ u e1 false},
        {pa, q2, lIu Φ u e2 false}]
      else if chosen e1 then [{pb, qb, lIu Φ u e0 false}, {pd, qa, lIu Φ u e1 true},
        {pa, q2, lIu Φ u e2 false}]
      else [{pa, qa, lIu Φ u e0 false}, {pd, qb, lIu Φ u e1 false}, {pb, q2, lIu Φ u e2 true}]
    else
      let pa := p0u Φ u (if c = 0 then 0 else 3); let pb := p0u Φ u 2
      let q0 := qIu Φ u e0 2; let q1 := qIu Φ u e1 2
      if chosen e0 then [{pb, q0, lIu Φ u e0 true}, {pa, q1, lIu Φ u e1 false}]
      else [{pa, q0, lIu Φ u e0 false}, {pb, q1, lIu Φ u e1 true}]
  let B_all : List (Finset ℕ) :=
    (List.range (mT Φ)).map (fun t ↦ {lI (mV Φ) (mT Φ) 0 t (!chosen t),
      lI (mV Φ) (mT Φ) 1 t (!chosen t), lI (mV Φ) (mT Φ) 2 t (!chosen t)}) ++
    (List.range (mV Φ)).flatMap uBkts
  have hB_len : B_all.length = (threeSATToRestrictedThreePartition Φ).length / 3 := by
    have hub (u : ℕ) : (uBkts u).length = (vI Φ u).length := by
      dsimp only [uBkts, vI]; cases (vEI Φ u).1 <;> split_ifs <;> rfl
    rw [xs_len hpos]; dsimp only [B_all]
    rw [List.length_append, List.length_map, List.length_range, l_fm_len]
    simp only [hub, sum_vI_len]; omega
  have hmem_l {c t : ℕ} {b : Bool} (hc : c < 3) (ht : t < mT Φ) :
      lI (mV Φ) (mT Φ) c t b ∈ threeSATToRestrictedThreePartition Φ := by
    rw [xs_eq]; simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_flatMap, List.mem_range]; left; refine ⟨t, ht, ?_⟩
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> cases b <;> simp [lC]
  have hmem_v {u x : ℕ} (hu : u < mV Φ) (hx : x ∈ vC Φ u) :
      x ∈ threeSATToRestrictedThreePartition Φ := by
    rw [xs_eq]; simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_flatMap, List.mem_range]; right; exact ⟨u, hu, hx⟩
  have hB_ok : ∀ B ∈ B_all, B.card = 3 ∧ B.sum id = tgtT (mV Φ) (mT Φ) ∧
      B ⊆ (threeSATToRestrictedThreePartition Φ).toFinset := by
    have mk {a b c : ℕ} (hcs : ({a, b, c} : Finset ℕ).card = 3 ∧
        ({a, b, c} : Finset ℕ).sum id = tgtT (mV Φ) (mT Φ))
        (ha : a ∈ threeSATToRestrictedThreePartition Φ)
        (hb : b ∈ threeSATToRestrictedThreePartition Φ)
        (hc : c ∈ threeSATToRestrictedThreePartition Φ) :
        ({a, b, c} : Finset ℕ).card = 3 ∧ ({a, b, c} : Finset ℕ).sum id = tgtT (mV Φ) (mT Φ) ∧
        ({a, b, c} : Finset ℕ) ⊆ (threeSATToRestrictedThreePartition Φ).toFinset :=
      ⟨hcs.1, hcs.2, fun x hx ↦ List.mem_toFinset.mpr (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exacts [ha, hb, hc])⟩
    intro B hB; dsimp only [B_all] at hB
    rw [List.mem_append, List.mem_map, List.mem_flatMap] at hB
    rcases hB with ⟨t, ht, rfl⟩ | ⟨u, hu, hBu⟩
    · rw [List.mem_range] at ht
      exact mk (l3_bkt ht _) (hmem_l (by omega) ht) (hmem_l (by omega) ht) (hmem_l (by omega) ht)
    · rw [List.mem_range] at hu; have hbd := (vI_props hu).2.2
      have hvL : ∀ t < mT Φ, ∀ b, lIu Φ u t b ∈ threeSATToRestrictedThreePartition Φ :=
        fun t ht b ↦ hmem_l (vc_lt3 ..) ht
      dsimp only [uBkts] at hBu; rcases hinfo : (vEI Φ u).1 with _ | _
      · have he0 := hbd (vEI Φ u).2.1 (by simp [vI, hinfo])
        have he1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hinfo])
        have hvc : vC Φ u = [p0u Φ u (if vcF Φ u = 0 then 0 else 3), p0u Φ u 2,
            qIu Φ u (vEI Φ u).2.1 2, qIu Φ u (vEI Φ u).2.2.1 2] := by dsimp [vC]; simp [hinfo]
        simp only [hinfo, Bool.false_eq_true, ↓reduceIte] at hBu
        cases c0 : chosen (vEI Φ u).2.1 <;>
          simp only [c0, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hBu <;> rcases hBu with rfl | rfl
        · exact mk (p0q_bkt hu he0 (by split_ifs <;> omega) (by omega)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
            (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he0 _)
        · exact mk (p0q_bkt hu he1 (by omega) (by omega) (by simp))
            (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he1 _)
        · exact mk (p0q_bkt hu he0 (by omega) (by omega) (by simp))
            (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he0 _)
        · exact mk (p0q_bkt hu he1 (by split_ifs <;> omega) (by omega)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
            (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he1 _)
      · have he0 := hbd (vEI Φ u).2.1 (by simp [vI, hinfo])
        have he1 := hbd (vEI Φ u).2.2.1 (by simp [vI, hinfo])
        have he2 := hbd (vEI Φ u).2.2.2 (by simp [vI, hinfo])
        have hvc : vC Φ u = [p0u Φ u (if vcF Φ u = 0 then 0 else 1),
            p0u Φ u (if vcF Φ u = 0 then 2 else 0),
            pDu Φ u (vEI Φ u).2.1 (vEI Φ u).2.2.1 (if vcF Φ u = 0 then 2 else 0),
            qIu Φ u (vEI Φ u).2.2.2 (if vcF Φ u = 0 then 2 else 4),
            qIu Φ u (vEI Φ u).2.1 (if vcF Φ u = 0 then 2 else 4),
            qIu Φ u (vEI Φ u).2.1 (if vcF Φ u = 0 then 0 else 5)] := by dsimp [vC]; simp [hinfo]
        simp only [hinfo, ↓reduceIte] at hBu
        cases c0 : chosen (vEI Φ u).2.1 <;> cases c1 : chosen (vEI Φ u).2.2.1 <;>
          simp only [c0, c1, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hBu <;>
          (rcases hBu with rfl | rfl | rfl
           · exact mk (p0q_bkt hu he0 (by split_ifs <;> omega) (by split_ifs <;> omega)
               (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
               (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he0 _)
           · exact mk (pDq_bkt hu he0 he1 (by split_ifs <;> omega) (by split_ifs <;> omega)
               (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
               (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he1 _)
           · exact mk (p0q_bkt hu he2 (by split_ifs <;> omega) (by split_ifs <;> omega)
               (by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega))
               (hmem_v hu (by rw [hvc]; simp)) (hmem_v hu (by rw [hvc]; simp)) (hvL _ he2 _))
  have hcovB : ∀ x ∈ threeSATToRestrictedThreePartition Φ, ∃ B ∈ B_all, x ∈ B := by
    intro x hx; rw [xs_eq] at hx
    simp only [show Φ.clauses.length ≠ 0 by omega, ↓reduceIte, List.mem_append,
      List.mem_flatMap, List.mem_range] at hx
    have inU (u : ℕ) (hu : u < mV Φ) (hBu : ∃ B ∈ uBkts u, x ∈ B) : ∃ B ∈ B_all, x ∈ B :=
      let ⟨B, hB, hxB⟩ := hBu
      ⟨B, List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, hB⟩), hxB⟩
    rcases hx with ⟨t, ht, hxl⟩ | ⟨u, hu, hxv⟩
    · have hl_cov (c : ℕ) (hc : c < 3) (b : Bool) : ∃ B ∈ B_all, lI (mV Φ) (mT Φ) c t b ∈ B := by
        by_cases hcb : b = !chosen t
        · subst hcb; refine ⟨_, List.mem_append_left _ (List.mem_map.mpr
            ⟨t, List.mem_range.mpr ht, rfl⟩), ?_⟩
          rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> simp
        · have hbe : b = chosen t := by
            cases b <;> cases hc' : chosen t <;> first | rfl | exact absurd (by simp [hc']) hcb
          subst hbe
          have htp := tVF_props ht; set u := tvByCls Φ t c
          have hu_lt : u < mV Φ := by
            dsimp [u, tvByCls]; rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
              simp [htp]
          have hcv : vcF Φ u = c := by
            dsimp [u, tvByCls]; rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
              simp [htp]
          have htv : t ∈ vI Φ u := (mem_vI hu_lt ht).mpr (by rw [hcv])
          rw [← hcv]; change ∃ B ∈ B_all, lIu Φ u t (chosen t) ∈ B
          have h1 := hvert_one u hu_lt; dsimp only [vI] at htv h1
          suffices ∃ B ∈ uBkts u, lIu Φ u t (chosen t) ∈ B from
            let ⟨B, hB, hxB⟩ := this
            ⟨B, List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu_lt, hB⟩),
              hxB⟩
          rcases hinfo : (vEI Φ u).1 with _ | _
          · simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, List.filter_cons, List.filter_nil] at htv h1
            dsimp only [uBkts]; simp only [hinfo, Bool.false_eq_true, ↓reduceIte]
            cases c0 : chosen (vEI Φ u).2.1 <;> cases c1 : chosen (vEI Φ u).2.2.1 <;>
              simp [c0, c1] at h1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            all_goals
              rcases htv with ht0 | ht1
              · exact ⟨_, List.mem_cons_self, by rw [ht0, c0]; simp⟩
              · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [ht1, c1]; simp⟩
          · simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
              List.filter_cons, List.filter_nil] at htv h1
            dsimp only [uBkts]; simp only [hinfo, ↓reduceIte]
            cases c0 : chosen (vEI Φ u).2.1 <;> cases c1 : chosen (vEI Φ u).2.2.1 <;>
              cases c2 : chosen (vEI Φ u).2.2.2 <;>
              simp [c0, c1, c2] at h1 <;> simp only [Bool.false_eq_true, ↓reduceIte]
            all_goals
              rcases htv with ht0 | ht1 | ht2
              · exact ⟨_, List.mem_cons_self, by rw [ht0, c0]; simp⟩
              · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by rw [ht1, c1]; simp⟩
              · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                  by rw [ht2, c2]; simp⟩
      dsimp only [lC] at hxl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxl
      rcases hxl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hl_cov _ (by omega) _
    · refine inU u hu ?_; dsimp only [vC] at hxv; rcases hinfo : (vEI Φ u).1 with _ | _
      · simp only [hinfo, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hxv
        dsimp only [uBkts]; simp only [hinfo, Bool.false_eq_true, ↓reduceIte]
        cases c0 : chosen (vEI Φ u).2.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          rcases hxv with rfl | rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
      · simp only [hinfo, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hxv
        dsimp only [uBkts]; simp only [hinfo, ↓reduceIte]
        cases c0 : chosen (vEI Φ u).2.1 <;> cases c1 : chosen (vEI Φ u).2.2.1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          rcases hxv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), by simp⟩
        · exact ⟨_, List.mem_cons_self, by simp⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
  let S : Fin ((threeSATToRestrictedThreePartition Φ).length / 3) → Finset ℕ :=
    fun j ↦ B_all[j.val]'(by omega)
  have hSm (j : Fin _) : S j ∈ B_all := List.getElem_mem _
  have hS_sub : ∀ j, S j ⊆ (threeSATToRestrictedThreePartition Φ).toFinset :=
    fun j ↦ (hB_ok _ (hSm j)).2.2
  have hS_cov : ∀ x ∈ (threeSATToRestrictedThreePartition Φ).toFinset, ∃ j, x ∈ S j := by
    intro x hx; obtain ⟨B, hB, hxB⟩ := hcovB x (List.mem_toFinset.mp hx)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hB
    exact ⟨⟨i, by omega⟩, hxB⟩
  have hS_sum : ∑ j, (S j).card = (threeSATToRestrictedThreePartition Φ).toFinset.card := by
    rw [Finset.sum_congr rfl fun j _ ↦ (hB_ok _ (hSm j)).1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul,
      List.toFinset_card_of_nodup (threeSATToRestrictedThreePartition_wellFormed Φ).2.2.1,
      xs_len hpos]; omega
  refine ⟨S, disj_of_cov_card hS_sub hS_cov hS_sum,
    fun j ↦ ⟨(hB_ok _ (hSm j)).1, (hB_ok _ (hSm j)).2.1.trans (targetSum_xs hpos).symm⟩,
    fun a ↦ ⟨fun ha ↦ hS_cov a (List.mem_toFinset.mpr ha),
      fun ⟨j, hj⟩ ↦ List.mem_toFinset.mp (hS_sub j hj)⟩⟩

/-- Exact reduction equivalence:
`threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToRestrictedThreePartition_mem_iff (Φ : ThreeSATInstance) :
    threeSATToRestrictedThreePartition Φ ∈ restrictedThreePartitionLanguage ↔
      Φ ∈ threeSATLanguage :=
  ⟨threeSATToRestrictedThreePartition_sound Φ, threeSATToRestrictedThreePartition_complete Φ⟩

/-! ### Section 3: Polynomial-Time Computability and Unconditional NP-Completeness -/

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma plift [Finite αΓ] {γ γΓ : Type} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ec (fun p ↦ f p.1) := pfst.comp hf
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pencNat {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryNat (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryNat
private lemma ptable [Finite αΓ] (tbl : List ℕ) {idx : α → ℕ}
    (hidx : ComputableInPolyTime ea unaryUnit idx) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tbl.getD (idx x) 0) :=
  (((pconst (tbl.flatMap encodeUnaryNat)).prodMk hidx).comp
    computableInPolyTime_nthUnaryToken).of_eq fun x ↦
      nthUnaryToken_flatMap_encodeUnaryNat tbl (idx x)
private lemma ppack [Finite αΓ] {V m d5 d4 d3 d2 d1 d0 : α → ℕ}
    (hV : ComputableInPolyTime ea unaryUnit V) (hm : ComputableInPolyTime ea unaryUnit m)
    (hd5 : ComputableInPolyTime ea unaryUnit d5) (hd4 : ComputableInPolyTime ea unaryUnit d4)
    (hd3 : ComputableInPolyTime ea unaryUnit d3) (hd2 : ComputableInPolyTime ea unaryUnit d2)
    (hd1 : ComputableInPolyTime ea unaryUnit d1) (hd0 : ComputableInPolyTime ea unaryUnit d0) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ dP (V x) (m x) (d5 x) (d4 x) (d3 x) (d2 x) (d1 x) (d0 x)) := by
  have hm2 : ComputableInPolyTime ea unaryUnit (fun x ↦ (m x) ^ 2) :=
    (pmul hm hm).of_eq fun _ ↦ by ring
  have hV2 : ComputableInPolyTime ea unaryUnit (fun x ↦ (V x) ^ 2) :=
    (pmul hV hV).of_eq fun _ ↦ by ring
  have h1 := pmul (pconst 20) (padd (pmul (pconst 15) hm) (pconst 5))
  have h2 := pmul h1 (padd (pmul (pconst 15) hm2) (pconst 5))
  have h3 := pmul h2 (padd (pmul (pconst 10) hV) (pconst 5))
  have h4 := pmul h3 (padd (pmul (pconst 10) hV2) (pconst 5))
  exact (padd (padd (padd (padd (padd (pmul hd5 h4) (pmul hd4 h3)) (pmul hd3 h2))
    (pmul hd2 h1)) (pmul hd1 (pconst 20))) hd0).of_eq fun _ ↦ rfl
private lemma pclsVal [Finite αΓ] {c : α → ℕ} (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clsVal (c x)) :=
  ((peq hc (pconst 0)).ite (pconst 5) ((peq hc (pconst 1)).ite (pconst 6) (pconst 8))).of_eq
    fun x ↦ by dsimp [clsVal]; split_ifs <;> simp_all
end PolyHelpers

private abbrev satIdxEnc := encodeProdList encodeThreeSAT unaryUnit
private lemma p_mT : ComputableInPolyTime encodeThreeSAT unaryUnit mT :=
  pmul (padd (pmul (pconst 6) computableInPolyTime_numVars_threeSAT) (pconst 16))
    computableInPolyTime_numClauses_threeSAT
private lemma p_mV : ComputableInPolyTime encodeThreeSAT unaryUnit mV :=
  pmul (padd (pmul (pconst 9) computableInPolyTime_numVars_threeSAT) (pconst 18))
    computableInPolyTime_numClauses_threeSAT
private lemma p_eC : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ eC p.1) :=
  pmul (pconst 3) (plift computableInPolyTime_numClauses_threeSAT)
private lemma p_rH : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ rH p.1) :=
  pmul (plift computableInPolyTime_numVars_threeSAT) p_eC
private lemma p_m2 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (mT p.1) ^ 2) :=
  (pmul (plift p_mT) (plift p_mT)).of_eq fun _ ↦ by ring
private lemma p_V2 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (mV p.1) ^ 2) :=
  (pmul (plift p_mV) (plift p_mV)).of_eq fun _ ↦ by ring
private lemma p_u1_sq : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (p.2 + 1) ^ 2) :=
  (pmul (padd psnd (pconst 1)) (padd psnd (pconst 1))).of_eq fun _ ↦ by ring
private lemma p_vcls : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ vcF p.1 p.2) := by
  have hk := pmod (psub psnd (padd (pmul (pconst 3) p_rH) p_eC)) (pconst 15)
  refine ((plt psnd p_rH).ite (pconst 2)
    ((plt psnd (pmul (pconst 2) p_rH)).ite
      ((peq (pmod (pmod (psub psnd p_rH) p_eC) (pconst 3)) (pconst 0)).ite (pconst 1) (pconst 0))
      ((plt psnd (pmul (pconst 3) p_rH)).ite
        ((peq (pmod (pmod (psub psnd (pmul (pconst 2) p_rH)) p_eC) (pconst 3)) (pconst 0)).ite
          (pconst 0) (pconst 1))
        ((plt psnd (padd (pmul (pconst 3) p_rH) p_eC)).ite
          ((peq (pmod (psub psnd (pmul (pconst 3) p_rH)) (pconst 3)) (pconst 0)).ite
            (pconst 0) (pconst 1))
          ((plt hk (pconst 5)).ite (pconst 0)
            ((plt hk (pconst 9)).ite (pconst 1) (pconst 2))))))).of_eq
    fun p ↦ by dsimp only [vcF, vcls, rH, eC]; split_ifs <;> simp_all
private lemma p_sVF {e : ThreeSATInstance × ℕ → ℕ}
    (he : ComputableInPolyTime satIdxEnc unaryUnit e) :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ sVF p.1 (e p)) := by
  have hc := pdiv he (pconst 3)
  refine ((peq (pmod he (pconst 3)) (pconst 0)).ite
    ((pfst.prodMk hc).comp computableInPolyTime_clauseLit1Var)
    ((peq (pmod he (pconst 3)) (pconst 1)).ite
      ((pfst.prodMk hc).comp computableInPolyTime_clauseLit2Var)
      ((pfst.prodMk hc).comp computableInPolyTime_clauseLit3Var))).of_eq fun p ↦ by
    dsimp only [sVF, Function.comp_apply]
    rcases (by omega : e p % 3 = 0 ∨ e p % 3 = 1 ∨ e p % 3 = 2) with hm | hm | hm <;> simp [hm]
private lemma p_sPF {e : ThreeSATInstance × ℕ → ℕ}
    (he : ComputableInPolyTime satIdxEnc unaryUnit e) :
    ComputableInPolyTime satIdxEnc encodeBool (fun p ↦ sPF p.1 (e p)) := by
  have hc := pdiv he (pconst 3)
  refine ((peq (pmod he (pconst 3)) (pconst 0)).ite
    ((pfst.prodMk hc).comp computableInPolyTime_clauseLit1Pol)
    ((peq (pmod he (pconst 3)) (pconst 1)).ite
      ((pfst.prodMk hc).comp computableInPolyTime_clauseLit2Pol)
      ((pfst.prodMk hc).comp computableInPolyTime_clauseLit3Pol))).of_eq fun p ↦ by
    dsimp only [sPF, Function.comp_apply]
    rcases (by omega : e p % 3 = 0 ∨ e p % 3 = 1 ∨ e p % 3 = 2) with hm | hm | hm <;> simp [hm]
private lemma cIL_tbls (k : Fin 15) :
    let info := cIL_info.getD k.val (false, 0, 0, 0)
    decide ([0,0,0,1,1,0,1,0,0,0,1,1,0,1,1].getD k.val 0 = 1) = info.1 ∧
    [4,8,6,9,13,4,8,6,9,0,1,2,3,7,4].getD k.val 0 = info.2.1 ∧
    [5,10,7,11,14,5,11,7,10,5,8,9,6,10,13].getD k.val 0 = info.2.2.1 ∧
    [0,0,0,12,15,0,12,0,0,0,12,11,0,14,15].getD k.val 0 = info.2.2.2 := by revert k; decide
private lemma p_vEI_proj {γ γΓ : Type} [Finite γΓ] {ec : γ → List γΓ}
    (proj : Bool × ℕ × ℕ × ℕ → γ) {f0 f1 f2 f3 f4 : ThreeSATInstance × ℕ → γ}
    (h0 : ComputableInPolyTime satIdxEnc ec f0) (h1 : ComputableInPolyTime satIdxEnc ec f1)
    (h2 : ComputableInPolyTime satIdxEnc ec f2) (h3 : ComputableInPolyTime satIdxEnc ec f3)
    (h4 : ComputableInPolyTime satIdxEnc ec f4)
    (e0 : ∀ p, p.2 < rH p.1 → proj (vEI p.1 p.2) = f0 p)
    (e1 : ∀ p, ¬p.2 < rH p.1 → p.2 < 2 * rH p.1 → proj (vEI p.1 p.2) = f1 p)
    (e2 : ∀ p, ¬p.2 < rH p.1 → ¬p.2 < 2 * rH p.1 → p.2 < 3 * rH p.1 → proj (vEI p.1 p.2) = f2 p)
    (e3 : ∀ p, ¬p.2 < rH p.1 → ¬p.2 < 2 * rH p.1 → ¬p.2 < 3 * rH p.1 →
      p.2 < 3 * rH p.1 + eC p.1 → proj (vEI p.1 p.2) = f3 p)
    (e4 : ∀ p, ¬p.2 < rH p.1 → ¬p.2 < 2 * rH p.1 → ¬p.2 < 3 * rH p.1 →
      ¬p.2 < 3 * rH p.1 + eC p.1 → proj (vEI p.1 p.2) = f4 p) :
    ComputableInPolyTime satIdxEnc ec (fun p ↦ proj (vEI p.1 p.2)) := by
  refine ((plt psnd p_rH).ite h0 ((plt psnd (pmul (pconst 2) p_rH)).ite h1
    ((plt psnd (pmul (pconst 3) p_rH)).ite h2
      ((plt psnd (padd (pmul (pconst 3) p_rH) p_eC)).ite h3 h4)))).of_eq fun p ↦ ?_
  by_cases c0 : p.2 < rH p.1
  · simp [c0, e0 p c0]
  · by_cases c1 : p.2 < 2 * rH p.1
    · simp [c0, c1, e1 p c0 c1]
    · by_cases c2 : p.2 < 3 * rH p.1
      · simp [c0, c1, c2, e2 p c0 c1 c2]
      · by_cases c3 : p.2 < 3 * rH p.1 + eC p.1
        · simp [c0, c1, c2, c3, e3 p c0 c1 c2 c3]
        · simp [c0, c1, c2, c3, e4 p c0 c1 c2 c3]
private lemma p_ve_flag :
    ComputableInPolyTime satIdxEnc encodeBool (fun p ↦ (vEI p.1 p.2).1) := by
  have hu2 := psub psnd (pmul (pconst 2) p_rH)
  have hv2 := pdiv hu2 p_eC; have he2 := pmod hu2 p_eC
  have hr4 := pmod (psub psnd (padd (pmul (pconst 3) p_rH) p_eC)) (pconst 15)
  refine p_vEI_proj Prod.fst (pconst false) (pconst false)
    ((peq hv2 (p_sVF he2)).not.ite (pconst false)
      ((peq (pmod he2 (pconst 3)) (pconst 0)).ite (pconst true)
        ((peq (pmod he2 (pconst 3)) (pconst 1)).ite (pconst true) (pconst false))))
    (pconst true) (peq (ptable [0,0,0,1,1,0,1,0,0,0,1,1,0,1,1] hr4) (pconst 1))
    (fun p h ↦ by dsimp [vEI]; simp [h]) (fun p h1 h2 ↦ by dsimp [vEI]; simp [h1, h2])
    (fun p h1 h2 h3 ↦ by dsimp [vEI]; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 h3 h4 ↦ by dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> rfl)
    (fun p h1 h2 h3 h4 ↦ by
      dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]
      exact (cIL_tbls ⟨_, Nat.mod_lt _ (by decide)⟩).1.symm)
private lemma p_ve_e0 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (vEI p.1 p.2).2.1) := by
  have hu1 := psub psnd p_rH; have hu2 := psub psnd (pmul (pconst 2) p_rH)
  have hv2 := pdiv hu2 p_eC; have he2 := pmod hu2 p_eC
  have hre2 := padd (pmul (pconst 2) hu2) ((p_sPF he2).ite (pconst 0) (pconst 1))
  have he3 := psub psnd (pmul (pconst 3) p_rH)
  have hre3 := padd (pmul (pconst 2) (padd (pmul (p_sVF he3) p_eC) he3))
    ((p_sPF he3).ite (pconst 1) (pconst 0))
  have hu4 := psub psnd (padd (pmul (pconst 3) p_rH) p_eC)
  have hcb4 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv hu4 (pconst 15)))
  refine p_vEI_proj (fun q ↦ q.2.1) (pmul (pconst 2) psnd) (pmul (pconst 2) hu1)
    ((peq hv2 (p_sVF he2)).not.ite (pmul (pconst 2) hu2) hre2) hre3
    (padd hcb4 (ptable [4,8,6,9,13,4,8,6,9,0,1,2,3,7,4] (pmod hu4 (pconst 15))))
    (fun p h ↦ by dsimp [vEI]; simp [h]) (fun p h1 h2 ↦ by dsimp [vEI]; simp [h1, h2])
    (fun p h1 h2 h3 ↦ by dsimp [vEI]; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 h3 h4 ↦ by dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> rfl)
    (fun p h1 h2 h3 h4 ↦ by
      dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [(cIL_tbls ⟨_, Nat.mod_lt _ (by decide)⟩).2.1])
private lemma p_ve_e1 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (vEI p.1 p.2).2.2.1) := by
  have hv0 := pdiv psnd p_eC; have he0 := pmod psnd p_eC
  have hb0 := padd (pmul (pconst 2) (padd (pmul hv0 p_eC)
    ((peq he0 (pconst 0)).ite (psub p_eC (pconst 1)) (psub he0 (pconst 1))))) (pconst 1)
  have hu1 := psub psnd p_rH; have hu2 := psub psnd (pmul (pconst 2) p_rH)
  have hv2 := pdiv hu2 p_eC; have he2 := pmod hu2 p_eC
  have hcb2 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv he2 (pconst 3)))
  have he3 := psub psnd (pmul (pconst 3) p_rH)
  have hcb3 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv he3 (pconst 3)))
  have hu4 := psub psnd (padd (pmul (pconst 3) p_rH) p_eC)
  have hcb4 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv hu4 (pconst 15)))
  refine p_vEI_proj (fun q ↦ q.2.2.1) hb0 (padd (pmul (pconst 2) hu1) (pconst 1))
    ((peq hv2 (p_sVF he2)).not.ite (padd (pmul (pconst 2) hu2) (pconst 1))
      ((peq (pmod he2 (pconst 3)) (pconst 0)).ite hcb2
        ((peq (pmod he2 (pconst 3)) (pconst 1)).ite hcb2 (padd hcb2 (pconst 13)))))
    ((peq (pmod he3 (pconst 3)) (pconst 0)).ite (padd hcb3 (pconst 2))
      ((peq (pmod he3 (pconst 3)) (pconst 1)).ite (padd hcb3 (pconst 1)) (padd hcb3 (pconst 14))))
    (padd hcb4 (ptable [5,10,7,11,14,5,11,7,10,5,8,9,6,10,13] (pmod hu4 (pconst 15))))
    (fun p h ↦ by dsimp [vEI]; simp only [h, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 ↦ by dsimp [vEI]; simp [h1, h2])
    (fun p h1 h2 h3 ↦ by dsimp [vEI]; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 h3 h4 ↦ by
      dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 h3 h4 ↦ by
      dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [(cIL_tbls ⟨_, Nat.mod_lt _ (by decide)⟩).2.2.1])
private lemma p_ve_e2 :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (vEI p.1 p.2).2.2.2) := by
  have hu2 := psub psnd (pmul (pconst 2) p_rH)
  have hv2 := pdiv hu2 p_eC; have he2 := pmod hu2 p_eC
  have hcb2 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv he2 (pconst 3)))
  have he3 := psub psnd (pmul (pconst 3) p_rH)
  have hcb3 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv he3 (pconst 3)))
  have hu4 := psub psnd (padd (pmul (pconst 3) p_rH) p_eC)
  have hcb4 := padd (pmul (pconst 2) p_rH) (pmul (pconst 16) (pdiv hu4 (pconst 15)))
  refine p_vEI_proj (fun q ↦ q.2.2.2) (pconst 0) (pconst 0)
    ((peq hv2 (p_sVF he2)).not.ite (pconst 0)
      ((peq (pmod he2 (pconst 3)) (pconst 0)).ite (padd hcb2 (pconst 1))
        ((peq (pmod he2 (pconst 3)) (pconst 1)).ite (padd hcb2 (pconst 2)) (pconst 0))))
    ((peq (pmod he3 (pconst 3)) (pconst 0)).ite (padd hcb3 (pconst 3))
      ((peq (pmod he3 (pconst 3)) (pconst 1)).ite (padd hcb3 (pconst 3)) (padd hcb3 (pconst 15))))
    (padd hcb4 (ptable [0,0,0,12,15,0,12,0,0,0,12,11,0,14,15] (pmod hu4 (pconst 15))))
    (fun p h ↦ by dsimp [vEI]; simp [h]) (fun p h1 h2 ↦ by dsimp [vEI]; simp [h1, h2])
    (fun p h1 h2 h3 ↦ by dsimp [vEI]; simp only [h1, h2, h3, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 h3 h4 ↦ by
      dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]; split_ifs <;> simp_all)
    (fun p h1 h2 h3 h4 ↦ by
      dsimp [vEI]; simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [(cIL_tbls ⟨_, Nat.mod_lt _ (by decide)⟩).2.2.2])
private lemma p_lI (c : ℕ) (b : Bool) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (lI (mV p.1) (mT p.1) c p.2 b)) := by
  have ht1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  refine (pencNat (ppack (plift p_mV) (plift p_mT) (pconst (clsVal c)) (pmul (pconst 2) p_V2)
    (pmul (pconst 2) (plift p_mV))
    ((plt (pconst c) (pconst 2)).ite (padd (pmul (pconst 3) p_m2) p_u1_sq)
      (psub (pmul (pconst 3) p_m2) (pmul (pconst 2) p_u1_sq)))
    ((plt (pconst c) (pconst 2)).ite (padd (pmul (pconst 3) (plift p_mT)) ht1)
      (psub (pmul (pconst 3) (plift p_mT)) (pmul (pconst 2) ht1)))
    (pconst (if b then 2 else if c = 0 then 4 else 1)))).of_eq fun p ↦ by
    dsimp [lI]; split_ifs <;> simp_all
private lemma p_lC :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ (lC p.1 p.2).flatMap encodeUnaryNat) :=
  (papp (papp (papp (papp (papp (p_lI 0 true) (p_lI 0 false)) (p_lI 1 true))
    (p_lI 1 false)) (p_lI 2 true)) (p_lI 2 false)).of_eq fun p ↦ by
    simp [lC, List.append_assoc]
private lemma p_p0 {dt : ThreeSATInstance × ℕ → ℕ}
    (hdt : ComputableInPolyTime satIdxEnc unaryUnit dt) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (p0u p.1 p.2 (dt p))) := by
  have hc1 : ComputableInPolyTime satIdxEnc unaryUnit _ :=
    (peq p_vcls (pconst 0)).ite (pconst 1) (pconst 0)
  have hu1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  refine (pencNat (ppack (plift p_mV) (plift p_mT) (pclsVal hc1)
    (padd (pmul (pconst 2) p_V2) p_u1_sq) (padd (pmul (pconst 2) (plift p_mV)) hu1)
    (pmul (pconst 3) p_m2) (pmul (pconst 3) (plift p_mT)) hdt)).of_eq fun p ↦ by
    dsimp [p0u, p0I]; split_ifs <;> simp_all
private lemma p_pD {e0 e1 dt : ThreeSATInstance × ℕ → ℕ}
    (he0 : ComputableInPolyTime satIdxEnc unaryUnit e0)
    (he1 : ComputableInPolyTime satIdxEnc unaryUnit e1)
    (hdt : ComputableInPolyTime satIdxEnc unaryUnit dt) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (pDu p.1 p.2 (e0 p) (e1 p) (dt p))) := by
  have hc1 : ComputableInPolyTime satIdxEnc unaryUnit _ :=
    (peq p_vcls (pconst 0)).ite (pconst 1) (pconst 0)
  have hu1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  have e0s : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (e0 p + 1) ^ 2) :=
    (pmul (padd he0 (pconst 1)) (padd he0 (pconst 1))).of_eq fun _ ↦ by ring
  have e1s : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (e1 p + 1) ^ 2) :=
    (pmul (padd he1 (pconst 1)) (padd he1 (pconst 1))).of_eq fun _ ↦ by ring
  refine (pencNat (ppack (plift p_mV) (plift p_mT) (pclsVal hc1)
    (padd (pmul (pconst 2) p_V2) p_u1_sq) (padd (pmul (pconst 2) (plift p_mV)) hu1)
    ((plt p_vcls (pconst 2)).ite (psub (padd (pmul (pconst 3) p_m2) e0s) e1s)
      (psub (padd (pmul (pconst 3) p_m2) (pmul (pconst 2) e1s)) (pmul (pconst 2) e0s)))
    ((plt p_vcls (pconst 2)).ite
      (psub (padd (pmul (pconst 3) (plift p_mT)) (padd he0 (pconst 1))) (padd he1 (pconst 1)))
      (psub (padd (pmul (pconst 3) (plift p_mT)) (pmul (pconst 2) (padd he1 (pconst 1))))
        (pmul (pconst 2) (padd he0 (pconst 1))))) hdt)).of_eq fun p ↦ by
    dsimp [pDu, pDI]; split_ifs <;> simp_all
private lemma p_qI {e dt : ThreeSATInstance × ℕ → ℕ}
    (he : ComputableInPolyTime satIdxEnc unaryUnit e)
    (hdt : ComputableInPolyTime satIdxEnc unaryUnit dt) :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ encodeUnaryNat (qIu p.1 p.2 (e p) (dt p))) := by
  have hc2 : ComputableInPolyTime satIdxEnc unaryUnit _ :=
    (peq p_vcls (pconst 2)).ite (pconst 1) (pconst 2)
  have hu1 : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ p.2 + 1) := padd psnd (pconst 1)
  have es : ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ (e p + 1) ^ 2) :=
    (pmul (padd he (pconst 1)) (padd he (pconst 1))).of_eq fun _ ↦ by ring
  refine (pencNat (ppack (plift p_mV) (plift p_mT) (pclsVal hc2)
    (psub (pmul (pconst 2) p_V2) p_u1_sq) (psub (pmul (pconst 2) (plift p_mV)) hu1)
    ((plt p_vcls (pconst 2)).ite (psub (pmul (pconst 3) p_m2) es)
      (padd (pmul (pconst 3) p_m2) (pmul (pconst 2) es)))
    ((plt p_vcls (pconst 2)).ite
      (psub (pmul (pconst 3) (plift p_mT)) (padd he (pconst 1)))
      (padd (pmul (pconst 3) (plift p_mT)) (pmul (pconst 2) (padd he (pconst 1))))) hdt)).of_eq
    fun p ↦ by dsimp [qIu, qI]; split_ifs <;> simp_all
private lemma p_ite_vc0 (a b : ℕ) :
    ComputableInPolyTime satIdxEnc unaryUnit (fun p ↦ if vcF p.1 p.2 = 0 then a else b) :=
  ((peq p_vcls (pconst 0)).ite (pconst a) (pconst b)).of_eq fun p ↦ by split_ifs <;> simp_all
private lemma p_vC :
    ComputableInPolyTime satIdxEnc (id : List Bool → List Bool)
      (fun p ↦ (vC p.1 p.2).flatMap encodeUnaryNat) := by
  have ht := papp (papp (papp (papp (papp (p_p0 (p_ite_vc0 0 1)) (p_p0 (p_ite_vc0 2 0)))
    (p_pD p_ve_e0 p_ve_e1 (p_ite_vc0 2 0))) (p_qI p_ve_e2 (p_ite_vc0 2 4)))
    (p_qI p_ve_e0 (p_ite_vc0 2 4))) (p_qI p_ve_e0 (p_ite_vc0 0 5))
  have hf := papp (papp (papp (p_p0 (p_ite_vc0 0 3)) (p_p0 (pconst 2)))
    (p_qI p_ve_e0 (pconst 2))) (p_qI p_ve_e1 (pconst 2))
  refine (p_ve_flag.ite ht hf).of_eq fun p ↦ by
    dsimp [vC]; cases (vEI p.1 p.2).1 <;> simp [List.append_assoc]

/-- Deterministic polynomial-time computability of `threeSATToRestrictedThreePartition` from
`encodeThreeSAT` to `encodeRestrictedThreePartition`. -/
theorem computableInPolyTime_threeSATToRestrictedThreePartition :
    ComputableInPolyTime encodeThreeSAT encodeRestrictedThreePartition
      threeSATToRestrictedThreePartition := by
  have hbody := papp (papp (pencNat (pmul (pconst 12) p_mT)) (p_mT.build_flatMap_bool p_lC))
    (p_mV.build_flatMap_bool p_vC)
  refine ((peq computableInPolyTime_numClauses_threeSAT (pconst 0)).ite
    (pconst (encodeRestrictedThreePartition [10, 12, 17])) hbody).of_encode_eq fun Φ ↦ ?_
  have hflat : ∀ (L : List ℕ) (f : ℕ → List ℕ),
      (L.flatMap f).flatMap encodeUnaryNat = L.flatMap (fun i ↦ (f i).flatMap encodeUnaryNat) := by
    intro L f; induction L with
    | nil => rfl
    | cons a L ih => simp only [List.flatMap_cons, List.flatMap_append, ih]
  by_cases hm0 : Φ.clauses.length = 0
  · rw [xs_eq]; simp [hm0]
  · rw [encodeRestrictedThreePartition_def, List.flatMap_cons, xs_len (Nat.pos_of_ne_zero hm0),
      xs_eq]
    simp only [hm0, ↓reduceIte, decide_false, Bool.false_eq_true, List.flatMap_append, hflat,
      List.append_assoc]

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`restrictedThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_restrictedThreePartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeRestrictedThreePartition
      threeSATLanguage restrictedThreePartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToRestrictedThreePartition, computableInPolyTime_threeSATToRestrictedThreePartition,
     fun Φ ↦ (threeSATToRestrictedThreePartition_mem_iff Φ).symm⟩

/-- `restrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeRestrictedThreePartition`. -/
theorem restrictedThreePartitionLanguage_isNPHard :
    IsNPHard encodeRestrictedThreePartition restrictedThreePartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_restrictedThreePartition

/-- `restrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeRestrictedThreePartition`. -/
theorem restrictedThreePartitionLanguage_isNPComplete :
    IsNPComplete encodeRestrictedThreePartition restrictedThreePartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible restrictedThreePartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_restrictedThreePartition

/-- $\mathrm{P} = \mathrm{NP}$ collapse characterization for `restrictedThreePartitionLanguage`. -/
theorem inP_restrictedThreePartitionLanguage_iff_eq :
    InP encodeRestrictedThreePartition restrictedThreePartitionLanguage ↔
      {S : Set (List ℕ) | InP encodeRestrictedThreePartition S} =
        {S : Set (List ℕ) | InNP encodeRestrictedThreePartition S} :=
  restrictedThreePartitionLanguage_isNPComplete.inP_iff_eq

/-- Polynomial-time many-one reduction from `threeSATLanguage` to
`fourRestrictedThreePartitionLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeRestrictedThreePartition
      threeSATLanguage fourRestrictedThreePartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_restrictedThreePartition.trans
    polyTimeManyOneReducible_restrictedThreePartition_fourRestricted

/-- `fourRestrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeRestrictedThreePartition`. -/
theorem fourRestrictedThreePartitionLanguage_isNPHard :
    IsNPHard encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition

/-- `fourRestrictedThreePartitionLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeRestrictedThreePartition`. -/
theorem fourRestrictedThreePartitionLanguage_isNPComplete :
    IsNPComplete encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible fourRestrictedThreePartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition

/-- $\mathrm{P} = \mathrm{NP}$ collapse characterization for
`fourRestrictedThreePartitionLanguage`. -/
theorem inP_fourRestrictedThreePartitionLanguage_iff_eq :
    InP encodeRestrictedThreePartition fourRestrictedThreePartitionLanguage ↔
      {S : Set (List ℕ) | InP encodeRestrictedThreePartition S} =
        {S : Set (List ℕ) | InNP encodeRestrictedThreePartition S} :=
  fourRestrictedThreePartitionLanguage_isNPComplete.inP_iff_eq

end Computability

