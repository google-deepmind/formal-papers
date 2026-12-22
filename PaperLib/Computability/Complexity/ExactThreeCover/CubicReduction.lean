module

public import PaperLib.Computability.Complexity.ExactThreeCover.CubicGadget

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

/-!
# Unconditional $\mathrm{NP}$-Completeness of Cubic X3C

Establishes equisatisfiability (`Computability.threeSATToCubicX3C_mem_iff`,
`Computability.threeSATToCubicX3C_mem_nonEmpty_iff`) and deterministic polynomial-time
computability (`Computability.computableInPolyTime_threeSATToCubicX3C`) of the Moore–Robson
reduction `Computability.threeSATToCubicX3C` (Moore and Robson 2001, *Discrete & Comput. Geom.*
26(4), 573–590, §3), yielding unconditional $\mathrm{NP}$-completeness of both
`Computability.cubicX3CLanguage` and `Computability.cubicX3CNonEmptyLanguage` under
`Computability.encodeExactThreeCover`.

## Main declarations

- **Equisatisfiability**: `Computability.threeSATToCubicX3C_mem_iff`,
  `Computability.threeSATToCubicX3C_mem_nonEmpty_iff`.
- **Polynomial-time reduction & $\mathrm{NP}$-completeness**:
  `Computability.computableInPolyTime_threeSATToCubicX3C`,
  `Computability.polyTimeManyOneReducible_threeSAT_cubicX3C`,
  `Computability.polyTimeManyOneReducible_threeSAT_cubicX3CNonEmpty`,
  `Computability.cubicX3CLanguage_isNPHard`,
  `Computability.cubicX3CNonEmptyLanguage_isNPHard`,
  `Computability.cubicX3CLanguage_isNPComplete`,
  `Computability.cubicX3CNonEmptyLanguage_isNPComplete`.
-/

public section

namespace Computability

open CubicX3CGadget

private lemma mul_add_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha)

private lemma add_mul_div_mod_lt {i q B : ℕ} (hq : q < B) :
    (i * B + q) / B = i ∧ (i * B + q) % B = q :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hq),
        Nat.div_eq_of_lt hq, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]⟩

/-! ### Section 1: Equisatisfiability (`threeSATToCubicX3C_mem_iff`) -/

private def satSlot (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (j : ℕ) : ℕ :=
  if hj : j < Φ.clauses.length then
    if τ ⟨clauseSlotVar Φ j 0, clauseSlotVar_lt hj 0⟩ = clauseSlotPol Φ j 0 then 0
    else if τ ⟨clauseSlotVar Φ j 1, clauseSlotVar_lt hj 1⟩ = clauseSlotPol Φ j 1 then 1
    else 2
  else 0

private lemma satSlot_spec {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool} {j : ℕ}
    (hj : j < Φ.clauses.length) (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    satSlot Φ τ j < 3 ∧
      τ ⟨clauseSlotVar Φ j (satSlot Φ τ j), clauseSlotVar_lt hj _⟩ =
        clauseSlotPol Φ j (satSlot Φ τ j) := by
  rw [ThreeSATClause.satisfies_iff] at hsat
  unfold satSlot; simp only [hj, ↓reduceDIte]
  split_ifs with h0 h1
  · exact ⟨by omega, h0⟩
  · exact ⟨by omega, h1⟩
  · refine ⟨by omega, ?_⟩
    rcases hsat with h | h | h
    · exact absurd (by simpa [clauseSlotVar_zero, clauseSlotPol_zero, hj] using h) h0
    · exact absurd (by simpa [clauseSlotVar_one, clauseSlotPol_one, hj] using h) h1
    · simpa [clauseSlotVar_two, clauseSlotPol_two, hj] using h

private lemma litEq_of_eq {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool} {j r₁ r₂ : ℕ}
    (hj : j < Φ.clauses.length) (hr : r₁ = r₂)
    (h : τ ⟨clauseSlotVar Φ j r₂, clauseSlotVar_lt hj r₂⟩ = clauseSlotPol Φ j r₂) :
    τ ⟨clauseSlotVar Φ j r₁, clauseSlotVar_lt hj r₁⟩ = clauseSlotPol Φ j r₁ := by
  subst hr; exact h

private def litMatches (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (k : ℕ) : Bool :=
  if hj : k / 3 < Φ.clauses.length then
    decide (τ ⟨clauseSlotVar Φ (k / 3) (k % 3), clauseSlotVar_lt hj (k % 3)⟩ =
      clauseSlotPol Φ (k / 3) (k % 3))
  else false

private lemma litMatches_of_lt {Φ : ThreeSATInstance} {τ : Fin Φ.numVars → Bool} {k : ℕ}
    (hk : k < 3 * Φ.clauses.length) :
    litMatches Φ τ k =
      decide (τ ⟨clauseSlotVar Φ (k / 3) (k % 3),
        clauseSlotVar_lt (Nat.div_lt_of_lt_mul hk) (k % 3)⟩ =
          clauseSlotPol Φ (k / 3) (k % 3)) := by
  unfold litMatches; simp only [Nat.div_lt_of_lt_mul hk, ↓reduceDIte]

private def inSol (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (idx : ℕ) : Bool :=
  let m := Φ.clauses.length; let n := Φ.numVars
  if idx < offX m then
    let k' := idx / 10; let t := idx % 10; let k := k' % (3 * m)
    let sat := decide (k % 3 = satSlot Φ τ (k / 3)); let lit := litMatches Φ τ k
    if t < 3 then sat else if t = 3 then !sat else if t < 7 then !sat && lit
    else if t < 9 then sat || !lit else !lit
  else if idx < offUnit n m then
    let p := idx - offX m; let i := (p / 2) / (18 * m); let b := p % 2
    if hi : i < n then (if b = 0 then τ ⟨i, hi⟩ else !(τ ⟨i, hi⟩)) else false
  else decide ((idx - offUnit n m) % 11 < 3)

private lemma inSol_core (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {k' t : ℕ}
    (hk' : k' < 6 * Φ.clauses.length) (ht : t < 10) :
    let k := k' % (3 * Φ.clauses.length)
    let sat := decide (k % 3 = satSlot Φ τ (k / 3)); let lit := litMatches Φ τ k
    inSol Φ τ (10 * k' + t) = (if t < 3 then sat else if t = 3 then !sat
      else if t < 7 then !sat && lit else if t < 9 then sat || !lit else !lit) := by
  have hlt : 10 * k' + t < offX Φ.clauses.length := by rw [offX_def]; omega
  unfold inSol
  simp only [hlt, ↓reduceIte, show (10 * k' + t) / 10 = k' by omega,
    show (10 * k' + t) % 10 = t by omega]

private lemma inSol_core_lt3 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {h k t : ℕ}
    (hh : h < 2) (hk : k < 3 * Φ.clauses.length) (ht : t < 3) :
    inSol Φ τ (10 * (h * (3 * Φ.clauses.length) + k) + t) =
      decide (k % 3 = satSlot Φ τ (k / 3)) := by
  rw [inSol_core Φ τ (by have := mul_add_lt hh hk; omega) (by omega), ite_eq_left ht,
    (add_mul_div_mod_lt (i := h) hk).right]

private lemma inSol_core_3 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {h k : ℕ}
    (hh : h < 2) (hk : k < 3 * Φ.clauses.length) :
    inSol Φ τ (10 * (h * (3 * Φ.clauses.length) + k) + 3) =
      !(decide (k % 3 = satSlot Φ τ (k / 3))) := by
  rw [inSol_core Φ τ (by have := mul_add_lt hh hk; omega) (by omega)]
  simp only [show ¬(3 < 3) by decide, ↓reduceIte, (add_mul_div_mod_lt (i := h) hk).right]

private lemma inSol_core_46 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {h k t : ℕ}
    (hh : h < 2) (hk : k < 3 * Φ.clauses.length) (ht1 : 3 < t) (ht2 : t < 7) :
    inSol Φ τ (10 * (h * (3 * Φ.clauses.length) + k) + t) =
      (!(decide (k % 3 = satSlot Φ τ (k / 3))) && litMatches Φ τ k) := by
  rw [inSol_core Φ τ (by have := mul_add_lt hh hk; omega) (by omega)]
  simp only [show ¬(t < 3) by omega, show t ≠ 3 by omega, ht2, ↓reduceIte,
    (add_mul_div_mod_lt (i := h) hk).right]

private lemma inSol_core_78 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {h k t : ℕ}
    (hh : h < 2) (hk : k < 3 * Φ.clauses.length) (ht1 : 6 < t) (ht2 : t < 9) :
    inSol Φ τ (10 * (h * (3 * Φ.clauses.length) + k) + t) =
      (decide (k % 3 = satSlot Φ τ (k / 3)) || !(litMatches Φ τ k)) := by
  rw [inSol_core Φ τ (by have := mul_add_lt hh hk; omega) (by omega)]
  simp only [show ¬(t < 3) by omega, show t ≠ 3 by omega, show ¬(t < 7) by omega,
    ht2, ↓reduceIte, (add_mul_div_mod_lt (i := h) hk).right]

private lemma inSol_core_9 (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {k' : ℕ}
    (hk' : k' < 6 * Φ.clauses.length) :
    inSol Φ τ (10 * k' + 9) = !(litMatches Φ τ (k' % (3 * Φ.clauses.length))) := by
  rw [inSol_core Φ τ hk' (by omega)]
  simp only [show ¬(9 < 3) by decide, show (9 : ℕ) ≠ 3 by decide,
    show ¬(9 < 7) by decide, show ¬(9 < 9) by decide, ↓reduceIte]

private lemma inSol_x (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    {i q b : ℕ} (hi : i < Φ.numVars) (hq : q < 18 * Φ.clauses.length) (hb : b < 2) :
    inSol Φ τ (xIdx Φ.clauses.length i q b) = (if b = 0 then τ ⟨i, hi⟩ else !(τ ⟨i, hi⟩)) := by
  have h1 : ¬(xIdx Φ.clauses.length i q b < offX Φ.clauses.length) := by rw [xIdx_def]; omega
  have h2 : xIdx Φ.clauses.length i q b < offUnit Φ.numVars Φ.clauses.length := by
    have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this
    rw [xIdx_def, offX_def, offUnit_def]; omega
  unfold inSol
  simp only [h1, h2, show xIdx Φ.clauses.length i q b - offX Φ.clauses.length =
    2 * (i * (18 * Φ.clauses.length) + q) + b by rw [xIdx_def]; omega,
    show (2 * (i * (18 * Φ.clauses.length) + q) + b) / 2 =
    i * (18 * Φ.clauses.length) + q by omega,
    show (2 * (i * (18 * Φ.clauses.length) + q) + b) % 2 = b by omega,
    (add_mul_div_mod_lt (i := i) hq).left, hi, ↓reduceIte, ↓reduceDIte]

private lemma inSol_unit (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) {s r : ℕ} (hr : r < 11) :
    inSol Φ τ (offUnit Φ.numVars Φ.clauses.length + (11 * s + r)) = decide (r < 3) := by
  unfold inSol
  simp only [show ¬(offUnit Φ.numVars Φ.clauses.length + (11 * s + r) <
      offX Φ.clauses.length) by rw [offUnit_def, offX_def]; omega,
    show ¬(offUnit Φ.numVars Φ.clauses.length + (11 * s + r) <
      offUnit Φ.numVars Φ.clauses.length) by omega, Nat.add_sub_cancel_left,
    show (11 * s + r) % 11 = r by omega, ↓reduceIte]

private lemma inSol_supply (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (p : ℕ) :
    inSol Φ τ (supplyZOwner Φ.numVars Φ.clauses.length p) = false := by
  rw [supplyZOwner_def, inSol_unit Φ τ (by omega)]; exact decide_eq_false (by omega)

private lemma bool_t2_cases (bSat tval pol : Bool) (himp : bSat = true → tval = pol) :
    (bSat = true ∧ (!bSat && decide (tval = pol)) = false ∧
      (if (if pol then 1 else 0) = 0 then tval else !tval) = false) ∨
    (bSat = false ∧ (!bSat && decide (tval = pol)) = true ∧
      (if (if pol then 1 else 0) = 0 then tval else !tval) = false) ∨
    (bSat = false ∧ (!bSat && decide (tval = pol)) = false ∧
      (if (if pol then 1 else 0) = 0 then tval else !tval) = true) := by
  cases bSat <;> cases tval <;> cases pol <;> simp_all

private lemma bool_z_cases (a b : Bool) :
    ((!a && b) = true ∧ (a || !b) = false ∧ false = false) ∨
    ((!a && b) = false ∧ (a || !b) = true ∧ false = false) ∨
    ((!a && b) = false ∧ (a || !b) = false ∧ false = true) := by
  cases a <;> cases b <;> decide

private lemma inSol_witness_unique {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {τ : Fin Φ.numVars → Bool} (hsat : ∀ c ∈ Φ.clauses, c.Satisfies τ)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length)) :
    let w := clauseWitnessIndices Φ x.val
    (inSol Φ τ w.fst = true ∧ inSol Φ τ w.snd.fst = false ∧ inSol Φ τ w.snd.snd = false) ∨
    (inSol Φ τ w.fst = false ∧ inSol Φ τ w.snd.fst = true ∧ inSol Φ τ w.snd.snd = false) ∨
    (inSol Φ τ w.fst = false ∧ inSol Φ τ w.snd.fst = false ∧ inSol Φ τ w.snd.snd = true) := by
  refine cubicElt_cases hm x.isLt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h hh c hc k hk hx
    let q := 3 * (h * (3 * Φ.clauses.length) + k) + c
    let v := clauseSlotVar Φ (k / 3) (k % 3)
    have hj : k / 3 < Φ.clauses.length := Nat.div_lt_of_lt_mul hk
    have hv : v < Φ.numVars := clauseSlotVar_lt hj (k % 3)
    have hq : q < 18 * Φ.clauses.length := by have := mul_add_lt hh hk; dsimp only [q]; omega
    dsimp only; rw [hx, cw_clT2 Φ hh hc hk, inSol_core_lt3 Φ τ hh hk hc,
      inSol_core_46 Φ τ hh hk (by omega) (by omega), litMatches_of_lt hk,
      inSol_x Φ τ hv hq (by split_ifs <;> omega)]
    exact bool_t2_cases (decide (k % 3 = satSlot Φ τ (k / 3)))
      (τ ⟨v, hv⟩) (clauseSlotPol Φ (k / 3) (k % 3)) fun hreq ↦ by
        rw [decide_eq_true_eq] at hreq
        exact litEq_of_eq hj hreq (satSlot_spec hj (hsat _ (List.getElem_mem hj))).right
  · intro h hh c hc j hj hx
    dsimp only; rw [hx, cw_clT3 Φ hh hc hj,
      inSol_core_lt3 Φ τ hh (by omega : 3 * j < 3 * Φ.clauses.length) hc,
      inSol_core_lt3 Φ τ hh (by omega : 3 * j + 1 < 3 * Φ.clauses.length) hc,
      inSol_core_lt3 Φ τ hh (by omega : 3 * j + 2 < 3 * Φ.clauses.length) hc, Nat.mul_comm 3 j]
    simp only [(add_mul_div_mod_lt (i := j) (by omega : 1 < 3)).left,
      (add_mul_div_mod_lt (i := j) (by omega : 1 < 3)).right,
      (add_mul_div_mod_lt (i := j) (by omega : 2 < 3)).left,
      (add_mul_div_mod_lt (i := j) (by omega : 2 < 3)).right]
    have hss := (satSlot_spec hj (hsat _ (List.getElem_mem hj))).left
    rcases (by omega : satSlot Φ τ j = 0 ∨ satSlot Φ τ j = 1 ∨ satSlot Φ τ j = 2) with
      h0 | h0 | h0 <;> simp [h0]
  · intro i hi q hq hx
    dsimp only; rw [hx, cw_clA Φ hi hq, inSol_x Φ τ hi hq (by omega),
      inSol_x Φ τ hi hq (by omega), inSol_supply]; cases τ ⟨i, hi⟩ <;> simp
  · intro i hi q hq hx
    dsimp only; rw [hx, cw_clB Φ hi hq, inSol_x Φ τ hi (qNext_lt hm) (by omega),
      inSol_x Φ τ hi hq (by omega), inSol_supply]; cases τ ⟨i, hi⟩ <;> simp
  · intro i hi q hq hx
    dsimp only; rw [hx, cw_clUD Φ hi hq]
    let k' := q / 3; let k := k' % (3 * Φ.clauses.length)
    by_cases hiv : i ≠ clauseSlotVar Φ (k / 3) (k % 3)
    · rw [ite_eq_left hiv, inSol_x Φ τ hi hq (by omega), inSol_x Φ τ hi hq (by omega), inSol_supply]
      cases τ ⟨i, hi⟩ <;> simp
    · rw [ite_eq_right hiv]
      have hk : k < 3 * Φ.clauses.length := Nat.mod_lt _ (by omega)
      have hj : k / 3 < Φ.clauses.length := Nat.div_lt_of_lt_mul hk
      rw [inSol_core_9 Φ τ (by omega), litMatches_of_lt hk,
        inSol_x Φ τ hi hq (by split_ifs <;> omega), inSol_supply,
        show (⟨i, hi⟩ : Fin Φ.numVars) = ⟨clauseSlotVar Φ (k / 3) (k % 3),
          clauseSlotVar_lt hj (k % 3)⟩ from Fin.ext (not_not.mp hiv)]
      cases clauseSlotPol Φ (k / 3) (k % 3) <;>
        cases τ ⟨clauseSlotVar Φ (k / 3) (k % 3), clauseSlotVar_lt hj (k % 3)⟩ <;> simp
  · intro blk hblk h hh c hc k hk hx
    dsimp only; rw [hx, cw_coreZ Φ hblk hh hc hk]
    rcases (by omega : blk = 0 ∨ blk = 1 ∨ blk = 2) with rfl | rfl | rfl
    · rw [ite_eq_left rfl, inSol_core_lt3 Φ τ hh hk hc, inSol_core_3 Φ τ hh hk, inSol_supply]
      cases decide (k % 3 = satSlot Φ τ (k / 3)) <;> decide
    · rw [ite_eq_right (by omega), ite_eq_left rfl, inSol_core_46 Φ τ hh hk (by omega) (by omega),
        inSol_core_78 Φ τ hh hk (by omega) (by omega), inSol_supply]; exact bool_z_cases _ _
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        inSol_core_46 Φ τ hh hk (by omega) (by omega),
        inSol_core_78 Φ τ hh hk (by omega) (by omega), inSol_supply]; exact bool_z_cases _ _
  · intro s _ t ht hx
    obtain ⟨hu0, _, hr1, _, hr2, _, _, _, hrow, _⟩ := unitRow_mem Φ.numVars Φ.clauses.length s t ht
    dsimp only; rw [hx, cw_unit Φ ht, hrow, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
      inSol_unit Φ τ (by omega), inSol_unit Φ τ hr1, inSol_unit Φ τ hr2]
    left; simp [hu0, show ¬((unitRow 0 t).snd.fst < 3) by omega,
      show ¬((unitRow 0 t).snd.snd < 3) by omega]

private lemma unique_of_inSol_cases {P : ℕ → Bool} {a b c x y : ℕ}
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (hpx : P x = true) (hpy : P y = true)
    (huniq : (P a = true ∧ P b = false ∧ P c = false) ∨
      (P a = false ∧ P b = true ∧ P c = false) ∨
      (P a = false ∧ P b = false ∧ P c = true)) : x = y := by
  rcases huniq with ⟨t0, f1, f2⟩ | ⟨f0, t1, f2⟩ | ⟨f0, f1, t2⟩ <;>
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp_all)

private lemma threeSATToCubicX3C_sat_imp_cov {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hsat : Φ.IsSatisfiable) :
    (⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩ :
      ExactThreeCoverInstance).HasExactCover := by
  obtain ⟨τ, hτ⟩ := (ThreeSATInstance.isSatisfiable_iff).mp hsat
  let N := cubicNumElts Φ.numVars Φ.clauses.length; let T := cubicTriples Φ
  let C : Finset (Finset (Fin N)) :=
    (Finset.univ.filter fun j : Fin T.length ↦ inSol Φ τ j.val = true).image
      fun j ↦ (T[j.val]'j.isLt).toFinset N
  refine ⟨C, fun S hS ↦ ?_, fun x ↦ ?_⟩
  · rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
    exact ExactThreeCoverInstance.mem_collection_iff.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩
  · obtain ⟨h0, h1, h2, _, _, _, hm0, hm1, hm2⟩ := clauseWitnessIndices_spec hm x
    have huniq := inSol_witness_unique hm hτ x; dsimp only at huniq
    have hiff := (cubicTriples_isCubic_and_iff hm).right x
    have hcov (j0 : ℕ) (hj0 : j0 < T.length) (hin : inSol Φ τ j0 = true)
        (hmem : x ∈ (T[j0]'hj0).toFinset N) : ∃! S ∈ C, x ∈ S :=
      ⟨(T[j0]'hj0).toFinset N,
        ⟨Finset.mem_image.mpr ⟨⟨j0, hj0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, rfl⟩,
         hmem⟩, fun S ⟨hSC, hxS⟩ ↦ by
          rcases Finset.mem_image.mp hSC with ⟨j', hj', rfl⟩
          have hj_eq : j' = ⟨j0, hj0⟩ := Fin.ext <| unique_of_inSol_cases (P := inSol Φ τ)
            ((hiff j').mp hxS) ((hiff ⟨j0, hj0⟩).mp hmem) (Finset.mem_filter.mp hj').right hin huniq
          subst hj_eq; rfl⟩
    rcases huniq with ⟨t0, _, _⟩ | ⟨_, t1, _⟩ | ⟨_, _, t2⟩
    · exact hcov _ h0 t0 hm0
    · exact hcov _ h1 t1 hm1
    · exact hcov _ h2 t2 hm2

private def inC (Φ : ThreeSATInstance)
    (C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))) (j : ℕ) : Bool :=
  if hj : j < (cubicTriples Φ).length then
    decide (((cubicTriples Φ)[j]'hj).toFinset (cubicNumElts Φ.numVars Φ.clauses.length) ∈ C)
  else false

private lemma inC_or {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))}
    (hC : ExactThreeCoverInstance.IsExactCover ⟨_, cubicTriples Φ⟩ C)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length)) :
    let w := clauseWitnessIndices Φ x.val
    inC Φ C w.fst = true ∨ inC Φ C w.snd.fst = true ∨ inC Φ C w.snd.snd = true := by
  obtain ⟨hCsub, huniq⟩ := hC; obtain ⟨S, ⟨hSC, hxS⟩, _⟩ := huniq x
  obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hCsub hSC)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hin : inC Φ C j = true := by
    unfold inC; simp only [hj, ↓reduceDIte, decide_eq_true_eq]; exact hSC
  rcases ((cubicTriples_isCubic_and_iff hm).right x ⟨j, hj⟩).mp hxS with h | h | h <;>
    simp [← h, hin]

private lemma inC_kill {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))}
    (hC : ExactThreeCoverInstance.IsExactCover ⟨_, cubicTriples Φ⟩ C)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (cubicTriples Φ).length) (hj₂ : j₂ < (cubicTriples Φ).length)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length))
    (hx₁ : x ∈ ((cubicTriples Φ)[j₁]'hj₁).toFinset (cubicNumElts Φ.numVars Φ.clauses.length))
    (hx₂ : x ∈ ((cubicTriples Φ)[j₂]'hj₂).toFinset (cubicNumElts Φ.numVars Φ.clauses.length))
    (h1 : inC Φ C j₁ = true) (hne : (cubicTriples Φ)[j₁]'hj₁ ≠ (cubicTriples Φ)[j₂]'hj₂) :
    inC Φ C j₂ = false := by
  by_contra h2; have h2T : inC Φ C j₂ = true := Bool.eq_true_of_not_eq_false h2
  unfold inC at h1 h2T; simp only [hj₁, hj₂, ↓reduceDIte, decide_eq_true_eq] at h1 h2T
  obtain ⟨S, _, hSu⟩ := hC.right x
  exact hne (ExactThreeCoverTriple.toFinset_injOn_wellFormed _
    (cubicTriples_wellFormed hm _ (List.getElem_mem hj₁))
    (cubicTriples_wellFormed hm _ (List.getElem_mem hj₂))
    ((hSu _ ⟨h1, hx₁⟩).trans (hSu _ ⟨h2T, hx₂⟩).symm))

private lemma inC_unit_false {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))}
    (hC : ExactThreeCoverInstance.IsExactCover ⟨_, cubicTriples Φ⟩ C)
    {s : ℕ} (hs : s < cubicUnits Φ.numVars Φ.clauses.length) :
    ∀ rem < 6, inC Φ C (offUnit Φ.numVars Φ.clauses.length + (11 * s + (5 + rem))) = false := by
  have hB := cubicBounds Φ.numVars Φ.clauses.length; have hlen := cubicTriples_length Φ
  have hcb : ∀ k < 9, cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k <
      cubicNumElts Φ.numVars Φ.clauses.length := fun k hk ↦ by
    rw [cubicNumElts_def]
    have := Nat.mul_le_mul_left 9 (by omega : s + 1 ≤ cubicUnits Φ.numVars Φ.clauses.length); omega
  have hvB : ∀ r < 11, offUnit Φ.numVars Φ.clauses.length + 11 * s + r <
      (cubicTriples Φ).length := fun r hr ↦ by
    have := mul_add_lt hs hr; have := hB.right.right.right.left; omega
  have hget (r : ℕ) (hr : r < 11) :
      (cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length + 11 * s + r]'(hvB r hr) =
      (unitVarTriples Φ.numVars Φ.clauses.length s)[r]'hr := by
    simpa only [Nat.add_assoc] using
      getElem_unit hs hr (by rw [← Nat.add_assoc]; exact hvB r hr)
  have orU (t : ℕ) (ht : t < 9) :
      inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + (unitRow 0 t).fst) = true ∨
      inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + (unitRow 0 t).snd.fst) = true ∨
      inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + (unitRow 0 t).snd.snd) = true := by
    have hor := inC_or hm hC ⟨cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + t, hcb t ht⟩
    obtain ⟨_, _, _, _, _, _, _, _, hrow, _⟩ := unitRow_mem Φ.numVars Φ.clauses.length s t ht
    rw [cw_unit Φ ht, hrow] at hor; exact hor
  have killU (r₁ r₂ k : ℕ)
      (h1 : inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + r₁) = true)
      (hr1 : r₁ < 11 := by omega) (hr2 : r₂ < 11 := by omega) (hk : k < 9 := by omega)
      (m1 : let t := (unitVarTriples Φ.numVars Φ.clauses.length s)[r₁]'hr1
            cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k = t.a₁ ∨
            cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k = t.a₂ ∨
            cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k = t.a₃ := by
        simp only [unitVarTriples_def, List.getElem_cons_succ, List.getElem_cons_zero,
          or_true, true_or])
      (m2 : let t := (unitVarTriples Φ.numVars Φ.clauses.length s)[r₂]'hr2
            cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k = t.a₁ ∨
            cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k = t.a₂ ∨
            cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k = t.a₃ := by
        simp only [unitVarTriples_def, List.getElem_cons_succ, List.getElem_cons_zero,
          or_true, true_or])
      (hne : (unitVarTriples Φ.numVars Φ.clauses.length s)[r₁]'hr1 ≠
        (unitVarTriples Φ.numVars Φ.clauses.length s)[r₂]'hr2 := by
        simp only [unitVarTriples_def, List.getElem_cons_succ, List.getElem_cons_zero,
          ne_eq, ExactThreeCoverTriple.mk.injEq]; omega) :
      inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + r₂) = false :=
    inC_kill hm hC (hvB r₁ hr1) (hvB r₂ hr2)
      ⟨cubicSupBase Φ.numVars Φ.clauses.length + 9 * s + k, hcb k hk⟩
      (by rw [hget r₁ hr1]; exact mem_fin_of_coords m1)
      (by rw [hget r₂ hr2]; exact mem_fin_of_coords m2)
      h1 (by rw [hget r₁ hr1, hget r₂ hr2]; exact hne)
  have h3F : inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + 3) = false := by
    by_contra h3n; have h3T := Bool.eq_true_of_not_eq_false h3n
    have h0F : inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s) = false := by
      simpa only [Nat.add_zero] using killU 3 0 3 h3T
    have h1F := killU 3 1 4 h3T; have h2F := killU 3 2 5 h3T
    have o0 := orU 0 (by omega); have o1 := orU 1 (by omega); have o2 := orU 2 (by omega)
    simp only [unitRow_def, ite_true, ite_false, show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Nat.add_zero, h0F, h1F, h2F,
      Bool.false_eq_true, false_or] at o0 o1 o2
    rcases o0 with h5 | h6
    · have := killU 5 6 0 h5; have := killU 5 7 1 h5; simp_all
    · rcases o1 with h5 | h7
      · have := killU 5 6 0 h5; simp_all
      · have := killU 6 7 2 h6; simp_all
  have h4F : inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + 4) = false := by
    by_contra h4n; have h4T := Bool.eq_true_of_not_eq_false h4n
    have heq : (cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length + 11 * s + 4]'(hvB 4 (by omega))
        = (cubicTriples Φ)[offUnit Φ.numVars Φ.clauses.length + 11 * s + 3]'(hvB 3 (by omega)) := by
      rw [hget 4 (by omega), hget 3 (by omega)]; rfl
    have h3T : inC Φ C (offUnit Φ.numVars Φ.clauses.length + 11 * s + 3) = true := by
      unfold inC at h4T ⊢; simp only [hvB 4 (by omega), hvB 3 (by omega), ↓reduceDIte,
        decide_eq_true_eq] at h4T ⊢; rwa [← heq]
    exact absurd h3T (by simp [h3F])
  have o3 := orU 3 (by omega); have o4 := orU 4 (by omega)
  simp only [unitRow_def, ite_true, ite_false, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide,
    show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
    Nat.add_zero, h3F, h4F, Bool.false_eq_true, or_false] at o3 o4
  intro rem hrem; rw [← Nat.add_assoc]
  match rem, hrem with
  | 0, _ => exact killU 0 5 0 o3
  | 1, _ => exact killU 0 6 0 o3
  | 2, _ => exact killU 1 7 1 o4
  | 3, _ => exact killU 0 8 6 o3
  | 4, _ => exact killU 0 9 6 o3
  | 5, _ => exact killU 1 10 7 o4

private lemma inC_supply_false {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))}
    (hC : ExactThreeCoverInstance.IsExactCover ⟨_, cubicTriples Φ⟩ C)
    {p : ℕ} (hp : p < cubicK Φ.numVars Φ.clauses.length) :
    inC Φ C (supplyZOwner Φ.numVars Φ.clauses.length p) = false := by
  have hK6 := (cubicBounds Φ.numVars Φ.clauses.length).1
  rw [supplyZOwner_def]
  exact inC_unit_false hm hC (by omega) (p % 6) (Nat.mod_lt _ (by omega))

private lemma inC_xor {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))}
    (hC : ExactThreeCoverInstance.IsExactCover ⟨_, cubicTriples Φ⟩ C)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (cubicTriples Φ).length) (hj₂ : j₂ < (cubicTriples Φ).length)
    (x : Fin (cubicNumElts Φ.numVars Φ.clauses.length))
    (hx₁ : x ∈ ((cubicTriples Φ)[j₁]'hj₁).toFinset _)
    (hx₂ : x ∈ ((cubicTriples Φ)[j₂]'hj₂).toFinset _)
    (hor : inC Φ C j₁ = true ∨ inC Φ C j₂ = true)
    (hne : (cubicTriples Φ)[j₁]'hj₁ ≠ (cubicTriples Φ)[j₂]'hj₂) :
    inC Φ C j₂ = !(inC Φ C j₁) := by
  rcases hor with h1 | h2
  · rw [h1, Bool.not_true]; exact inC_kill hm hC hj₁ hj₂ x hx₁ hx₂ h1 hne
  · rw [h2, inC_kill hm hC hj₂ hj₁ x hx₂ hx₁ h2 hne.symm]; rfl

private lemma inC_xPair_cycle {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    {C : Finset (Finset (Fin (cubicNumElts Φ.numVars Φ.clauses.length)))}
    (hC : ExactThreeCoverInstance.IsExactCover ⟨_, cubicTriples Φ⟩ C)
    {i : ℕ} (hi : i < Φ.numVars) :
    (∀ q < 18 * Φ.clauses.length,
      inC Φ C (xIdx Φ.clauses.length i q 1) = !(inC Φ C (xIdx Φ.clauses.length i q 0))) ∧
    (∀ q < 18 * Φ.clauses.length,
      inC Φ C (xIdx Φ.clauses.length i q 0) = inC Φ C (xIdx Φ.clauses.length i 0 0)) := by
  obtain ⟨_, hSB, _, _, hle1, hle2⟩ := cubicBounds Φ.numVars Φ.clauses.length
  have hstep1 : ∀ q < 18 * Φ.clauses.length,
      inC Φ C (xIdx Φ.clauses.length i q 1) = !(inC Φ C (xIdx Φ.clauses.length i q 0)) := by
    intro q hq
    have hA_lt : clA Φ.clauses.length i q < cubicNumElts Φ.numVars Φ.clauses.length := by
      have := (clA_range (n := Φ.numVars) hi hq).right; omega
    have hpK : i * (18 * Φ.clauses.length) + q < cubicK Φ.numVars Φ.clauses.length := by
      have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this
      have := hSB; rw [cubicSupBase_def] at this; omega
    have hor := inC_or hm hC ⟨clA Φ.clauses.length i q, hA_lt⟩
    rw [cw_clA Φ hi hq] at hor; dsimp only at hor; rw [inC_supply_false hm hC hpK] at hor
    have hx0 := xIdx_lt_cubicTriples hi hq (by omega : 0 < 2)
    have hx1 := xIdx_lt_cubicTriples hi hq (by omega : 1 < 2)
    exact inC_xor hm hC hx0 hx1 ⟨clA Φ.clauses.length i q, hA_lt⟩
      (by rw [getElem_xIdx hi hq (by omega)]; simp only [xPairTriples_def, List.getElem_cons_zero]
          exact mem_fin_of_coords
            ((tripleX_a Φ (i := i) hq).left.imp Eq.symm fun h ↦ Or.inl h.symm))
      (by rw [getElem_xIdx hi hq (by omega)]
          simp only [xPairTriples_def, List.getElem_cons_succ, List.getElem_cons_zero]
          exact mem_fin_of_coords
            ((tripleXBar_a Φ (i := i) hq).left.imp Eq.symm fun h ↦ Or.inl h.symm))
      (by simpa using hor) (by
        rw [getElem_xIdx hi hq (by omega), getElem_xIdx hi hq (by omega)]
        simp only [xPairTriples_def, List.getElem_cons_zero, List.getElem_cons_succ]
        obtain ⟨hd, hm'⟩ := add_mul_div_mod_lt (i := i) hq
        have := qPrev_ne hq; have := (clA_range (n := Φ.numVars) hi hq).right
        have := (clB_range (n := Φ.numVars) hi (qPrev_lt hq)).left
        have := (clB_range (n := Φ.numVars) hi hq).left
        intro heq; have ha2 := congrArg ExactThreeCoverTriple.a₂ heq
        have ha3 := congrArg ExactThreeCoverTriple.a₃ heq
        rw [tripleX_def, tripleXBar_def] at ha2 ha3; dsimp only at ha2 ha3; rw [hd, hm'] at ha2 ha3
        split_ifs at ha2 ha3 <;> dsimp only at ha2 ha3 <;> simp only [clB_def] at ha2 ha3 <;> omega)
  have hstep2 : ∀ q < 18 * Φ.clauses.length,
      inC Φ C (xIdx Φ.clauses.length i (qNext Φ.clauses.length q) 0) =
      inC Φ C (xIdx Φ.clauses.length i q 0) := by
    intro q hq; have hqN := qNext_lt (q := q) hm
    have hB_lt : clB Φ.numVars Φ.clauses.length i q < cubicNumElts Φ.numVars Φ.clauses.length := by
      have := (clB_range (n := Φ.numVars) hi hq).right; omega
    have hpK : 18 * (Φ.numVars * Φ.clauses.length) + (i * (18 * Φ.clauses.length) + q) <
        cubicK Φ.numVars Φ.clauses.length := by
      have := mul_add_lt hi hq; rw [Nat.mul_left_comm Φ.numVars 18] at this
      have := hSB; rw [cubicSupBase_def] at this; omega
    have hor := inC_or hm hC ⟨clB Φ.numVars Φ.clauses.length i q, hB_lt⟩
    rw [cw_clB Φ hi hq] at hor; dsimp only at hor; rw [inC_supply_false hm hC hpK] at hor
    have hxN := xIdx_lt_cubicTriples hi hqN (by omega : 0 < 2)
    have hx1 := xIdx_lt_cubicTriples hi hq (by omega : 1 < 2)
    have hinv := inC_xor hm hC hx1 hxN ⟨clB Φ.numVars Φ.clauses.length i q, hB_lt⟩
      (by rw [getElem_xIdx hi hq (by omega)]
          simp only [xPairTriples_def, List.getElem_cons_succ, List.getElem_cons_zero]
          exact mem_fin_of_coords
            (Or.inr ((tripleXBar_a Φ (i := i) hq).right.left.imp Eq.symm Eq.symm)))
      (by rw [getElem_xIdx hi hqN (by omega)]; simp only [xPairTriples_def, List.getElem_cons_zero]
          have htx := (tripleX_a Φ (i := i) hqN).right.left; rw [qPrev_qNext hq] at htx
          exact mem_fin_of_coords (Or.inr (htx.imp Eq.symm Eq.symm)))
      (by simpa [or_comm] using hor) (by
        rw [getElem_xIdx hi hq (by omega), getElem_xIdx hi hqN (by omega)]
        simp only [xPairTriples_def, List.getElem_cons_zero, List.getElem_cons_succ]
        obtain ⟨hdN, hmN⟩ := add_mul_div_mod_lt (i := i) hqN
        obtain ⟨hd, hm'⟩ := add_mul_div_mod_lt (i := i) hq
        have hqne := qNext_ne hq
        have hclA_ne : clA Φ.clauses.length i q ≠
            clA Φ.clauses.length i (qNext Φ.clauses.length q) := by
          simp only [clA_def]; omega
        have := (clA_range (n := Φ.numVars) hi hqN).left
        have := (clA_range (n := Φ.numVars) hi hq).left
        have hT2 {r : ℕ} (hr : r < 18 * Φ.clauses.length) :
            clT2 Φ.clauses.length (3 * (r / 3 / (3 * Φ.clauses.length)) + r % 3)
              (r / 3 % (3 * Φ.clauses.length)) < 18 * Φ.clauses.length :=
          clT2_lt (by
            have : r / 3 / (3 * Φ.clauses.length) < 2 := Nat.div_lt_of_lt_mul (by omega)
            omega) (Nat.mod_lt (r / 3) (by omega))
        have := hT2 hq; have := hT2 hqN
        intro heq; have ha1 := congrArg ExactThreeCoverTriple.a₁ heq
        have ha2 := congrArg ExactThreeCoverTriple.a₂ heq
        rw [tripleXBar_def, tripleX_def] at ha1 ha2; dsimp only at ha1 ha2
        rw [hdN, hmN, hd, hm'] at ha1 ha2
        split_ifs at ha1 ha2 <;> dsimp only at ha1 ha2 <;> omega)
    rw [hinv, hstep1 q hq, Bool.not_not]
  refine ⟨hstep1, fun q hq ↦ ?_⟩
  induction q with
  | zero => rfl
  | succ q ih => rw [← show qNext Φ.clauses.length q = q + 1 by rw [qNext_def, ite_eq_left hq],
      hstep2 q (by omega), ih (by omega)]

private lemma threeSATToCubicX3C_cov_imp_sat {Φ : ThreeSATInstance} (hm : 0 < Φ.clauses.length)
    (hcov : (⟨cubicNumElts Φ.numVars Φ.clauses.length, cubicTriples Φ⟩ :
      ExactThreeCoverInstance).HasExactCover) : Φ.IsSatisfiable := by
  obtain ⟨C, hC⟩ := hcov; let n := Φ.numVars; let m := Φ.clauses.length
  let τ : Fin n → Bool := fun i ↦ inC Φ C (xIdx m i.val 0 0)
  rw [ThreeSATInstance.isSatisfiable_iff]; refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨_, _, hX, hU, hle1, hle2⟩ := cubicBounds n m
  have hlen : (cubicTriples Φ).length = cubicNumElts n m := cubicTriples_length Φ
  have hT3_24 : clT3 Φ.clauses.length 0 j < 24 * Φ.clauses.length :=
    (clT3_range (m := Φ.clauses.length) (c := 0) (by omega) hj).right
  have hT3_N : clT3 m 0 j < cubicNumElts n m := by change clT3 Φ.clauses.length 0 j < _; omega
  have hor := inC_or hm hC ⟨clT3 m 0 j, hT3_N⟩
  rw [cw_clT3 Φ (by omega : 0 < 2) (by omega : 0 < 3) hj] at hor
  simp only [Nat.zero_mul, Nat.zero_add] at hor
  obtain ⟨r, hr, hTin⟩ : ∃ r < 3, inC Φ C (10 * (3 * j + r) + 0) = true := by
    rcases hor with h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  let k := 3 * j + r; let q := 3 * k; let v := clauseSlotVar Φ j r
  let pol := clauseSlotPol Φ j r; let b := if pol then 1 else 0
  have hk3m : k < 3 * m := by dsimp [k]; omega
  have hq : q < 18 * m := by dsimp [q]; omega
  have hv : v < n := clauseSlotVar_lt hj r
  have hb : b < 2 := by dsimp [b]; split_ifs <;> omega
  have htL : 10 * k + 0 < (cubicTriples Φ).length := by rw [offX_def] at hX; omega
  have hxL : xIdx m v q b < (cubicTriples Φ).length := xIdx_lt_cubicTriples hv hq hb
  have hT2_N : clT2 m 0 k < cubicNumElts n m := by
    have := clT2_lt (m := m) (c := 0) (by omega) hk3m; omega
  have hhit := core_c_hit Φ (h := 0) (c := 0) (k := k) (by omega) hk3m
  simp only [Nat.zero_mul, Nat.zero_add] at hhit
  have hq3 : q / 3 = k ∧ q % 3 = 0 := by simp [q]
  have hkr : k / 3 = j ∧ k % 3 = r := by
    simpa [Nat.mul_comm, k] using add_mul_div_mod_lt (i := j) hr
  have hXfalse := inC_kill hm hC htL hxL ⟨clT2 m 0 k, hT2_N⟩
    (by rw [getElem_core (by omega) (by omega) htL]
        exact mem_fin_of_coords (Or.inl hhit.left.symm))
    (by rw [getElem_xIdx hv hq hb]
        by_cases hpol : pol = true
        · have hb1 : b = 1 := by dsimp [b]; simp [hpol]
          have ha := (tripleXBar_a Φ (i := v) hq).right.right.left
            (by rw [hq3.left, Nat.mod_eq_of_lt hk3m, hkr.left, hkr.right]; exact ⟨rfl, hpol⟩)
          simp only [hb1, xPairTriples_def, List.getElem_cons_succ, List.getElem_cons_zero]
          exact mem_fin_of_coords (Or.inl (by
            rw [ha, hq3.left, hq3.right, Nat.div_eq_of_lt hk3m, Nat.mod_eq_of_lt hk3m]))
        · have hpolF : pol = false := Bool.eq_false_iff.mpr hpol
          have hb0 : b = 0 := by dsimp [b]; simp [hpol]
          have ha := (tripleX_a Φ (i := v) hq).right.right.left
            (by rw [hq3.left, Nat.mod_eq_of_lt hk3m, hkr.left, hkr.right]; exact ⟨rfl, hpolF⟩)
          simp only [hb0, xPairTriples_def, List.getElem_cons_zero]
          exact mem_fin_of_coords (Or.inl (by
            rw [ha, hq3.left, hq3.right, Nat.div_eq_of_lt hk3m, Nat.mod_eq_of_lt hk3m])))
    hTin (by
      intro heq; have ha2 := congrArg ExactThreeCoverTriple.a₂ heq
      rw [getElem_core (by omega) (by omega) htL, getElem_xIdx hv hq hb] at ha2
      have ha2' : ((coreVarTriples Φ k)[0]'(by simp [coreVarTriples_def])).a₂ =
          ((xPairTriples Φ (v * (18 * Φ.clauses.length) + q))[b]'hb).a₂ := ha2
      rw [hhit.right.right.left, hkr.left] at ha2'; simp only [Nat.mul_zero, Nat.add_zero] at ha2'
      have hq' : q < 18 * Φ.clauses.length := hq; have hv' : v < Φ.numVars := hv
      have := (clA_range (n := Φ.numVars) hv' hq').left
      have := (clB_range (n := Φ.numVars) hv' hq').left
      have := (clB_range (n := Φ.numVars) hv' (qPrev_lt hq')).left
      obtain ⟨hd, hm'⟩ := add_mul_div_mod_lt (i := v) hq'
      rcases (by omega : b = 0 ∨ b = 1) with hb0 | hb0
      · simp only [hb0, xPairTriples_def, List.getElem_cons_zero] at ha2'
        rw [tripleX_def] at ha2'; dsimp only at ha2'; rw [hd, hm'] at ha2'
        split_ifs at ha2' <;> dsimp only at ha2' <;> omega
      · simp only [hb0, xPairTriples_def, List.getElem_cons_succ, List.getElem_cons_zero] at ha2'
        rw [tripleXBar_def] at ha2'; dsimp only at ha2'; rw [hd, hm'] at ha2'
        split_ifs at ha2' <;> dsimp only at ha2' <;> omega)
  have hcyc := inC_xPair_cycle hm hC hv
  refine clause_satisfies_of_slot hj r τ ?_
  by_cases hpol : pol = true
  · have hb1 : b = 1 := by dsimp [b]; simp [hpol]
    rw [hb1, hcyc.left q hq, hcyc.right q hq] at hXfalse
    exact (by simpa [τ] using hXfalse : τ ⟨v, hv⟩ = true).trans hpol.symm
  · have hpolF : pol = false := Bool.eq_false_iff.mpr hpol
    have hb0 : b = 0 := by dsimp [b]; simp [hpol]
    rw [hb0, hcyc.right q hq] at hXfalse; exact hXfalse.trans hpolF.symm

/-- Equisatisfiability of the Moore–Robson reduction into `cubicX3CLanguage`:
`threeSATToCubicX3C Φ ∈ cubicX3CLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToCubicX3C_mem_iff (Φ : ThreeSATInstance) :
    threeSATToCubicX3C Φ ∈ cubicX3CLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_cubicX3CLanguage_iff, mem_threeSATLanguage_iff]
  refine ⟨fun ⟨_, hcov⟩ ↦ ?_, fun hsat ↦ ⟨threeSATToCubicX3C_isCubic Φ, ?_⟩⟩
  · by_cases hm : Φ.clauses.length = 0
    · rw [ThreeSATInstance.isSatisfiable_iff]
      exact ⟨fun _ ↦ false, fun c hc ↦
        absurd hc (by simp [List.eq_nil_iff_length_eq_zero.mpr hm])⟩
    · rw [threeSATToCubicX3C_of_clauses_pos hm] at hcov
      exact threeSATToCubicX3C_cov_imp_sat (Nat.pos_of_ne_zero hm) hcov
  · by_cases hm : Φ.clauses.length = 0
    · rw [threeSATToCubicX3C_of_clauses_eq_zero hm]
      exact (mem_cubicX3CNonEmptyLanguage_iff.mp yesWitnessCubicX3C_mem).2.2
    · rw [threeSATToCubicX3C_of_clauses_pos hm]
      exact threeSATToCubicX3C_sat_imp_cov (Nat.pos_of_ne_zero hm) hsat

/-- Equisatisfiability of the Moore–Robson reduction into `cubicX3CNonEmptyLanguage`:
`threeSATToCubicX3C Φ ∈ cubicX3CNonEmptyLanguage ↔ Φ ∈ threeSATLanguage`. -/
theorem threeSATToCubicX3C_mem_nonEmpty_iff (Φ : ThreeSATInstance) :
    threeSATToCubicX3C Φ ∈ cubicX3CNonEmptyLanguage ↔ Φ ∈ threeSATLanguage := by
  have hmem := threeSATToCubicX3C_mem_iff Φ
  rw [mem_cubicX3CLanguage_iff, mem_threeSATLanguage_iff] at hmem
  rw [mem_cubicX3CNonEmptyLanguage_iff, mem_threeSATLanguage_iff]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ hmem.mp ⟨h1, h2⟩,
    fun h ↦ let ⟨h1, h2⟩ := hmem.mpr h; ⟨h1, threeSATToCubicX3C_triples_pos Φ, h2⟩⟩

/-! ### Section 2: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

open PaperLib.Computability PaperLib.Computability.PolyCombinators

private def encTriple (t : ExactThreeCoverTriple) : List Bool :=
  encodeUnaryNat t.a₁ ++ (encodeUnaryNat t.a₂ ++ encodeUnaryNat t.a₃)

private lemma pencTriple {α αΓ : Type} {ea : α → List αΓ} {a b c : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a)
    (hb : ComputableInPolyTime ea unaryUnit b)
    (hc : ComputableInPolyTime ea unaryUnit c) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encTriple ⟨a x, b x, c x⟩) :=
  papp (ha.comp computableInPolyTime_encodeUnaryNat)
    (papp (hb.comp computableInPolyTime_encodeUnaryNat)
      (hc.comp computableInPolyTime_encodeUnaryNat))

private lemma pclauseSlotVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clauseSlotVar (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var))).of_eq fun x ↦ by
    rw [clauseSlotVar_def]; rcases fr x with _ | _ | r <;> rfl

private lemma pclauseSlotPol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ clauseSlotPol (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol))).of_eq fun x ↦ by
    rw [clauseSlotPol_def]; rcases fr x with _ | _ | r <;> rfl

private lemma pcoreRow :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × ℕ ↦ (coreVarTriples p.fst p.snd).flatMap encTriple) := by
  let encP := encodeProdList encodeThreeSAT unaryUnit
  have hn : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numVars) :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  have hm : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.clauses.length) :=
    pfst.comp computableInPolyTime_numClauses_threeSAT
  have hk' : ComputableInPolyTime encP unaryUnit (fun p ↦ p.2) := psnd
  have h3m := pmul (pconst 3) hm
  have hh := pdiv hk' h3m
  have hk := pmod hk' h3m
  have hk3 := pdiv hk (pconst 3)
  have hv := pclauseSlotVar pfst hk3 (pmod hk (pconst 3))
  have hnm := pmul hn hm
  have hT2 (r : ℕ) := padd (pmul (padd (pmul (pconst 3) hh) (pconst r)) h3m) hk
  have hT3 (r : ℕ) := padd (padd (pmul (pconst 18) hm)
    (pmul (padd (pmul (pconst 3) hh) (pconst r)) hm)) hk3
  have hPB (r : ℕ) := padd (padd (padd (pmul (pconst 24) hm) (pmul (pconst 54) hnm))
    (pmul (padd (pmul (pconst 3) hh) (pconst r)) h3m)) hk
  have hS1 (r : ℕ) := padd (padd (padd (pmul (pconst 42) hm) (pmul (pconst 54) hnm))
    (pmul (padd (pmul (pconst 3) hh) (pconst r)) h3m)) hk
  have hS2 (r : ℕ) := padd (padd (padd (pmul (pconst 60) hm) (pmul (pconst 54) hnm))
    (pmul (padd (pmul (pconst 3) hh) (pconst r)) h3m)) hk
  have hUD (r : ℕ) := padd (padd (padd (pmul (pconst 24) hm) (pmul (pconst 36) hnm))
    (pmul hv (pmul (pconst 18) hm))) (padd (pmul (pconst 3) hk') (pconst r))
  have h0 := pencTriple (hT2 0) (hT3 0) (hPB 0)
  have h1 := pencTriple (hT2 1) (hT3 1) (hPB 1)
  have h2 := pencTriple (hT2 2) (hT3 2) (hPB 2)
  have h3 := pencTriple (hPB 0) (hPB 1) (hPB 2)
  have h4 := pencTriple (hT2 0) (hS1 0) (hS2 0)
  have h5 := pencTriple (hT2 1) (hS1 1) (hS2 1)
  have h6 := pencTriple (hT2 2) (hS1 2) (hS2 2)
  have h7 := pencTriple (hS1 0) (hS1 1) (hS1 2)
  have h8 := pencTriple (hS2 0) (hS2 1) (hS2 2)
  have h9 := pencTriple (hUD 0) (hUD 1) (hUD 2)
  refine (papp h0 (papp h1 (papp h2 (papp h3 (papp h4 (papp h5 (papp h6
    (papp h7 (papp h8 h9))))))))).of_eq fun p ↦ ?_
  simp only [coreVarTriples_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    clT2_def, clT3_def, clPBar_def, clS1_def, clS2_def, clUD_def, add_zero]

private lemma pxPairRow :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × ℕ ↦ (xPairTriples p.fst p.snd).flatMap encTriple) := by
  let encP := encodeProdList encodeThreeSAT unaryUnit
  have hn : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numVars) :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  have hm : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.clauses.length) :=
    pfst.comp computableInPolyTime_numClauses_threeSAT
  have hidx : ComputableInPolyTime encP unaryUnit (fun p ↦ p.2) := psnd
  have h18m := pmul (pconst 18) hm
  have h3m := pmul (pconst 3) hm
  have hi := pdiv hidx h18m
  have hs := pmod hidx h18m
  have hk' := pdiv hs (pconst 3)
  have hc := pmod hs (pconst 3)
  have hh := pdiv hk' h3m
  have hk := pmod hk' h3m
  have hlV := pclauseSlotVar pfst (pdiv hk (pconst 3)) (pmod hk (pconst 3))
  have hlP := pclauseSlotPol pfst (pdiv hk (pconst 3)) (pmod hk (pconst 3))
  have hsp := ComputableInPolyTime.ite (peq hs (pconst 0)) (psub h18m (pconst 1))
    (psub hs (pconst 1))
  have hnm := pmul hn hm
  have hT2 := padd (pmul (padd (pmul (pconst 3) hh) hc) h3m) hk
  have hA := padd (padd (pmul (pconst 24) hm) (pmul hi h18m)) hs
  have hBsp := padd (padd (padd (pmul (pconst 24) hm) (pmul (pconst 18) hnm)) (pmul hi h18m)) hsp
  have hBs := padd (padd (padd (pmul (pconst 24) hm) (pmul (pconst 18) hnm)) (pmul hi h18m)) hs
  have hUD := padd (padd (padd (pmul (pconst 24) hm) (pmul (pconst 36) hnm)) (pmul hi h18m)) hs
  have hX := ComputableInPolyTime.ite ((peq hi hlV).and hlP.not)
    (pencTriple hT2 hA hBsp) (pencTriple hA hBsp hUD)
  have hXB := ComputableInPolyTime.ite ((peq hi hlV).and hlP)
    (pencTriple hT2 hA hBs) (pencTriple hA hBs hUD)
  refine (papp hX hXB).of_eq fun p ↦ ?_
  rw [xPairTriples_def, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, tripleX_def, tripleXBar_def]
  refine congrArg₂ (· ++ ·) ?_ ?_ <;>
    (simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      clT2_def, clA_def, clB_def, clUD_def, qPrev_def]; split_ifs <;> simp_all)

private def unitRowBits (Φ : ThreeSATInstance) (s : ℕ) : List Bool :=
  (unitVarTriples Φ.numVars Φ.clauses.length s).flatMap encTriple

private lemma punitRow :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × ℕ ↦ unitRowBits p.fst p.snd) := by
  let encP := encodeProdList encodeThreeSAT unaryUnit
  have hn : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.numVars) :=
    pfst.comp computableInPolyTime_numVars_threeSAT
  have hm : ComputableInPolyTime encP unaryUnit (fun p ↦ p.1.clauses.length) :=
    pfst.comp computableInPolyTime_numClauses_threeSAT
  have hs : ComputableInPolyTime encP unaryUnit (fun p ↦ p.2) := psnd
  have hcb := padd (padd (pmul (pconst 78) hm) (pmul (pconst 54) (pmul hn hm))) (pmul (pconst 9) hs)
  have hc (r : ℕ) := padd hcb (pconst r)
  have hz (r : ℕ) := padd (padd (pmul (pconst 24) hm) (pmul (pconst 6) hs)) (pconst r)
  have h0 := pencTriple (hc 0) (hc 3) (hc 6)
  have h1 := pencTriple (hc 1) (hc 4) (hc 7)
  have h2 := pencTriple (hc 2) (hc 5) (hc 8)
  have h3 := pencTriple (hc 3) (hc 4) (hc 5)
  have h5 := pencTriple (hz 0) (hc 0) (hc 1)
  have h6 := pencTriple (hz 1) (hc 0) (hc 2)
  have h7 := pencTriple (hz 2) (hc 1) (hc 2)
  have h8 := pencTriple (hz 3) (hc 6) (hc 7)
  have h9 := pencTriple (hz 4) (hc 6) (hc 8)
  have h10 := pencTriple (hz 5) (hc 7) (hc 8)
  refine (papp h0 (papp h1 (papp h2 (papp h3 (papp h3 (papp h5 (papp h6 (papp h7
    (papp h8 (papp h9 h10)))))))))).of_eq fun p ↦ ?_
  simp only [unitRowBits, unitVarTriples_def, cubicSupBase_def, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, add_zero]

/-- The Moore–Robson reduction `threeSATToCubicX3C` is computable in polynomial time under
`(encodeThreeSAT, encodeExactThreeCover)`. -/
theorem computableInPolyTime_threeSATToCubicX3C :
    ComputableInPolyTime encodeThreeSAT encodeExactThreeCover threeSATToCubicX3C := by
  have hn := computableInPolyTime_numVars_threeSAT
  have hm := computableInPolyTime_numClauses_threeSAT
  have hunits := pmul (pmul (pconst 9) hm) (padd hn (pconst 1))
  have hsup := padd (pmul (pconst 78) hm) (pmul (pconst 54) (pmul hn hm))
  have hhdr := (padd hsup (pmul (pconst 9) hunits)).comp computableInPolyTime_encodeUnaryNat
  have hcore := (pmul (pconst 6) hm).build_flatMap_bool pcoreRow
  have hxpair := (pmul hn (pmul (pconst 18) hm)).build_flatMap_bool pxPairRow
  have hunit := hunits.build_flatMap_bool punitRow
  have hfull := ComputableInPolyTime.ite (peq hm (pconst 0))
    (pconst (eb := id) (encodeExactThreeCover yesWitnessCubicX3C))
    (papp hhdr (papp hcore (papp hxpair hunit)))
  exact computableInPolyTime_of_encode_eq (eb := id) hfull fun Φ ↦ by
    by_cases hm0 : Φ.clauses.length = 0
    · rw [threeSATToCubicX3C_of_clauses_eq_zero hm0]
      simp only [id_eq, hm0, decide_true, ↓reduceIte]
    · rw [threeSATToCubicX3C_of_clauses_pos hm0, encodeExactThreeCover_def, cubicTriples_def]
      simp only [id_eq, hm0, decide_false, Bool.false_eq_true, ↓reduceIte,
        cubicNumElts_def, cubicSupBase_def, cubicUnits_def, unitRowBits,
        List.flatMap_append, List.flatMap_assoc, List.append_assoc]; rfl

/-- `threeSATLanguage` is polynomial-time many-one reducible to `cubicX3CLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_cubicX3C :
    PolyTimeManyOneReducible encodeThreeSAT encodeExactThreeCover
      threeSATLanguage cubicX3CLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToCubicX3C, computableInPolyTime_threeSATToCubicX3C,
      fun Φ ↦ (threeSATToCubicX3C_mem_iff Φ).symm⟩

/-- `threeSATLanguage` is polynomial-time many-one reducible to `cubicX3CNonEmptyLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_cubicX3CNonEmpty :
    PolyTimeManyOneReducible encodeThreeSAT encodeExactThreeCover
      threeSATLanguage cubicX3CNonEmptyLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToCubicX3C, computableInPolyTime_threeSATToCubicX3C,
      fun Φ ↦ (threeSATToCubicX3C_mem_nonEmpty_iff Φ).symm⟩

/-- `cubicX3CLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeExactThreeCover`. -/
theorem cubicX3CLanguage_isNPHard : IsNPHard encodeExactThreeCover cubicX3CLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_cubicX3C

/-- `cubicX3CNonEmptyLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeExactThreeCover`. -/
theorem cubicX3CNonEmptyLanguage_isNPHard :
    IsNPHard encodeExactThreeCover cubicX3CNonEmptyLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_cubicX3CNonEmpty

/-- `cubicX3CLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeExactThreeCover`. -/
theorem cubicX3CLanguage_isNPComplete : IsNPComplete encodeExactThreeCover cubicX3CLanguage :=
  IsNPComplete.of_threeSAT_reducible cubicX3CLanguage_inNP
    polyTimeManyOneReducible_threeSAT_cubicX3C

/-- `cubicX3CNonEmptyLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeExactThreeCover`. -/
theorem cubicX3CNonEmptyLanguage_isNPComplete :
    IsNPComplete encodeExactThreeCover cubicX3CNonEmptyLanguage :=
  IsNPComplete.of_threeSAT_reducible cubicX3CNonEmptyLanguage_inNP
    polyTimeManyOneReducible_threeSAT_cubicX3CNonEmpty

end Computability
