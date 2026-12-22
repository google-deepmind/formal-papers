module

public import PaperLib.Computability.CountingComplexity.ParsimoniousSAT

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Parsimonious Reduction `#1-in-3SAT → Covering #3DM` and Full Chain

Formalizes the parsimonious reduction `oneInThreeSATToThreeDM` from `#1-in-3SAT` to covering
`#3DM` (`ThreeDMHypergraph.Covers`) and composes it with `ParsimoniousSAT` to obtain the
parsimonious polynomial-time chain `#CircuitSAT → #1-in-3SAT → Covering #3DM`.

## Main declarations

- **Step 2 (`#1-in-3SAT → Covering #3DM`)**: `equiv3DM`, `is3DMEdgePred`, `oneInThreeSATToThreeDM`,
  `oneInThreeSATToThreeDM_k`, `oneInThreeSATToThreeDM_k_pos`, `oneInThreeSATToThreeDM_covers`,
  `countThreeDM_oneInThreeSATToThreeDM`, `computableInPolyTime_oneInThreeSATToThreeDM`.
- **Composed chain & witnesses**: `circuitSATToThreeDM`, `circuitSATToThreeDM_k`,
  `circuitSATToThreeDM_k_pos`, `circuitSATToThreeDM_covers`, `countThreeDM_circuitSATToThreeDM`,
  `computableInPolyTime_circuitSATToThreeDM`, `idCircuitSATWitness`, `orCircuitSATWitness`,
  `idCircuitSATWitness_counts`, `orCircuitSATWitness_counts`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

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

private lemma petok {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeUnaryToken (f x)) :=
  hf.comp computableInPolyTime_encodeUnaryToken

private lemma pof_encode_eq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
end LocalCombinators

/-! ### Section 1: Parsimonious `#1-in-3SAT → Covering #3DM` -/

/-- Canonical bijection between variable-slot-polarity triples `Fin n × Fin R × Bool` and
`Fin (2 * (n * R))`. -/
def equiv3DM (n R : ℕ) (hR : 0 < R) : Fin n × Fin R × Bool ≃ Fin (2 * (n * R)) where
  toFun p :=
    ⟨(p.1.val * R + p.2.1.val) * 2 + cond p.2.2 1 0, by
      have h1 : p.1.val * R + p.2.1.val < n * R :=
        calc p.1.val * R + p.2.1.val < p.1.val * R + R := Nat.add_lt_add_left p.2.1.isLt _
          _ = (p.1.val + 1) * R := by rw [Nat.succ_mul]
          _ ≤ n * R := Nat.mul_le_mul_right R p.1.isLt
      cases p.2.2 <;> dsimp only [cond] <;> omega⟩
  invFun q :=
    (⟨q.val / 2 / R, (Nat.div_lt_iff_lt_mul hR).mpr (by omega)⟩,
      ⟨q.val / 2 % R, Nat.mod_lt _ hR⟩, decide (q.val % 2 = 1))
  left_inv := fun ⟨v, j, b⟩ ↦ by
    have hdiv2 : ((v.val * R + j.val) * 2 + cond b 1 0) / 2 = v.val * R + j.val := by
      cases b <;> dsimp only [cond] <;> omega
    have hmod2 : decide (((v.val * R + j.val) * 2 + cond b 1 0) % 2 = 1) = b := by cases b <;> simp
    have hf1 : (v.val * R + j.val) / R = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hf2 : (v.val * R + j.val) % R = j.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    exact Prod.ext (Fin.ext (by dsimp only; rw [hdiv2, hf1]))
      (Prod.ext (Fin.ext (by dsimp only; rw [hdiv2, hf2])) hmod2)
  right_inv q := by
    apply Fin.ext; dsimp only; have h1 := Nat.div_add_mod (q.val / 2) R; rw [Nat.mul_comm R] at h1
    have h3 : (cond (decide (q.val % 2 = 1)) 1 0 : ℕ) = q.val % 2 := by
      rcases (show q.val % 2 = 0 ∨ q.val % 2 = 1 by omega) with h | h <;> simp [h]
    rw [h1, h3]; omega

/-- Hyperedge membership predicate for the parsimonious `#1-in-3SAT → Covering #3DM` gadget
mapping variable-slot-polarity triples `(vx, jx, bx)`, `(vy, jy, by_)`, `(vz, jz, bz)` to a
Boolean indicator. -/
def is3DMEdgePred (Ψ : OneInThreeSATInstance) (vx jx : ℕ) (bx : Bool)
    (vy jy : ℕ) (by_ : Bool) (vz jz : ℕ) (bz : Bool) : Bool :=
  let m := Ψ.clauses.length; let R := 3 * m + 1
  if !(decide (vz = vx) && decide (jz = jx)) then false
  else if !bx then
    !by_ && decide (vy = vx) &&
      ((decide (jy = jx) && !bz) || (decide (jy = (jx + 1) % R) && bz))
  else if !by_ then false
  else
    let c := jx / 3; let t := jx % 3
    let v0 := oneInThreeLit1Var Ψ c; let p0 := oneInThreeLit1Pol Ψ c
    let v1 := oneInThreeLit2Var Ψ c; let p1 := oneInThreeLit2Pol Ψ c
    let v2 := oneInThreeLit3Var Ψ c; let p2 := oneInThreeLit3Pol Ψ c
    let vt := if decide (t = 0) then v0 else if decide (t = 1) then v1 else v2
    let pt := if decide (t = 0) then p0 else if decide (t = 1) then p1 else p2
    if !(decide (jx < 3 * m) && decide (vx = vt)) then decide (vy = vx) && decide (jy = jx)
    else
      let y0 := decide (vy = v0) && decide (jy = 3 * c)
      let y1 := decide (vy = v1) && decide (jy = 3 * c + 1)
      let y2 := decide (vy = v2) && decide (jy = 3 * c + 2)
      if bz == pt then y0
      else (decide (t = 0) && y1) || (decide (t = 1) && (y1 || y2)) || (decide (t = 2) && y2)

/-- Parsimonious polynomial-time reduction from `#1-in-3SAT` to covering `#3DM`. -/
def oneInThreeSATToThreeDM (Ψ : OneInThreeSATInstance) : ThreeDMHypergraph :=
  if _ : Ψ.numVars = 0 then ⟨1, {(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)}⟩
  else
    let R := 3 * Ψ.clauses.length + 1; let k := 2 * (Ψ.numVars * R)
    let e : Fin Ψ.numVars × Fin R × Bool ≃ Fin k := equiv3DM Ψ.numVars R (by omega)
    ⟨k, Finset.univ.filter fun t ↦
      let x := e.symm t.1; let y := e.symm t.2.1; let z := e.symm t.2.2
      is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 y.1.val y.2.1.val y.2.2
        z.1.val z.2.1.val z.2.2 = true⟩

lemma oneInThreeSATToThreeDM_def (Ψ : OneInThreeSATInstance) :
    oneInThreeSATToThreeDM Ψ =
      if _ : Ψ.numVars = 0 then ⟨1, {(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)}⟩
      else
        let R := 3 * Ψ.clauses.length + 1; let k := 2 * (Ψ.numVars * R)
        let e : Fin Ψ.numVars × Fin R × Bool ≃ Fin k := equiv3DM Ψ.numVars R (by omega)
        ⟨k, Finset.univ.filter fun t ↦
          let x := e.symm t.1; let y := e.symm t.2.1; let z := e.symm t.2.2
          is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 y.1.val y.2.1.val y.2.2
            z.1.val z.2.1.val z.2.2 = true⟩ := rfl

@[simp, grind =]
theorem oneInThreeSATToThreeDM_k (Ψ : OneInThreeSATInstance) :
    (oneInThreeSATToThreeDM Ψ).k =
      if Ψ.numVars = 0 then 1 else 2 * (Ψ.numVars * (3 * Ψ.clauses.length + 1)) := by
  by_cases hn : Ψ.numVars = 0
  · rw [oneInThreeSATToThreeDM_def, dite_eq_left hn, ite_eq_left hn]
  · rw [oneInThreeSATToThreeDM_def, dite_eq_right hn, ite_eq_right hn]

private def clauseLitAt {n : ℕ} (cl : OneInThreeClause n) (t : ℕ) : OneInThreeLiteral n :=
  if t = 0 then cl.1 else if t = 1 then cl.2.1 else cl.2.2

private def isClauseSlot (Ψ : OneInThreeSATInstance) (v : Fin Ψ.numVars)
    (j : Fin (3 * Ψ.clauses.length + 1)) : Prop :=
  ∃ _ : j.val < 3 * Ψ.clauses.length,
    v = (clauseLitAt (Ψ.clauses[j.val / 3]'(by omega)) (j.val % 3)).1

private lemma fin_pair_decide_false {n R : ℕ} {a₁ a₂ : Fin n} {b₁ b₂ : Fin R}
    (h : ¬ (a₁ = a₂ ∧ b₁ = b₂)) :
    (decide (a₁.val = a₂.val) && decide (b₁.val = b₂.val)) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h ⟨Fin.ext ht.1, Fin.ext ht.2⟩

private lemma is3DMEdgePred_gear (Ψ : OneInThreeSATInstance)
    (vx vy vz : Fin Ψ.numVars) (jx jy jz : Fin (3 * Ψ.clauses.length + 1)) (by_ bz : Bool) :
    is3DMEdgePred Ψ vx.val jx.val false vy.val jy.val by_ vz.val jz.val bz = true ↔
      vz = vx ∧ jz = jx ∧ by_ = false ∧ vy = vx ∧
        ((jy = jx ∧ bz = false) ∨
          (jy.val = (jx.val + 1) % (3 * Ψ.clauses.length + 1) ∧ bz = true)) := by
  unfold is3DMEdgePred; by_cases hzx : vz = vx ∧ jz = jx
  · rcases hzx with ⟨rfl, rfl⟩; cases by_ <;> cases bz <;> simp [Fin.ext_iff]
  · simp only [fin_pair_decide_false hzx, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨rfl, rfl, _⟩; exact hzx ⟨rfl, rfl⟩

private lemma is3DMEdgePred_nonSlot (Ψ : OneInThreeSATInstance)
    (vx vy vz : Fin Ψ.numVars) (jx jy jz : Fin (3 * Ψ.clauses.length + 1)) (by_ bz : Bool)
    (hns : ¬ isClauseSlot Ψ vx jx) :
    is3DMEdgePred Ψ vx.val jx.val true vy.val jy.val by_ vz.val jz.val bz = true ↔
      vz = vx ∧ jz = jx ∧ by_ = true ∧ vy = vx ∧ jy = jx := by
  unfold is3DMEdgePred
  have hslotF : (decide (jx.val < 3 * Ψ.clauses.length) &&
      decide (vx.val = if decide (jx.val % 3 = 0) then oneInThreeLit1Var Ψ (jx.val / 3)
        else if decide (jx.val % 3 = 1) then oneInThreeLit2Var Ψ (jx.val / 3)
        else oneInThreeLit3Var Ψ (jx.val / 3))) = false := by
    apply Bool.eq_false_iff.mpr; intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; rcases ht with ⟨hlt, hv⟩
    have hc : jx.val / 3 < Ψ.clauses.length := by omega
    refine hns ⟨hlt, Fin.ext ?_⟩
    rcases (show jx.val % 3 = 0 ∨ jx.val % 3 = 1 ∨ jx.val % 3 = 2 by omega) with hr | hr | hr
    · rw [oneInThreeLit1Var_of_lt hc] at hv; simpa [clauseLitAt, hr] using hv
    · rw [oneInThreeLit2Var_of_lt hc] at hv; simpa [clauseLitAt, hr] using hv
    · rw [oneInThreeLit3Var_of_lt hc] at hv; simpa [clauseLitAt, hr] using hv
  by_cases hzx : vz = vx ∧ jz = jx
  · rcases hzx with ⟨rfl, rfl⟩; cases by_
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_self]
      rw [hslotF]; simp [Fin.ext_iff]
  · simp only [fin_pair_decide_false hzx, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨rfl, rfl, _⟩; exact hzx ⟨rfl, rfl⟩

private lemma is3DMEdgePred_clauseSlot (Ψ : OneInThreeSATInstance)
    (c : Fin Ψ.clauses.length) (t : Fin 3)
    (vy vz : Fin Ψ.numVars) (jy jz : Fin (3 * Ψ.clauses.length + 1)) (by_ bz : Bool) :
    let cl := Ψ.clauses[c.val]'c.isLt; let lit := clauseLitAt cl t.val
    let jx : Fin (3 * Ψ.clauses.length + 1) := ⟨3 * c.val + t.val, by omega⟩
    let y0 : Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) := (cl.1.1, ⟨3 * c.val, by omega⟩)
    let y1 : Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) := (cl.2.1.1, ⟨3 * c.val + 1, by omega⟩)
    let y2 : Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) := (cl.2.2.1, ⟨3 * c.val + 2, by omega⟩)
    is3DMEdgePred Ψ lit.1.val jx.val true vy.val jy.val by_ vz.val jz.val bz = true ↔
      vz = lit.1 ∧ jz = jx ∧ by_ = true ∧
        ((bz = lit.2 ∧ (vy, jy) = y0) ∨
         (bz ≠ lit.2 ∧ ((t.val = 0 ∧ (vy, jy) = y1) ∨
           (t.val = 1 ∧ ((vy, jy) = y1 ∨ (vy, jy) = y2)) ∨
           (t.val = 2 ∧ (vy, jy) = y2)))) := by
  intro cl lit jx y0 y1 y2
  have hdiv : jx.val / 3 = c.val := by dsimp only [jx]; omega
  have hmod : jx.val % 3 = t.val := by dsimp only [jx]; omega
  have hlt : jx.val < 3 * Ψ.clauses.length := by dsimp only [jx]; omega
  have hv1 : oneInThreeLit1Var Ψ c.val = cl.1.1.val := oneInThreeLit1Var_of_lt c.isLt
  have hp1 : oneInThreeLit1Pol Ψ c.val = cl.1.2 := oneInThreeLit1Pol_of_lt c.isLt
  have hv2 : oneInThreeLit2Var Ψ c.val = cl.2.1.1.val := oneInThreeLit2Var_of_lt c.isLt
  have hp2 : oneInThreeLit2Pol Ψ c.val = cl.2.1.2 := oneInThreeLit2Pol_of_lt c.isLt
  have hv3 : oneInThreeLit3Var Ψ c.val = cl.2.2.1.val := oneInThreeLit3Var_of_lt c.isLt
  have hp3 : oneInThreeLit3Pol Ψ c.val = cl.2.2.2 := oneInThreeLit3Pol_of_lt c.isLt
  unfold is3DMEdgePred; by_cases hzx : vz = lit.1 ∧ jz = jx
  · rcases hzx with ⟨rfl, rfl⟩; cases by_
    · simp
    · simp only [decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hdiv, hmod, hlt, hv1, hp1, hv2, hp2, hv3, hp3, true_and]
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht <;>
      · simp only [lit, y0, y1, y2, ht, clauseLitAt, ↓reduceIte, decide_true, decide_false,
          show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
          Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Prod.ext_iff, Fin.ext_iff,
          true_and, false_and, false_or, Bool.not_true, Bool.false_eq_true]
        cases bz <;> cases cl.1.2 <;> cases cl.2.1.2 <;> cases cl.2.2.2 <;> simp
  · simp only [fin_pair_decide_false hzx, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨rfl, rfl, _⟩; exact hzx ⟨rfl, rfl⟩


/-- Every `ThreeDMHypergraph` produced by `oneInThreeSATToThreeDM` has positive coordinate size
`1 ≤ k`. -/
theorem oneInThreeSATToThreeDM_k_pos (Ψ : OneInThreeSATInstance) :
    1 ≤ (oneInThreeSATToThreeDM Ψ).k := by
  by_cases hn : Ψ.numVars = 0
  · rw [oneInThreeSATToThreeDM_def, dite_eq_left hn]
  · rw [oneInThreeSATToThreeDM_def, dite_eq_right hn]
    have h1 : 1 ≤ Ψ.numVars := Nat.pos_of_ne_zero hn
    have h2 : 1 ≤ Ψ.numVars * (3 * Ψ.clauses.length + 1) :=
      Nat.mul_pos h1 (Nat.succ_pos _)
    dsimp only; omega

/-- Every `ThreeDMHypergraph` produced by `oneInThreeSATToThreeDM` covers all three coordinates. -/
theorem oneInThreeSATToThreeDM_covers (Ψ : OneInThreeSATInstance) :
    (oneInThreeSATToThreeDM Ψ).Covers := by
  by_cases hn : Ψ.numVars = 0
  · have hE : oneInThreeSATToThreeDM Ψ = ⟨1, {(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)}⟩ := by
      rw [oneInThreeSATToThreeDM_def, dite_eq_left hn]
    rw [hE, ThreeDMHypergraph.covers_iff]; dsimp only
    exact ⟨fun x ↦ ⟨_, Finset.mem_singleton_self _, (Subsingleton.elim x _).symm⟩,
      fun y ↦ ⟨_, Finset.mem_singleton_self _, (Subsingleton.elim y _).symm⟩,
      fun z ↦ ⟨_, Finset.mem_singleton_self _, (Subsingleton.elim z _).symm⟩⟩
  · set R := 3 * Ψ.clauses.length + 1; set k := 2 * (Ψ.numVars * R)
    let e : Fin Ψ.numVars × Fin R × Bool ≃ Fin k := equiv3DM Ψ.numVars R (by omega)
    have hE : oneInThreeSATToThreeDM Ψ = ⟨k, Finset.univ.filter fun t ↦
        let x := e.symm t.1; let y := e.symm t.2.1; let z := e.symm t.2.2
        is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 y.1.val y.2.1.val y.2.2
          z.1.val z.2.1.val z.2.2 = true⟩ := by
      rw [oneInThreeSATToThreeDM_def, dite_eq_right hn]
    rw [hE, ThreeDMHypergraph.covers_iff]; dsimp only
    have hmem (x y z : Fin Ψ.numVars × Fin R × Bool) :
        (e x, e y, e z) ∈ (Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦
          let x' := e.symm t.1; let y' := e.symm t.2.1; let z' := e.symm t.2.2
          is3DMEdgePred Ψ x'.1.val x'.2.1.val x'.2.2 y'.1.val y'.2.1.val y'.2.2
            z'.1.val z'.2.1.val z'.2.2 = true) ↔
        is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 y.1.val y.2.1.val y.2.2
          z.1.val z.2.1.val z.2.2 = true := by simp
    refine ⟨fun xk ↦ ?_, fun yk ↦ ?_, fun zk ↦ ?_⟩
    · obtain ⟨⟨v, j, b⟩, rfl⟩ := e.surjective xk; cases b
      · refine ⟨(e (v, j, false), e (v, j, false), e (v, j, false)), ?_, rfl⟩
        rw [hmem, is3DMEdgePred_gear]; exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hs : isClauseSlot Ψ v j
        · rcases hs with ⟨hlt, hv⟩
          let c : Fin Ψ.clauses.length := ⟨j.val / 3, by omega⟩
          let t : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
          have hj : (⟨3 * c.val + t.val, by omega⟩ : Fin R) = j := Fin.ext (by dsimp [c, t]; omega)
          let cl := Ψ.clauses[c.val]'c.isLt
          refine ⟨(e (v, j, true), e (cl.1.1, ⟨3 * c.val, by omega⟩, true),
            e (v, j, (clauseLitAt cl t.val).2)), ?_, rfl⟩
          rw [hmem]
          have hv' : v.val = (clauseLitAt cl t.val).1.val := congrArg Fin.val hv
          have hj' : j.val = (⟨3 * c.val + t.val, by omega⟩ : Fin R).val :=
            congrArg Fin.val hj.symm
          have hc := (is3DMEdgePred_clauseSlot Ψ c t (cl.1.1) v ⟨3 * c.val, by omega⟩ j true
            (clauseLitAt cl t.val).2).mpr ⟨hv, hj.symm, rfl, Or.inl ⟨rfl, rfl⟩⟩
          dsimp only at hc
          simpa [hv', hj', cl] using hc
        · refine ⟨(e (v, j, true), e (v, j, true), e (v, j, false)), ?_, rfl⟩
          rw [hmem, is3DMEdgePred_nonSlot Ψ v v v j j j true false hs]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨v, j, b⟩, rfl⟩ := e.surjective yk; cases b
      · refine ⟨(e (v, j, false), e (v, j, false), e (v, j, false)), ?_, rfl⟩
        rw [hmem, is3DMEdgePred_gear]; exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hs : isClauseSlot Ψ v j
        · rcases hs with ⟨hlt, hv⟩
          let c : Fin Ψ.clauses.length := ⟨j.val / 3, by omega⟩
          let t : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
          have hj : (⟨3 * c.val + t.val, by omega⟩ : Fin R) = j := Fin.ext (by dsimp [c, t]; omega)
          let cl := Ψ.clauses[c.val]'c.isLt
          have hvt : v = (clauseLitAt cl t.val).1 := hv
          rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht
          · refine ⟨(e (cl.1.1, ⟨3 * c.val, by omega⟩, true), e (v, j, true),
              e (cl.1.1, ⟨3 * c.val, by omega⟩, cl.1.2)), ?_, rfl⟩
            rw [hmem]; exact (is3DMEdgePred_clauseSlot Ψ c ⟨0, by omega⟩ _ _ _ _ _ _).mpr
              ⟨rfl, rfl, rfl, Or.inl ⟨rfl, Prod.ext (by simpa [ht, clauseLitAt] using hvt)
                (Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega))⟩⟩
          · refine ⟨(e (cl.1.1, ⟨3 * c.val, by omega⟩, true), e (v, j, true),
              e (cl.1.1, ⟨3 * c.val, by omega⟩, !cl.1.2)), ?_, rfl⟩
            rw [hmem]; exact (is3DMEdgePred_clauseSlot Ψ c ⟨0, by omega⟩ _ _ _ _ _ _).mpr
              ⟨rfl, rfl, rfl, Or.inr ⟨Bool.not_ne_self _, Or.inl ⟨rfl,
                Prod.ext (by simpa [ht, clauseLitAt] using hvt)
                  (Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega))⟩⟩⟩
          · refine ⟨(e (cl.2.2.1, ⟨3 * c.val + 2, by omega⟩, true), e (v, j, true),
              e (cl.2.2.1, ⟨3 * c.val + 2, by omega⟩, !cl.2.2.2)), ?_, rfl⟩
            rw [hmem]; exact (is3DMEdgePred_clauseSlot Ψ c ⟨2, by omega⟩ _ _ _ _ _ _).mpr
              ⟨rfl, rfl, rfl, Or.inr ⟨Bool.not_ne_self _, Or.inr (Or.inr ⟨rfl,
                Prod.ext (by simpa [ht, clauseLitAt] using hvt)
                  (Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega))⟩)⟩⟩
        · refine ⟨(e (v, j, true), e (v, j, true), e (v, j, false)), ?_, rfl⟩
          rw [hmem, is3DMEdgePred_nonSlot Ψ v v v j j j true false hs]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨v, j, b⟩, rfl⟩ := e.surjective zk; cases b
      · refine ⟨(e (v, j, false), e (v, j, false), e (v, j, false)), ?_, rfl⟩
        rw [hmem, is3DMEdgePred_gear]; exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨(e (v, j, false), e (v, ⟨(j.val + 1) % R, Nat.mod_lt _ (by omega)⟩, false),
          e (v, j, true)), ?_, rfl⟩
        rw [hmem, is3DMEdgePred_gear]; exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

private def slotPermIdx (b0 b1 fwd : Bool) (t : ℕ) : Fin 3 :=
  if b0 then ⟨t % 3, Nat.mod_lt _ (by omega)⟩
  else if b1 then (if t = 0 then ⟨1, by omega⟩ else if t = 1 then ⟨0, by omega⟩ else ⟨2, by omega⟩)
  else if fwd then
    (if t = 0 then ⟨1, by omega⟩ else if t = 1 then ⟨2, by omega⟩ else ⟨0, by omega⟩)
  else (if t = 0 then ⟨2, by omega⟩ else if t = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩)

private lemma slotPermIdx_inv (b0 b1 fwd : Bool) (t : Fin 3) :
    slotPermIdx b0 b1 (!fwd) (slotPermIdx b0 b1 fwd t.val).val = t := by
  cases b0 <;> cases b1 <;> cases fwd <;> fin_cases t <;> decide

private def gearShift {R : ℕ} (hR : 0 < R) (b fwd : Bool) (j : Fin R) : Fin R :=
  if b then j
  else if fwd then ⟨(j.val + 1) % R, Nat.mod_lt _ hR⟩
  else ⟨(j.val + R - 1) % R, Nat.mod_lt _ hR⟩

private lemma gearShift_inv {R : ℕ} (hR : 0 < R) (b fwd : Bool) (j : Fin R) :
    gearShift hR b (!fwd) (gearShift hR b fwd j) = j := by
  cases b
  · apply Fin.ext; cases fwd <;> simp only [gearShift, Bool.false_eq_true, ↓reduceIte,
      Bool.not_true, Bool.not_false]
    · have hj := j.isLt
      by_cases h0 : j.val = 0
      · rw [h0]; simp [show R - 1 + 1 = R by omega]
      · have hmod : (j.val + R - 1) % R = j.val - 1 := by
          rw [show j.val + R - 1 = (j.val - 1) + R by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt hj]
    · have hj := j.isLt
      by_cases h1 : j.val + 1 = R
      · rw [h1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : j.val + 1 < R := by omega
        rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + R - 1 = j.val + R by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rfl

private def mk3DMSigmaGo (Ψ : OneInThreeSATInstance) (α : Fin Ψ.numVars → Bool) (fwd : Bool)
    (p : Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) × Bool) :
    Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) × Bool :=
  if !p.2.2 then (p.1, gearShift (by omega) (α p.1) fwd p.2.1, false)
  else if h : p.2.1.val < 3 * Ψ.clauses.length then
    let c : Fin Ψ.clauses.length := ⟨p.2.1.val / 3, by omega⟩
    let t : Fin 3 := ⟨p.2.1.val % 3, Nat.mod_lt _ (by omega)⟩
    let cl := Ψ.clauses[c.val]'c.isLt
    if p.1 = (clauseLitAt cl t.val).1 then
      let t' := slotPermIdx (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2) fwd t.val
      ((clauseLitAt cl t'.val).1, ⟨3 * c.val + t'.val, by omega⟩, true)
    else p
  else p

private lemma mk3DMSigmaGo_inv (Ψ : OneInThreeSATInstance) (α : Fin Ψ.numVars → Bool)
    (fwd : Bool) (p : Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) × Bool) :
    mk3DMSigmaGo Ψ α (!fwd) (mk3DMSigmaGo Ψ α fwd p) = p := by
  rcases p with ⟨v, j, b⟩; cases b
  · simp only [mk3DMSigmaGo, Bool.not_false, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext (gearShift_inv _ (α v) fwd j) rfl)
  · by_cases hlt : j.val < 3 * Ψ.clauses.length
    · set c : Fin Ψ.clauses.length := ⟨j.val / 3, by omega⟩
      set t : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
      set cl := Ψ.clauses[c.val]'c.isLt
      by_cases hv : v = (clauseLitAt cl t.val).1
      · set t' := slotPermIdx (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2) fwd t.val
        have hlt' : 3 * c.val + t'.val < 3 * Ψ.clauses.length := by omega
        have hdiv' : (3 * c.val + t'.val) / 3 = c.val := by omega
        have hmod' : (3 * c.val + t'.val) % 3 = t'.val := by omega
        have hfwd : mk3DMSigmaGo Ψ α fwd (v, j, true) =
            ((clauseLitAt cl t'.val).1, ⟨3 * c.val + t'.val, by omega⟩, true) := by
          simp only [mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt,
            ↓reduceDIte]
          change (if v = (clauseLitAt cl t.val).1 then
              ((clauseLitAt cl t'.val).1, ⟨3 * c.val + t'.val, by omega⟩, true)
            else (v, j, true)) = _
          rw [ite_eq_left hv]
        rw [hfwd]
        simp only [mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt', ↓reduceDIte,
          hdiv', hmod']
        have ht'' := slotPermIdx_inv (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2) fwd t
        change (if (clauseLitAt cl t'.val).1 = (clauseLitAt cl t'.val).1 then
            ((clauseLitAt cl (slotPermIdx (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2)
              (!fwd) t'.val).val).1,
              ⟨3 * c.val + (slotPermIdx (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2)
                (!fwd) t'.val).val, _⟩, true)
          else _) = (v, j, true)
        rw [ite_eq_left rfl]
        have hpos : (slotPermIdx (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2)
            (!fwd) t'.val).val = t.val := congrArg Fin.val ht''
        exact Prod.ext (congrArg (fun k ↦ (clauseLitAt cl k).1) hpos |>.trans hv.symm)
          (Prod.ext (Fin.ext (by
            change 3 * c.val + _ = j.val
            rw [hpos]; dsimp only [c, t]; omega)) rfl)
      · have hfwd : mk3DMSigmaGo Ψ α fwd (v, j, true) = (v, j, true) := by
          simp only [mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt,
            ↓reduceDIte]
          change (if v = (clauseLitAt cl t.val).1 then _ else (v, j, true)) = _
          rw [ite_eq_right hv]
        rw [hfwd]
        simp only [mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
        change (if v = (clauseLitAt cl t.val).1 then _ else (v, j, true)) = (v, j, true)
        rw [ite_eq_right hv]
    · have hfwd : mk3DMSigmaGo Ψ α fwd (v, j, true) = (v, j, true) := by
        simp only [mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      rw [hfwd]
      simp only [mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]

private def mk3DMSigma (Ψ : OneInThreeSATInstance) (α : Fin Ψ.numVars → Bool) :
    Equiv.Perm (Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) × Bool) where
  toFun := mk3DMSigmaGo Ψ α true
  invFun := mk3DMSigmaGo Ψ α false
  left_inv := mk3DMSigmaGo_inv Ψ α true
  right_inv := mk3DMSigmaGo_inv Ψ α false

private def mk3DMTau (Ψ : OneInThreeSATInstance) (α : Fin Ψ.numVars → Bool) :
    Equiv.Perm (Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) × Bool) where
  toFun p := (p.1, p.2.1, if p.2.2 then α p.1 else !(α p.1))
  invFun p := (p.1, p.2.1, p.2.2 == α p.1)
  left_inv := fun ⟨v, _, b⟩ ↦ by dsimp only; cases α v <;> cases b <;> rfl
  right_inv := fun ⟨v, _, b⟩ ↦ by dsimp only; cases α v <;> cases b <;> rfl

private lemma sigma_clause_eval (Ψ : OneInThreeSATInstance) (α : Fin Ψ.numVars → Bool)
    (c : Fin Ψ.clauses.length) (t : Fin 3) :
    let cl := Ψ.clauses[c.val]'c.isLt
    let t' := slotPermIdx (α cl.1.1 == cl.1.2) (α cl.2.1.1 == cl.2.1.2) true t.val
    mk3DMSigma Ψ α ((clauseLitAt cl t.val).1, ⟨3 * c.val + t.val, by omega⟩, true) =
      ((clauseLitAt cl t'.val).1, ⟨3 * c.val + t'.val, by omega⟩, true) := by
  intro cl t'
  have hlt : 3 * c.val + t.val < 3 * Ψ.clauses.length := by omega
  have hdiv : (3 * c.val + t.val) / 3 = c.val := by omega
  have hmod : (3 * c.val + t.val) % 3 = t.val := by omega
  simp only [mk3DMSigma, Equiv.coe_fn_mk, mk3DMSigmaGo, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hlt, ↓reduceDIte, hdiv, hmod, cl, t']

private lemma clause_sigma_unique (Ψ : OneInThreeSATInstance)
    (α : Fin Ψ.numVars → Bool)
    (σ τ : Equiv.Perm (Fin Ψ.numVars × Fin (3 * Ψ.clauses.length + 1) × Bool))
    (hp : ∀ x, is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 (σ x).1.val (σ x).2.1.val (σ x).2.2
      (τ x).1.val (τ x).2.1.val (τ x).2.2 = true)
    (hτ_eq : mk3DMTau Ψ α = τ) (c : Fin Ψ.clauses.length) :
    let cl := Ψ.clauses[c.val]'c.isLt
    cl.Satisfies α ∧ ∀ t : Fin 3,
      σ ((clauseLitAt cl t.val).1, ⟨3 * c.val + t.val, by omega⟩, true) =
        mk3DMSigma Ψ α ((clauseLitAt cl t.val).1, ⟨3 * c.val + t.val, by omega⟩, true) := by
  intro cl; let R := 3 * Ψ.clauses.length + 1; let V := Fin Ψ.numVars × Fin R × Bool
  let x0 : V := (cl.1.1, ⟨3 * c.val, by omega⟩, true)
  let x1 : V := (cl.2.1.1, ⟨3 * c.val + 1, by omega⟩, true)
  let x2 : V := (cl.2.2.1, ⟨3 * c.val + 2, by omega⟩, true)
  have hτt (v : Fin Ψ.numVars) (j : Fin R) : (τ (v, j, true)).2.2 = α v := by rw [← hτ_eq]; rfl
  have he0 := (is3DMEdgePred_clauseSlot Ψ c ⟨0, by omega⟩ _ _ _ _ _ _).mp (hp x0)
  have he1 := (is3DMEdgePred_clauseSlot Ψ c ⟨1, by omega⟩ _ _ _ _ _ _).mp (hp x1)
  have he2 := (is3DMEdgePred_clauseSlot Ψ c ⟨2, by omega⟩ _ _ _ _ _ _).mp (hp x2)
  rw [hτt] at he0 he1 he2
  have hσ01 : σ x0 ≠ σ x1 := σ.injective.ne fun h ↦ by
    have := congrArg (fun p : V ↦ p.2.1.val) h; dsimp [x0, x1] at this; omega
  have hσ02 : σ x0 ≠ σ x2 := σ.injective.ne fun h ↦ by
    have := congrArg (fun p : V ↦ p.2.1.val) h; dsimp [x0, x2] at this; omega
  have hσ12 : σ x1 ≠ σ x2 := σ.injective.ne fun h ↦ by
    have := congrArg (fun p : V ↦ p.2.1.val) h; dsimp [x1, x2] at this; omega
  obtain ⟨⟨vx, jx, bx⟩, hσx⟩ : ∃ x : V, σ x = x0 := ⟨σ.symm x0, σ.apply_symm_apply x0⟩
  have hpx := hp (vx, jx, bx)
  cases bx
  · have hbf : (σ (vx, jx, false)).2.2 = false :=
      ((is3DMEdgePred_gear Ψ vx _ _ jx _ _ _ _).mp hpx).2.2.1
    rw [hσx] at hbf; exact Bool.noConfusion hbf
  have hslotx : isClauseSlot Ψ vx jx := Classical.byContradiction fun hns ↦ by
    have hnx := (is3DMEdgePred_nonSlot Ψ vx _ _ jx _ _ _ _ hns).mp hpx; rw [hσx] at hnx
    rcases hnx with ⟨_, _, _, rfl, rfl⟩
    exact hns ⟨by dsimp [x0]; omega, by
      simp [x0, clauseLitAt, show (3 * c.val) / 3 = c.val by omega,
        show (3 * c.val) % 3 = 0 by omega, cl]⟩
  rcases hslotx with ⟨hltx, hvx⟩
  let cx : Fin Ψ.clauses.length := ⟨jx.val / 3, by omega⟩
  let tx : Fin 3 := ⟨jx.val % 3, Nat.mod_lt _ (by omega)⟩
  have hjx : 3 * cx.val + tx.val = jx.val := by dsimp [cx, tx]; omega
  have hvx' : vx = (clauseLitAt (Ψ.clauses[cx.val]'cx.isLt) tx.val).1 := hvx
  have hpx' : is3DMEdgePred Ψ (clauseLitAt (Ψ.clauses[cx.val]'cx.isLt) tx.val).1.val
      (3 * cx.val + tx.val) true (σ (vx, jx, true)).1.val (σ (vx, jx, true)).2.1.val
      (σ (vx, jx, true)).2.2 (τ (vx, jx, true)).1.val (τ (vx, jx, true)).2.1.val
      (τ (vx, jx, true)).2.2 = true := by rw [← hvx', hjx]; exact hpx
  have hex := (is3DMEdgePred_clauseSlot Ψ cx tx _ _ _ _ _ _).mp hpx'; rw [hσx, hτt] at hex
  have hnot_all_false : α cl.1.1 = cl.1.2 ∨ α cl.2.1.1 = cl.2.1.2 ∨ α cl.2.2.1 = cl.2.2.2 := by
    rcases hex.2.2.2 with ⟨hbz, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩⟩
    · have hcx : cx = c := by
        have hv := congrArg (fun p : Fin Ψ.numVars × Fin R ↦ p.2.val) h
        dsimp [x0] at hv; apply Fin.ext; omega
      have hbz' : α (clauseLitAt (Ψ.clauses[cx.val]'cx.isLt) tx.val).1 =
          (clauseLitAt (Ψ.clauses[cx.val]'cx.isLt) tx.val).2 := by rwa [← hvx']
      rw [hcx] at hbz'
      rcases (show tx.val = 0 ∨ tx.val = 1 ∨ tx.val = 2 by omega) with ht | ht | ht
      · rw [ht] at hbz'; exact Or.inl hbz'
      · rw [ht] at hbz'; exact Or.inr (Or.inl hbz')
      · rw [ht] at hbz'; exact Or.inr (Or.inr hbz')
    all_goals
      have hv := congrArg (fun p : Fin Ψ.numVars × Fin R ↦ p.2.val) h; dsimp [x0] at hv; omega
  have mkEq {u w : V} (h : ((σ u).1, (σ u).2.1) = (w.1, w.2.1)) (hb : (σ u).2.2 = true)
      (hw : w.2.2 = true) : σ u = w :=
    Prod.ext (Prod.mk.inj h).1 (Prod.ext (Prod.mk.inj h).2 (hb.trans hw.symm))
  by_cases h0 : α cl.1.1 = cl.1.2
  · have hσ0 : σ x0 = x0 := he0.2.2.2.elim (fun ⟨_, h⟩ ↦ mkEq h he0.2.2.1 rfl) fun ⟨hn, _⟩ ↦
      (hn h0).elim
    have h1 : α cl.2.1.1 ≠ cl.2.1.2 := fun h1 ↦ he1.2.2.2.elim
      (fun ⟨_, h⟩ ↦ hσ01 (hσ0.trans (mkEq h he1.2.2.1 rfl).symm)) fun ⟨hn, _⟩ ↦ hn h1
    have h2 : α cl.2.2.1 ≠ cl.2.2.2 := fun h2 ↦ he2.2.2.2.elim
      (fun ⟨_, h⟩ ↦ hσ02 (hσ0.trans (mkEq h he2.2.2.1 rfl).symm)) fun ⟨hn, _⟩ ↦ hn h2
    have hσ2 : σ x2 = x2 := by
      rcases he2.2.2.2 with ⟨hc, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact (h2 hc).elim
      · simp at h
      · simp at h
      · exact mkEq h he2.2.2.1 rfl
    have hσ1 : σ x1 = x1 := by
      rcases he1.2.2.2 with ⟨hc, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩⟩
      · exact (h1 hc).elim
      · simp at h
      · exact mkEq h he1.2.2.1 rfl
      · exact (hσ12 ((mkEq h he1.2.2.1 rfl).trans hσ2.symm)).elim
      · simp at h
    refine ⟨Or.inl ⟨h0, h1, h2⟩, fun t ↦ ?_⟩
    rw [sigma_clause_eval Ψ α c t]
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht
    · simpa [ht, slotPermIdx, beq_iff_eq.mpr h0, clauseLitAt, cl, x0] using hσ0
    · simpa [ht, slotPermIdx, beq_iff_eq.mpr h0, clauseLitAt, cl, x1] using hσ1
    · simpa [ht, slotPermIdx, beq_iff_eq.mpr h0, clauseLitAt, cl, x2] using hσ2
  · by_cases h1 : α cl.2.1.1 = cl.2.1.2
    · have hσ1 : σ x1 = x0 := he1.2.2.2.elim (fun ⟨_, h⟩ ↦ mkEq h he1.2.2.1 rfl) fun ⟨hn, _⟩ ↦
        (hn h1).elim
      have h2 : α cl.2.2.1 ≠ cl.2.2.2 := fun h2 ↦ he2.2.2.2.elim
        (fun ⟨_, h⟩ ↦ hσ12 (hσ1.trans (mkEq h he2.2.2.1 rfl).symm)) fun ⟨hn, _⟩ ↦ hn h2
      have hσ0 : σ x0 = x1 := by
        rcases he0.2.2.2 with ⟨hc, _⟩ | ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
        · exact (h0 hc).elim
        · exact mkEq h he0.2.2.1 rfl
        · simp at h
        · simp at h
      have hσ2 : σ x2 = x2 := by
        rcases he2.2.2.2 with ⟨hc, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
        · exact (h2 hc).elim
        · simp at h
        · simp at h
        · exact mkEq h he2.2.2.1 rfl
      refine ⟨Or.inr (Or.inl ⟨h0, h1, h2⟩), fun t ↦ ?_⟩
      rw [sigma_clause_eval Ψ α c t]
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht
      · simpa [ht, slotPermIdx, beq_false_of_ne h0, beq_iff_eq.mpr h1, clauseLitAt, cl, x0, x1]
          using hσ0
      · simpa [ht, slotPermIdx, beq_false_of_ne h0, beq_iff_eq.mpr h1, clauseLitAt, cl, x0, x1]
          using hσ1
      · simpa [ht, slotPermIdx, beq_false_of_ne h0, beq_iff_eq.mpr h1, clauseLitAt, cl, x2]
          using hσ2
    · have h2 : α cl.2.2.1 = cl.2.2.2 := hnot_all_false.elim (fun h ↦ (h0 h).elim)
        (fun h ↦ h.elim (fun h ↦ (h1 h).elim) id)
      have hσ2 : σ x2 = x0 := he2.2.2.2.elim (fun ⟨_, h⟩ ↦ mkEq h he2.2.2.1 rfl) fun ⟨hn, _⟩ ↦
        (hn h2).elim
      have hσ0 : σ x0 = x1 := by
        rcases he0.2.2.2 with ⟨hc, _⟩ | ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
        · exact (h0 hc).elim
        · exact mkEq h he0.2.2.1 rfl
        · simp at h
        · simp at h
      have hσ1 : σ x1 = x2 := by
        rcases he1.2.2.2 with ⟨hc, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h | h⟩ | ⟨h, _⟩⟩
        · exact (h1 hc).elim
        · simp at h
        · exact (hσ01 (hσ0.trans (mkEq h he1.2.2.1 rfl).symm)).elim
        · exact mkEq h he1.2.2.1 rfl
        · simp at h
      refine ⟨Or.inr (Or.inr ⟨h0, h1, h2⟩), fun t ↦ ?_⟩
      rw [sigma_clause_eval Ψ α c t]
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht
      · simpa [ht, slotPermIdx, beq_false_of_ne h0, beq_false_of_ne h1, clauseLitAt, cl, x0, x1]
          using hσ0
      · simpa [ht, slotPermIdx, beq_false_of_ne h0, beq_false_of_ne h1, clauseLitAt, cl, x1, x2]
          using hσ1
      · simpa [ht, slotPermIdx, beq_false_of_ne h0, beq_false_of_ne h1, clauseLitAt, cl, x0, x2]
          using hσ2

/-- Exact parsimoniousness of `oneInThreeSATToThreeDM`:
`countThreeDM (oneInThreeSATToThreeDM Ψ) = countOneInThreeSAT Ψ`. -/
theorem countThreeDM_oneInThreeSATToThreeDM (Ψ : OneInThreeSATInstance) :
    countThreeDM (oneInThreeSATToThreeDM Ψ) = countOneInThreeSAT Ψ := by
  classical
  rw [countThreeDM_eq_card_perm_pair, countOneInThreeSAT_def]
  by_cases hn : Ψ.numVars = 0
  · have hE : oneInThreeSATToThreeDM Ψ = ⟨1, {(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)}⟩ := by
      rw [oneInThreeSATToThreeDM_def, dite_eq_left hn]
    rw [hE]; dsimp only
    have hcl : Ψ.clauses = [] := by
      cases hc : Ψ.clauses with | nil => rfl | cons c _ => exact Fin.elim0 (hn ▸ c.1.1)
    have h1 : (Finset.univ.filter fun p : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 1) ↦
        ∀ x : Fin 1, (x, p.1 x, p.2 x) ∈
          ({(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)} :
            Finset (Fin 1 × Fin 1 × Fin 1))) = {(1, 1)} := by
      ext ⟨σ, τ⟩; simp [Subsingleton.elim σ 1, Subsingleton.elim τ 1, Fin.eq_zero]
    rw [h1, Finset.card_singleton]; simp [hcl, hn]
  · set R := 3 * Ψ.clauses.length + 1; set k := 2 * (Ψ.numVars * R)
    let e : Fin Ψ.numVars × Fin R × Bool ≃ Fin k := equiv3DM Ψ.numVars R (by omega)
    let V := Fin Ψ.numVars × Fin R × Bool
    let edgeV (x y z : V) : Prop :=
      is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 y.1.val y.2.1.val y.2.2
        z.1.val z.2.1.val z.2.2 = true
    have hE : oneInThreeSATToThreeDM Ψ = ⟨k, Finset.univ.filter fun t ↦
        edgeV (e.symm t.1) (e.symm t.2.1) (e.symm t.2.2)⟩ := by
      rw [oneInThreeSATToThreeDM_def, dite_eq_right hn]
    rw [hE]; dsimp only
    have hperm_eq :
        (Finset.univ.filter fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) ↦
          ∀ x : Fin k, (x, p.1 x, p.2 x) ∈ (Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦
            edgeV (e.symm t.1) (e.symm t.2.1) (e.symm t.2.2))).card =
        (Finset.univ.filter fun p : Equiv.Perm V × Equiv.Perm V ↦
          ∀ x : V, edgeV x (p.1 x) (p.2 x)).card := by
      symm
      refine Finset.card_bij
        (fun (p : Equiv.Perm V × Equiv.Perm V) _ ↦ (e.permCongr p.1, e.permCongr p.2)) ?_ ?_ ?_
      · intro ⟨σ, τ⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact fun xk ↦ by simpa [Equiv.permCongr_apply] using hp (e.symm xk)
      · intro ⟨σ₁, τ₁⟩ _ ⟨σ₂, τ₂⟩ _ h
        exact Prod.ext (e.permCongr.injective (Prod.mk.inj h).1)
          (e.permCongr.injective (Prod.mk.inj h).2)
      · intro ⟨σ, τ⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(e.permCongr.symm σ, e.permCongr.symm τ), ?_,
          Prod.ext (e.permCongr.apply_symm_apply σ) (e.permCongr.apply_symm_apply τ)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun x ↦ by simpa [Equiv.permCongr_symm_apply] using hp (e x)
    rw [hperm_eq]; symm
    refine Finset.card_bij (fun α _ ↦ (mk3DMSigma Ψ α, mk3DMTau Ψ α)) ?_ ?_ ?_
    · intro α hα; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
      intro ⟨v, j, b⟩; cases b
      · change is3DMEdgePred Ψ v.val j.val false _ _ _ _ _ _ = true
        rw [is3DMEdgePred_gear]
        cases hαv : α v <;> simp [mk3DMSigma, mk3DMSigmaGo, gearShift, mk3DMTau, hαv]
      · by_cases hs : isClauseSlot Ψ v j
        · rcases hs with ⟨hlt, hv⟩
          let c : Fin Ψ.clauses.length := ⟨j.val / 3, by omega⟩
          let t : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
          have hj : (⟨3 * c.val + t.val, by omega⟩ : Fin R) = j := Fin.ext (by dsimp [c, t]; omega)
          let cl := Ψ.clauses[c.val]'c.isLt
          have hvt : v = (clauseLitAt cl t.val).1 := hv
          have hv' : v.val = (clauseLitAt cl t.val).1.val := congrArg Fin.val hvt
          have hj' : j.val = (⟨3 * c.val + t.val, by omega⟩ : Fin R).val :=
            congrArg Fin.val hj.symm
          change is3DMEdgePred Ψ v.val j.val true (mk3DMSigma Ψ α (v, j, true)).1.val
            (mk3DMSigma Ψ α (v, j, true)).2.1.val (mk3DMSigma Ψ α (v, j, true)).2.2
            (mk3DMTau Ψ α (v, j, true)).1.val (mk3DMTau Ψ α (v, j, true)).2.1.val
            (mk3DMTau Ψ α (v, j, true)).2.2 = true
          have hσt : (mk3DMSigma Ψ α) (v, j, true) =
              (mk3DMSigma Ψ α) ((clauseLitAt cl t.val).1, ⟨3 * c.val + t.val, by omega⟩, true) :=
            congrArg (mk3DMSigma Ψ α) (Prod.ext hvt (Prod.ext hj.symm rfl))
          rw [hσt, sigma_clause_eval Ψ α c t]
          have hgoal : is3DMEdgePred Ψ (clauseLitAt cl t.val).1.val
              (⟨3 * c.val + t.val, by omega⟩ : Fin R).val true
              (clauseLitAt cl (slotPermIdx (α cl.1.1 == cl.1.2)
                (α cl.2.1.1 == cl.2.1.2) true t.val).val).1.val
              (⟨3 * c.val + (slotPermIdx (α cl.1.1 == cl.1.2)
                (α cl.2.1.1 == cl.2.1.2) true t.val).val, by omega⟩ : Fin R).val true
              (mk3DMTau Ψ α (v, j, true)).1.val (mk3DMTau Ψ α (v, j, true)).2.1.val
              (mk3DMTau Ψ α (v, j, true)).2.2 = true := by
            refine (is3DMEdgePred_clauseSlot Ψ c t _ _ _ _ _ _).mpr ?_
            have hτ1 : (mk3DMTau Ψ α (v, j, true)).1 = (clauseLitAt cl t.val).1 := by
              simp [mk3DMTau, hvt]
            have hτ2 : (mk3DMTau Ψ α (v, j, true)).2.1 = ⟨3 * c.val + t.val, by omega⟩ := by
              simp [mk3DMTau, hj]
            have hτ3 : (mk3DMTau Ψ α (v, j, true)).2.2 = α (clauseLitAt cl t.val).1 := by
              simp [mk3DMTau, hvt]
            refine ⟨hτ1, hτ2, rfl, ?_⟩
            rw [hτ3]
            rcases OneInThreeClause.satisfies_iff.mp (hα cl (List.getElem_mem c.isLt)) with
              ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
            · rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht <;>
                simp [ht, slotPermIdx, clauseLitAt, h0, h1, h2, cl]
            · rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht <;>
                simp [ht, slotPermIdx, beq_false_of_ne h0, clauseLitAt, h0, h1, h2, cl]
            · rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht <;>
                simp [ht, slotPermIdx, beq_false_of_ne h0, beq_false_of_ne h1, clauseLitAt,
                  h0, h1, h2, cl]
          simpa [hv', hj', cl] using hgoal
        · change is3DMEdgePred Ψ v.val j.val true _ _ _ _ _ _ = true
          rw [is3DMEdgePred_nonSlot Ψ v _ _ j _ _ _ _ hs]
          by_cases hlt : j.val < 3 * Ψ.clauses.length
          · simp [mk3DMSigma, mk3DMSigmaGo, mk3DMTau, hlt, show v ≠ _ from fun he ↦ hs ⟨hlt, he⟩]
          · simp [mk3DMSigma, mk3DMSigmaGo, mk3DMTau, hlt]
    · intro α₁ _ α₂ _ heq; funext v
      simpa [mk3DMTau] using congrArg
        (fun p : Equiv.Perm V × Equiv.Perm V ↦ (p.2 (v, ⟨0, by omega⟩, true)).2.2) heq
    · intro ⟨σ, τ⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hgear (v : Fin Ψ.numVars) (j : Fin R) :=
        (is3DMEdgePred_gear Ψ v (σ (v, j, false)).1 (τ (v, j, false)).1
          j (σ (v, j, false)).2.1 (τ (v, j, false)).2.1
          (σ (v, j, false)).2.2 (τ (v, j, false)).2.2).mp (hp (v, j, false))
      let α : Fin Ψ.numVars → Bool := fun v ↦ !(τ (v, ⟨0, by omega⟩, false)).2.2
      have hgear_const (v : Fin Ψ.numVars) (j : Fin R) : (τ (v, j, false)).2.2 = !(α v) := by
        have hstep (i : Fin R) (hi : (τ (v, i, false)).2.2 = true) :
            (τ (v, ⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩, false)).2.2 = true := by
          set i' : Fin R := ⟨(i.val + 1) % R, Nat.mod_lt _ (by omega)⟩
          by_cases heq : i' = i
          · rwa [heq]
          · have hgi := hgear v i; have hgi' := hgear v i'
            have hσi : σ (v, i, false) = (v, i', false) :=
              hgi.2.2.2.2.elim (fun ⟨_, hf⟩ ↦ absurd (hi.symm.trans hf) (by decide))
                fun ⟨hy, _⟩ ↦ Prod.ext hgi.2.2.2.1 (Prod.ext (Fin.ext hy) hgi.2.2.1)
            refine hgi'.2.2.2.2.elim (fun ⟨hy', _⟩ ↦ ?_) fun h ↦ h.2
            have hEq := σ.injective (hσi.trans
              (Prod.ext hgi'.2.2.2.1 (Prod.ext hy' hgi'.2.2.1)).symm)
            exact absurd (congrArg (fun p : V ↦ p.2.1) hEq).symm heq
        have hiter : ∀ (d : ℕ) (i : Fin R), (τ (v, i, false)).2.2 = true →
            (τ (v, ⟨(i.val + d) % R, Nat.mod_lt _ (by omega)⟩, false)).2.2 = true := fun d ↦ by
          induction d with
          | zero => intro i hi; simpa [Nat.mod_eq_of_lt i.isLt] using hi
          | succ d ih =>
            intro i hi
            have h1 := hstep ⟨(i.val + d) % R, Nat.mod_lt _ (by omega)⟩ (ih i hi)
            have hfin : (⟨((i.val + d) % R + 1) % R, Nat.mod_lt _ (by omega)⟩ : Fin R) =
                ⟨(i.val + (d + 1)) % R, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext (by dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
            rwa [hfin] at h1
        dsimp only [α]; rw [Bool.not_not]
        cases h0 : (τ (v, ⟨0, by omega⟩, false)).2.2
        · cases hj : (τ (v, j, false)).2.2
          · rfl
          · have h0' : (τ (v, ⟨0, by omega⟩, false)).2.2 = true := by
              simpa [show j.val + (R - j.val) = R by omega, Nat.mod_self] using
                hiter (R - j.val) j hj
            exact absurd (h0.symm.trans h0') (by decide)
        · simpa [Nat.zero_add, Nat.mod_eq_of_lt j.isLt] using hiter j.val ⟨0, by omega⟩ h0
      have hτ_eq : mk3DMTau Ψ α = τ := by
        refine Equiv.ext fun ⟨v, j, b⟩ ↦ ?_; cases b
        · exact Prod.ext (hgear v j).1.symm (Prod.ext (hgear v j).2.1.symm (hgear_const v j).symm)
        · have h12 : (τ (v, j, true)).1 = v ∧ (τ (v, j, true)).2.1 = j := by
            by_contra hne; have hx := hp (v, j, true); unfold edgeV is3DMEdgePred at hx
            simp [fin_pair_decide_false hne] at hx
          have hne : τ (v, j, true) ≠ τ (v, j, false) :=
            τ.injective.ne fun h ↦ Bool.noConfusion (congrArg (fun p : V ↦ p.2.2) h)
          have hgf : τ (v, j, false) = (v, j, !(α v)) :=
            Prod.ext (hgear v j).1 (Prod.ext (hgear v j).2.1 (hgear_const v j))
          have hbt : (τ (v, j, true)).2.2 = α v := Classical.byContradiction fun hnb ↦ by
            have hb' : (τ (v, j, true)).2.2 = !(α v) := by
              cases h1 : (τ (v, j, true)).2.2 <;> cases h2 : α v <;> simp_all
            exact hne ((Prod.ext h12.1 (Prod.ext h12.2 hb')).trans hgf.symm)
          exact Prod.ext h12.1.symm (Prod.ext h12.2.symm hbt.symm)
      have hcl_info := clause_sigma_unique Ψ α σ τ hp hτ_eq
      have hσ_eq : mk3DMSigma Ψ α = σ := by
        refine Equiv.ext fun ⟨v, j, b⟩ ↦ ?_; cases b
        · have hg := hgear v j; have htb := hgear_const v j
          cases hαv : α v <;> rw [hαv] at htb
          · rcases hg.2.2.2.2 with ⟨_, hf⟩ | ⟨hy, _⟩
            · exact absurd (htb.symm.trans hf) (by decide)
            · have hσv : σ (v, j, false) = (v, ⟨(j.val + 1) % R, Nat.mod_lt _ (by omega)⟩, false) :=
                Prod.ext hg.2.2.2.1 (Prod.ext (Fin.ext hy) hg.2.2.1)
              rw [hσv]
              simp only [mk3DMSigma, Equiv.coe_fn_mk, mk3DMSigmaGo, Bool.not_false, ↓reduceIte,
                gearShift, hαv, Bool.false_eq_true]
              rfl
          · rcases hg.2.2.2.2 with ⟨hy, _⟩ | ⟨_, ht⟩
            · have hσv : σ (v, j, false) = (v, j, false) :=
                Prod.ext hg.2.2.2.1 (Prod.ext hy hg.2.2.1)
              rw [hσv]; simp [mk3DMSigma, mk3DMSigmaGo, gearShift, hαv]
            · exact absurd (htb.symm.trans ht) (by decide)
        · by_cases hs : isClauseSlot Ψ v j
          · rcases hs with ⟨hlt, hv⟩
            let c : Fin Ψ.clauses.length := ⟨j.val / 3, by omega⟩
            let t : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
            have hj : (⟨3 * c.val + t.val, by omega⟩ : Fin R) = j :=
              Fin.ext (by dsimp [c, t]; omega)
            have hp_eq : (v, j, true) =
                ((clauseLitAt (Ψ.clauses[c.val]'c.isLt) t.val).1,
                  ⟨3 * c.val + t.val, by omega⟩, true) :=
              Prod.ext hv (Prod.ext hj.symm rfl)
            rw [hp_eq]; exact ((hcl_info c).2 t).symm
          · have hns := (is3DMEdgePred_nonSlot Ψ v _ _ j _ _ _ _ hs).mp (hp (v, j, true))
            have hσid : σ (v, j, true) = (v, j, true) :=
              Prod.ext hns.2.2.2.1 (Prod.ext hns.2.2.2.2 hns.2.2.1)
            by_cases hlt : j.val < 3 * Ψ.clauses.length
            · simpa [mk3DMSigma, mk3DMSigmaGo, hlt, show v ≠ _ from fun he ↦ hs ⟨hlt, he⟩]
                using hσid.symm
            · simpa [mk3DMSigma, mk3DMSigmaGo, hlt] using hσid.symm
      refine ⟨α, ?_, Prod.ext hσ_eq hτ_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro c hc; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; exact (hcl_info ⟨j, hj⟩).1

private def edgeBitAt (Ψ : OneInThreeSATInstance) (idx : ℕ) : Bool :=
  let R := 3 * Ψ.clauses.length + 1; let k := 2 * (Ψ.numVars * R)
  let x := idx / (k * k) % k; let y := idx / k % k; let z := idx % k
  is3DMEdgePred Ψ (x / 2 / R) (x / 2 % R) (decide (x % 2 = 1))
    (y / 2 / R) (y / 2 % R) (decide (y % 2 = 1)) (z / 2 / R) (z / 2 % R) (decide (z % 2 = 1))

private def oneInThreeThreeDMBits (Ψ : OneInThreeSATInstance) : List Bool :=
  let k := 2 * (Ψ.numVars * (3 * Ψ.clauses.length + 1))
  encodeUnaryToken k ++ (List.range (k * k * k)).map (edgeBitAt Ψ)

private lemma computableInPolyTime_oneInThreeThreeDMBits :
    ComputableInPolyTime encodeOneInThreeSAT (id : List Bool → List Bool)
      oneInThreeThreeDMBits := by
  have hn := computableInPolyTime_numVars_oneInThreeSAT
  have hm := computableInPolyTime_numClauses_oneInThreeSAT
  have hR := padd (pmul (pconst 3) hm) (pconst 1)
  have hk := pmul (pconst 2) (pmul hn hR); have hk3 := pmul (pmul hk hk) hk
  let encP := encodeProdList encodeOneInThreeSAT unaryUnit
  have hΨP : ComputableInPolyTime encP encodeOneInThreeSAT
      (fun p : OneInThreeSATInstance × ℕ ↦ p.1) := pfst
  have hmP := hΨP.comp hm; have hRP := hΨP.comp hR
  have hkP := hΨP.comp hk; have hk2P := pmul hkP hkP
  have hx := pmod (pdiv psnd hk2P) hkP
  have hy := pmod (pdiv psnd hkP) hkP; have hz := pmod psnd hkP
  have hvx := pdiv (pdiv hx (pconst 2)) hRP; have hjx := pmod (pdiv hx (pconst 2)) hRP
  have hbx := peq (pmod hx (pconst 2)) (pconst 1)
  have hvy := pdiv (pdiv hy (pconst 2)) hRP; have hjy := pmod (pdiv hy (pconst 2)) hRP
  have hby := peq (pmod hy (pconst 2)) (pconst 1)
  have hvz := pdiv (pdiv hz (pconst 2)) hRP; have hjz := pmod (pdiv hz (pconst 2)) hRP
  have hbz := peq (pmod hz (pconst 2)) (pconst 1)
  have hc := pdiv hjx (pconst 3); have ht := pmod hjx (pconst 3); have hΨc := hΨP.prodMk hc
  have hv0 := hΨc.comp computableInPolyTime_oneInThreeLit1Var
  have hp0 := hΨc.comp computableInPolyTime_oneInThreeLit1Pol
  have hv1 := hΨc.comp computableInPolyTime_oneInThreeLit2Var
  have hp1 := hΨc.comp computableInPolyTime_oneInThreeLit2Pol
  have hv2 := hΨc.comp computableInPolyTime_oneInThreeLit3Var
  have hp2 := hΨc.comp computableInPolyTime_oneInThreeLit3Pol
  have hvt := ComputableInPolyTime.ite (peq ht (pconst 0)) hv0
    (ComputableInPolyTime.ite (peq ht (pconst 1)) hv1 hv2)
  have hpt := ComputableInPolyTime.ite (peq ht (pconst 0)) hp0
    (ComputableInPolyTime.ite (peq ht (pconst 1)) hp1 hp2)
  have hzx := (peq hvz hvx).and (peq hjz hjx)
  have hgear := (hby.not.and (peq hvy hvx)).and
    (((peq hjy hjx).and hbz.not).or ((peq hjy (pmod (padd hjx (pconst 1)) hRP)).and hbz))
  have hinCl := (plt hjx (pmul (pconst 3) hmP)).and (peq hvx hvt)
  have h3c := pmul (pconst 3) hc
  have hy0 := (peq hvy hv0).and (peq hjy h3c)
  have hy1 := (peq hvy hv1).and (peq hjy (padd h3c (pconst 1)))
  have hy2 := (peq hvy hv2).and (peq hjy (padd h3c (pconst 2)))
  have hcl := ComputableInPolyTime.ite (hbz.beq_bool hpt) hy0
    ((((peq ht (pconst 0)).and hy1).or ((peq ht (pconst 1)).and (hy1.or hy2))).or
      ((peq ht (pconst 2)).and hy2))
  have hbit : ComputableInPolyTime encP encodeBool (fun p ↦ edgeBitAt p.1 p.2) :=
    (ComputableInPolyTime.ite hzx.not (pconst false)
      (ComputableInPolyTime.ite hbx.not hgear (ComputableInPolyTime.ite hby.not (pconst false)
        (ComputableInPolyTime.ite hinCl.not ((peq hvy hvx).and (peq hjy hjx)) hcl)))).of_eq
      fun _ ↦ rfl
  exact (papp (petok hk) (hk3.build_bool_list hbit)).of_eq fun _ ↦ rfl

/-- The parsimonious reduction `oneInThreeSATToThreeDM` is computable in polynomial time. -/
theorem computableInPolyTime_oneInThreeSATToThreeDM :
    ComputableInPolyTime encodeOneInThreeSAT encodeThreeDMHypergraph oneInThreeSATToThreeDM := by
  have hn := computableInPolyTime_numVars_oneInThreeSAT
  refine pof_encode_eq (ComputableInPolyTime.ite (peq hn (pconst 0)) (pconst [true, false, true])
    computableInPolyTime_oneInThreeThreeDMBits) fun Ψ ↦ ?_
  by_cases h0 : Ψ.numVars = 0
  · have hE : oneInThreeSATToThreeDM Ψ = ⟨1, {(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)}⟩ := by
      rw [oneInThreeSATToThreeDM_def, dite_eq_left h0]
    have ht0 : decide (Ψ.numVars = 0) = true := decide_eq_true h0
    rw [hE, ite_eq_left ht0, encodeThreeDMHypergraph_def, encodeUnaryToken_def]
    simp only [one_mul, List.range_one, List.map_cons, List.map_nil, dite_eq_right
      (one_ne_zero : (1 : ℕ) ≠ 0), Finset.mem_singleton, decide_true]; rfl
  · set R := 3 * Ψ.clauses.length + 1; set k := 2 * (Ψ.numVars * R)
    let e : Fin Ψ.numVars × Fin R × Bool ≃ Fin k := equiv3DM Ψ.numVars R (by omega)
    have hE : oneInThreeSATToThreeDM Ψ = ⟨k, Finset.univ.filter fun t ↦
        let x := e.symm t.1; let y := e.symm t.2.1; let z := e.symm t.2.2
        is3DMEdgePred Ψ x.1.val x.2.1.val x.2.2 y.1.val y.2.1.val y.2.2
          z.1.val z.2.1.val z.2.2 = true⟩ := by
      rw [oneInThreeSATToThreeDM_def, dite_eq_right h0]
    have hf0 : decide (Ψ.numVars = 0) = false := decide_eq_false h0
    have hk0 : k ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero h0 (by omega))
    rw [hE, ite_eq_right (by rw [hf0]; decide), encodeThreeDMHypergraph_def]
    dsimp only [oneInThreeThreeDMBits]; congr 1
    refine List.map_congr_left fun idx _ ↦ ?_
    rw [dite_eq_right_of_eq_false (eq_false hk0)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl

/-! ### Section 2: Composed Parsimonious Chain and Non-Vacuity Witnesses -/

/-- Composed parsimonious reduction from `#CircuitSAT` to covering `#3DM`. -/
def circuitSATToThreeDM (C : CircuitSATInstance) : ThreeDMHypergraph :=
  oneInThreeSATToThreeDM (circuitSATToOneInThreeSAT C)

lemma circuitSATToThreeDM_def (C : CircuitSATInstance) :
    circuitSATToThreeDM C = oneInThreeSATToThreeDM (circuitSATToOneInThreeSAT C) := rfl

@[simp, grind =]
theorem circuitSATToThreeDM_k (C : CircuitSATInstance) :
    (circuitSATToThreeDM C).k = (oneInThreeSATToThreeDM (circuitSATToOneInThreeSAT C)).k := rfl

/-- `circuitSATToThreeDM C` has positive coordinate size `1 ≤ k`. -/
theorem circuitSATToThreeDM_k_pos (C : CircuitSATInstance) :
    1 ≤ (circuitSATToThreeDM C).k :=
  oneInThreeSATToThreeDM_k_pos _

/-- `circuitSATToThreeDM C` covers all three coordinates of `Fin k`. -/
theorem circuitSATToThreeDM_covers (C : CircuitSATInstance) : (circuitSATToThreeDM C).Covers :=
  oneInThreeSATToThreeDM_covers _

/-- Exact parsimoniousness of the full chain `#CircuitSAT → Covering #3DM`:
`countThreeDM (circuitSATToThreeDM C) = countCircuitSAT C`. -/
theorem countThreeDM_circuitSATToThreeDM (C : CircuitSATInstance) :
    countThreeDM (circuitSATToThreeDM C) = countCircuitSAT C := by
  rw [circuitSATToThreeDM_def, countThreeDM_oneInThreeSATToThreeDM,
    countOneInThreeSAT_circuitSATToOneInThreeSAT]

/-- The composed parsimonious reduction `circuitSATToThreeDM` is computable in polynomial time. -/
theorem computableInPolyTime_circuitSATToThreeDM :
    ComputableInPolyTime encodeCircuitSAT encodeThreeDMHypergraph circuitSATToThreeDM :=
  computableInPolyTime_circuitSATToOneInThreeSAT.comp computableInPolyTime_oneInThreeSATToThreeDM

/-- Concrete 1-input identity circuit witness (`countCircuitSAT = 1`). -/
def idCircuitSATWitness : CircuitSATInstance :=
  ⟨1, ⟨0, fun k ↦ Fin.elim0 k, .input ⟨0, by omega⟩⟩⟩

/-- Concrete 2-input disjunction circuit witness (`countCircuitSAT = 3`). -/
def orCircuitSATWitness : CircuitSATInstance :=
  ⟨2, ⟨1, fun _ ↦ .sup (.input ⟨0, by omega⟩) (.input ⟨1, by omega⟩), .gate ⟨0, by omega⟩⟩⟩

/-- Concrete non-vacuity check: `idCircuitSATWitness` has exact count `1` across the entire
parsimonious chain `#CircuitSAT → #1-in-3SAT → Covering #3DM`. -/
theorem idCircuitSATWitness_counts :
    countCircuitSAT idCircuitSATWitness = 1 ∧
    countOneInThreeSAT (circuitSATToOneInThreeSAT idCircuitSATWitness) = 1 ∧
    countThreeDM (circuitSATToThreeDM idCircuitSATWitness) = 1 ∧
    (circuitSATToThreeDM idCircuitSATWitness).Covers := by
  have hc : countCircuitSAT idCircuitSATWitness = 1 := by decide
  exact ⟨hc, by rw [countOneInThreeSAT_circuitSATToOneInThreeSAT, hc],
    by rw [countThreeDM_circuitSATToThreeDM, hc], circuitSATToThreeDM_covers _⟩

/-- Concrete non-vacuity check: `orCircuitSATWitness` has exact count `3` across the entire
parsimonious chain `#CircuitSAT → #1-in-3SAT → Covering #3DM`. -/
theorem orCircuitSATWitness_counts :
    countCircuitSAT orCircuitSATWitness = 3 ∧
    countOneInThreeSAT (circuitSATToOneInThreeSAT orCircuitSATWitness) = 3 ∧
    countThreeDM (circuitSATToThreeDM orCircuitSATWitness) = 3 ∧
    (circuitSATToThreeDM orCircuitSATWitness).Covers := by
  have hc : countCircuitSAT orCircuitSATWitness = 3 := by
    rw [countCircuitSAT_def]
    have hcongr : (Finset.univ.filter fun x : Fin 2 → Bool ↦
          (⟨1, fun _ ↦ .sup (.input ⟨0, by omega⟩) (.input ⟨1, by omega⟩),
            .gate ⟨0, by omega⟩⟩ : BooleanCircuit.Circuit (Fin 2)).eval x = true) =
        Finset.univ.filter fun x : Fin 2 → Bool ↦ (x 0 || x 1) = true := by
      refine Finset.filter_congr fun x _ ↦ ?_
      have hev : (⟨1, fun _ ↦ .sup (.input ⟨0, by omega⟩) (.input ⟨1, by omega⟩),
          .gate ⟨0, by omega⟩⟩ : BooleanCircuit.Circuit (Fin 2)).eval x = (x 0 || x 1) := by
        rw [BooleanCircuit.Circuit.eval_def, BooleanCircuit.Circuit.wireVal_gate,
          BooleanCircuit.Circuit.gateVal_eq, BooleanCircuit.Gate.evalVal_sup,
          BooleanCircuit.Wire.evalVal_input, BooleanCircuit.Wire.evalVal_input]
        rfl
      rw [hev]
    change (Finset.univ.filter fun x : Fin 2 → Bool ↦
      (⟨1, fun _ ↦ .sup (.input ⟨0, by omega⟩) (.input ⟨1, by omega⟩),
        .gate ⟨0, by omega⟩⟩ : BooleanCircuit.Circuit (Fin 2)).eval x = true).card = 3
    rw [hcongr]; decide
  exact ⟨hc, by rw [countOneInThreeSAT_circuitSATToOneInThreeSAT, hc],
    by rw [countThreeDM_circuitSATToThreeDM, hc], circuitSATToThreeDM_covers _⟩

end Computability
