module

public import PaperLib.Computability.Complexity.CookLevin.ParsimoniousTableau
public import PaperLib.Computability.Complexity.CookLevin.PolyTime
public import PaperLib.Computability.Complexity.SharpP

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.OracleReducible
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial-Time Parsimonious Cook–Levin Reduction

Proves polynomial-time constructibility of the parsimonious Cook–Levin 3-SAT tableau
(`Computability.computableInPolyTime_parsTableauInstance`) from any finite-alphabet encoding
`ea : α → List αΓ`, and establishes the parsimonious `#P`-to-3-SAT cardinality reduction
(`Computability.polyTimeParsimonious_of_inSharpP_threeSAT`) under standard Lean axioms.

## Main declarations

- `Computability.computableInPolyTime_parsTableauInstance`: unconditional polynomial-time
  computability of
  `x ↦ (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).parsTableauInstance`.
- `Computability.polyTimeParsimonious_of_inSharpP_threeSAT`: every `f ∈ InSharpP ea` admits a
  polynomial-time reduction `red : α → ThreeSATInstance` preserving exact assignment cardinality
  `f x = Nat.card {τ : Fin (red x).numVars → Bool // ∀ c ∈ (red x).clauses, c.Satisfies τ}`.

## References

* Stephen A. Cook (1971), The complexity of theorem-proving procedures, STOC 1971 — foundational
  Cook–Levin theorem (missing from docstring and JSONL annotations).
* Leonid A. Levin (1973), Universal sequential search problems, Problems of Information
  Transmission 9(3) — independent formulation of NP-completeness / Cook–Levin reduction.
* Leslie G. Valiant (1979), The complexity of computing the permanent, Theoretical Computer
  Science 8(2) — foundational definition of #P and parsimonious completeness of #3-SAT.
* Lennard Gäher & Fabian Kunze (2021), Mechanising Complexity Theory: The Cook-Levin Theorem in
  Coq (CPP 2021) / Frank J. Balbach (Isabelle/AFP), The Cook-Levin Theorem — landmark prior
  mechanizations of Cook–Levin.
* Prior mechanization — Coq (CPP 2021 / Coq Library of Undecidability Proofs): Lennard Gäher &
  Fabian Kunze, 'Mechanising Complexity Theory: The Cook-Levin Theorem in Coq' (decision
  Cook–Levin)
* Prior mechanization — Isabelle/HOL (Archive of Formal Proofs): Frank J. Balbach, 'The
  Cook-Levin Theorem' (decision Cook–Levin)
-/

public section

namespace Computability

open Turing

/-! ### Section 1: List `zipIdx` Splitting & Local Polytime Combinators -/

private lemma zipIdx_append_flatMap {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, List.flatMap_append]

private lemma map_range_zipIdx {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
      (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

private lemma pmap_range_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ List.range n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((List.range n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (Nat.zero_lt_succ m)
    have hpmap : (List.range (m + 1)).pmap f hmem =
        (List.range (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, Nat.zero_add,
        fTot, dite_eq_left hi]
    rw [hpmap, map_range_zipIdx fTot (m + 1) 0 k, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m + 1 := List.mem_range.mp hi
    simp only [Nat.zero_add, fTot, dite_eq_left hi']
    exact hFG i hi'

private lemma map_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).map f =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

private lemma pmap_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ List.finRange n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)), k + i) =
      G i) :
    (((List.finRange n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).pmap f hmem =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)))
        (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap _ _ k F G hFG

private lemma flatMap_const_length_zipIdx_flatMap {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F =
      (List.finRange n).flatMap fun t ↦ ((f t).zipIdx (k + t.val * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [List.flatMap_cons, zipIdx_append_flatMap, hlen x, ih (k₀ + c),
        List.zipIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [List.zipIdx_cons, List.flatMap_cons, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [Nat.add_one_mul]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (List.finRange n) k]
  have hfin : (List.finRange n).zipIdx 0 = (List.finRange n).map fun t ↦ (t, t.val) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfin, List.flatMap_map]

private lemma flatMap_const_length_zipIdx_range {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  rw [flatMap_const_length_zipIdx_flatMap f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hG t ht

private lemma length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst' [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma plt' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp' {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private noncomputable def parsClauses (B : ℕ) {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (GadgetClause arity) :=
  parsCompiledClauses B R

private lemma parsClauses_eq (B : ℕ) {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    parsClauses B R = parsCompiledClauses B R := rfl

attribute [irreducible] parsClauses

private lemma pencodeParsRel [Finite αΓ] (B : ℕ) {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B R) (fun i ↦ wires i x) (auxBase x)) :=
  computableInPolyTime_encodeGadget (parsClauses B R) wires auxBase hw ha

private lemma pfinFlatMap [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, ComputableInPolyTime ea (id : List Bool → List Bool) (f k)) →
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => pconst' []
  | _ + 1, f, hf =>
    (papp' (hf 0) (pfinFlatMap (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

private def finCascade {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else finCascade pred branch r (Nat.le_of_lt hr) x

private lemma finCascade_eq {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.val < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      finCascade pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [finCascade]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.val ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [ite_eq_right (by simp [hcr])]
      exact finCascade_eq pred branch r (Nat.le_of_lt hr) x c (by omega) hpred

private lemma pfinCascade [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, ComputableInPolyTime ea encodeBool (pred c))
    (hbr : ∀ c, ComputableInPolyTime ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      ComputableInPolyTime ea (id : List Bool → List Bool) (finCascade pred branch r hr)
  | 0, _ => pconst' []
  | r + 1, hr =>
    ComputableInPolyTime.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (pfinCascade pred branch hpred hbr r (Nat.le_of_lt hr))

end LocalCombinators

/-! ### Section 2: Polynomial-Time Computability of `parsTableauInstance` -/

section ParsTableauPolyTime

private noncomputable def encParsSlot {N₀ : ℕ} (B : ℕ) (p : GSpec N₀ × ℕ) : List Bool :=
  encodeGadget (parsClauses B p.1.2.1) (fun i ↦ (p.1.2.2 i).val) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

private abbrev vP (x : α) : TableauParams tm :=
  verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x

private lemma polyTime_vP_Q :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).Q) :=
  computableInPolyTime_evalPoly_unary ea q

private lemma polyTime_vP_T :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).T) :=
  (pmul' (pconst' M.maxDepth)
    (computableInPolyTime_evalPoly_unary ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
      simp [vP, Polynomial.eval_comp]

private lemma polyTime_vP_S :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
  padd' (padd' (padd' (computableInPolyTime_length ea)
    (polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime))
    (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime)) (pconst' 1)

private lemma polyTime_vP_rowStride :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).rowStride) :=
  (padd' (pconst' (microBCtrl M + microBSym M))
    (pmul' (pmul' (pconst' M.nK) (polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime))
      (pconst' (microBSym M)))).of_eq fun x ↦ by
        rw [TableauParams.rowStride_def]; simp [vP]

private lemma polyTime_vP_numBaseVars :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars) :=
  (pmul' (padd' (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime) (pconst' 1))
    (polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime)).of_eq fun x ↦ by
      rw [TableauParams.numBaseVars_def]

private lemma parsInitCellGadget_eq_in {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.inSyms.length) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelFixSym P.M (some (P.inSyms[j]'hj1)),
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_left hk, dite_eq_left hj1]

private lemma parsInitCellGadget_eq_wit {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : j < P.inSyms.length + P.Q) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelWitnessCell P.M P.inR,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_left hk, dite_eq_right hj1, ite_eq_left hj2]

private lemma parsInitCellGadget_eq_none_ge {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : ¬ j < P.inSyms.length + P.Q) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelFixSym P.M none,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_left hk, dite_eq_right hj1, ite_eq_right hj2]

private lemma parsInitCellGadget_eq_none_ne {P : TableauParams tm}
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.parsInitCellGadget k j hj =
      ⟨microBSym P.M, parsRelFixSym P.M none,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.parsInitCellGadget_def]; dsimp only
  rw [ite_eq_right hk]

private lemma polyTime_parsBlock1 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt).zipIdx
        1).flatMap
        (encParsSlot (parsMicroAuxBound M inR isAcceptSym))) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  refine (pfinFlatMap (m := M.nK)
    (fun k x ↦ (((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt).zipIdx
      (1 + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (encParsSlot B))
    fun k ↦ ?_).of_eq fun x ↦
    (flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map
        fun j ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt)
      (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (encParsSlot B)).symm
  let eaJ := encodeProdList ea unaryUnit
  have hx : ComputableInPolyTime eaJ ea Prod.fst := pfst'
  have hj : ComputableInPolyTime eaJ unaryUnit Prod.snd := psnd'
  let cellWire (p : α × ℕ) (i : Fin (microBSym M)) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 k.val p.2 i.val
  have hwCell (i : Fin (microBSym M)) :
      ComputableInPolyTime eaJ unaryUnit (fun p : α × ℕ ↦ cellWire p i) :=
    (padd' (pconst' (microBCtrl M + microBSym M))
      (padd' (pmul' (padd' (pmul' (pconst' k.val) (hx.comp hS)) hj)
        (pconst' (microBSym M))) (pconst' i.val))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [TableauParams.cellVar_def]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (1 + k.val * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B
  have haux : ComputableInPolyTime eaJ unaryUnit auxSlot :=
    padd' (hx.comp hN0)
      (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' k.val) (hx.comp hS))) hj) (pconst' B))
  have hNone := pencodeParsRel B (parsRelFixSym M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := pencodeParsRel B (parsRelWitnessCell M inR)
    (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : ComputableInPolyTime eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        finCascade (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ encodeGadget (parsClauses B (parsRelFixSym M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine pfinCascade _ _ (fun c ↦ ?_)
      (fun c ↦ pencodeParsRel B (parsRelFixSym M (some c))
        (fun i p ↦ cellWire p i) auxSlot hwCell haux) M.C le_rfl
    have hmap : ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((computableInPolyTime_id (id : List αΓ → List αΓ)).comp
        (computableInPolyTime_map (fun a : αΓ ↦ decide (inL a = c)))).reencode fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp computableInPolyTime_list_getD
  have hBody := ComputableInPolyTime.ite (pconst' (decide (k = M.eK tm.k₀)))
    (ComputableInPolyTime.ite (plt' hj (hx.comp hn)) hInputSym
      (ComputableInPolyTime.ite (plt' hj (padd' (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.build_flatMap_bool hBody).of_eq fun x ↦ ?_
  symm
  refine map_finRange_zipIdx_flatMap
    (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt)
    (1 + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encParsSlot B) _
    fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR isAcceptSym q pTime x
  let kP : Fin P.M.nK := ⟨k.val, k.isLt⟩
  change encParsSlot B (P.parsInitCellGadget kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.inSyms.length := by simp [P, vP, hj1]
      rw [parsInitCellGadget_eq_in kP j hj_lt hk' hj1']
      dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
      rw [ite_eq_left (decide_eq_true hk), ite_eq_left (decide_eq_true hj1)]
      symm
      refine (finCascade_eq _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).isLt
        fun c' ↦ ?_).trans ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
      · have hsym : P.inSyms[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ (TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.inSyms.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.inSyms.length + P.Q := by simp [P, vP, hj2]
        rw [parsInitCellGadget_eq_wit kP j hj_lt hk' hj1' hj2']
        dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [ite_eq_left (decide_eq_true hk), ite_eq_right hnd1, ite_eq_left hd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.inSyms.length + P.Q) := by simp [P, vP, hj2]
        rw [parsInitCellGadget_eq_none_ge kP j hj_lt hk' hj1' hj2']
        dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [ite_eq_left (decide_eq_true hk), ite_eq_right hnd1, ite_eq_right hnd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [parsInitCellGadget_eq_none_ne kP j hj_lt hk']
    dsimp only [encParsSlot, cellWire, auxSlot, Function.comp_apply]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [ite_eq_right hnd]
    exact congrArg (fun w ↦ encodeGadget _ w _)
      (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)

private def parsStepStartIdx (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S +
    ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)

private def parsStepCellWireVal (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (microBCtrl M + 4 * microBSym M)) : ℕ :=
  let P := vP ea M inL inR hinR isAcceptSym q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.val < microBCtrl M then P.ctrlVar t i.val
  else if i.val < microBCtrl M + microBSym M then P.cellVar t k.val (j - 1) (i.val - microBCtrl M)
  else if i.val < microBCtrl M + 2 * microBSym M then
    P.cellVar t k.val j (i.val - (microBCtrl M + microBSym M))
  else if i.val < microBCtrl M + 3 * microBSym M then
    P.cellVar t k.val jRight (i.val - (microBCtrl M + 2 * microBSym M))
  else P.cellVar (t + 1) k.val j (i.val - (microBCtrl M + 3 * microBSym M))

private noncomputable def parsStepCellEncItem (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let B := parsMicroAuxBound M inR isAcceptSym
  let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
  let aux := P.numBaseVars +
    (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.val * P.S + j) * B
  let w := fun i ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      encodeGadget (parsClauses B (parsRelCell M k true true)) w aux
    else encodeGadget (parsClauses B (parsRelCell M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      encodeGadget (parsClauses B (parsRelCell M k false true)) w aux
    else encodeGadget (parsClauses B (parsRelCell M k false false)) w aux

private lemma polyTime_parsStepCellPart :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        (List.range (vP ea M inL inR hinR isAcceptSym q pTime p.1).S).flatMap fun j ↦
          parsStepCellEncItem ea M inL inR hinR isAcceptSym q pTime k p j) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSP : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let eaTJ := encodeProdList eaT unaryUnit
  refine pfinFlatMap _ fun k ↦ ?_
  have hCellBody : ComputableInPolyTime eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        parsStepCellEncItem ea M inL inR hinR isAcceptSym q pTime k q0.1 q0.2) := by
    have hp : ComputableInPolyTime eaTJ eaT Prod.fst := pfst'
    have hj : ComputableInPolyTime eaTJ unaryUnit Prod.snd := psnd'
    have hx' : ComputableInPolyTime eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : ComputableInPolyTime eaTJ unaryUnit (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).rowStride) := hx'.comp hRS
    have hjR : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      ComputableInPolyTime.ite (plt' (padd' hj (pconst' 1)) hS') (padd' hj (pconst' 1)) hj
    have hw (i : Fin (microBCtrl M + 4 * microBSym M)) :
        ComputableInPolyTime eaTJ unaryUnit
          (fun q0 ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) := by
      dsimp only [parsStepCellWireVal]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : ComputableInPolyTime eaTJ unaryUnit tF)
          (hjF : ComputableInPolyTime eaTJ unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaTJ unaryUnit
            (fun q0 ↦
              (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).cellVar (tF q0) k.val (jF q0) b) :=
        (padd' (padd' (pmul' htF hRS') (pconst' (microBCtrl M + microBSym M)))
          (padd' (pmul' (padd' (pmul' (pconst' k.val) hS') hjF) (pconst' (microBSym M)))
            (pconst' b))).of_eq fun _ ↦ by
              rw [TableauParams.cellVar_def]
              dsimp only [vP]
              simp only [verifierTableauParams_M]
              omega
      split_ifs
      · exact (padd' (pmul' ht' hRS') (pconst' i.val)).of_eq fun _ ↦ by
          rw [TableauParams.ctrlVar_def]
      · exact mkCell _ _ ht' (psub' hj (pconst' 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (padd' ht' (pconst' 1)) hj _
    have haux : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).numBaseVars +
            (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) +
              1 + M.nK + k.val * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S + q0.2) * B) :=
      padd' (hx'.comp hN0)
        (pmul' (padd' (padd' (padd' (padd' (hp.comp hSlotT) (pconst' 1)) (pconst' M.nK))
          (pmul' (pconst' k.val) hS')) hj) (pconst' B))
    let encG (z l : Bool) :=
      pencodeParsRel B (parsRelCell M k z l)
        (fun i q0 ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) _ hw haux
    exact (ComputableInPolyTime.ite (peq' hj (pconst' 0))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG true true) (encG true false))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [parsStepCellEncItem, B]
  exact hSP.build_flatMap_bool hCellBody

private lemma polyTime_parsBlock3 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt).zipIdx
        (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x)).flatMap
        (encParsSlot (parsMicroAuxBound M inR isAcceptSym))) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.val < microBCtrl M then P.ctrlVar p.2 i.val
    else if i.val < microBCtrl M + microBSym M then P.headVar p.2 (i.val - microBCtrl M)
    else P.ctrlVar (p.2 + 1) (i.val - (microBCtrl M + microBSym M))
  have hwCtrlStep (i : Fin (2 * microBCtrl M + microBSym M)) :
      ComputableInPolyTime eaT unaryUnit (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.val)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.val - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (pmul' (padd' htT (pconst' 1)) (hxT.comp hRS))
        (pconst' (i.val - (microBCtrl M + microBSym M)))).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
  have hCtrlPart := pencodeParsRel B (parsRelCtrl M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) * B)
    hwCtrlStep (padd' (hxT.comp hN0) (pmul' hSlotT (pconst' B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (microBCtrl M + 2 * microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.val < microBCtrl M then P.ctrlVar p.2 i.val
    else if i.val < microBCtrl M + microBSym M then P.headVar p.2 (i.val - microBCtrl M)
    else P.cellVar p.2 k.val 0 (i.val - (microBCtrl M + microBSym M))
  have hHeadPart : ComputableInPolyTime eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        encodeGadget (parsClauses B (parsRelHead M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
            (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) +
              1 + k.val) * B)) := by
    refine pfinFlatMap _ fun k ↦ pencodeParsRel B (parsRelHead M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (padd' (hxT.comp hN0) (pmul' (padd' (padd' hSlotT (pconst' 1)) (pconst' k.val)) (pconst' B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.val)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.val - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS))
        (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' k.val) (hxT.comp hS)) (pconst' (microBSym M)))
          (pconst' (i.val - (microBCtrl M + microBSym M))))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  have hCellPart := polyTime_parsStepCellPart ea M inL inR hinR isAcceptSym q pTime
  refine (hT.build_flatMap_bool (papp' (papp' hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T,
      ((vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    intro t
    exact TableauParams.length_parsStepGadgets _ t.val t.isLt
  refine flatMap_const_length_zipIdx_range
    (fun t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt) hstep_len
    (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x) (encParsSlot B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t ht =
      [⟨2 * microBCtrl M + microBSym M, parsRelCtrl M,
        (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCtrlStep t ht⟩] ++
      ((List.finRange M.nK).map fun k ↦
        (⟨microBCtrl M + 2 * microBSym M, parsRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (Nat.le_of_lt ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) ++
      ((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, parsRelCell M k (j.val == 0)
            (j.val + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.val j.isLt⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) := by
    rw [TableauParams.parsStepGadgets_def]; rfl
  rw [hsplit, zipIdx_append_flatMap, zipIdx_append_flatMap]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  congr 1
  · congr 1
    · simp only [List.zipIdx_singleton, List.flatMap_singleton, encParsSlot]
      congr 2; funext i
      refine (TableauParams.wiresCtrlStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP]
      simp only [verifierTableauParams_M]
      by_cases h1 : i.val < microBCtrl M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.val < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
    · have hhd := map_finRange_zipIdx_flatMap
        (fun k : Fin M.nK ↦ (⟨microBCtrl M + 2 * microBSym M, parsRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (Nat.le_of_lt ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
        (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + 1)
        (encParsSlot B)
        (fun k ↦ if hk : k < M.nK then
          encodeGadget (parsClauses B (parsRelHead M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, encParsSlot]
          congr 2; funext i
          refine (TableauParams.wiresHeadCheck_val (vP ea M inL inR hinR isAcceptSym q pTime x)
            t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP]
          simp only [verifierTableauParams_M]
          by_cases h1 : i.val < microBCtrl M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.val < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.val) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      have hfin : (List.finRange M.nK).flatMap (fun k ↦
          encodeGadget (parsClauses B (parsRelHead M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k.val) * B)) =
          (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            encodeGadget (parsClauses B (parsRelHead M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
                (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                  1 + q0.1.val) * B) := by
        rw [List.map_id, hz, List.flatMap_map]
      rw [hfin]
      symm
      exact map_finRange_zipIdx_flatMap id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, parsRelCell M k (j.val == 0)
            (j.val + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.val j.isLt⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (fun _ ↦ by rw [List.length_map, List.length_finRange])
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + (1 + M.nK))
      (encParsSlot B)]
    refine List.flatMap_congr fun k _ ↦ ?_
    refine map_finRange_zipIdx_flatMap
      (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
        (⟨microBCtrl M + 4 * microBSym M, parsRelCell M k (j.val == 0)
          (j.val + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.val j.isLt⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
        (1 + M.nK) + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (encParsSlot B) _ fun j hj ↦ ?_
    dsimp only [encParsSlot, parsStepCellEncItem]
    have haux_eq :
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              (1 + M.nK) + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) * B =
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (parsStepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              1 + M.nK + k.val * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) *
            parsMicroAuxBound M inR isAcceptSym := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j hj) i).val) =
        fun i ↦ parsStepCellWireVal ea M inL inR hinR isAcceptSym q pTime k ((x, t), j) i := by
      funext i
      refine (TableauParams.wiresCellStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [parsStepCellWireVal, vP]
      simp only [verifierTableauParams_M, verifierTableauParams_S]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (microBCtrl M + 4 * microBSym M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        encodeGadget (parsClauses B (parsRelCell M k z l)) w1 a1 =
        encodeGadget (parsClauses B (parsRelCell M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, ite_eq_left (decide_eq_true hj0), ite_eq_left (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, ite_eq_left (decide_eq_true hj0), ite_eq_right hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, ite_eq_right hnd0, ite_eq_left (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, ite_eq_right hnd0, ite_eq_right hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

/-- Unconditional polynomial-time computability of
`x ↦ (verifierTableauParams ... x).parsTableauInstance` from any finite-alphabet encoding
`ea : α → List αΓ` into `encodeThreeSAT`. -/
theorem computableInPolyTime_parsTableauInstance :
    ComputableInPolyTime ea encodeThreeSAT
      (fun x ↦
        (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).parsTableauInstance) := by
  let B := parsMicroAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hLenGs : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).parsTableauGadgets.length) :=
    (padd' (padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS))
      (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))) (pconst' 2)).of_eq
      fun x ↦ (TableauParams.length_parsTableauGadgets
        (vP ea M inL inR hinR isAcceptSym q pTime x)).symm
  have hHeader : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
        (vP ea M inL inR hinR isAcceptSym q pTime x).parsTableauGadgets.length * B)) :=
    (padd' hN0 (pmul' hLenGs (pconst' B))).comp computableInPolyTime_encodeUnaryNat
  have hBlk0 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B (microRelInitCtrl M))
        (fun i ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.val)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + 0 * B)) :=
    pencodeParsRel B (microRelInitCtrl M)
      (fun i x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.val) _
      (fun i ↦ (pconst' i.val).of_eq fun _ ↦ by simp [TableauParams.ctrlVar_def])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := polyTime_parsBlock1 ea M inL inR hinR isAcceptSym q pTime
  have hBlk2 : ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.val hr)
        fun r _ ↦ by have := r.isLt; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap
          (encParsSlot B)) := by
    let eaR := encodeProdList ea unaryUnit
    have hxR : ComputableInPolyTime eaR ea Prod.fst := pfst'
    have hrR : ComputableInPolyTime eaR unaryUnit Prod.snd := psnd'
    let wWB (p : α × ℕ) (i : Fin (microBSym M + microBSym M)) : ℕ :=
      let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
      if i.val < microBSym M then P.cellVar 0 (M.eK tm.k₀).val ((ea p.1).length + p.2) i.val
      else P.cellVar 0 (M.eK tm.k₀).val ((ea p.1).length + (p.2 + 1)) (i.val - microBSym M)
    have hwWB (i : Fin (microBSym M + microBSym M)) :
        ComputableInPolyTime eaR unaryUnit (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : ComputableInPolyTime eaR unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaR unaryUnit
            (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 (M.eK tm.k₀).val
              (jF p) b) :=
        (padd' (pconst' (microBCtrl M + microBSym M))
          (padd' (pmul' (padd' (pmul' (pconst' (M.eK tm.k₀).val) (hxR.comp hS)) hjF)
            (pconst' (microBSym M))) (pconst' b))).of_eq fun _ ↦ by
          rw [TableauParams.cellVar_def]; simp [vP]; omega
      split_ifs
      · exact mkC _ (padd' (hxR.comp hn) hrR) i.val
      · exact mkC _ (padd' (hxR.comp hn) (padd' hrR (pconst' 1))) (i.val - microBSym M)
    have hauxWB : ComputableInPolyTime eaR unaryUnit
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
          (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B) :=
      padd' (hxR.comp hN0)
        (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) (hxR.comp hS))) hrR) (pconst' B))
    refine ((psub' hQ (pconst' 1)).build_flatMap_bool
      (pencodeParsRel B (microRelWitnessBlank M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq
      fun x ↦ ?_
    symm
    refine pmap_finRange_zipIdx_flatMap
      (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.val hr)
      (fun r _ ↦ by have := r.isLt; omega)
      (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encParsSlot B) _
      fun r hr ↦ ?_
    dsimp only [encParsSlot]; rw [TableauParams.witnessBlankGadget_def]; dsimp only
    congr 2; funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wWB]
    by_cases hi : i.val < microBSym M
    · have hi' : i.val < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dite_eq_left hi', ite_eq_left hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, List.length_map]; rfl
    · have hi' : ¬ (i.val < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dite_eq_right hi', ite_eq_right hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, List.length_map]; rfl
  have hBlk3 := polyTime_parsBlock3 ea M inL inR hinR isAcceptSym q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : ComputableInPolyTime ea unaryUnit s4 :=
    padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))
  let wAcc (x : α) (i : Fin (microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    if i.val < microBCtrl M then P.ctrlVar P.T i.val
    else P.cellVar P.T (M.eK tm.k₁).val 0 (i.val - microBCtrl M)
  have hBlk4Acc : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B (microRelAccept M isAcceptSym))
        (wAcc x) ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + s4 x * B)) := by
    refine pencodeParsRel B (microRelAccept M isAcceptSym)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (padd' hN0 (pmul' hs4 (pconst' B)))
    dsimp only [wAcc]
    split_ifs
    · exact (padd' (pmul' hT hRS) (pconst' i.val)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]
    · exact (padd' (padd' (pmul' hT hRS) (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' (M.eK tm.k₁).val) hS) (pconst' (microBSym M)))
          (pconst' (i.val - microBCtrl M)))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  let wHeadEnd (x : α) (i : Fin (microBSym M)) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime x).headVar
      (vP ea M inL inR hinR isAcceptSym q pTime x).T i.val
  have hBlk4Head : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (parsClauses B (parsRelFixSym M none))
        (wHeadEnd x)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + (s4 x + 1) * B)) := by
    refine pencodeParsRel B (parsRelFixSym M none)
      (fun i x ↦ wHeadEnd x i) _ (fun i ↦ ?_)
      (padd' hN0 (pmul' (padd' hs4 (pconst' 1)) (pconst' B)))
    exact (padd' (padd' (pmul' hT hRS) (pconst' (microBCtrl M))) (pconst' i.val)).of_eq fun _ ↦ by
      dsimp only [wHeadEnd]
      rw [TableauParams.headVar_def]
      rfl
  have hAll := papp' hHeader
    (papp' (papp' (papp' (papp' hBlk0 hBlk1) hBlk2) hBlk3) (papp' hBlk4Acc hBlk4Head))
  refine hAll.of_encode_eq fun x ↦ ?_
  change encodeThreeSAT
    (vP ea M inL inR hinR isAcceptSym q pTime x).parsTableauInstance = _
  rw [TableauParams.parsTableauInstance_def, encode_parsInstGadgetList]
  congr 1
  have hslot_fn : (fun p : GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars × ℕ ↦
      encodeGadget (parsCompiledClauses
        (parsMicroAuxBound (vP ea M inL inR hinR isAcceptSym q pTime x).M
          (vP ea M inL inR hinR isAcceptSym q pTime x).inR
          (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym) p.1.2.1)
        (fun i ↦ (p.1.2.2 i).val)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          p.2 * parsMicroAuxBound (vP ea M inL inR hinR isAcceptSym q pTime x).M
            (vP ea M inL inR hinR isAcceptSym q pTime x).inR
            (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym)) =
      encParsSlot B := by
    funext p; dsimp only [encParsSlot]; rw [parsClauses_eq]; rfl
  rw [hslot_fn, TableauParams.parsTableauGadgets_def, zipIdx_append_flatMap, zipIdx_append_flatMap,
    zipIdx_append_flatMap, zipIdx_append_flatMap]
  have hcell_len : ((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).M.nK).flatMap
      fun k ↦ (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).parsInitCellGadget k j.val j.isLt).length =
      M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    rw [length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]; rfl
  have hstep_len : ((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).parsStepGadgets t.val t.isLt).length =
      (vP ea M inL inR hinR isAcceptSym q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) := by
    refine (length_flatMap_const _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [List.length_finRange])
    exact TableauParams.length_parsStepGadgets _ t.val t.isLt
  simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
    List.length_finRange, hstep_len, Nat.zero_add]
  congr 1
  · congr 1
    · congr 1
      simp only [List.zipIdx_singleton, List.flatMap_singleton, encParsSlot]
      congr 2
  · simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, encParsSlot]
    congr 1
    congr 2
    funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wAcc]
    by_cases hi : i.val < microBCtrl M
    · have hi' : i.val < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dite_eq_left hi', ite_eq_left hi]
      exact TableauParams.wiresCtrl_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl ⟨i.val, hi'⟩
    · have hi' : ¬ (i.val < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dite_eq_right hi', ite_eq_right hi]
      exact TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl _ 0 _ _

end ParsTableauPolyTime

/-! ### Section 3: Parsimonious `#P`-to-3-SAT Reduction -/

/-- **Parsimonious Cook–Levin Theorem**: every counting function `f : α → ℕ` in `InSharpP ea` over
a finite alphabet `αΓ` admits a polynomial-time computable reduction `red : α → ThreeSATInstance`
preserving the exact cardinality of satisfying assignments for every `x : α`. -/
theorem polyTimeParsimonious_of_inSharpP_threeSAT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {f : α → ℕ} (hf : InSharpP ea f) :
    ∃ red : α → ThreeSATInstance,
      ComputableInPolyTime ea encodeThreeSAT red ∧
        ∀ x, f x = Nat.card {τ : Fin (red x).numVars → Bool //
          ∀ c ∈ (red x).clauses, c.Satisfies τ} := by
  rcases inSharpP_iff_natCard.mp hf with ⟨q, V, hVP, hcnt⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let M : MicroCompiled MV.tm := compileFinTM2 MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.inSym (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let red : α → ThreeSATInstance := fun x ↦
    (verifierTableauParams ea M inL inR hinR isAcceptSym q MV.time x).parsTableauInstance
  refine ⟨red, computableInPolyTime_parsTableauInstance ea M inL inR hinR isAcceptSym q MV.time,
    fun x ↦ ?_⟩
  have hrun : ∀ (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.pcMain, M.vInit,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (isAcceptSym sym = true ↔ V (x, w) = true) := by
    intro w hw initCfg res
    have hlen_le :
        (encodeProdList ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.monotone_eval_nat hlen_le)
    have hmap : ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym =
        (ea x).map inL ++ w.map inR := by
      rw [encodeProdList_apply, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym else [])
    let res0 :=
      (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [isAcceptSym]; rw [hs]; simp [Equiv.apply_symm_apply]
  rw [hcnt x, TableauParams.natCard_parsTableauInstance]
  refine Nat.card_congr
    { toFun := fun ⟨w, hw, hV⟩ ↦
        ⟨w, hw, by
          obtain ⟨hpc, sym, hhd, hacc⟩ := hrun w hw
          exact ⟨hpc, sym, hhd, hacc.mpr hV⟩⟩
      invFun := fun ⟨w, hw, h⟩ ↦
        ⟨w, hw, by
          obtain ⟨_, sym, hhd, hacc⟩ := h
          obtain ⟨_, sym', hhd', hacc'⟩ := hrun w hw
          have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
          exact hacc'.mp (hsym ▸ hacc)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

end Computability
