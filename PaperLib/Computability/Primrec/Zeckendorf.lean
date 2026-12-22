/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.Primrec.List
public import PaperLib.Data.Nat.Zeckendorf

import PaperLib.Computability.Primrec.Arithmetic

/-!
# Primitive Recursiveness of Fibonacci, Lucas, and Zeckendorf Representations

This module establishes primitive recursiveness for the classical Fibonacci sequence `Nat.fib`,
the companion Lucas sequence `Nat.lucas`, the greatest-Fibonacci index function `Nat.greatestFib`,
the Zeckendorf representation validator `List.IsZeckendorfRep`, the greedy Zeckendorf
decomposition `Nat.zeckendorf`, Fibonacci list summation `l ↦ (l.map Nat.fib).sum`, and the
Carlitz–Knuth Fibonacci successor shift `Nat.fibSuccShift`.

## Main results

* `Primrec.nat_fib`, `Primrec.nat_lucas`: primitive recursiveness of the Fibonacci and companion
  Lucas sequences via bounded pair iteration.
* `Primrec.nat_greatestFib`, `Primrec.nat_zeckendorf`: primitive recursiveness of the greatest
  Fibonacci index and the greedy Zeckendorf decomposition via bounded greatest search and strong
  course-of-values recursion.
* `PrimrecPred.list_isZeckendorfRep`, `Primrec.list_sum_map_fib`, `Primrec.nat_fibSuccShift`:
  primitive recursiveness of the Zeckendorf validity predicate on `List ℕ`, Fibonacci index-list
  evaluation, and the Carlitz–Knuth successor shift.

## References

* [É. Zeckendorf, *Représentation des nombres naturels par une somme de nombres de Fibonacci ou de
  nombres de Lucas*], Bull. Soc. Roy. Sci. Liège (1972), Zbl 0252.10011.
* [L. Carlitz, *Fibonacci Representations*], The Fibonacci Quarterly (1968),
  doi:10.1080/00150517.1968.12431213.
* [D. E. Knuth, *Fibonacci Multiplication*], Applied Mathematics Letters (1988),
  doi:10.1016/0893-9659(88)90176-0.
* [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989], Elsevier Science Publishing Co., Inc. (1989), ISBN 9780444872951,
  Zbl 0661.03029.
* [N. J. Cutland, *Computability: An Introduction to Recursive Function Theory*], Cambridge
  University Press (1980), ISBN 978-0-521-29465-2, Zbl 0448.03029.
* Milan Rosko, *On the Golden Ratio and Stable Self-Application*, arXiv:2510.08934 (2025)
  (source licensed under CC BY 4.0).

## Tags

primitive recursive, Fibonacci, Lucas, Zeckendorf representation, computability
-/

public section

namespace Primrec

private def fibStep (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1 + p.2)

private lemma primrec_fibStep : _root_.Primrec fibStep :=
  pair snd (nat_add.comp fst snd)

private lemma fibStep_iterate_fib (n : ℕ) :
    fibStep^[n] (0, 1) = (Nat.fib n, Nat.fib (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fibStep, Nat.fib_add_two, add_comm]

private lemma fibStep_iterate_lucas (n : ℕ) :
    fibStep^[n] (2, 1) = (Nat.lucas n, Nat.lucas (n + 1)) := by
  induction n with
  | zero => simp [Nat.lucas_zero, Nat.lucas_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, fibStep, Nat.lucas_add_two]

/-- The Fibonacci sequence `Nat.fib` is primitive recursive. -/
theorem nat_fib : _root_.Primrec Nat.fib := by
  have hiter : _root_.Primrec fun n : ℕ ↦ (fibStep^[n] (0, 1)).1 :=
    fst.comp (nat_iterate Primrec.id (const (0, 1)) (primrec_fibStep.comp snd).to₂)
  exact hiter.of_eq fun n ↦ by simp [fibStep_iterate_fib]

/-- The companion Lucas sequence `Nat.lucas` is primitive recursive. -/
theorem nat_lucas : _root_.Primrec Nat.lucas := by
  have hiter : _root_.Primrec fun n : ℕ ↦ (fibStep^[n] (2, 1)).1 :=
    fst.comp (nat_iterate Primrec.id (const (2, 1)) (primrec_fibStep.comp snd).to₂)
  exact hiter.of_eq fun n ↦ by simp [fibStep_iterate_lucas]

/-- The greatest Fibonacci index `Nat.greatestFib` is primitive recursive. -/
theorem nat_greatestFib : _root_.Primrec Nat.greatestFib :=
  nat_findGreatest succ (nat_le.comp (nat_fib.comp snd) fst)

/-- The greedy Zeckendorf decomposition `Nat.zeckendorf` is primitive recursive. -/
theorem nat_zeckendorf : _root_.Primrec Nat.zeckendorf := by
  let g : Unit → List (List ℕ) → Option (List ℕ) := fun _ ih ↦
    let m := ih.length
    if m = 0 then some []
    else
      let k := Nat.greatestFib m
      let r := m - Nat.fib k
      (ih[r]?).map (k :: ·)
  have hg : Primrec₂ g := by
    refine .mk ?_
    have hm : _root_.Primrec fun p : Unit × List (List ℕ) ↦ p.2.length :=
      list_length.comp snd
    have hk : _root_.Primrec fun p : Unit × List (List ℕ) ↦ Nat.greatestFib p.2.length :=
      nat_greatestFib.comp hm
    have hr : _root_.Primrec fun p : Unit × List (List ℕ) ↦
        p.2.length - Nat.fib (Nat.greatestFib p.2.length) :=
      nat_sub.comp hm (nat_fib.comp hk)
    exact ite (Primrec.eq.comp hm (const 0)) (const (some []))
      (option_map (list_getElem?.comp snd hr)
        (list_cons.comp (hk.comp fst) snd).to₂)
  have hrec : Primrec₂ fun (_ : Unit) n ↦ Nat.zeckendorf n := by
    refine nat_strong_rec (fun _ n ↦ Nat.zeckendorf n) hg fun _ n ↦ ?_
    cases n with
    | zero => simp [g]
    | succ m =>
      have hmpos : 0 < m + 1 := Nat.succ_pos m
      have hfibpos : 0 < Nat.fib (Nat.greatestFib (m + 1)) :=
        Nat.fib_pos.mpr (Nat.greatestFib_pos.mpr hmpos)
      have hrlt : m + 1 - Nat.fib (Nat.greatestFib (m + 1)) < m + 1 :=
        Nat.sub_lt hmpos hfibpos
      simp [g, hrlt]
  exact hrec.comp (const ()) Primrec.id

/-- Evaluating a list of Fibonacci indices via `l ↦ (l.map Nat.fib).sum` is primitive
recursive. -/
theorem list_sum_map_fib : _root_.Primrec fun l : List ℕ ↦ (l.map Nat.fib).sum :=
  list_sum (list_map Primrec.id (nat_fib.comp snd).to₂)

/-- The Carlitz–Knuth Fibonacci successor shift `Nat.fibSuccShift` is primitive recursive. -/
theorem nat_fibSuccShift : _root_.Primrec Nat.fibSuccShift := by
  have hsum : _root_.Primrec fun n : ℕ ↦
      (n.zeckendorf.map fun k ↦ Nat.fib (k + 1)).sum := by
    have hmap : _root_.Primrec fun n : ℕ ↦ n.zeckendorf.map (· + 1) :=
      list_map nat_zeckendorf (succ.comp snd).to₂
    exact (list_sum_map_fib.comp hmap).of_eq fun n ↦ by
      simp [List.map_map, Function.comp_def]
  exact hsum.of_eq fun n ↦ (Nat.fibSuccShift_def n).symm

end Primrec

namespace PrimrecPred

open Primrec

private lemma two_le_getD_of_step {l : List ℕ} (hl : 0 < l.length)
    (hstep : ∀ i < l.length, i + 1 < l.length → l.getD (i + 1) 0 + 2 ≤ l.getD i 0)
    (hlast : 0 < l.length → 2 ≤ l.getD (l.length - 1) 0) :
    ∀ k ≤ l.length - 1, 2 ≤ l.getD (l.length - 1 - k) 0 := by
  intro k hk
  induction k with
  | zero => simpa using hlast hl
  | succ k ih =>
    have hprev := ih (by omega)
    have hle := hstep (l.length - 1 - (k + 1)) (by omega) (by omega)
    rw [show l.length - 1 - (k + 1) + 1 = l.length - 1 - k by omega] at hle
    omega

private lemma isZeckendorfRep_iff_getD (l : List ℕ) :
    l.IsZeckendorfRep ↔
      (∀ i < l.length, i + 1 < l.length → l.getD (i + 1) 0 + 2 ≤ l.getD i 0) ∧
      (0 < l.length → 2 ≤ l.getD (l.length - 1) 0) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.isZeckendorfRep_cons_iff, ih]
    constructor
    · rintro ⟨ha, hhead, hchain, hlast⟩
      refine ⟨fun i hi h₁ ↦ ?_, fun _ ↦ ?_⟩
      · cases i with
        | zero =>
          cases t with
          | nil => simp at h₁
          | cons b t' =>
            simp only [List.head?_cons, Option.mem_some_iff, forall_eq'] at hhead
            simpa [List.getD_eq_getElem?_getD] using hhead
        | succ k =>
          simpa [List.getD_eq_getElem?_getD] using
            hchain k (by simpa using hi) (by simpa using h₁)
      · cases t with
        | nil => simpa [List.getD_eq_getElem?_getD] using ha
        | cons b t' => simpa [List.getD_eq_getElem?_getD] using hlast (by simp)
    · rintro ⟨hstep, hlast⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hdec := two_le_getD_of_step (by simp : 0 < (a :: t).length)
          hstep hlast ((a :: t).length - 1) le_rfl
        simpa [List.getD_eq_getElem?_getD] using hdec
      · cases t with
        | nil => simp
        | cons b t' => simpa [List.getD_eq_getElem?_getD] using hstep 0 (by simp) (by simp)
      · intro i hi h₁
        simpa [List.getD_eq_getElem?_getD] using
          hstep (i + 1) (by simpa using hi) (by simpa using h₁)
      · intro ht
        cases t with
        | nil => simp at ht
        | cons b t' => simpa [List.getD_eq_getElem?_getD] using hlast (by simp)

/-- The Zeckendorf normal-form predicate `List.IsZeckendorfRep` on `List ℕ` is primitive
recursive. -/
theorem list_isZeckendorfRep : PrimrecPred List.IsZeckendorfRep := by
  have hget : Primrec₂ (fun (l : List ℕ) (i : ℕ) ↦ l.getD i 0) := list_getD 0
  have hstepRel : PrimrecRel fun (l : List ℕ) (i : ℕ) ↦
      i + 1 < l.length → l.getD (i + 1) 0 + 2 ≤ l.getD i 0 :=
    ((nat_lt.comp (succ.comp snd) (list_length.comp fst)).not.or
      (nat_le.comp (nat_add.comp (hget.comp fst (succ.comp snd)) (const 2))
        (hget.comp fst snd))).primrecRel.of_eq fun _ _ ↦ by
      simp [imp_iff_not_or]
  have hstep : PrimrecPred fun l : List ℕ ↦
      ∀ i < l.length, i + 1 < l.length → l.getD (i + 1) 0 + 2 ≤ l.getD i 0 :=
    PrimrecRel.forall_lt_bound list_length hstepRel
  have hlast : PrimrecPred fun l : List ℕ ↦
      0 < l.length → 2 ≤ l.getD (l.length - 1) 0 :=
    ((nat_lt.comp (const 0) list_length).not.or
      (nat_le.comp (const 2) (hget.comp Primrec.id (pred.comp list_length)))).of_eq fun _ ↦ by
      simp [imp_iff_not_or]
  exact (hstep.and hlast).of_eq fun l ↦ (isZeckendorfRep_iff_getD l).symm

end PrimrecPred
