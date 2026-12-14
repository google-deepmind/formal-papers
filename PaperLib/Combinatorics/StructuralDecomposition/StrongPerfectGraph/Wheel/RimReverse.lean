/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.ToDual
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.TypeStar

/-!
# Reversing the rim

The rim `C` of a wheel is often read from a base position `k`, by the function `D t = C[(k + t) mod
|C|]`. Many proofs say that, by reversing the rim if needed, some index may be assumed odd. This
file gives the reversed reading once: for a chosen offset `b`, a base position for `C.reverse` and a
function `D₂` that runs backwards around `C` from the vertex `D b`.

## Main results

* `exists_reverse_rim`: the reversed reading

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Equal indices give equal entries of a list. -/
private theorem getElem_congr_idx (q : List V) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-- The arithmetic behind `exists_reverse_rim`: the position `A` of the reversed rim's `t`-th
vertex, measured along `C.reverse`, corresponds to the position `(k+u) mod n` along `C`. -/
private theorem index_key {n k b t u A : ℕ} (hn : 0 < n) (hAlt : A < n)
    (hA : A = ((k + b + 1) * (n - 1) + t) % n)
    (htu : (t + u) % n = b % n) :
    n - 1 - A = (k + u) % n := by
  have hAeq : A ≡ (k + b + 1) * (n - 1) + t [MOD n] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hAlt]
    exact hA
  have hK2 : (k + b + 1) * (n - 1) + (k + b + 1) ≡ 0 [MOD n] := by
    have hsucc : n - 1 + 1 = n := by omega
    have he : (k + b + 1) * (n - 1) + (k + b + 1) = (k + b + 1) * n := by
      calc (k + b + 1) * (n - 1) + (k + b + 1) = (k + b + 1) * (n - 1 + 1) := by ring
        _ = (k + b + 1) * n := by rw [hsucc]
    unfold Nat.ModEq
    rw [he]
    simp
  have htu' : t + u ≡ b [MOD n] := htu
  have hz : (k + u) + (A + 1) ≡ 0 [MOD n] := by
    have step1 : (k + u) + (A + 1) + (k + b + 1)
        ≡ (k + u) + ((k + b + 1) * (n - 1) + t + 1) + (k + b + 1) [MOD n] :=
      Nat.ModEq.add_right (k + b + 1)
        (Nat.ModEq.add_left (k + u) (Nat.ModEq.add_right 1 hAeq))
    have step2 : (k + u) + ((k + b + 1) * (n - 1) + t + 1) + (k + b + 1)
        = (k + u + t + 1) + ((k + b + 1) * (n - 1) + (k + b + 1)) := by ring
    have step3 : (k + u + t + 1) + ((k + b + 1) * (n - 1) + (k + b + 1))
        ≡ (k + u + t + 1) + 0 [MOD n] := Nat.ModEq.add_left _ hK2
    have step4 : (k + u + t + 1) ≡ (k + b + 1) [MOD n] := by
      have h0 : (t + u) + (k + 1) ≡ b + (k + 1) [MOD n] := Nat.ModEq.add_right (k + 1) htu'
      calc k + u + t + 1 = (t + u) + (k + 1) := by ring
        _ ≡ b + (k + 1) [MOD n] := h0
        _ = k + b + 1 := by ring
    have final : (k + u) + (A + 1) + (k + b + 1) ≡ 0 + (k + b + 1) [MOD n] := by
      calc (k + u) + (A + 1) + (k + b + 1)
          ≡ (k + u) + ((k + b + 1) * (n - 1) + t + 1) + (k + b + 1) [MOD n] := step1
        _ = (k + u + t + 1) + ((k + b + 1) * (n - 1) + (k + b + 1)) := step2
        _ ≡ (k + u + t + 1) + 0 [MOD n] := step3
        _ = (k + u + t + 1) := by ring
        _ ≡ (k + b + 1) [MOD n] := step4
        _ = 0 + (k + b + 1) := by ring
    exact Nat.ModEq.add_right_cancel' (k + b + 1) final
  have hz2 : (n - 1 - A) + (A + 1) ≡ 0 [MOD n] := by
    have he : (n - 1 - A) + (A + 1) = n := by omega
    unfold Nat.ModEq
    rw [he]
    simp
  have hfin : (n - 1 - A) ≡ (k + u) [MOD n] :=
    Nat.ModEq.add_right_cancel' (A + 1) (hz2.trans hz.symm)
  unfold Nat.ModEq at hfin
  rwa [Nat.mod_eq_of_lt (show n - 1 - A < n by omega)] at hfin

/-- Let `D` read the list `C` from base position `k`, so `D t = C[(k + t) mod |C|]` for all `t`. For
every offset `b` there are a base position `k₂` and a function `D₂` that read `C.reverse` from `k₂`,
such that `D₂ t = D u` whenever `t + u ≡ b` modulo `|C|`. -/
theorem exists_reverse_rim {C : List V} {D : ℕ → V} {k n : ℕ}
    (hn : 0 < C.length) (hnn : C.length = n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t)) (b : ℕ) :
    ∃ (k₂ : ℕ) (D₂ : ℕ → V),
      (∀ t : ℕ, C.reverse[(k₂ + t) % C.reverse.length]? = some (D₂ t)) ∧
      (∀ t u : ℕ, (t + u) % n = b % n → D₂ t = D u) := by
  subst hnn
  have hrl : C.reverse.length = C.length := List.length_reverse
  have hn2 : 0 < C.reverse.length := by rw [hrl]; exact hn
  refine ⟨(k + b + 1) * (C.length - 1),
    fun t => C.reverse[((k + b + 1) * (C.length - 1) + t) % C.reverse.length]'(Nat.mod_lt _ hn2),
    fun t => List.getElem?_eq_getElem _, ?_⟩
  intro t u htu
  dsimp only
  have hkey : C.length - 1 - (((k + b + 1) * (C.length - 1) + t) % C.reverse.length)
      = (k + u) % C.length := by
    rw [hrl]
    exact index_key hn (Nat.mod_lt _ hn) rfl htu
  rw [List.getElem_reverse]
  rw [getElem_congr_idx C hkey _ (Nat.mod_lt _ hn)]
  have hDu := hD u
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at hDu
  exact Option.some_injective _ hDu

end PaperLib.PerfectGraph
