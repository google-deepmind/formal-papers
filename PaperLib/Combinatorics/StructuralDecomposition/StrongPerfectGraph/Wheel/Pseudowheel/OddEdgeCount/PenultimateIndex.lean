/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Tactic.ToDual
import Mathlib.Tactic.Attr.Core
import Mathlib.Tactic.TypeStar

/-!
# The last vertices of a list by index

The vertices `pₙ₋₁` and `pₙ₋₂` of a path are given as the last vertices of `p.dropLast` and
`p.dropLast.dropLast`. Proofs use them by index, as `p[p.length - 2]` and `p[p.length - 3]`. This
file records the two translations.

## Main results

* `dropLast_getLast?_eq`: the last vertex of `p.dropLast`
* `dropLast_dropLast_getLast?_eq`: the last vertex of `p.dropLast.dropLast`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The last vertex of `p.dropLast` is `p[p.length - 2]`. -/
theorem dropLast_getLast?_eq (p : List V) (h : 2 ≤ p.length) :
    p.dropLast.getLast? = some (p[p.length - 2]'(by omega)) := by
  have hlen : p.dropLast.length = p.length - 1 := by simp
  have hlt : p.dropLast.length - 1 < p.dropLast.length := by omega
  have hidx : p.dropLast.length - 1 = p.length - 2 := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt, List.getElem_dropLast]
  simp only [hidx]

/-- The last vertex of `p.dropLast.dropLast` is `p[p.length - 3]`. -/
theorem dropLast_dropLast_getLast?_eq (p : List V) (h : 3 ≤ p.length) :
    p.dropLast.dropLast.getLast? = some (p[p.length - 3]'(by omega)) := by
  have hlen : p.dropLast.length = p.length - 1 := by simp
  have h2 : 2 ≤ p.dropLast.length := by omega
  have hstep := dropLast_getLast?_eq p.dropLast h2
  have hidx : p.dropLast.length - 2 = p.length - 3 := by omega
  rw [hstep, List.getElem_dropLast]
  simp only [hidx]

end PaperLib.PerfectGraph
