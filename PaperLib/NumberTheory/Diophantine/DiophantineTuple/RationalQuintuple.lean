module

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Diophantine $m$-Tuples and Euler's Rational Quintuple Extension

This module develops rational Diophantine sets and $m$-tuples with shift $q \in \mathbb{Q}$ on
`Finset ℚ`, together with Euler's universal polynomial completion over commutative rings and
rational fifth-element construction extending every classical Diophantine quadruple ($q = 1$,
$abcd \ne 1$) to a classical rational Diophantine quintuple.

Over any commutative ring $R$, given $ab + 1 = r^2$, $ac + 1 = s^2$, $ad + 1 = u^2$,
$bc + 1 = t^2$, $bd + 1 = v^2$, $cd + 1 = w^2$, and $\varepsilon^2 = 1$, Euler's numerator
$N_\varepsilon = (a + b + c + d)(abcd + 1) + 2(abc + abd + acd + bcd) + 2\varepsilon rstuvw$
satisfies four square-completion identities for $x N_\varepsilon + (abcd - 1)^2$ ($x \in \{a, b,
c, d\}$), simplifying on regular quadruples $d = a + b + c + 2abc + 2rst$ with
$(u, v, w) = (at + rs, bs + rt, cr + st)$ to $uvw - drst = abcd - 1$, $N_- = 0$, and
$N_+ = 4rstuvw$. Over $\mathbb{Q}$, $e_+ = N_+ / (abcd - 1)^2$ unconditionally extends every
classical integer $D(1)$-quadruple ($abcd \ge 24 > 1$, $x^2 + 1 \notin \mathbb{Q}^2$ for $x \ge 1$),
yielding the Fermat--Euler quintuple $\{1, 3, 8, 120, 777480 / 2879^2\}$ and the
Diophantus--Euler quintuple $\{1/16, 33/16, 17/4, 105/16, 549120 / 101^2\}$.

## Main declarations

- `PaperLib.eulerQuintupleNum`, `PaperLib.eulerQuintupleNumPlus`, `PaperLib.eulerQuintupleNumMinus`,
  `PaperLib.eulerQuintupleNum_sq_identities`, `PaperLib.eulerQuintupleNumPlus_sq_identities`,
  `PaperLib.eulerQuintupleNumMinus_sq_identities`, `PaperLib.uvw_sub_mul_eq_of_regular`,
  `PaperLib.eulerQuintupleNumMinus_eq_zero_of_regular`,
  `PaperLib.eulerQuintupleNumPlus_eq_four_mul_of_regular`.
- `PaperLib.Finset.IsRatDiophantineSet`, `PaperLib.Finset.IsRatDiophantineTuple`,
  `PaperLib.Finset.IsRatDiophantineSet.exists_pos_sq_of_ne`,
  `PaperLib.Finset.isRatDiophantineSet_insert`,
  `PaperLib.Finset.isRatDiophantineTuple_insert_succ_iff`,
  `PaperLib.Finset.isRatDiophantineTuple_quadruple_iff`,
  `PaperLib.Finset.isRatDiophantineSet_image_natCast_iff`,
  `PaperLib.Finset.isRatDiophantineTuple_image_natCast_iff`.
- `PaperLib.Rat.eulerFifthElem`, `PaperLib.Rat.eulerFifthElem_pos`,
  `PaperLib.Rat.eulerFifthElem_sq_identities`, `PaperLib.Rat.eulerFifthElem_pos_and_exists_pos_sq`,
  `PaperLib.Rat.eulerFifthElem_eq_of_regular`, `PaperLib.Rat.eulerFifthElem_regular_spec`,
  `PaperLib.Rat.not_isSquare_natCast_sq_add_one`, `PaperLib.Rat.eulerFifthElem_fermat`,
  `PaperLib.Rat.eulerFifthElem_diophantus`.
- `PaperLib.Finset.isRatDiophantineTuple_insert_eulerFifthElem`,
  `PaperLib.Finset.twenty_four_le_mul_of_isDiophantineTuple_four`,
  `PaperLib.Finset.eulerFifthElem_notMem_and_isRatDiophantineTuple_five`,
  `PaperLib.Finset.IsDiophantineTuple.exists_isRatDiophantineTuple_five`,
  `PaperLib.Finset.isRatDiophantineTuple_fermat_euler`,
  `PaperLib.Finset.isRatDiophantineTuple_diophantus`,
  `PaperLib.Finset.isRatDiophantineTuple_diophantus_euler`.

## References

* Marija Bliznac Trebješanin, *On Diophantine triples containing a triangular number*,
  arXiv:2510.26617 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### Universal polynomial completion over commutative rings -/

namespace PaperLib

section CommRing

variable {R : Type*} [CommRing R]

/-- Euler's quintuple numerator polynomial
$(a + b + c + d)(abcd + 1) + 2(abc + abd + acd + bcd) + 2 \varepsilon p$ over a commutative ring
$R$, where $p = r s t u v w$ and $\varepsilon$ is a sign parameter. -/
@[expose]
def eulerQuintupleNum (a b c d p ε : R) : R :=
  (a + b + c + d) * (a * b * c * d + 1) +
    2 * (a * b * c + a * b * d + a * c * d + b * c * d) + 2 * ε * p

/-- Defining formula for `PaperLib.eulerQuintupleNum`. -/
theorem eulerQuintupleNum_def (a b c d p ε : R) :
    eulerQuintupleNum a b c d p ε = (a + b + c + d) * (a * b * c * d + 1) +
      2 * (a * b * c + a * b * d + a * c * d + b * c * d) + 2 * ε * p := rfl

/-- Positive-branch specialization $N_+$ of `PaperLib.eulerQuintupleNum` at $\varepsilon = 1$. -/
@[expose]
def eulerQuintupleNumPlus (a b c d p : R) : R := eulerQuintupleNum a b c d p 1

/-- Defining formula for `PaperLib.eulerQuintupleNumPlus`. -/
theorem eulerQuintupleNumPlus_def (a b c d p : R) :
    eulerQuintupleNumPlus a b c d p = eulerQuintupleNum a b c d p 1 := rfl

/-- Expanded polynomial expression for `PaperLib.eulerQuintupleNumPlus`. -/
theorem eulerQuintupleNumPlus_eq (a b c d p : R) :
    eulerQuintupleNumPlus a b c d p = (a + b + c + d) * (a * b * c * d + 1) +
      2 * (a * b * c + a * b * d + a * c * d + b * c * d) + 2 * p := by
  rw [eulerQuintupleNumPlus_def, eulerQuintupleNum_def]; ring

/-- Negative-branch specialization $N_-$ of `PaperLib.eulerQuintupleNum` at $\varepsilon = -1$. -/
@[expose]
def eulerQuintupleNumMinus (a b c d p : R) : R := eulerQuintupleNum a b c d p (-1)

/-- Defining formula for `PaperLib.eulerQuintupleNumMinus`. -/
theorem eulerQuintupleNumMinus_def (a b c d p : R) :
    eulerQuintupleNumMinus a b c d p = eulerQuintupleNum a b c d p (-1) := rfl

/-- Expanded polynomial expression for `PaperLib.eulerQuintupleNumMinus`. -/
theorem eulerQuintupleNumMinus_eq (a b c d p : R) :
    eulerQuintupleNumMinus a b c d p = (a + b + c + d) * (a * b * c * d + 1) +
      2 * (a * b * c + a * b * d + a * c * d + b * c * d) - 2 * p := by
  rw [eulerQuintupleNumMinus_def, eulerQuintupleNum_def]; ring

/-- The difference $N_+ - N_-$ between the two branches of `PaperLib.eulerQuintupleNum` equals
$4p$. -/
theorem eulerQuintupleNumPlus_sub_eulerQuintupleNumMinus (a b c d p : R) :
    eulerQuintupleNumPlus a b c d p - eulerQuintupleNumMinus a b c d p = 4 * p := by
  rw [eulerQuintupleNumPlus_eq, eulerQuintupleNumMinus_eq]; ring

private lemma mul_eulerQuintupleNum_add_sq_aux {a b c d r s t u v w ε : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2) (hε : ε ^ 2 = 1) :
    a * eulerQuintupleNum a b c d (r * s * t * u * v * w) ε + (a * b * c * d - 1) ^ 2 =
      (a * t * v * w + ε * r * s * u) ^ 2 := by
  calc a * eulerQuintupleNum a b c d (r * s * t * u * v * w) ε + (a * b * c * d - 1) ^ 2
    _ = a ^ 2 * (b * c + 1) * (b * d + 1) * (c * d + 1) + 2 * a * ε * (r * s * t * u * v * w) +
          1 * (a * b + 1) * (a * c + 1) * (a * d + 1) := by rw [eulerQuintupleNum_def]; ring
    _ = a ^ 2 * t ^ 2 * v ^ 2 * w ^ 2 + 2 * a * ε * (r * s * t * u * v * w) +
          ε ^ 2 * r ^ 2 * s ^ 2 * u ^ 2 := by rw [hr, hs, hu, ht, hv, hw, hε]
    _ = (a * t * v * w + ε * r * s * u) ^ 2 := by ring

/-- Universal polynomial completion over any commutative ring: whenever $ab + 1 = r^2$,
$ac + 1 = s^2$, $ad + 1 = u^2$, $bc + 1 = t^2$, $bd + 1 = v^2$, $cd + 1 = w^2$, and
$\varepsilon^2 = 1$, all four products $x N_\varepsilon + (abcd - 1)^2$ ($x \in \{a, b, c, d\}$)
are explicit squares in $R$. -/
theorem eulerQuintupleNum_sq_identities {a b c d r s t u v w ε : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2) (hε : ε ^ 2 = 1) :
    let p := r * s * t * u * v * w
    (a * eulerQuintupleNum a b c d p ε + (a * b * c * d - 1) ^ 2 =
        (a * t * v * w + ε * r * s * u) ^ 2) ∧
      (b * eulerQuintupleNum a b c d p ε + (a * b * c * d - 1) ^ 2 =
        (b * s * u * w + ε * r * t * v) ^ 2) ∧
      (c * eulerQuintupleNum a b c d p ε + (a * b * c * d - 1) ^ 2 =
        (c * r * u * v + ε * s * t * w) ^ 2) ∧
      (d * eulerQuintupleNum a b c d p ε + (a * b * c * d - 1) ^ 2 =
        (d * r * s * t + ε * u * v * w) ^ 2) := by
  have hba : b * a + 1 = r ^ 2 := by rw [mul_comm, hr]
  have hca : c * a + 1 = s ^ 2 := by rw [mul_comm, hs]
  have hcb : c * b + 1 = t ^ 2 := by rw [mul_comm, ht]
  have hda : d * a + 1 = u ^ 2 := by rw [mul_comm, hu]
  have hdb : d * b + 1 = v ^ 2 := by rw [mul_comm, hv]
  have hdc : d * c + 1 = w ^ 2 := by rw [mul_comm, hw]
  refine ⟨mul_eulerQuintupleNum_add_sq_aux hr hs hu ht hv hw hε, ?_, ?_, ?_⟩
  · calc b * eulerQuintupleNum a b c d (r * s * t * u * v * w) ε + (a * b * c * d - 1) ^ 2
      _ = b * eulerQuintupleNum b a c d (r * t * s * v * u * w) ε + (b * a * c * d - 1) ^ 2 := by
          simp only [eulerQuintupleNum_def]; ring
      _ = (b * s * u * w + ε * r * t * v) ^ 2 :=
          mul_eulerQuintupleNum_add_sq_aux hba ht hv hs hu hw hε
  · calc c * eulerQuintupleNum a b c d (r * s * t * u * v * w) ε + (a * b * c * d - 1) ^ 2
      _ = c * eulerQuintupleNum c a b d (s * t * r * w * u * v) ε + (c * a * b * d - 1) ^ 2 := by
          simp only [eulerQuintupleNum_def]; ring
      _ = (c * r * u * v + ε * s * t * w) ^ 2 :=
          mul_eulerQuintupleNum_add_sq_aux hca hcb hw hr hu hv hε
  · calc d * eulerQuintupleNum a b c d (r * s * t * u * v * w) ε + (a * b * c * d - 1) ^ 2
      _ = d * eulerQuintupleNum d a b c (u * v * r * w * s * t) ε + (d * a * b * c - 1) ^ 2 := by
          simp only [eulerQuintupleNum_def]; ring
      _ = (d * r * s * t + ε * u * v * w) ^ 2 :=
          mul_eulerQuintupleNum_add_sq_aux hda hdb hdc hr hs ht hε

/-- Positive-branch ($\varepsilon = 1$) universal square-completion identities for
`PaperLib.eulerQuintupleNumPlus` over any commutative ring. -/
theorem eulerQuintupleNumPlus_sq_identities {a b c d r s t u v w : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2) :
    let p := r * s * t * u * v * w
    (a * eulerQuintupleNumPlus a b c d p + (a * b * c * d - 1) ^ 2 =
        (a * t * v * w + r * s * u) ^ 2) ∧
      (b * eulerQuintupleNumPlus a b c d p + (a * b * c * d - 1) ^ 2 =
        (b * s * u * w + r * t * v) ^ 2) ∧
      (c * eulerQuintupleNumPlus a b c d p + (a * b * c * d - 1) ^ 2 =
        (c * r * u * v + s * t * w) ^ 2) ∧
      (d * eulerQuintupleNumPlus a b c d p + (a * b * c * d - 1) ^ 2 =
        (d * r * s * t + u * v * w) ^ 2) := by
  simpa [eulerQuintupleNumPlus_def] using
    eulerQuintupleNum_sq_identities hr hs hu ht hv hw (one_pow 2)

/-- Negative-branch ($\varepsilon = -1$) universal square-completion identities for
`PaperLib.eulerQuintupleNumMinus` over any commutative ring. -/
theorem eulerQuintupleNumMinus_sq_identities {a b c d r s t u v w : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2) :
    let p := r * s * t * u * v * w
    (a * eulerQuintupleNumMinus a b c d p + (a * b * c * d - 1) ^ 2 =
        (a * t * v * w - r * s * u) ^ 2) ∧
      (b * eulerQuintupleNumMinus a b c d p + (a * b * c * d - 1) ^ 2 =
        (b * s * u * w - r * t * v) ^ 2) ∧
      (c * eulerQuintupleNumMinus a b c d p + (a * b * c * d - 1) ^ 2 =
        (c * r * u * v - s * t * w) ^ 2) ∧
      (d * eulerQuintupleNumMinus a b c d p + (a * b * c * d - 1) ^ 2 =
        (d * r * s * t - u * v * w) ^ 2) := by
  have h := eulerQuintupleNum_sq_identities hr hs hu ht hv hw (neg_one_sq (R := R))
  dsimp only at h ⊢; simp only [eulerQuintupleNumMinus_def]
  exact ⟨by rw [h.1]; ring, by rw [h.2.1]; ring, by rw [h.2.2.1]; ring, by rw [h.2.2.2]; ring⟩

/-- On any regular quadruple $d = a + b + c + 2abc + 2rst$ with $(u, v, w) = (at + rs, bs + rt,
cr + st)$ in a commutative ring $R$ where $ab + 1 = r^2$, $ac + 1 = s^2$, and $bc + 1 = t^2$,
one has $uvw - drst = abcd - 1$. -/
theorem uvw_sub_mul_eq_of_regular {a b c d r s t u v w : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hu : u = a * t + r * s) (hv : v = b * s + r * t) (hw : w = c * r + s * t) :
    u * v * w - d * r * s * t = a * b * c * d - 1 := by
  calc u * v * w - d * r * s * t
    _ = r * s * t * (a * t ^ 2 + b * s ^ 2 + c * r ^ 2 - a - b - c - a * b * c) +
          a * b * s ^ 2 * t ^ 2 + a * c * r ^ 2 * t ^ 2 + b * c * r ^ 2 * s ^ 2 -
          r ^ 2 * s ^ 2 * t ^ 2 := by rw [hu, hv, hw, hd]; ring
    _ = r * s * t * (a * (b * c + 1) + b * (a * c + 1) + c * (a * b + 1) -
            a - b - c - a * b * c) +
          a * b * (a * c + 1) * (b * c + 1) + a * c * (a * b + 1) * (b * c + 1) +
          b * c * (a * b + 1) * (a * c + 1) - (a * b + 1) * (a * c + 1) * (b * c + 1) := by
        rw [hr, hs, ht]
    _ = a * b * c * (a + b + c + 2 * a * b * c + 2 * r * s * t) - 1 := by ring
    _ = a * b * c * d - 1 := by rw [hd]

/-- On any regular quadruple $d = a + b + c + 2abc + 2rst$ with $(u, v, w) = (at + rs, bs + rt,
cr + st)$ in a commutative ring $R$ where $ab + 1 = r^2$, $ac + 1 = s^2$, and $bc + 1 = t^2$,
the negative-branch numerator $N_-$ vanishes identically. -/
theorem eulerQuintupleNumMinus_eq_zero_of_regular {a b c d r s t u v w : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hu : u = a * t + r * s) (hv : v = b * s + r * t) (hw : w = c * r + s * t) :
    eulerQuintupleNumMinus a b c d (r * s * t * u * v * w) = 0 := by
  have huvw : u * v * w = d * r * s * t + a * b * c * d - 1 := by
    have hsub := uvw_sub_mul_eq_of_regular hr hs ht hd hu hv hw
    calc u * v * w = u * v * w - d * r * s * t + d * r * s * t := by ring
      _ = d * r * s * t + a * b * c * d - 1 := by rw [hsub]; ring
  have hprod6 : r * s * t * u * v * w = r * s * t * (u * v * w) := by ring
  have h2rst : 2 * r * s * t = d - a - b - c - 2 * a * b * c := by rw [hd]; ring
  calc eulerQuintupleNumMinus a b c d (r * s * t * u * v * w)
    _ = (a + b + c + d) * (a * b * c * d + 1) +
          2 * (a * b * c + a * b * d + a * c * d + b * c * d) -
          2 * d * (r ^ 2 * s ^ 2 * t ^ 2) - (2 * r * s * t) * (a * b * c * d - 1) := by
        rw [eulerQuintupleNumMinus_eq, hprod6, huvw]; ring
    _ = (a + b + c + d) * (a * b * c * d + 1) +
          2 * (a * b * c + a * b * d + a * c * d + b * c * d) -
          2 * d * ((a * b + 1) * (a * c + 1) * (b * c + 1)) -
          (d - a - b - c - 2 * a * b * c) * (a * b * c * d - 1) := by rw [hr, hs, ht, h2rst]
    _ = 0 := by ring

/-- On any regular quadruple $d = a + b + c + 2abc + 2rst$ with $(u, v, w) = (at + rs, bs + rt,
cr + st)$ in a commutative ring $R$ where $ab + 1 = r^2$, $ac + 1 = s^2$, and $bc + 1 = t^2$,
the positive-branch numerator simplifies to $N_+ = 4 r s t u v w$. -/
theorem eulerQuintupleNumPlus_eq_four_mul_of_regular {a b c d r s t u v w : R}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hu : u = a * t + r * s) (hv : v = b * s + r * t) (hw : w = c * r + s * t) :
    eulerQuintupleNumPlus a b c d (r * s * t * u * v * w) = 4 * r * s * t * u * v * w := by
  have hdiff := eulerQuintupleNumPlus_sub_eulerQuintupleNumMinus a b c d (r * s * t * u * v * w)
  rw [eulerQuintupleNumMinus_eq_zero_of_regular hr hs ht hd hu hv hw, sub_zero] at hdiff
  rw [hdiff]; ring

end CommRing

end PaperLib

/-! ### Rational Diophantine sets and $m$-tuples on `Finset ℚ` -/

namespace PaperLib.Finset

/-- A finite set $S \subseteq \mathbb{Q}$ is a rational Diophantine set with shift $q \in
\mathbb{Q}$ if every element of $S$ is strictly positive and $xy + q$ is a square in $\mathbb{Q}$
for all distinct $x, y \in S$. -/
@[expose]
def IsRatDiophantineSet (S : Finset ℚ) (q : ℚ) : Prop :=
  (∀ x ∈ S, 0 < x) ∧ (S : Set ℚ).Pairwise fun x y ↦ IsSquare (x * y + q)

/-- Defining formula for `PaperLib.Finset.IsRatDiophantineSet`. -/
theorem isRatDiophantineSet_def (S : Finset ℚ) (q : ℚ) :
    IsRatDiophantineSet S q =
      ((∀ x ∈ S, 0 < x) ∧ (S : Set ℚ).Pairwise fun x y ↦ IsSquare (x * y + q)) := rfl

@[grind =]
theorem isRatDiophantineSet_iff {S : Finset ℚ} {q : ℚ} :
    IsRatDiophantineSet S q ↔
      (∀ x ∈ S, 0 < x) ∧ (S : Set ℚ).Pairwise fun x y ↦ IsSquare (x * y + q) := Iff.rfl

/-- Every element of a rational Diophantine set is strictly positive. -/
theorem IsRatDiophantineSet.pos {S : Finset ℚ} {q : ℚ} (h : IsRatDiophantineSet S q) {x : ℚ}
    (hx : x ∈ S) : 0 < x := h.1 x hx

/-- Zero never belongs to a rational Diophantine set. -/
theorem IsRatDiophantineSet.zero_notMem {S : Finset ℚ} {q : ℚ} (h : IsRatDiophantineSet S q) :
    (0 : ℚ) ∉ S := fun h0 ↦ lt_irrefl (0 : ℚ) (h.pos h0)

/-- Distinct elements $x, y$ of a rational Diophantine set with shift $q$ satisfy
`IsSquare (x * y + q)`. -/
theorem IsRatDiophantineSet.isSquare_of_ne {S : Finset ℚ} {q : ℚ} (h : IsRatDiophantineSet S q)
    {x y : ℚ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : IsSquare (x * y + q) := h.2 hx hy hxy

/-- When $0 \le q$, distinct elements $x, y$ of a rational Diophantine set with shift $q$ admit a
strictly positive rational root $r > 0$ satisfying $xy + q = r^2$. -/
theorem IsRatDiophantineSet.exists_pos_sq_of_ne {S : Finset ℚ} {q : ℚ}
    (h : IsRatDiophantineSet S q) (hq : 0 ≤ q) {x y : ℚ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : ∃ r : ℚ, 0 < r ∧ x * y + q = r ^ 2 := by
  obtain ⟨r₀, hr₀⟩ := h.isSquare_of_ne hx hy hxy
  have hxy_pos : 0 < x * y + q := add_pos_of_pos_of_nonneg (mul_pos (h.pos hx) (h.pos hy)) hq
  have hr₀_ne : r₀ ≠ 0 := fun h0 ↦ hxy_pos.ne' (by rw [h0, mul_zero] at hr₀; exact hr₀)
  exact ⟨|r₀|, abs_pos.mpr hr₀_ne, by rw [sq_abs, sq, ← hr₀]⟩

/-- A finite set $S \subseteq \mathbb{Q}$ is a rational Diophantine $m$-tuple with shift
$q \in \mathbb{Q}$ if $S$ is a rational Diophantine set with shift $q$ and $|S| = m$. Classical
rational Diophantine $m$-tuples correspond to $q = 1$. -/
@[expose]
def IsRatDiophantineTuple (S : Finset ℚ) (q : ℚ) (m : ℕ) : Prop :=
  IsRatDiophantineSet S q ∧ S.card = m

/-- Defining formula for `PaperLib.Finset.IsRatDiophantineTuple`. -/
theorem isRatDiophantineTuple_def (S : Finset ℚ) (q : ℚ) (m : ℕ) :
    IsRatDiophantineTuple S q m = (IsRatDiophantineSet S q ∧ S.card = m) := rfl

@[grind =]
theorem isRatDiophantineTuple_iff {S : Finset ℚ} {q : ℚ} {m : ℕ} :
    IsRatDiophantineTuple S q m ↔ IsRatDiophantineSet S q ∧ S.card = m := Iff.rfl

/-- Cardinality equality `S.card = m` of a rational Diophantine $m$-tuple. -/
theorem IsRatDiophantineTuple.card_eq {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (h : IsRatDiophantineTuple S q m) : S.card = m := h.2

/-- Every element of a rational Diophantine $m$-tuple is strictly positive. -/
theorem IsRatDiophantineTuple.pos {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (h : IsRatDiophantineTuple S q m) {x : ℚ} (hx : x ∈ S) : 0 < x := h.1.pos hx

/-- Zero never belongs to a rational Diophantine $m$-tuple. -/
theorem IsRatDiophantineTuple.zero_notMem {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (h : IsRatDiophantineTuple S q m) : (0 : ℚ) ∉ S := h.1.zero_notMem

/-- Distinct elements $x, y$ of a rational Diophantine $m$-tuple satisfy `IsSquare (x * y + q)`. -/
theorem IsRatDiophantineTuple.isSquare_of_ne {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (h : IsRatDiophantineTuple S q m) {x y : ℚ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    IsSquare (x * y + q) := h.1.isSquare_of_ne hx hy hxy

/-- When $0 \le q$, distinct elements $x, y$ of a rational Diophantine $m$-tuple with shift $q$
admit $r \in \mathbb{Q}$ with $0 < r$ and $xy + q = r^2$. -/
theorem IsRatDiophantineTuple.exists_pos_sq_of_ne {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (h : IsRatDiophantineTuple S q m) (hq : 0 ≤ q) {x y : ℚ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : ∃ r : ℚ, 0 < r ∧ x * y + q = r ^ 2 :=
  h.1.exists_pos_sq_of_ne hq hx hy hxy

@[simp]
theorem isRatDiophantineSet_empty (q : ℚ) : IsRatDiophantineSet (∅ : Finset ℚ) q := by
  simp [isRatDiophantineSet_def]

@[simp, grind =]
theorem isRatDiophantineSet_singleton {x q : ℚ} :
    IsRatDiophantineSet ({x} : Finset ℚ) q ↔ 0 < x := by simp [isRatDiophantineSet_def]

/-- Downward closure of `PaperLib.Finset.IsRatDiophantineSet` under subset inclusion. -/
theorem IsRatDiophantineSet.mono {S T : Finset ℚ} {q : ℚ} (hST : S ⊆ T)
    (hT : IsRatDiophantineSet T q) : IsRatDiophantineSet S q :=
  ⟨fun x hx ↦ hT.1 x (hST hx), hT.2.mono (Finset.coe_subset.mpr hST)⟩

/-- Adjoining a fresh element $x \notin S$ preserves `PaperLib.Finset.IsRatDiophantineSet` if and
only if $0 < x$, $S$ is a rational Diophantine set with shift $q$, and $xy + q$ is a rational square
for every $y \in S$. -/
theorem isRatDiophantineSet_insert {x : ℚ} {S : Finset ℚ} {q : ℚ} (hx : x ∉ S) :
    IsRatDiophantineSet (insert x S) q ↔
      0 < x ∧ IsRatDiophantineSet S q ∧ ∀ y ∈ S, IsSquare (x * y + q) := by
  rw [isRatDiophantineSet_def, isRatDiophantineSet_def, Finset.forall_mem_insert,
    Finset.coe_insert, Set.pairwise_insert]
  simp only [Finset.mem_coe]
  refine ⟨fun ⟨⟨hx_pos, hpos⟩, hpair, hins⟩ ↦
    ⟨hx_pos, ⟨hpos, hpair⟩, fun y hy ↦ (hins y hy (fun h ↦ hx (h ▸ hy))).1⟩, ?_⟩
  rintro ⟨hx_pos, ⟨hpos, hpair⟩, hins⟩
  exact ⟨⟨hx_pos, hpos⟩, hpair, fun y hy _ ↦ ⟨hins y hy, by rw [mul_comm]; exact hins y hy⟩⟩

@[simp]
theorem isRatDiophantineTuple_empty {q : ℚ} {m : ℕ} :
    IsRatDiophantineTuple (∅ : Finset ℚ) q m ↔ m = 0 := by
  simp [isRatDiophantineTuple_def, eq_comm]

@[simp]
theorem isRatDiophantineTuple_zero_right {S : Finset ℚ} {q : ℚ} :
    IsRatDiophantineTuple S q 0 ↔ S = ∅ :=
  ⟨fun h ↦ Finset.card_eq_zero.mp h.card_eq, fun h ↦ h ▸ ⟨isRatDiophantineSet_empty q, rfl⟩⟩

theorem isRatDiophantineTuple_insert_succ_iff {x : ℚ} {S : Finset ℚ} {q : ℚ} {m : ℕ}
    (hcard : S.card ≤ m) :
    IsRatDiophantineTuple (insert x S) q (m + 1) ↔
      x ∉ S ∧ 0 < x ∧ IsRatDiophantineTuple S q m ∧ ∀ y ∈ S, IsSquare (x * y + q) := by
  by_cases hx : x ∈ S
  · simp only [Finset.insert_eq_of_mem hx, isRatDiophantineTuple_def, hx, not_true_eq_false,
      false_and, iff_false]
    rintro ⟨_, h⟩; omega
  · rw [isRatDiophantineTuple_def, isRatDiophantineTuple_def, isRatDiophantineSet_insert hx,
      Finset.card_insert_of_notMem hx, Nat.add_right_cancel_iff]; tauto

theorem isRatDiophantineTuple_singleton_iff {x q : ℚ} :
    IsRatDiophantineTuple ({x} : Finset ℚ) q 1 ↔ 0 < x := by simp [isRatDiophantineTuple_def]

theorem isRatDiophantineTuple_pair_iff {x y q : ℚ} :
    IsRatDiophantineTuple ({x, y} : Finset ℚ) q 2 ↔
      0 < x ∧ 0 < y ∧ x ≠ y ∧ IsSquare (x * y + q) := by
  rw [isRatDiophantineTuple_insert_succ_iff (by simp : ({y} : Finset ℚ).card ≤ 1),
    isRatDiophantineTuple_singleton_iff]
  simp only [Finset.mem_singleton, forall_eq]; tauto

theorem isRatDiophantineTuple_triple_iff {x y z q : ℚ} :
    IsRatDiophantineTuple ({x, y, z} : Finset ℚ) q 3 ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        IsSquare (x * y + q) ∧ IsSquare (x * z + q) ∧ IsSquare (y * z + q) := by
  have hle : ({y, z} : Finset ℚ).card ≤ 2 := (Finset.card_insert_le y {z}).trans (by simp)
  rw [isRatDiophantineTuple_insert_succ_iff hle, isRatDiophantineTuple_pair_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]; tauto

theorem isRatDiophantineTuple_quadruple_iff {a b c d q : ℚ} :
    IsRatDiophantineTuple ({a, b, c, d} : Finset ℚ) q 4 ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        IsSquare (a * b + q) ∧ IsSquare (a * c + q) ∧ IsSquare (a * d + q) ∧
        IsSquare (b * c + q) ∧ IsSquare (b * d + q) ∧ IsSquare (c * d + q) := by
  have hle : ({b, c, d} : Finset ℚ).card ≤ 3 :=
    (Finset.card_insert_le b {c, d}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le c {d}).trans (by simp)) 1)
  rw [isRatDiophantineTuple_insert_succ_iff hle, isRatDiophantineTuple_triple_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, forall_eq_or_imp, forall_eq]; tauto

/-- Exact embedding equivalence between integer $D(n)$-sets (`Finset ℕ`) and rational Diophantine
sets with shift $(n : \mathbb{Q})$ under `Nat.cast : ℕ → ℚ`. -/
theorem isRatDiophantineSet_image_natCast_iff {S : Finset ℕ} {n : ℤ} :
    IsRatDiophantineSet (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) ↔ IsDiophantineSet S n := by
  rw [isRatDiophantineSet_iff, isDiophantineSet_iff]
  refine ⟨fun ⟨hpos, hpair⟩ ↦ ⟨fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩,
    fun ⟨hpos, hpair⟩ ↦ ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩⟩
  · exact Nat.cast_pos.mp (hpos (a : ℚ) (Finset.mem_image_of_mem Nat.cast ha))
  · have hsq : IsSquare ((a : ℚ) * (b : ℚ) + (n : ℚ)) := hpair
      (Finset.mem_image_of_mem Nat.cast ha) (Finset.mem_image_of_mem Nat.cast hb)
      (Nat.cast_injective.ne hab)
    have hcast : ((a : ℚ) * (b : ℚ) + (n : ℚ)) = (((a : ℤ) * (b : ℤ) + n : ℤ) : ℚ) := by
      push_cast; ring
    rwa [hcast, Rat.isSquare_intCast_iff] at hsq
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact Nat.cast_pos.mpr (hpos a ha)
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have hcast : ((a : ℚ) * (b : ℚ) + (n : ℚ)) = (((a : ℤ) * (b : ℤ) + n : ℤ) : ℚ) := by
      push_cast; ring
    rw [hcast, Rat.isSquare_intCast_iff]
    exact hpair ha hb (fun hab ↦ hxy (congrArg Nat.cast hab))

/-- Casting an integer $D(n)$-set to `Finset ℚ` yields a rational Diophantine set with shift
$(n : \mathbb{Q})$. -/
theorem IsDiophantineSet.image_natCast {S : Finset ℕ} {n : ℤ} (hS : IsDiophantineSet S n) :
    IsRatDiophantineSet (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) :=
  isRatDiophantineSet_image_natCast_iff.mpr hS

/-- Exact embedding equivalence between integer $D(n)$-$m$-tuples (`Finset ℕ`) and rational
Diophantine $m$-tuples with shift $(n : \mathbb{Q})$ under `Nat.cast : ℕ → ℚ`. -/
theorem isRatDiophantineTuple_image_natCast_iff {S : Finset ℕ} {n : ℤ} {m : ℕ} :
    IsRatDiophantineTuple (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) m ↔ IsDiophantineTuple S n m := by
  rw [isRatDiophantineTuple_iff, isDiophantineTuple_iff, isRatDiophantineSet_image_natCast_iff,
    Finset.card_image_of_injective S Nat.cast_injective]

/-- Casting an integer $D(n)$-$m$-tuple to `Finset ℚ` yields a rational Diophantine $m$-tuple with
shift $(n : \mathbb{Q})$. -/
theorem IsDiophantineTuple.image_natCast {S : Finset ℕ} {n : ℤ} {m : ℕ}
    (hS : IsDiophantineTuple S n m) :
    IsRatDiophantineTuple (S.image (Nat.cast : ℕ → ℚ)) (n : ℚ) m :=
  isRatDiophantineTuple_image_natCast_iff.mpr hS

end PaperLib.Finset

/-! ### Euler's rational fifth element and simplification on regular quadruples -/

namespace PaperLib.Rat

/-- Euler's rational fifth element $e_+ = N_+ / (abcd - 1)^2$ associated to a quadruple
$(a, b, c, d)$ over $\mathbb{Q}$ and six pairwise square roots $(r, s, t, u, v, w)$. -/
@[expose]
def eulerFifthElem (a b c d r s t u v w : ℚ) : ℚ :=
  eulerQuintupleNumPlus a b c d (r * s * t * u * v * w) / (a * b * c * d - 1) ^ 2

/-- Defining formula for `PaperLib.Rat.eulerFifthElem`. -/
theorem eulerFifthElem_def (a b c d r s t u v w : ℚ) :
    eulerFifthElem a b c d r s t u v w =
      eulerQuintupleNumPlus a b c d (r * s * t * u * v * w) / (a * b * c * d - 1) ^ 2 := rfl

private lemma eulerFifthElem_mul_sq {a b c d r s t u v w : ℚ} (hprod : a * b * c * d ≠ 1) :
    eulerFifthElem a b c d r s t u v w * (a * b * c * d - 1) ^ 2 =
      eulerQuintupleNumPlus a b c d (r * s * t * u * v * w) := by
  rw [eulerFifthElem_def]; exact div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hprod))

/-- For positive rationals $a, b, c, d, r, s, t, u, v, w \in \mathbb{Q}_{>0}$ with $abcd \ne 1$,
Euler's fifth element $e_+$ is strictly positive. -/
theorem eulerFifthElem_pos {a b c d r s t u v w : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hprod : a * b * c * d ≠ 1) : 0 < eulerFifthElem a b c d r s t u v w := by
  rw [eulerFifthElem_def, eulerQuintupleNumPlus_eq]
  exact div_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hprod))

/-- Exact rational square identities for $x e_+ + 1$ ($x \in \{a, b, c, d\}$) whenever the six
pairwise square relations hold in $\mathbb{Q}$ and $abcd \ne 1$. -/
theorem eulerFifthElem_sq_identities {a b c d r s t u v w : ℚ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2)
    (hprod : a * b * c * d ≠ 1) :
    let e := eulerFifthElem a b c d r s t u v w
    let D := a * b * c * d - 1
    (a * e + 1 = ((a * t * v * w + r * s * u) / D) ^ 2) ∧
      (b * e + 1 = ((b * s * u * w + r * t * v) / D) ^ 2) ∧
      (c * e + 1 = ((c * r * u * v + s * t * w) / D) ^ 2) ∧
      (d * e + 1 = ((d * r * s * t + u * v * w) / D) ^ 2) := by
  have hD : (a * b * c * d - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hprod)
  obtain ⟨h1, h2, h3, h4⟩ := eulerQuintupleNumPlus_sq_identities hr hs hu ht hv hw
  have hm := eulerFifthElem_mul_sq (r := r) (s := s) (t := t) (u := u) (v := v) (w := w) hprod
  have hdiv : ∀ {x y : ℚ}, x * eulerQuintupleNumPlus a b c d (r * s * t * u * v * w) +
      (a * b * c * d - 1) ^ 2 = y ^ 2 →
      x * eulerFifthElem a b c d r s t u v w + 1 = (y / (a * b * c * d - 1)) ^ 2 := by
    intro x y hxy; rw [div_pow, eq_div_iff hD]
    calc (x * eulerFifthElem a b c d r s t u v w + 1) * (a * b * c * d - 1) ^ 2
      _ = x * (eulerFifthElem a b c d r s t u v w * (a * b * c * d - 1) ^ 2) +
            (a * b * c * d - 1) ^ 2 := by ring
      _ = y ^ 2 := by rw [hm, hxy]
  exact ⟨hdiv h1, hdiv h2, hdiv h3, hdiv h4⟩

/-- For positive rationals $a, b, c, d, r, s, t, u, v, w \in \mathbb{Q}_{>0}$ satisfying the six
square relations and $abcd \ne 1$, Euler's fifth element $e_+$ is positive and $x e_+ + 1$ is the
square of a strictly positive rational number ($\mathrm{root} / |abcd - 1| > 0$) for every
$x \in \{a, b, c, d\}$. -/
theorem eulerFifthElem_pos_and_exists_pos_sq {a b c d r s t u v w : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hr_pos : 0 < r) (hs_pos : 0 < s) (ht_pos : 0 < t)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hw_pos : 0 < w)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2)
    (hprod : a * b * c * d ≠ 1) :
    0 < eulerFifthElem a b c d r s t u v w ∧
      ∀ x ∈ ({a, b, c, d} : Finset ℚ),
        ∃ y : ℚ, 0 < y ∧ x * eulerFifthElem a b c d r s t u v w + 1 = y ^ 2 := by
  refine ⟨eulerFifthElem_pos ha hb hc hd hr_pos hs_pos ht_pos hu_pos hv_pos hw_pos hprod, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := eulerFifthElem_sq_identities hr hs hu ht hv hw hprod
  have hDabs : 0 < |a * b * c * d - 1| := abs_pos.mpr (sub_ne_zero.mpr hprod)
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hxa | hxb | hxc | hxd
  · exact ⟨(a * t * v * w + r * s * u) / |a * b * c * d - 1|, div_pos (by positivity) hDabs,
      by rw [hxa, div_pow, sq_abs, ← div_pow, h1]⟩
  · exact ⟨(b * s * u * w + r * t * v) / |a * b * c * d - 1|, div_pos (by positivity) hDabs,
      by rw [hxb, div_pow, sq_abs, ← div_pow, h2]⟩
  · exact ⟨(c * r * u * v + s * t * w) / |a * b * c * d - 1|, div_pos (by positivity) hDabs,
      by rw [hxc, div_pow, sq_abs, ← div_pow, h3]⟩
  · exact ⟨(d * r * s * t + u * v * w) / |a * b * c * d - 1|, div_pos (by positivity) hDabs,
      by rw [hxd, div_pow, sq_abs, ← div_pow, h4]⟩

/-- Whenever the six square relations hold in $\mathbb{Q}$ and $abcd \ne 1$, $x e_+ + 1$ is a
square in $\mathbb{Q}$ for every $x \in \{a, b, c, d\}$. -/
theorem eulerFifthElem_isSquare_of_mem {a b c d r s t u v w x : ℚ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2)
    (hprod : a * b * c * d ≠ 1) (hx : x ∈ ({a, b, c, d} : Finset ℚ)) :
    IsSquare (x * eulerFifthElem a b c d r s t u v w + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := eulerFifthElem_sq_identities hr hs hu ht hv hw hprod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hxa | hxb | hxc | hxd
  · exact ⟨(a * t * v * w + r * s * u) / (a * b * c * d - 1), by rw [hxa, h1, sq]⟩
  · exact ⟨(b * s * u * w + r * t * v) / (a * b * c * d - 1), by rw [hxb, h2, sq]⟩
  · exact ⟨(c * r * u * v + s * t * w) / (a * b * c * d - 1), by rw [hxc, h3, sq]⟩
  · exact ⟨(d * r * s * t + u * v * w) / (a * b * c * d - 1), by rw [hxd, h4, sq]⟩

/-- Regular-quadruple simplification of Euler's rational fifth element: when $ab + 1 = r^2$,
$ac + 1 = s^2$, $bc + 1 = t^2$, $d = a + b + c + 2abc + 2rst$, $(u, v, w) = (at + rs, bs + rt,
cr + st)$, and $abcd \ne 1$, one has $e_+ = 4 r s t u v w / (abcd - 1)^2$. -/
theorem eulerFifthElem_eq_of_regular {a b c d r s t u v w : ℚ}
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hu : u = a * t + r * s) (hv : v = b * s + r * t) (hw : w = c * r + s * t)
    (hprod : a * b * c * d ≠ 1) :
    eulerFifthElem a b c d r s t u v w =
      4 * r * s * t * u * v * w / (a * b * c * d - 1) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hprod)), eulerFifthElem_mul_sq hprod]
  exact eulerQuintupleNumPlus_eq_four_mul_of_regular hr hs ht hd hu hv hw

private lemma regular_fourth_sq_aux {x y z r s t : ℚ}
    (hr : x * y + 1 = r ^ 2) (hs : x * z + 1 = s ^ 2) (ht : y * z + 1 = t ^ 2) :
    x * (x + y + z + 2 * x * y * z + 2 * r * s * t) + 1 = (x * t + r * s) ^ 2 := by
  calc x * (x + y + z + 2 * x * y * z + 2 * r * s * t) + 1
    _ = x ^ 2 * (y * z + 1) + (x * y + 1) * (x * z + 1) + 2 * x * r * s * t := by ring
    _ = x ^ 2 * t ^ 2 + r ^ 2 * s ^ 2 + 2 * x * r * s * t := by rw [hr, hs, ht]
    _ = (x * t + r * s) ^ 2 := by ring

/-- Full specification of Euler's rational fifth element on a regular positive rational quadruple
$\{a, b, c, d\} \subset \mathbb{Q}_{>0}$ with $abcd \ne 1$, $d = a + b + c + 2abc + 2rst$, and
$(u, v, w) = (at + rs, bs + rt, cr + st)$. -/
theorem eulerFifthElem_regular_spec {a b c d r s t u v w : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr_pos : 0 < r) (hs_pos : 0 < s) (ht_pos : 0 < t)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (ht : b * c + 1 = t ^ 2)
    (hd : d = a + b + c + 2 * a * b * c + 2 * r * s * t)
    (hu : u = a * t + r * s) (hv : v = b * s + r * t) (hw : w = c * r + s * t)
    (hprod : a * b * c * d ≠ 1) :
    0 < eulerFifthElem a b c d r s t u v w ∧
      (∀ x ∈ ({a, b, c, d} : Finset ℚ),
        ∃ y : ℚ, 0 < y ∧ x * eulerFifthElem a b c d r s t u v w + 1 = y ^ 2) ∧
      u * v * w - d * r * s * t = a * b * c * d - 1 ∧
      eulerQuintupleNumMinus a b c d (r * s * t * u * v * w) = 0 ∧
      eulerFifthElem a b c d r s t u v w =
        4 * r * s * t * u * v * w / (a * b * c * d - 1) ^ 2 := by
  have hba : b * a + 1 = r ^ 2 := by rw [mul_comm, hr]
  have hca : c * a + 1 = s ^ 2 := by rw [mul_comm, hs]
  have hcb : c * b + 1 = t ^ 2 := by rw [mul_comm, ht]
  have hu_sq : a * d + 1 = u ^ 2 := by rw [hd, hu]; exact regular_fourth_sq_aux hr hs ht
  have hv_sq : b * d + 1 = v ^ 2 := by
    have h := regular_fourth_sq_aux hba ht hs
    calc b * d + 1 = b * (b + a + c + 2 * b * a * c + 2 * r * t * s) + 1 := by rw [hd]; ring
      _ = v ^ 2 := by rw [hv]; exact h
  have hw_sq : c * d + 1 = w ^ 2 := by
    have h := regular_fourth_sq_aux hca hcb hr
    calc c * d + 1 = c * (c + a + b + 2 * c * a * b + 2 * s * t * r) + 1 := by rw [hd]; ring
      _ = w ^ 2 := by rw [hw]; exact h
  obtain ⟨he_pos, he_sq⟩ := eulerFifthElem_pos_and_exists_pos_sq ha hb hc (by rw [hd]; positivity)
    hr_pos hs_pos ht_pos (by rw [hu]; positivity) (by rw [hv]; positivity) (by rw [hw]; positivity)
    hr hs hu_sq ht hv_sq hw_sq hprod
  exact ⟨he_pos, he_sq, uvw_sub_mul_eq_of_regular hr hs ht hd hu hv hw,
    eulerQuintupleNumMinus_eq_zero_of_regular hr hs ht hd hu hv hw,
    eulerFifthElem_eq_of_regular hr hs ht hd hu hv hw hprod⟩

/-- For every positive integer $x \ge 1$, $(x : \mathbb{Q})^2 + 1$ is never a square in
$\mathbb{Q}$. -/
theorem not_isSquare_natCast_sq_add_one {x : ℕ} (hx : 0 < x) : ¬ IsSquare ((x : ℚ) ^ 2 + 1) := by
  have hcast : ((x : ℚ) ^ 2 + 1) = ((x ^ 2 + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hcast, Rat.isSquare_natCast_iff]
  rintro ⟨k, hk⟩
  rcases le_or_gt k x with hkx | hxk
  · have hle : k * k ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkx hkx
    omega
  · have hge : (x + 1) * (x + 1) ≤ k * k := Nat.mul_le_mul hxk hxk
    have hexp : (x + 1) * (x + 1) = x ^ 2 + 2 * x + 1 := by ring
    omega

/-- Evaluation of Euler's fifth element on Fermat's quadruple $\{1, 3, 8, 120\}$ with positive
roots $(2, 3, 5, 11, 19, 31)$: $e_+ = 777480 / 2879^2$. -/
theorem eulerFifthElem_fermat : eulerFifthElem 1 3 8 120 2 3 5 11 19 31 = 777480 / 2879 ^ 2 := by
  rw [eulerFifthElem_eq_of_regular (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Evaluation of Euler's fifth element on Diophantus's rational quadruple
$\{1/16, 33/16, 17/4, 105/16\}$ with positive roots
$(17/16, 9/8, 25/8, 19/16, 61/16, 43/8)$: $e_+ = 549120 / 101^2$. -/
theorem eulerFifthElem_diophantus :
    eulerFifthElem (1 / 16) (33 / 16) (17 / 4) (105 / 16)
      (17 / 16) (9 / 8) (25 / 8) (19 / 16) (61 / 16) (43 / 8) = 549120 / 101 ^ 2 := by
  rw [eulerFifthElem_def, eulerQuintupleNumPlus_eq]; norm_num

end PaperLib.Rat

/-! ### Unconditional extension of integer quadruples and famous rational quintuples -/

namespace PaperLib.Finset

private lemma insert_quadruple_eq (a b c d e : ℚ) :
    insert e ({a, b, c, d} : Finset ℚ) = {a, b, c, d, e} := by
  ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Adjoining Euler's fifth element $e_+$ to a classical rational Diophantine quadruple
$\{a, b, c, d\}$ with positive roots $(r, s, t, u, v, w)$, $abcd \ne 1$, and
$e_+ \notin \{a, b, c, d\}$ produces a classical rational Diophantine quintuple. -/
theorem isRatDiophantineTuple_insert_eulerFifthElem {a b c d r s t u v w : ℚ}
    (hQ : IsRatDiophantineTuple ({a, b, c, d} : Finset ℚ) 1 4)
    (hr_pos : 0 < r) (hs_pos : 0 < s) (ht_pos : 0 < t)
    (hu_pos : 0 < u) (hv_pos : 0 < v) (hw_pos : 0 < w)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2)
    (hprod : a * b * c * d ≠ 1)
    (hnotMem : Rat.eulerFifthElem a b c d r s t u v w ∉ ({a, b, c, d} : Finset ℚ)) :
    IsRatDiophantineTuple (insert (Rat.eulerFifthElem a b c d r s t u v w)
      ({a, b, c, d} : Finset ℚ)) 1 5 := by
  rw [isRatDiophantineTuple_insert_succ_iff hQ.card_eq.le]
  refine ⟨hnotMem,
    Rat.eulerFifthElem_pos (hQ.pos (by simp)) (hQ.pos (by simp)) (hQ.pos (by simp))
      (hQ.pos (by simp)) hr_pos hs_pos ht_pos hu_pos hv_pos hw_pos hprod,
    hQ, fun x hx ↦ ?_⟩
  rw [mul_comm]; exact Rat.eulerFifthElem_isSquare_of_mem hr hs hu ht hv hw hprod hx

private lemma two_le_mul_of_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 2 ≤ a * b := by
  rcases (by omega : 2 ≤ a ∨ 2 ≤ b) with h2 | h2
  · exact Nat.mul_le_mul h2 hb
  · simpa [mul_comm] using Nat.mul_le_mul ha h2

private lemma six_le_mul_of_ne {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 6 ≤ a * b * c := by
  rcases (by omega : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c) with h3 | h3 | h3
  · calc 6 ≤ a * (b * c) := Nat.mul_le_mul h3 (two_le_mul_of_ne hb hc hbc)
      _ = a * b * c := by ring
  · calc 6 ≤ b * (a * c) := Nat.mul_le_mul h3 (two_le_mul_of_ne ha hc hac)
      _ = a * b * c := by ring
  · exact Nat.mul_le_mul (two_le_mul_of_ne ha hb hab) h3

/-- For any integer $D(n)$-quadruple $\{a, b, c, d\}$, one has $24 \le abcd$. -/
theorem twenty_four_le_mul_of_isDiophantineTuple_four {a b c d : ℕ} {n : ℤ}
    (hS : IsDiophantineTuple ({a, b, c, d} : Finset ℕ) n 4) : 24 ≤ a * b * c * d := by
  obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, _⟩ :=
    isDiophantineTuple_quadruple_iff.mp hS
  rcases (by omega : 4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c ∨ 4 ≤ d) with h4 | h4 | h4 | h4
  · calc 24 ≤ a * (b * c * d) := Nat.mul_le_mul h4 (six_le_mul_of_ne hb hc hd hbc hbd hcd)
      _ = a * b * c * d := by ring
  · calc 24 ≤ b * (a * c * d) := Nat.mul_le_mul h4 (six_le_mul_of_ne ha hc hd hac had hcd)
      _ = a * b * c * d := by ring
  · calc 24 ≤ c * (a * b * d) := Nat.mul_le_mul h4 (six_le_mul_of_ne ha hb hd hab had hbd)
      _ = a * b * c * d := by ring
  · exact Nat.mul_le_mul (six_le_mul_of_ne ha hb hc hab hac hbc) h4

private lemma natCast_sq_and_pos {x y r : ℕ} (h : x * y + 1 = r ^ 2) :
    (x : ℚ) * y + 1 = (r : ℚ) ^ 2 ∧ 0 < (r : ℚ) :=
  ⟨by exact_mod_cast h, Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos r with rfl | hp
    · omega
    · exact hp)⟩

/-- Explicit Euler rational quintuple extension of a classical integer $D(1)$-quadruple
$\{a, b, c, d\}$ with nonnegative integer roots $(r, s, t, u, v, w)$: one has $24 \le abcd$,
$(a : \mathbb{Q}) b c d \ne 1$, $e_+ \notin \{a, b, c, d\}$, and $\{a, b, c, d, e_+\}$ is a
classical rational Diophantine quintuple. -/
theorem eulerFifthElem_notMem_and_isRatDiophantineTuple_five {a b c d r s t u v w : ℕ}
    (hS : IsDiophantineTuple ({a, b, c, d} : Finset ℕ) 1 4)
    (hr : a * b + 1 = r ^ 2) (hs : a * c + 1 = s ^ 2) (hu : a * d + 1 = u ^ 2)
    (ht : b * c + 1 = t ^ 2) (hv : b * d + 1 = v ^ 2) (hw : c * d + 1 = w ^ 2) :
    let e := Rat.eulerFifthElem a b c d r s t u v w
    24 ≤ a * b * c * d ∧ (a : ℚ) * b * c * d ≠ 1 ∧
      e ∉ ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)} : Finset ℚ) ∧
      IsRatDiophantineTuple ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ), e} : Finset ℚ) 1 5 := by
  have h24 : 24 ≤ a * b * c * d := twenty_four_le_mul_of_isDiophantineTuple_four hS
  have hprod : (a : ℚ) * b * c * d ≠ 1 := by exact_mod_cast (by omega : a * b * c * d ≠ 1)
  obtain ⟨hrQ, hrP⟩ := natCast_sq_and_pos hr; obtain ⟨hsQ, hsP⟩ := natCast_sq_and_pos hs
  obtain ⟨huQ, huP⟩ := natCast_sq_and_pos hu; obtain ⟨htQ, htP⟩ := natCast_sq_and_pos ht
  obtain ⟨hvQ, hvP⟩ := natCast_sq_and_pos hv; obtain ⟨hwQ, hwP⟩ := natCast_sq_and_pos hw
  have himg : ({a, b, c, d} : Finset ℕ).image (Nat.cast : ℕ → ℚ) =
      ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)} : Finset ℚ) := by simp
  have hQ : IsRatDiophantineTuple ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)} : Finset ℚ) 1 4 := by
    simpa [himg] using hS.image_natCast
  let e := Rat.eulerFifthElem a b c d r s t u v w
  have hnotMem : e ∉ ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)} : Finset ℚ) := fun hmem ↦ by
    have hsq : IsSquare (e * e + 1) :=
      Rat.eulerFifthElem_isSquare_of_mem hrQ hsQ huQ htQ hvQ hwQ hprod hmem
    rcases Finset.mem_image.mp (himg.symm ▸ hmem) with ⟨x, hx, hxe⟩
    rw [← hxe, ← sq] at hsq
    exact Rat.not_isSquare_natCast_sq_add_one (hS.pos hx) hsq
  have hins := isRatDiophantineTuple_insert_eulerFifthElem hQ hrP hsP htP huP hvP hwP
    hrQ hsQ huQ htQ hvQ hwQ hprod hnotMem
  exact ⟨h24, hprod, hnotMem, insert_quadruple_eq _ _ _ _ _ ▸ hins⟩

/-- Every classical integer $D(1)$-quadruple $S$ extends unconditionally to a classical rational
Diophantine quintuple by adjoining a rational element $e \notin S$. -/
theorem IsDiophantineTuple.exists_isRatDiophantineTuple_five {S : Finset ℕ}
    (hS : IsDiophantineTuple S 1 4) :
    ∃ e : ℚ, e ∉ S.image (Nat.cast : ℕ → ℚ) ∧
      IsRatDiophantineTuple (insert e (S.image (Nat.cast : ℕ → ℚ))) 1 5 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hS.card_eq
  have hset1 : IsDiophantineSet ({a, b, c, d} : Finset ℕ) (1 : ℕ) := hS.isDiophantineSet
  obtain ⟨r, hr⟩ := hset1.exists_nat_sq_natCast_of_ne (by simp) (by simp) hab
  obtain ⟨s, hs⟩ := hset1.exists_nat_sq_natCast_of_ne (by simp) (by simp) hac
  obtain ⟨u, hu⟩ := hset1.exists_nat_sq_natCast_of_ne (by simp) (by simp) had
  obtain ⟨t, ht⟩ := hset1.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbc
  obtain ⟨v, hv⟩ := hset1.exists_nat_sq_natCast_of_ne (by simp) (by simp) hbd
  obtain ⟨w, hw⟩ := hset1.exists_nat_sq_natCast_of_ne (by simp) (by simp) hcd
  obtain ⟨_, _, hnotMem, hquint⟩ :=
    eulerFifthElem_notMem_and_isRatDiophantineTuple_five hS hr hs hu ht hv hw
  have himg : ({a, b, c, d} : Finset ℕ).image (Nat.cast : ℕ → ℚ) =
      ({(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ)} : Finset ℚ) := by simp
  rw [himg]; exact ⟨_, hnotMem, (insert_quadruple_eq _ _ _ _ _).symm ▸ hquint⟩

/-- Fermat--Euler's classical rational Diophantine quintuple
$\{1, 3, 8, 120, 777480 / 2879^2\}$. -/
theorem isRatDiophantineTuple_fermat_euler :
    IsRatDiophantineTuple ({1, 3, 8, 120, 777480 / 2879 ^ 2} : Finset ℚ) 1 5 := by
  have h := (eulerFifthElem_notMem_and_isRatDiophantineTuple_five
    isDiophantineTuple_fermat (r := 2) (s := 3) (u := 11) (t := 5) (v := 19) (w := 31)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2
  simpa [Rat.eulerFifthElem_fermat] using h

/-- Diophantus's classical rational Diophantine quadruple $\{1/16, 33/16, 17/4, 105/16\}$. -/
theorem isRatDiophantineTuple_diophantus :
    IsRatDiophantineTuple ({1 / 16, 33 / 16, 17 / 4, 105 / 16} : Finset ℚ) 1 4 := by
  rw [isRatDiophantineTuple_quadruple_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨17 / 16, by norm_num⟩, ⟨9 / 8, by norm_num⟩, ⟨19 / 16, by norm_num⟩,
    ⟨25 / 8, by norm_num⟩, ⟨61 / 16, by norm_num⟩, ⟨43 / 8, by norm_num⟩⟩

/-- Euler's classical rational Diophantine quintuple
$\{1/16, 33/16, 17/4, 105/16, 549120 / 101^2\}$ extending Diophantus's rational quadruple. -/
theorem isRatDiophantineTuple_diophantus_euler :
    IsRatDiophantineTuple ({1 / 16, 33 / 16, 17 / 4, 105 / 16, 549120 / 101 ^ 2} : Finset ℚ)
      1 5 := by
  have hins := isRatDiophantineTuple_insert_eulerFifthElem isRatDiophantineTuple_diophantus
    (r := 17 / 16) (s := 9 / 8) (t := 25 / 8) (u := 19 / 16) (v := 61 / 16) (w := 43 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [Rat.eulerFifthElem_diophantus]; norm_num)
  rw [Rat.eulerFifthElem_diophantus, insert_quadruple_eq] at hins
  exact hins

end PaperLib.Finset
