module

public import PaperLib.Geometry.Affine.OrderedAffine.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Independence and Minimality of Directed-Line Axioms

Sharp finite models establishing the mutual logical independence of von Plato's constructive
directed-line axioms I.5, I.6, I.7, and I.8 on carriers of cardinalities `1`, `3`, and `4`,
together with finite-cardinality minimality theorems proving that each carrier size is optimal,
proved under standard Lean axioms.

## Main definitions

- Finite axiom-independence models: `unitTrueUndir`, `unitFalseUndir`, `fin3SepI7Rev`,
  `fin4SepI6Undir`, `fin4SepI6Rev`.

## Main results

- Axiom separation theorems: `unitTrueUndir_separates_axiomI5` (`|L| = 1`, refuting I.5),
  `unitFalseUndir_separates_axiomI8` (`|L| = 1`, refuting I.8), `fin3SepI7_separates_axiomI7`
  (`|L| = 3`, refuting I.7), `fin4SepI6_separates_axiomI6` (`|L| = 4`, refuting I.6).
- Cardinality minimality theorems: `not_axiomI5_of_subsingleton_of_axiomI8` (`|L| ≥ 2` required
  for `I.5 ∧ I.8`), `isVonPlatoDirected_of_card_le_two` (`|L| ≥ 3` required to separate I.7 from
  `{I.5, I.6, I.8}`), `axiomI6_of_card_le_three` (`|L| ≥ 4` required to separate I.6 from
  `{I.5, I.7, I.8}`).

## References

- Jan von Plato, *A constructive theory of ordered affine geometry*, Indag. Math. (N.S.) 9(4),
  549–562, 1998, DOI `10.1016/S0019-3577(98)80034-7`.
- Jan von Plato, *The axioms of constructive geometry*, Ann. Pure Appl. Logic 76(2), 169–200,
  1995, DOI `10.1016/0168-0072(95)00005-2`.
* Dafa Li, *Simplifying the axiomatization for the order affine geometry*, arXiv:2205.05162
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.OrderedAffineGeometry

/-! ### Sharp finite axiom-independence models -/

section FiniteIndependenceModels

/-- One-element all-pairs unequal-direction relation `(· = ·)` on `Unit`, separating axiom I.5
from `{I.6, I.7, I.8}`. -/
def unitTrueUndir (x y : Unit) : Prop :=
  x = y

/-- Definitional unfolding of `unitTrueUndir`. -/
theorem unitTrueUndir_def (x y : Unit) : unitTrueUndir x y = (x = y) :=
  (rfl)

@[simp, grind =]
theorem unitTrueUndir_iff {x y : Unit} : unitTrueUndir x y ↔ x = y :=
  Iff.rfl

/-- Decidability of `unitTrueUndir`. -/
instance instDecidableRelUnitTrueUndir : DecidableRel unitTrueUndir :=
  fun x y ↦ inferInstanceAs (Decidable (x = y))

/-- The `1`-element model `unitTrueUndir` with `rev := id` refutes axiom I.5 while satisfying
axioms I.6, I.7, and I.8. -/
theorem unitTrueUndir_separates_axiomI5 :
    ¬ AxiomI5 unitTrueUndir ∧
      AxiomI6 unitTrueUndir ∧
      AxiomI7 unitTrueUndir id ∧
      AxiomI8 unitTrueUndir id := by
  rw [axiomI5_iff, axiomI6_iff, axiomI7_iff, axiomI8_iff]
  decide

/-- One-element empty unequal-direction relation `(· ≠ ·)` on `Unit`, separating axiom I.8 from
`{I.5, I.6, I.7}`. -/
def unitFalseUndir (x y : Unit) : Prop :=
  x ≠ y

/-- Definitional unfolding of `unitFalseUndir`. -/
theorem unitFalseUndir_def (x y : Unit) : unitFalseUndir x y = (x ≠ y) :=
  (rfl)

@[simp, grind =]
theorem unitFalseUndir_iff {x y : Unit} : unitFalseUndir x y ↔ x ≠ y :=
  Iff.rfl

/-- Decidability of `unitFalseUndir`. -/
instance instDecidableRelUnitFalseUndir : DecidableRel unitFalseUndir :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y))

/-- The `1`-element model `unitFalseUndir` with `rev := id` refutes axiom I.8 while satisfying
axioms I.5, I.6, and I.7. -/
theorem unitFalseUndir_separates_axiomI8 :
    AxiomI5 unitFalseUndir ∧
      AxiomI6 unitFalseUndir ∧
      AxiomI7 unitFalseUndir id ∧
      ¬ AxiomI8 unitFalseUndir id := by
  rw [axiomI5_iff, axiomI6_iff, axiomI7_iff, axiomI8_iff]
  decide

/-- Line reversal `![1, 0, 0]` on `Fin 3` for the `fin3SepI7` independence model. -/
def fin3SepI7Rev : Fin 3 → Fin 3 :=
  ![1, 0, 0]

/-- Definitional unfolding of `fin3SepI7Rev`. -/
theorem fin3SepI7Rev_def : fin3SepI7Rev = ![1, 0, 0] :=
  (rfl)

@[simp, grind =]
theorem fin3SepI7Rev_apply (x : Fin 3) : fin3SepI7Rev x = ![1, 0, 0] x :=
  (rfl)

/-- The `3`-element model `((· ≠ ·), fin3SepI7Rev)` satisfies axioms I.5, I.6, and I.8 while
refuting axiom I.7. -/
theorem fin3SepI7_separates_axiomI7 :
    AxiomI5 (L := Fin 3) (· ≠ ·) ∧
      AxiomI6 (L := Fin 3) (· ≠ ·) ∧
      ¬ AxiomI7 (L := Fin 3) (· ≠ ·) fin3SepI7Rev ∧
      AxiomI8 (L := Fin 3) (· ≠ ·) fin3SepI7Rev := by
  rw [axiomI5_iff, axiomI6_iff, axiomI7_iff, axiomI8_iff]
  decide

/-- Four-element unequal-direction relation separating axiom I.6 from `{I.5, I.7, I.8}`. -/
def fin4SepI6Undir (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨
  (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
  (x = 2 ∧ (y = 3 ∨ y = 0)) ∨
  (x = 3 ∧ (y = 2 ∨ y = 0))

/-- Definitional unfolding of `fin4SepI6Undir`. -/
theorem fin4SepI6Undir_def (x y : Fin 4) :
    fin4SepI6Undir x y =
      ((x = 0 ∧ (y = 1 ∨ y = 2)) ∨
       (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
       (x = 2 ∧ (y = 3 ∨ y = 0)) ∨
       (x = 3 ∧ (y = 2 ∨ y = 0))) :=
  (rfl)

@[simp, grind =]
theorem fin4SepI6Undir_iff {x y : Fin 4} :
    fin4SepI6Undir x y ↔
      (x = 0 ∧ (y = 1 ∨ y = 2)) ∨
      (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
      (x = 2 ∧ (y = 3 ∨ y = 0)) ∨
      (x = 3 ∧ (y = 2 ∨ y = 0)) :=
  Iff.rfl

/-- Decidability of `fin4SepI6Undir`. -/
instance instDecidableRelFin4SepI6Undir : DecidableRel fin4SepI6Undir := fun x y ↦
  inferInstanceAs (Decidable
    ((x = 0 ∧ (y = 1 ∨ y = 2)) ∨
     (x = 1 ∧ (y = 0 ∨ y = 2)) ∨
     (x = 2 ∧ (y = 3 ∨ y = 0)) ∨
     (x = 3 ∧ (y = 2 ∨ y = 0))))

/-- Line reversal `![1, 0, 3, 2]` on `Fin 4` for the `fin4SepI6` independence model. -/
def fin4SepI6Rev : Fin 4 → Fin 4 :=
  ![1, 0, 3, 2]

/-- Definitional unfolding of `fin4SepI6Rev`. -/
theorem fin4SepI6Rev_def : fin4SepI6Rev = ![1, 0, 3, 2] :=
  (rfl)

@[simp, grind =]
theorem fin4SepI6Rev_apply (x : Fin 4) : fin4SepI6Rev x = ![1, 0, 3, 2] x :=
  (rfl)

/-- The `4`-element model `(fin4SepI6Undir, fin4SepI6Rev)` satisfies axioms I.5, I.7, and I.8
while refuting axiom I.6. -/
theorem fin4SepI6_separates_axiomI6 :
    AxiomI5 fin4SepI6Undir ∧
      ¬ AxiomI6 fin4SepI6Undir ∧
      AxiomI7 fin4SepI6Undir fin4SepI6Rev ∧
      AxiomI8 fin4SepI6Undir fin4SepI6Rev := by
  rw [axiomI5_iff, axiomI6_iff, axiomI7_iff, axiomI8_iff]
  decide

/-! ### Minimal carrier cardinalities -/

/-- On any inhabited subsingleton carrier (`|L| = 1`), axioms I.5 and I.8 are incompatible. -/
theorem not_axiomI5_of_subsingleton_of_axiomI8 {L : Type*} [Nonempty L] [Subsingleton L]
    {Undir : L → L → Prop} {rev : L → L} (hI8 : AxiomI8 Undir rev) :
    ¬ AxiomI5 Undir := by
  intro hI5
  obtain ⟨x⟩ := ‹Nonempty L›
  have h := undir_rev_self_of_axiomI5_axiomI8 hI5 hI8 x
  rw [Subsingleton.elim (rev x) x] at h
  exact axiomI5_iff.mp hI5 x h

private lemma undir_iff_ne_of_card_le_two {L : Type*} [Fintype L]
    (hcard : Fintype.card L ≤ 2) {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI8 : AxiomI8 Undir rev) (x y : L) :
    Undir x y ↔ x ≠ y := by
  classical
  constructor
  · intro hxy heq
    subst heq
    exact axiomI5_iff.mp hI5 x hxy
  · intro hne
    have hrx_ne : rev x ≠ x := rev_ne_self_of_axiomI5_axiomI8 hI5 hI8 x
    have hy_eq : y = rev x := by
      by_contra hy_ne
      have hcard3 : ({x, y, rev x} : Finset L).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hy_ne]
        simp [hne, hrx_ne.symm]
      have hle : ({x, y, rev x} : Finset L).card ≤ Fintype.card L :=
        Finset.card_le_univ _
      omega
    rw [hy_eq]
    exact undir_rev_self_of_axiomI5_axiomI8 hI5 hI8 x

/-- Any finite directed-line structure of cardinality at most `2` satisfying axioms I.5 and I.8
automatically satisfies all von Plato directed-line axioms I.5–I.8. -/
theorem isVonPlatoDirected_of_card_le_two {L : Type*} [Fintype L]
    (hcard : Fintype.card L ≤ 2) {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI8 : AxiomI8 Undir rev) :
    IsVonPlatoDirected Undir rev := by
  classical
  have hundir := fun x y ↦ undir_iff_ne_of_card_le_two hcard hI5 hI8 x y
  rw [isVonPlatoDirected_iff]
  refine ⟨hI5, ?_, ?_, hI8⟩
  · rw [axiomI6_iff]
    intro x y hxy z
    rw [hundir] at hxy ⊢
    rw [hundir]
    by_cases hxz : x = z
    · exact Or.inr (fun hyz ↦ hxy (hxz.trans hyz.symm))
    · exact Or.inl hxz
  · rw [axiomI7_iff_con]
    intro x y z hcon
    exfalso
    rcases con_iff.mp hcon with ⟨hxy, hxry⟩
    rw [hundir] at hxy hxry
    have hry_ne : rev y ≠ y := rev_ne_self_of_axiomI5_axiomI8 hI5 hI8 y
    have hcard3 : ({x, y, rev y} : Finset L).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hry_ne.symm]
      simp [hxy, hxry]
    have hle : ({x, y, rev y} : Finset L).card ≤ Fintype.card L :=
      Finset.card_le_univ _
    omega

/-- Any finite directed-line structure of cardinality at most `3` satisfying axioms I.5, I.7, and
I.8 automatically satisfies axiom I.6 (showing `4` is minimal to separate I.6). -/
theorem axiomI6_of_card_le_three {L : Type*} [Fintype L]
    (hcard : Fintype.card L ≤ 3) {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI7 : AxiomI7 Undir rev) (hI8 : AxiomI8 Undir rev) :
    AxiomI6 Undir := by
  classical
  have hI5' := axiomI5_iff.mp hI5
  rw [axiomI6_iff]
  intro l m hlm n
  by_contra hnot
  rcases not_or.mp hnot with ⟨hln, hmn⟩
  have hlm_ne : l ≠ m := fun h ↦ hI5' m (h ▸ hlm)
  have hmn_ne : m ≠ n := fun h ↦ hln (h ▸ hlm)
  have hlrn : Undir l (rev n) := (axiomI8_iff.mp hI8 l n).resolve_left hln
  have hmrn : Undir m (rev n) := (axiomI8_iff.mp hI8 m n).resolve_left hmn
  have hnrn : Undir n (rev n) := undir_rev_self_of_axiomI5_axiomI8 hI5 hI8 n
  have hlrn_ne : l ≠ rev n := fun h ↦ hI5' l (h ▸ hlrn)
  have hmrn_ne : m ≠ rev n := fun h ↦ hI5' m (h ▸ hmrn)
  have hnrn_ne : n ≠ rev n := (rev_ne_self_of_axiomI5_axiomI8 hI5 hI8 n).symm
  by_cases hln_eq : l = n
  · subst hln_eq
    have hlrl : Undir l (rev l) := hnrn
    have hmrm : Undir m (rev m) := undir_rev_self_of_axiomI5_axiomI8 hI5 hI8 m
    have hlrl_ne : l ≠ rev l := hnrn_ne
    have hmrl_ne : m ≠ rev l := hmrn_ne
    have hmrm_ne : m ≠ rev m := (rev_ne_self_of_axiomI5_axiomI8 hI5 hI8 m).symm
    have hlrm_ne : l ≠ rev m := fun h ↦ hmn (h ▸ hmrm)
    have hrev_eq : rev l = rev m := by
      by_contra hrev_ne
      have hcard4 : ({l, m, rev l, rev m} : Finset L).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair hrev_ne]
        · simp [hmrl_ne, hmrm_ne]
        · simp [hlm_ne, hlrl_ne, hlrm_ne]
      have hle : ({l, m, rev l, rev m} : Finset L).card ≤ Fintype.card L :=
        Finset.card_le_univ _
      omega
    have hcon_lm : Con Undir rev l m := con_iff.mpr ⟨hlm, hrev_eq ▸ hlrl⟩
    have hcon_ml : Con Undir rev m l := con_symm_of_axiomI5_axiomI7 hI5 hI7 hcon_lm
    exact hmn (con_iff.mp hcon_ml).1
  · have hcard4 : ({l, m, n, rev n} : Finset L).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hnrn_ne]
      · simp [hmn_ne, hmrn_ne]
      · simp [hlm_ne, hln_eq, hlrn_ne]
    have hle : ({l, m, n, rev n} : Finset L).card ≤ Fintype.card L :=
      Finset.card_le_univ _
    omega

end FiniteIndependenceModels

end PaperLib.OrderedAffineGeometry
