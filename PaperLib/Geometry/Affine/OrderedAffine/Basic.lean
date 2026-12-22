module

public import Mathlib.Logic.Equiv.Defs

/-!
# Directed Lines in Constructive Ordered Affine Geometry

Foundational axiomatics and relational calculus for directed lines in von Plato's constructive
ordered affine geometry (Jan von Plato, "A constructive theory of ordered affine geometry,"
*Indag. Mathem.*, N.S. 9(4), 549–562, 1998), parameterized over a carrier `L` of directed lines
equipped with the primitive binary relation `Undir : L → L → Prop` of unequal direction and the
line-reversal operation `rev : L → L`, proved under standard Lean axioms.

## Main definitions

- Derived relations: `Con`, `Inopp`, `Dir`, `Opp`.
- Directed-line axioms: `AxiomI5`, `AxiomI6`, `AxiomI7`, `AxiomI8`, and `IsVonPlatoDirected`.
- Equivalence pullback: `comapUndir`, `comapRev`.
- Canonical oriented-slope model: `orientedSlopeRev`.

## Main results

- Relational reformulations: `axiomI7_iff_con`, `axiomI8_iff_inopp`,
  `axiomI8_iff_not_dir_and_opp`.
- Directed-line calculus: `undir_symm_of_axiomI5_axiomI6`, `dir_refl_of_axiomI5`,
  `dir_symm_of_axiomI5_axiomI6`, `dir_trans_of_axiomI5_axiomI6`,
  `dir_equivalence_of_axiomI5_axiomI6`, `not_con_self_of_axiomI5`,
  `con_symm_of_axiomI5_axiomI7`, `undir_rev_self_of_axiomI5_axiomI8`,
  `rev_ne_self_of_axiomI5_axiomI8`, `dir_rev_of_axiomI5_axiomI6_axiomI7`,
  `dir_rev_rev_self_of_axiomI5_axiomI6_axiomI7`,
  `opp_of_opp_and_dir_of_axiomI5_axiomI6_axiomI7`,
  `opp_symm_of_axiomI5_axiomI6_axiomI7`, `inopp_symm_of_axiomI5_axiomI6_axiomI7`,
  `con_rev_right_iff_of_axiomI5_axiomI6_axiomI7`,
  `con_rev_left_iff_of_axiomI5_axiomI6_axiomI7`.
- Equivalence invariance: `con_comap_iff`, `inopp_comap_iff`, `dir_comap_iff`, `opp_comap_iff`,
  `axiomI5_comap_iff`, `axiomI6_comap_iff`, `axiomI7_comap_iff`, `axiomI8_comap_iff`,
  `isVonPlatoDirected_comap_iff`.
- Model construction and non-vacuity: `orientedSlopeRev_orientedSlopeRev`,
  `con_orientedSlope_iff`, `isVonPlatoDirected_orientedSlope`.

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

/-! ### Derived relations and axioms on directed lines -/

section DirectedLines

variable {L : Type*}

/-- Two directed lines `l` and `m` are *convergent* under unequal-direction relation `Undir` and
line reversal `rev` when `l` is unequally directed with both `m` and `rev m`. -/
def Con (Undir : L → L → Prop) (rev : L → L) (l m : L) : Prop :=
  Undir l m ∧ Undir l (rev m)

/-- Definitional unfolding of `Con`. -/
theorem con_def (Undir : L → L → Prop) (rev : L → L) (l m : L) :
    Con Undir rev l m = (Undir l m ∧ Undir l (rev m)) := (rfl)

@[simp, grind =]
theorem con_iff {Undir : L → L → Prop} {rev : L → L} {l m : L} :
    Con Undir rev l m ↔ Undir l m ∧ Undir l (rev m) := Iff.rfl

/-- Two directed lines `l` and `m` are *inopposite* when `l` and `rev m` are unequally
directed. -/
def Inopp (Undir : L → L → Prop) (rev : L → L) (l m : L) : Prop :=
  Undir l (rev m)

/-- Definitional unfolding of `Inopp`. -/
theorem inopp_def (Undir : L → L → Prop) (rev : L → L) (l m : L) :
    Inopp Undir rev l m = Undir l (rev m) := (rfl)

@[simp, grind =]
theorem inopp_iff {Undir : L → L → Prop} {rev : L → L} {l m : L} :
    Inopp Undir rev l m ↔ Undir l (rev m) := Iff.rfl

/-- Two directed lines `l` and `m` are *equally directed* when they are not unequally directed. -/
def Dir (Undir : L → L → Prop) (l m : L) : Prop :=
  ¬ Undir l m

/-- Definitional unfolding of `Dir`. -/
theorem dir_def (Undir : L → L → Prop) (l m : L) : Dir Undir l m = ¬ Undir l m := (rfl)

@[simp, grind =]
theorem dir_iff {Undir : L → L → Prop} {l m : L} : Dir Undir l m ↔ ¬ Undir l m := Iff.rfl

/-- Two directed lines `l` and `m` are *oppositely directed* when `l` and `rev m` are not
unequally directed. -/
def Opp (Undir : L → L → Prop) (rev : L → L) (l m : L) : Prop :=
  ¬ Undir l (rev m)

/-- Definitional unfolding of `Opp`. -/
theorem opp_def (Undir : L → L → Prop) (rev : L → L) (l m : L) :
    Opp Undir rev l m = ¬ Undir l (rev m) := (rfl)

@[simp, grind =]
theorem opp_iff {Undir : L → L → Prop} {rev : L → L} {l m : L} :
    Opp Undir rev l m ↔ ¬ Undir l (rev m) := Iff.rfl

/-- von Plato's axiom I.5 (irreflexivity of unequal direction): no directed line is unequally
directed with itself. -/
def AxiomI5 (Undir : L → L → Prop) : Prop :=
  ∀ x, ¬ Undir x x

/-- Definitional unfolding of `AxiomI5`. -/
theorem axiomI5_def (Undir : L → L → Prop) : AxiomI5 Undir = ∀ x, ¬ Undir x x := (rfl)

/-- Equivalence characterization of `AxiomI5`. -/
@[grind =]
theorem axiomI5_iff {Undir : L → L → Prop} : AxiomI5 Undir ↔ ∀ x, ¬ Undir x x := Iff.rfl

/-- von Plato's axiom I.6 (cotransitivity of unequal direction): if `x` and `y` are unequally
directed, then every line `z` is unequally directed with `x` or with `y`. -/
def AxiomI6 (Undir : L → L → Prop) : Prop :=
  ∀ x y, Undir x y → ∀ z, Undir x z ∨ Undir y z

/-- Definitional unfolding of `AxiomI6`. -/
theorem axiomI6_def (Undir : L → L → Prop) :
    AxiomI6 Undir = ∀ x y, Undir x y → ∀ z, Undir x z ∨ Undir y z := (rfl)

/-- Equivalence characterization of `AxiomI6`. -/
@[grind =]
theorem axiomI6_iff {Undir : L → L → Prop} :
    AxiomI6 Undir ↔ ∀ x y, Undir x y → ∀ z, Undir x z ∨ Undir y z := Iff.rfl

/-- von Plato's axiom I.7 (cotransitivity of line convergence): if `x` and `y` converge, then
every line `z` converges with `x` or with `y`. -/
def AxiomI7 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ x y z, (Undir x y ∧ Undir x (rev y)) →
    (Undir x z ∧ Undir x (rev z)) ∨ (Undir y z ∧ Undir y (rev z))

/-- Definitional unfolding of `AxiomI7`. -/
theorem axiomI7_def (Undir : L → L → Prop) (rev : L → L) :
    AxiomI7 Undir rev =
      ∀ x y z, (Undir x y ∧ Undir x (rev y)) →
        (Undir x z ∧ Undir x (rev z)) ∨ (Undir y z ∧ Undir y (rev z)) := (rfl)

/-- Equivalence characterization of `AxiomI7`. -/
@[grind =]
theorem axiomI7_iff {Undir : L → L → Prop} {rev : L → L} :
    AxiomI7 Undir rev ↔
      ∀ x y z, (Undir x y ∧ Undir x (rev y)) →
        (Undir x z ∧ Undir x (rev z)) ∨ (Undir y z ∧ Undir y (rev z)) := Iff.rfl

/-- von Plato's axiom I.8 (direction separation of reversal): for any lines `x` and `y`, either
`x` and `y` are unequally directed or `x` and `rev y` are unequally directed. -/
def AxiomI8 (Undir : L → L → Prop) (rev : L → L) : Prop :=
  ∀ x y, Undir x y ∨ Undir x (rev y)

/-- Definitional unfolding of `AxiomI8`. -/
theorem axiomI8_def (Undir : L → L → Prop) (rev : L → L) :
    AxiomI8 Undir rev = ∀ x y, Undir x y ∨ Undir x (rev y) := (rfl)

/-- Equivalence characterization of `AxiomI8`. -/
@[grind =]
theorem axiomI8_iff {Undir : L → L → Prop} {rev : L → L} :
    AxiomI8 Undir rev ↔ ∀ x y, Undir x y ∨ Undir x (rev y) := Iff.rfl

/-- A pair `(Undir, rev)` forms a *von Plato directed-line system* when it satisfies axioms I.5,
I.6, I.7, and I.8. -/
def IsVonPlatoDirected (Undir : L → L → Prop) (rev : L → L) : Prop :=
  AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev

/-- Definitional unfolding of `IsVonPlatoDirected`. -/
theorem isVonPlatoDirected_def (Undir : L → L → Prop) (rev : L → L) :
    IsVonPlatoDirected Undir rev =
      (AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev) := (rfl)

/-- Equivalence characterization of `IsVonPlatoDirected`. -/
@[grind =]
theorem isVonPlatoDirected_iff {Undir : L → L → Prop} {rev : L → L} :
    IsVonPlatoDirected Undir rev ↔
      AxiomI5 Undir ∧ AxiomI6 Undir ∧ AxiomI7 Undir rev ∧ AxiomI8 Undir rev := Iff.rfl

/-- Projection to `AxiomI5` from `IsVonPlatoDirected`. -/
theorem IsVonPlatoDirected.axiomI5 {Undir : L → L → Prop} {rev : L → L}
    (h : IsVonPlatoDirected Undir rev) : AxiomI5 Undir := h.1

/-- Projection to `AxiomI6` from `IsVonPlatoDirected`. -/
theorem IsVonPlatoDirected.axiomI6 {Undir : L → L → Prop} {rev : L → L}
    (h : IsVonPlatoDirected Undir rev) : AxiomI6 Undir := h.2.1

/-- Projection to `AxiomI7` from `IsVonPlatoDirected`. -/
theorem IsVonPlatoDirected.axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (h : IsVonPlatoDirected Undir rev) : AxiomI7 Undir rev := h.2.2.1

/-- Projection to `AxiomI8` from `IsVonPlatoDirected`. -/
theorem IsVonPlatoDirected.axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (h : IsVonPlatoDirected Undir rev) : AxiomI8 Undir rev := h.2.2.2

/-! ### Relational reformulations and calculus of directed lines -/

/-- Axiom I.7 is equivalent to cotransitivity of the convergence relation `Con`. -/
theorem axiomI7_iff_con {Undir : L → L → Prop} {rev : L → L} :
    AxiomI7 Undir rev ↔
      ∀ x y z, Con Undir rev x y → Con Undir rev x z ∨ Con Undir rev y z :=
  Iff.rfl

/-- Axiom I.8 is equivalent to `Undir x y ∨ Inopp Undir rev x y` for all lines `x` and `y`. -/
theorem axiomI8_iff_inopp {Undir : L → L → Prop} {rev : L → L} :
    AxiomI8 Undir rev ↔ ∀ x y, Undir x y ∨ Inopp Undir rev x y :=
  Iff.rfl

/-- Classically, axiom I.8 is equivalent to the impossibility of two lines being simultaneously
equally directed and oppositely directed. -/
theorem axiomI8_iff_not_dir_and_opp {Undir : L → L → Prop} {rev : L → L} :
    AxiomI8 Undir rev ↔ ∀ x y, ¬ (Dir Undir x y ∧ Opp Undir rev x y) := by
  classical
  constructor
  · rintro hI8 x y ⟨hDir, hOpp⟩
    exact (hI8 x y).elim hDir hOpp
  · intro h x y
    by_cases hxy : Undir x y
    · exact Or.inl hxy
    · by_cases hxry : Undir x (rev y)
      · exact Or.inr hxry
      · exact False.elim (h x y ⟨hxy, hxry⟩)

/-- Under axioms I.5 and I.6, unequal direction `Undir` is symmetric. -/
theorem undir_symm_of_axiomI5_axiomI6 {Undir : L → L → Prop}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) {x y : L} (hxy : Undir x y) :
    Undir y x :=
  (hI6 x y hxy x).resolve_left (hI5 x)

/-- Under axiom I.5, equal direction `Dir` is reflexive. -/
theorem dir_refl_of_axiomI5 {Undir : L → L → Prop} (hI5 : AxiomI5 Undir) (x : L) :
    Dir Undir x x :=
  hI5 x

/-- Under axioms I.5 and I.6, equal direction `Dir` is symmetric. -/
theorem dir_symm_of_axiomI5_axiomI6 {Undir : L → L → Prop}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) {x y : L} (hxy : Dir Undir x y) :
    Dir Undir y x :=
  fun hyx ↦ hxy (undir_symm_of_axiomI5_axiomI6 hI5 hI6 hyx)

/-- Under axioms I.5 and I.6, equal direction `Dir` is transitive. -/
theorem dir_trans_of_axiomI5_axiomI6 {Undir : L → L → Prop}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) {x y z : L}
    (hxy : Dir Undir x y) (hyz : Dir Undir y z) :
    Dir Undir x z :=
  fun hxz ↦ (hI6 x z hxz y).elim hxy
    (fun hzy ↦ hyz (undir_symm_of_axiomI5_axiomI6 hI5 hI6 hzy))

/-- Under axioms I.5 and I.6, equal direction `Dir` is an equivalence relation on `L`. -/
theorem dir_equivalence_of_axiomI5_axiomI6 {Undir : L → L → Prop}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) :
    Equivalence (Dir Undir) :=
  ⟨dir_refl_of_axiomI5 hI5,
   fun hxy ↦ dir_symm_of_axiomI5_axiomI6 hI5 hI6 hxy,
   fun hxy hyz ↦ dir_trans_of_axiomI5_axiomI6 hI5 hI6 hxy hyz⟩

/-- Under axiom I.5, line convergence `Con` is irreflexive. -/
theorem not_con_self_of_axiomI5 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (x : L) :
    ¬ Con Undir rev x x :=
  fun hxx ↦ hI5 x hxx.1

/-- Under axioms I.5 and I.7, line convergence `Con` is symmetric. -/
theorem con_symm_of_axiomI5_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI7 : AxiomI7 Undir rev) {x y : L} (hxy : Con Undir rev x y) :
    Con Undir rev y x :=
  (hI7 x y x hxy).resolve_left (not_con_self_of_axiomI5 hI5 x)

/-- Under axioms I.5 and I.8, every line `x` is unequally directed with its reverse `rev x`. -/
theorem undir_rev_self_of_axiomI5_axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI8 : AxiomI8 Undir rev) (x : L) :
    Undir x (rev x) :=
  (hI8 x x).resolve_left (hI5 x)

/-- Under axioms I.5 and I.8, no directed line equals its own reverse. -/
theorem rev_ne_self_of_axiomI5_axiomI8 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI8 : AxiomI8 Undir rev) (x : L) :
    rev x ≠ x := by
  intro h
  have hux : Undir x (rev x) := undir_rev_self_of_axiomI5_axiomI8 hI5 hI8 x
  rw [h] at hux
  exact hI5 x hux

/-- Under axioms I.5, I.6, and I.7, line reversal preserves equal direction `Dir`. -/
theorem dir_rev_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev)
    {x y : L} (hxy : Dir Undir x y) :
    Dir Undir (rev x) (rev y) := by
  intro hr
  have hr_symm : Undir (rev y) (rev x) := undir_symm_of_axiomI5_axiomI6 hI5 hI6 hr
  have h_dir_ry_x : Dir Undir (rev y) x := fun h_ry_x ↦
    (hI7 (rev y) x y ⟨h_ry_x, hr_symm⟩).elim
      (fun h ↦ hI5 (rev y) h.2)
      (fun h ↦ hxy h.1)
  have hyx : Dir Undir y x := dir_symm_of_axiomI5_axiomI6 hI5 hI6 hxy
  have h_dir_rx_y : Dir Undir (rev x) y := fun h_rx_y ↦
    (hI7 (rev x) y x ⟨h_rx_y, hr⟩).elim
      (fun h ↦ hI5 (rev x) h.2)
      (fun h ↦ hyx h.1)
  have h_dir_x_ry : Dir Undir x (rev y) := dir_symm_of_axiomI5_axiomI6 hI5 hI6 h_dir_ry_x
  exact dir_trans_of_axiomI5_axiomI6 hI5 hI6 h_dir_rx_y
    (dir_trans_of_axiomI5_axiomI6 hI5 hI6 hyx h_dir_x_ry) hr

/-- Under axioms I.5, I.6, and I.7, every line `x` is equally directed with its double reversal
`rev (rev x)`. -/
theorem dir_rev_rev_self_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev) (x : L) :
    Dir Undir x (rev (rev x)) := by
  intro h_x_rrx
  have hnxrx : ¬ Undir x (rev x) := fun hxrx ↦
    (hI7 x (rev x) x ⟨hxrx, h_x_rrx⟩).elim
      (fun h ↦ hI5 x h.1)
      (fun h ↦ hI5 (rev x) h.2)
  have hrrx_rx : Undir (rev (rev x)) (rev x) :=
    (hI6 x (rev (rev x)) h_x_rrx (rev x)).resolve_left hnxrx
  have hrrx_x : Undir (rev (rev x)) x := undir_symm_of_axiomI5_axiomI6 hI5 hI6 h_x_rrx
  exact (hI7 (rev (rev x)) x (rev x) ⟨hrrx_x, hrrx_rx⟩).elim
    (fun h ↦ hI5 (rev (rev x)) h.2)
    (fun h ↦ hnxrx h.1)

/-- Under axioms I.5, I.6, and I.7, if `x` and `y` are oppositely directed and `x` and `z` are
equally directed, then `y` and `z` are oppositely directed. -/
theorem opp_of_opp_and_dir_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev)
    {x y z : L} (hxy : Opp Undir rev x y) (hxz : Dir Undir x z) :
    Opp Undir rev y z := by
  have h_z_ry : Dir Undir z (rev y) :=
    dir_trans_of_axiomI5_axiomI6 hI5 hI6
      (dir_symm_of_axiomI5_axiomI6 hI5 hI6 hxz) hxy
  have h_rz_rry : Dir Undir (rev z) (rev (rev y)) :=
    dir_rev_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7 h_z_ry
  have h_y_rry : Dir Undir y (rev (rev y)) :=
    dir_rev_rev_self_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7 y
  exact dir_trans_of_axiomI5_axiomI6 hI5 hI6 h_y_rry
    (dir_symm_of_axiomI5_axiomI6 hI5 hI6 h_rz_rry)

/-- Under axioms I.5, I.6, and I.7, opposite direction `Opp` is symmetric. -/
theorem opp_symm_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev)
    {x y : L} (hxy : Opp Undir rev x y) :
    Opp Undir rev y x :=
  opp_of_opp_and_dir_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7 hxy (dir_refl_of_axiomI5 hI5 x)

/-- Classically, under axioms I.5, I.6, and I.7, inopposite direction `Inopp` is symmetric. -/
theorem inopp_symm_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev)
    {x y : L} (hxy : Inopp Undir rev x y) :
    Inopp Undir rev y x := by
  classical
  by_contra hyx
  exact opp_symm_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7 hyx hxy

/-- Under axioms I.5, I.6, and I.7, reversing the second line preserves convergence `Con`. -/
theorem con_rev_right_iff_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev) {x y : L} :
    Con Undir rev x (rev y) ↔ Con Undir rev x y := by
  have hy : Dir Undir y (rev (rev y)) :=
    dir_rev_rev_self_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7 y
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hI6 x (rev (rev y)) h2 y).resolve_right
      (dir_symm_of_axiomI5_axiomI6 hI5 hI6 hy), h1⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, (hI6 x y h1 (rev (rev y))).resolve_right hy⟩⟩

/-- Under axioms I.5, I.6, and I.7, reversing the first line preserves convergence `Con`. -/
theorem con_rev_left_iff_of_axiomI5_axiomI6_axiomI7 {Undir : L → L → Prop} {rev : L → L}
    (hI5 : AxiomI5 Undir) (hI6 : AxiomI6 Undir) (hI7 : AxiomI7 Undir rev) {x y : L} :
    Con Undir rev (rev x) y ↔ Con Undir rev x y :=
  ⟨fun h ↦ con_symm_of_axiomI5_axiomI7 hI5 hI7
      ((con_rev_right_iff_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7).mp
        (con_symm_of_axiomI5_axiomI7 hI5 hI7 h)),
   fun h ↦ con_symm_of_axiomI5_axiomI7 hI5 hI7
      ((con_rev_right_iff_of_axiomI5_axiomI6_axiomI7 hI5 hI6 hI7).mpr
        (con_symm_of_axiomI5_axiomI7 hI5 hI7 h))⟩

end DirectedLines

/-! ### Pullback along equivalences -/

section Pullback

variable {L L₁ L₂ L₃ : Type*}

/-- Pullback of an unequal-direction relation `Undir` on `L₂` along an equivalence
`e : L₁ ≃ L₂`. -/
def comapUndir (e : L₁ ≃ L₂) (Undir : L₂ → L₂ → Prop) : L₁ → L₁ → Prop :=
  fun l m ↦ Undir (e l) (e m)

/-- Definitional unfolding of `comapUndir`. -/
theorem comapUndir_def (e : L₁ ≃ L₂) (Undir : L₂ → L₂ → Prop) :
    comapUndir e Undir = fun l m ↦ Undir (e l) (e m) := (rfl)

@[simp, grind =]
theorem comapUndir_iff {e : L₁ ≃ L₂} {Undir : L₂ → L₂ → Prop} {l m : L₁} :
    comapUndir e Undir l m ↔ Undir (e l) (e m) := Iff.rfl

/-- Pullback (conjugation) of a line-reversal map `rev` on `L₂` along an equivalence
`e : L₁ ≃ L₂`. -/
def comapRev (e : L₁ ≃ L₂) (rev : L₂ → L₂) : L₁ → L₁ :=
  fun l ↦ e.symm (rev (e l))

/-- Definitional unfolding of `comapRev`. -/
theorem comapRev_def (e : L₁ ≃ L₂) (rev : L₂ → L₂) :
    comapRev e rev = fun l ↦ e.symm (rev (e l)) := (rfl)

@[simp, grind =]
theorem comapRev_apply (e : L₁ ≃ L₂) (rev : L₂ → L₂) (l : L₁) :
    comapRev e rev l = e.symm (rev (e l)) := (rfl)

/-- Applying `e` intertwines `comapRev e rev` with `rev`. -/
theorem apply_comapRev (e : L₁ ≃ L₂) (rev : L₂ → L₂) (l : L₁) :
    e (comapRev e rev l) = rev (e l) :=
  e.apply_symm_apply (rev (e l))

@[simp]
theorem comapUndir_refl (Undir : L → L → Prop) : comapUndir (Equiv.refl L) Undir = Undir := (rfl)

@[simp]
theorem comapRev_refl (rev : L → L) : comapRev (Equiv.refl L) rev = rev := (rfl)

@[simp]
theorem comapUndir_trans (e₁₂ : L₁ ≃ L₂) (e₂₃ : L₂ ≃ L₃) (Undir : L₃ → L₃ → Prop) :
    comapUndir (e₁₂.trans e₂₃) Undir = comapUndir e₁₂ (comapUndir e₂₃ Undir) := (rfl)

@[simp]
theorem comapRev_trans (e₁₂ : L₁ ≃ L₂) (e₂₃ : L₂ ≃ L₃) (rev : L₃ → L₃) :
    comapRev (e₁₂.trans e₂₃) rev = comapRev e₁₂ (comapRev e₂₃ rev) := (rfl)

/-- Convergence `Con` is preserved under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem con_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} {l m : L₁} :
    Con (comapUndir e Undir) (comapRev e rev) l m ↔ Con Undir rev (e l) (e m) := by
  simp only [con_iff, comapUndir_iff, comapRev_apply, Equiv.apply_symm_apply]

/-- Inopposite direction `Inopp` is preserved under pullback along an equivalence
`e : L₁ ≃ L₂`. -/
theorem inopp_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} {l m : L₁} :
    Inopp (comapUndir e Undir) (comapRev e rev) l m ↔ Inopp Undir rev (e l) (e m) := by
  simp only [inopp_iff, comapUndir_iff, comapRev_apply, Equiv.apply_symm_apply]

/-- Equal direction `Dir` is preserved under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem dir_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {l m : L₁} :
    Dir (comapUndir e Undir) l m ↔ Dir Undir (e l) (e m) :=
  Iff.rfl

/-- Opposite direction `Opp` is preserved under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem opp_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} {l m : L₁} :
    Opp (comapUndir e Undir) (comapRev e rev) l m ↔ Opp Undir rev (e l) (e m) := by
  simp only [opp_iff, comapUndir_iff, comapRev_apply, Equiv.apply_symm_apply]

/-- Axiom I.5 is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem axiomI5_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} :
    AxiomI5 (comapUndir e Undir) ↔ AxiomI5 Undir :=
  ⟨fun h x ↦ by simpa only [comapUndir_iff, Equiv.apply_symm_apply] using h (e.symm x),
   fun h x ↦ h (e x)⟩

/-- Axiom I.6 is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem axiomI6_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} :
    AxiomI6 (comapUndir e Undir) ↔ AxiomI6 Undir := by
  constructor
  · intro h x y hxy z
    have hxy' : comapUndir e Undir (e.symm x) (e.symm y) := by
      simpa only [comapUndir_iff, Equiv.apply_symm_apply] using hxy
    simpa only [comapUndir_iff, Equiv.apply_symm_apply] using
      h (e.symm x) (e.symm y) hxy' (e.symm z)
  · intro h x y hxy z
    exact h (e x) (e y) hxy (e z)

/-- Axiom I.7 is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem axiomI7_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    AxiomI7 (comapUndir e Undir) (comapRev e rev) ↔ AxiomI7 Undir rev := by
  simp only [axiomI7_iff_con]
  constructor
  · intro h x y z hxy
    have hxy' : Con (comapUndir e Undir) (comapRev e rev) (e.symm x) (e.symm y) := by
      simpa only [con_comap_iff, Equiv.apply_symm_apply] using hxy
    simpa only [con_comap_iff, Equiv.apply_symm_apply] using
      h (e.symm x) (e.symm y) (e.symm z) hxy'
  · intro h x y z hxy
    rw [con_comap_iff, con_comap_iff]
    exact h (e x) (e y) (e z) ((con_comap_iff e).mp hxy)

/-- Axiom I.8 is invariant under pullback along an equivalence `e : L₁ ≃ L₂`. -/
theorem axiomI8_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    AxiomI8 (comapUndir e Undir) (comapRev e rev) ↔ AxiomI8 Undir rev := by
  constructor
  · intro h x y
    simpa only [comapUndir_iff, comapRev_apply, Equiv.apply_symm_apply] using
      h (e.symm x) (e.symm y)
  · intro h x y
    simpa only [comapUndir_iff, comapRev_apply, Equiv.apply_symm_apply] using h (e x) (e y)

/-- Being a von Plato directed-line system is invariant under pullback along an equivalence
`e : L₁ ≃ L₂`. -/
theorem isVonPlatoDirected_comap_iff (e : L₁ ≃ L₂) {Undir : L₂ → L₂ → Prop} {rev : L₂ → L₂} :
    IsVonPlatoDirected (comapUndir e Undir) (comapRev e rev) ↔
      IsVonPlatoDirected Undir rev := by
  rw [isVonPlatoDirected_iff, isVonPlatoDirected_iff, axiomI5_comap_iff, axiomI6_comap_iff,
    axiomI7_comap_iff, axiomI8_comap_iff]

end Pullback

/-! ### Canonical oriented-slope model and non-vacuity -/

section OrientedSlopeModel

variable {α : Type*}

/-- Orientation reversal on pairs `(orientation, slope) : Bool × α`, flipping the Boolean
orientation while preserving the unoriented parallel class in `α`. -/
def orientedSlopeRev (p : Bool × α) : Bool × α :=
  (!p.1, p.2)

/-- Definitional unfolding of `orientedSlopeRev`. -/
theorem orientedSlopeRev_def (p : Bool × α) : orientedSlopeRev p = (!p.1, p.2) := (rfl)

@[simp, grind =]
theorem orientedSlopeRev_apply (p : Bool × α) : orientedSlopeRev p = (!p.1, p.2) := (rfl)

/-- Double orientation reversal on `Bool × α` is the identity. -/
theorem orientedSlopeRev_orientedSlopeRev (p : Bool × α) :
    orientedSlopeRev (orientedSlopeRev p) = p := by
  cases p with
  | mk b a => simp

/-- In the oriented-slope model `Bool × α` with `Undir := (· ≠ ·)`, two directed lines converge if
and only if their underlying unoriented parallel classes in `α` are distinct. -/
theorem con_orientedSlope_iff {p q : Bool × α} :
    Con (· ≠ ·) orientedSlopeRev p q ↔ p.2 ≠ q.2 := by
  rcases p with ⟨bp, ap⟩
  rcases q with ⟨bq, aq⟩
  constructor
  · rintro ⟨hpq, hpr⟩ h_eq
    subst h_eq
    cases bp <;> cases bq
    · exact hpq rfl
    · exact hpr rfl
    · exact hpr rfl
    · exact hpq rfl
  · intro hne
    refine ⟨fun h ↦ hne (congrArg Prod.snd h), fun h ↦ ?_⟩
    exact hne (congrArg Prod.snd h : ap = aq)

/-- For any slope carrier `α`, the oriented-slope space `Bool × α` equipped with inequality
`(· ≠ ·)` and orientation flip `orientedSlopeRev` forms a von Plato directed-line system. -/
theorem isVonPlatoDirected_orientedSlope (α : Type*) :
    IsVonPlatoDirected (L := Bool × α) (· ≠ ·) orientedSlopeRev := by
  classical
  refine ⟨fun x h ↦ h rfl, ?_, ?_, ?_⟩
  · intro x y hxy z
    by_cases hxz : x = z
    · subst hxz
      exact Or.inr hxy.symm
    · exact Or.inl hxz
  · rw [axiomI7_iff_con]
    intro x y z hxy
    rw [con_orientedSlope_iff] at hxy ⊢
    rw [con_orientedSlope_iff]
    by_cases hxz : x.2 = z.2
    · exact Or.inr (fun hyz ↦ hxy (hxz.trans hyz.symm))
    · exact Or.inl hxz
  · rintro ⟨bx, ax⟩ ⟨by_, ay⟩
    by_cases h : (bx, ax) = (by_, ay)
    · injection h with hb ha
      subst hb ha
      refine Or.inr (fun h' ↦ ?_)
      injection h' with hb' _
      cases bx <;> cases hb'
    · exact Or.inl h

end OrientedSlopeModel

end PaperLib.OrderedAffineGeometry
