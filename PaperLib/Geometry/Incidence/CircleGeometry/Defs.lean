module
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Laguerre Planes and Circle Geometries (Benz Planes)
This module formalizes Laguerre plane incidence structures (`LaguerrePlane`,
`LaguerrePlane.IsLaguerrePlane`, `LaguerrePlane.Collinear`, `LaguerrePlane.TangentAt`,
`LaguerrePlane.Iso`, `LaguerrePlane.IsIso`, `LaguerrePlane.HasOrder`) together with unified circle
geometries (Benz planes) with $\rho \in \{0, 1, 2\}$ parallel relations (`CircleGeometry`,
`CircleGeometry.IsCircleGeometry`), specializing to Möbius ($\rho = 0$), Laguerre ($\rho = 1$), and
Minkowski ($\rho = 2$) planes, plus the bidirectional equivalence between $\rho = 1$ circle
geometries and `LaguerrePlane`.
## Main declarations
* `LaguerrePlane`, `LaguerrePlane.IsLaguerrePlane`, `LaguerrePlane.Collinear`,
  `LaguerrePlane.lineOf`, `LaguerrePlane.circleLineInter`, `LaguerrePlane.circleOfThree`,
  `LaguerrePlane.TangentAt`, `LaguerrePlane.tangentCircle`, `LaguerrePlane.Iso`,
  `LaguerrePlane.IsIso`, `LaguerrePlane.HasOrder`: Laguerre plane axioms, isomorphisms, and
  finite-order predicate.
* `CircleGeometry`, `CircleGeometry.Rel`, `CircleGeometry.parallelClassOf`,
  `CircleGeometry.ParallelClass`, `CircleGeometry.Parallel`, `CircleGeometry.TangentAt`,
  `CircleGeometry.IsIntersectingFamily`, `CircleGeometry.IsCircleGeometry`,
  `CircleGeometry.IsMobiusPlane`, `CircleGeometry.IsLaguerrePlane`,
  `CircleGeometry.IsMinkowskiPlane`, `CircleGeometry.circleOfThree`, `CircleGeometry.tangentCircle`,
  `CircleGeometry.circleClassInter`, `CircleGeometry.circleEquivParallelClass`,
  `CircleGeometry.classInter`, `CircleGeometry.IsCircleGeometry.circleSet_injective`,
  `CircleGeometry.IsCircleGeometry.parallel_iff_eq_or_forall_not_mem_circleSet`.
* `CircleGeometry.Iso`, `CircleGeometry.IsIso`, `CircleGeometry.Aut`, `CircleGeometry.autSubgroup`,
  `CircleGeometry.toLaguerrePlane`, `LaguerrePlane.toCircleGeometry`,
  `LaguerrePlane.Iso.toCircleGeometry`, `CircleGeometry.Iso.toLaguerrePlane`.
* `LaguerrePlane.orderTwoLaguerrePlane`, `CircleGeometry.mobiusOrderTwo`,
  `CircleGeometry.laguerreOrderTwo`, `CircleGeometry.minkowskiOrderTwo`: order-$2$ Benz planes.

## References

* Christoph Capellaro, *Design of Ciphers based on the Geometric Structure of the M\"obius
  Plane*, arXiv:2102.10321 (2021) (source licensed under CC BY 4.0).
-/
public section

section LaguerrePlaneAxiomsAndIsomorphisms
/-- Laguerre plane incidence structure on points $P$, generator lines $L$, and circles $C$. -/
@[ext] structure LaguerrePlane (P L C : Type*) where
  /-- The set of points incident with a given generator line. -/
  lineSet : L → Set P
  /-- The set of points incident with a given circle (cycle). -/
  circleSet : C → Set P
namespace LaguerrePlane
variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- Laguerre plane axioms: unique generator line, unique circle-line intersection, unique circle
through three non-collinear points, unique tangent circle, and nondegeneracy. -/
@[expose] def IsLaguerrePlane : Prop := (∀ p : P, ∃! l : L, p ∈ LP.lineSet l) ∧
  (∀ (c : C) (l : L), ∃! p : P, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ LP.circleSet c → (∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l)) →
    q ∉ LP.circleSet c → ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p}) ∧
  (∃ c : C, ∃ q : P, q ∉ LP.circleSet c) ∧ ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃
lemma isLaguerrePlane_def : LP.IsLaguerrePlane = ((∀ p : P, ∃! l : L, p ∈ LP.lineSet l) ∧
  (∀ (c : C) (l : L), ∃! p : P, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ LP.circleSet c → (∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l)) →
    q ∉ LP.circleSet c → ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p}) ∧
  (∃ c : C, ∃ q : P, q ∉ LP.circleSet c) ∧ ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) := rfl
@[grind =] lemma isLaguerrePlane_iff : LP.IsLaguerrePlane ↔
  (∀ p : P, ∃! l : L, p ∈ LP.lineSet l) ∧
  (∀ (c : C) (l : L), ∃! p : P, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    (∀ l : L, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) →
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ LP.circleSet c → (∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l)) →
    q ∉ LP.circleSet c → ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p}) ∧
  (∃ c : C, ∃ q : P, q ∉ LP.circleSet c) ∧ ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := Iff.rfl
variable {LP}
lemma existsUnique_line (hLP : LP.IsLaguerrePlane) (p : P) : ∃! l : L, p ∈ LP.lineSet l := hLP.1 p
lemma existsUnique_inter (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    ∃! p, p ∈ LP.circleSet c ∧ p ∈ LP.lineSet l := hLP.2.1 c l
lemma existsUnique_circle (hLP : LP.IsLaguerrePlane) {p₁ p₂ p₃ : P}
    (h₁₂ : ∀ l, ¬ (p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l))
    (h₁₃ : ∀ l, ¬ (p₁ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l))
    (h₂₃ : ∀ l, ¬ (p₂ ∈ LP.lineSet l ∧ p₃ ∈ LP.lineSet l)) :
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c :=
  hLP.2.2.1 h₁₂ h₁₃ h₂₃
lemma existsUnique_tangentCircle (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hpc : p ∈ LP.circleSet c) (hpq : ∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l))
    (hqc : q ∉ LP.circleSet c) : ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧
      LP.circleSet c' ∩ LP.circleSet c = {p} := hLP.2.2.2.1 hpc hpq hqc
lemma exists_notMem_circleSet (hLP : LP.IsLaguerrePlane) : ∃ c q, q ∉ LP.circleSet c :=
  hLP.2.2.2.2.1
/-- Every Laguerre plane has at least three pairwise distinct generator lines. -/
theorem IsLaguerrePlane.exists_three_lines (hLP : LP.IsLaguerrePlane) :
    ∃ l₁ l₂ l₃ : L, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := hLP.2.2.2.2.2
lemma nonempty_circle (hLP : LP.IsLaguerrePlane) : Nonempty C :=
  ⟨(exists_notMem_circleSet hLP).choose⟩
variable (LP)
/-- The unique generator line passing through a point $p$ in a Laguerre plane. -/
@[expose] noncomputable def lineOf (hLP : LP.IsLaguerrePlane) (p : P) : L :=
  (existsUnique_line hLP p).choose
lemma lineOf_def (hLP : LP.IsLaguerrePlane) (p : P) :
    LP.lineOf hLP p = (LP.existsUnique_line hLP p).choose := rfl
@[simp] lemma mem_lineSet_lineOf (hLP : LP.IsLaguerrePlane) (p : P) :
    p ∈ LP.lineSet (LP.lineOf hLP p) := (LP.existsUnique_line hLP p).choose_spec.1
lemma lineOf_eq_of_mem (hLP : LP.IsLaguerrePlane) {p : P} {l : L} (h : p ∈ LP.lineSet l) :
    LP.lineOf hLP p = l := ((LP.existsUnique_line hLP p).choose_spec.2 l h).symm
lemma mem_lineSet_iff_lineOf_eq (hLP : LP.IsLaguerrePlane) {p : P} {l : L} :
    p ∈ LP.lineSet l ↔ LP.lineOf hLP p = l :=
  ⟨LP.lineOf_eq_of_mem hLP, fun h ↦ h ▸ LP.mem_lineSet_lineOf hLP p⟩
/-- Two points in a Laguerre plane are collinear if they lie on a common generator line. -/
@[expose] def Collinear (p q : P) : Prop := ∃ l : L, p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l
lemma collinear_def (p q : P) : LP.Collinear p q = ∃ l : L, p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l :=
  rfl
@[grind =] lemma collinear_iff {p q : P} :
    LP.Collinear p q ↔ ∃ l : L, p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l := Iff.rfl
lemma collinear_iff_lineOf_eq (hLP : LP.IsLaguerrePlane) {p q : P} :
    LP.Collinear p q ↔ LP.lineOf hLP p = LP.lineOf hLP q := by
  simp only [Collinear, LP.mem_lineSet_iff_lineOf_eq hLP]
  exact ⟨fun ⟨_, hp, hq⟩ ↦ hp.trans hq.symm, fun h ↦ ⟨LP.lineOf hLP p, rfl, h.symm⟩⟩
lemma not_collinear_iff (hLP : LP.IsLaguerrePlane) {p q : P} :
    ¬ LP.Collinear p q ↔ LP.lineOf hLP p ≠ LP.lineOf hLP q :=
  not_congr (LP.collinear_iff_lineOf_eq hLP)
lemma not_collinear_iff_forall {p q : P} :
    ¬ LP.Collinear p q ↔ ∀ l : L, ¬ (p ∈ LP.lineSet l ∧ q ∈ LP.lineSet l) := by simp [Collinear]
lemma collinear_self (hLP : LP.IsLaguerrePlane) (p : P) : LP.Collinear p p :=
  (LP.collinear_iff_lineOf_eq hLP).mpr rfl
lemma collinear_comm {p q : P} : LP.Collinear p q ↔ LP.Collinear q p := by
  simp [collinear_iff, and_comm]
lemma Collinear.symm {p q : P} (h : LP.Collinear p q) : LP.Collinear q p := LP.collinear_comm.mp h
lemma Collinear.trans (hLP : LP.IsLaguerrePlane) {p q r : P} (hpq : LP.Collinear p q)
    (hqr : LP.Collinear q r) : LP.Collinear p r := (LP.collinear_iff_lineOf_eq hLP).mpr
  (((LP.collinear_iff_lineOf_eq hLP).mp hpq).trans ((LP.collinear_iff_lineOf_eq hLP).mp hqr))
/-- The unique intersection point of a circle $c$ and a generator line $l$ in a Laguerre plane. -/
@[expose] noncomputable def circleLineInter (hLP : LP.IsLaguerrePlane) (c : C) (l : L) : P :=
  (LP.existsUnique_inter hLP c l).choose
lemma circleLineInter_def (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.circleLineInter hLP c l = (LP.existsUnique_inter hLP c l).choose := rfl
@[simp] lemma circleLineInter_mem_circleSet (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.circleLineInter hLP c l ∈ LP.circleSet c := (LP.existsUnique_inter hLP c l).choose_spec.1.1
lemma circleLineInter_mem_lineSet (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.circleLineInter hLP c l ∈ LP.lineSet l := (LP.existsUnique_inter hLP c l).choose_spec.1.2
@[simp] lemma lineOf_circleLineInter (hLP : LP.IsLaguerrePlane) (c : C) (l : L) :
    LP.lineOf hLP (LP.circleLineInter hLP c l) = l :=
  LP.lineOf_eq_of_mem hLP (LP.circleLineInter_mem_lineSet hLP c l)
lemma eq_circleLineInter_of_mem (hLP : LP.IsLaguerrePlane) {c : C} {l : L} {p : P}
    (hc : p ∈ LP.circleSet c) (hl : p ∈ LP.lineSet l) : p = LP.circleLineInter hLP c l :=
  (LP.existsUnique_inter hLP c l).choose_spec.2 p ⟨hc, hl⟩
@[simp] lemma circleLineInter_lineOf_eq_of_mem (hLP : LP.IsLaguerrePlane) {c : C} {p : P}
    (hc : p ∈ LP.circleSet c) : LP.circleLineInter hLP c (LP.lineOf hLP p) = p :=
  (LP.eq_circleLineInter_of_mem hLP hc (LP.mem_lineSet_lineOf hLP p)).symm
lemma eq_of_mem_circleSet_of_collinear (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hp : p ∈ LP.circleSet c) (hq : q ∈ LP.circleSet c) (hcol : LP.Collinear p q) : p = q := by
  rw [← LP.circleLineInter_lineOf_eq_of_mem hLP hp, ← LP.circleLineInter_lineOf_eq_of_mem hLP hq,
    (LP.collinear_iff_lineOf_eq hLP).mp hcol]
lemma not_collinear_of_mem_circleSet (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hp : p ∈ LP.circleSet c) (hq : q ∈ LP.circleSet c) (hne : p ≠ q) : ¬ LP.Collinear p q :=
  fun hcol ↦ hne (LP.eq_of_mem_circleSet_of_collinear hLP hp hq hcol)
lemma not_collinear_of_mem_lineSet_of_ne (hLP : LP.IsLaguerrePlane) {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    {p₁ p₂ : P} (hp₁ : p₁ ∈ LP.lineSet l₁) (hp₂ : p₂ ∈ LP.lineSet l₂) : ¬ LP.Collinear p₁ p₂ := by
  rwa [LP.not_collinear_iff hLP, LP.lineOf_eq_of_mem hLP hp₁, LP.lineOf_eq_of_mem hLP hp₂]
lemma existsUnique_circle_of_not_collinear (hLP : LP.IsLaguerrePlane) {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ LP.Collinear p₁ p₂) (h₁₃ : ¬ LP.Collinear p₁ p₃) (h₂₃ : ¬ LP.Collinear p₂ p₃) :
    ∃! c : C, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c :=
  LP.existsUnique_circle hLP (LP.not_collinear_iff_forall.mp h₁₂)
    (LP.not_collinear_iff_forall.mp h₁₃) (LP.not_collinear_iff_forall.mp h₂₃)

section CircleOfThree
variable (hLP : LP.IsLaguerrePlane) {p₁ p₂ p₃ : P}
  (h₁₂ : ¬ LP.Collinear p₁ p₂) (h₁₃ : ¬ LP.Collinear p₁ p₃) (h₂₃ : ¬ LP.Collinear p₂ p₃)
/-- The unique circle passing through three pairwise non-collinear points in a Laguerre plane. -/
@[expose] noncomputable def circleOfThree : C :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose
lemma circleOfThree_def : LP.circleOfThree hLP h₁₂ h₁₃ h₂₃ =
    (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose := rfl
@[simp] lemma first_mem_circleOfThree : p₁ ∈ LP.circleSet (LP.circleOfThree hLP h₁₂ h₁₃ h₂₃) :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.1.1
@[simp] lemma second_mem_circleOfThree : p₂ ∈ LP.circleSet (LP.circleOfThree hLP h₁₂ h₁₃ h₂₃) :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.1.2.1
@[simp] lemma third_mem_circleOfThree : p₃ ∈ LP.circleSet (LP.circleOfThree hLP h₁₂ h₁₃ h₂₃) :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.1.2.2
end CircleOfThree
lemma eq_circleOfThree_of_mem (hLP : LP.IsLaguerrePlane) {c : C} {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ LP.Collinear p₁ p₂) (h₁₃ : ¬ LP.Collinear p₁ p₃) (h₂₃ : ¬ LP.Collinear p₂ p₃)
    (hp₁ : p₁ ∈ LP.circleSet c) (hp₂ : p₂ ∈ LP.circleSet c) (hp₃ : p₃ ∈ LP.circleSet c) :
    c = LP.circleOfThree hLP h₁₂ h₁₃ h₂₃ :=
  (LP.existsUnique_circle_of_not_collinear hLP h₁₂ h₁₃ h₂₃).choose_spec.2 c ⟨hp₁, hp₂, hp₃⟩
/-- Circles $c_1$ and $c_2$ are tangent at $p$ if both contain $p$ and meet only at $p$. -/
@[expose] def TangentAt (c₁ c₂ : C) (p : P) : Prop :=
  p ∈ LP.circleSet c₁ ∧ p ∈ LP.circleSet c₂ ∧ LP.circleSet c₁ ∩ LP.circleSet c₂ = {p}
lemma tangentAt_def (c₁ c₂ : C) (p : P) : LP.TangentAt c₁ c₂ p =
    (p ∈ LP.circleSet c₁ ∧ p ∈ LP.circleSet c₂ ∧ LP.circleSet c₁ ∩ LP.circleSet c₂ = {p}) := rfl
@[grind =] lemma tangentAt_iff {c₁ c₂ : C} {p : P} : LP.TangentAt c₁ c₂ p ↔
    p ∈ LP.circleSet c₁ ∧ p ∈ LP.circleSet c₂ ∧ LP.circleSet c₁ ∩ LP.circleSet c₂ = {p} := Iff.rfl
lemma existsUnique_tangentCircle_of_not_collinear (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
    (hpc : p ∈ LP.circleSet c) (hpq : ¬ LP.Collinear p q) (hqc : q ∉ LP.circleSet c) :
    ∃! c' : C, p ∈ LP.circleSet c' ∧ q ∈ LP.circleSet c' ∧ LP.circleSet c' ∩ LP.circleSet c = {p} :=
  LP.existsUnique_tangentCircle hLP hpc (LP.not_collinear_iff_forall.mp hpq) hqc

section TangentCircle
variable (hLP : LP.IsLaguerrePlane) {c : C} {p q : P}
  (hpc : p ∈ LP.circleSet c) (hpq : ¬ LP.Collinear p q) (hqc : q ∉ LP.circleSet c)
/-- The unique circle through $p \in c$ and non-collinear $q \notin c$ meeting $c$ at $\{p\}$. -/
@[expose] noncomputable def tangentCircle : C :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose
lemma tangentCircle_def : LP.tangentCircle hLP hpc hpq hqc =
    (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose := rfl
@[simp] lemma point_mem_tangentCircle : p ∈ LP.circleSet (LP.tangentCircle hLP hpc hpq hqc) :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose_spec.1.1
@[simp] lemma other_mem_tangentCircle : q ∈ LP.circleSet (LP.tangentCircle hLP hpc hpq hqc) :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose_spec.1.2.1
@[simp] lemma circleSet_tangentCircle_inter :
    LP.circleSet (LP.tangentCircle hLP hpc hpq hqc) ∩ LP.circleSet c = {p} :=
  (LP.existsUnique_tangentCircle_of_not_collinear hLP hpc hpq hqc).choose_spec.1.2.2
lemma tangentAt_tangentCircle : LP.TangentAt (LP.tangentCircle hLP hpc hpq hqc) c p := by
  simp [tangentAt_iff, hpc]
end TangentCircle
lemma eq_tangentCircle_of_mem (hLP : LP.IsLaguerrePlane) {c c' : C} {p q : P}
    (hpc : p ∈ LP.circleSet c) (hpq : ¬ LP.Collinear p q) (hqc : q ∉ LP.circleSet c)
    (hpc' : p ∈ LP.circleSet c') (hqc' : q ∈ LP.circleSet c')
    (hi : LP.circleSet c' ∩ LP.circleSet c = {p}) : c' = LP.tangentCircle hLP hpc hpq hqc :=
  (existsUnique_tangentCircle_of_not_collinear LP hLP hpc hpq hqc).choose_spec.2 c' ⟨hpc', hqc', hi⟩
variable {LP}
/-- Every circle in a Laguerre plane contains at least three pairwise distinct points. -/
theorem IsLaguerrePlane.exists_three_mem_circleSet (hLP : LP.IsLaguerrePlane) (c : C) :
    ∃ p₁ p₂ p₃ : P, p₁ ∈ LP.circleSet c ∧ p₂ ∈ LP.circleSet c ∧ p₃ ∈ LP.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃⟩ := hLP.exists_three_lines
  have hne {a b : L} (hab : a ≠ b) (h : LP.circleLineInter hLP c a = LP.circleLineInter hLP c b) :=
    hab ((LP.lineOf_circleLineInter hLP c a).symm.trans
      ((congrArg (LP.lineOf hLP) h).trans (LP.lineOf_circleLineInter hLP c b)))
  exact ⟨LP.circleLineInter hLP c l₁, LP.circleLineInter hLP c l₂, LP.circleLineInter hLP c l₃,
    LP.circleLineInter_mem_circleSet hLP c l₁, LP.circleLineInter_mem_circleSet hLP c l₂,
    LP.circleLineInter_mem_circleSet hLP c l₃, hne h₁₂, hne h₁₃, hne h₂₃⟩
/-- Every generator line in a Laguerre plane contains at least two distinct points. -/
theorem IsLaguerrePlane.exists_two_mem_lineSet (hLP : LP.IsLaguerrePlane) (l : L) :
    ∃ p₁ p₂ : P, p₁ ∈ LP.lineSet l ∧ p₂ ∈ LP.lineSet l ∧ p₁ ≠ p₂ := by
  obtain ⟨c₀, r₀, hr₀⟩ := LP.exists_notMem_circleSet hLP
  let x₁ := LP.circleLineInter hLP c₀ l
  have hx₁c : x₁ ∈ LP.circleSet c₀ := LP.circleLineInter_mem_circleSet hLP c₀ l
  have hx₁l : x₁ ∈ LP.lineSet l := LP.circleLineInter_mem_lineSet hLP c₀ l
  by_cases hcol : LP.Collinear x₁ r₀
  · exact ⟨x₁, r₀, hx₁l, (LP.mem_lineSet_iff_lineOf_eq hLP).mpr
      (((LP.collinear_iff_lineOf_eq hLP).mp hcol).symm.trans (LP.lineOf_circleLineInter hLP c₀ l)),
      fun h ↦ hr₀ (h ▸ hx₁c)⟩
  · obtain ⟨a, b, c, hab, hac, hbc⟩ := hLP.exists_three_lines
    obtain ⟨l₂, hl₂l, hl₂r⟩ : ∃ l₂ : L, l₂ ≠ l ∧ l₂ ≠ LP.lineOf hLP r₀ := by
      by_cases ha : a ≠ l ∧ a ≠ LP.lineOf hLP r₀; · exact ⟨a, ha⟩
      by_cases hb : b ≠ l ∧ b ≠ LP.lineOf hLP r₀; · exact ⟨b, hb⟩
      rw [not_and_or, not_ne_iff, not_ne_iff] at ha hb
      refine ⟨c, fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> rcases ha with rfl | rfl <;>
        rcases hb with rfl | rfl <;> first | exact hab rfl | exact hac hc.symm | exact hbc hc.symm
    let z := LP.circleLineInter hLP c₀ l₂
    have hzr : ¬ LP.Collinear z r₀ :=
      (LP.not_collinear_iff hLP).mpr (by rwa [LP.lineOf_circleLineInter hLP c₀ l₂])
    let c₁ := LP.tangentCircle hLP (LP.circleLineInter_mem_circleSet hLP c₀ l₂) hzr hr₀
    refine ⟨x₁, LP.circleLineInter hLP c₁ l, hx₁l, LP.circleLineInter_mem_lineSet hLP c₁ l,
      fun h ↦ hl₂l ?_⟩
    have hmem : x₁ ∈ LP.circleSet c₁ ∩ LP.circleSet c₀ :=
      ⟨h ▸ LP.circleLineInter_mem_circleSet hLP c₁ l, hx₁c⟩
    rw [LP.circleSet_tangentCircle_inter hLP _ hzr hr₀, Set.mem_singleton_iff] at hmem
    exact (LP.lineOf_circleLineInter hLP c₀ l₂).symm.trans
      ((congrArg (LP.lineOf hLP) hmem.symm).trans (LP.lineOf_circleLineInter hLP c₀ l))
variable {P₁ L₁ C₁ P₂ L₂ C₂ P₃ L₃ C₃ : Type*}
/-- Carrier equivalence between Laguerre plane structures on points, lines, and circles. -/
@[ext] structure Iso (LP₁ : LaguerrePlane P₁ L₁ C₁) (LP₂ : LaguerrePlane P₂ L₂ C₂) where
  /-- The bijection on points. -/
  pointEquiv : P₁ ≃ P₂
  /-- The bijection on generator lines. -/
  lineEquiv : L₁ ≃ L₂
  /-- The bijection on circles. -/
  circleEquiv : C₁ ≃ C₂
variable (LP₁ : LaguerrePlane P₁ L₁ C₁) (LP₂ : LaguerrePlane P₂ L₂ C₂)
/-- Incidence preservation and reflection on lines and circles for `LaguerrePlane.Iso`. -/
@[expose] def IsIso (f : LP₁.Iso LP₂) : Prop :=
  (∀ (p : P₁) (l : L₁), f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l) ∧
    ∀ (p : P₁) (c : C₁), f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c
lemma isIso_def (f : LP₁.Iso LP₂) : LP₁.IsIso LP₂ f =
    ((∀ (p : P₁) (l : L₁), f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l) ∧
      ∀ p c, f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c) := rfl
@[grind =] lemma isIso_iff {f : LP₁.Iso LP₂} : LP₁.IsIso LP₂ f ↔
    (∀ (p : P₁) (l : L₁), f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l) ∧
      ∀ p c, f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c := Iff.rfl
variable {LP₁ LP₂} {LP₃ : LaguerrePlane P₃ L₃ C₃}
lemma IsIso.mem_lineSet_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) (p : P₁) (l : L₁) :
    f.pointEquiv p ∈ LP₂.lineSet (f.lineEquiv l) ↔ p ∈ LP₁.lineSet l := hf.1 p l
lemma IsIso.mem_circleSet_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) (p : P₁) (c : C₁) :
    f.pointEquiv p ∈ LP₂.circleSet (f.circleEquiv c) ↔ p ∈ LP₁.circleSet c := hf.2 p c
variable (LP₁) in
/-- Identity carrier equivalence of a Laguerre plane incidence structure. -/
@[expose] def Iso.refl : LP₁.Iso LP₁ := ⟨Equiv.refl P₁, Equiv.refl L₁, Equiv.refl C₁⟩
variable (LP₁) in
lemma Iso.refl_def : Iso.refl LP₁ = ⟨Equiv.refl P₁, Equiv.refl L₁, Equiv.refl C₁⟩ := rfl
@[simp, grind =] lemma Iso.refl_pointEquiv : (Iso.refl LP₁).pointEquiv = Equiv.refl P₁ := rfl
@[simp, grind =] lemma Iso.refl_lineEquiv : (Iso.refl LP₁).lineEquiv = Equiv.refl L₁ := rfl
@[simp, grind =] lemma Iso.refl_circleEquiv : (Iso.refl LP₁).circleEquiv = Equiv.refl C₁ := rfl
variable (LP₁) in
lemma IsIso.refl : LP₁.IsIso LP₁ (Iso.refl LP₁) := ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
/-- Inverse carrier equivalence of a Laguerre plane carrier equivalence. -/
@[expose] def Iso.symm (f : LP₁.Iso LP₂) : LP₂.Iso LP₁ :=
  ⟨f.pointEquiv.symm, f.lineEquiv.symm, f.circleEquiv.symm⟩
lemma Iso.symm_def (f : LP₁.Iso LP₂) :
    f.symm = ⟨f.pointEquiv.symm, f.lineEquiv.symm, f.circleEquiv.symm⟩ := rfl
@[simp, grind =] lemma Iso.symm_pointEquiv (f : LP₁.Iso LP₂) :
    f.symm.pointEquiv = f.pointEquiv.symm := rfl
@[simp, grind =] lemma Iso.symm_lineEquiv (f : LP₁.Iso LP₂) :
    f.symm.lineEquiv = f.lineEquiv.symm := rfl
@[simp, grind =] lemma Iso.symm_circleEquiv (f : LP₁.Iso LP₂) :
    f.symm.circleEquiv = f.circleEquiv.symm := rfl
lemma IsIso.symm {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) : LP₂.IsIso LP₁ f.symm :=
  ⟨fun _ _ ↦ by simp [Iso.symm, ← hf.mem_lineSet_iff],
   fun _ _ ↦ by simp [Iso.symm, ← hf.mem_circleSet_iff]⟩
/-- Composition of carrier equivalences between Laguerre plane incidence structures. -/
@[expose] def Iso.trans (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) : LP₁.Iso LP₃ :=
  ⟨f.pointEquiv.trans g.pointEquiv, f.lineEquiv.trans g.lineEquiv,
    f.circleEquiv.trans g.circleEquiv⟩
lemma Iso.trans_def (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) : f.trans g =
    ⟨f.pointEquiv.trans g.pointEquiv, f.lineEquiv.trans g.lineEquiv,
      f.circleEquiv.trans g.circleEquiv⟩ := rfl
@[simp, grind =] lemma Iso.trans_pointEquiv (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) :
    (f.trans g).pointEquiv = f.pointEquiv.trans g.pointEquiv := rfl
@[simp, grind =] lemma Iso.trans_lineEquiv (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) :
    (f.trans g).lineEquiv = f.lineEquiv.trans g.lineEquiv := rfl
@[simp, grind =] lemma Iso.trans_circleEquiv (f : LP₁.Iso LP₂) (g : LP₂.Iso LP₃) :
    (f.trans g).circleEquiv = f.circleEquiv.trans g.circleEquiv := rfl
lemma IsIso.trans {f : LP₁.Iso LP₂} {g : LP₂.Iso LP₃}
    (hf : LP₁.IsIso LP₂ f) (hg : LP₂.IsIso LP₃ g) : LP₁.IsIso LP₃ (f.trans g) :=
  ⟨fun p l ↦ (hg.mem_lineSet_iff _ _).trans (hf.mem_lineSet_iff p l),
   fun p c ↦ (hg.mem_circleSet_iff _ _).trans (hf.mem_circleSet_iff p c)⟩
lemma IsIso.lineOf_pointEquiv (hLP₁ : LP₁.IsLaguerrePlane) (hLP₂ : LP₂.IsLaguerrePlane)
    {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) (p : P₁) :
    LP₂.lineOf hLP₂ (f.pointEquiv p) = f.lineEquiv (LP₁.lineOf hLP₁ p) := by
  rw [← LP₂.mem_lineSet_iff_lineOf_eq hLP₂, hf.mem_lineSet_iff]; exact LP₁.mem_lineSet_lineOf hLP₁ p
lemma IsIso.collinear_pointEquiv_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) {p q : P₁} :
    LP₂.Collinear (f.pointEquiv p) (f.pointEquiv q) ↔ LP₁.Collinear p q := by
  simp only [collinear_iff]
  exact ⟨fun ⟨l₂, hp, hq⟩ ↦ ⟨f.lineEquiv.symm l₂, (hf.mem_lineSet_iff p _).mp (by simpa using hp),
      (hf.mem_lineSet_iff q _).mp (by simpa using hq)⟩,
    fun ⟨l₁, hp, hq⟩ ↦ ⟨f.lineEquiv l₁, (hf.mem_lineSet_iff p l₁).mpr hp,
      (hf.mem_lineSet_iff q l₁).mpr hq⟩⟩
/-- Laguerre plane isomorphisms transport `LaguerrePlane.IsLaguerrePlane`. -/
theorem IsIso.isLaguerrePlane_of_isIso {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f)
    (hLP₁ : LP₁.IsLaguerrePlane) : LP₂.IsLaguerrePlane := by
  have hl (p : P₂) (l : L₂) := (hf.symm.mem_lineSet_iff p l).symm
  have hc (p : P₂) (c : C₂) := (hf.symm.mem_circleSet_iff p c).symm
  have hnc {p q : P₂} (h : ∀ l, ¬ (p ∈ LP₂.lineSet l ∧ q ∈ LP₂.lineSet l)) (l₁ : L₁) :
      ¬ (f.pointEquiv.symm p ∈ LP₁.lineSet l₁ ∧ f.pointEquiv.symm q ∈ LP₁.lineSet l₁) :=
    fun ⟨h₁, h₂⟩ ↦ h (f.lineEquiv l₁)
      ⟨(hl _ _).mpr (by simpa using h₁), (hl _ _).mpr (by simpa using h₂)⟩
  have hinter (c₁ c₂ : C₂) (p : P₂) : LP₂.circleSet c₁ ∩ LP₂.circleSet c₂ = {p} ↔
      LP₁.circleSet (f.circleEquiv.symm c₁) ∩ LP₁.circleSet (f.circleEquiv.symm c₂) =
        {f.pointEquiv.symm p} := by
    simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun h x ↦ ⟨fun ⟨hx₁, hx₂⟩ ↦ f.pointEquiv.eq_symm_apply.mpr ((h (f.pointEquiv x)).mp
        ⟨(hc _ _).mpr (by simpa using hx₁), (hc _ _).mpr (by simpa using hx₂)⟩),
      by rintro rfl; exact ⟨(hc _ _).mp ((h p).mpr rfl).1, (hc _ _).mp ((h p).mpr rfl).2⟩⟩,
      fun h y ↦ ⟨fun ⟨hy₁, hy₂⟩ ↦ (f.pointEquiv.symm_apply_eq.mp ((h (f.pointEquiv.symm y)).mp
        ⟨(hc y c₁).mp hy₁, (hc y c₂).mp hy₂⟩)).trans (f.pointEquiv.apply_symm_apply p),
      by rintro rfl; exact ⟨(hc _ _).mpr ((h _).mpr rfl).1, (hc _ _).mpr ((h _).mpr rfl).2⟩⟩⟩
  obtain ⟨c₁, q₁, hq₁⟩ := LP₁.exists_notMem_circleSet hLP₁
  obtain ⟨l₁, l₂, l₃, h₁₂, h₁₃, h₂₃⟩ := hLP₁.exists_three_lines
  exact ⟨fun p ↦ (f.lineEquiv.existsUnique_congr' fun l ↦ (hl p l).symm).mp
      (LP₁.existsUnique_line hLP₁ _),
    fun c l ↦ (f.pointEquiv.existsUnique_congr' fun p ↦
      and_congr (hc p c).symm (hl p l).symm).mp (LP₁.existsUnique_inter hLP₁ _ _),
    fun {p₁ p₂ p₃} d₁₂ d₁₃ d₂₃ ↦ (f.circleEquiv.existsUnique_congr' fun c ↦
      and_congr (hc p₁ c).symm (and_congr (hc p₂ c).symm (hc p₃ c).symm)).mp
      (LP₁.existsUnique_circle hLP₁ (hnc d₁₂) (hnc d₁₃) (hnc d₂₃)),
    fun {c p q} hpc hpq hqc ↦ (f.circleEquiv.existsUnique_congr' fun c' ↦
      and_congr (hc p c').symm (and_congr (hc q c').symm (hinter c' c p).symm)).mp
      (LP₁.existsUnique_tangentCircle hLP₁ ((hc p c).mp hpc) (hnc hpq) (mt (hc q c).mpr hqc)),
    ⟨f.circleEquiv c₁, f.pointEquiv q₁, mt (hf.mem_circleSet_iff q₁ c₁).mp hq₁⟩,
    ⟨f.lineEquiv l₁, f.lineEquiv l₂, f.lineEquiv l₃, f.lineEquiv.injective.ne h₁₂,
      f.lineEquiv.injective.ne h₁₃, f.lineEquiv.injective.ne h₂₃⟩⟩
/-- Being a Laguerre plane is invariant under Laguerre plane isomorphisms. -/
theorem IsIso.isLaguerrePlane_iff {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    LP₁.IsLaguerrePlane ↔ LP₂.IsLaguerrePlane :=
  ⟨hf.isLaguerrePlane_of_isIso, hf.symm.isLaguerrePlane_of_isIso⟩

section HasOrder
variable {P L C : Type*} (LP : LaguerrePlane P L C)
/-- A Laguerre plane has finite order $s$ if $2 \le s$ and every circle has $s + 1$ points. -/
@[expose] def HasOrder (s : ℕ) : Prop := (∀ c : C, Nat.card (LP.circleSet c) = s + 1) ∧ 2 ≤ s
lemma hasOrder_def (s : ℕ) :
    LP.HasOrder s = ((∀ c : C, Nat.card (LP.circleSet c) = s + 1) ∧ 2 ≤ s) := rfl
@[grind =] lemma hasOrder_iff {s : ℕ} :
    LP.HasOrder s ↔ (∀ c : C, Nat.card (LP.circleSet c) = s + 1) ∧ 2 ≤ s := Iff.rfl
end HasOrder
/-- Classical elation Laguerre plane of order $2$ on $\{0, 1, 2\} \times \{0, 1\}$. -/
@[expose] def orderTwoLaguerrePlane : LaguerrePlane (Fin 3 × Bool) (Fin 3) (Fin 3 → Bool) :=
  ⟨fun l ↦ { p | p.1 = l }, fun c ↦ { p | p.2 = c p.1 }⟩
lemma orderTwoLaguerrePlane_def : orderTwoLaguerrePlane =
    ⟨fun l : Fin 3 ↦ { p | p.1 = l }, fun c : Fin 3 → Bool ↦ { p | p.2 = c p.1 }⟩ := rfl
@[simp, grind =] lemma mem_orderTwoLaguerrePlane_lineSet {l : Fin 3} {p : Fin 3 × Bool} :
    p ∈ orderTwoLaguerrePlane.lineSet l ↔ p.1 = l := Iff.rfl
@[simp, grind =] lemma mem_orderTwoLaguerrePlane_circleSet {c : Fin 3 → Bool} {p : Fin 3 × Bool} :
    p ∈ orderTwoLaguerrePlane.circleSet c ↔ p.2 = c p.1 := Iff.rfl
end LaguerrePlane
end LaguerrePlaneAxiomsAndIsomorphisms

section CircleGeometryAxioms
/-- Incidence structure for a circle geometry (Benz plane) with $\rho$ parallel relations. -/
@[ext] structure CircleGeometry (ρ : ℕ) (P C : Type*) where
  /-- The set of points incident with a given circle (block). -/
  circleSet : C → Set P
  /-- The $\rho$ indexed binary parallel relations on points, given as subsets of $P \times P$. -/
  parallelRel : Fin ρ → Set (P × P)
namespace CircleGeometry
variable {ρ : ℕ} {P C : Type*} (CG : CircleGeometry ρ P C)
/-- Points $p, q \in P$ stand in the $i$-th parallel relation when $(p, q) \in \mathrm{rel}_i$. -/
@[expose] def Rel (i : Fin ρ) (p q : P) : Prop := (p, q) ∈ CG.parallelRel i
lemma rel_def (i : Fin ρ) (p q : P) : CG.Rel i p q = ((p, q) ∈ CG.parallelRel i) := rfl
@[simp, grind =] lemma rel_iff {i : Fin ρ} {p q : P} :
    CG.Rel i p q ↔ (p, q) ∈ CG.parallelRel i := Iff.rfl
/-- The $i$-th parallel class of $p \in P$, consisting of all $q$ with `CG.Rel i p q`. -/
@[expose] def parallelClassOf (i : Fin ρ) (p : P) : Set P := { q : P | CG.Rel i p q }
lemma parallelClassOf_def (i : Fin ρ) (p : P) :
    CG.parallelClassOf i p = { q : P | CG.Rel i p q } := rfl
@[simp, grind =] lemma mem_parallelClassOf_iff {i : Fin ρ} {p q : P} :
    q ∈ CG.parallelClassOf i p ↔ CG.Rel i p q := Iff.rfl
/-- Carrier of $i$-th parallel classes of $\mathcal{G}$ of the form `parallelClassOf`. -/
abbrev ParallelClass (i : Fin ρ) : Type _ := { s : Set P // ∃ p : P, s = CG.parallelClassOf i p }
/-- The $i$-th parallel class determined by a point $p \in P$. -/
@[expose] def mkParallelClass (i : Fin ρ) (p : P) : CG.ParallelClass i :=
  ⟨CG.parallelClassOf i p, p, rfl⟩
lemma mkParallelClass_def (i : Fin ρ) (p : P) :
    CG.mkParallelClass i p = ⟨CG.parallelClassOf i p, p, rfl⟩ := rfl
@[simp, grind =] lemma coe_mkParallelClass (i : Fin ρ) (p : P) :
    (CG.mkParallelClass i p).val = CG.parallelClassOf i p := rfl
/-- Points $p, q \in P$ are parallel if $p = q$ or `CG.Rel i p q` for some $i < \rho$. -/
@[expose] def Parallel (p q : P) : Prop := p = q ∨ ∃ i : Fin ρ, CG.Rel i p q
lemma parallel_def (p q : P) : CG.Parallel p q = (p = q ∨ ∃ i : Fin ρ, CG.Rel i p q) := rfl
@[grind =] lemma parallel_iff {p q : P} :
    CG.Parallel p q ↔ p = q ∨ ∃ i : Fin ρ, CG.Rel i p q := Iff.rfl
lemma parallel_self (p : P) : CG.Parallel p p := Or.inl rfl
lemma not_parallel_iff {p q : P} : ¬ CG.Parallel p q ↔ p ≠ q ∧ ∀ i, ¬ CG.Rel i p q := by
  simp [Parallel, not_or]
lemma parallel_zero_iff (CG₀ : CircleGeometry 0 P C) {p q : P} : CG₀.Parallel p q ↔ p = q :=
  by simp [Parallel]
/-- Circles $c_1, c_2 \in C$ are tangent at $p \in P$ if both contain $p$ and meet solely at $p$. -/
@[expose] def TangentAt (c₁ c₂ : C) (p : P) : Prop :=
  p ∈ CG.circleSet c₁ ∧ p ∈ CG.circleSet c₂ ∧ CG.circleSet c₁ ∩ CG.circleSet c₂ = {p}
lemma tangentAt_def (c₁ c₂ : C) (p : P) : CG.TangentAt c₁ c₂ p =
    (p ∈ CG.circleSet c₁ ∧ p ∈ CG.circleSet c₂ ∧ CG.circleSet c₁ ∩ CG.circleSet c₂ = {p}) := rfl
@[grind =] lemma tangentAt_iff {c₁ c₂ : C} {p : P} : CG.TangentAt c₁ c₂ p ↔
    p ∈ CG.circleSet c₁ ∧ p ∈ CG.circleSet c₂ ∧ CG.circleSet c₁ ∩ CG.circleSet c₂ = {p} := Iff.rfl
/-- A set of circles $F \subseteq C$ is an intersecting family if every pair shares a point. -/
@[expose] def IsIntersectingFamily (F : Set C) : Prop :=
  ∀ ⦃c₁ : C⦄, c₁ ∈ F → ∀ ⦃c₂ : C⦄, c₂ ∈ F → (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty
lemma isIntersectingFamily_def (F : Set C) : CG.IsIntersectingFamily F =
    (∀ ⦃c₁ : C⦄, c₁ ∈ F → ∀ ⦃c₂ : C⦄, c₂ ∈ F → (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty) := rfl
@[grind =] lemma isIntersectingFamily_iff {F : Set C} : CG.IsIntersectingFamily F ↔
    ∀ ⦃c₁ : C⦄, c₁ ∈ F → ∀ ⦃c₂ : C⦄, c₂ ∈ F → (CG.circleSet c₁ ∩ CG.circleSet c₂).Nonempty :=
  Iff.rfl
/-- `IsIntersectingFamily` holds iff the image under `circleSet` satisfies `Set.Intersecting`. -/
theorem isIntersectingFamily_iff_intersecting_image {F : Set C} :
    CG.IsIntersectingFamily F ↔ (CG.circleSet '' F).Intersecting := by
  simp [IsIntersectingFamily, Set.Intersecting, Set.not_disjoint_iff_nonempty_inter]
/-- Unified circle geometry (Benz plane) axioms for $\rho \le 2$ equivalence relations on $P$. -/
@[expose] def IsCircleGeometry : Prop :=
  ρ ≤ 2 ∧ (∀ i : Fin ρ, Equivalence (CG.Rel i)) ∧
  (∀ ⦃p₁ p₂ p₃ : P⦄, ¬ CG.Parallel p₁ p₂ → ¬ CG.Parallel p₁ p₃ → ¬ CG.Parallel p₂ p₃ →
    ∃! c : C, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c) ∧
  (∀ ⦃c : C⦄ ⦃p q : P⦄, p ∈ CG.circleSet c → ¬ CG.Parallel p q → q ∉ CG.circleSet c →
    ∃! c' : C, p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧
      CG.circleSet c' ∩ CG.circleSet c = {p}) ∧
  (∀ (c : C) (i : Fin ρ) (s : CG.ParallelClass i), ∃! p : P, p ∈ CG.circleSet c ∧ p ∈ s.val) ∧
  (∀ ⦃i j : Fin ρ⦄, i ≠ j → ∀ (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j),
    ∃! p : P, p ∈ s₁.val ∧ p ∈ s₂.val) ∧
  (∀ c : C, ∃ p₁ p₂ p₃ : P, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
  ∃ c : C, ∃ q : P, q ∉ CG.circleSet c
lemma isCircleGeometry_def : CG.IsCircleGeometry = (ρ ≤ 2 ∧ (∀ i, Equivalence (CG.Rel i)) ∧
    (∀ ⦃p₁ p₂ p₃⦄, ¬ CG.Parallel p₁ p₂ → ¬ CG.Parallel p₁ p₃ → ¬ CG.Parallel p₂ p₃ →
      ∃! c, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c) ∧
    (∀ ⦃c p q⦄, p ∈ CG.circleSet c → ¬ CG.Parallel p q → q ∉ CG.circleSet c →
      ∃! c', p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧ CG.circleSet c' ∩ CG.circleSet c = {p}) ∧
    (∀ c i (s : CG.ParallelClass i), ∃! p, p ∈ CG.circleSet c ∧ p ∈ s.val) ∧
    (∀ ⦃i j⦄, i ≠ j → ∀ (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j),
      ∃! p, p ∈ s₁.val ∧ p ∈ s₂.val) ∧
    (∀ c, ∃ p₁ p₂ p₃, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧ ∃ c q, q ∉ CG.circleSet c) := rfl
@[grind =] lemma isCircleGeometry_iff : CG.IsCircleGeometry ↔
    ρ ≤ 2 ∧ (∀ i, Equivalence (CG.Rel i)) ∧
    (∀ ⦃p₁ p₂ p₃⦄, ¬ CG.Parallel p₁ p₂ → ¬ CG.Parallel p₁ p₃ → ¬ CG.Parallel p₂ p₃ →
      ∃! c, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c) ∧
    (∀ ⦃c p q⦄, p ∈ CG.circleSet c → ¬ CG.Parallel p q → q ∉ CG.circleSet c →
      ∃! c', p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧ CG.circleSet c' ∩ CG.circleSet c = {p}) ∧
    (∀ c i (s : CG.ParallelClass i), ∃! p, p ∈ CG.circleSet c ∧ p ∈ s.val) ∧
    (∀ ⦃i j⦄, i ≠ j → ∀ (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j),
      ∃! p, p ∈ s₁.val ∧ p ∈ s₂.val) ∧
    (∀ c, ∃ p₁ p₂ p₃, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧ ∃ c q, q ∉ CG.circleSet c := Iff.rfl
/-- A circle geometry is a Möbius (inversive) plane if $\rho = 0$. -/
@[expose] def IsMobiusPlane : Prop := CG.IsCircleGeometry ∧ ρ = 0
lemma isMobiusPlane_def : CG.IsMobiusPlane = (CG.IsCircleGeometry ∧ ρ = 0) := rfl
@[grind =] lemma isMobiusPlane_iff : CG.IsMobiusPlane ↔ CG.IsCircleGeometry ∧ ρ = 0 := Iff.rfl
/-- A circle geometry is a Laguerre plane if $\rho = 1$. -/
@[expose] def IsLaguerrePlane : Prop := CG.IsCircleGeometry ∧ ρ = 1
lemma isLaguerrePlane_def : CG.IsLaguerrePlane = (CG.IsCircleGeometry ∧ ρ = 1) := rfl
@[grind =] lemma isLaguerrePlane_iff : CG.IsLaguerrePlane ↔ CG.IsCircleGeometry ∧ ρ = 1 := Iff.rfl
/-- A circle geometry is a Minkowski plane if $\rho = 2$. -/
@[expose] def IsMinkowskiPlane : Prop := CG.IsCircleGeometry ∧ ρ = 2
lemma isMinkowskiPlane_def : CG.IsMinkowskiPlane = (CG.IsCircleGeometry ∧ ρ = 2) := rfl
@[grind =] lemma isMinkowskiPlane_iff : CG.IsMinkowskiPlane ↔ CG.IsCircleGeometry ∧ ρ = 2 := Iff.rfl
end CircleGeometry
end CircleGeometryAxioms

section CircleGeometryStructural
namespace CircleGeometry
variable {ρ : ℕ} {P C : Type*} {CG : CircleGeometry ρ P C}
lemma IsCircleGeometry.rho_le_two (hCG : CG.IsCircleGeometry) : ρ ≤ 2 := hCG.1
lemma IsCircleGeometry.equivalence_rel (hCG : CG.IsCircleGeometry) (i : Fin ρ) :
    Equivalence (CG.Rel i) := hCG.2.1 i
lemma IsCircleGeometry.rel_refl (hCG : CG.IsCircleGeometry) (i : Fin ρ) (p : P) :
    CG.Rel i p p := (hCG.equivalence_rel i).refl p
lemma IsCircleGeometry.rel_symm (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q : P}
    (h : CG.Rel i p q) : CG.Rel i q p := (hCG.equivalence_rel i).symm h
lemma IsCircleGeometry.rel_trans (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q r : P}
    (hpq : CG.Rel i p q) (hqr : CG.Rel i q r) : CG.Rel i p r :=
  (hCG.equivalence_rel i).trans hpq hqr
lemma IsCircleGeometry.parallel_symm (hCG : CG.IsCircleGeometry) {p q : P} (h : CG.Parallel p q) :
    CG.Parallel q p := h.elim (fun e ↦ Or.inl e.symm) fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hCG.rel_symm hi⟩
lemma IsCircleGeometry.parallel_comm (hCG : CG.IsCircleGeometry) {p q : P} :
    CG.Parallel p q ↔ CG.Parallel q p := ⟨hCG.parallel_symm, hCG.parallel_symm⟩
lemma IsCircleGeometry.parallel_iff_exists_rel (hCG : CG.IsCircleGeometry) (hρ : 1 ≤ ρ) {p q : P} :
    CG.Parallel p q ↔ ∃ i : Fin ρ, CG.Rel i p q :=
  ⟨fun | Or.inl rfl => ⟨⟨0, hρ⟩, hCG.rel_refl ⟨0, hρ⟩ p⟩ | Or.inr h => h, Or.inr⟩
lemma IsCircleGeometry.mem_parallelClassOf_self (hCG : CG.IsCircleGeometry) (i : Fin ρ) (p : P) :
    p ∈ CG.parallelClassOf i p := hCG.rel_refl i p
lemma IsCircleGeometry.parallelClassOf_eq_iff (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q : P} :
    CG.parallelClassOf i p = CG.parallelClassOf i q ↔ CG.Rel i p q :=
  ⟨fun h ↦ by have hq := hCG.mem_parallelClassOf_self i q; rwa [← h, mem_parallelClassOf_iff] at hq,
   fun h ↦ Set.ext fun _ ↦
     ⟨fun hpr ↦ hCG.rel_trans (hCG.rel_symm h) hpr, fun hqr ↦ hCG.rel_trans h hqr⟩⟩
lemma IsCircleGeometry.mkParallelClass_eq_iff (hCG : CG.IsCircleGeometry) {i : Fin ρ} {p q : P} :
    CG.mkParallelClass i p = CG.mkParallelClass i q ↔ CG.Rel i p q :=
  Subtype.ext_iff.trans hCG.parallelClassOf_eq_iff
lemma IsCircleGeometry.eq_mkParallelClass_of_mem (hCG : CG.IsCircleGeometry) {i : Fin ρ}
    {s : CG.ParallelClass i} {p : P} (hp : p ∈ s.val) : s = CG.mkParallelClass i p := by
  obtain ⟨q, hq⟩ := s.property
  exact (Subtype.ext hq).trans (hCG.mkParallelClass_eq_iff.mpr (by rwa [hq] at hp))
lemma IsCircleGeometry.mem_parallelClass_of_rel (hCG : CG.IsCircleGeometry) {i : Fin ρ}
    {s : CG.ParallelClass i} {p q : P} (hp : p ∈ s.val) (hpq : CG.Rel i p q) : q ∈ s.val := by
  rwa [hCG.eq_mkParallelClass_of_mem hp, coe_mkParallelClass, mem_parallelClassOf_iff]
lemma IsCircleGeometry.existsUnique_parallelClass (hCG : CG.IsCircleGeometry) (i : Fin ρ) (p : P) :
    ∃! s : CG.ParallelClass i, p ∈ s.val :=
  ⟨CG.mkParallelClass i p, hCG.mem_parallelClassOf_self i p, fun _ ↦ hCG.eq_mkParallelClass_of_mem⟩
lemma IsCircleGeometry.parallelClass_disjoint_of_ne (hCG : CG.IsCircleGeometry) {i : Fin ρ}
    {s₁ s₂ : CG.ParallelClass i} (hne : s₁ ≠ s₂) : s₁.val ∩ s₂.val = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hp₁, hp₂⟩ ↦
    hne ((hCG.eq_mkParallelClass_of_mem hp₁).trans (hCG.eq_mkParallelClass_of_mem hp₂).symm)
lemma IsCircleGeometry.existsUnique_circle (hCG : CG.IsCircleGeometry) {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃) (h₂₃ : ¬ CG.Parallel p₂ p₃) :
    ∃! c : C, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c :=
  hCG.2.2.1 h₁₂ h₁₃ h₂₃
lemma IsCircleGeometry.existsUnique_tangentCircle (hCG : CG.IsCircleGeometry) {c : C} {p q : P}
    (hpc : p ∈ CG.circleSet c) (hpq : ¬ CG.Parallel p q) (hqc : q ∉ CG.circleSet c) :
    ∃! c' : C, p ∈ CG.circleSet c' ∧ q ∈ CG.circleSet c' ∧
      CG.circleSet c' ∩ CG.circleSet c = {p} := hCG.2.2.2.1 hpc hpq hqc
lemma IsCircleGeometry.existsUnique_circleClassInter (hCG : CG.IsCircleGeometry) (c : C)
    (i : Fin ρ) (s : CG.ParallelClass i) : ∃! p : P, p ∈ CG.circleSet c ∧ p ∈ s.val :=
  hCG.2.2.2.2.1 c i s
lemma IsCircleGeometry.existsUnique_classInter (hCG : CG.IsCircleGeometry) {i j : Fin ρ}
    (hij : i ≠ j) (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j) :
    ∃! p : P, p ∈ s₁.val ∧ p ∈ s₂.val := hCG.2.2.2.2.2.1 hij s₁ s₂
lemma IsCircleGeometry.exists_three_mem_circleSet (hCG : CG.IsCircleGeometry) (c : C) :
    ∃ p₁ p₂ p₃ : P, p₁ ∈ CG.circleSet c ∧ p₂ ∈ CG.circleSet c ∧ p₃ ∈ CG.circleSet c ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := hCG.2.2.2.2.2.2.1 c
lemma IsCircleGeometry.exists_notMem_circleSet (hCG : CG.IsCircleGeometry) :
    ∃ c : C, ∃ q : P, q ∉ CG.circleSet c := hCG.2.2.2.2.2.2.2
lemma IsCircleGeometry.nonempty_circle (hCG : CG.IsCircleGeometry) : Nonempty C :=
  ⟨hCG.exists_notMem_circleSet.choose⟩
/-- The point carrier of any circle geometry is nontrivial. -/
theorem IsCircleGeometry.nontrivial_point (hCG : CG.IsCircleGeometry) : Nontrivial P :=
  let ⟨c⟩ := hCG.nonempty_circle; let ⟨p₁, p₂, _, _, _, _, h, _, _⟩ :=
    hCG.exists_three_mem_circleSet c; ⟨⟨p₁, p₂, h⟩⟩
variable (CG)

section CircleOfThree
variable (hCG : CG.IsCircleGeometry) {p₁ p₂ p₃ : P}
  (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃) (h₂₃ : ¬ CG.Parallel p₂ p₃)
/-- The unique circle passing through three pairwise non-parallel points in a circle geometry. -/
@[expose] noncomputable def circleOfThree : C := (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose
lemma circleOfThree_def :
    CG.circleOfThree hCG h₁₂ h₁₃ h₂₃ = (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose := rfl
@[simp] lemma first_mem_circleOfThree : p₁ ∈ CG.circleSet (CG.circleOfThree hCG h₁₂ h₁₃ h₂₃) :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.1.1
@[simp] lemma second_mem_circleOfThree : p₂ ∈ CG.circleSet (CG.circleOfThree hCG h₁₂ h₁₃ h₂₃) :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.1.2.1
@[simp] lemma third_mem_circleOfThree : p₃ ∈ CG.circleSet (CG.circleOfThree hCG h₁₂ h₁₃ h₂₃) :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.1.2.2
end CircleOfThree
lemma eq_circleOfThree_of_mem (hCG : CG.IsCircleGeometry) {c : C} {p₁ p₂ p₃ : P}
    (h₁₂ : ¬ CG.Parallel p₁ p₂) (h₁₃ : ¬ CG.Parallel p₁ p₃) (h₂₃ : ¬ CG.Parallel p₂ p₃)
    (hp₁ : p₁ ∈ CG.circleSet c) (hp₂ : p₂ ∈ CG.circleSet c) (hp₃ : p₃ ∈ CG.circleSet c) :
    c = CG.circleOfThree hCG h₁₂ h₁₃ h₂₃ :=
  (hCG.existsUnique_circle h₁₂ h₁₃ h₂₃).choose_spec.2 c ⟨hp₁, hp₂, hp₃⟩

section TangentCircle
variable (hCG : CG.IsCircleGeometry) {c : C} {p q : P}
  (hpc : p ∈ CG.circleSet c) (hpq : ¬ CG.Parallel p q) (hqc : q ∉ CG.circleSet c)
/-- The unique circle through $p \in c$ and non-parallel $q \notin c$ tangent to $c$ at $p$. -/
@[expose] noncomputable def tangentCircle : C :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose
lemma tangentCircle_def :
    CG.tangentCircle hCG hpc hpq hqc = (hCG.existsUnique_tangentCircle hpc hpq hqc).choose := rfl
@[simp] lemma point_mem_tangentCircle : p ∈ CG.circleSet (CG.tangentCircle hCG hpc hpq hqc) :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.1.1
@[simp] lemma other_mem_tangentCircle : q ∈ CG.circleSet (CG.tangentCircle hCG hpc hpq hqc) :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.1.2.1
@[simp] lemma circleSet_tangentCircle_inter :
    CG.circleSet (CG.tangentCircle hCG hpc hpq hqc) ∩ CG.circleSet c = {p} :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.1.2.2
lemma tangentAt_tangentCircle : CG.TangentAt (CG.tangentCircle hCG hpc hpq hqc) c p :=
  ⟨CG.point_mem_tangentCircle hCG hpc hpq hqc, hpc,
    CG.circleSet_tangentCircle_inter hCG hpc hpq hqc⟩
end TangentCircle
lemma eq_tangentCircle_of_mem (hCG : CG.IsCircleGeometry) {c c' : C} {p q : P}
    (hpc : p ∈ CG.circleSet c) (hpq : ¬ CG.Parallel p q) (hqc : q ∉ CG.circleSet c)
    (hpc' : p ∈ CG.circleSet c') (hqc' : q ∈ CG.circleSet c')
    (hi : CG.circleSet c' ∩ CG.circleSet c = {p}) : c' = CG.tangentCircle hCG hpc hpq hqc :=
  (hCG.existsUnique_tangentCircle hpc hpq hqc).choose_spec.2 c' ⟨hpc', hqc', hi⟩

section CircleClassInter
variable (hCG : CG.IsCircleGeometry) (c : C) (i : Fin ρ)
/-- The unique intersection point of a circle $c \in C$ and an $i$-th parallel class $s$. -/
@[expose] noncomputable def circleClassInter (s : CG.ParallelClass i) : P :=
  (hCG.existsUnique_circleClassInter c i s).choose
lemma circleClassInter_def (s : CG.ParallelClass i) :
    CG.circleClassInter hCG c i s = (hCG.existsUnique_circleClassInter c i s).choose := rfl
@[simp] lemma circleClassInter_mem_circleSet (s : CG.ParallelClass i) :
    CG.circleClassInter hCG c i s ∈ CG.circleSet c :=
  (hCG.existsUnique_circleClassInter c i s).choose_spec.1.1
@[simp] lemma circleClassInter_mem_class (s : CG.ParallelClass i) :
    CG.circleClassInter hCG c i s ∈ s.val :=
      (hCG.existsUnique_circleClassInter c i s).choose_spec.1.2
end CircleClassInter
lemma eq_circleClassInter_of_mem (hCG : CG.IsCircleGeometry) {c : C} {i : Fin ρ}
    {s : CG.ParallelClass i} {p : P} (hc : p ∈ CG.circleSet c) (hs : p ∈ s.val) :
    p = CG.circleClassInter hCG c i s :=
  (hCG.existsUnique_circleClassInter c i s).choose_spec.2 p ⟨hc, hs⟩

section CircleEquivParallelClass
variable (hCG : CG.IsCircleGeometry) (c : C) (i : Fin ρ)
/-- Canonical bijection between the points on a circle $c$ and the $i$-th parallel classes. -/
@[expose] noncomputable def circleEquivParallelClass : CG.circleSet c ≃ CG.ParallelClass i where
  toFun p := CG.mkParallelClass i p.val
  invFun s := ⟨CG.circleClassInter hCG c i s, CG.circleClassInter_mem_circleSet hCG c i s⟩
  left_inv p := Subtype.ext (CG.eq_circleClassInter_of_mem hCG p.property
    (hCG.mem_parallelClassOf_self i p.val)).symm
  right_inv s := (hCG.eq_mkParallelClass_of_mem (CG.circleClassInter_mem_class hCG c i s)).symm
lemma circleEquivParallelClass_def :
    (CG.circleEquivParallelClass hCG c i : CG.circleSet c → CG.ParallelClass i) =
      fun p ↦ CG.mkParallelClass i p.val := rfl
@[simp, grind =] lemma circleEquivParallelClass_apply (p : CG.circleSet c) :
    CG.circleEquivParallelClass hCG c i p = CG.mkParallelClass i p.val := rfl
@[simp, grind =] lemma circleEquivParallelClass_symm_apply (s : CG.ParallelClass i) :
    ((CG.circleEquivParallelClass hCG c i).symm s : P) = CG.circleClassInter hCG c i s := rfl
end CircleEquivParallelClass

section ClassInter
variable (hCG : CG.IsCircleGeometry) {i j : Fin ρ} (hij : i ≠ j)
  (s₁ : CG.ParallelClass i) (s₂ : CG.ParallelClass j)
/-- The unique intersection point of an $i$-th class $s_1$ and a $j$-th class $s_2$ ($i \neq j$). -/
@[expose] noncomputable def classInter : P := (hCG.existsUnique_classInter hij s₁ s₂).choose
lemma classInter_def :
    CG.classInter hCG hij s₁ s₂ = (hCG.existsUnique_classInter hij s₁ s₂).choose := rfl
@[simp] lemma classInter_mem_left : CG.classInter hCG hij s₁ s₂ ∈ s₁.val :=
  (hCG.existsUnique_classInter hij s₁ s₂).choose_spec.1.1
@[simp] lemma classInter_mem_right : CG.classInter hCG hij s₁ s₂ ∈ s₂.val :=
  (hCG.existsUnique_classInter hij s₁ s₂).choose_spec.1.2
end ClassInter
lemma eq_classInter_of_mem (hCG : CG.IsCircleGeometry) {i j : Fin ρ} (hij : i ≠ j)
    {s₁ : CG.ParallelClass i} {s₂ : CG.ParallelClass j} {p : P} (h₁ : p ∈ s₁.val) (h₂ : p ∈ s₂.val)
      :
    p = CG.classInter hCG hij s₁ s₂ :=
  (hCG.existsUnique_classInter hij s₁ s₂).choose_spec.2 p ⟨h₁, h₂⟩
variable {CG}
/-- Distinct points lying on a common circle in a circle geometry are never parallel. -/
theorem IsCircleGeometry.not_parallel_of_mem_circleSet (hCG : CG.IsCircleGeometry) {c : C}
    {p q : P} (hp : p ∈ CG.circleSet c) (hq : q ∈ CG.circleSet c) (hne : p ≠ q) :
    ¬ CG.Parallel p q := fun h ↦ h.elim hne fun ⟨i, hrel⟩ ↦
  hne ((CG.eq_circleClassInter_of_mem hCG hp (hCG.mem_parallelClassOf_self i p)
    (s := CG.mkParallelClass i p)).trans
    (CG.eq_circleClassInter_of_mem hCG hq hrel (s := CG.mkParallelClass i p)).symm)
/-- Any two circles sharing three pairwise distinct points in a circle geometry are equal. -/
theorem IsCircleGeometry.eq_of_three_mem_circleSet (hCG : CG.IsCircleGeometry) {c₁ c₂ : C}
    {p₁ p₂ p₃ : P} (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃)
    (hp₁₁ : p₁ ∈ CG.circleSet c₁) (hp₂₁ : p₂ ∈ CG.circleSet c₁) (hp₃₁ : p₃ ∈ CG.circleSet c₁)
    (hp₁₂ : p₁ ∈ CG.circleSet c₂) (hp₂₂ : p₂ ∈ CG.circleSet c₂) (hp₃₂ : p₃ ∈ CG.circleSet c₂) :
    c₁ = c₂ :=
  (CG.eq_circleOfThree_of_mem hCG (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₂₁ h₁₂)
    (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₃₁ h₁₃)
    (hCG.not_parallel_of_mem_circleSet hp₂₁ hp₃₁ h₂₃) hp₁₁ hp₂₁ hp₃₁).trans
  (CG.eq_circleOfThree_of_mem hCG (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₂₁ h₁₂)
    (hCG.not_parallel_of_mem_circleSet hp₁₁ hp₃₁ h₁₃)
    (hCG.not_parallel_of_mem_circleSet hp₂₁ hp₃₁ h₂₃) hp₁₂ hp₂₂ hp₃₂).symm
/-- In a circle geometry, circles are extensional: `CircleGeometry.circleSet` is injective. -/
theorem IsCircleGeometry.circleSet_injective (hCG : CG.IsCircleGeometry) :
    Function.Injective CG.circleSet := fun c₁ _ h ↦
  let ⟨_, _, _, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c₁
  hCG.eq_of_three_mem_circleSet h₁₂ h₁₃ h₂₃ hp₁ hp₂ hp₃ (h ▸ hp₁) (h ▸ hp₂) (h ▸ hp₃)
/-- For every circle $c$ in a circle geometry, there exists a point $q \in P$ not lying on $c$. -/
theorem IsCircleGeometry.exists_notMem_of_circle (hCG : CG.IsCircleGeometry) (c : C) :
    ∃ q : P, q ∉ CG.circleSet c := by
  obtain ⟨c₀, q₀, hq₀⟩ := hCG.exists_notMem_circleSet
  by_cases hq₀c : q₀ ∈ CG.circleSet c
  · obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c₀
    by_contra! hall
    exact hq₀ (hCG.eq_of_three_mem_circleSet h₁₂ h₁₃ h₂₃ hp₁ hp₂ hp₃
      (hall p₁) (hall p₂) (hall p₃) ▸ hq₀c)
  · exact ⟨q₀, hq₀c⟩
lemma IsCircleGeometry.exists_three_parallelClasses (hCG : CG.IsCircleGeometry) (i : Fin ρ) :
    ∃ s₁ s₂ s₃ : CG.ParallelClass i, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
  obtain ⟨c⟩ := hCG.nonempty_circle; let e := CG.circleEquivParallelClass hCG c i
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ := hCG.exists_three_mem_circleSet c
  exact ⟨e ⟨p₁, hp₁⟩, e ⟨p₂, hp₂⟩, e ⟨p₃, hp₃⟩, fun h ↦ h₁₂ (Subtype.ext_iff.mp (e.injective h)),
    fun h ↦ h₁₃ (Subtype.ext_iff.mp (e.injective h)),
    fun h ↦ h₂₃ (Subtype.ext_iff.mp (e.injective h))⟩
private lemma exists_avoiding_two_of_three {α : Type*} {Q₁ Q₂ : α → Prop}
    (h₁ : ∀ x y, Q₁ x → Q₁ y → x = y) (h₂ : ∀ x y, Q₂ x → Q₂ y → x = y)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ d, ¬ Q₁ d ∧ ¬ Q₂ d := by
  by_cases ha : ¬ Q₁ a ∧ ¬ Q₂ a; · exact ⟨a, ha⟩
  by_cases hb : ¬ Q₁ b ∧ ¬ Q₂ b; · exact ⟨b, hb⟩
  rw [not_and_or, Classical.not_not, Classical.not_not] at ha hb
  refine ⟨c, fun hc₁ ↦ ?_, fun hc₂ ↦ ?_⟩ <;> rcases ha with ha₁ | ha₂ <;>
    rcases hb with hb₁ | hb₂ <;> first
      | exact hab (h₁ a b ha₁ hb₁) | exact hab (h₂ a b ha₂ hb₂)
      | exact hac (h₁ a c ha₁ hc₁) | exact hbc (h₁ b c hb₁ hc₁)
      | exact hac (h₂ a c ha₂ hc₂) | exact hbc (h₂ b c hb₂ hc₂)
lemma IsCircleGeometry.exists_parallelClass_avoiding_two (hCG : CG.IsCircleGeometry) (i : Fin ρ)
    (p q : P) : ∃ s : CG.ParallelClass i, p ∉ s.val ∧ q ∉ s.val := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hCG.exists_three_parallelClasses i
  exact exists_avoiding_two_of_three
    (fun _ _ h₁ h₂ ↦ (hCG.eq_mkParallelClass_of_mem h₁).trans
      (hCG.eq_mkParallelClass_of_mem h₂).symm)
    (fun _ _ h₁ h₂ ↦ (hCG.eq_mkParallelClass_of_mem h₁).trans
      (hCG.eq_mkParallelClass_of_mem h₂).symm) hab hac hbc
/-- Any two non-parallel points in a circle geometry lie on at least one common circle. -/
theorem IsCircleGeometry.exists_circle_of_not_parallel (hCG : CG.IsCircleGeometry) {p q : P}
    (hpq : ¬ CG.Parallel p q) : ∃ c : C, p ∈ CG.circleSet c ∧ q ∈ CG.circleSet c := by
  suffices ∃ r : P, ¬ CG.Parallel p r ∧ ¬ CG.Parallel q r from
    let ⟨r, hpr, hqr⟩ := this
    ⟨CG.circleOfThree hCG hpq hpr hqr, CG.first_mem_circleOfThree hCG hpq hpr hqr,
      CG.second_mem_circleOfThree hCG hpq hpr hqr⟩
  have hρ := hCG.rho_le_two
  rcases (by omega : ρ = 0 ∨ ρ = 1 ∨ ρ = 2) with rfl | rfl | rfl
  · obtain ⟨c₀⟩ := hCG.nonempty_circle; obtain ⟨_, _, _, _, _, _, hab, had, hbd⟩ :=
      hCG.exists_three_mem_circleSet c₀
    obtain ⟨r, hpr, hqr⟩ := exists_avoiding_two_of_three (Q₁ := (p = ·)) (Q₂ := (q = ·))
      (fun _ _ h₁ h₂ ↦ h₁.symm.trans h₂) (fun _ _ h₁ h₂ ↦ h₁.symm.trans h₂) hab had hbd
    exact ⟨r, by simpa [parallel_zero_iff] using hpr, by simpa [parallel_zero_iff] using hqr⟩
  · obtain ⟨s, hps, hqs⟩ := hCG.exists_parallelClass_avoiding_two 0 p q; obtain ⟨r, hr⟩ :=
    s.property
    have hrr : r ∈ s.val := hr ▸ hCG.mem_parallelClassOf_self 0 r
    have hnp {x : P} (hxs : x ∉ s.val) : ¬ CG.Parallel x r := by
      rw [CG.not_parallel_iff]; refine ⟨fun h ↦ hxs (h ▸ hrr), fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0; exact hxs (hr ▸ hCG.rel_symm hi)
    exact ⟨r, hnp hps, hnp hqs⟩
  · obtain ⟨s₀, hp₀, hq₀⟩ := hCG.exists_parallelClass_avoiding_two 0 p q
    obtain ⟨s₁, hp₁, hq₁⟩ := hCG.exists_parallelClass_avoiding_two 1 p q
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    let r := CG.classInter hCG h01 s₀ s₁
    have hr₀ := CG.classInter_mem_left hCG h01 s₀ s₁
    have hr₁ := CG.classInter_mem_right hCG h01 s₀ s₁
    have hnp {x : P} (hx₀ : x ∉ s₀.val) (hx₁ : x ∉ s₁.val) : ¬ CG.Parallel x r := by
      rw [CG.not_parallel_iff]; refine ⟨fun h ↦ hx₀ (h ▸ hr₀), fun i hi ↦ ?_⟩
      fin_cases i
      · exact hx₀ (hCG.mem_parallelClass_of_rel hr₀ (hCG.rel_symm hi))
      · exact hx₁ (hCG.mem_parallelClass_of_rel hr₁ (hCG.rel_symm hi))
    exact ⟨r, hnp hp₀ hp₁, hnp hq₀ hq₁⟩
/-- Intrinsic characterization: $p, q \in P$ are parallel iff $p = q$ or no circle contains both. -/
theorem IsCircleGeometry.parallel_iff_eq_or_forall_not_mem_circleSet (hCG : CG.IsCircleGeometry)
    {p q : P} : CG.Parallel p q ↔ p = q ∨ ∀ c : C, ¬ (p ∈ CG.circleSet c ∧ q ∈ CG.circleSet c) := by
  classical refine ⟨fun hpq ↦ if hne : p = q then Or.inl hne else
    Or.inr fun c ⟨hpc, hqc⟩ ↦ hCG.not_parallel_of_mem_circleSet hpc hqc hne hpq,
    fun h ↦ by_contra fun hnp ↦ h.elim (fun e ↦ hnp (e ▸ CG.parallel_self p)) fun hnoc ↦ ?_⟩
  obtain ⟨c, hp, hq⟩ := hCG.exists_circle_of_not_parallel hnp; exact hnoc c ⟨hp, hq⟩
end CircleGeometry
end CircleGeometryStructural

section CircleGeometryIsomorphisms
namespace CircleGeometry
variable {ρ : ℕ} {P₁ C₁ P₂ C₂ P₃ C₃ : Type*}
/-- Carrier equivalence between two circle geometry structures with $\rho$ parallel relations. -/
@[ext] structure Iso (CG₁ : CircleGeometry ρ P₁ C₁) (CG₂ : CircleGeometry ρ P₂ C₂) where
  /-- The bijection on points. -/
  pointEquiv : P₁ ≃ P₂
  /-- The bijection on circles. -/
  circleEquiv : C₁ ≃ C₂
  /-- The permutation on parallel-relation indices. -/
  relEquiv : Equiv.Perm (Fin ρ)
variable (CG₁ : CircleGeometry ρ P₁ C₁) (CG₂ : CircleGeometry ρ P₂ C₂)
/-- Incidence and parallel-relation preservation and reflection for `CircleGeometry.Iso`. -/
@[expose] def IsIso (f : CG₁.Iso CG₂) : Prop :=
  (∀ (p : P₁) (c : C₁), f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c) ∧
    ∀ (i : Fin ρ) (p q : P₁),
      CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q
lemma isIso_def (f : CG₁.Iso CG₂) : CG₁.IsIso CG₂ f = ((∀ p c,
    f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c) ∧
    ∀ i p q, CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q) := rfl
@[grind =] lemma isIso_iff {f : CG₁.Iso CG₂} : CG₁.IsIso CG₂ f ↔ (∀ p c,
    f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c) ∧
    ∀ i p q, CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q := Iff.rfl
variable {CG₁ CG₂} {CG₃ : CircleGeometry ρ P₃ C₃}
lemma IsIso.mem_circleSet_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (p : P₁) (c : C₁) :
    f.pointEquiv p ∈ CG₂.circleSet (f.circleEquiv c) ↔ p ∈ CG₁.circleSet c := hf.1 p c
lemma IsIso.rel_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (i : Fin ρ) (p q : P₁) :
    CG₂.Rel (f.relEquiv i) (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Rel i p q := hf.2 i p q
variable (CG₁) in
/-- Identity carrier equivalence of a circle geometry incidence structure. -/
@[expose] def Iso.refl : CG₁.Iso CG₁ := ⟨Equiv.refl P₁, Equiv.refl C₁, Equiv.refl (Fin ρ)⟩
variable (CG₁) in
lemma Iso.refl_def : Iso.refl CG₁ = ⟨Equiv.refl P₁, Equiv.refl C₁, Equiv.refl (Fin ρ)⟩ := rfl
@[simp, grind =] lemma Iso.refl_pointEquiv : (Iso.refl CG₁).pointEquiv = Equiv.refl P₁ := rfl
@[simp, grind =] lemma Iso.refl_circleEquiv : (Iso.refl CG₁).circleEquiv = Equiv.refl C₁ := rfl
@[simp, grind =] lemma Iso.refl_relEquiv : (Iso.refl CG₁).relEquiv = Equiv.refl (Fin ρ) := rfl
variable (CG₁) in
/-- The identity carrier equivalence is a circle geometry isomorphism. -/
theorem IsIso.refl : CG₁.IsIso CG₁ (Iso.refl CG₁) := ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩
/-- Inverse carrier equivalence of a circle geometry isomorphism. -/
@[expose] def Iso.symm (f : CG₁.Iso CG₂) : CG₂.Iso CG₁ :=
  ⟨f.pointEquiv.symm, f.circleEquiv.symm, f.relEquiv.symm⟩
lemma Iso.symm_def (f : CG₁.Iso CG₂) :
    f.symm = ⟨f.pointEquiv.symm, f.circleEquiv.symm, f.relEquiv.symm⟩ := rfl
@[simp, grind =] lemma Iso.symm_pointEquiv (f : CG₁.Iso CG₂) :
    f.symm.pointEquiv = f.pointEquiv.symm := rfl
@[simp, grind =] lemma Iso.symm_circleEquiv (f : CG₁.Iso CG₂) :
    f.symm.circleEquiv = f.circleEquiv.symm := rfl
@[simp, grind =] lemma Iso.symm_relEquiv (f : CG₁.Iso CG₂) :
    f.symm.relEquiv = f.relEquiv.symm := rfl
/-- The inverse of a circle geometry isomorphism is a circle geometry isomorphism. -/
theorem IsIso.symm {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) : CG₂.IsIso CG₁ f.symm :=
  ⟨fun p c ↦ by simpa [Iso.symm] using
      (hf.mem_circleSet_iff (f.pointEquiv.symm p) (f.circleEquiv.symm c)).symm,
   fun i p q ↦ by simpa [Iso.symm] using
      (hf.rel_iff (f.relEquiv.symm i) (f.pointEquiv.symm p) (f.pointEquiv.symm q)).symm⟩
/-- Composition of carrier equivalences between circle geometry incidence structures. -/
@[expose] def Iso.trans (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) : CG₁.Iso CG₃ :=
  ⟨f.pointEquiv.trans g.pointEquiv, f.circleEquiv.trans g.circleEquiv,
    f.relEquiv.trans g.relEquiv⟩
lemma Iso.trans_def (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) : f.trans g =
    ⟨f.pointEquiv.trans g.pointEquiv, f.circleEquiv.trans g.circleEquiv,
      f.relEquiv.trans g.relEquiv⟩ := rfl
@[simp, grind =] lemma Iso.trans_pointEquiv (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) :
    (f.trans g).pointEquiv = f.pointEquiv.trans g.pointEquiv := rfl
@[simp, grind =] lemma Iso.trans_circleEquiv (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) :
    (f.trans g).circleEquiv = f.circleEquiv.trans g.circleEquiv := rfl
@[simp, grind =] lemma Iso.trans_relEquiv (f : CG₁.Iso CG₂) (g : CG₂.Iso CG₃) :
    (f.trans g).relEquiv = f.relEquiv.trans g.relEquiv := rfl
/-- The composite of two circle geometry isomorphisms is a circle geometry isomorphism. -/
theorem IsIso.trans {f : CG₁.Iso CG₂} {g : CG₂.Iso CG₃} (hf : CG₁.IsIso CG₂ f)
    (hg : CG₂.IsIso CG₃ g) : CG₁.IsIso CG₃ (f.trans g) :=
  ⟨fun p c ↦ (hg.mem_circleSet_iff _ _).trans (hf.mem_circleSet_iff p c),
   fun i p q ↦ (hg.rel_iff _ _ _).trans (hf.rel_iff i p q)⟩
lemma IsIso.parallel_pointEquiv_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) {p q : P₁} :
    CG₂.Parallel (f.pointEquiv p) (f.pointEquiv q) ↔ CG₁.Parallel p q := by
  simp only [parallel_iff, f.pointEquiv.injective.eq_iff]
  exact or_congr_right ⟨fun ⟨j, hj⟩ ↦ ⟨f.relEquiv.symm j,
      (hf.rel_iff (f.relEquiv.symm j) p q).mp (by simpa using hj)⟩,
    fun ⟨i, hi⟩ ↦ ⟨f.relEquiv i, (hf.rel_iff i p q).mpr hi⟩⟩
/-- Equivalence of parallel classes induced by an isomorphism of circle geometries. -/
@[expose] def IsIso.parallelClassEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (i : Fin ρ) :
    CG₁.ParallelClass i ≃ CG₂.ParallelClass (f.relEquiv i) where
  toFun s := ⟨f.pointEquiv '' s.val, by
    obtain ⟨p, hp⟩ := s.property; rw [hp]; refine ⟨f.pointEquiv p, Set.ext fun q ↦ ?_⟩
    simp only [Set.mem_image, mem_parallelClassOf_iff]
    exact ⟨fun ⟨x, hx, hxq⟩ ↦ hxq ▸ (hf.rel_iff i p x).mpr hx,
      fun hq ↦ ⟨f.pointEquiv.symm q, (hf.rel_iff i p _).mp (by simpa using hq),
        f.pointEquiv.apply_symm_apply q⟩⟩⟩
  invFun s₂ := ⟨f.pointEquiv.symm '' s₂.val, by
    obtain ⟨p₂, hp₂⟩ := s₂.property; rw [hp₂]; refine ⟨f.pointEquiv.symm p₂, Set.ext fun q₁ ↦ ?_⟩
    simp only [Set.mem_image, mem_parallelClassOf_iff]
    exact ⟨fun ⟨y, hy, hyq⟩ ↦ hyq ▸ (hf.rel_iff i _ _).mp (by simpa using hy),
      fun hq ↦ ⟨f.pointEquiv q₁, by simpa using (hf.rel_iff i (f.pointEquiv.symm p₂) q₁).mpr hq,
        f.pointEquiv.symm_apply_apply q₁⟩⟩⟩
  left_inv _ := Subtype.ext (by simp [Set.image_image])
  right_inv _ := Subtype.ext (by simp [Set.image_image])
@[simp, grind =] lemma IsIso.coe_parallelClassEquiv_apply {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    (i : Fin ρ) (s : CG₁.ParallelClass i) :
    (hf.parallelClassEquiv i s).val = f.pointEquiv '' s.val := rfl
@[simp, grind =] lemma IsIso.coe_parallelClassEquiv_symm_apply {f : CG₁.Iso CG₂}
    (hf : CG₁.IsIso CG₂ f) (i : Fin ρ) (s₂ : CG₂.ParallelClass (f.relEquiv i)) :
    ((hf.parallelClassEquiv i).symm s₂).val = f.pointEquiv.symm '' s₂.val := rfl
lemma IsIso.mem_parallelClassEquiv_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (i : Fin ρ)
    (s : CG₁.ParallelClass i) (p : P₁) :
    f.pointEquiv p ∈ (hf.parallelClassEquiv i s).val ↔ p ∈ s.val :=
      f.pointEquiv.injective.mem_set_image
lemma IsIso.circleSet_inter_eq_singleton_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    (c₁ c₂ : C₁) (p : P₁) :
    CG₂.circleSet (f.circleEquiv c₁) ∩ CG₂.circleSet (f.circleEquiv c₂) = {f.pointEquiv p} ↔
      CG₁.circleSet c₁ ∩ CG₁.circleSet c₂ = {p} := by
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun h x ↦ ⟨fun ⟨hx₁, hx₂⟩ ↦ f.pointEquiv.injective ((h (f.pointEquiv x)).mp
      ⟨(hf.mem_circleSet_iff x c₁).mpr hx₁, (hf.mem_circleSet_iff x c₂).mpr hx₂⟩),
    fun hx ↦ hx ▸ ⟨(hf.mem_circleSet_iff p c₁).mp ((h _).mpr rfl).1,
      (hf.mem_circleSet_iff p c₂).mp ((h _).mpr rfl).2⟩⟩,
    fun h y ↦ ⟨fun ⟨hy₁, hy₂⟩ ↦ f.pointEquiv.symm_apply_eq.mp ((h (f.pointEquiv.symm y)).mp
      ⟨(hf.mem_circleSet_iff _ c₁).mp (by simpa using hy₁),
       (hf.mem_circleSet_iff _ c₂).mp (by simpa using hy₂)⟩),
    fun hy ↦ hy ▸ ⟨(hf.mem_circleSet_iff p c₁).mpr ((h p).mpr rfl).1,
      (hf.mem_circleSet_iff p c₂).mpr ((h p).mpr rfl).2⟩⟩⟩
/-- Circle tangency at a point is preserved and reflected by circle geometry isomorphisms. -/
theorem IsIso.tangentAt_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (c₁ c₂ : C₁) (p : P₁) :
    CG₂.TangentAt (f.circleEquiv c₁) (f.circleEquiv c₂) (f.pointEquiv p) ↔
      CG₁.TangentAt c₁ c₂ p :=
  and_congr (hf.mem_circleSet_iff p c₁)
    (and_congr (hf.mem_circleSet_iff p c₂) (hf.circleSet_inter_eq_singleton_iff c₁ c₂ p))
/-- Circle disjointness is preserved and reflected by circle geometry isomorphisms. -/
theorem IsIso.disjoint_circleSet_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) (c₁ c₂ : C₁) :
    CG₂.circleSet (f.circleEquiv c₁) ∩ CG₂.circleSet (f.circleEquiv c₂) = ∅ ↔
      CG₁.circleSet c₁ ∩ CG₁.circleSet c₂ = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
  exact ⟨fun h x ⟨hx₁, hx₂⟩ ↦ h (f.pointEquiv x)
      ⟨(hf.mem_circleSet_iff x c₁).mpr hx₁, (hf.mem_circleSet_iff x c₂).mpr hx₂⟩,
    fun h y ⟨hy₁, hy₂⟩ ↦ h (f.pointEquiv.symm y)
      ⟨(hf.mem_circleSet_iff _ c₁).mp (by simpa using hy₁),
       (hf.mem_circleSet_iff _ c₂).mp (by simpa using hy₂)⟩⟩
lemma IsIso.isCircleGeometry_of_isIso {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    (hCG₁ : CG₁.IsCircleGeometry) : CG₂.IsCircleGeometry := by
  let hfs := hf.symm; have hc (p : P₂) (c : C₂) := (hfs.mem_circleSet_iff p c).symm
  have hnp {p q : P₂} (h : ¬ CG₂.Parallel p q) := mt hfs.parallel_pointEquiv_iff.mp h
  obtain ⟨c₀, q₀, hq₀⟩ := hCG₁.exists_notMem_circleSet
  refine ⟨hCG₁.rho_le_two, fun i ↦ ?_,
    fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ (f.circleEquiv.existsUnique_congr' fun c ↦
      and_congr (hfs.mem_circleSet_iff p₁ c)
        (and_congr (hfs.mem_circleSet_iff p₂ c) (hfs.mem_circleSet_iff p₃ c))).mp
      (hCG₁.existsUnique_circle (hnp h₁₂) (hnp h₁₃) (hnp h₂₃)),
    fun {c p q} hpc hpq hqc ↦ (f.circleEquiv.existsUnique_congr' fun c' ↦
      and_congr (hfs.mem_circleSet_iff p c')
        (and_congr (hfs.mem_circleSet_iff q c') (hfs.circleSet_inter_eq_singleton_iff c' c p))).mp
      (hCG₁.existsUnique_tangentCircle ((hc p c).mp hpc) (hnp hpq) (mt (hc q c).mpr hqc)),
    fun c i s ↦ (f.pointEquiv.existsUnique_congr' fun p ↦
      and_congr (hfs.mem_circleSet_iff p c) (hfs.mem_parallelClassEquiv_iff i s p)).mp
      (hCG₁.existsUnique_circleClassInter (f.circleEquiv.symm c) (f.relEquiv.symm i)
        (hfs.parallelClassEquiv i s)),
    fun {i j} hij s₁ s₂ ↦ (f.pointEquiv.existsUnique_congr' fun p ↦
      and_congr (hfs.mem_parallelClassEquiv_iff i s₁ p)
        (hfs.mem_parallelClassEquiv_iff j s₂ p)).mp
      (hCG₁.existsUnique_classInter (f.relEquiv.symm.injective.ne hij)
        (hfs.parallelClassEquiv i s₁) (hfs.parallelClassEquiv j s₂)),
    fun c ↦ ?_, ⟨f.circleEquiv c₀, f.pointEquiv q₀, mt (hf.mem_circleSet_iff q₀ c₀).mp hq₀⟩⟩
  · have heq := hCG₁.equivalence_rel (f.relEquiv.symm i)
    exact ⟨fun p ↦ (hfs.rel_iff i p p).mp (heq.refl _),
      fun hpq ↦ (hfs.rel_iff i _ _).mp (heq.symm ((hfs.rel_iff i _ _).mpr hpq)),
      fun hpq hqr ↦ (hfs.rel_iff i _ _).mp
        (heq.trans ((hfs.rel_iff i _ _).mpr hpq) ((hfs.rel_iff i _ _).mpr hqr))⟩
  · obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
      hCG₁.exists_three_mem_circleSet (f.circleEquiv.symm c)
    exact ⟨f.pointEquiv p₁, f.pointEquiv p₂, f.pointEquiv p₃,
      (hc _ _).mpr (by simpa using hp₁), (hc _ _).mpr (by simpa using hp₂),
      (hc _ _).mpr (by simpa using hp₃), f.pointEquiv.injective.ne h₁₂,
      f.pointEquiv.injective.ne h₁₃, f.pointEquiv.injective.ne h₂₃⟩
/-- Being an intersecting family of circles is preserved and reflected by isomorphisms. -/
theorem IsIso.isIntersectingFamily_image_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f)
    {F : Set C₁} : CG₂.IsIntersectingFamily (f.circleEquiv '' F) ↔ CG₁.IsIntersectingFamily F := by
  refine ⟨fun h c₁ hc₁ c₂ hc₂ ↦ ?_, ?_⟩
  · obtain ⟨q, hq₁, hq₂⟩ := h (Set.mem_image_of_mem _ hc₁) (Set.mem_image_of_mem _ hc₂)
    exact ⟨f.pointEquiv.symm q, (hf.mem_circleSet_iff _ c₁).mp (by simpa using hq₁),
      (hf.mem_circleSet_iff _ c₂).mp (by simpa using hq₂)⟩
  · rintro h _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩; obtain ⟨p, hp₁, hp₂⟩ := h hc₁ hc₂
    exact ⟨f.pointEquiv p, (hf.mem_circleSet_iff p c₁).mpr hp₁, (hf.mem_circleSet_iff p c₂).mpr hp₂⟩
/-- Being a circle geometry is invariant under circle geometry isomorphisms. -/
theorem IsIso.isCircleGeometry_iff {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.IsCircleGeometry ↔ CG₂.IsCircleGeometry :=
  ⟨hf.isCircleGeometry_of_isIso, hf.symm.isCircleGeometry_of_isIso⟩
variable (CG₁) in
/-- A carrier automorphism of a circle geometry incidence structure is a self-equivalence. -/
@[ext] structure Aut extends CG₁.Iso CG₁
namespace Aut
/-- Group structure on `CircleGeometry.Aut`, where $g \cdot h$ acts as $g$ after $h$. -/
instance instGroup : Group CG₁.Aut where
  one := ⟨Iso.refl CG₁⟩; mul g h := ⟨h.toIso.trans g.toIso⟩; inv g := ⟨g.toIso.symm⟩
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel g := Aut.ext (Equiv.ext g.pointEquiv.symm_apply_apply)
    (Equiv.ext g.circleEquiv.symm_apply_apply) (Equiv.ext g.relEquiv.symm_apply_apply)
@[simp, grind =] lemma mul_pointEquiv_apply (g h : CG₁.Aut) (p : P₁) :
    (g * h).pointEquiv p = g.pointEquiv (h.pointEquiv p) := rfl
@[simp, grind =] lemma mul_circleEquiv_apply (g h : CG₁.Aut) (c : C₁) :
    (g * h).circleEquiv c = g.circleEquiv (h.circleEquiv c) := rfl
@[simp, grind =] lemma mul_relEquiv_apply (g h : CG₁.Aut) (i : Fin ρ) :
    (g * h).relEquiv i = g.relEquiv (h.relEquiv i) := rfl
end Aut
/-- Conjugation by `CircleGeometry.Iso` induces a group isomorphism on `CircleGeometry.Aut`. -/
@[expose] def Iso.autMulEquiv (f : CG₁.Iso CG₂) : CG₁.Aut ≃* CG₂.Aut :=
  ⟨⟨fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩, fun h ↦ ⟨(f.trans h.toIso).trans f.symm⟩,
    fun g ↦ by ext x <;> simp, fun h ↦ by ext x <;> simp⟩, fun g₁ g₂ ↦ by ext x <;> simp⟩
lemma Iso.autMulEquiv_def (f : CG₁.Iso CG₂) :
    (f.autMulEquiv : CG₁.Aut → CG₂.Aut) = fun g ↦ ⟨(f.symm.trans g.toIso).trans f⟩ := rfl
@[simp, grind =] lemma Iso.autMulEquiv_toIso (f : CG₁.Iso CG₂) (g : CG₁.Aut) :
    (f.autMulEquiv g).toIso = (f.symm.trans g.toIso).trans f := rfl
@[simp, grind =] lemma Iso.autMulEquiv_symm_apply (f : CG₁.Iso CG₂) (h : CG₂.Aut) :
    f.autMulEquiv.symm h = f.symm.autMulEquiv h := rfl
variable (CG₁) in
/-- Subgroup of incidence-preserving automorphisms inside `CircleGeometry.Aut`. -/
@[expose] def autSubgroup : Subgroup CG₁.Aut :=
  ⟨⟨⟨{ g : CG₁.Aut | CG₁.IsIso CG₁ g.toIso }, fun {_ _} hg hh ↦ hh.trans hg⟩, IsIso.refl CG₁⟩,
    fun {_} hg ↦ hg.symm⟩
variable (CG₁) in
lemma autSubgroup_def : (CG₁.autSubgroup : Set CG₁.Aut) = { g | CG₁.IsIso CG₁ g.toIso } := rfl
@[simp, grind =] lemma mem_autSubgroup_iff {g : CG₁.Aut} :
    g ∈ CG₁.autSubgroup ↔ CG₁.IsIso CG₁ g.toIso := Iff.rfl
lemma Iso.autMulEquiv_mem_autSubgroup {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) {g : CG₁.Aut}
    (hg : g ∈ CG₁.autSubgroup) : f.autMulEquiv g ∈ CG₂.autSubgroup := (hf.symm.trans hg).trans hf
/-- Conjugation by an isomorphism of circle geometries induces an isomorphism on `autSubgroup`. -/
@[expose] def Iso.autSubgroupMulEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.autSubgroup ≃* CG₂.autSubgroup :=
  ⟨⟨fun g ↦ ⟨f.autMulEquiv g.val, f.autMulEquiv_mem_autSubgroup hf g.property⟩,
    fun h ↦ ⟨f.symm.autMulEquiv h.val, f.symm.autMulEquiv_mem_autSubgroup hf.symm h.property⟩,
    fun g ↦ Subtype.ext (f.autMulEquiv.symm_apply_apply g.val),
    fun h ↦ Subtype.ext (f.autMulEquiv.apply_symm_apply h.val)⟩,
   fun g₁ g₂ ↦ Subtype.ext (f.autMulEquiv.map_mul g₁.val g₂.val)⟩
lemma Iso.autSubgroupMulEquiv_def {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.autSubgroupMulEquiv hf : CG₁.autSubgroup → CG₂.autSubgroup) =
      fun g ↦ ⟨f.autMulEquiv g.val, f.autMulEquiv_mem_autSubgroup hf g.property⟩ := rfl
@[simp, grind =] lemma Iso.autSubgroupMulEquiv_coe_apply {f : CG₁.Iso CG₂}
    (hf : CG₁.IsIso CG₂ f) (g : CG₁.autSubgroup) :
    (f.autSubgroupMulEquiv hf g : CG₂.Aut) = f.autMulEquiv g.val := rfl
@[simp, grind =] lemma Iso.autSubgroupMulEquiv_symm_coe_apply {f : CG₁.Iso CG₂}
    (hf : CG₁.IsIso CG₂ f) (h : CG₂.autSubgroup) :
    ((f.autSubgroupMulEquiv hf).symm h : CG₁.Aut) = f.symm.autMulEquiv h.val := rfl
end CircleGeometry
end CircleGeometryIsomorphisms

section CircleGeometryLaguerreEquivalence
namespace LaguerrePlane
variable {P L C : Type*}
/-- Canonical $\rho = 1$ circle geometry associated to a `LaguerrePlane` via collinearity. -/
@[expose] def toCircleGeometry (LP : LaguerrePlane P L C) : CircleGeometry 1 P C :=
  ⟨LP.circleSet, fun _ ↦ { pq : P × P | LP.Collinear pq.1 pq.2 }⟩
lemma toCircleGeometry_def (LP : LaguerrePlane P L C) :
    LP.toCircleGeometry = ⟨LP.circleSet, fun _ ↦ { pq : P × P | LP.Collinear pq.1 pq.2 }⟩ := rfl
@[simp, grind =] lemma toCircleGeometry_circleSet (LP : LaguerrePlane P L C) :
    LP.toCircleGeometry.circleSet = LP.circleSet := rfl
@[grind =] lemma toCircleGeometry_tangentAt_iff (LP : LaguerrePlane P L C) {c₁ c₂ : C} {p : P} :
    LP.toCircleGeometry.TangentAt c₁ c₂ p ↔ LP.TangentAt c₁ c₂ p := Iff.rfl
@[simp, grind =] lemma mem_toCircleGeometry_parallelRel_iff (LP : LaguerrePlane P L C)
    (i : Fin 1) (pq : P × P) :
    pq ∈ LP.toCircleGeometry.parallelRel i ↔ LP.Collinear pq.1 pq.2 := Iff.rfl
lemma toCircleGeometry_rel_iff (LP : LaguerrePlane P L C) (i : Fin 1) (p q : P) :
    LP.toCircleGeometry.Rel i p q ↔ LP.Collinear p q := Iff.rfl
lemma toCircleGeometry_parallel_iff {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane)
    {p q : P} : LP.toCircleGeometry.Parallel p q ↔ LP.Collinear p q :=
  ⟨fun | Or.inl rfl => LP.collinear_self hLP p | Or.inr ⟨_, h⟩ => h, fun h ↦ Or.inr ⟨0, h⟩⟩
lemma exists_lineSet_eq_parallelClassOf {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) (l : L) :
    ∃ p : P, LP.lineSet l = LP.toCircleGeometry.parallelClassOf 0 p := by
  obtain ⟨c₀⟩ := LP.nonempty_circle hLP
  refine ⟨LP.circleLineInter hLP c₀ l, Set.ext fun q ↦ ?_⟩
  simp only [CircleGeometry.mem_parallelClassOf_iff, toCircleGeometry_rel_iff,
    LP.collinear_iff_lineOf_eq hLP, LP.lineOf_circleLineInter hLP c₀ l,
    LP.mem_lineSet_iff_lineOf_eq hLP, eq_comm]
/-- Bijection between lines of a `LaguerrePlane` and parallel classes of `toCircleGeometry`. -/
@[expose] noncomputable def lineEquivParallelClass {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) : L ≃ LP.toCircleGeometry.ParallelClass 0 where
  toFun l := ⟨LP.lineSet l, exists_lineSet_eq_parallelClassOf hLP l⟩
  invFun s := LP.lineOf hLP s.property.choose
  left_inv l := by
    let p₀ := (exists_lineSet_eq_parallelClassOf hLP l).choose
    have hp₀ : LP.lineSet l = LP.toCircleGeometry.parallelClassOf 0 p₀ :=
      (exists_lineSet_eq_parallelClassOf hLP l).choose_spec
    exact LP.lineOf_eq_of_mem hLP (by rw [hp₀]; exact LP.collinear_self hLP p₀)
  right_inv s := Subtype.ext ((Set.ext fun q ↦ by
    simp only [LP.mem_lineSet_iff_lineOf_eq hLP, CircleGeometry.mem_parallelClassOf_iff,
      toCircleGeometry_rel_iff, LP.collinear_iff_lineOf_eq hLP, eq_comm]).trans
    s.property.choose_spec.symm)
@[simp, grind =] lemma coe_lineEquivParallelClass_apply {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) (l : L) : (LP.lineEquivParallelClass hLP l).val = LP.lineSet l := rfl
@[simp, grind =] lemma lineEquivParallelClass_symm_apply {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) (s : LP.toCircleGeometry.ParallelClass 0) :
    (LP.lineEquivParallelClass hLP).symm s = LP.lineOf hLP s.property.choose := rfl
/-- Every `LaguerrePlane` satisfying `IsLaguerrePlane` yields a $\rho = 1$ circle geometry. -/
theorem isCircleGeometry_toCircleGeometry {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) : LP.toCircleGeometry.IsCircleGeometry := by
  refine ⟨by decide, fun _ ↦ ⟨LP.collinear_self hLP, fun h ↦ h.symm,
      fun h₁ h₂ ↦ Collinear.trans LP hLP h₁ h₂⟩,
    fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_, fun {c p q} hpc hpq hqc ↦ ?_, fun c i s ↦ ?_,
    fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun c ↦ hLP.exists_three_mem_circleSet c, LP.exists_notMem_circleSet hLP⟩
  · exact LP.existsUnique_circle_of_not_collinear hLP
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp h₁₂)
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp h₁₃)
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp h₂₃)
  · exact LP.existsUnique_tangentCircle_of_not_collinear hLP hpc
      ((LP.toCircleGeometry_parallel_iff hLP).not.mp hpq) hqc
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    have hs : s.val = LP.lineSet ((LP.lineEquivParallelClass hLP).symm s) :=
      (congrArg Subtype.val ((LP.lineEquivParallelClass hLP).apply_symm_apply s)).symm
    rw [hs]; exact LP.existsUnique_inter hLP c _
/-- Every `LaguerrePlane` yields a structure satisfying `CircleGeometry.IsLaguerrePlane`. -/
theorem isLaguerrePlane_toCircleGeometry {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane) :
    LP.toCircleGeometry.IsLaguerrePlane := ⟨LP.isCircleGeometry_toCircleGeometry hLP, rfl⟩
end LaguerrePlane
namespace CircleGeometry
variable {P C : Type*}
/-- Canonical `LaguerrePlane` associated to a $\rho = 1$ `CircleGeometry`. -/
@[expose] def toLaguerrePlane (CG : CircleGeometry 1 P C) :
    LaguerrePlane P (CG.ParallelClass 0) C :=
  ⟨fun s ↦ s.val, CG.circleSet⟩
lemma toLaguerrePlane_def (CG : CircleGeometry 1 P C) :
    CG.toLaguerrePlane = ⟨fun s ↦ s.val, CG.circleSet⟩ := rfl
@[simp, grind =] lemma toLaguerrePlane_lineSet (CG : CircleGeometry 1 P C)
    (s : CG.ParallelClass 0) : CG.toLaguerrePlane.lineSet s = s.val := rfl
@[simp, grind =] lemma toLaguerrePlane_circleSet (CG : CircleGeometry 1 P C) :
    CG.toLaguerrePlane.circleSet = CG.circleSet := rfl
@[grind =] lemma toLaguerrePlane_tangentAt_iff (CG₁ : CircleGeometry 1 P C) {c₁ c₂ : C} {p : P} :
    CG₁.toLaguerrePlane.TangentAt c₁ c₂ p ↔ CG₁.TangentAt c₁ c₂ p := Iff.rfl
/-- Every $\rho = 1$ circle geometry yields a `LaguerrePlane` satisfying `IsLaguerrePlane`. -/
theorem isLaguerrePlane_toLaguerrePlane {CG : CircleGeometry 1 P C} (hCG : CG.IsCircleGeometry) :
    CG.toLaguerrePlane.IsLaguerrePlane := by
  have hcol {p q : P} :
      (∀ s : CG.ParallelClass 0, ¬ (p ∈ s.val ∧ q ∈ s.val)) ↔ ¬ CG.Parallel p q := by
    rw [hCG.parallel_iff_exists_rel le_rfl]
    refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h s ⟨hps, hqs⟩ ↦ h ⟨0, ?_⟩⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      exact h (CG.mkParallelClass 0 p) ⟨hCG.mem_parallelClassOf_self 0 p, hi⟩
    · rwa [hCG.eq_mkParallelClass_of_mem hps] at hqs
  exact ⟨fun p ↦ hCG.existsUnique_parallelClass 0 p,
    fun c s ↦ hCG.existsUnique_circleClassInter c 0 s,
    fun {_ _ _} h₁₂ h₁₃ h₂₃ ↦ hCG.existsUnique_circle (hcol.mp h₁₂) (hcol.mp h₁₃) (hcol.mp h₂₃),
    fun {_ _ _} hpc hpq hqc ↦ hCG.existsUnique_tangentCircle hpc (hcol.mp hpq) hqc,
    hCG.exists_notMem_circleSet, hCG.exists_three_parallelClasses 0⟩
/-- Round-trip identity: converting a $\rho = 1$ circle geometry to `LaguerrePlane` and back. -/
theorem toLaguerrePlane_toCircleGeometry {CG : CircleGeometry 1 P C} (hCG : CG.IsCircleGeometry) :
    CG.toLaguerrePlane.toCircleGeometry = CG := by
  refine CircleGeometry.ext rfl (funext fun i ↦ ?_)
  obtain rfl : i = 0 := Subsingleton.elim i 0
  ext ⟨p, q⟩
  simp only [LaguerrePlane.mem_toCircleGeometry_parallelRel_iff, LaguerrePlane.collinear_iff,
    toLaguerrePlane_lineSet, ← CG.rel_iff]
  exact ⟨fun ⟨s, hp, hq⟩ ↦ by rwa [hCG.eq_mkParallelClass_of_mem hp] at hq,
    fun hpq ↦ ⟨CG.mkParallelClass 0 p, hCG.mem_parallelClassOf_self 0 p, hpq⟩⟩
end CircleGeometry
end CircleGeometryLaguerreEquivalence

section CircleGeometryLaguerreIsoEquivalence
namespace LaguerrePlane
variable {P L C P₁ L₁ C₁ P₂ L₂ C₂ : Type*}
/-- Canonical isomorphism from $\mathcal{L}$ to `LP.toCircleGeometry.toLaguerrePlane`. -/
@[expose] noncomputable def isoToCircleGeometryToLaguerrePlane {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) : LP.Iso LP.toCircleGeometry.toLaguerrePlane :=
  ⟨Equiv.refl P, LP.lineEquivParallelClass hLP, Equiv.refl C⟩
lemma isoToCircleGeometryToLaguerrePlane_def {LP : LaguerrePlane P L C} (hLP : LP.IsLaguerrePlane) :
    LP.isoToCircleGeometryToLaguerrePlane hLP =
      ⟨Equiv.refl P, LP.lineEquivParallelClass hLP, Equiv.refl C⟩ := rfl
@[simp, grind =] lemma isoToCircleGeometryToLaguerrePlane_pointEquiv {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    (LP.isoToCircleGeometryToLaguerrePlane hLP).pointEquiv = Equiv.refl P := rfl
@[simp, grind =] lemma isoToCircleGeometryToLaguerrePlane_lineEquiv {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    (LP.isoToCircleGeometryToLaguerrePlane hLP).lineEquiv = LP.lineEquivParallelClass hLP := rfl
@[simp, grind =] lemma isoToCircleGeometryToLaguerrePlane_circleEquiv {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    (LP.isoToCircleGeometryToLaguerrePlane hLP).circleEquiv = Equiv.refl C := rfl
/-- `LaguerrePlane.isoToCircleGeometryToLaguerrePlane` is a `LaguerrePlane.IsIso` isomorphism. -/
theorem isIso_isoToCircleGeometryToLaguerrePlane {LP : LaguerrePlane P L C}
    (hLP : LP.IsLaguerrePlane) :
    LP.IsIso LP.toCircleGeometry.toLaguerrePlane (LP.isoToCircleGeometryToLaguerrePlane hLP) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
/-- Carrier equivalence induced on `LaguerrePlane.toCircleGeometry` by `LaguerrePlane.Iso`. -/
@[expose] def Iso.toCircleGeometry {LP₁ : LaguerrePlane P₁ L₁ C₁} {LP₂ : LaguerrePlane P₂ L₂ C₂}
    (f : LP₁.Iso LP₂) : LP₁.toCircleGeometry.Iso LP₂.toCircleGeometry :=
  ⟨f.pointEquiv, f.circleEquiv, Equiv.refl (Fin 1)⟩
lemma Iso.toCircleGeometry_def {LP₁ : LaguerrePlane P₁ L₁ C₁} {LP₂ : LaguerrePlane P₂ L₂ C₂}
    (f : LP₁.Iso LP₂) : f.toCircleGeometry = ⟨f.pointEquiv, f.circleEquiv, Equiv.refl (Fin 1)⟩ :=
  rfl
@[simp, grind =] lemma Iso.toCircleGeometry_pointEquiv {LP₁ : LaguerrePlane P₁ L₁ C₁}
    {LP₂ : LaguerrePlane P₂ L₂ C₂} (f : LP₁.Iso LP₂) :
    f.toCircleGeometry.pointEquiv = f.pointEquiv := rfl
@[simp, grind =] lemma Iso.toCircleGeometry_circleEquiv {LP₁ : LaguerrePlane P₁ L₁ C₁}
    {LP₂ : LaguerrePlane P₂ L₂ C₂} (f : LP₁.Iso LP₂) :
    f.toCircleGeometry.circleEquiv = f.circleEquiv := rfl
@[simp, grind =] lemma Iso.toCircleGeometry_relEquiv {LP₁ : LaguerrePlane P₁ L₁ C₁}
    {LP₂ : LaguerrePlane P₂ L₂ C₂} (f : LP₁.Iso LP₂) :
    f.toCircleGeometry.relEquiv = Equiv.refl (Fin 1) := rfl
/-- Any `LaguerrePlane` isomorphism induces an isomorphism on `toCircleGeometry`. -/
theorem IsIso.toCircleGeometry {LP₁ : LaguerrePlane P₁ L₁ C₁} {LP₂ : LaguerrePlane P₂ L₂ C₂}
    {f : LP₁.Iso LP₂} (hf : LP₁.IsIso LP₂ f) :
    LP₁.toCircleGeometry.IsIso LP₂.toCircleGeometry f.toCircleGeometry :=
  ⟨hf.mem_circleSet_iff, fun _ _ _ ↦ hf.collinear_pointEquiv_iff⟩
end LaguerrePlane
namespace CircleGeometry
variable {P₁ C₁ P₂ C₂ : Type*} {CG₁ : CircleGeometry 1 P₁ C₁} {CG₂ : CircleGeometry 1 P₂ C₂}
/-- Carrier equivalence induced on `CircleGeometry.toLaguerrePlane` by `CircleGeometry.IsIso`. -/
@[expose] def Iso.toLaguerrePlane {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.toLaguerrePlane.Iso CG₂.toLaguerrePlane where
  pointEquiv := f.pointEquiv
  lineEquiv :=
    { toFun := fun s ↦ ⟨f.pointEquiv '' s.val, by
        have h0 : f.relEquiv 0 = 0 := Subsingleton.elim _ 0
        simpa [h0] using (hf.parallelClassEquiv 0 s).property⟩
      invFun := fun s₂ ↦ ⟨f.pointEquiv.symm '' s₂.val, by
        have h0 : f.relEquiv.symm 0 = 0 := Subsingleton.elim _ 0
        obtain ⟨p₂, hp₂⟩ := (hf.symm.parallelClassEquiv 0 s₂).property
        rw [IsIso.coe_parallelClassEquiv_apply, Iso.symm_pointEquiv] at hp₂
        exact ⟨p₂, by simpa [h0] using hp₂⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [Set.image_image])
      right_inv := fun _ ↦ Subtype.ext (by simp [Set.image_image]) }
  circleEquiv := f.circleEquiv
lemma Iso.toLaguerrePlane_def {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.toLaguerrePlane hf).pointEquiv = f.pointEquiv ∧
      (f.toLaguerrePlane hf).circleEquiv = f.circleEquiv := ⟨rfl, rfl⟩
@[simp, grind =] lemma Iso.toLaguerrePlane_pointEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.toLaguerrePlane hf).pointEquiv = f.pointEquiv := rfl
@[simp, grind =] lemma Iso.toLaguerrePlane_circleEquiv {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    (f.toLaguerrePlane hf).circleEquiv = f.circleEquiv := rfl
/-- Any $\rho = 1$ `CircleGeometry` isomorphism induces an isomorphism on `toLaguerrePlane`. -/
theorem IsIso.toLaguerrePlane {f : CG₁.Iso CG₂} (hf : CG₁.IsIso CG₂ f) :
    CG₁.toLaguerrePlane.IsIso CG₂.toLaguerrePlane (f.toLaguerrePlane hf) :=
  ⟨fun _ _ ↦ f.pointEquiv.injective.mem_set_image, hf.mem_circleSet_iff⟩
end CircleGeometry
end CircleGeometryLaguerreIsoEquivalence

section CircleGeometryOrderTwoModels
namespace CircleGeometry
/-- Circle carrier of $\mathrm{CM}(0, 2)$: $3$-element subsets of $\{0, 1, 2, 3, 4\}$. -/
abbrev MobiusTwoCircle : Type := { s : Finset (Fin 5) // s.card = 3 }
/-- Canonical Möbius plane of order $2$ ($\mathrm{CM}(0, 2)$) on $5$ points. -/
@[expose] def mobiusOrderTwo : CircleGeometry 0 (Fin 5) MobiusTwoCircle :=
  ⟨fun c ↦ (c.val : Set (Fin 5)), Fin.elim0⟩
lemma mobiusOrderTwo_def :
    mobiusOrderTwo = ⟨fun c : MobiusTwoCircle ↦ (c.val : Set (Fin 5)), Fin.elim0⟩ := rfl
@[simp, grind =] lemma mem_mobiusOrderTwo_circleSet {c : MobiusTwoCircle} {p : Fin 5} :
    p ∈ mobiusOrderTwo.circleSet c ↔ p ∈ c.val := Iff.rfl
/-- `CircleGeometry.mobiusOrderTwo` satisfies `CircleGeometry.IsCircleGeometry`. -/
theorem isCircleGeometry_mobiusOrderTwo : mobiusOrderTwo.IsCircleGeometry := by
  refine ⟨by decide, fun i ↦ Fin.elim0 i, fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_,
    fun {c p q} hpc _ hqc ↦ ?_, fun _ i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i,
    fun c ↦ ?_, ⟨⟨{0, 1, 2}, by decide⟩, 3, by simp⟩⟩
  · rw [parallel_zero_iff] at h₁₂ h₁₃ h₂₃; let s : Finset (Fin 5) := {p₁, p₂, p₃}
    have hc : s.card = 3 := by rw [Finset.card_insert_of_notMem (by simp [h₁₂, h₁₃]),
      Finset.card_insert_of_notMem (by simp [h₂₃]), Finset.card_singleton]
    refine ⟨⟨s, hc⟩, by simp [s], fun c' ⟨hp₁, hp₂, hp₃⟩ ↦ Subtype.ext
      (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [c'.property, hc])).symm⟩
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hp₁
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact hp₂
    exact Finset.mem_singleton.mp hx ▸ hp₃
  · rw [mem_mobiusOrderTwo_circleSet] at hpc hqc
    let s' : Finset (Fin 5) := insert p (Finset.univ \ c.val)
    have hc' : s'.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hpc]), Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, c.property]
    refine ⟨⟨s', hc'⟩, ⟨by simp [s'], by simp [s', hqc], ?_⟩, fun c' ⟨_, _, hi⟩ ↦ Subtype.ext ?_⟩
    · ext x; simp only [mem_mobiusOrderTwo_circleSet, Set.mem_inter_iff, Set.mem_singleton_iff, s',
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx₁, hx₂⟩ ↦ hx₁.resolve_right (· hx₂), by rintro rfl; exact ⟨Or.inl rfl, hpc⟩⟩
    · refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hc', c'.property])
      simp only [s', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxc : x ∈ c.val
      · have hmem : x ∈ mobiusOrderTwo.circleSet c' ∩ mobiusOrderTwo.circleSet c := ⟨hx, hxc⟩
        rw [hi, Set.mem_singleton_iff] at hmem; exact Or.inl hmem
      · exact Or.inr hxc
  · obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card.mp (by rw [c.property]; decide)
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩
/-- `CircleGeometry.mobiusOrderTwo` is a Möbius plane (`CircleGeometry.IsMobiusPlane`). -/
theorem isMobiusPlane_mobiusOrderTwo : mobiusOrderTwo.IsMobiusPlane :=
  ⟨isCircleGeometry_mobiusOrderTwo, rfl⟩
theorem not_isLaguerrePlane_mobiusOrderTwo : ¬ mobiusOrderTwo.IsLaguerrePlane :=
  fun ⟨_, h⟩ ↦ absurd h (by decide)
theorem not_isMinkowskiPlane_mobiusOrderTwo : ¬ mobiusOrderTwo.IsMinkowskiPlane :=
  fun ⟨_, h⟩ ↦ absurd h (by decide)
/-- Degenerate $\rho = 0$ incidence structure on $5$ points with a single universal block. -/
@[expose] def univCircleMobius : CircleGeometry 0 (Fin 5) Unit := ⟨fun _ ↦ Set.univ, Fin.elim0⟩
lemma univCircleMobius_def : univCircleMobius = ⟨fun _ : Unit ↦ Set.univ, Fin.elim0⟩ := rfl
@[simp, grind =] lemma univCircleMobius_circleSet (u : Unit) :
    univCircleMobius.circleSet u = Set.univ := rfl
theorem not_isCircleGeometry_univCircleMobius : ¬ univCircleMobius.IsCircleGeometry :=
  fun h ↦ let ⟨_, _, hq⟩ := h.exists_notMem_circleSet; hq trivial
/-- Canonical Laguerre plane of order $2$ ($\mathrm{CM}(1, 2)$) on $\{0, 1, 2\} \times \{0, 1\}$. -/
@[expose] def laguerreOrderTwo : CircleGeometry 1 (Fin 3 × Bool) (Fin 3 → Bool) :=
  LaguerrePlane.orderTwoLaguerrePlane.toCircleGeometry
lemma laguerreOrderTwo_def :
    laguerreOrderTwo = LaguerrePlane.orderTwoLaguerrePlane.toCircleGeometry := rfl
@[simp, grind =] lemma mem_laguerreOrderTwo_circleSet {c : Fin 3 → Bool} {p : Fin 3 × Bool} :
    p ∈ laguerreOrderTwo.circleSet c ↔ p.2 = c p.1 := Iff.rfl
/-- `CircleGeometry.laguerreOrderTwo` is a Laguerre plane (`CircleGeometry.IsLaguerrePlane`). -/
theorem isLaguerrePlane_laguerreOrderTwo : laguerreOrderTwo.IsLaguerrePlane := by
  have hpar {p q : Fin 3 × Bool} : ¬ laguerreOrderTwo.Parallel p q ↔ p.1 ≠ q.1 := by
    rw [not_parallel_iff]
    exact ⟨fun ⟨_, h⟩ hpq ↦ h 0 ⟨p.1, rfl, hpq.symm⟩, fun hne ↦
      ⟨fun h ↦ hne (congrArg Prod.fst h), fun _ ⟨l, hl₁, hl₂⟩ ↦ hne (hl₁.trans hl₂.symm)⟩⟩
  refine ⟨⟨by decide, fun _ ↦ ⟨fun _ ↦ ⟨_, rfl, rfl⟩, fun ⟨_, hl₁, hl₂⟩ ↦ ⟨_, hl₂, hl₁⟩,
      fun ⟨_, hl₁, hl₂⟩ ⟨_, hm₁, hm₂⟩ ↦ ⟨_, hl₁, hm₂.trans (hl₂.symm.trans hm₁).symm⟩⟩,
    fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_, fun {c p q} hpc hpq hqc ↦ ?_, fun c i s ↦ ?_,
    fun {i j} hij ↦ (hij (Subsingleton.elim i j)).elim, fun c ↦ ?_,
    ⟨fun _ ↦ false, (0, true), by simp⟩⟩, rfl⟩
  · rw [hpar] at h₁₂ h₁₃ h₂₃
    let c₀ : Fin 3 → Bool := fun i ↦ if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else p₃.2
    refine ⟨c₀, ⟨by simp [c₀], by simp [c₀, h₁₂.symm], by simp [c₀, h₁₃.symm, h₂₃.symm]⟩,
      fun c ⟨hc₁, hc₂, hc₃⟩ ↦ funext fun i ↦ ?_⟩
    rcases (by omega : i = p₁.1 ∨ i = p₂.1 ∨ i = p₃.1) with rfl | rfl | rfl <;>
      simp [c₀, h₁₂.symm, h₁₃.symm, h₂₃.symm, hc₁.symm, hc₂.symm, hc₃.symm]
  · rw [mem_laguerreOrderTwo_circleSet] at hpc hqc; rw [hpar] at hpq
    have hqb : q.2 = !(c q.1) := by revert hqc; cases q.2 <;> cases c q.1 <;> decide
    let c' : Fin 3 → Bool := fun i ↦ if i = p.1 then c i else !(c i)
    refine ⟨c', ⟨by simp [c', hpc], by simp [c', hpq.symm, hqb], ?_⟩,
      fun c'' ⟨hpc'', _, hinter⟩ ↦ ?_⟩
    · ext ⟨i, b⟩; simp only [Set.mem_inter_iff, mem_laguerreOrderTwo_circleSet,
        Set.mem_singleton_iff, Prod.ext_iff, c']
      refine ⟨fun ⟨hb₁, hb₂⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; simp [hpc]⟩
      subst hb₂; split_ifs at hb₁ with hi; · exact ⟨hi, (congrArg c hi).trans hpc.symm⟩
      exfalso; revert hb₁; cases c i <;> decide
    · funext i; dsimp [c']; split_ifs with hi
      · subst hi; exact hpc''.symm.trans hpc
      · have hnot : (i, c i) ∉ ({p} : Set (Fin 3 × Bool)) :=
          fun h ↦ hi (Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)).1
        rw [← hinter, Set.mem_inter_iff] at hnot
        have hnc : c i ≠ c'' i := fun h ↦ hnot ⟨h, rfl⟩
        revert hnc; cases c i <;> cases c'' i <;> decide
  · obtain ⟨⟨l, _⟩, hs⟩ := s.property
    have hmem (r : Fin 3 × Bool) : r ∈ s.val ↔ r.1 = l := by
      rw [hs]; exact ⟨fun ⟨_, hr₁, hr₂⟩ ↦ hr₂.trans hr₁.symm, fun hr ↦ ⟨l, rfl, hr⟩⟩
    exact ⟨(l, c l), ⟨rfl, (hmem _).mpr rfl⟩,
      fun r ⟨hrc, hrs⟩ ↦ Prod.ext ((hmem _).mp hrs) (hrc.trans (congrArg c ((hmem _).mp hrs)))⟩
  · exact ⟨(0, c 0), (1, c 1), (2, c 2), rfl, rfl, rfl, mt (congrArg Prod.fst) (by simp),
      mt (congrArg Prod.fst) (by simp), mt (congrArg Prod.fst) (by simp)⟩
theorem not_isMobiusPlane_laguerreOrderTwo : ¬ laguerreOrderTwo.IsMobiusPlane :=
  fun ⟨_, h⟩ ↦ absurd h (by decide)
section MinkowskiPermOfThree
variable {p₁ p₂ p₃ : Fin 3 × Fin 3}
  (hx₁₂ : p₁.1 ≠ p₂.1) (hx₁₃ : p₁.1 ≠ p₃.1) (hx₂₃ : p₂.1 ≠ p₃.1)
  (hy₁₂ : p₁.2 ≠ p₂.2) (hy₁₃ : p₁.2 ≠ p₃.2) (hy₂₃ : p₂.2 ≠ p₃.2)
/-- Permutation constructor through three non-parallel points on $\{0, 1, 2\}^2$. -/
@[expose] def minkowskiTwoPermOfThree : Equiv.Perm (Fin 3) where
  toFun x := if x = p₁.1 then p₁.2 else if x = p₂.1 then p₂.2 else p₃.2
  invFun y := if y = p₁.2 then p₁.1 else if y = p₂.2 then p₂.1 else p₃.1
  left_inv x := by
    rcases (by omega : x = p₁.1 ∨ x = p₂.1 ∨ x = p₃.1) with rfl | rfl | rfl <;>
      simp [hx₁₂.symm, hx₁₃.symm, hx₂₃.symm, hy₁₂.symm, hy₁₃.symm, hy₂₃.symm]
  right_inv y := by
    rcases (by omega : y = p₁.2 ∨ y = p₂.2 ∨ y = p₃.2) with rfl | rfl | rfl <;>
      simp [hx₁₂.symm, hx₁₃.symm, hx₂₃.symm, hy₁₂.symm, hy₁₃.symm, hy₂₃.symm]
@[simp, grind =] lemma minkowskiTwoPermOfThree_apply (x : Fin 3) :
    minkowskiTwoPermOfThree hx₁₂ hx₁₃ hx₂₃ hy₁₂ hy₁₃ hy₂₃ x =
      if x = p₁.1 then p₁.2 else if x = p₂.1 then p₂.2 else p₃.2 := rfl
end MinkowskiPermOfThree
/-- Canonical Minkowski plane of order $2$ ($\mathrm{CM}(2, 2)$) on $\{0, 1, 2\}^2$. -/
@[expose] def minkowskiOrderTwo : CircleGeometry 2 (Fin 3 × Fin 3) (Equiv.Perm (Fin 3)) :=
  ⟨fun σ ↦ { p | p.2 = σ p.1 },
    fun i ↦ if i = 0 then { pq | pq.1.1 = pq.2.1 } else { pq | pq.1.2 = pq.2.2 }⟩
lemma minkowskiOrderTwo_def : minkowskiOrderTwo = ⟨fun σ : Equiv.Perm (Fin 3) ↦ { p | p.2 = σ p.1 },
    fun i ↦ if i = 0 then { pq | pq.1.1 = pq.2.1 } else { pq | pq.1.2 = pq.2.2 }⟩ := rfl
@[simp, grind =] lemma mem_minkowskiOrderTwo_circleSet {σ : Equiv.Perm (Fin 3)}
    {p : Fin 3 × Fin 3} : p ∈ minkowskiOrderTwo.circleSet σ ↔ p.2 = σ p.1 := Iff.rfl
@[simp, grind =] lemma mem_minkowskiOrderTwo_parallelRel_iff {i : Fin 2}
    {pq : (Fin 3 × Fin 3) × (Fin 3 × Fin 3)} :
    pq ∈ minkowskiOrderTwo.parallelRel i ↔
      if i = 0 then pq.1.1 = pq.2.1 else pq.1.2 = pq.2.2 := by
  by_cases hi : i = 0 <;> simp [minkowskiOrderTwo, hi]
lemma minkowskiOrderTwo_not_parallel_iff {p q : Fin 3 × Fin 3} :
    ¬ minkowskiOrderTwo.Parallel p q ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rw [not_parallel_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun h1 ↦ h 0 (by simp [h1]), fun h2 ↦ h 1 (by simp [h2])⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg Prod.fst h), fun i hi ↦ ?_⟩⟩
  fin_cases i <;> simp_all
lemma minkowskiOrderTwo_existsUnique_tangentCircle {σ : Equiv.Perm (Fin 3)}
    {p q : Fin 3 × Fin 3} (hpc : p ∈ minkowskiOrderTwo.circleSet σ)
    (hpq : ¬ minkowskiOrderTwo.Parallel p q) (hqc : q ∉ minkowskiOrderTwo.circleSet σ) :
    ∃! τ : Equiv.Perm (Fin 3), p ∈ minkowskiOrderTwo.circleSet τ ∧
      q ∈ minkowskiOrderTwo.circleSet τ ∧
      minkowskiOrderTwo.circleSet τ ∩ minkowskiOrderTwo.circleSet σ = {p} := by
  rw [mem_minkowskiOrderTwo_circleSet] at hpc hqc; rw [minkowskiOrderTwo_not_parallel_iff] at hpq
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (σ q.1) q.2 * σ
  have hsp1 := σ.injective.ne hpq.1; have hsp2 : σ p.1 ≠ q.2 := hpc ▸ hpq.2
  have hsx {x : Fin 3} (hxp : x ≠ p.1) (hxq : x ≠ q.1) : σ x = q.2 := by
    have := σ.injective.ne hxp; have := σ.injective.ne hxq; have := Ne.symm hqc; omega
  refine ⟨τ, ⟨by simp [τ, Equiv.swap_apply_of_ne_of_ne hsp1 hsp2, hpc], by simp [τ], ?_⟩,
    fun τ' ⟨hp', hq', hi'⟩ ↦ Equiv.ext fun x ↦ ?_⟩
  · ext ⟨x, y⟩; simp only [Set.mem_inter_iff, mem_minkowskiOrderTwo_circleSet,
      Set.mem_singleton_iff, Prod.ext_iff]
    refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ by
      subst hx hy; exact ⟨by simp [τ, Equiv.swap_apply_of_ne_of_ne hsp1 hsp2, hpc], hpc⟩⟩
    have hfix : Equiv.swap (σ q.1) q.2 (σ x) = σ x := hy₁.symm.trans hy₂
    by_cases hxp : x = p.1; · exact ⟨hxp, hy₂.trans ((congrArg σ hxp).trans hpc.symm)⟩
    exfalso; by_cases hxq : x = q.1
    · subst hxq; rw [Equiv.swap_apply_left] at hfix; exact hqc hfix
    · rw [hsx hxp hxq, Equiv.swap_apply_right] at hfix; exact hqc hfix.symm
  · rw [mem_minkowskiOrderTwo_circleSet] at hp' hq'
    by_cases hxp : x = p.1
    · subst hxp; simp [τ, Equiv.swap_apply_of_ne_of_ne hsp1 hsp2, hp'.symm, hpc]
    by_cases hxq : x = q.1; · subst hxq; simp [τ, hq'.symm]
    have hnot : (x, σ x) ∉ ({p} : Set (Fin 3 × Fin 3)) :=
      fun h ↦ hxp (congrArg Prod.fst (Set.mem_singleton_iff.mp h))
    rw [← hi', Set.mem_inter_iff] at hnot
    have : τ' x ≠ σ x := fun h ↦ hnot ⟨h.symm, rfl⟩
    have : τ' x ≠ σ p.1 := by rw [← hpc, hp']; exact τ'.injective.ne hxp
    have : τ' x ≠ q.2 := hq' ▸ τ'.injective.ne hxq
    rw [(by simp [τ, hsx hxp hxq] : τ x = σ q.1)]; omega
/-- `CircleGeometry.minkowskiOrderTwo` is a Minkowski plane (`CircleGeometry.IsMinkowskiPlane`). -/
theorem isMinkowskiPlane_minkowskiOrderTwo : minkowskiOrderTwo.IsMinkowskiPlane := by
  refine ⟨⟨le_rfl, fun i ↦ ?_, fun {p₁ p₂ p₃} h₁₂ h₁₃ h₂₃ ↦ ?_,
    fun {_ _ _} ↦ minkowskiOrderTwo_existsUnique_tangentCircle,
    fun σ i s ↦ ?_, fun {i j} hij s₁ s₂ ↦ ?_, fun σ ↦ ?_, ⟨1, (0, 1), by simp⟩⟩, rfl⟩
  · fin_cases i <;> exact ⟨fun _ ↦ by simp, fun h ↦ by simpa using Eq.symm (by simpa using h),
      fun h₁ h₂ ↦ by simpa using Eq.trans (by simpa using h₁) (by simpa using h₂)⟩
  · rw [minkowskiOrderTwo_not_parallel_iff] at h₁₂ h₁₃ h₂₃
    refine ⟨minkowskiTwoPermOfThree h₁₂.1 h₁₃.1 h₂₃.1 h₁₂.2 h₁₃.2 h₂₃.2,
      ⟨by simp, by simp [h₁₂.1.symm], by simp [h₁₃.1.symm, h₂₃.1.symm]⟩,
      fun τ ⟨hτ₁, hτ₂, hτ₃⟩ ↦ Equiv.ext fun x ↦ ?_⟩
    rw [mem_minkowskiOrderTwo_circleSet] at hτ₁ hτ₂ hτ₃
    rcases (by omega : x = p₁.1 ∨ x = p₂.1 ∨ x = p₃.1) with rfl | rfl | rfl <;>
      simp [h₁₂.1.symm, h₁₃.1.symm, h₂₃.1.symm, hτ₁.symm, hτ₂.symm, hτ₃.symm]
  · obtain ⟨q, hq⟩ := s.property; rw [hq]
    fin_cases i
    · exact ⟨(q.1, σ q.1), ⟨rfl, by simp⟩, fun r ⟨hr₁, hr₂⟩ ↦
        Prod.ext (by simpa using Eq.symm hr₂) (hr₁.trans (congrArg σ (by simpa using Eq.symm hr₂)))⟩
    · exact ⟨(σ.symm q.2, q.2), ⟨(σ.apply_symm_apply q.2).symm, by simp⟩,
        fun r ⟨hr₁, hr₂⟩ ↦ Prod.ext (σ.eq_symm_apply.mpr (hr₁.symm.trans (by simpa using hr₂.symm)))
          (by simpa using Eq.symm hr₂)⟩
  · obtain ⟨q₁, hq₁⟩ := s₁.property; obtain ⟨q₂, hq₂⟩ := s₂.property; rw [hq₁, hq₂]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨(q₁.1, q₂.2), ⟨by simp, by simp⟩,
        fun r ⟨h₁, h₂⟩ ↦ Prod.ext (by simpa using Eq.symm h₁) (by simpa using Eq.symm h₂)⟩
    · exact ⟨(q₂.1, q₁.2), ⟨by simp, by simp⟩,
        fun r ⟨h₁, h₂⟩ ↦ Prod.ext (by simpa using Eq.symm h₂) (by simpa using Eq.symm h₁)⟩
    · exact (hij rfl).elim
  · exact ⟨(0, σ 0), (1, σ 1), (2, σ 2), rfl, rfl, rfl,
      fun h ↦ by injection h with h1; exact absurd h1 (by decide),
      fun h ↦ by injection h with h1; exact absurd h1 (by decide),
      fun h ↦ by injection h with h1; exact absurd h1 (by decide)⟩
/-- Coordinate transpose self-equivalence of `CircleGeometry.minkowskiOrderTwo`. -/
@[expose] def minkowskiOrderTwoTransposeIso : minkowskiOrderTwo.Iso minkowskiOrderTwo :=
  ⟨Equiv.prodComm (Fin 3) (Fin 3), ⟨fun σ ↦ σ.symm, fun σ ↦ σ.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Equiv.swap 0 1⟩
lemma minkowskiOrderTwoTransposeIso_def : minkowskiOrderTwoTransposeIso =
    ⟨Equiv.prodComm (Fin 3) (Fin 3),
      ⟨fun σ ↦ σ.symm, fun σ ↦ σ.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩, Equiv.swap 0 1⟩ := rfl
@[simp, grind =] lemma minkowskiOrderTwoTransposeIso_pointEquiv :
    minkowskiOrderTwoTransposeIso.pointEquiv = Equiv.prodComm (Fin 3) (Fin 3) := rfl
@[simp, grind =] lemma minkowskiOrderTwoTransposeIso_circleEquiv_apply (σ : Equiv.Perm (Fin 3)) :
    minkowskiOrderTwoTransposeIso.circleEquiv σ = σ.symm := rfl
@[simp, grind =] lemma minkowskiOrderTwoTransposeIso_relEquiv :
    minkowskiOrderTwoTransposeIso.relEquiv = Equiv.swap 0 1 := rfl
theorem isIso_minkowskiOrderTwoTransposeIso :
    minkowskiOrderTwo.IsIso minkowskiOrderTwo minkowskiOrderTwoTransposeIso := by
  refine ⟨fun ⟨x, y⟩ σ ↦ ?_, fun i ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ ?_⟩
  · simp [Equiv.eq_symm_apply, eq_comm]
  · fin_cases i <;> simp
/-- Carrier equivalence on `mobiusOrderTwo` swapping $0$ and $1$ and fixing circles. -/
@[expose] def mobiusOrderTwoBadIso : mobiusOrderTwo.Iso mobiusOrderTwo :=
  ⟨Equiv.swap 0 1, Equiv.refl MobiusTwoCircle, Equiv.refl (Fin 0)⟩
lemma mobiusOrderTwoBadIso_def : mobiusOrderTwoBadIso =
    ⟨Equiv.swap 0 1, Equiv.refl MobiusTwoCircle, Equiv.refl (Fin 0)⟩ := rfl
@[simp, grind =] lemma mobiusOrderTwoBadIso_pointEquiv :
    mobiusOrderTwoBadIso.pointEquiv = Equiv.swap 0 1 := rfl
@[simp, grind =] lemma mobiusOrderTwoBadIso_circleEquiv :
    mobiusOrderTwoBadIso.circleEquiv = Equiv.refl MobiusTwoCircle := rfl
@[simp, grind =] lemma mobiusOrderTwoBadIso_relEquiv :
    mobiusOrderTwoBadIso.relEquiv = Equiv.refl (Fin 0) := rfl
theorem not_isIso_mobiusOrderTwoBadIso :
    ¬ mobiusOrderTwo.IsIso mobiusOrderTwo mobiusOrderTwoBadIso := fun hf ↦ by
  have h := (hf.mem_circleSet_iff 0 ⟨{0, 2, 3}, by decide⟩).mpr (by simp); simp at h
theorem isIntersectingFamily_univ_mobiusOrderTwo :
    mobiusOrderTwo.IsIntersectingFamily Set.univ := fun c₁ _ c₂ _ ↦ by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hcoe : ((c₁.val ∩ c₂.val : Finset (Fin 5)) : Set (Fin 5)) = ∅ := by
    rw [Finset.coe_inter]; exact h
  have hle := Finset.card_le_card (Finset.subset_univ (c₁.val ∪ c₂.val))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.coe_eq_empty.mp hcoe)), c₁.property, c₂.property, Finset.card_univ,
      Fintype.card_fin] at hle; omega
theorem not_isIntersectingFamily_univ_laguerreOrderTwo :
    ¬ laguerreOrderTwo.IsIntersectingFamily Set.univ := fun h ↦ by
  obtain ⟨⟨_, _⟩, hb₁, hb₂⟩ := h (c₁ := fun _ ↦ false) trivial (c₂ := fun _ ↦ true) trivial
  simp only [mem_laguerreOrderTwo_circleSet] at hb₁ hb₂
  exact Bool.false_ne_true (hb₁.symm.trans hb₂)
theorem rel_distinct_minkowskiOrderTwo : minkowskiOrderTwo.Rel 0 (0, 0) (0, 1) := rfl
theorem not_rel_minkowskiOrderTwo : ¬ minkowskiOrderTwo.Rel 0 (0, 0) (1, 0) := by simp
theorem parallel_distinct_minkowskiOrderTwo : minkowskiOrderTwo.Parallel (0, 0) (0, 1) :=
  Or.inr ⟨0, rfl⟩
theorem not_parallel_mobiusOrderTwo : ¬ mobiusOrderTwo.Parallel (0 : Fin 5) 1 := by
  simp [parallel_zero_iff]
theorem tangentAt_mobiusOrderTwo :
    mobiusOrderTwo.TangentAt ⟨{0, 1, 2}, by decide⟩ ⟨{0, 3, 4}, by decide⟩ 0 :=
  ⟨by simp, by simp, Set.ext fun x ↦ by
    simp only [Set.mem_inter_iff, mem_mobiusOrderTwo_circleSet, Set.mem_singleton_iff]
    fin_cases x <;> decide⟩
theorem not_tangentAt_mobiusOrderTwo :
    ¬ mobiusOrderTwo.TangentAt ⟨{0, 1, 2}, by decide⟩ ⟨{0, 1, 3}, by decide⟩ 0 := fun ⟨_, _, h⟩ ↦ by
  have hmem : (1 : Fin 5) ∈ mobiusOrderTwo.circleSet ⟨{0, 1, 2}, by decide⟩ ∩
      mobiusOrderTwo.circleSet ⟨{0, 1, 3}, by decide⟩ := ⟨by simp, by simp⟩
  rw [h, Set.mem_singleton_iff] at hmem; exact absurd hmem (by decide)
end CircleGeometry
end CircleGeometryOrderTwoModels
