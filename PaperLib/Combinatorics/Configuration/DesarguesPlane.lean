module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import Mathlib.Algebra.Field.Defs

/-!
# Desarguesian and Pappian Affine Planes, Geometric Line Operations, and Skew-Field Axioms

Defines Desargues' axiom (`Configuration.IsDesarguesian`) and Pappus's axiom
(`Configuration.IsPappian`) on combinatorial affine planes (`Configuration.AffinePlane`), the
geometric point-addition and point-multiplication constructions (`Configuration.AffinePlane.lineAdd`
and `Configuration.AffinePlane.lineMul`) on a distinguished line `ℓ^{OI}`, and the skew-field axioms
predicate `Configuration.IsSkewFieldOps` together with constructors for `DivisionRing` and `Field`.

## Main declarations

- `Configuration.lineOf`, `Configuration.mem_lineOf_left`, `Configuration.mem_lineOf_right`,
  `Configuration.eq_lineOf`, `Configuration.not_parallel_of_mem_of_notMem`: joining lines and
  non-parallelism helpers for `Configuration.AffinePlane`.
- `Configuration.IsDesarguesConfig`, `Configuration.IsDesarguesian`, `Configuration.IsPappian`:
  affine Desargues configuration, Desargues' axiom (parallel and concurrent forms), and affine
  Pappus's axiom.
- `Configuration.AffinePlane.LinePoint`, `Configuration.AffinePlane.lineZero`,
  `Configuration.AffinePlane.lineOne`, `Configuration.AffinePlane.lineAdd`,
  `Configuration.AffinePlane.lineMul`: points on a line and geometric line addition and
  multiplication.
- `Configuration.IsSkewFieldOps`, `Configuration.IsSkewFieldOps.toDivisionRing`,
  `Configuration.IsSkewFieldOps.toField`: division-ring axioms on `(α, zero, one, add, mul)` and
  induced `DivisionRing` / `Field` instances.

## References

* Orgest Zaka, James F. Peters, *Advances in the Geometry of the Ratio of Linear Points in the
  Desargues Affine Plane Skew Field*, arXiv:2208.12745 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Configuration

section LineHelpers

lemma not_parallel_of_mem_of_notMem {P L : Type*} [Membership P L] {l m : L} {p q : P}
    (hpl : p ∈ l) (hpm : p ∈ m) (hql : q ∈ l) (hqm : q ∉ m) : ¬ Parallel P l m :=
  fun hpar ↦ hqm ((hpar.eq_of_mem hpl hpm) ▸ hql)

variable {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]

/-- Unique line through two distinct points `p₁ ≠ p₂` in an affine plane. -/
noncomputable def lineOf {p₁ p₂ : P} (h : p₁ ≠ p₂) : L :=
  (AffinePlane.existsUnique_line (L := L) h).choose

variable {L}

/-- Definitional unfolding of `Configuration.lineOf`. -/
lemma lineOf_def {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    lineOf L h = (AffinePlane.existsUnique_line (L := L) h).choose := by
  unfold lineOf; rfl

/-- The first point lies on `Configuration.lineOf`. -/
@[simp] lemma mem_lineOf_left {p₁ p₂ : P} (h : p₁ ≠ p₂) : p₁ ∈ lineOf L h := by
  unfold lineOf
  exact (AffinePlane.existsUnique_line (L := L) h).choose_spec.1.1

/-- The second point lies on `Configuration.lineOf`. -/
@[simp] lemma mem_lineOf_right {p₁ p₂ : P} (h : p₁ ≠ p₂) : p₂ ∈ lineOf L h := by
  unfold lineOf
  exact (AffinePlane.existsUnique_line (L := L) h).choose_spec.1.2

/-- Any line containing both `p₁` and `p₂` (`p₁ ≠ p₂`) equals `Configuration.lineOf`. -/
lemma eq_lineOf {p₁ p₂ : P} {h : p₁ ≠ p₂} {l : L} (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    l = lineOf L h := by
  unfold lineOf
  exact (AffinePlane.existsUnique_line (L := L) h).choose_spec.2 l ⟨h₁, h₂⟩

/-- Characterization of equality with `Configuration.lineOf`. -/
lemma lineOf_eq_iff {p₁ p₂ : P} {h : p₁ ≠ p₂} {l : L} :
    lineOf L h = l ↔ p₁ ∈ l ∧ p₂ ∈ l :=
  ⟨fun e ↦ e ▸ ⟨mem_lineOf_left h, mem_lineOf_right h⟩,
   fun ⟨h₁, h₂⟩ ↦ (eq_lineOf h₁ h₂).symm⟩

/-- Swapping arguments in `Configuration.lineOf` yields the same line. -/
lemma lineOf_comm {p₁ p₂ : P} (h : p₁ ≠ p₂) : lineOf L h = lineOf L h.symm :=
  eq_lineOf (h := h.symm) (mem_lineOf_right (L := L) h) (mem_lineOf_left (L := L) h)

/-- The parallel through `p` to `l` is not parallel to `m` when `l` and `m` are not parallel. -/
lemma not_parallel_parallelThrough_left {l m : L} (h : ¬ Parallel P l m) (p : P) :
    ¬ Parallel P (parallelThrough p (directionOf P l)) m := by
  apply not_parallel_parallelThrough
  intro hd
  exact h (directionOf_eq_iff.mp hd)

/-- Lines joining a point `p ∈ l` to `q ∉ l` are never parallel to `l`. -/
lemma not_parallel_lineOf_notMem {l : L} {p q : P} (hpl : p ∈ l) (hql : q ∉ l) :
    ¬ Parallel P (lineOf L (show p ≠ q from fun e ↦ hql (e ▸ hpl))) l :=
  not_parallel_of_mem_of_notMem (mem_lineOf_left _) hpl (mem_lineOf_right _) hql

end LineHelpers

section DesarguesAndPappus

/-- Two triples `(A, B, C)` and `(A', B', C')` form a Desargues configuration in `(P, L)` when
their joining lines are pairwise distinct as specified by Desargues' axiom and the trace lines
`lAA', lBB', lCC'` are either all parallel or concurrent at a point. -/
def IsDesarguesConfig {P L : Type*} [Membership P L]
    (A B C A' B' C' : P)
    (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) : Prop :=
  (A ∈ lAA' ∧ A' ∈ lAA') ∧ (B ∈ lBB' ∧ B' ∈ lBB') ∧ (C ∈ lCC' ∧ C' ∈ lCC') ∧
  (A ∈ lAB ∧ B ∈ lAB) ∧ (A' ∈ lA'B' ∧ B' ∈ lA'B') ∧
  (B ∈ lBC ∧ C ∈ lBC) ∧ (B' ∈ lB'C' ∧ C' ∈ lB'C') ∧
  (A ∈ lAC ∧ C ∈ lAC) ∧ (A' ∈ lA'C' ∧ C' ∈ lA'C') ∧
  A ≠ C ∧ A' ≠ C' ∧ lAB ≠ lA'B' ∧ lBC ≠ lB'C' ∧
  [lAA', lBB', lCC', lAC, lA'C'].Pairwise (· ≠ ·) ∧
  Parallel P lAB lA'B' ∧ Parallel P lBC lB'C' ∧
  ((Parallel P lAA' lBB' ∧ Parallel P lBB' lCC') ∨
    ∃ p₀ : P, p₀ ∈ lAA' ∧ p₀ ∈ lBB' ∧ p₀ ∈ lCC')

/-- Definitional unfolding of `Configuration.IsDesarguesConfig`. -/
lemma isDesarguesConfig_def {P L : Type*} [Membership P L]
    (A B C A' B' C' : P)
    (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) :
    IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' =
      ((A ∈ lAA' ∧ A' ∈ lAA') ∧ (B ∈ lBB' ∧ B' ∈ lBB') ∧ (C ∈ lCC' ∧ C' ∈ lCC') ∧
      (A ∈ lAB ∧ B ∈ lAB) ∧ (A' ∈ lA'B' ∧ B' ∈ lA'B') ∧
      (B ∈ lBC ∧ C ∈ lBC) ∧ (B' ∈ lB'C' ∧ C' ∈ lB'C') ∧
      (A ∈ lAC ∧ C ∈ lAC) ∧ (A' ∈ lA'C' ∧ C' ∈ lA'C') ∧
      A ≠ C ∧ A' ≠ C' ∧ lAB ≠ lA'B' ∧ lBC ≠ lB'C' ∧
      [lAA', lBB', lCC', lAC, lA'C'].Pairwise (· ≠ ·) ∧
      Parallel P lAB lA'B' ∧ Parallel P lBC lB'C' ∧
      ((Parallel P lAA' lBB' ∧ Parallel P lBB' lCC') ∨
        ∃ p₀ : P, p₀ ∈ lAA' ∧ p₀ ∈ lBB' ∧ p₀ ∈ lCC')) := by
  unfold IsDesarguesConfig; rfl

/-- An affine plane `(P, L)` is *Desarguesian* if every Desargues configuration
has `lAC ∥ lA'C'`. -/
class IsDesarguesian (P L : Type*) [Membership P L] [AffinePlane P L] : Prop where
  /-- Desargues' axiom (parallel and concurrent perspective cases). -/
  desargues : ∀ {A B C A' B' C' : P} {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L},
    IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' →
    Parallel P lAC lA'C'

/-- Explicit characterization of `Configuration.IsDesarguesian`. -/
@[simp, grind =] lemma isDesarguesian_iff {P L : Type*} [Membership P L] [AffinePlane P L] :
    IsDesarguesian P L ↔
      ∀ {A B C A' B' C' : P} {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L},
        IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' →
        Parallel P lAC lA'C' :=
  ⟨fun h ↦ h.desargues, fun h ↦ ⟨h⟩⟩

/-- An affine plane `(P, L)` is *Pappian* if for every two distinct lines `l₁ ≠ l₂` and pairwise
distinct triples `A, B, C ∈ l₁` and `A', B', C' ∈ l₂` disjoint from the other line,
`AB' ∥ A'B` and `BC' ∥ B'C` imply `AC' ∥ A'C`. -/
class IsPappian (P L : Type*) [Membership P L] [AffinePlane P L] : Prop where
  /-- Affine Pappus's theorem. -/
  pappus : ∀ {l₁ l₂ : L} {A B C A' B' C' : P}
    {lAB' lA'B lBC' lB'C lAC' lA'C : L},
    l₁ ≠ l₂ →
    A ∈ l₁ → B ∈ l₁ → C ∈ l₁ → A ∉ l₂ → B ∉ l₂ → C ∉ l₂ →
    A' ∈ l₂ → B' ∈ l₂ → C' ∈ l₂ → A' ∉ l₁ → B' ∉ l₁ → C' ∉ l₁ →
    A ≠ B → B ≠ C → A ≠ C → A' ≠ B' → B' ≠ C' → A' ≠ C' →
    (A ∈ lAB' ∧ B' ∈ lAB') → (A' ∈ lA'B ∧ B ∈ lA'B) →
    (B ∈ lBC' ∧ C' ∈ lBC') → (B' ∈ lB'C ∧ C ∈ lB'C) →
    (A ∈ lAC' ∧ C' ∈ lAC') → (A' ∈ lA'C ∧ C ∈ lA'C) →
    Parallel P lAB' lA'B → Parallel P lBC' lB'C →
    Parallel P lAC' lA'C

/-- Explicit characterization of `Configuration.IsPappian`. -/
@[simp, grind =] lemma isPappian_iff {P L : Type*} [Membership P L] [AffinePlane P L] :
    IsPappian P L ↔
      ∀ {l₁ l₂ : L} {A B C A' B' C' : P}
        {lAB' lA'B lBC' lB'C lAC' lA'C : L},
        l₁ ≠ l₂ →
        A ∈ l₁ → B ∈ l₁ → C ∈ l₁ → A ∉ l₂ → B ∉ l₂ → C ∉ l₂ →
        A' ∈ l₂ → B' ∈ l₂ → C' ∈ l₂ → A' ∉ l₁ → B' ∉ l₁ → C' ∉ l₁ →
        A ≠ B → B ≠ C → A ≠ C → A' ≠ B' → B' ≠ C' → A' ≠ C' →
        (A ∈ lAB' ∧ B' ∈ lAB') → (A' ∈ lA'B ∧ B ∈ lA'B) →
        (B ∈ lBC' ∧ C' ∈ lBC') → (B' ∈ lB'C ∧ C ∈ lB'C) →
        (A ∈ lAC' ∧ C' ∈ lAC') → (A' ∈ lA'C ∧ C ∈ lA'C) →
        Parallel P lAB' lA'B → Parallel P lBC' lB'C →
        Parallel P lAC' lA'C :=
  ⟨fun h ↦ h.pappus, fun h ↦ ⟨h⟩⟩

/-- Transport `Configuration.IsDesarguesian` backward along an incidence isomorphism. -/
lemma Iso.isDesarguesian_of_target {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] [AffinePlane P₁ L₁] [AffinePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) [IsDesarguesian P₂ L₂] : IsDesarguesian P₁ L₁ := by
  refine ⟨fun {A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C'} hcfg ↦ ?_⟩
  rw [isDesarguesConfig_def] at hcfg
  rcases hcfg with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩, ⟨h11, h12⟩,
    ⟨h13, h14⟩, ⟨h15, h16⟩, ⟨h17, h18⟩, hAC, hA'C', hlAB, hlBC, hpw, hpAB, hpBC, hpersp⟩
  have hcfg2 : IsDesarguesConfig (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C)
      (e.pointEquiv A') (e.pointEquiv B') (e.pointEquiv C')
      (e.lineEquiv lAA') (e.lineEquiv lBB') (e.lineEquiv lCC')
      (e.lineEquiv lAB) (e.lineEquiv lA'B') (e.lineEquiv lBC) (e.lineEquiv lB'C')
      (e.lineEquiv lAC) (e.lineEquiv lA'C') := by
    rw [isDesarguesConfig_def]
    refine ⟨⟨e.mem_iff.mpr h1, e.mem_iff.mpr h2⟩, ⟨e.mem_iff.mpr h3, e.mem_iff.mpr h4⟩,
      ⟨e.mem_iff.mpr h5, e.mem_iff.mpr h6⟩, ⟨e.mem_iff.mpr h7, e.mem_iff.mpr h8⟩,
      ⟨e.mem_iff.mpr h9, e.mem_iff.mpr h10⟩, ⟨e.mem_iff.mpr h11, e.mem_iff.mpr h12⟩,
      ⟨e.mem_iff.mpr h13, e.mem_iff.mpr h14⟩, ⟨e.mem_iff.mpr h15, e.mem_iff.mpr h16⟩,
      ⟨e.mem_iff.mpr h17, e.mem_iff.mpr h18⟩,
      e.pointEquiv.injective.ne hAC, e.pointEquiv.injective.ne hA'C',
      e.lineEquiv.injective.ne hlAB, e.lineEquiv.injective.ne hlBC, ?_,
      e.parallel_iff.mpr hpAB, e.parallel_iff.mpr hpBC, ?_⟩
    · change ([lAA', lBB', lCC', lAC, lA'C'].map e.lineEquiv).Pairwise (· ≠ ·)
      rw [List.pairwise_map]
      exact hpw.imp fun hne hab ↦ hne (e.lineEquiv.injective hab)
    · rcases hpersp with ⟨hp1, hp2⟩ | ⟨p₀, hpA, hpB, hpC⟩
      · exact Or.inl ⟨e.parallel_iff.mpr hp1, e.parallel_iff.mpr hp2⟩
      · exact Or.inr ⟨e.pointEquiv p₀, e.mem_iff.mpr hpA, e.mem_iff.mpr hpB, e.mem_iff.mpr hpC⟩
  exact e.parallel_iff.mp (IsDesarguesian.desargues hcfg2)

/-- Being Desarguesian is invariant under incidence isomorphism. -/
lemma Iso.isDesarguesian_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] [AffinePlane P₁ L₁] [AffinePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    IsDesarguesian P₁ L₁ ↔ IsDesarguesian P₂ L₂ :=
  ⟨fun _ ↦ e.symm.isDesarguesian_of_target, fun _ ↦ e.isDesarguesian_of_target⟩

/-- Transport `Configuration.IsPappian` backward along an incidence isomorphism. -/
lemma Iso.isPappian_of_target {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] [AffinePlane P₁ L₁] [AffinePlane P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) [IsPappian P₂ L₂] : IsPappian P₁ L₁ := by
  refine ⟨fun {l₁ l₂ A B C A' B' C' lAB' lA'B lBC' lB'C lAC' lA'C} hl12
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    ⟨h19, h20⟩ ⟨h21, h22⟩ ⟨h23, h24⟩ ⟨h25, h26⟩ ⟨h27, h28⟩ ⟨h29, h30⟩ hp1 hp2 ↦ ?_⟩
  exact e.parallel_iff.mp (IsPappian.pappus
    (e.lineEquiv.injective.ne hl12)
    (e.mem_iff.mpr h1) (e.mem_iff.mpr h2) (e.mem_iff.mpr h3)
    (mt e.mem_iff.mp h4) (mt e.mem_iff.mp h5) (mt e.mem_iff.mp h6)
    (e.mem_iff.mpr h7) (e.mem_iff.mpr h8) (e.mem_iff.mpr h9)
    (mt e.mem_iff.mp h10) (mt e.mem_iff.mp h11) (mt e.mem_iff.mp h12)
    (e.pointEquiv.injective.ne h13) (e.pointEquiv.injective.ne h14)
    (e.pointEquiv.injective.ne h15) (e.pointEquiv.injective.ne h16)
    (e.pointEquiv.injective.ne h17) (e.pointEquiv.injective.ne h18)
    ⟨e.mem_iff.mpr h19, e.mem_iff.mpr h20⟩ ⟨e.mem_iff.mpr h21, e.mem_iff.mpr h22⟩
    ⟨e.mem_iff.mpr h23, e.mem_iff.mpr h24⟩ ⟨e.mem_iff.mpr h25, e.mem_iff.mpr h26⟩
    ⟨e.mem_iff.mpr h27, e.mem_iff.mpr h28⟩ ⟨e.mem_iff.mpr h29, e.mem_iff.mpr h30⟩
    (e.parallel_iff.mpr hp1) (e.parallel_iff.mpr hp2))

/-- Being Pappian is invariant under incidence isomorphism. -/
lemma Iso.isPappian_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁]
    [Membership P₂ L₂] [AffinePlane P₁ L₁] [AffinePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    IsPappian P₁ L₁ ↔ IsPappian P₂ L₂ :=
  ⟨fun _ ↦ e.symm.isPappian_of_target, fun _ ↦ e.isPappian_of_target⟩

end DesarguesAndPappus

namespace AffinePlane

section LineArithmetic

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- Points lying on a line `l : L` in an affine plane. -/
abbrev LinePoint (l : L) : Type _ := {p : P // p ∈ l}

variable (L) in
/-- Distinguished zero point `O` on the coordinate line `lineOf L hOI`. -/
def lineZero {O I : P} (hOI : O ≠ I) :
    LinePoint (lineOf L hOI) :=
  ⟨O, mem_lineOf_left hOI⟩

variable (L) in
/-- Distinguished unit point `I` on the coordinate line `lineOf L hOI`. -/
def lineOne {O I : P} (hOI : O ≠ I) :
    LinePoint (lineOf L hOI) :=
  ⟨I, mem_lineOf_right hOI⟩

/-- Definitional unfolding of `Configuration.AffinePlane.lineZero`. -/
lemma lineZero_def {O I : P} (hOI : O ≠ I) :
    lineZero L hOI = ⟨O, mem_lineOf_left hOI⟩ := by
  unfold lineZero; rfl

/-- Definitional unfolding of `Configuration.AffinePlane.lineOne`. -/
lemma lineOne_def {O I : P} (hOI : O ≠ I) :
    lineOne L hOI = ⟨I, mem_lineOf_right hOI⟩ := by
  unfold lineOne; rfl

/-- `lineZero L hOI` and `lineOne L hOI` are distinct. -/
lemma lineZero_ne_lineOne {O I : P} (hOI : O ≠ I) : lineZero L hOI ≠ lineOne L hOI := by
  intro h
  have hval : (lineZero L hOI).val = (lineOne L hOI).val := congrArg Subtype.val h
  rw [lineZero_def, lineOne_def] at hval
  exact hOI hval

/-- The auxiliary lines defining `lineAdd` at `A` are not parallel. -/
lemma not_parallel_lineAdd_aux {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A : LinePoint (lineOf L hOI)) :
    ¬ Parallel P (parallelThrough B₁ (directionOf P (lineOf L hOI)))
      (parallelThrough A.val
        (directionOf P (lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI))))) := by
  intro hpar
  let hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  have hd : directionOf P (lineOf L hOI) = directionOf P (lineOf L hOB₁) := by
    simpa only [directionOf_parallelThrough] using directionOf_eq_iff.mpr hpar
  have heq : lineOf L hOI = lineOf L hOB₁ :=
    (directionOf_eq_iff.mp hd).eq_of_mem (mem_lineOf_left hOI) (mem_lineOf_left hOB₁)
  exact hB₁ (heq ▸ mem_lineOf_right hOB₁)

/-- The auxiliary lines defining `lineMul` at `A` are not parallel. -/
lemma not_parallel_lineMul_aux {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A : LinePoint (lineOf L hOI)) :
    ¬ Parallel P
      (parallelThrough A.val
        (directionOf P (lineOf L (show I ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)))))
      (lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI))) := by
  intro hpar
  let hIB₁ : I ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)
  let hOB₁ : O ≠ B₁ := fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)
  have h1 : directionOf P (lineOf L hIB₁) = directionOf P (lineOf L hOB₁) := by
    simpa only [directionOf_parallelThrough] using directionOf_eq_iff.mpr hpar
  have heq : lineOf L hIB₁ = lineOf L hOB₁ :=
    (directionOf_eq_iff.mp h1).eq_of_mem (mem_lineOf_right hIB₁) (mem_lineOf_right hOB₁)
  have hIO : lineOf L hOI = lineOf L hOB₁ :=
    (eq_lineOf (h := hOI) (mem_lineOf_left (L := L) hOB₁)
      (heq ▸ mem_lineOf_left (L := L) hIB₁)).symm
  exact hB₁ (hIO ▸ mem_lineOf_right hOB₁)

/-- Geometric addition `A + B` on the line `lineOf L hOI` relative to an auxiliary point
`B₁ ∉ lineOf L hOI`. Constructs `l_OIB₁ ∥ lOI` through `B₁`, `l_OB₁_A ∥ l_OB₁` through `A`, their
intersection `P₁`, and intersects the line through `P₁` parallel to `BB₁` with `lOI`. -/
noncomputable def lineAdd {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : LinePoint (lineOf L hOI)) : LinePoint (lineOf L hOI) :=
  let hBB₁ : B.val ≠ B₁ := fun e ↦ hB₁ (e ▸ B.property)
  let P₁ := interPoint (not_parallel_lineAdd_aux hOI hB₁ A)
  let hnot : ¬ Parallel P (parallelThrough P₁ (directionOf P (lineOf L hBB₁))) (lineOf L hOI) :=
    not_parallel_parallelThrough_left (not_parallel_lineOf_notMem B.property hB₁) P₁
  ⟨interPoint hnot, interPoint_mem_right hnot⟩

/-- Geometric multiplication `A · B` on the line `lineOf L hOI` relative to an auxiliary point
`B₁ ∉ lineOf L hOI`. Constructs `l_IB₁_A ∥ l_IB₁` through `A`, intersects with `l_OB₁` at `P₁`, and
intersects the line through `P₁` parallel to `BB₁` with `lOI`. -/
noncomputable def lineMul {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : LinePoint (lineOf L hOI)) : LinePoint (lineOf L hOI) :=
  let hBB₁ : B.val ≠ B₁ := fun e ↦ hB₁ (e ▸ B.property)
  let P₁ := interPoint (not_parallel_lineMul_aux hOI hB₁ A)
  let hnot : ¬ Parallel P (parallelThrough P₁ (directionOf P (lineOf L hBB₁))) (lineOf L hOI) :=
    not_parallel_parallelThrough_left (not_parallel_lineOf_notMem B.property hB₁) P₁
  ⟨interPoint hnot, interPoint_mem_right hnot⟩

/-- Definitional unfolding of `Configuration.AffinePlane.lineAdd`. -/
lemma lineAdd_def {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : LinePoint (lineOf L hOI)) :
    lineAdd hOI hB₁ A B =
      ⟨interPoint (not_parallel_parallelThrough_left (not_parallel_lineOf_notMem B.property hB₁)
        (interPoint (not_parallel_lineAdd_aux hOI hB₁ A))),
       interPoint_mem_right
        (not_parallel_parallelThrough_left (not_parallel_lineOf_notMem B.property hB₁)
          (interPoint (not_parallel_lineAdd_aux hOI hB₁ A)))⟩ := by
  unfold lineAdd; rfl

/-- Definitional unfolding of `Configuration.AffinePlane.lineMul`. -/
lemma lineMul_def {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : LinePoint (lineOf L hOI)) :
    lineMul hOI hB₁ A B =
      ⟨interPoint (not_parallel_parallelThrough_left (not_parallel_lineOf_notMem B.property hB₁)
        (interPoint (not_parallel_lineMul_aux hOI hB₁ A))),
       interPoint_mem_right
        (not_parallel_parallelThrough_left (not_parallel_lineOf_notMem B.property hB₁)
          (interPoint (not_parallel_lineMul_aux hOI hB₁ A)))⟩ := by
  unfold lineMul; rfl

/-- Characterization of the point `lineAdd hOI hB₁ A B` via intermediate point `P₁`. -/
lemma eq_lineAdd_iff {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : LinePoint (lineOf L hOI)) :
    C = lineAdd hOI hB₁ A B ↔
      ∃ P₁ : P, P₁ ∈ parallelThrough B₁ (directionOf P (lineOf L hOI)) ∧
        P₁ ∈ parallelThrough A.val
          (directionOf P (lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)))) ∧
        C.val ∈ parallelThrough P₁
          (directionOf P (lineOf L (show B.val ≠ B₁ from fun e ↦ hB₁ (e ▸ B.property)))) := by
  rw [lineAdd_def]
  constructor
  · rintro rfl
    refine ⟨interPoint (not_parallel_lineAdd_aux hOI hB₁ A),
      interPoint_mem_left (not_parallel_lineAdd_aux hOI hB₁ A),
      interPoint_mem_right (not_parallel_lineAdd_aux hOI hB₁ A),
      interPoint_mem_left (not_parallel_parallelThrough_left
          (not_parallel_lineOf_notMem B.property hB₁)
        (interPoint (not_parallel_lineAdd_aux hOI hB₁ A)))⟩
  · rintro ⟨P₁, h1, h2, h3⟩
    have hP₁ : P₁ = interPoint (not_parallel_lineAdd_aux hOI hB₁ A) :=
      (eq_interPoint_iff (not_parallel_lineAdd_aux hOI hB₁ A)).mpr ⟨h1, h2⟩
    subst hP₁
    exact Subtype.ext
      ((eq_interPoint_iff (not_parallel_parallelThrough_left
          (not_parallel_lineOf_notMem B.property hB₁)
        (interPoint (not_parallel_lineAdd_aux hOI hB₁ A)))).mpr ⟨h3, C.property⟩)

/-- Characterization of the point `lineMul hOI hB₁ A B` via intermediate point `P₁`. -/
lemma eq_lineMul_iff {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : LinePoint (lineOf L hOI)) :
    C = lineMul hOI hB₁ A B ↔
      ∃ P₁ : P, P₁ ∈ parallelThrough A.val
          (directionOf P (lineOf L (show I ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_right hOI)))) ∧
        P₁ ∈ lineOf L (show O ≠ B₁ from fun e ↦ hB₁ (e ▸ mem_lineOf_left hOI)) ∧
        C.val ∈ parallelThrough P₁
          (directionOf P (lineOf L (show B.val ≠ B₁ from fun e ↦ hB₁ (e ▸ B.property)))) := by
  rw [lineMul_def]
  constructor
  · rintro rfl
    refine ⟨interPoint (not_parallel_lineMul_aux hOI hB₁ A),
      interPoint_mem_left (not_parallel_lineMul_aux hOI hB₁ A),
      interPoint_mem_right (not_parallel_lineMul_aux hOI hB₁ A),
      interPoint_mem_left (not_parallel_parallelThrough_left
          (not_parallel_lineOf_notMem B.property hB₁)
        (interPoint (not_parallel_lineMul_aux hOI hB₁ A)))⟩
  · rintro ⟨P₁, h1, h2, h3⟩
    have hP₁ : P₁ = interPoint (not_parallel_lineMul_aux hOI hB₁ A) :=
      (eq_interPoint_iff (not_parallel_lineMul_aux hOI hB₁ A)).mpr ⟨h1, h2⟩
    subst hP₁
    exact Subtype.ext
      ((eq_interPoint_iff (not_parallel_parallelThrough_left
          (not_parallel_lineOf_notMem B.property hB₁)
        (interPoint (not_parallel_lineMul_aux hOI hB₁ A)))).mpr ⟨h3, C.property⟩)

end LineArithmetic

end AffinePlane

section SkewFieldOps

/-- Skew-field (division-ring) axioms for algebraic operations `(zero, one, add, mul)` on a type
`α`, expressed cleanly in seven conjuncts. -/
def IsSkewFieldOps (α : Type*) (zero one : α) (add mul : α → α → α) : Prop :=
  (∀ a b c : α, add (add a b) c = add a (add b c)) ∧
  (∀ a b : α, add a b = add b a) ∧
  (∀ a : α, add zero a = a ∧ ∃ b : α, add a b = zero) ∧
  (∀ a b c : α, mul (mul a b) c = mul a (mul b c)) ∧
  (∀ a : α, mul one a = a ∧ mul a one = a) ∧
  (∀ a : α, a ≠ zero → ∃ b : α, mul a b = one ∧ mul b a = one) ∧
  (∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c) ∧
    mul (add a b) c = add (mul a c) (mul b c))

/-- Definitional unfolding of `Configuration.IsSkewFieldOps`. -/
lemma isSkewFieldOps_def (α : Type*) (zero one : α) (add mul : α → α → α) :
    IsSkewFieldOps α zero one add mul =
      ((∀ a b c : α, add (add a b) c = add a (add b c)) ∧
      (∀ a b : α, add a b = add b a) ∧
      (∀ a : α, add zero a = a ∧ ∃ b : α, add a b = zero) ∧
      (∀ a b c : α, mul (mul a b) c = mul a (mul b c)) ∧
      (∀ a : α, mul one a = a ∧ mul a one = a) ∧
      (∀ a : α, a ≠ zero → ∃ b : α, mul a b = one ∧ mul b a = one) ∧
      (∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c) ∧
        mul (add a b) c = add (mul a c) (mul b c))) := by
  unfold IsSkewFieldOps; rfl

/-- Build a Mathlib `DivisionRing α` whose `0`, `1`, `+`, `*` are `zero`, `one`, `add`, `mul`
from `IsSkewFieldOps` and `zero ≠ one`. -/
@[expose, instance_reducible]
noncomputable def IsSkewFieldOps.toDivisionRing {α : Type*} {zero one : α} {add mul : α → α → α}
    (h : IsSkewFieldOps α zero one add mul) (hne : zero ≠ one) : DivisionRing α := by
  classical
  have h' : (∀ a b c : α, add (add a b) c = add a (add b c)) ∧
      (∀ a b : α, add a b = add b a) ∧
      (∀ a : α, add zero a = a ∧ ∃ b : α, add a b = zero) ∧
      (∀ a b c : α, mul (mul a b) c = mul a (mul b c)) ∧
      (∀ a : α, mul one a = a ∧ mul a one = a) ∧
      (∀ a : α, a ≠ zero → ∃ b : α, mul a b = one ∧ mul b a = one) ∧
      (∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c) ∧
        mul (add a b) c = add (mul a c) (mul b c)) :=
    isSkewFieldOps_def α zero one add mul ▸ h
  rcases h' with ⟨hadd_assoc, hadd_comm, hzero_neg, hmul_assoc, hone, hinv, hdistrib⟩
  have hadd_zero : ∀ a : α, add a zero = a := fun a ↦ (hadd_comm a zero).trans (hzero_neg a).1
  have hneg_add : ∀ a : α, add (hzero_neg a).2.choose a = zero := fun a ↦
    (hadd_comm _ a).trans (hzero_neg a).2.choose_spec
  have hadd_left_cancel : ∀ a b c : α, add a b = add a c → b = c := fun a b c hab ↦ by
    have h1 := congrArg (add (hzero_neg a).2.choose) hab
    rw [← hadd_assoc, ← hadd_assoc, hneg_add, (hzero_neg _).1, (hzero_neg _).1] at h1
    exact h1
  have hzero_mul : ∀ a : α, mul zero a = zero := fun a ↦ by
    have h1 : add (mul zero a) (mul zero a) = add (mul zero a) zero := by
      calc add (mul zero a) (mul zero a)
          = mul (add zero zero) a := ((hdistrib zero zero a).2).symm
        _ = mul zero a := by rw [(hzero_neg zero).1]
        _ = add (mul zero a) zero := (hadd_zero _).symm
    exact hadd_left_cancel _ _ _ h1
  have hmul_zero : ∀ a : α, mul a zero = zero := fun a ↦ by
    have h1 : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
      calc add (mul a zero) (mul a zero)
          = mul a (add zero zero) := ((hdistrib a zero zero).1).symm
        _ = mul a zero := by rw [(hzero_neg zero).1]
        _ = add (mul a zero) zero := (hadd_zero _).symm
    exact hadd_left_cancel _ _ _ h1
  let _ : Zero α := ⟨zero⟩
  let _ : One α := ⟨one⟩
  let _ : Add α := ⟨add⟩
  let _ : Mul α := ⟨mul⟩
  let _ : Neg α := ⟨fun a ↦ (hzero_neg a).2.choose⟩
  let invFn : α → α := fun a ↦ if ha : a = zero then zero else (hinv a ha).choose
  refine
    { zero := zero
      one := one
      add := add
      mul := mul
      neg := fun a ↦ (hzero_neg a).2.choose
      inv := invFn
      add_assoc := hadd_assoc
      zero_add := fun a ↦ (hzero_neg a).1
      add_zero := hadd_zero
      neg_add_cancel := hneg_add
      add_comm := hadd_comm
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := hmul_assoc
      one_mul := fun a ↦ (hone a).1
      mul_one := fun a ↦ (hone a).2
      zero_mul := hzero_mul
      mul_zero := hmul_zero
      left_distrib := fun a b c ↦ (hdistrib a b c).1
      right_distrib := fun a b c ↦ (hdistrib a b c).2
      exists_pair_ne := ⟨zero, one, hne⟩
      inv_zero := by change invFn zero = zero; simp [invFn]
      mul_inv_cancel := fun a ha ↦ by
        change mul a (invFn a) = one
        dsimp only [invFn]
        split_ifs with h0
        · exact False.elim (ha h0)
        · exact (hinv a h0).choose_spec.1
      nnqsmul := _
      qsmul := _ }

/-- Build a Mathlib `Field α` from `IsSkewFieldOps` when `mul` is commutative. -/
@[expose, instance_reducible]
noncomputable def IsSkewFieldOps.toField {α : Type*} {zero one : α} {add mul : α → α → α}
    (h : IsSkewFieldOps α zero one add mul) (hne : zero ≠ one)
    (hmul_comm : ∀ a b : α, mul a b = mul b a) : Field α :=
  { h.toDivisionRing hne with mul_comm := hmul_comm }

end SkewFieldOps

end Configuration

end
