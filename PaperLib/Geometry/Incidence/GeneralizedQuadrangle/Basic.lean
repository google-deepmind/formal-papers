module

public import PaperLib.Combinatorics.Configuration.Tactical

/-!
# Thick Generalized Quadrangles, Collinearity, Regularity, Symmetries, and Derived Planes

Foundational theory of general (possibly infinite) thick generalized quadrangles
`Configuration.IsGeneralizedQuadrangle` on `(P, L)` with `[Membership P L]`.

## Main declarations

- `Configuration.IsGeneralizedQuadrangle`, `Configuration.isGeneralizedQuadrangle_iff`,
  `Configuration.IsGeneralizedQuadrangle.instNondegenerate`,
  `Configuration.IsGeneralizedQuadrangle.dual`, `Configuration.IsGeneralizedQuadrangle.projPoint`,
  `Configuration.IsGeneralizedQuadrangle.projLine`: thick generalized quadrangle axioms,
  duality, and canonical projection maps.
- `Configuration.HasNoTriangles`, `Configuration.ExistsApartmentContaining`,
  `Configuration.HasPentagon`, `Configuration.isGeneralizedQuadrangle_iff_cycleAxioms`:
  equivalence with Thas's incidence cycle axioms.
- `Configuration.IsSubquadrangle`, `Configuration.IsIdealSubquadrangle`: subquadrangles and ideal
  subquadrangles.
- `Configuration.Collinear`, `Configuration.perp`, `Configuration.setPerp`,
  `Configuration.IsRegularPair`, `Configuration.IsRegularPoint`, `Configuration.Concurrent`,
  `Configuration.linePerp`, `Configuration.lineSetPerp`, `Configuration.IsRegularLine`:
  collinearity, perpendicular sets, double-perp regularity, and dual line-regularity.
- `Configuration.pointSymmetryGroup`, `Configuration.lineSymmetryGroup`,
  `Configuration.IsCenterOfSymmetry`, `Configuration.IsAxisOfSymmetry`,
  `Configuration.IsCenterOfSymmetry.isRegularPoint`,
  `Configuration.IsAxisOfSymmetry.isRegularLine`: symmetry subgroups, centers and axes of symmetry,
  and sharp transitivity and regularity of centers and axes of symmetry.
- `Configuration.DerivedPlanePoint`, `Configuration.DerivedPlaneLine`,
  `Configuration.IsProjectivePoint`, `Configuration.IsRegularPoint.partialLinear_derivedPlane`:
  derived projective plane $\Gamma_x$ at a point $x$, partial linearity for regular points, and
  projectivity.
- `Configuration.SymplecticTwoPoint`, `Configuration.SymplecticTwoLine`,
  `Configuration.instIsGeneralizedQuadrangleSymplecticTwo`,
  `Configuration.not_isGeneralizedQuadrangle_fanoCyclic`,
  `Configuration.not_isGeneralizedQuadrangle_gridTwo`: positive (`W(2)`) and negative (Fano
  plane, `2 × 2` grid) `[Nontrivial]` witnesses.

## References

* Koen Thas, *Infinite cyclic projective skew translation quadrangles do not exist*,
  arXiv:2206.06812 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

section GeneralizedQuadrangleAxioms

/-- A point-line configuration `(P, L)` is a thick *generalized quadrangle* if it is partial
linear, has nonempty points, every non-incident point-line pair `(p, l)` admits a unique point
`q ∈ l` collinear with `p`, every line contains at least three pairwise distinct points, and every
point lies on at least three pairwise distinct lines. -/
class IsGeneralizedQuadrangle (P L : Type*) [Membership P L] : Prop extends PartialLinear P L where
  /-- There exists at least one point. -/
  nonempty_points : Nonempty P
  /-- Unique collinear point on `l` for `p ∉ l`. -/
  existsUnique_proj : ∀ {p : P} {l : L}, p ∉ l → ∃! q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m
  /-- Every line contains at least three pairwise distinct points. -/
  three_le_pointsOn : ∀ l : L, ∃ p₁ p₂ p₃ : P,
    p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃
  /-- Every point lies on at least three pairwise distinct lines. -/
  three_le_linesThrough : ∀ p : P, ∃ l₁ l₂ l₃ : L,
    p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `Configuration.IsGeneralizedQuadrangle`. -/
@[simp, grind =] lemma isGeneralizedQuadrangle_iff :
    IsGeneralizedQuadrangle P L ↔ PartialLinear P L ∧ Nonempty P ∧
      (∀ {p : P} {l : L}, p ∉ l → ∃! q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m) ∧
      (∀ l : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃) ∧
      (∀ p : P, ∃ l₁ l₂ l₃ : L, p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃) :=
  ⟨fun h ↦ ⟨h.toPartialLinear, h.nonempty_points, h.existsUnique_proj,
     h.three_le_pointsOn, h.three_le_linesThrough⟩,
   fun ⟨_, hne, hproj, hpts, hlns⟩ ↦ ⟨hne, hproj, hpts, hlns⟩⟩

/-- Every thick generalized quadrangle is a `Configuration.Nondegenerate` configuration. -/
instance IsGeneralizedQuadrangle.instNondegenerate [hQ : IsGeneralizedQuadrangle P L] :
    Nondegenerate P L where
  exists_point l := by
    classical
    rcases hQ.three_le_pointsOn l with ⟨p₁, _, _, hp₁, _⟩
    rcases hQ.three_le_linesThrough p₁ with ⟨m₁, m₂, _, hm₁, hm₂, _, hm₁₂, _⟩
    obtain ⟨m, hml, hpm⟩ : ∃ m : L, m ≠ l ∧ p₁ ∈ m :=
      if h : m₁ = l then ⟨m₂, fun h' ↦ hm₁₂ (h.trans h'.symm), hm₂⟩ else ⟨m₁, h, hm₁⟩
    rcases hQ.three_le_pointsOn m with ⟨q₁, q₂, _, hq₁m, hq₂m, _, hq₁₂, _⟩
    by_cases hqp : q₁ = p₁
    · exact ⟨q₂, fun hq₂l ↦ hml (PartialLinear.eq_of_ne_point hq₁₂.symm
        hq₂m (hqp ▸ hpm) hq₂l (hqp ▸ hp₁))⟩
    · exact ⟨q₁, fun hq₁l ↦ hml (PartialLinear.eq_of_ne_point hqp hq₁m hpm hq₁l hp₁)⟩
  exists_line p := by
    classical
    rcases hQ.three_le_linesThrough p with ⟨l₁, _, _, hpl₁, _⟩
    rcases hQ.three_le_pointsOn l₁ with ⟨q₁, q₂, _, hq₁, hq₂, _, hq₁₂, _⟩
    obtain ⟨q, hqp, hql₁⟩ : ∃ q : P, q ≠ p ∧ q ∈ l₁ :=
      if h : q₁ = p then ⟨q₂, fun h' ↦ hq₁₂ (h.trans h'.symm), hq₂⟩ else ⟨q₁, h, hq₁⟩
    rcases hQ.three_le_linesThrough q with ⟨m₁, m₂, _, hm₁, hm₂, _, hm₁₂, _⟩
    by_cases hml : m₁ = l₁
    · exact ⟨m₂, fun hpm₂ ↦ hm₁₂ (PartialLinear.eq_of_ne_point hqp
        (hml ▸ hql₁) (hml ▸ hpl₁) hm₂ hpm₂)⟩
    · exact ⟨m₁, fun hpm₁ ↦ hml (PartialLinear.eq_of_ne_point hqp hm₁ hpm₁ hql₁ hpl₁)⟩
  eq_or_eq := PartialLinear.eq_or_eq

namespace IsGeneralizedQuadrangle

/-- The line carrier of a thick generalized quadrangle is nonempty. -/
theorem nonempty_lines [hQ : IsGeneralizedQuadrangle P L] : Nonempty L :=
  let ⟨p⟩ := hQ.nonempty_points; let ⟨l, _⟩ := hQ.three_le_linesThrough p; ⟨l⟩

/-- The point carrier of a thick generalized quadrangle is nontrivial (`|P| ≥ 3`). -/
theorem nontrivial_points [hQ : IsGeneralizedQuadrangle P L] : Nontrivial P :=
  let ⟨l⟩ := nonempty_lines (P := P) (L := L)
  let ⟨p₁, p₂, _, _, _, _, hne, _⟩ := hQ.three_le_pointsOn l; ⟨⟨p₁, p₂, hne⟩⟩

/-- The line carrier of a thick generalized quadrangle is nontrivial (`|L| ≥ 3`). -/
theorem nontrivial_lines [hQ : IsGeneralizedQuadrangle P L] : Nontrivial L :=
  let ⟨p⟩ := hQ.nonempty_points
  let ⟨l₁, l₂, _, _, _, _, hne, _⟩ := hQ.three_le_linesThrough p; ⟨⟨l₁, l₂, hne⟩⟩

/-- The dual configuration `(Dual L, Dual P)` of a thick generalized quadrangle is a thick
generalized quadrangle. -/
instance dual [hQ : IsGeneralizedQuadrangle P L] : IsGeneralizedQuadrangle (Dual L) (Dual P) where
  nonempty_points := ⟨Dual.toDual (nonempty_lines (P := P) (L := L)).some⟩
  existsUnique_proj {l p} hlp := by
    change Dual.ofDual p ∉ Dual.ofDual l at hlp
    obtain ⟨q, ⟨hql, m, hpm, hqm⟩, huniq⟩ := hQ.existsUnique_proj hlp
    refine ⟨Dual.toDual m, ⟨hpm, Dual.toDual q, hql, hqm⟩, fun m' ⟨hpm', q', hq'l, hq'm'⟩ ↦ ?_⟩
    have hqq' : Dual.ofDual q' = q := huniq (Dual.ofDual q') ⟨hq'l, Dual.ofDual m', hpm', hq'm'⟩
    exact Dual.ofDual.injective (PartialLinear.eq_of_ne_point
      (fun h : q = Dual.ofDual p ↦ hlp (h ▸ hql)) (hqq' ▸ hq'm') hpm' hqm hpm)
  three_le_pointsOn p := by
    rcases hQ.three_le_linesThrough (Dual.ofDual p) with ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
    exact ⟨Dual.toDual l₁, Dual.toDual l₂, Dual.toDual l₃, h₁, h₂, h₃,
      Dual.toDual.injective.ne h₁₂, Dual.toDual.injective.ne h₁₃, Dual.toDual.injective.ne h₂₃⟩
  three_le_linesThrough l := by
    rcases hQ.three_le_pointsOn (Dual.ofDual l) with ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
    exact ⟨Dual.toDual p₁, Dual.toDual p₂, Dual.toDual p₃, h₁, h₂, h₃,
      Dual.toDual.injective.ne h₁₂, Dual.toDual.injective.ne h₁₃, Dual.toDual.injective.ne h₂₃⟩

/-- Transport `Configuration.IsGeneralizedQuadrangle` across an incidence isomorphism. -/
lemma iso [IsGeneralizedQuadrangle P L] {P₂ L₂ : Type*} [Membership P₂ L₂]
    (e : Iso P L P₂ L₂) : IsGeneralizedQuadrangle P₂ L₂ where
  toPartialLinear := e.partialLinear
  nonempty_points := ⟨e.pointEquiv (nonempty_points (P := P) (L := L)).some⟩
  existsUnique_proj {p l} hpl := by
    have hpl' : e.pointEquiv.symm p ∉ e.lineEquiv.symm l :=
      fun h ↦ hpl (by simpa using e.mem_iff.mpr h)
    obtain ⟨q, ⟨hql, m, hpm, hqm⟩, huniq⟩ := existsUnique_proj hpl'
    refine ⟨e.pointEquiv q, ⟨e.pointEquiv_mem_iff.mpr hql, e.lineEquiv m,
      e.mem_lineEquiv_iff.mpr hpm, e.mem_iff.mpr hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦ ?_⟩
    exact e.pointEquiv.apply_symm_apply q' ▸ congrArg e.pointEquiv (huniq (e.pointEquiv.symm q')
      ⟨by simpa using e.symm.mem_iff.mpr hq'l, e.lineEquiv.symm m',
       by simpa using e.symm.mem_iff.mpr hpm', e.symm.mem_iff.mpr hq'm'⟩)
  three_le_pointsOn l := by
    obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      three_le_pointsOn (P := P) (e.lineEquiv.symm l)
    exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv p₃,
      e.pointEquiv_mem_iff.mpr h₁, e.pointEquiv_mem_iff.mpr h₂, e.pointEquiv_mem_iff.mpr h₃,
      e.pointEquiv.injective.ne h₁₂, e.pointEquiv.injective.ne h₁₃, e.pointEquiv.injective.ne h₂₃⟩
  three_le_linesThrough p := by
    obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
      three_le_linesThrough (L := L) (e.pointEquiv.symm p)
    exact ⟨e.lineEquiv l₁, e.lineEquiv l₂, e.lineEquiv l₃,
      e.mem_lineEquiv_iff.mpr h₁, e.mem_lineEquiv_iff.mpr h₂, e.mem_lineEquiv_iff.mpr h₃,
      e.lineEquiv.injective.ne h₁₂, e.lineEquiv.injective.ne h₁₃, e.lineEquiv.injective.ne h₂₃⟩

/-- Being a thick generalized quadrangle is invariant under incidence isomorphism. -/
lemma iso_iff {P₂ L₂ : Type*} [Membership P₂ L₂] (e : Iso P L P₂ L₂) :
    IsGeneralizedQuadrangle P L ↔ IsGeneralizedQuadrangle P₂ L₂ :=
  ⟨fun _ ↦ iso e, fun _ ↦ iso e.symm⟩

section Projections
variable [hQ : IsGeneralizedQuadrangle P L]

/-- Unique point `q ∈ l` collinear with `p` when `p ∉ l`. -/
noncomputable def projPoint {p : P} {l : L} (hpl : p ∉ l) : P := (hQ.existsUnique_proj hpl).choose

/-- Definitional unfolding of `projPoint`. -/
lemma projPoint_def {p : P} {l : L} (hpl : p ∉ l) :
    projPoint hpl = (hQ.existsUnique_proj hpl).choose := rfl

/-- The projection point `projPoint hpl` lies on `l`. -/
@[simp] lemma projPoint_mem {p : P} {l : L} (hpl : p ∉ l) : projPoint hpl ∈ l :=
  (hQ.existsUnique_proj hpl).choose_spec.1.1

/-- The point `p` is collinear with `projPoint hpl`. -/
lemma projPoint_collinear {p : P} {l : L} (hpl : p ∉ l) :
    ∃ m : L, p ∈ m ∧ projPoint hpl ∈ m := (hQ.existsUnique_proj hpl).choose_spec.1.2

/-- Any point `q ∈ l` collinear with `p` equals `projPoint hpl`. -/
lemma projPoint_unique {p : P} {l : L} (hpl : p ∉ l) {q : P} (hql : q ∈ l)
    (hcol : ∃ m : L, p ∈ m ∧ q ∈ m) : q = projPoint hpl :=
  (hQ.existsUnique_proj hpl).choose_spec.2 q ⟨hql, hcol⟩

/-- Unique line through `p` and `projPoint hpl` when `p ∉ l`. -/
noncomputable def projLine {p : P} {l : L} (hpl : p ∉ l) : L := (projPoint_collinear hpl).choose

/-- Definitional unfolding of `projLine`. -/
lemma projLine_def {p : P} {l : L} (hpl : p ∉ l) :
    projLine hpl = (projPoint_collinear hpl).choose := rfl

/-- The point `p` lies on `projLine hpl`. -/
@[simp] lemma mem_projLine {p : P} {l : L} (hpl : p ∉ l) : p ∈ projLine hpl :=
  (projPoint_collinear hpl).choose_spec.1

/-- The projection point `projPoint hpl` lies on `projLine hpl`. -/
@[simp] lemma projPoint_mem_projLine {p : P} {l : L} (hpl : p ∉ l) :
    projPoint hpl ∈ projLine hpl := (projPoint_collinear hpl).choose_spec.2

/-- Any line `m` containing `p` and meeting `l` equals `projLine hpl`. -/
lemma projLine_unique {p : P} {l : L} (hpl : p ∉ l) {m : L} {q : P}
    (hpm : p ∈ m) (hqm : q ∈ m) (hql : q ∈ l) : m = projLine hpl := by
  have hq : q = projPoint hpl := projPoint_unique hpl hql ⟨m, hpm, hqm⟩
  exact PartialLinear.eq_of_ne_point (fun h : p = projPoint hpl ↦ hpl (h ▸ projPoint_mem hpl))
    hpm (hq ▸ hqm) (mem_projLine hpl) (projPoint_mem_projLine hpl)

/-- The projection line `projLine hpl` is distinct from `l`. -/
lemma projLine_ne {p : P} {l : L} (hpl : p ∉ l) : projLine hpl ≠ l :=
  fun h ↦ hpl (h ▸ mem_projLine hpl)

/-- Secant closure: a point collinear with two distinct points on `l` lies on `l`. -/
lemma mem_of_collinear_of_collinear {p₁ p₂ q : P} (hp : p₁ ≠ p₂) {l : L}
    (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) (hq₁ : ∃ m₁ : L, q ∈ m₁ ∧ p₁ ∈ m₁)
    (hq₂ : ∃ m₂ : L, q ∈ m₂ ∧ p₂ ∈ m₂) : q ∈ l := by
  by_contra hql
  exact hp ((projPoint_unique hql h₁ hq₁).trans (projPoint_unique hql h₂ hq₂).symm)

end Projections
end IsGeneralizedQuadrangle
end GeneralizedQuadrangleAxioms

section CycleAxiomsAndSubquadrangles
variable (P L : Type*) [Membership P L]

/-- An incidence configuration `(P, L)` *has no triangles* if it contains no closed `6`-cycle of
three distinct points and three distinct lines. -/
def HasNoTriangles : Prop :=
  ∀ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
    p₁ ∈ l₁ → p₂ ∈ l₁ → p₂ ∈ l₂ → p₃ ∈ l₂ → p₃ ∈ l₃ → p₁ ∈ l₃ → False

@[simp, grind =] lemma hasNoTriangles_iff :
    HasNoTriangles P L ↔ ∀ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ →
      p₁ ∈ l₁ → p₂ ∈ l₁ → p₂ ∈ l₂ → p₃ ∈ l₂ → p₃ ∈ l₃ → p₁ ∈ l₃ → False := Iff.rfl

/-- An incidence configuration `(P, L)` satisfies *apartment containment* if any two elements
`u, v : P ⊕ L` lie in a common ordinary quadrangle (`8`-cycle). -/
def ExistsApartmentContaining : Prop :=
  ∀ u v : P ⊕ L, ∃ (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L),
    p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
    l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₀ ≠ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
    p₀ ∈ l₀ ∧ p₁ ∈ l₀ ∧ p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₀ ∈ l₃ ∧
    (u = Sum.inl p₀ ∨ u = Sum.inl p₁ ∨ u = Sum.inl p₂ ∨ u = Sum.inl p₃ ∨
     u = Sum.inr l₀ ∨ u = Sum.inr l₁ ∨ u = Sum.inr l₂ ∨ u = Sum.inr l₃) ∧
    (v = Sum.inl p₀ ∨ v = Sum.inl p₁ ∨ v = Sum.inl p₂ ∨ v = Sum.inl p₃ ∨
     v = Sum.inr l₀ ∨ v = Sum.inr l₁ ∨ v = Sum.inr l₂ ∨ v = Sum.inr l₃)

/-- An incidence configuration `(P, L)` *has a pentagon* if it contains an ordinary `10`-cycle. -/
def HasPentagon : Prop :=
  ∃ (p₀ p₁ p₂ p₃ p₄ : P) (l₀ l₁ l₂ l₃ l₄ : L),
    p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₀ ≠ p₄ ∧ p₁ ≠ p₂ ∧
    p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
    l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₀ ≠ l₃ ∧ l₀ ≠ l₄ ∧ l₁ ≠ l₂ ∧
    l₁ ≠ l₃ ∧ l₁ ≠ l₄ ∧ l₂ ≠ l₃ ∧ l₂ ≠ l₄ ∧ l₃ ≠ l₄ ∧
    p₀ ∈ l₀ ∧ p₁ ∈ l₀ ∧ p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧
    p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₄ ∈ l₃ ∧ p₄ ∈ l₄ ∧ p₀ ∈ l₄

variable {P L}

private def IsApartment (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L) : Prop :=
  p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
  l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₀ ≠ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
  p₀ ∈ l₀ ∧ p₁ ∈ l₀ ∧ p₁ ∈ l₁ ∧ p₂ ∈ l₁ ∧ p₂ ∈ l₂ ∧ p₃ ∈ l₂ ∧ p₃ ∈ l₃ ∧ p₀ ∈ l₃

private def MemApt (u : P ⊕ L) (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L) : Prop :=
  u = Sum.inl p₀ ∨ u = Sum.inl p₁ ∨ u = Sum.inl p₂ ∨ u = Sum.inl p₃ ∨
  u = Sum.inr l₀ ∨ u = Sum.inr l₁ ∨ u = Sum.inr l₂ ∨ u = Sum.inr l₃

private lemma existsApartmentContaining_of_isApartment
    (h : ∀ u v : P ⊕ L, ∃ (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L),
      IsApartment p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ ∧
        MemApt u p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ ∧ MemApt v p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃) :
    ExistsApartmentContaining P L := fun u v ↦ by
  obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃,
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂,
     h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀⟩, hu, hv⟩ := h u v
  exact ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂,
    h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, h₂₀, hu, hv⟩

/-- Every thick generalized quadrangle has no triangles. -/
theorem IsGeneralizedQuadrangle.hasNoTriangles [hQ : IsGeneralizedQuadrangle P L] :
    HasNoTriangles P L := by
  intro p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ _ hp₂₃ hl₁₂ _ _ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
  have hp₃_not_l₁ : p₃ ∉ l₁ := fun h ↦ hl₁₂ (PartialLinear.eq_of_ne_point hp₂₃ h₂₁ h h₂₂ h₃₂)
  exact hp₁₂ ((hQ.existsUnique_proj hp₃_not_l₁).unique ⟨h₁₁, l₃, h₃₃, h₁₃⟩ ⟨h₂₁, l₂, h₃₂, h₂₂⟩)

private lemma exists_ne_point_on [hQ : IsGeneralizedQuadrangle P L] (l : L) (p : P) :
    ∃ q : P, q ∈ l ∧ q ≠ p := by
  classical
  rcases hQ.three_le_pointsOn l with ⟨p₁, p₂, _, hp₁, hp₂, _, hp₁₂, _⟩
  exact if h : p₁ = p then ⟨p₂, hp₂, fun h' ↦ hp₁₂ (h.trans h'.symm)⟩ else ⟨p₁, hp₁, h⟩

private lemma exists_ne_two_points_on [hQ : IsGeneralizedQuadrangle P L] (l : L) (p q : P) :
    ∃ r : P, r ∈ l ∧ r ≠ p ∧ r ≠ q := by
  classical
  rcases hQ.three_le_pointsOn l with ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
  by_cases hp₁ : p₁ = p
  · exact if hq₂ : p₂ = q then
      ⟨p₃, h₃, fun h ↦ h₁₃ (hp₁.trans h.symm), fun h ↦ h₂₃ (hq₂.trans h.symm)⟩
    else ⟨p₂, h₂, fun h ↦ h₁₂ (hp₁.trans h.symm), hq₂⟩
  · by_cases hq₁ : p₁ = q
    · exact if hp₂ : p₂ = p then
        ⟨p₃, h₃, fun h ↦ h₂₃ (hp₂.trans h.symm), fun h ↦ h₁₃ (hq₁.trans h.symm)⟩
      else ⟨p₂, h₂, hp₂, fun h ↦ h₁₂ (hq₁.trans h.symm)⟩
    · exact ⟨p₁, h₁, hp₁, hq₁⟩

private lemma exists_ne_line_through [hQ : IsGeneralizedQuadrangle P L] (p : P) (l : L) :
    ∃ m : L, p ∈ m ∧ m ≠ l := by
  classical
  rcases hQ.three_le_linesThrough p with ⟨l₁, l₂, _, hl₁, hl₂, _, hl₁₂, _⟩
  exact if h : l₁ = l then ⟨l₂, hl₂, fun h' ↦ hl₁₂ (h.trans h'.symm)⟩ else ⟨l₁, hl₁, h⟩

private lemma exists_ne_two_lines_through [IsGeneralizedQuadrangle P L] (p : P) (l m : L) :
    ∃ n : L, p ∈ n ∧ n ≠ l ∧ n ≠ m :=
  let ⟨n, hn, h₁, h₂⟩ := exists_ne_two_points_on (P := Dual L) (L := Dual P)
    (Dual.toDual p) (Dual.toDual l) (Dual.toDual m)
  ⟨Dual.ofDual n, hn, fun h ↦ h₁ (Dual.ofDual.injective.eq_iff.mp h),
    fun h ↦ h₂ (Dual.ofDual.injective.eq_iff.mp h)⟩

private lemma exists_apartment_of_noncollinear [hQ : IsGeneralizedQuadrangle P L]
    {p q : P} (hnc : ¬ ∃ l : L, p ∈ l ∧ q ∈ l) :
    ∃ (p₁ p₃ : P) (l₀ l₁ l₂ l₃ : L), IsApartment p p₁ q p₃ l₀ l₁ l₂ l₃ := by
  rcases hQ.three_le_linesThrough p with ⟨l₀, l₃, _, hpl₀, hpl₃, _, hl₀₃, _⟩
  have hql₀ : q ∉ l₀ := fun h ↦ hnc ⟨l₀, hpl₀, h⟩
  have hql₃ : q ∉ l₃ := fun h ↦ hnc ⟨l₃, hpl₃, h⟩
  let p₁ := IsGeneralizedQuadrangle.projPoint hql₀
  let l₁ := IsGeneralizedQuadrangle.projLine hql₀
  let p₃ := IsGeneralizedQuadrangle.projPoint hql₃
  let l₂ := IsGeneralizedQuadrangle.projLine hql₃
  have hp₁l₀ := IsGeneralizedQuadrangle.projPoint_mem hql₀
  have hql₁ := IsGeneralizedQuadrangle.mem_projLine hql₀
  have hp₁l₁ := IsGeneralizedQuadrangle.projPoint_mem_projLine hql₀
  have hp₃l₃ := IsGeneralizedQuadrangle.projPoint_mem hql₃
  have hql₂ := IsGeneralizedQuadrangle.mem_projLine hql₃
  have hp₃l₂ := IsGeneralizedQuadrangle.projPoint_mem_projLine hql₃
  have hpp₁ : p ≠ p₁ := by rintro rfl; exact hnc ⟨l₁, hp₁l₁, hql₁⟩
  have hp₁p₃ : p₁ ≠ p₃ := fun h ↦
    hl₀₃ (PartialLinear.eq_of_ne_point hpp₁ hpl₀ hp₁l₀ hpl₃ (h ▸ hp₃l₃))
  have hl₁₂ : l₁ ≠ l₂ := fun hl₁₂ ↦ by
    have hpl₁ : p ∉ l₁ := fun h ↦ hnc ⟨l₁, h, hql₁⟩
    exact hp₁p₃ ((IsGeneralizedQuadrangle.projPoint_unique hpl₁ hp₁l₁ ⟨l₀, hpl₀, hp₁l₀⟩).trans
      (IsGeneralizedQuadrangle.projPoint_unique hpl₁ (hl₁₂ ▸ hp₃l₂) ⟨l₃, hpl₃, hp₃l₃⟩).symm)
  exact ⟨p₁, p₃, l₀, l₁, l₂, l₃, hpp₁, (by rintro rfl; exact hnc ⟨l₀, hpl₀, hpl₀⟩),
    (by rintro rfl; exact hnc ⟨l₂, hp₃l₂, hql₂⟩), (fun h : p₁ = q ↦ hql₀ (h ▸ hp₁l₀)), hp₁p₃,
    (fun h : q = p₃ ↦ hql₃ (h ▸ hp₃l₃)), (IsGeneralizedQuadrangle.projLine_ne hql₀).symm,
    (fun h : l₀ = l₂ ↦ hql₀ (h ▸ hql₂)), hl₀₃, hl₁₂, (fun h : l₁ = l₃ ↦ hql₃ (h ▸ hql₁)),
    IsGeneralizedQuadrangle.projLine_ne hql₃, hpl₀, hp₁l₀, hp₁l₁, hql₁, hql₂, hp₃l₂, hp₃l₃, hpl₃⟩

private lemma exists_apartment_of_collinear [IsGeneralizedQuadrangle P L]
    {p q : P} {l : L} (hpq : p ≠ q) (hpl : p ∈ l) (hql : q ∈ l) :
    ∃ (p₂ p₃ : P) (l₁ l₂ l₃ : L), IsApartment p q p₂ p₃ l l₁ l₂ l₃ := by
  obtain ⟨n, hqn, hnl⟩ := exists_ne_line_through q l
  obtain ⟨r, hrn, hrq⟩ := exists_ne_point_on n q
  have hpn : p ∉ n := fun hpn ↦ hnl (PartialLinear.eq_of_ne_point hpq hpn hqn hpl hql)
  have hnc : ¬ ∃ k : L, p ∈ k ∧ r ∈ k := fun ⟨k, hpk, hrk⟩ ↦
    hrq ((IsGeneralizedQuadrangle.projPoint_unique hpn hrn ⟨k, hpk, hrk⟩).trans
      (IsGeneralizedQuadrangle.projPoint_unique hpn hqn ⟨l, hpl, hql⟩).symm)
  obtain ⟨m, hpm, hml⟩ := exists_ne_line_through p l
  have hrm : r ∉ m := fun hrm ↦ hnc ⟨m, hpm, hrm⟩
  let s := IsGeneralizedQuadrangle.projPoint hrm
  let l₂ := IsGeneralizedQuadrangle.projLine hrm
  have hsm := IsGeneralizedQuadrangle.projPoint_mem hrm
  have hrl₂ := IsGeneralizedQuadrangle.mem_projLine hrm
  have hsl₂ := IsGeneralizedQuadrangle.projPoint_mem_projLine hrm
  have hqs : q ≠ s := fun h ↦ hml (PartialLinear.eq_of_ne_point hpq hpm (h ▸ hsm) hpl hql)
  have hnl₂ : n ≠ l₂ := fun h ↦
    hqs ((IsGeneralizedQuadrangle.projPoint_unique hpn hqn ⟨l, hpl, hql⟩).trans
      (IsGeneralizedQuadrangle.projPoint_unique hpn (h ▸ hsl₂) ⟨m, hpm, hsm⟩).symm)
  exact ⟨r, s, n, l₂, m, hpq, (fun h : p = r ↦ hnc ⟨l, hpl, h ▸ hpl⟩),
    (by rintro rfl; exact hnc ⟨l₂, hsl₂, hrl₂⟩), hrq.symm, hqs, (fun h : r = s ↦ hrm (h ▸ hsm)),
    hnl.symm, (fun h : l = l₂ ↦ hnc ⟨l, hpl, h ▸ hrl₂⟩), hml.symm,
    hnl₂, (fun h : n = m ↦ hnc ⟨m, hpm, h ▸ hrn⟩), IsGeneralizedQuadrangle.projLine_ne hrm,
    hpl, hql, hqn, hrn, hrl₂, hsl₂, hsm, hpm⟩

private lemma exists_apartment_of_points [IsGeneralizedQuadrangle P L] (p q : P) :
    ∃ (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L), IsApartment p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ ∧
      (p = p₀ ∨ p = p₁ ∨ p = p₂ ∨ p = p₃) ∧ (q = p₀ ∨ q = p₁ ∨ q = p₂ ∨ q = p₃) := by
  classical
  by_cases hcol : ∃ l : L, p ∈ l ∧ q ∈ l
  · obtain ⟨l, hpl, hql⟩ := hcol
    by_cases hpq : p = q
    · obtain ⟨q', hq'l, hq'p⟩ := exists_ne_point_on l p
      obtain ⟨p₂, p₃, l₁, l₂, l₃, hA⟩ := exists_apartment_of_collinear hq'p.symm hpl hq'l
      exact ⟨p, q', p₂, p₃, l, l₁, l₂, l₃, hA, Or.inl rfl, Or.inl hpq.symm⟩
    · obtain ⟨p₂, p₃, l₁, l₂, l₃, hA⟩ := exists_apartment_of_collinear hpq hpl hql
      exact ⟨p, q, p₂, p₃, l, l₁, l₂, l₃, hA, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · obtain ⟨p₁, p₃, l₀, l₁, l₂, l₃, hA⟩ := exists_apartment_of_noncollinear hcol
    exact ⟨p, p₁, q, p₃, l₀, l₁, l₂, l₃, hA, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩

private lemma exists_apartment_of_point_line [IsGeneralizedQuadrangle P L] (p : P) (l : L) :
    ∃ (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L), IsApartment p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ ∧
      (p = p₀ ∨ p = p₁ ∨ p = p₂ ∨ p = p₃) ∧ (l = l₀ ∨ l = l₁ ∨ l = l₂ ∨ l = l₃) := by
  classical
  by_cases hpl : p ∈ l
  · obtain ⟨q, hql, hqp⟩ := exists_ne_point_on l p
    obtain ⟨p₂, p₃, l₁, l₂, l₃, hA⟩ := exists_apartment_of_collinear hqp.symm hpl hql
    exact ⟨p, q, p₂, p₃, l, l₁, l₂, l₃, hA, Or.inl rfl, Or.inl rfl⟩
  · let q := IsGeneralizedQuadrangle.projPoint hpl
    let m := IsGeneralizedQuadrangle.projLine hpl
    have hql := IsGeneralizedQuadrangle.projPoint_mem hpl
    have hpm := IsGeneralizedQuadrangle.mem_projLine hpl
    have hqm := IsGeneralizedQuadrangle.projPoint_mem_projLine hpl
    obtain ⟨r, hrl, hrq⟩ := exists_ne_point_on l q
    obtain ⟨n, hrn, hnl⟩ := exists_ne_line_through r l
    have hpn : p ∉ n :=
      fun hpn ↦ hrq (IsGeneralizedQuadrangle.projPoint_unique hpl hrl ⟨n, hpn, hrn⟩)
    let s := IsGeneralizedQuadrangle.projPoint hpn
    let l₂ := IsGeneralizedQuadrangle.projLine hpn
    have hsn := IsGeneralizedQuadrangle.projPoint_mem hpn
    have hpl₂ := IsGeneralizedQuadrangle.mem_projLine hpn
    have hsl₂ := IsGeneralizedQuadrangle.projPoint_mem_projLine hpn
    have hrs : r ≠ s :=
      fun h ↦ hrq (IsGeneralizedQuadrangle.projPoint_unique hpl hrl ⟨l₂, hpl₂, h ▸ hsl₂⟩)
    have hml₂ : m ≠ l₂ := fun hml₂ ↦ by
      have hqn : q ∉ n := fun hqn ↦ hnl (PartialLinear.eq_of_ne_point hrq.symm hqn hrn hql hrl)
      exact hrs ((IsGeneralizedQuadrangle.projPoint_unique hqn hrn ⟨l, hql, hrl⟩).trans
        (IsGeneralizedQuadrangle.projPoint_unique hqn hsn ⟨m, hqm, hml₂ ▸ hsl₂⟩).symm)
    exact ⟨p, q, r, s, m, l, n, l₂, ⟨(fun h : p = q ↦ hpl (h ▸ hql)),
      (fun h : p = r ↦ hpl (h ▸ hrl)), (fun h : p = s ↦ hpn (h ▸ hsn)), hrq.symm,
      (fun h : q = s ↦ hnl (PartialLinear.eq_of_ne_point hrq.symm (h ▸ hsn) hrn hql hrl)), hrs,
      IsGeneralizedQuadrangle.projLine_ne hpl, (fun h : m = n ↦ hpn (h ▸ hpm)), hml₂, hnl.symm,
      (fun h : l = l₂ ↦ hpl (h ▸ hpl₂)), (IsGeneralizedQuadrangle.projLine_ne hpn).symm,
      hpm, hqm, hql, hrl, hrn, hsn, hsl₂, hpl₂⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-- Every thick generalized quadrangle contains an apartment through any two elements of `P ⊕ L`. -/
theorem IsGeneralizedQuadrangle.existsApartmentContaining [IsGeneralizedQuadrangle P L] :
    ExistsApartmentContaining P L :=
  existsApartmentContaining_of_isApartment fun u v ↦ by
    rcases u with p | l <;> rcases v with q | m
    · obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hA, hp, hq⟩ := exists_apartment_of_points (L := L) p q
      exact ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hA,
        by rcases hp with rfl | rfl | rfl | rfl <;> simp [MemApt],
        by rcases hq with rfl | rfl | rfl | rfl <;> simp [MemApt]⟩
    · obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hA, hp, hm⟩ := exists_apartment_of_point_line p m
      exact ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hA,
        by rcases hp with rfl | rfl | rfl | rfl <;> simp [MemApt],
        by rcases hm with rfl | rfl | rfl | rfl <;> simp [MemApt]⟩
    · obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hA, hq, hl⟩ := exists_apartment_of_point_line q l
      exact ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hA,
        by rcases hl with rfl | rfl | rfl | rfl <;> simp [MemApt],
        by rcases hq with rfl | rfl | rfl | rfl <;> simp [MemApt]⟩
    · obtain ⟨l₀, l₁, l₂, l₃, p₀, p₁, p₂, p₃,
        ⟨hl₀₁, hl₀₂, hl₀₃, hl₁₂, hl₁₃, hl₂₃, hp₀₁, hp₀₂, hp₀₃, hp₁₂, hp₁₃, hp₂₃,
         h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hl, hm⟩ :=
        exists_apartment_of_points (P := Dual L) (L := Dual P) (Dual.toDual l) (Dual.toDual m)
      have hconv : ∀ {x : L}, (Dual.toDual x = l₀ ∨ Dual.toDual x = l₁ ∨
          Dual.toDual x = l₂ ∨ Dual.toDual x = l₃) → MemApt (Sum.inr x)
          (Dual.ofDual p₀) (Dual.ofDual p₁) (Dual.ofDual p₂) (Dual.ofDual p₃)
          (Dual.ofDual l₁) (Dual.ofDual l₂) (Dual.ofDual l₃) (Dual.ofDual l₀) := fun {x} hx ↦ by
        rcases hx with h | h | h | h <;>
          simp [MemApt, show x = Dual.ofDual _ from congrArg Dual.ofDual h]
      exact ⟨Dual.ofDual p₀, Dual.ofDual p₁, Dual.ofDual p₂, Dual.ofDual p₃,
        Dual.ofDual l₁, Dual.ofDual l₂, Dual.ofDual l₃, Dual.ofDual l₀,
        ⟨Dual.ofDual.injective.ne hp₀₁, Dual.ofDual.injective.ne hp₀₂,
         Dual.ofDual.injective.ne hp₀₃, Dual.ofDual.injective.ne hp₁₂,
         Dual.ofDual.injective.ne hp₁₃, Dual.ofDual.injective.ne hp₂₃,
         Dual.ofDual.injective.ne hl₁₂, Dual.ofDual.injective.ne hl₁₃,
         Dual.ofDual.injective.ne hl₀₁.symm, Dual.ofDual.injective.ne hl₂₃,
         Dual.ofDual.injective.ne hl₀₂.symm, Dual.ofDual.injective.ne hl₀₃.symm,
         h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₁⟩, hconv hl, hconv hm⟩

/-- Every thick generalized quadrangle contains an ordinary pentagon. -/
theorem IsGeneralizedQuadrangle.hasPentagon [hQ : IsGeneralizedQuadrangle P L] :
    HasPentagon P L := by
  obtain ⟨p₀⟩ := hQ.nonempty_points
  rcases hQ.three_le_linesThrough p₀ with ⟨l₀, l₄, _, hp₀l₀, hp₀l₄, _, hl₀₄, _⟩
  obtain ⟨p₁, hp₁l₀, hp₁₀⟩ := exists_ne_point_on l₀ p₀
  obtain ⟨l₁, hp₁l₁, hl₁₀⟩ := exists_ne_line_through p₁ l₀
  obtain ⟨p₂, hp₂l₁, hp₂₁⟩ := exists_ne_point_on l₁ p₁
  have hp₂_not_l₀ : p₂ ∉ l₀ := fun h ↦ hl₁₀ (PartialLinear.eq_of_ne_point hp₂₁ hp₂l₁ hp₁l₁ h hp₁l₀)
  have hp₂_not_l₄ : p₂ ∉ l₄ := fun h ↦ hp₁₀
    ((projPoint_unique hp₂_not_l₀ hp₁l₀ ⟨l₁, hp₂l₁, hp₁l₁⟩).trans
     (projPoint_unique hp₂_not_l₀ hp₀l₀ ⟨l₄, h, hp₀l₄⟩).symm)
  obtain ⟨p₄, hp₄l₄, hp₄₀, hp₄q⟩ := exists_ne_two_points_on l₄ p₀ (projPoint hp₂_not_l₄)
  have hp₄_not_l₀ : p₄ ∉ l₀ := fun h ↦ hl₀₄ (PartialLinear.eq_of_ne_point hp₄₀ h hp₀l₀ hp₄l₄ hp₀l₄)
  have hp₄_not_l₁ : p₄ ∉ l₁ := fun h ↦ hp₄q (projPoint_unique hp₂_not_l₄ hp₄l₄ ⟨l₁, hp₂l₁, h⟩)
  obtain ⟨l₃, hp₄l₃, hl₃₄, hl₃_proj⟩ := exists_ne_two_lines_through p₄ l₄ (projLine hp₄_not_l₁)
  have hp₂_not_l₃ : p₂ ∉ l₃ := fun h ↦ hp₄q (projPoint_unique hp₂_not_l₄ hp₄l₄ ⟨l₃, h, hp₄l₃⟩)
  let p₃ := projPoint hp₂_not_l₃
  let l₂ := projLine hp₂_not_l₃
  have hp₃l₃ := projPoint_mem hp₂_not_l₃
  have hp₂l₂ := mem_projLine hp₂_not_l₃
  have hp₃l₂ := projPoint_mem_projLine hp₂_not_l₃
  have hp₃_not_l₁ : p₃ ∉ l₁ := fun h ↦ hl₃_proj (projLine_unique hp₄_not_l₁ hp₄l₃ hp₃l₃ h)
  have hp₃p₄ : p₃ ≠ p₄ := fun h ↦ hp₄q (projPoint_unique hp₂_not_l₄ hp₄l₄ ⟨l₂, hp₂l₂, h ▸ hp₃l₂⟩)
  have hp₃_not_l₄ : p₃ ∉ l₄ := fun h ↦ hl₃₄ (PartialLinear.eq_of_ne_point hp₃p₄ hp₃l₃ hp₄l₃ h hp₄l₄)
  exact ⟨p₀, p₁, p₂, p₃, p₄, l₀, l₁, l₂, l₃, l₄, hp₁₀.symm,
    (fun h : p₀ = p₂ ↦ hp₂_not_l₀ (h ▸ hp₀l₀)), (fun h : p₀ = p₃ ↦ hp₃_not_l₄ (h ▸ hp₀l₄)),
    hp₄₀.symm, hp₂₁.symm, (fun h : p₁ = p₃ ↦ hp₃_not_l₁ (h ▸ hp₁l₁)),
    (fun h : p₁ = p₄ ↦ hp₄_not_l₀ (h ▸ hp₁l₀)), (fun h : p₂ = p₃ ↦ hp₂_not_l₃ (h ▸ hp₃l₃)),
    (fun h : p₂ = p₄ ↦ hp₂_not_l₄ (h ▸ hp₄l₄)), hp₃p₄, hl₁₀.symm,
    (fun h : l₀ = l₂ ↦ hp₂_not_l₀ (h ▸ hp₂l₂)), (fun h : l₀ = l₃ ↦ hp₄_not_l₀ (h ▸ hp₄l₃)),
    hl₀₄, (fun h : l₁ = l₂ ↦ hp₃_not_l₁ (h ▸ hp₃l₂)), (fun h : l₁ = l₃ ↦ hp₄_not_l₁ (h ▸ hp₄l₃)),
    (fun h : l₁ = l₄ ↦ hp₂_not_l₄ (h ▸ hp₂l₁)), projLine_ne hp₂_not_l₃,
    (fun h : l₂ = l₄ ↦ hp₂_not_l₄ (h ▸ hp₂l₂)), hl₃₄,
    hp₀l₀, hp₁l₀, hp₁l₁, hp₂l₁, hp₂l₂, hp₃l₂, hp₃l₃, hp₄l₃, hp₄l₄, hp₀l₄⟩

private lemma existsUnique_proj_of_cycleAxioms [PartialLinear P L]
    (hnt : HasNoTriangles P L) (hapt : ExistsApartmentContaining P L)
    {p : P} {l : L} (hpl : p ∉ l) : ∃! q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m := by
  obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, _, _, _, _, _, _, _, _, _, _, _, _,
    h₀₀, h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₀₃, hp_mem, hl_mem⟩ := hapt (Sum.inl p) (Sum.inr l)
  have hex : ∃ q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m := by
    have hp_cases : p = p₀ ∨ p = p₁ ∨ p = p₂ ∨ p = p₃ := by simpa using hp_mem
    have hl_cases : l = l₀ ∨ l = l₁ ∨ l = l₂ ∨ l = l₃ := by simpa using hl_mem
    rcases hp_cases with rfl | rfl | rfl | rfl <;> rcases hl_cases with rfl | rfl | rfl | rfl
    · exact absurd h₀₀ hpl
    · exact ⟨p₁, h₁₁, l₀, h₀₀, h₁₀⟩
    · exact ⟨p₃, h₃₂, l₃, h₀₃, h₃₃⟩
    · exact absurd h₀₃ hpl
    · exact absurd h₁₀ hpl
    · exact absurd h₁₁ hpl
    · exact ⟨p₂, h₂₂, l₁, h₁₁, h₂₁⟩
    · exact ⟨p₀, h₀₃, l₀, h₁₀, h₀₀⟩
    · exact ⟨p₁, h₁₀, l₁, h₂₁, h₁₁⟩
    · exact absurd h₂₁ hpl
    · exact absurd h₂₂ hpl
    · exact ⟨p₃, h₃₃, l₂, h₂₂, h₃₂⟩
    · exact ⟨p₀, h₀₀, l₃, h₃₃, h₀₃⟩
    · exact ⟨p₂, h₂₁, l₂, h₃₂, h₂₂⟩
    · exact absurd h₃₂ hpl
    · exact absurd h₃₃ hpl
  obtain ⟨q, hql, m, hpm, hqm⟩ := hex
  refine ⟨q, ⟨hql, m, hpm, hqm⟩, fun q' ⟨hq'l, m', hpm', hq'm'⟩ ↦ ?_⟩
  by_contra hqq'
  have hm'l : m' ≠ l := fun h ↦ hpl (h ▸ hpm')
  have hmm' : m ≠ m' := fun h ↦ hqq' (PartialLinear.eq_of_ne_line hm'l hq'm' (h ▸ hqm) hq'l hql)
  exact hnt p q q' m l m' (fun h ↦ hpl (h.symm ▸ hql)) (fun h ↦ hpl (h.symm ▸ hq'l)) (Ne.symm hqq')
    (fun h ↦ hpl (h ▸ hpm)) hmm' hm'l.symm hpm hqm hql hq'l hq'm' hpm'

private lemma hasNoTriangles_dual (h : HasNoTriangles P L) : HasNoTriangles (Dual L) (Dual P) :=
  fun l₁ l₂ l₃ p₁ p₂ p₃ hl₁₂ hl₁₃ hl₂₃ hp₁₂ hp₁₃ hp₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃ ↦
    h (Dual.ofDual p₃) (Dual.ofDual p₁) (Dual.ofDual p₂)
      (Dual.ofDual l₁) (Dual.ofDual l₂) (Dual.ofDual l₃)
      (Dual.ofDual.injective.ne hp₁₃.symm) (Dual.ofDual.injective.ne hp₂₃.symm)
      (Dual.ofDual.injective.ne hp₁₂) (Dual.ofDual.injective.ne hl₁₂)
      (Dual.ofDual.injective.ne hl₁₃) (Dual.ofDual.injective.ne hl₂₃)
      h₁₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃

private lemma existsApartmentContaining_dual (h : ExistsApartmentContaining P L) :
    ExistsApartmentContaining (Dual L) (Dual P) :=
  existsApartmentContaining_of_isApartment fun u v ↦ by
    let swap : Dual L ⊕ Dual P → P ⊕ L
      | Sum.inl l => Sum.inr (Dual.ofDual l)
      | Sum.inr p => Sum.inl (Dual.ofDual p)
    have hmem : ∀ (w : Dual L ⊕ Dual P) (p₀ p₁ p₂ p₃ : P) (l₀ l₁ l₂ l₃ : L),
        MemApt (swap w) p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ →
        MemApt w (Dual.toDual l₀) (Dual.toDual l₁) (Dual.toDual l₂) (Dual.toDual l₃)
          (Dual.toDual p₁) (Dual.toDual p₂) (Dual.toDual p₃) (Dual.toDual p₀) := by
      rintro (l | p) p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ hw
      · rcases (by simpa [swap, MemApt] using hw : Dual.ofDual l = l₀ ∨ Dual.ofDual l = l₁ ∨
          Dual.ofDual l = l₂ ∨ Dual.ofDual l = l₃) with h' | h' | h' | h' <;> simp [MemApt, ← h']
      · rcases (by simpa [swap, MemApt] using hw : Dual.ofDual p = p₀ ∨ Dual.ofDual p = p₁ ∨
          Dual.ofDual p = p₂ ∨ Dual.ofDual p = p₃) with h' | h' | h' | h' <;> simp [MemApt, ← h']
    obtain ⟨p₀, p₁, p₂, p₃, l₀, l₁, l₂, l₃, hp₀₁, hp₀₂, hp₀₃, hp₁₂, hp₁₃, hp₂₃,
      hl₀₁, hl₀₂, hl₀₃, hl₁₂, hl₁₃, hl₂₃, h₀₀, h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₀₃, hu, hv⟩ :=
      h (swap u) (swap v)
    exact ⟨Dual.toDual l₀, Dual.toDual l₁, Dual.toDual l₂, Dual.toDual l₃,
      Dual.toDual p₁, Dual.toDual p₂, Dual.toDual p₃, Dual.toDual p₀,
      ⟨Dual.toDual.injective.ne hl₀₁, Dual.toDual.injective.ne hl₀₂, Dual.toDual.injective.ne hl₀₃,
       Dual.toDual.injective.ne hl₁₂, Dual.toDual.injective.ne hl₁₃, Dual.toDual.injective.ne hl₂₃,
       Dual.toDual.injective.ne hp₁₂, Dual.toDual.injective.ne hp₁₃,
       Dual.toDual.injective.ne hp₀₁.symm, Dual.toDual.injective.ne hp₂₃,
       Dual.toDual.injective.ne hp₀₂.symm, Dual.toDual.injective.ne hp₀₃.symm,
       h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₀₃, h₀₀⟩,
      hmem u p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ hu, hmem v p₀ p₁ p₂ p₃ l₀ l₁ l₂ l₃ hv⟩

private lemma hasPentagon_dual (h : HasPentagon P L) : HasPentagon (Dual L) (Dual P) := by
  obtain ⟨p₀, p₁, p₂, p₃, p₄, l₀, l₁, l₂, l₃, l₄,
    hp₀₁, hp₀₂, hp₀₃, hp₀₄, hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄,
    hl₀₁, hl₀₂, hl₀₃, hl₀₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
    h₀₀, h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₀₄⟩ := h
  have hneL := (Dual.toDual (α := L)).injective
  have hneP := (Dual.toDual (α := P)).injective
  exact ⟨Dual.toDual l₀, Dual.toDual l₁, Dual.toDual l₂, Dual.toDual l₃, Dual.toDual l₄,
    Dual.toDual p₁, Dual.toDual p₂, Dual.toDual p₃, Dual.toDual p₄, Dual.toDual p₀,
    hneL.ne hl₀₁, hneL.ne hl₀₂, hneL.ne hl₀₃, hneL.ne hl₀₄, hneL.ne hl₁₂,
    hneL.ne hl₁₃, hneL.ne hl₁₄, hneL.ne hl₂₃, hneL.ne hl₂₄, hneL.ne hl₃₄,
    hneP.ne hp₁₂, hneP.ne hp₁₃, hneP.ne hp₁₄, hneP.ne hp₀₁.symm, hneP.ne hp₂₃,
    hneP.ne hp₂₄, hneP.ne hp₀₂.symm, hneP.ne hp₃₄, hneP.ne hp₀₃.symm, hneP.ne hp₀₄.symm,
    h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₀₄, h₀₀⟩

private lemma three_le_pointsOn_of_cycleAxioms [PartialLinear P L]
    (hnt : HasNoTriangles P L) (hapt : ExistsApartmentContaining P L) (hpent : HasPentagon P L) :
    ∀ m : L, ∃ p₁ p₂ p₃ : P, p₁ ∈ m ∧ p₂ ∈ m ∧ p₃ ∈ m ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  have hproj : ∀ {p : P} {l : L}, p ∉ l → ∃! q : P, q ∈ l ∧ ∃ k : L, p ∈ k ∧ q ∈ k :=
    existsUnique_proj_of_cycleAxioms hnt hapt
  have htrans : ∀ {l m : L}, (∀ p : P, ¬ (p ∈ l ∧ p ∈ m)) →
      (∃ a b c : P, a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∃ q₁ q₂ q₃ : P, q₁ ∈ m ∧ q₂ ∈ m ∧ q₃ ∈ m ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
    intro l m hdisj ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    obtain ⟨q₁, ⟨hq₁m, k₁, hak₁, hq₁k₁⟩, _⟩ := hproj (fun h ↦ hdisj a ⟨ha, h⟩)
    obtain ⟨q₂, ⟨hq₂m, k₂, hbk₂, hq₂k₂⟩, _⟩ := hproj (fun h ↦ hdisj b ⟨hb, h⟩)
    obtain ⟨q₃, ⟨hq₃m, k₃, hck₃, hq₃k₃⟩, _⟩ := hproj (fun h ↦ hdisj c ⟨hc, h⟩)
    have hneq : ∀ {u v : P} {ku kv : L} {q : P}, u ≠ v → u ∈ l → v ∈ l → q ∈ m →
        u ∈ ku → q ∈ ku → v ∈ kv → q ∈ kv → False :=
      fun {u v ku kv q} huv hul hvl hqm huku hqku hvkv hqkv ↦
        huv ((hproj (fun h ↦ hdisj q ⟨h, hqm⟩)).unique ⟨hul, ku, hqku, huku⟩ ⟨hvl, kv, hqkv, hvkv⟩)
    exact ⟨q₁, q₂, q₃, hq₁m, hq₂m, hq₃m,
      fun h ↦ hneq hab ha hb hq₁m hak₁ hq₁k₁ hbk₂ (h ▸ hq₂k₂),
      fun h ↦ hneq hac ha hc hq₁m hak₁ hq₁k₁ hck₃ (h ▸ hq₃k₃),
      fun h ↦ hneq hbc hb hc hq₂m hbk₂ hq₂k₂ hck₃ (h ▸ hq₃k₃)⟩
  have h3_pent : ∀ (a₀ a₁ a₂ a₃ a₄ : P) (k₀ k₁ k₂ k₃ k₄ : L),
      a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₀ ≠ a₄ → a₁ ≠ a₂ → a₂ ≠ a₃ → a₃ ≠ a₄ →
      k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → k₃ ≠ k₄ →
      a₀ ∈ k₀ → a₁ ∈ k₀ → a₁ ∈ k₁ → a₂ ∈ k₁ → a₂ ∈ k₂ → a₃ ∈ k₂ → a₃ ∈ k₃ →
      a₄ ∈ k₃ → a₄ ∈ k₄ → a₀ ∈ k₄ →
      ∃ u v w : P, u ∈ k₂ ∧ v ∈ k₂ ∧ w ∈ k₂ ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    intro a₀ a₁ a₂ a₃ a₄ k₀ k₁ k₂ k₃ k₄ ha₀₁ ha₀₂ ha₀₃ ha₀₄ ha₁₂ ha₂₃ ha₃₄
      hk₀₁ hk₀₂ hk₁₂ hk₃₄ h₀₀ h₁₀ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃ h₄₄ h₀₄
    obtain ⟨q, ⟨hqk₂, k, ha₀k, hqk⟩, _⟩ := hproj (fun ha₀k₂ ↦
      hnt a₀ a₁ a₂ k₀ k₁ k₂ ha₀₁ ha₀₂ ha₁₂ hk₀₁ hk₀₂ hk₁₂ h₀₀ h₁₀ h₁₁ h₂₁ h₂₂ ha₀k₂)
    refine ⟨a₂, a₃, q, h₂₂, h₃₂, hqk₂, ha₂₃, ?_, ?_⟩
    · rintro rfl
      exact hnt a₀ a₁ a₂ k₀ k₁ k ha₀₁ ha₀₂ ha₁₂ hk₀₁
        (fun h ↦ ha₁₂ (PartialLinear.eq_of_ne_line hk₀₁ h₁₀ (h ▸ hqk) h₁₁ h₂₁))
        (fun h ↦ ha₀₁ (PartialLinear.eq_of_ne_line hk₀₁ h₀₀ h₁₀ (h ▸ ha₀k) h₁₁))
        h₀₀ h₁₀ h₁₁ h₂₁ hqk ha₀k
    · rintro rfl
      exact hnt a₀ a₃ a₄ k k₃ k₄ ha₀₃ ha₀₄ ha₃₄
        (fun h ↦ ha₀₄ (PartialLinear.eq_of_ne_line hk₃₄ (h ▸ ha₀k) h₄₃ h₀₄ h₄₄))
        (fun h ↦ ha₃₄ (PartialLinear.eq_of_ne_line hk₃₄ h₃₃ h₄₃ (h ▸ hqk) h₄₄))
        hk₃₄ ha₀k hqk h₃₃ h₄₃ h₄₄ h₀₄
  obtain ⟨p₀, p₁, p₂, p₃, p₄, l₀, l₁, l₂, l₃, l₄,
    hp₀₁, hp₀₂, hp₀₃, hp₀₄, hp₁₂, hp₁₃, hp₁₄, hp₂₃, hp₂₄, hp₃₄,
    hl₀₁, hl₀₂, hl₀₃, hl₀₄, hl₁₂, hl₁₃, hl₁₄, hl₂₃, hl₂₄, hl₃₄,
    h₀₀, h₁₀, h₁₁, h₂₁, h₂₂, h₃₂, h₃₃, h₄₃, h₄₄, h₀₄⟩ := hpent
  have h3_l₂ := h3_pent p₀ p₁ p₂ p₃ p₄ l₀ l₁ l₂ l₃ l₄ hp₀₁ hp₀₂ hp₀₃ hp₀₄ hp₁₂ hp₂₃ hp₃₄
    hl₀₁ hl₀₂ hl₁₂ hl₃₄ h₀₀ h₁₀ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃ h₄₄ h₀₄
  have h3_l₀ := h3_pent p₃ p₄ p₀ p₁ p₂ l₃ l₄ l₀ l₁ l₂ hp₃₄ hp₀₃.symm hp₁₃.symm hp₂₃.symm
    hp₀₄.symm hp₀₁ hp₁₂ hl₃₄ hl₀₃.symm hl₀₄.symm hl₁₂ h₃₃ h₄₃ h₄₄ h₀₄ h₀₀ h₁₀ h₁₁ h₂₁ h₂₂ h₃₂
  have h3_l₁ := h3_pent p₄ p₀ p₁ p₂ p₃ l₄ l₀ l₁ l₂ l₃ hp₀₄.symm hp₁₄.symm hp₂₄.symm hp₃₄.symm
    hp₀₁ hp₁₂ hp₂₃ hl₀₄.symm hl₁₄.symm hl₀₁ hl₂₃ h₄₄ h₀₄ h₀₀ h₁₀ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₄₃
  intro m
  by_cases hm₀ : m = l₀; · exact hm₀ ▸ h3_l₀
  by_cases hm₁ : m = l₁; · exact hm₁ ▸ h3_l₁
  by_cases hm₂ : m = l₂; · exact hm₂ ▸ h3_l₂
  by_cases hd₀ : ∀ p : P, ¬ (p ∈ l₀ ∧ p ∈ m); · exact htrans hd₀ h3_l₀
  by_cases hd₁ : ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ m); · exact htrans hd₁ h3_l₁
  by_cases hd₂ : ∀ p : P, ¬ (p ∈ l₂ ∧ p ∈ m); · exact htrans hd₂ h3_l₂
  push Not at hd₀ hd₁ hd₂
  obtain ⟨x₀, hx₀l₀, hx₀m⟩ := hd₀
  obtain ⟨x₁, hx₁l₁, hx₁m⟩ := hd₁
  obtain ⟨x₂, hx₂l₂, hx₂m⟩ := hd₂
  have hstep : ∀ {a : P} {la lb : L}, a ∈ la → a ∈ lb → la ≠ lb → m ≠ la → m ≠ lb →
      ∀ {u v : P}, u ∈ la → u ∈ m → v ∈ lb → v ∈ m → a ∈ m := by
    intro a la lb hala halb hlab hmla hmlb u v hu_la hu_m hv_lb hv_m
    by_contra ham
    have hua : u ≠ a := fun h ↦ ham (h ▸ hu_m)
    have hva : v ≠ a := fun h ↦ ham (h ▸ hv_m)
    have huv : u ≠ v := fun h ↦ hua (PartialLinear.eq_of_ne_line hlab hu_la hala (h ▸ hv_lb) halb)
    exact hnt a u v la m lb hua.symm hva.symm huv hmla.symm hlab hmlb
      hala hu_la hu_m hv_m hv_lb halb
  exact absurd (PartialLinear.eq_of_ne_point hp₁₂ (hstep h₁₀ h₁₁ hl₀₁ hm₀ hm₁ hx₀l₀ hx₀m hx₁l₁ hx₁m)
    (hstep h₂₁ h₂₂ hl₁₂ hm₁ hm₂ hx₁l₁ hx₁m hx₂l₂ hx₂m) h₁₁ h₂₁) hm₁

/-- Equivalence between `Configuration.IsGeneralizedQuadrangle` and Thas's cycle axioms. -/
theorem isGeneralizedQuadrangle_iff_cycleAxioms :
    IsGeneralizedQuadrangle P L ↔
      PartialLinear P L ∧ HasNoTriangles P L ∧ ExistsApartmentContaining P L ∧ HasPentagon P L := by
  refine ⟨fun hQ ↦ ⟨hQ.toPartialLinear, hQ.hasNoTriangles,
    hQ.existsApartmentContaining, hQ.hasPentagon⟩, fun ⟨hPL, hnt, hapt, hpent⟩ ↦ ?_⟩
  refine ⟨by obtain ⟨p₀, _⟩ := hpent; exact ⟨p₀⟩,
    existsUnique_proj_of_cycleAxioms hnt hapt,
    three_le_pointsOn_of_cycleAxioms hnt hapt hpent, fun p ↦ ?_⟩
  obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
    three_le_pointsOn_of_cycleAxioms (P := Dual L) (L := Dual P)
      (hasNoTriangles_dual hnt) (existsApartmentContaining_dual hapt) (hasPentagon_dual hpent)
      (Dual.toDual p)
  exact ⟨Dual.ofDual l₁, Dual.ofDual l₂, Dual.ofDual l₃, h₁, h₂, h₃,
    Dual.ofDual.injective.ne h₁₂, Dual.ofDual.injective.ne h₁₃, Dual.ofDual.injective.ne h₂₃⟩

/-- A subconfiguration `(P', L')` of `(P, L)` is a *subquadrangle* if `(P', L')` with restricted
incidence is a thick generalized quadrangle. -/
def IsSubquadrangle (P' : Set P) (L' : Set L) : Prop :=
  @IsGeneralizedQuadrangle P' L' ⟨fun l p ↦ (p : P) ∈ (l : L)⟩

@[simp, grind =] lemma isSubquadrangle_iff {P' : Set P} {L' : Set L} :
    IsSubquadrangle P' L' ↔ @IsGeneralizedQuadrangle P' L' ⟨fun l p ↦ (p : P) ∈ (l : L)⟩ :=
  Iff.rfl

/-- A subquadrangle `(P', L')` of `(P, L)` is *ideal* if every line of `(P, L)` through any point
of `P'` belongs to `L'`. -/
def IsIdealSubquadrangle (P' : Set P) (L' : Set L) : Prop :=
  IsSubquadrangle P' L' ∧ ∀ p ∈ P', ∀ l : L, p ∈ l → l ∈ L'

@[simp, grind =] lemma isIdealSubquadrangle_iff {P' : Set P} {L' : Set L} :
    IsIdealSubquadrangle P' L' ↔
      IsSubquadrangle P' L' ∧ ∀ p ∈ P', ∀ l : L, p ∈ l → l ∈ L' := Iff.rfl

end CycleAxiomsAndSubquadrangles

section CollinearityAndRegularity

section
variable {P : Type*} (L : Type*) [Membership P L]
/-- Two points `p, q : P` are *collinear* if some line `l : L` contains both. -/
def Collinear (p q : P) : Prop := ∃ l : L, p ∈ l ∧ q ∈ l

/-- Perpendicular neighborhood `perp L x` (`x^⊥`) of `x : P`. -/
def perp (x : P) : Set P := { y | Collinear L x y }

/-- Orthogonal complement `setPerp L S` (`S^⊥`) of `S : Set P`. -/
def setPerp (S : Set P) : Set P := { y | ∀ x ∈ S, Collinear L x y }

/-- A noncollinear pair `{x, y}` is *regular* if every line through any `z ∈ {x, y}^⊥` meets
`{x, y}^{⊥⊥}` in a unique point. -/
def IsRegularPair (x y : P) : Prop :=
  ¬ Collinear L x y ∧ ∀ z ∈ setPerp L {x, y}, ∀ l : L, z ∈ l →
    ∃! w : P, w ∈ l ∧ w ∈ setPerp L (setPerp L {x, y})

/-- A point `x : P` is *regular* if `{x, y}` is regular for every `y` noncollinear with `x`. -/
def IsRegularPoint (x : P) : Prop := ∀ y : P, ¬ Collinear L x y → IsRegularPair L x y
end

section
variable (P : Type*) {L : Type*} [Membership P L]
/-- Two lines `l, m : L` are *concurrent* if some point `p : P` lies on both. -/
def Concurrent (l m : L) : Prop := ∃ p : P, p ∈ l ∧ p ∈ m

/-- Perpendicular neighborhood `linePerp P l` (`l^⊥`) of `l : L`. -/
def linePerp (l : L) : Set L := { m | Concurrent P l m }

/-- Orthogonal complement `lineSetPerp P S` of `S : Set L`. -/
def lineSetPerp (S : Set L) : Set L := { m | ∀ l ∈ S, Concurrent P l m }

/-- A line `l : L` is *regular* if `Dual.toDual l` is a regular point of `(Dual L, Dual P)`. -/
def IsRegularLine (l : L) : Prop := IsRegularPoint (Dual P) (Dual.toDual l)
end

variable {P L : Type*} [Membership P L]

@[simp, grind =] lemma collinear_iff {p q : P} :
    Collinear L p q ↔ ∃ l : L, p ∈ l ∧ q ∈ l := Iff.rfl

/-- Collinearity of points is symmetric. -/
lemma Collinear.symm {p q : P} (h : Collinear L p q) : Collinear L q p :=
  let ⟨l, hp, hq⟩ := h; ⟨l, hq, hp⟩

/-- Symmetry equivalence for `Configuration.Collinear`. -/
lemma collinear_comm {p q : P} : Collinear L p q ↔ Collinear L q p :=
  ⟨Collinear.symm, Collinear.symm⟩

/-- Every point of a thick generalized quadrangle is collinear with itself. -/
@[refl] lemma Collinear.refl [hQ : IsGeneralizedQuadrangle P L] (p : P) : Collinear L p p :=
  let ⟨l, _, _, hpl, _⟩ := hQ.three_le_linesThrough p; ⟨l, hpl, hpl⟩

@[simp, grind =] lemma mem_perp_iff {x y : P} : y ∈ perp L x ↔ Collinear L x y := Iff.rfl

/-- Every point of a thick generalized quadrangle lies in its own perpendicular neighborhood. -/
lemma self_mem_perp [IsGeneralizedQuadrangle P L] (x : P) : x ∈ perp L x :=
  Collinear.refl (L := L) x

@[simp, grind =] lemma mem_setPerp_iff {S : Set P} {y : P} :
    y ∈ setPerp L S ↔ ∀ x ∈ S, Collinear L x y := Iff.rfl

/-- Galois inflation `S ⊆ S^{⊥⊥}` for orthogonal complements. -/
lemma subset_setPerp_setPerp (S : Set P) : S ⊆ setPerp L (setPerp L S) :=
  fun x hx _ hy ↦ (hy x hx).symm

/-- Antitonicity `S ⊆ T → T^⊥ ⊆ S^⊥` of orthogonal complements. -/
lemma setPerp_antitone {S T : Set P} (h : S ⊆ T) : setPerp L T ⊆ setPerp L S :=
  fun _ hy x hx ↦ hy x (h hx)

@[simp] lemma setPerp_singleton (x : P) : setPerp L {x} = perp L x := by ext; simp

private lemma projPoint_uniq [IsGeneralizedQuadrangle P L] {p q : P} {l : L} (hpl : p ∉ l)
    (hql : q ∈ l) (hcol : Collinear L p q) : q = IsGeneralizedQuadrangle.projPoint hpl :=
  IsGeneralizedQuadrangle.projPoint_unique hpl hql (collinear_iff.mp hcol)

private lemma mem_of_collinear [IsGeneralizedQuadrangle P L] {p q₁ q₂ : P} {l : L}
    (hne : q₁ ≠ q₂) (hq₁ : q₁ ∈ l) (hq₂ : q₂ ∈ l) (hp₁ : Collinear L p q₁)
    (hp₂ : Collinear L p q₂) : p ∈ l :=
  IsGeneralizedQuadrangle.mem_of_collinear_of_collinear hne hq₁ hq₂
    (collinear_iff.mp hp₁) (collinear_iff.mp hp₂)

private lemma projPoint_collinear' [IsGeneralizedQuadrangle P L] {p : P} {l : L} (hpl : p ∉ l) :
    Collinear L p (IsGeneralizedQuadrangle.projPoint hpl) :=
  IsGeneralizedQuadrangle.projPoint_collinear hpl

private lemma eq_of_mem_setPerp_pair_of_mem_perp [IsGeneralizedQuadrangle P L] {z x y w : P}
    (hx : x ∈ perp L z) (hy : y ∈ perp L z) (hnc : ¬ Collinear L x y)
    (hw : w ∈ setPerp L {x, y}) (hwz : w ∈ perp L z) : w = z := by
  obtain ⟨lx, hzx, hxx⟩ := hx; obtain ⟨ly, hzy, hyy⟩ := hy
  have hne_xz : x ≠ z := fun h ↦ hnc ⟨ly, h ▸ hzy, hyy⟩
  have hne_yz : y ≠ z := fun h ↦ hnc ⟨lx, hxx, h ▸ hzx⟩
  have hne_lxy : lx ≠ ly := fun h ↦ hnc ⟨lx, hxx, h ▸ hyy⟩
  have hwx : w ∈ lx := mem_of_collinear hne_xz hxx hzx (hw x (by simp)).symm hwz.symm
  have hwy : w ∈ ly := mem_of_collinear hne_yz hyy hzy (hw y (by simp)).symm hwz.symm
  exact PartialLinear.eq_of_ne_line hne_lxy hwx hzx hwy hzy

@[simp, grind =] lemma isRegularPair_iff {x y : P} :
    IsRegularPair L x y ↔ ¬ Collinear L x y ∧ ∀ z ∈ setPerp L {x, y}, ∀ l : L, z ∈ l →
      ∃! w : P, w ∈ l ∧ w ∈ setPerp L (setPerp L {x, y}) := Iff.rfl

/-- Regularity of point pairs is symmetric. -/
lemma IsRegularPair.symm {x y : P} (h : IsRegularPair L x y) : IsRegularPair L y x := by
  have heq : ({x, y} : Set P) = {y, x} := Set.pair_comm x y
  exact ⟨fun hcol ↦ h.1 hcol.symm, fun z hz l hzl ↦ by simpa [heq] using h.2 z (heq ▸ hz) l hzl⟩

@[simp, grind =] lemma isRegularPoint_iff {x : P} :
    IsRegularPoint L x ↔ ∀ y : P, ¬ Collinear L x y → IsRegularPair L x y := Iff.rfl

@[simp, grind =] lemma concurrent_iff {l m : L} :
    Concurrent P l m ↔ ∃ p : P, p ∈ l ∧ p ∈ m := Iff.rfl

lemma concurrent_iff_collinear_dual {l m : L} :
    Concurrent P l m ↔ Collinear (Dual P) (Dual.toDual l) (Dual.toDual m) := Iff.rfl

@[simp, grind =] lemma mem_linePerp_iff {l m : L} : m ∈ linePerp P l ↔ Concurrent P l m := Iff.rfl

@[simp, grind =] lemma mem_lineSetPerp_iff {S : Set L} {m : L} :
    m ∈ lineSetPerp P S ↔ ∀ l ∈ S, Concurrent P l m := Iff.rfl

private lemma mem_pair_ofDual {l m : L} {u : Dual L}
    (hu : u ∈ ({Dual.toDual l, Dual.toDual m} : Set (Dual L))) :
    Dual.ofDual u ∈ ({l, m} : Set L) := by
  rcases Set.mem_insert_iff.mp hu with h | h
  · exact Set.mem_insert_iff.mpr (Or.inl (by rw [h, Dual.ofDual_toDual]))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
      (by rw [Set.mem_singleton_iff.mp h, Dual.ofDual_toDual])))

private lemma mem_pair_toDual {l m : L} {u : L} (hu : u ∈ ({l, m} : Set L)) :
    Dual.toDual u ∈ ({Dual.toDual l, Dual.toDual m} : Set (Dual L)) := by
  rcases Set.mem_insert_iff.mp hu with h | h
  · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Dual.toDual h))
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
      (congrArg Dual.toDual (Set.mem_singleton_iff.mp h))))

/-- Explicit point-line characterization of `Configuration.IsRegularLine`. -/
@[simp, grind =] lemma isRegularLine_iff {l : L} :
    IsRegularLine P l ↔ ∀ m : L, ¬ Concurrent P l m → ∀ k ∈ lineSetPerp P {l, m},
      ∀ p : P, p ∈ k → ∃! n : L, p ∈ n ∧ n ∈ lineSetPerp P (lineSetPerp P {l, m}) := by
  simp only [IsRegularLine, isRegularPoint_iff, isRegularPair_iff]
  refine ⟨fun h m hnc k hk p hpk ↦ ?_, fun h m hnc ↦ ⟨hnc, fun k hk p hpk ↦ ?_⟩⟩
  · obtain ⟨n, ⟨hpn, hn⟩, huniq⟩ := (h (Dual.toDual m) hnc).2 (Dual.toDual k)
      (fun l' hl' ↦ hk (Dual.ofDual l') (mem_pair_ofDual hl')) (Dual.toDual p) hpk
    refine ⟨Dual.ofDual n, ⟨hpn, fun r hr ↦ hn (Dual.toDual r)
      (fun u hu ↦ hr (Dual.ofDual u) (mem_pair_ofDual hu))⟩, fun n' ⟨hpn', hn'⟩ ↦ ?_⟩
    exact Dual.toDual.injective (huniq (Dual.toDual n') ⟨hpn', fun r hr ↦ hn' (Dual.ofDual r)
      (fun u hu ↦ hr (Dual.toDual u) (mem_pair_toDual hu))⟩)
  · have hnc' : ¬ Concurrent P l (Dual.ofDual m) := fun hc ↦ hnc (by
      change Concurrent P l (Dual.ofDual m); exact hc)
    have hpair : ({Dual.toDual l, Dual.toDual (Dual.ofDual m)} : Set (Dual L)) =
        {Dual.toDual l, m} := by rw [Dual.toDual_ofDual]
    obtain ⟨n, ⟨hpn, hn⟩, huniq⟩ := h (Dual.ofDual m) hnc' (Dual.ofDual k)
      (fun l' hl' ↦ hk (Dual.toDual l') (hpair ▸ mem_pair_toDual hl')) (Dual.ofDual p) hpk
    refine ⟨Dual.toDual n, ⟨hpn, fun r hr ↦ hn (Dual.ofDual r)
      (fun u hu ↦ hr (Dual.toDual u) (hpair ▸ mem_pair_toDual hu))⟩, fun n' ⟨hpn', hn'⟩ ↦ ?_⟩
    exact Dual.ofDual.injective (huniq (Dual.ofDual n') ⟨hpn', fun r hr ↦ hn' (Dual.toDual r)
      (fun u hu ↦ hr (Dual.ofDual u) (mem_pair_ofDual (hpair.symm ▸ hu)))⟩)

end CollinearityAndRegularity

section Symmetries

section
variable {P : Type*} (L : Type*) [Membership P L]
/-- Subgroup of symmetries with center `x : P` (collineations fixing every point in `perp L x`). -/
def pointSymmetryGroup (x : P) : Subgroup (Collineation P L) where
  carrier := { g | ∀ y ∈ perp L x, g.pointEquiv y = y }
  mul_mem' {f g} hf hg y hy := by change f.pointEquiv (g.pointEquiv y) = y; rw [hg y hy, hf y hy]
  one_mem' _ _ := rfl
  inv_mem' {g} hg y hy := g.pointEquiv.symm_apply_eq.mpr (hg y hy).symm

/-- A point `x : P` is a *center of symmetry* if there exist noncollinear `y, z ∈ perp L x` such
that `pointSymmetryGroup L x` acts transitively on `setPerp L {y, z} \ {x}`. -/
def IsCenterOfSymmetry (x : P) : Prop :=
  ∃ y z : P, y ∈ perp L x ∧ z ∈ perp L x ∧ ¬ Collinear L y z ∧
    ∀ u ∈ setPerp L {y, z} \ {x}, ∀ v ∈ setPerp L {y, z} \ {x},
      ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v
end

section
variable (P : Type*) {L : Type*} [Membership P L]
/-- Subgroup of symmetries with axis `l : L` (collineations fixing every line in `linePerp P l`). -/
def lineSymmetryGroup (l : L) : Subgroup (Collineation P L) where
  carrier := { g | ∀ m ∈ linePerp P l, g.lineEquiv m = m }
  mul_mem' {f g} hf hg m hm := by change f.lineEquiv (g.lineEquiv m) = m; rw [hg m hm, hf m hm]
  one_mem' _ _ := rfl
  inv_mem' {g} hg m hm := g.lineEquiv.symm_apply_eq.mpr (hg m hm).symm

/-- A line `l : L` is an *axis of symmetry* if there exist nonconcurrent `m, n ∈ linePerp P l`
such that `lineSymmetryGroup P l` acts transitively on `lineSetPerp P {m, n} \ {l}`. -/
def IsAxisOfSymmetry (l : L) : Prop :=
  ∃ m n : L, m ∈ linePerp P l ∧ n ∈ linePerp P l ∧ ¬ Concurrent P m n ∧
    ∀ u ∈ lineSetPerp P {m, n} \ {l}, ∀ v ∈ lineSetPerp P {m, n} \ {l},
      ∃ g ∈ lineSymmetryGroup P l, g.lineEquiv u = v
end

variable {P L : Type*} [Membership P L]

/-- Dual collineation on `(Dual L, Dual P)` induced by `g : Collineation P L`. -/
def Collineation.dual (g : Collineation P L) : Collineation (Dual L) (Dual P) := ⟨g.toIso.dual⟩

@[simp] lemma Collineation.dual_pointEquiv (g : Collineation P L) (l : L) :
    g.dual.pointEquiv (Dual.toDual l) = Dual.toDual (g.lineEquiv l) := rfl

@[simp] lemma Collineation.dual_lineEquiv (g : Collineation P L) (p : P) :
    g.dual.lineEquiv (Dual.toDual p) = Dual.toDual (g.pointEquiv p) := rfl

private def Collineation.ofDual (h : Collineation (Dual L) (Dual P)) : Collineation P L where
  pointEquiv := Dual.toDual.trans (h.lineEquiv.trans Dual.ofDual)
  lineEquiv := Dual.toDual.trans (h.pointEquiv.trans Dual.ofDual)
  mem_iff' {p l} := by
    change Dual.ofDual (h.lineEquiv (Dual.toDual p)) ∈
      Dual.ofDual (h.pointEquiv (Dual.toDual l)) ↔ p ∈ l
    rw [Dual.ofDual_mem, h.mem_iff, Dual.mem_toDual]

private lemma Collineation.dual_ofDual (h : Collineation (Dual L) (Dual P)) :
    (Collineation.ofDual h).dual = h := by ext <;> rfl

private lemma Collineation.ofDual_dual (g : Collineation P L) :
    Collineation.ofDual g.dual = g := by ext <;> rfl

private lemma Collineation.ofDual_lineEquiv (h : Collineation (Dual L) (Dual P)) (u : L) :
    (Collineation.ofDual h).lineEquiv u = Dual.ofDual (h.pointEquiv (Dual.toDual u)) := rfl

lemma Collineation.collinear_iff (g : Collineation P L) {p q : P} :
    Collinear L (g.pointEquiv p) (g.pointEquiv q) ↔ Collinear L p q :=
  ⟨fun ⟨l, hp, hq⟩ ↦ ⟨g.lineEquiv.symm l, g.toIso.pointEquiv_mem_iff.mp (by simpa using hp),
      g.toIso.pointEquiv_mem_iff.mp (by simpa using hq)⟩,
   fun ⟨l, hp, hq⟩ ↦ ⟨g.lineEquiv l, g.toIso.mem_iff.mpr hp, g.toIso.mem_iff.mpr hq⟩⟩

@[simp, grind =] lemma mem_pointSymmetryGroup_iff {x : P} {g : Collineation P L} :
    g ∈ pointSymmetryGroup L x ↔ ∀ y ∈ perp L x, g.pointEquiv y = y := Iff.rfl

/-- Every symmetry with center `x` fixes every line incident with `x`. -/
lemma pointSymmetryGroup_fixes_line [IsGeneralizedQuadrangle P L] {x : P}
    {g : Collineation P L} (hg : g ∈ pointSymmetryGroup L x) {l : L} (hxl : x ∈ l) :
    g.lineEquiv l = l := by
  obtain ⟨y, hyl, hyx⟩ := exists_ne_point_on l x
  have hxl' : x ∈ g.lineEquiv l := by
    rw [← hg x (Collinear.refl (L := L) x)]; exact g.toIso.mem_iff.mpr hxl
  have hyl' : y ∈ g.lineEquiv l := by rw [← hg y ⟨l, hxl, hyl⟩]; exact g.toIso.mem_iff.mpr hyl
  exact PartialLinear.eq_of_ne_point hyx.symm hxl' hyl' hxl hyl

@[simp, grind =] lemma mem_lineSymmetryGroup_iff {l : L} {g : Collineation P L} :
    g ∈ lineSymmetryGroup P l ↔ ∀ m ∈ linePerp P l, g.lineEquiv m = m := Iff.rfl

lemma mem_lineSymmetryGroup_iff_dual {l : L} {g : Collineation P L} :
    g ∈ lineSymmetryGroup P l ↔ g.dual ∈ pointSymmetryGroup (Dual P) (Dual.toDual l) :=
  ⟨fun hg m hm ↦ congrArg Dual.toDual (hg (Dual.ofDual m) hm),
   fun hg m hm ↦ Dual.toDual.injective (hg (Dual.toDual m) hm)⟩

/-- Every symmetry with axis `l` fixes every point incident with `l`. -/
lemma lineSymmetryGroup_fixes_point [IsGeneralizedQuadrangle P L] {l : L}
    {g : Collineation P L} (hg : g ∈ lineSymmetryGroup P l) {p : P} (hpl : p ∈ l) :
    g.pointEquiv p = p :=
  Dual.toDual.injective (pointSymmetryGroup_fixes_line (mem_lineSymmetryGroup_iff_dual.mp hg) hpl)

@[simp, grind =] lemma isCenterOfSymmetry_iff {x : P} :
    IsCenterOfSymmetry L x ↔ ∃ y z : P, y ∈ perp L x ∧ z ∈ perp L x ∧ ¬ Collinear L y z ∧
      ∀ u ∈ setPerp L {y, z} \ {x}, ∀ v ∈ setPerp L {y, z} \ {x},
        ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v := Iff.rfl

@[simp, grind =] lemma isAxisOfSymmetry_iff {l : L} :
    IsAxisOfSymmetry P l ↔ ∃ m n : L, m ∈ linePerp P l ∧ n ∈ linePerp P l ∧ ¬ Concurrent P m n ∧
      ∀ u ∈ lineSetPerp P {m, n} \ {l}, ∀ v ∈ lineSetPerp P {m, n} \ {l},
        ∃ g ∈ lineSymmetryGroup P l, g.lineEquiv u = v := Iff.rfl

lemma isAxisOfSymmetry_iff_dual {l : L} :
    IsAxisOfSymmetry P l ↔ IsCenterOfSymmetry (Dual P) (Dual.toDual l) := by
  refine ⟨fun ⟨m, n, hm, hn, hnc, htr⟩ ↦ ⟨Dual.toDual m, Dual.toDual n, hm, hn, hnc,
      fun u ⟨hu, hul⟩ v ⟨hv, hvl⟩ ↦ ?_⟩,
    fun ⟨m, n, hm, hn, hnc, htr⟩ ↦ ⟨Dual.ofDual m, Dual.ofDual n, hm, hn, hnc,
      fun u ⟨hu, hul⟩ v ⟨hv, hvl⟩ ↦ ?_⟩⟩
  · obtain ⟨g, hg, hguv⟩ := htr (Dual.ofDual u)
      ⟨fun r hr ↦ hu (Dual.toDual r) (mem_pair_toDual hr),
       fun h ↦ hul (Set.mem_singleton_iff.mpr (by rw [← h, Dual.toDual_ofDual]))⟩
      (Dual.ofDual v)
      ⟨fun r hr ↦ hv (Dual.toDual r) (mem_pair_toDual hr),
       fun h ↦ hvl (Set.mem_singleton_iff.mpr (by rw [← h, Dual.toDual_ofDual]))⟩
    exact ⟨g.dual, mem_lineSymmetryGroup_iff_dual.mp hg, by
      rw [← Dual.toDual_ofDual u, Collineation.dual_pointEquiv, hguv, Dual.toDual_ofDual]⟩
  · have hpair : ({Dual.toDual (Dual.ofDual m), Dual.toDual (Dual.ofDual n)} : Set (Dual L)) =
        {m, n} := by rw [Dual.toDual_ofDual, Dual.toDual_ofDual]
    obtain ⟨g, hg, hguv⟩ := htr (Dual.toDual u)
      ⟨fun r hr ↦ hu (Dual.ofDual r) (mem_pair_ofDual (hpair.symm ▸ hr)),
       fun h ↦ hul (Set.mem_singleton_iff.mpr
        (Dual.toDual.injective (Set.mem_singleton_iff.mp h)))⟩
      (Dual.toDual v)
      ⟨fun r hr ↦ hv (Dual.ofDual r) (mem_pair_ofDual (hpair.symm ▸ hr)),
       fun h ↦ hvl (Set.mem_singleton_iff.mpr
        (Dual.toDual.injective (Set.mem_singleton_iff.mp h)))⟩
    have hg₀ : Collineation.ofDual g ∈ lineSymmetryGroup P l := by
      rw [mem_lineSymmetryGroup_iff_dual, Collineation.dual_ofDual]; exact hg
    refine ⟨Collineation.ofDual g, hg₀, ?_⟩
    rw [Collineation.ofDual_lineEquiv, hguv, Dual.ofDual_toDual]

/-- Every point symmetry `g ∈ pointSymmetryGroup L x` fixing a point `w ∉ perp L x` is `1`. -/
theorem eq_one_of_pointSymmetryGroup_fix_nonperp [hQ : IsGeneralizedQuadrangle P L] {x w : P}
    {g : Collineation P L} (hg : g ∈ pointSymmetryGroup L x) (hwx : w ∉ perp L x)
    (hgw : g.pointEquiv w = w) : g = 1 := by
  have hfix_perp : ∀ {u : P}, u ∉ perp L x → g.pointEquiv u = u →
      ∀ v ∈ perp L u, g.pointEquiv v = v := by
    intro u hux hgu v ⟨m, hum, hvm⟩
    have hxm : x ∉ m := fun hxm ↦ hux ⟨m, hxm, hum⟩
    let r := IsGeneralizedQuadrangle.projPoint hxm
    have hrm : r ∈ m := IsGeneralizedQuadrangle.projPoint_mem hxm
    have hrx : r ∈ perp L x := projPoint_collinear' hxm
    have hur : u ≠ r := fun h ↦ hux (h ▸ hrx)
    have hgr : g.pointEquiv r = r := hg r hrx
    have hum' : u ∈ g.lineEquiv m := by rw [← hgu]; exact g.toIso.mem_iff.mpr hum
    have hrm' : r ∈ g.lineEquiv m := by rw [← hgr]; exact g.toIso.mem_iff.mpr hrm
    have hgm : g.lineEquiv m = m := PartialLinear.eq_of_ne_point hur hum' hrm' hum hrm
    by_cases hvr : v = r
    · exact hvr ▸ hgr
    · have hvx : v ∉ perp L x := fun hvx ↦ hvr (projPoint_uniq hxm hvm hvx)
      obtain ⟨k, hvk, hkm⟩ := exists_ne_line_through v m
      have hxk : x ∉ k := fun hxk ↦ hvx ⟨k, hxk, hvk⟩
      let q := IsGeneralizedQuadrangle.projPoint hxk
      have hqk : q ∈ k := IsGeneralizedQuadrangle.projPoint_mem hxk
      have hqx : q ∈ perp L x := projPoint_collinear' hxk
      have hvq : v ≠ q := fun h ↦ hvx (h ▸ hqx)
      have hqm : q ∉ m := fun hqm ↦ hkm (PartialLinear.eq_of_ne_point hvq hvk hqk hvm hqm)
      have hgv_m : g.pointEquiv v ∈ m := hgm ▸ g.toIso.mem_iff.mpr hvm
      have hgv_col : Collinear L q (g.pointEquiv v) :=
        ⟨g.lineEquiv k, by rw [← hg q hqx]; exact g.toIso.mem_iff.mpr hqk,
          g.toIso.mem_iff.mpr hvk⟩
      exact (projPoint_uniq hqm hgv_m hgv_col).trans
        (projPoint_uniq hqm hvm ⟨k, hqk, hvk⟩).symm
  have hfix_pt : ∀ p : P, g.pointEquiv p = p := by
    intro p
    by_cases hpx : p ∈ perp L x; · exact hg p hpx
    by_cases hpw : p ∈ perp L w; · exact hfix_perp hwx hgw p hpw
    rcases hQ.three_le_linesThrough w with ⟨m₁, m₂, _, hwm₁, hwm₂, _, hm₁₂, _⟩
    have hpm₁ : p ∉ m₁ := fun h ↦ hpw ⟨m₁, hwm₁, h⟩
    have hpm₂ : p ∉ m₂ := fun h ↦ hpw ⟨m₂, hwm₂, h⟩
    let v₁ := IsGeneralizedQuadrangle.projPoint hpm₁
    let v₂ := IsGeneralizedQuadrangle.projPoint hpm₂
    let j₁ := IsGeneralizedQuadrangle.projLine hpm₁
    have hv₁m₁ : v₁ ∈ m₁ := IsGeneralizedQuadrangle.projPoint_mem hpm₁
    have hv₂m₂ : v₂ ∈ m₂ := IsGeneralizedQuadrangle.projPoint_mem hpm₂
    have hpj₁ : p ∈ j₁ := IsGeneralizedQuadrangle.mem_projLine hpm₁
    have hv₁j₁ : v₁ ∈ j₁ := IsGeneralizedQuadrangle.projPoint_mem_projLine hpm₁
    have hv₁w : v₁ ∈ perp L w := ⟨m₁, hwm₁, hv₁m₁⟩
    have hv₂w : v₂ ∈ perp L w := ⟨m₂, hwm₂, hv₂m₂⟩
    by_cases hv₁x : v₁ ∉ perp L x
    · exact hfix_perp hv₁x (hfix_perp hwx hgw v₁ hv₁w) p ⟨j₁, hv₁j₁, hpj₁⟩
    by_cases hv₂x : v₂ ∉ perp L x
    · exact hfix_perp hv₂x (hfix_perp hwx hgw v₂ hv₂w) p (projPoint_collinear' hpm₂).symm
    rw [not_not] at hv₁x hv₂x
    have hv₁w_ne : v₁ ≠ w := fun h ↦ hwx (h ▸ hv₁x)
    have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hm₁₂
      (PartialLinear.eq_of_ne_point hv₁w_ne hv₁m₁ hwm₁ (h ▸ hv₂m₂) hwm₂)
    obtain ⟨q, hqj₁, hqp, hqv₁⟩ := exists_ne_two_points_on j₁ p v₁
    have hqx : q ∉ perp L x := fun hqx ↦ hpx
      ⟨j₁, mem_of_collinear hqv₁.symm hv₁j₁ hqj₁ hv₁x hqx, hpj₁⟩
    have hqm₂ : q ∉ m₂ := fun hqm₂ ↦ hpm₁ (by
      have hqm₁ : q ∈ m₁ := mem_of_collinear hv₁w_ne hv₁m₁ hwm₁ ⟨j₁, hqj₁, hv₁j₁⟩ ⟨m₂, hqm₂, hwm₂⟩
      exact (PartialLinear.eq_of_ne_point hqv₁ hqj₁ hv₁j₁ hqm₁ hv₁m₁) ▸ hpj₁)
    let b := IsGeneralizedQuadrangle.projPoint hqm₂
    have hbm₂ : b ∈ m₂ := IsGeneralizedQuadrangle.projPoint_mem hqm₂
    have hbx : b ∉ perp L x := fun hbx ↦ by
      have hxm₂ : x ∉ m₂ := fun hxm₂ ↦ hwx ⟨m₂, hxm₂, hwm₂⟩
      have hbv₂ : b = v₂ := (projPoint_uniq hxm₂ hbm₂ hbx).trans
        (projPoint_uniq hxm₂ hv₂m₂ hv₂x).symm
      have hv₂j₁ : v₂ ∈ j₁ := mem_of_collinear hqp.symm hpj₁ hqj₁
        (projPoint_collinear' hpm₂).symm (hbv₂ ▸ (projPoint_collinear' hqm₂).symm)
      exact hpx ⟨j₁, mem_of_collinear hv₁₂ hv₁j₁ hv₂j₁ hv₁x hv₂x, hpj₁⟩
    exact hfix_perp hqx (hfix_perp hbx (hfix_perp hwx hgw b ⟨m₂, hwm₂, hbm₂⟩) q
      (projPoint_collinear' hqm₂).symm) p ⟨j₁, hqj₁, hpj₁⟩
  apply Collineation.ext (Equiv.ext hfix_pt) (Equiv.ext fun l ↦ ?_)
  obtain ⟨p₁, p₂, _, hp₁, hp₂, _, hne, _⟩ := hQ.three_le_pointsOn l
  have hp₁' : p₁ ∈ g.lineEquiv l := by rw [← hfix_pt p₁]; exact g.toIso.mem_iff.mpr hp₁
  have hp₂' : p₂ ∈ g.lineEquiv l := by rw [← hfix_pt p₂]; exact g.toIso.mem_iff.mpr hp₂
  exact PartialLinear.eq_of_ne_point hne hp₁' hp₂' hp₁ hp₂

private lemma exists_mem_setPerp_sdiff_and_not_perp [IsGeneralizedQuadrangle P L]
    {x y z : P} (hy : y ∈ perp L x) (hz : z ∈ perp L x) (hnc : ¬ Collinear L y z) :
    (∃ q : P, q ∈ setPerp L {y, z} \ {x}) ∧ ∀ q ∈ setPerp L {y, z} \ {x}, q ∉ perp L x := by
  refine ⟨?_, fun q ⟨hq, hqx⟩ hqp ↦ hqx (eq_of_mem_setPerp_pair_of_mem_perp hy hz hnc hq hqp)⟩
  obtain ⟨ly, hxy, hyy⟩ := hy; obtain ⟨lz, hxz, hzz⟩ := hz
  obtain ⟨m, hym, hmly⟩ := exists_ne_line_through y ly
  have hzm : z ∉ m := fun hzm ↦ hnc ⟨m, hym, hzm⟩
  let q := IsGeneralizedQuadrangle.projPoint hzm
  have hqm : q ∈ m := IsGeneralizedQuadrangle.projPoint_mem hzm
  have hyx : y ≠ x := fun h ↦ hnc ⟨lz, h ▸ hxz, hzz⟩
  have hqx : q ≠ x := fun h ↦ hmly (PartialLinear.eq_of_ne_point hyx hym (h ▸ hqm) hyy hxy)
  refine ⟨q, ⟨fun p hp ↦ ?_, hqx⟩⟩
  rcases Set.mem_insert_iff.mp hp with rfl | hp'
  · exact ⟨m, hym, hqm⟩
  · rw [Set.mem_singleton_iff.mp hp']; exact projPoint_collinear' hzm

/-- Every center of symmetry `x : P` is a regular point, and `pointSymmetryGroup L x` acts
sharply transitively on `setPerp L {y, z} \ {x}` for all noncollinear `y, z ∈ perp L x`. -/
theorem IsCenterOfSymmetry.isRegularPoint [IsGeneralizedQuadrangle P L] {x : P}
    (hx : IsCenterOfSymmetry L x) :
    IsRegularPoint L x ∧ ∀ y z : P, y ∈ perp L x → z ∈ perp L x → ¬ Collinear L y z →
      ∀ u ∈ setPerp L {y, z} \ {x}, ∀ v ∈ setPerp L {y, z} \ {x},
        ∃! g : Collineation P L, g ∈ pointSymmetryGroup L x ∧ g.pointEquiv u = v := by
  rcases hx with ⟨y₀, z₀, hy₀, hz₀, hnc₀, htrans₀⟩
  have hpair_mem : ∀ {a b q : P}, Collinear L a q → Collinear L b q → q ∈ setPerp L {a, b} := by
    intro a b q ha hb p hp
    rcases Set.mem_insert_iff.mp hp with rfl | hp'
    · exact ha
    · rw [Set.mem_singleton_iff.mp hp']; exact hb
  have hstep : ∀ {a b c : P}, a ∈ perp L x → b ∈ perp L x → c ∈ perp L x →
      ¬ Collinear L a b → ¬ Collinear L a c →
      (∀ u ∈ setPerp L {a, b} \ {x}, ∀ v ∈ setPerp L {a, b} \ {x},
        ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v) →
      (∀ u ∈ setPerp L {a, c} \ {x}, ∀ v ∈ setPerp L {a, c} \ {x},
        ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v) := by
    intro a b c ha hb hc hnab hnac htr u ⟨hu, hux⟩ v ⟨hv, hvx⟩
    obtain ⟨lu, hau_lu, hu_lu⟩ := hu a (by simp)
    obtain ⟨lv, hav_lv, hv_lv⟩ := hv a (by simp)
    have hblu : b ∉ lu := fun h ↦ hnab ⟨lu, hau_lu, h⟩
    have hblv : b ∉ lv := fun h ↦ hnab ⟨lv, hav_lv, h⟩
    let r₁ := IsGeneralizedQuadrangle.projPoint hblu
    let r₂ := IsGeneralizedQuadrangle.projPoint hblv
    have hr₁_lu : r₁ ∈ lu := IsGeneralizedQuadrangle.projPoint_mem hblu
    have hr₂_lv : r₂ ∈ lv := IsGeneralizedQuadrangle.projPoint_mem hblv
    have hr₁_mem : r₁ ∈ setPerp L {a, b} \ {x} :=
      ⟨hpair_mem ⟨lu, hau_lu, hr₁_lu⟩ (projPoint_collinear' hblu),
       fun h ↦ (exists_mem_setPerp_sdiff_and_not_perp ha hc hnac).2 u ⟨hu, hux⟩
        ⟨lu, h ▸ hr₁_lu, hu_lu⟩⟩
    have hr₂_mem : r₂ ∈ setPerp L {a, b} \ {x} :=
      ⟨hpair_mem ⟨lv, hav_lv, hr₂_lv⟩ (projPoint_collinear' hblv),
       fun h ↦ (exists_mem_setPerp_sdiff_and_not_perp ha hc hnac).2 v ⟨hv, hvx⟩
        ⟨lv, h ▸ hr₂_lv, hv_lv⟩⟩
    obtain ⟨g, hg, hgr⟩ := htr r₁ hr₁_mem r₂ hr₂_mem
    have har₂ : a ≠ r₂ := fun h ↦ hnab (h ▸ (projPoint_collinear' hblv).symm)
    have halu' : a ∈ g.lineEquiv lu := by rw [← hg a ha]; exact g.toIso.mem_iff.mpr hau_lu
    have hr₂lu' : r₂ ∈ g.lineEquiv lu := by rw [← hgr]; exact g.toIso.mem_iff.mpr hr₁_lu
    have hglu : g.lineEquiv lu = lv := PartialLinear.eq_of_ne_point har₂ halu' hr₂lu' hav_lv hr₂_lv
    have hclv : c ∉ lv := fun h ↦ hnac ⟨lv, hav_lv, h⟩
    have hgu_col : Collinear L c (g.pointEquiv u) := by
      rw [← hg c hc, g.collinear_iff]; exact hu c (by simp)
    exact ⟨g, hg, (projPoint_uniq hclv (hglu ▸ g.toIso.mem_iff.mpr hu_lu) hgu_col).trans
      (projPoint_uniq hclv hv_lv (hv c (by simp))).symm⟩
  have hswap : ∀ {a b : P}, (∀ u ∈ setPerp L {a, b} \ {x}, ∀ v ∈ setPerp L {a, b} \ {x},
        ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v) →
      ∀ u ∈ setPerp L {b, a} \ {x}, ∀ v ∈ setPerp L {b, a} \ {x},
        ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v := by
    intro a b h u hu v hv
    have heq : ({b, a} : Set P) = {a, b} := Set.pair_comm b a
    exact h u (heq ▸ hu) v (heq ▸ hv)
  have htrans_all : ∀ y z : P, y ∈ perp L x → z ∈ perp L x → ¬ Collinear L y z →
      ∀ u ∈ setPerp L {y, z} \ {x}, ∀ v ∈ setPerp L {y, z} \ {x},
        ∃ g ∈ pointSymmetryGroup L x, g.pointEquiv u = v := by
    intro y z hy hz hnc
    by_cases hnyz : ¬ Collinear L y₀ z
    · exact hswap (hstep hz hy₀ hy (mt Collinear.symm hnyz) (mt Collinear.symm hnc)
        (hswap (hstep hy₀ hz₀ hz hnc₀ hnyz htrans₀)))
    · rw [not_not] at hnyz
      have hnyy : ¬ Collinear L y₀ y := fun hcol ↦ by
        obtain ⟨ly₀, hxy₀, hy₀y₀⟩ := hy₀
        have hy₀x : y₀ ≠ x := fun h ↦ hnc₀ (h ▸ hz₀)
        exact hnc ⟨ly₀, mem_of_collinear hy₀x hy₀y₀ hxy₀ hcol.symm hy.symm,
          mem_of_collinear hy₀x hy₀y₀ hxy₀ hnyz.symm hz.symm⟩
      exact hstep hy hy₀ hz (mt Collinear.symm hnyy) hnc
        (hswap (hstep hy₀ hz₀ hy hnc₀ hnyy htrans₀))
  have hsharp_all : ∀ y z : P, y ∈ perp L x → z ∈ perp L x → ¬ Collinear L y z →
      ∀ u ∈ setPerp L {y, z} \ {x}, ∀ v ∈ setPerp L {y, z} \ {x},
        ∃! g : Collineation P L, g ∈ pointSymmetryGroup L x ∧ g.pointEquiv u = v := by
    intro y z hy hz hnc u hu v hv
    obtain ⟨g, hg, hguv⟩ := htrans_all y z hy hz hnc u hu v hv
    refine ⟨g, ⟨hg, hguv⟩, fun g' ⟨hg', hg'uv⟩ ↦ ?_⟩
    have hinv : g⁻¹ * g' = 1 := eq_one_of_pointSymmetryGroup_fix_nonperp
      (mul_mem (inv_mem hg) hg') ((exists_mem_setPerp_sdiff_and_not_perp hy hz hnc).2 u hu)
      (by change g.pointEquiv.symm (g'.pointEquiv u) = u
          rw [hg'uv, ← hguv, g.pointEquiv.symm_apply_apply])
    exact (inv_mul_eq_one.mp hinv).symm
  refine ⟨fun w hncw ↦ ⟨hncw, fun z hz l hzl ↦ ?_⟩, hsharp_all⟩
  have hzx : Collinear L x z := hz x (by simp)
  have hzw : Collinear L w z := hz w (by simp)
  rcases hzw with ⟨k, hwk, hzk⟩
  have hzw' : Collinear L w z := ⟨k, hwk, hzk⟩
  obtain ⟨m, hwm, hmk⟩ := exists_ne_line_through w k
  have hxm : x ∉ m := fun hxm ↦ hncw ⟨m, hxm, hwm⟩
  let q := IsGeneralizedQuadrangle.projPoint hxm
  have hqm : q ∈ m := IsGeneralizedQuadrangle.projPoint_mem hxm
  have hqx : q ∈ perp L x := projPoint_collinear' hxm
  have hqw : Collinear L w q := ⟨m, hwm, hqm⟩
  have hwz : w ≠ z := fun h ↦ hncw (h ▸ hzx)
  have hq_mem : q ∈ setPerp L {x, w} := hpair_mem hqx hqw
  have hnc_zq : ¬ Collinear L z q := fun ⟨j, hzj, hqj⟩ ↦ by
    have hqz : q ≠ z := fun h ↦ hmk (PartialLinear.eq_of_ne_point hwz hwm (h ▸ hqm) hwk hzk)
    have hwj : w ∈ j := mem_of_collinear hqz.symm hzj hqj hzw' hqw
    have hjk : k = j := PartialLinear.eq_of_ne_point hwz hwk hzk hwj hzj
    exact hmk (PartialLinear.eq_of_ne_point (fun h : q = w ↦ hncw (h ▸ hqx))
      hqm hwm (hjk.symm ▸ hqj) hwk)
  have hql : q ∉ l := fun hql ↦ hnc_zq ⟨l, hzl, hql⟩
  by_cases hxl : x ∈ l
  · exact ⟨x, ⟨hxl, subset_setPerp_setPerp {x, w} (Set.mem_insert x {w})⟩, fun p ⟨hpl, hp⟩ ↦
      (projPoint_uniq hql hpl (hp q hq_mem)).trans (projPoint_uniq hql hxl hqx.symm).symm⟩
  · let u := IsGeneralizedQuadrangle.projPoint hql
    have hul : u ∈ l := IsGeneralizedQuadrangle.projPoint_mem hql
    have hu_mem : u ∈ setPerp L {z, q} \ {x} :=
      ⟨hpair_mem ⟨l, hzl, hul⟩ (projPoint_collinear' hql), fun h ↦ hxl (h ▸ hul)⟩
    have hw_mem : w ∈ setPerp L {z, q} \ {x} :=
      ⟨hpair_mem hzw'.symm hqw.symm, fun h ↦ hncw (h ▸ Collinear.refl (L := L) x)⟩
    refine ⟨u, ⟨hul, fun y hy ↦ ?_⟩, fun u' ⟨hu'l, hu'⟩ ↦ projPoint_uniq hql hu'l (hu' q hq_mem)⟩
    obtain ⟨g, hg, hgw⟩ := htrans_all z q hzx hqx hnc_zq w hw_mem u hu_mem
    rw [← hg y (hy x (by simp)), ← hgw, g.collinear_iff]
    exact (hy w (by simp)).symm

/-- Dual of `IsCenterOfSymmetry.isRegularPoint`: every axis of symmetry `l : L` is a regular line
and `lineSymmetryGroup P l` acts sharply transitively on `lineSetPerp P {m, n} \ {l}`. -/
theorem IsAxisOfSymmetry.isRegularLine [IsGeneralizedQuadrangle P L] {l : L}
    (hl : IsAxisOfSymmetry P l) :
    IsRegularLine P l ∧ ∀ m n : L, m ∈ linePerp P l → n ∈ linePerp P l → ¬ Concurrent P m n →
      ∀ u ∈ lineSetPerp P {m, n} \ {l}, ∀ v ∈ lineSetPerp P {m, n} \ {l},
        ∃! g : Collineation P L, g ∈ lineSymmetryGroup P l ∧ g.lineEquiv u = v := by
  obtain ⟨hreg, hsharp⟩ :=
    IsCenterOfSymmetry.isRegularPoint (P := Dual L) (L := Dual P) (isAxisOfSymmetry_iff_dual.mp hl)
  refine ⟨hreg, fun m n hm hn hnc u ⟨hu, hul⟩ v ⟨hv, hvl⟩ ↦ ?_⟩
  obtain ⟨g, ⟨hg, hguv⟩, huniq⟩ := hsharp (Dual.toDual m) (Dual.toDual n) hm hn hnc
    (Dual.toDual u) ⟨fun r hr ↦ hu (Dual.ofDual r) (mem_pair_ofDual hr),
      fun h ↦ hul (Set.mem_singleton_iff.mpr
        (Dual.toDual.injective (Set.mem_singleton_iff.mp h)))⟩
    (Dual.toDual v) ⟨fun r hr ↦ hv (Dual.ofDual r) (mem_pair_ofDual hr),
      fun h ↦ hvl (Set.mem_singleton_iff.mpr
        (Dual.toDual.injective (Set.mem_singleton_iff.mp h)))⟩
  have hg₀ : Collineation.ofDual g ∈ lineSymmetryGroup P l := by
    rw [mem_lineSymmetryGroup_iff_dual, Collineation.dual_ofDual]; exact hg
  have hguv₀ : (Collineation.ofDual g).lineEquiv u = v := by
    rw [Collineation.ofDual_lineEquiv, hguv, Dual.ofDual_toDual]
  refine ⟨Collineation.ofDual g, ⟨hg₀, hguv₀⟩, fun g' ⟨hg', hg'uv⟩ ↦ ?_⟩
  have hge : g'.dual = g := huniq g'.dual ⟨mem_lineSymmetryGroup_iff_dual.mp hg',
    congrArg Dual.toDual hg'uv⟩
  rw [← hge, Collineation.ofDual_dual]

end Symmetries

section DerivedPlane

section
variable {P : Type*} (L : Type*) [Membership P L]

/-- Points of the derived projective plane `Γ_x` at `x`: lines incident with `x`, and hyperbolic
traces `{u, x}^⊥` for points `u` noncollinear with `x`. -/
inductive DerivedPlanePoint (x : P) : Type _
  | ofLine (l : L) (hl : x ∈ l)
  | ofHyperbolic (S : Set P) (hS : ∃ u : P, ¬ Collinear L x u ∧ S = setPerp L {u, x})

/-- Lines of the derived plane `Γ_x` at `x`: points collinear with `x` (including `x`). -/
abbrev DerivedPlaneLine (x : P) : Type _ := { y : P // y ∈ perp L x }

/-- Incidence in `Γ_x` by inverse containment. -/
instance instMembershipDerivedPlane {x : P} :
    Membership (DerivedPlanePoint L x) (DerivedPlaneLine L x) where
  mem y p := match p with
    | DerivedPlanePoint.ofLine l _ => y.val ∈ l
    | DerivedPlanePoint.ofHyperbolic S _ => y.val ∈ S

/-- A regular point `x : P` is *projective* if `Γ_x` admits a `ProjectivePlane` structure. -/
def IsProjectivePoint (x : P) : Prop :=
  IsRegularPoint L x ∧ Nonempty (ProjectivePlane (DerivedPlanePoint L x) (DerivedPlaneLine L x))
end

variable {P L : Type*} [Membership P L]

@[simp] lemma mem_derivedPlane_ofLine {x : P} (l : L) (hl : x ∈ l) (y : DerivedPlaneLine L x) :
    DerivedPlanePoint.ofLine l hl ∈ y ↔ y.val ∈ l := Iff.rfl

@[simp] lemma mem_derivedPlane_ofHyperbolic {x : P} (S : Set P)
    (hS : ∃ u : P, ¬ Collinear L x u ∧ S = setPerp L {u, x}) (y : DerivedPlaneLine L x) :
    DerivedPlanePoint.ofHyperbolic S hS ∈ y ↔ y.val ∈ S := Iff.rfl

@[simp, grind =] lemma isProjectivePoint_iff {x : P} :
    IsProjectivePoint L x ↔ IsRegularPoint L x ∧
      Nonempty (ProjectivePlane (DerivedPlanePoint L x) (DerivedPlaneLine L x)) := Iff.rfl

private lemma setPerp_pair_subset_of_regular [IsGeneralizedQuadrangle P L] {x a b y₁ y₂ : P}
    (hx : IsRegularPoint L x) (ha : ¬ Collinear L x a)
    (hnc_y : ¬ Collinear L y₁ y₂) (ha₁ : y₁ ∈ setPerp L {a, x}) (ha₂ : y₂ ∈ setPerp L {a, x})
    (hb₁ : y₁ ∈ setPerp L {b, x}) (hb₂ : y₂ ∈ setPerp L {b, x}) :
    setPerp L {a, x} ⊆ setPerp L {b, x} := by
  obtain ⟨l, hbl, hy₁l⟩ := hb₁ b (by simp)
  obtain ⟨w, ⟨hwl, hw_perp⟩, _⟩ := (hx a ha).2 y₁ (by simpa [Set.pair_comm] using ha₁) l hy₁l
  have hy₂l : y₂ ∉ l := fun h ↦ hnc_y ⟨l, hy₁l, h⟩
  have hw_eq : w = b := (projPoint_uniq hy₂l hwl
    (hw_perp y₂ (by simpa [Set.pair_comm] using ha₂))).trans
    (projPoint_uniq hy₂l hbl (hb₂ b (by simp)).symm).symm
  have hb_dperp : b ∈ setPerp L (setPerp L {x, a}) := hw_eq ▸ hw_perp
  intro z hz c hc
  rcases Set.mem_insert_iff.mp hc with rfl | hc'
  · exact (hb_dperp z (by simpa [Set.pair_comm] using hz)).symm
  · rw [Set.mem_singleton_iff.mp hc']; exact hz x (by simp)

/-- For every regular point `x`, the derived incidence structure `Γ_x` is partial linear. -/
theorem IsRegularPoint.partialLinear_derivedPlane [IsGeneralizedQuadrangle P L] {x : P}
    (hx : IsRegularPoint L x) :
    PartialLinear (DerivedPlanePoint L x) (DerivedPlaneLine L x) where
  eq_or_eq {p₁ p₂ y₁ y₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hy : y₁ = y₂
    · exact Or.inr hy
    left
    have hne : y₁.val ≠ y₂.val := fun h ↦ hy (Subtype.ext h)
    cases p₁ with
    | ofLine l₁ hl₁ =>
      cases p₂ with
      | ofLine l₂ hl₂ => congr 1; exact PartialLinear.eq_of_ne_point hne h₁₁ h₁₂ h₂₁ h₂₂
      | ofHyperbolic S₂ hS₂ =>
        exfalso; rcases hS₂ with ⟨u₂, hnc₂, rfl⟩
        exact hnc₂ ⟨l₁, hl₁, mem_of_collinear hne h₁₁ h₁₂ (h₂₁ u₂ (by simp)) (h₂₂ u₂ (by simp))⟩
    | ofHyperbolic S₁ hS₁ =>
      cases p₂ with
      | ofLine l₂ hl₂ =>
        exfalso; rcases hS₁ with ⟨u₁, hnc₁, rfl⟩
        exact hnc₁ ⟨l₂, hl₂, mem_of_collinear hne h₂₁ h₂₂ (h₁₁ u₁ (by simp)) (h₁₂ u₁ (by simp))⟩
      | ofHyperbolic S₂ hS₂ =>
        rcases hS₁ with ⟨u₁, hnc₁, rfl⟩; rcases hS₂ with ⟨u₂, hnc₂, rfl⟩
        have hnc_y : ¬ Collinear L y₁.val y₂.val := fun ⟨l, hy₁l, hy₂l⟩ ↦
          hnc₁ ⟨l, mem_of_collinear hne hy₁l hy₂l y₁.property y₂.property,
            mem_of_collinear hne hy₁l hy₂l (h₁₁ u₁ (by simp)) (h₁₂ u₁ (by simp))⟩
        congr 1
        exact Set.Subset.antisymm
          (setPerp_pair_subset_of_regular hx hnc₁ hnc_y h₁₁ h₁₂ h₂₁ h₂₂)
          (setPerp_pair_subset_of_regular hx hnc₂ hnc_y h₂₁ h₂₂ h₁₁ h₁₂)

end DerivedPlane

section Witnesses

/-- Binary coordinate vector in `(Fin 4 → ZMod 2) \ {0}` encoding `x.val + 1` for `x : Fin 15`. -/
def symplecticTwoVec (x : Fin 15) (k : Fin 4) : ZMod 2 :=
  if Nat.testBit (x.val + 1) k.val then 1 else 0

/-- Plücker incidence operator on `Fin 4 → ZMod 2` cutting out the `l`-th totally isotropic
plane of `W(2)`. -/
def symplecticTwoPlucker (l : Fin 15) (x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  let p02 := symplecticTwoVec l 0; let p13 := symplecticTwoVec l 1
  let p03 := symplecticTwoVec l 2; let p12 := symplecticTwoVec l 3
  let p01 := p02 * p13 + p03 * p12
  fun | 0 => x 0 * p12 + x 1 * p02 + x 2 * p01 | 1 => x 0 * p13 + x 1 * p03 + x 3 * p01
      | 2 => x 0 * p01 + x 2 * p03 + x 3 * p02 | 3 => x 1 * p01 + x 2 * p13 + x 3 * p12

/-- Boolean Plücker incidence test for `W(2)`. -/
def symplecticTwoInc (x l : Fin 15) : Bool :=
  symplecticTwoPlucker l (symplecticTwoVec x) 0 == 0 &&
  symplecticTwoPlucker l (symplecticTwoVec x) 1 == 0 &&
  symplecticTwoPlucker l (symplecticTwoVec x) 2 == 0 &&
  symplecticTwoPlucker l (symplecticTwoVec x) 3 == 0

/-- Point carrier of the symplectic quadrangle `W(2)` (`15` projective points over `ZMod 2`). -/
abbrev SymplecticTwoPoint : Type := Fin 15

/-- Line carrier of the symplectic quadrangle `W(2)` (`15` totally isotropic lines over `ZMod 2`),
wrapped as a structure for a dedicated `Membership` instance. -/
@[ext]
structure SymplecticTwoLine where
  /-- Index of the totally isotropic plane in `Fin 15`. -/
  idx : Fin 15
  deriving DecidableEq

/-- Point-line incidence on `W(2)`. -/
instance instMembershipSymplecticTwo : Membership SymplecticTwoPoint SymplecticTwoLine where
  mem l p := symplecticTwoInc p l.idx = true

private def sympTwoFormB (p q : Fin 15) : Bool :=
  let u := symplecticTwoVec p; let v := symplecticTwoVec q
  u 0 * v 1 + u 1 * v 0 + u 2 * v 3 + u 3 * v 2 == 0

private lemma sympTwoFormB_iff_collinear (p q : Fin 15) :
    sympTwoFormB p q = true ↔ ∃ m : SymplecticTwoLine, p ∈ m ∧ q ∈ m := by
  have h : sympTwoFormB p q = true ↔ ∃ i : Fin 15,
      symplecticTwoInc p i = true ∧ symplecticTwoInc q i = true := by
    fin_cases p <;> revert q <;> decide
  exact h.trans ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, hi⟩, fun ⟨⟨i⟩, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Non-vacuity positive witness: `W(2)` is a thick generalized quadrangle. -/
instance instIsGeneralizedQuadrangleSymplecticTwo :
    IsGeneralizedQuadrangle SymplecticTwoPoint SymplecticTwoLine where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    rcases l₁ with ⟨i₁⟩; rcases l₂ with ⟨i₂⟩
    by_cases hi : i₁ = i₂
    · exact Or.inr (congrArg SymplecticTwoLine.mk hi)
    left
    have hcard : ∀ j₁ j₂ : Fin 15, j₁ ≠ j₂ → ((Finset.univ : Finset (Fin 15)).filter
        fun x ↦ symplecticTwoInc x j₁ && symplecticTwoInc x j₂).card ≤ 1 := by
      intro j₁ j₂ hne; revert hne; fin_cases j₁ <;> revert j₂ <;> decide
    exact Finset.card_le_one.mp (hcard i₁ i₂ hi)
      p₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true _ _ |>.mpr ⟨h₁₁, h₁₂⟩⟩)
      p₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true _ _ |>.mpr ⟨h₂₁, h₂₂⟩⟩)
  nonempty_points := ⟨0⟩
  existsUnique_proj {p l} hpl := by
    rcases l with ⟨i⟩
    have hcard : ∀ (x y : Fin 15), ¬ symplecticTwoInc x y = true →
        ((Finset.univ : Finset (Fin 15)).filter
          fun q ↦ symplecticTwoInc q y && sympTwoFormB x q).card = 1 := by
      intro x y hxy; revert hxy; fin_cases x <;> revert y <;> decide
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hcard p i hpl)
    have hqm : q ∈ (Finset.univ : Finset (Fin 15)).filter
        fun r ↦ symplecticTwoInc r i && sympTwoFormB p r := by
      rw [hq]; exact Finset.mem_singleton_self q
    have hqb := (Finset.mem_filter.mp hqm).2
    rw [Bool.and_eq_true] at hqb
    refine ⟨q, ⟨hqb.1, (sympTwoFormB_iff_collinear p q).mp hqb.2⟩, fun q' ⟨hq'i, hcol'⟩ ↦ ?_⟩
    have hq'm : q' ∈ (Finset.univ : Finset (Fin 15)).filter
        fun r ↦ symplecticTwoInc r i && sympTwoFormB p r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Bool.and_eq_true _ _ |>.mpr ⟨hq'i, (sympTwoFormB_iff_collinear p q').mpr hcol'⟩⟩
    rw [hq] at hq'm
    exact Finset.mem_singleton.mp hq'm
  three_le_pointsOn l := by
    rcases l with ⟨i⟩
    have hcard : ((Finset.univ : Finset (Fin 15)).filter (symplecticTwoInc · i)).card = 3 := by
      revert i; decide
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, heq⟩ := Finset.card_eq_three.mp hcard
    have hm : ∀ {x}, x ∈ ({p₁, p₂, p₃} : Finset (Fin 15)) → symplecticTwoInc x i = true := by
      intro x hx; rw [← heq] at hx; exact (Finset.mem_filter.mp hx).2
    exact ⟨p₁, p₂, p₃, hm (by simp), hm (by simp), hm (by simp), h₁₂, h₁₃, h₂₃⟩
  three_le_linesThrough p := by
    have hcard : ((Finset.univ : Finset (Fin 15)).filter (symplecticTwoInc p ·)).card = 3 := by
      revert p; decide
    obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, heq⟩ := Finset.card_eq_three.mp hcard
    have hm : ∀ {i}, i ∈ ({i₁, i₂, i₃} : Finset (Fin 15)) → symplecticTwoInc p i = true := by
      intro i hi; rw [← heq] at hi; exact (Finset.mem_filter.mp hi).2
    exact ⟨⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩, hm (by simp), hm (by simp), hm (by simp),
      fun h ↦ h₁₂ (congrArg SymplecticTwoLine.idx h),
      fun h ↦ h₁₃ (congrArg SymplecticTwoLine.idx h),
      fun h ↦ h₂₃ (congrArg SymplecticTwoLine.idx h)⟩

/-- Negative witness 1: the `7`-point Fano plane `(ZMod 7, FanoCyclicLine)` is not a thick
generalized quadrangle. -/
theorem not_isGeneralizedQuadrangle_fanoCyclic :
    ¬ IsGeneralizedQuadrangle (ZMod 7) FanoCyclicLine := by
  intro hQ
  have hmem : ∀ p s : ZMod 7, p - s ∈ ({0, 1, 3} : Finset (ZMod 7)) →
      p ∈ (⟨s⟩ : FanoCyclicLine) := fun p s h ↦
    CyclicLine.mem_iff.mpr (by rwa [fanoDiffSet_def])
  exact hQ.hasNoTriangles 0 1 2 ⟨0⟩ ⟨1⟩ ⟨6⟩
    (by decide) (by decide) (by decide)
    (fun h ↦ by have := congrArg CyclicLine.shift h; revert this; decide)
    (fun h ↦ by have := congrArg CyclicLine.shift h; revert this; decide)
    (fun h ↦ by have := congrArg CyclicLine.shift h; revert this; decide)
    (hmem 0 0 (by decide)) (hmem 1 0 (by decide))
    (hmem 1 1 (by decide)) (hmem 2 1 (by decide))
    (hmem 2 6 (by decide)) (hmem 0 6 (by decide))

/-- Line type of the thin `(2 × 2)`-grid on `Bool × Bool`. -/
abbrev GridTwoLine : Type := Bool ⊕ Bool

/-- Point-line incidence on the thin `(2 × 2)`-grid. -/
instance instMembershipGridTwo : Membership (Bool × Bool) GridTwoLine where
  mem l p := match l with
    | Sum.inl r => p.1 = r
    | Sum.inr c => p.2 = c

/-- Negative witness 2: the thin `(2 × 2)`-grid on `Bool × Bool` is not a thick generalized
quadrangle (every line contains only `2` points). -/
theorem not_isGeneralizedQuadrangle_gridTwo :
    ¬ IsGeneralizedQuadrangle (Bool × Bool) GridTwoLine := by
  intro hQ
  rcases hQ.three_le_pointsOn (Sum.inl false : GridTwoLine) with
    ⟨⟨r₁, c₁⟩, ⟨r₂, c₂⟩, ⟨r₃, c₃⟩, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
  change r₁ = false at h₁; change r₂ = false at h₂; change r₃ = false at h₃
  subst h₁ h₂ h₃
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ h₁₂ (congrArg _ h)
  have hc₁₃ : c₁ ≠ c₃ := fun h ↦ h₁₃ (congrArg _ h)
  have hc₂₃ : c₂ ≠ c₃ := fun h ↦ h₂₃ (congrArg _ h)
  revert c₁ c₂ c₃ hc₁₂ hc₁₃ hc₂₃; decide

end Witnesses

end Configuration
