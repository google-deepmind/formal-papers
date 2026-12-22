/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Configuration.LeviGraph

import PaperLib.Combinatorics.Configuration.AffinePlane

/-!
# Elliptic Semiplanes via Flagless Point–Line Deletion from Projective Planes

Deleting a non-incident line–point pair `(l₀, p₀)` (`p₀ ∉ l₀`) together with all points on `l₀`
and all lines through `p₀` from a projective plane `(P, L)` yields a symmetric partial linear
configuration called an *elliptic semiplane* (a Dembowski type-II semiplane with `q^2 - 1` points
and lines).

## Main definitions

- `Configuration.EllipticSemiplanePoint`,
  `Configuration.EllipticSemiplaneLine`: point and line subtypes of `(P, L)` avoiding `(l₀, p₀)`.
- `Configuration.instMembershipEllipticSemiplane`,
  `Configuration.instDecidableMemEllipticSemiplane`,
  `Configuration.instPartialLinearEllipticSemiplane`: restricted incidence, decidability,
  and inherited partial linearity.
- `Configuration.instIsSymmetricConfigEllipticSemiplane`: symmetric `q`-configuration
  structure when `(P, L)` is a finite projective plane of order `q`.
- `Configuration.ellipticSemiplaneGraph`,
  `Configuration.instDecidableRelEllipticSemiplaneGraphAdj`,
  `Configuration.locallyFiniteEllipticSemiplaneGraph`,
  `Configuration.ellipticSemiplaneGraphIsoInduce`: the Levi incidence graph of an
  elliptic semiplane and its canonical isomorphism onto the induced subgraph of `leviGraph P L`.

## Main results

- `Configuration.mem_ellipticSemiplane_iff`: characterization of restricted incidence.
- `Configuration.fintypeCard_ellipticSemiplanePoint`,
  `Configuration.fintypeCard_ellipticSemiplanePoint_eq_mul`,
  `Configuration.fintypeCard_ellipticSemiplaneLine`,
  `Configuration.fintypeCard_ellipticSemiplaneLine_eq_mul`,
  `Configuration.natCard_ellipticSemiplanePoint`,
  `Configuration.natCard_ellipticSemiplaneLine`,
  `Configuration.pointCount_ellipticSemiplaneLine`,
  `Configuration.lineCount_ellipticSemiplanePoint`: finite point/line cardinalities
  `q^2 - 1 = (q - 1)(q + 1)` and uniform point/line degree `q`.
- `Configuration.ellipticSemiplaneGraph_adj_inl_inr`,
  `Configuration.ellipticSemiplaneGraph_adj_inr_inl`,
  `Configuration.not_ellipticSemiplaneGraph_adj_inl_inl`,
  `Configuration.not_ellipticSemiplaneGraph_adj_inr_inr`,
  `Configuration.fintypeCard_ellipticSemiplaneGraph_verts`,
  `Configuration.fintypeCard_ellipticSemiplaneGraph_verts_eq_two_mul_sq_sub_two`,
  `Configuration.isRegularOfDegree_ellipticSemiplaneGraph`,
  `Configuration.egirth_ellipticSemiplaneGraph`,
  `Configuration.girth_ellipticSemiplaneGraph`: vertex count `2(q^2 - 1)`,
  `q`-regularity, and girth `6` of the Levi graph of an elliptic semiplane.
- `Configuration.fanoEllipticSemiplane_isSymmetric_and_girth`: concrete `(3_2)` Fano
  elliptic semiplane specialization (`C_6` Levi graph, `2`-regular on `6` vertices of girth `6`).

## References

- P. Dembowski, *Finite Geometries* (1968), Ergebnisse der Mathematik und ihrer Grenzgebiete 44,
  Springer-Verlag, Ch. 7.
- D. R. Hughes and F. C. Piper, *Projective Planes* (1973), Graduate Texts in Mathematics 6,
  Springer-Verlag.
- [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, Ch. 1, doi:10.1007/978-3-662-70107-2.
* Gabriela Araujo-Pardo, Lydia Mirabel Mendoza-Cadena, *A Note on Mixed Cages of Girth 5*,
  arXiv:2503.17152 (2025) (source licensed under CC BY 4.0).

## Tags

elliptic semiplane, projective plane, partial linear, symmetric configuration, Levi graph, girth
-/

public section

namespace Configuration

section Defs

/-- Points of an elliptic semiplane obtained by deleting a line `l₀` and a point `p₀`: points of
`P` lying off `l₀` and distinct from `p₀`. -/
abbrev EllipticSemiplanePoint (P : Type*) {L : Type*} [Membership P L] (l₀ : L) (p₀ : P) :
    Type _ :=
  {p : P // p ∉ l₀ ∧ p ≠ p₀}

/-- Lines of an elliptic semiplane obtained by deleting a line `l₀` and a point `p₀`: lines of
`L` not passing through `p₀` and distinct from `l₀`. -/
abbrev EllipticSemiplaneLine {P : Type*} (L : Type*) [Membership P L] (l₀ : L) (p₀ : P) :
    Type _ :=
  {l : L // p₀ ∉ l ∧ l ≠ l₀}

/-- Restricted point–line incidence on
`(EllipticSemiplanePoint P l₀ p₀, EllipticSemiplaneLine L l₀ p₀)`. -/
instance instMembershipEllipticSemiplane (P L : Type*) [Membership P L] (l₀ : L)
    (p₀ : P) :
    Membership (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀) :=
  ⟨fun l p ↦ (p : P) ∈ (l : L)⟩

/-- Incidence in an elliptic semiplane reduces to incidence in `(P, L)`. -/
@[simp, grind =] lemma mem_ellipticSemiplane_iff {P L : Type*} [Membership P L] {l₀ : L} {p₀ : P}
    {p : EllipticSemiplanePoint P l₀ p₀} {l : EllipticSemiplaneLine L l₀ p₀} :
    p ∈ l ↔ (p : P) ∈ (l : L) := Iff.rfl

/-- Decidable point–line incidence in an elliptic semiplane inherited from ambient incidence. -/
instance instDecidableMemEllipticSemiplane {P L : Type*} [Membership P L] {l₀ : L}
    {p₀ : P} (p : EllipticSemiplanePoint P l₀ p₀) (l : EllipticSemiplaneLine L l₀ p₀)
    [inst : Decidable ((p : P) ∈ (l : L))] : Decidable (p ∈ l) := inst

/-- Deleting `(l₀, p₀)` from any partial linear configuration preserves partial linearity. -/
instance instPartialLinearEllipticSemiplane (P L : Type*) [Membership P L] [PartialLinear P L]
    (l₀ : L) (p₀ : P) :
    PartialLinear (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀) where
  eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂ :=
    (PartialLinear.eq_or_eq (P := P) (L := L) h₁₁ h₂₁ h₁₂ h₂₂).imp Subtype.ext Subtype.ext

end Defs

section ParametersAndRegularity

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] {l₀ : L} {p₀ : P}

private lemma sq_sub_one_eq_mul {q : ℕ} (hq : 1 ≤ q) :
    q ^ 2 - 1 = (q - 1) * (q + 1) := by
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  zify [hq, hq2]
  ring

private def ellipticPointEquivResidualNe (hp₀ : p₀ ∉ l₀) :
    EllipticSemiplanePoint P l₀ p₀ ≃ {q : ResidualPoint P l₀ // q ≠ ⟨p₀, hp₀⟩} where
  toFun p := ⟨⟨p.val, p.property.1⟩, fun h ↦ p.property.2 (congrArg Subtype.val h)⟩
  invFun q := ⟨q.val.val, q.val.property, fun h ↦ q.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ellipticLineEquivResidualNotMem :
    EllipticSemiplaneLine L l₀ p₀ ≃ {m : ResidualLine L l₀ // p₀ ∉ m.val} where
  toFun l := ⟨⟨l.val, l.property.2⟩, l.property.1⟩
  invFun m := ⟨m.val.val, m.property, m.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def residualLineMemEquivLinesThrough (hp₀ : p₀ ∉ l₀) :
    {m : ResidualLine L l₀ // p₀ ∈ m.val} ≃ {l : L // p₀ ∈ l} where
  toFun m := ⟨m.val.val, m.property⟩
  invFun l := ⟨⟨l.val, fun e ↦ hp₀ (e ▸ l.property)⟩, l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In a finite projective plane of order `q`, deleting a non-incident pair `(l₀, p₀)` leaves
`q ^ 2 - 1` elliptic semiplane points (`Fintype.card`). -/
theorem fintypeCard_ellipticSemiplanePoint [Finite P] [Finite L]
    [Fintype (EllipticSemiplanePoint P l₀ p₀)] (hp₀ : p₀ ∉ l₀) :
    Fintype.card (EllipticSemiplanePoint P l₀ p₀) = ProjectivePlane.order P L ^ 2 - 1 := by
  classical
  cases nonempty_fintype P
  rw [Fintype.card_congr (ellipticPointEquivResidualNe hp₀),
    Fintype.card_subtype_compl (fun q : ResidualPoint P l₀ ↦ q = ⟨p₀, hp₀⟩),
    Fintype.card_subtype_eq,
    AffinePlane.fintypeCard_points_eq (ResidualPoint P l₀) (ResidualLine L l₀),
    affineOrder_residual_eq l₀]

/-- Factored point cardinality `(q - 1) * (q + 1)` of a finite elliptic semiplane. -/
theorem fintypeCard_ellipticSemiplanePoint_eq_mul [Finite P] [Finite L]
    [Fintype (EllipticSemiplanePoint P l₀ p₀)] (hp₀ : p₀ ∉ l₀) :
    Fintype.card (EllipticSemiplanePoint P l₀ p₀) =
      (ProjectivePlane.order P L - 1) * (ProjectivePlane.order P L + 1) :=
  (fintypeCard_ellipticSemiplanePoint hp₀).trans
    (sq_sub_one_eq_mul (ProjectivePlane.one_lt_order P L).le)

/-- In a finite projective plane of order `q`, deleting a non-incident pair `(l₀, p₀)` leaves
`q ^ 2 - 1` elliptic semiplane lines (`Fintype.card`). -/
theorem fintypeCard_ellipticSemiplaneLine [Finite P] [Finite L]
    [Fintype (EllipticSemiplaneLine L l₀ p₀)] (hp₀ : p₀ ∉ l₀) :
    Fintype.card (EllipticSemiplaneLine L l₀ p₀) = ProjectivePlane.order P L ^ 2 - 1 := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  rw [Fintype.card_congr ellipticLineEquivResidualNotMem,
    Fintype.card_subtype_compl (fun m : ResidualLine L l₀ ↦ p₀ ∈ m.val),
    Fintype.card_congr (residualLineMemEquivLinesThrough hp₀),
    AffinePlane.fintypeCard_lines_eq (ResidualPoint P l₀) (ResidualLine L l₀),
    affineOrder_residual_eq l₀,
    ← Nat.card_eq_fintype_card, ← lineCount, ProjectivePlane.lineCount_eq L p₀]
  set q := ProjectivePlane.order P L
  have hq : 1 ≤ q := (ProjectivePlane.one_lt_order P L).le
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hle : q + 1 ≤ q * (q + 1) := Nat.le_mul_of_pos_left _ (by omega)
  zify [hq2, hle]
  ring

/-- Factored line cardinality `(q - 1) * (q + 1)` of a finite elliptic semiplane. -/
theorem fintypeCard_ellipticSemiplaneLine_eq_mul [Finite P] [Finite L]
    [Fintype (EllipticSemiplaneLine L l₀ p₀)] (hp₀ : p₀ ∉ l₀) :
    Fintype.card (EllipticSemiplaneLine L l₀ p₀) =
      (ProjectivePlane.order P L - 1) * (ProjectivePlane.order P L + 1) :=
  (fintypeCard_ellipticSemiplaneLine hp₀).trans
    (sq_sub_one_eq_mul (ProjectivePlane.one_lt_order P L).le)

/-- `Nat.card` point count `q ^ 2 - 1` of a finite elliptic semiplane. -/
theorem natCard_ellipticSemiplanePoint [Finite P] [Finite L] (hp₀ : p₀ ∉ l₀) :
    Nat.card (EllipticSemiplanePoint P l₀ p₀) = ProjectivePlane.order P L ^ 2 - 1 := by
  cases nonempty_fintype P
  cases nonempty_fintype (EllipticSemiplanePoint P l₀ p₀)
  simpa only [Nat.card_eq_fintype_card] using fintypeCard_ellipticSemiplanePoint hp₀

/-- `Nat.card` line count `q ^ 2 - 1` of a finite elliptic semiplane. -/
theorem natCard_ellipticSemiplaneLine [Finite P] [Finite L] (hp₀ : p₀ ∉ l₀) :
    Nat.card (EllipticSemiplaneLine L l₀ p₀) = ProjectivePlane.order P L ^ 2 - 1 := by
  cases nonempty_fintype L
  cases nonempty_fintype (EllipticSemiplaneLine L l₀ p₀)
  simpa only [Nat.card_eq_fintype_card] using fintypeCard_ellipticSemiplaneLine hp₀

private def ellipticPointsOnEquivNe (l : EllipticSemiplaneLine L l₀ p₀) :
    {p : EllipticSemiplanePoint P l₀ p₀ // p ∈ l} ≃
      {x : {p : P // p ∈ l.val} //
        x ≠ ⟨HasPoints.mkPoint (P := P) l.property.2, (HasPoints.mkPoint_ax (P :=
            P) l.property.2).1⟩} where
  toFun p :=
    ⟨⟨p.val.val, p.property⟩, fun h ↦ p.val.property.1 <| by
      have hx : p.val.val = HasPoints.mkPoint (P := P) l.property.2 := congrArg Subtype.val h
      exact hx ▸ (HasPoints.mkPoint_ax (P := P) l.property.2).2⟩
  invFun x :=
    ⟨⟨x.val.val,
      fun hxl₀ ↦ x.property (Subtype.ext <| PartialLinear.eq_of_ne_line l.property.2 x.val.property
        (HasPoints.mkPoint_ax (P := P) l.property.2).1 hxl₀ (HasPoints.mkPoint_ax (P :=
            P) l.property.2).2),
      fun hxp₀ ↦ l.property.1 (by have hx := x.val.property; rwa [hxp₀] at hx)⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ellipticLinesThroughEquivNe (p : EllipticSemiplanePoint P l₀ p₀) :
    {l : EllipticSemiplaneLine L l₀ p₀ // p ∈ l} ≃
      {y : {l : L // p.val ∈ l} //
        y ≠ ⟨HasLines.mkLine (L := L) p.property.2.symm, (HasLines.mkLine_ax (L :=
            L) p.property.2.symm).2⟩} where
  toFun l :=
    ⟨⟨l.val.val, l.property⟩, fun h ↦ l.val.property.1 <| by
      have hy : l.val.val = HasLines.mkLine (L := L) p.property.2.symm := congrArg Subtype.val h
      exact hy ▸ (HasLines.mkLine_ax (L := L) p.property.2.symm).1⟩
  invFun y :=
    ⟨⟨y.val.val,
      fun hp₀y ↦ y.property
          (Subtype.ext <| PartialLinear.eq_of_ne_point p.property.2.symm hp₀y y.val.property
        (HasLines.mkLine_ax (L := L) p.property.2.symm).1 (HasLines.mkLine_ax (L :=
            L) p.property.2.symm).2),
      fun hyl₀ ↦ p.property.1 (by have hy := y.val.property; rwa [hyl₀] at hy)⟩, y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every line of a finite elliptic semiplane derived from a projective plane of order `q`
contains `q` points. -/
theorem pointCount_ellipticSemiplaneLine [Finite P] [Finite L]
    (l : EllipticSemiplaneLine L l₀ p₀) :
    pointCount (EllipticSemiplanePoint P l₀ p₀) l = ProjectivePlane.order P L := by
  classical
  cases nonempty_fintype P
  rw [pointCount, Nat.card_congr (ellipticPointsOnEquivNe l), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, ← pointCount,
    ProjectivePlane.pointCount_eq P l.val, Nat.add_sub_cancel]

/-- Every point of a finite elliptic semiplane derived from a projective plane of order `q`
lies on `q` lines. -/
theorem lineCount_ellipticSemiplanePoint [Finite P] [Finite L]
    (p : EllipticSemiplanePoint P l₀ p₀) :
    lineCount (EllipticSemiplaneLine L l₀ p₀) p = ProjectivePlane.order P L := by
  classical
  cases nonempty_fintype L
  rw [lineCount, Nat.card_congr (ellipticLinesThroughEquivNe p), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, ← lineCount,
    ProjectivePlane.lineCount_eq L p.val, Nat.add_sub_cancel]

/-- A finite elliptic semiplane derived from a projective plane of order `q` is a symmetric
`q`-configuration. -/
instance instIsSymmetricConfigEllipticSemiplane [Finite P] [Finite L] :
    IsSymmetricConfig (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀)
      (ProjectivePlane.order P L) where
  finite_linesThrough _ := Subtype.finite
  lineCount_eq := lineCount_ellipticSemiplanePoint
  finite_pointsOn _ := Subtype.finite
  pointCount_eq := pointCount_ellipticSemiplaneLine

end ParametersAndRegularity

section LeviGraph

variable (P L : Type*) [Membership P L] (l₀ : L) (p₀ : P)

/-- The Levi incidence graph of the elliptic semiplane obtained by deleting `(l₀, p₀)`. -/
@[expose] def ellipticSemiplaneGraph :
    SimpleGraph (EllipticSemiplanePoint P l₀ p₀ ⊕ EllipticSemiplaneLine L l₀ p₀) :=
  leviGraph (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀)

/-- Definitional unfolding of `Configuration.ellipticSemiplaneGraph`. -/
lemma ellipticSemiplaneGraph_def :
    ellipticSemiplaneGraph P L l₀ p₀ =
      leviGraph (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀) := rfl

/-- Decidable adjacency on `Configuration.ellipticSemiplaneGraph P L l₀ p₀` from decidable
point–line incidence in `(P, L)`. -/
instance instDecidableRelEllipticSemiplaneGraphAdj
    [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    DecidableRel (ellipticSemiplaneGraph P L l₀ p₀).Adj :=
  instDecidableRelLeviGraphAdj (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀)

/-- Construct `SimpleGraph.LocallyFinite` on
`Configuration.ellipticSemiplaneGraph P L l₀ p₀` from `Fintype` instances on incident
elliptic-semiplane point and line fibers. -/
@[expose, instance_reducible]
def locallyFiniteEllipticSemiplaneGraph
    [∀ p : EllipticSemiplanePoint P l₀ p₀, Fintype {l : EllipticSemiplaneLine L l₀ p₀ // p ∈ l}]
    [∀ l : EllipticSemiplaneLine L l₀ p₀, Fintype {p : EllipticSemiplanePoint P l₀ p₀ // p ∈ l}] :
    (ellipticSemiplaneGraph P L l₀ p₀).LocallyFinite :=
  locallyFiniteLeviGraph (EllipticSemiplanePoint P l₀ p₀) (EllipticSemiplaneLine L l₀ p₀)

variable {P L l₀ p₀}

/-- Point–line adjacency in `Configuration.ellipticSemiplaneGraph`. -/
@[simp, grind =] lemma ellipticSemiplaneGraph_adj_inl_inr
    {p : EllipticSemiplanePoint P l₀ p₀} {l : EllipticSemiplaneLine L l₀ p₀} :
    (ellipticSemiplaneGraph P L l₀ p₀).Adj (Sum.inl p) (Sum.inr l) ↔ (p : P) ∈ (l : L) := Iff.rfl

/-- Line–point adjacency in `Configuration.ellipticSemiplaneGraph`. -/
@[simp, grind =] lemma ellipticSemiplaneGraph_adj_inr_inl
    {l : EllipticSemiplaneLine L l₀ p₀} {p : EllipticSemiplanePoint P l₀ p₀} :
    (ellipticSemiplaneGraph P L l₀ p₀).Adj (Sum.inr l) (Sum.inl p) ↔ (p : P) ∈ (l : L) := Iff.rfl

/-- No two point vertices are adjacent in `Configuration.ellipticSemiplaneGraph`. -/
@[simp] lemma not_ellipticSemiplaneGraph_adj_inl_inl
    {p₁ p₂ : EllipticSemiplanePoint P l₀ p₀} :
    ¬ (ellipticSemiplaneGraph P L l₀ p₀).Adj (Sum.inl p₁) (Sum.inl p₂) := id

/-- No two line vertices are adjacent in `Configuration.ellipticSemiplaneGraph`. -/
@[simp] lemma not_ellipticSemiplaneGraph_adj_inr_inr
    {l₁ l₂ : EllipticSemiplaneLine L l₀ p₀} :
    ¬ (ellipticSemiplaneGraph P L l₀ p₀).Adj (Sum.inr l₁) (Sum.inr l₂) := id

/-- Vertex count `2 * (q - 1) * (q + 1)` of the Levi graph of a finite elliptic semiplane. -/
theorem fintypeCard_ellipticSemiplaneGraph_verts [ProjectivePlane P L] [Finite P] [Finite L]
    [Fintype (EllipticSemiplanePoint P l₀ p₀)] [Fintype (EllipticSemiplaneLine L l₀ p₀)]
    (hp₀ : p₀ ∉ l₀) :
    Fintype.card (EllipticSemiplanePoint P l₀ p₀ ⊕ EllipticSemiplaneLine L l₀ p₀) =
      2 * (ProjectivePlane.order P L - 1) * (ProjectivePlane.order P L + 1) := by
  rw [Fintype.card_sum, fintypeCard_ellipticSemiplanePoint_eq_mul hp₀,
    fintypeCard_ellipticSemiplaneLine_eq_mul hp₀]
  ring

/-- Unfactored vertex count `2 * q ^ 2 - 2` of the Levi graph of a finite elliptic semiplane. -/
theorem fintypeCard_ellipticSemiplaneGraph_verts_eq_two_mul_sq_sub_two [ProjectivePlane P L]
    [Finite P] [Finite L] [Fintype (EllipticSemiplanePoint P l₀ p₀)]
    [Fintype (EllipticSemiplaneLine L l₀ p₀)] (hp₀ : p₀ ∉ l₀) :
    Fintype.card (EllipticSemiplanePoint P l₀ p₀ ⊕ EllipticSemiplaneLine L l₀ p₀) =
      2 * ProjectivePlane.order P L ^ 2 - 2 := by
  rw [Fintype.card_sum, fintypeCard_ellipticSemiplanePoint hp₀,
    fintypeCard_ellipticSemiplaneLine hp₀]
  have hq2 : 1 ≤ ProjectivePlane.order P L ^ 2 :=
    one_le_pow₀ (ProjectivePlane.one_lt_order P L).le
  omega

variable (P L l₀ p₀) in
/-- The Levi incidence graph of a finite elliptic semiplane derived from a projective plane of
order `q` is `q`-regular. -/
theorem isRegularOfDegree_ellipticSemiplaneGraph [ProjectivePlane P L] [Finite P] [Finite L]
    [inst : (ellipticSemiplaneGraph P L l₀ p₀).LocallyFinite] :
    (ellipticSemiplaneGraph P L l₀ p₀).IsRegularOfDegree (ProjectivePlane.order P L) :=
  (@isRegularOfDegree_leviGraph_iff (EllipticSemiplanePoint P l₀ p₀)
    (EllipticSemiplaneLine L l₀ p₀) _ inst (ProjectivePlane.order P L)).mpr inferInstance

private lemma notMem_of_mem_ne_through [PartialLinear P L]
    {p₀ q : P} {m₁ m₂ : L} (hne_pt : q ≠ p₀) (hne_ln : m₁ ≠ m₂)
    (hp₀₁ : p₀ ∈ m₁) (hq₁ : q ∈ m₁) (hp₀₂ : p₀ ∈ m₂) : q ∉ m₂ :=
  fun hq₂ ↦ hne_ln (PartialLinear.eq_of_ne_point hne_pt hq₁ hp₀₁ hq₂ hp₀₂)

private lemma ne_line_of_mem_mem_off [PartialLinear P L]
    {x y : P} {l₀ m₁ m₂ : L} (hxy : x ≠ y) (hm₁ : m₁ ≠ l₀)
    (hx₁ : x ∈ m₁) (hy₂ : y ∈ m₂) (hxl₀ : x ∈ l₀) (hyl₀ : y ∈ l₀) : m₁ ≠ m₂ :=
  fun e ↦ hxy (PartialLinear.eq_of_ne_line hm₁ hx₁ (e ▸ hy₂) hxl₀ hyl₀)

private lemma inter_notMem_base [PartialLinear P L]
    {l₀ m n : L} {x y q : P} (hxy : x ≠ y) (hm : m ≠ l₀) (hn : n ≠ l₀)
    (hx : x ∈ l₀) (hy : y ∈ l₀) (hxn : x ∈ n) (hym : y ∈ m) (hqn : q ∈ n) (hqm : q ∈ m) :
    q ∉ l₀ := fun hql₀ ↦ by
  have hqy : q = y := PartialLinear.eq_of_ne_line hm hqm hym hql₀ hy
  exact hxy (PartialLinear.eq_of_ne_line hn hxn (hqy ▸ hqn) hx hy)

/-- The Levi incidence graph of any elliptic semiplane derived from a projective plane has
extended girth `6`. -/
@[simp, grind =] theorem egirth_ellipticSemiplaneGraph [ProjectivePlane P L] (hp₀ : p₀ ∉ l₀) :
    (ellipticSemiplaneGraph P L l₀ p₀).egirth = 6 := by
  refine le_antisymm ?_ (six_le_egirth_leviGraph_iff_partialLinear.mpr inferInstance)
  -- Step 1: Choose three distinct points `x₁, x₂, x₃ ∈ l₀` and pencil lines `mᵢ = p₀xᵢ`.
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hx₁, hx₂, hx₃⟩ :=
    ProjectivePlane.exists_three_points_mem (P := P) l₀
  have hp₀x₁ : p₀ ≠ x₁ := fun e ↦ hp₀ (e ▸ hx₁)
  have hp₀x₂ : p₀ ≠ x₂ := fun e ↦ hp₀ (e ▸ hx₂)
  have hp₀x₃ : p₀ ≠ x₃ := fun e ↦ hp₀ (e ▸ hx₃)
  set m₁ := HasLines.mkLine (L := L) hp₀x₁
  set m₂ := HasLines.mkLine (L := L) hp₀x₂
  set m₃ := HasLines.mkLine (L := L) hp₀x₃
  have hm₁ : p₀ ∈ m₁ ∧ x₁ ∈ m₁ := HasLines.mkLine_ax hp₀x₁
  have hm₂ : p₀ ∈ m₂ ∧ x₂ ∈ m₂ := HasLines.mkLine_ax hp₀x₂
  have hm₃ : p₀ ∈ m₃ ∧ x₃ ∈ m₃ := HasLines.mkLine_ax hp₀x₃
  have hm₁_l₀ : m₁ ≠ l₀ := fun e ↦ hp₀ (e ▸ hm₁.1)
  have hm₂_l₀ : m₂ ≠ l₀ := fun e ↦ hp₀ (e ▸ hm₂.1)
  have hm₃_l₀ : m₃ ≠ l₀ := fun e ↦ hp₀ (e ▸ hm₃.1)
  have hm₁₂ : m₁ ≠ m₂ := ne_line_of_mem_mem_off hx₁₂ hm₁_l₀ hm₁.2 hm₂.2 hx₁ hx₂
  have hm₁₃ : m₁ ≠ m₃ := ne_line_of_mem_mem_off hx₁₃ hm₁_l₀ hm₁.2 hm₃.2 hx₁ hx₃
  have hm₂₃ : m₂ ≠ m₃ := ne_line_of_mem_mem_off hx₂₃ hm₂_l₀ hm₂.2 hm₃.2 hx₂ hx₃
  -- Step 2: Pick a third point `q₁ ∈ m₁ \ {p₀, x₁}`; it avoids `l₀`, `m₂`, and `m₃`.
  obtain ⟨⟨q₁, hq₁_m₁⟩, hq₁_p₀_sub, hq₁_x₁_sub⟩ := ENat.exists_ne_ne_of_three_le
    (ProjectivePlane.three_le_enatCard_pointsOn m₁) ⟨p₀, hm₁.1⟩ ⟨x₁, hm₁.2⟩
  have hq₁_p₀ : q₁ ≠ p₀ := Subtype.coe_ne_coe.mpr hq₁_p₀_sub
  have hq₁_x₁ : q₁ ≠ x₁ := Subtype.coe_ne_coe.mpr hq₁_x₁_sub
  have hq₁_l₀ : q₁ ∉ l₀ := fun h ↦
    hq₁_x₁ (PartialLinear.eq_of_ne_line hm₁_l₀ hq₁_m₁ hm₁.2 h hx₁)
  have hq₁_m₂ : q₁ ∉ m₂ := notMem_of_mem_ne_through hq₁_p₀ hm₁₂ hm₁.1 hq₁_m₁ hm₂.1
  have hq₁_m₃ : q₁ ∉ m₃ := notMem_of_mem_ne_through hq₁_p₀ hm₁₃ hm₁.1 hq₁_m₁ hm₃.1
  -- Step 3: Build `n₁ = q₁x₂`, `q₂ = n₁ ∩ m₃`, `n₂ = q₂x₁`, `q₃ = n₂ ∩ m₂`, and `n₃ = q₃q₁`.
  have hq₁_x₂ : q₁ ≠ x₂ := fun e ↦ hq₁_l₀ (e ▸ hx₂)
  set n₁ := HasLines.mkLine (L := L) hq₁_x₂
  have hn₁ : q₁ ∈ n₁ ∧ x₂ ∈ n₁ := HasLines.mkLine_ax hq₁_x₂
  have hp₀_n₁ : p₀ ∉ n₁ := fun h ↦
    hq₁_m₂ ((PartialLinear.eq_of_ne_point hp₀x₂ h hn₁.2 hm₂.1 hm₂.2) ▸ hn₁.1)
  have hn₁_l₀ : n₁ ≠ l₀ := fun e ↦ hq₁_l₀ (e ▸ hn₁.1)
  have hn₁_m₃ : n₁ ≠ m₃ := ne_line_of_mem_mem_off hx₂₃ hn₁_l₀ hn₁.2 hm₃.2 hx₂ hx₃
  set q₂ := HasPoints.mkPoint (P := P) hn₁_m₃
  have hq₂ : q₂ ∈ n₁ ∧ q₂ ∈ m₃ := HasPoints.mkPoint_ax hn₁_m₃
  have hq₂_l₀ : q₂ ∉ l₀ :=
    inter_notMem_base hx₂₃ hm₃_l₀ hn₁_l₀ hx₂ hx₃ hn₁.2 hm₃.2 hq₂.1 hq₂.2
  have hq₂_p₀ : q₂ ≠ p₀ := fun e ↦ hp₀_n₁ (e ▸ hq₂.1)
  have hq₂_q₁ : q₂ ≠ q₁ := fun e ↦ hq₁_m₃ (e ▸ hq₂.2)
  have hq₂_m₁ : q₂ ∉ m₁ := notMem_of_mem_ne_through hq₂_p₀ hm₁₃.symm hm₃.1 hq₂.2 hm₁.1
  have hq₂_x₁ : q₂ ≠ x₁ := fun e ↦ hq₂_l₀ (e ▸ hx₁)
  set n₂ := HasLines.mkLine (L := L) hq₂_x₁
  have hn₂ : q₂ ∈ n₂ ∧ x₁ ∈ n₂ := HasLines.mkLine_ax hq₂_x₁
  have hp₀_n₂ : p₀ ∉ n₂ := fun h ↦
    hq₂_m₁ ((PartialLinear.eq_of_ne_point hp₀x₁ h hn₂.2 hm₁.1 hm₁.2) ▸ hn₂.1)
  have hn₂_l₀ : n₂ ≠ l₀ := fun e ↦ hq₂_l₀ (e ▸ hn₂.1)
  have hn₂_m₂ : n₂ ≠ m₂ := ne_line_of_mem_mem_off hx₁₂ hn₂_l₀ hn₂.2 hm₂.2 hx₁ hx₂
  have hn₂_n₁ : n₂ ≠ n₁ := ne_line_of_mem_mem_off hx₁₂ hn₂_l₀ hn₂.2 hn₁.2 hx₁ hx₂
  set q₃ := HasPoints.mkPoint (P := P) hn₂_m₂
  have hq₃ : q₃ ∈ n₂ ∧ q₃ ∈ m₂ := HasPoints.mkPoint_ax hn₂_m₂
  have hq₃_l₀ : q₃ ∉ l₀ :=
    inter_notMem_base hx₁₂ hm₂_l₀ hn₂_l₀ hx₁ hx₂ hn₂.2 hm₂.2 hq₃.1 hq₃.2
  have hq₃_p₀ : q₃ ≠ p₀ := fun e ↦ hp₀_n₂ (e ▸ hq₃.1)
  have hq₃_q₁ : q₃ ≠ q₁ := fun e ↦ hq₁_m₂ (e ▸ hq₃.2)
  have hq₃_q₂ : q₃ ≠ q₂ := fun e ↦
    notMem_of_mem_ne_through hq₂_p₀ hm₂₃.symm hm₃.1 hq₂.2 hm₂.1 (e ▸ hq₃.2)
  set n₃ := HasLines.mkLine (L := L) hq₃_q₁
  have hn₃ : q₃ ∈ n₃ ∧ q₁ ∈ n₃ := HasLines.mkLine_ax hq₃_q₁
  have hp₀_n₃ : p₀ ∉ n₃ := fun h ↦ by
    have hn₃_m₁ : n₃ = m₁ := PartialLinear.eq_of_ne_point hq₁_p₀.symm h hn₃.2 hm₁.1 hq₁_m₁
    exact hm₁₂ (PartialLinear.eq_of_ne_point hq₃_p₀.symm hm₁.1 (hn₃_m₁ ▸ hn₃.1) hm₂.1 hq₃.2)
  have hn₃_l₀ : n₃ ≠ l₀ := fun e ↦ hq₁_l₀ (e ▸ hn₃.2)
  have hn₃_n₁ : n₃ ≠ n₁ := fun e ↦
    hn₂_n₁ (PartialLinear.eq_of_ne_point hq₃_q₂ hq₃.1 hn₂.1 (e ▸ hn₃.1) hq₂.1)
  have hn₃_n₂ : n₃ ≠ n₂ := fun e ↦
    hn₂_n₁.symm (PartialLinear.eq_of_ne_point hq₂_q₁.symm hn₁.1 hq₂.1 (e ▸ hn₃.2) hn₂.1)
  -- Step 4: Package `Q₁, Q₂, Q₃` and `N₁, N₂, N₃` and exhibit the alternating `6`-cycle.
  let Q₁ : EllipticSemiplanePoint P l₀ p₀ := ⟨q₁, hq₁_l₀, hq₁_p₀⟩
  let Q₂ : EllipticSemiplanePoint P l₀ p₀ := ⟨q₂, hq₂_l₀, hq₂_p₀⟩
  let Q₃ : EllipticSemiplanePoint P l₀ p₀ := ⟨q₃, hq₃_l₀, hq₃_p₀⟩
  let N₁ : EllipticSemiplaneLine L l₀ p₀ := ⟨n₁, hp₀_n₁, hn₁_l₀⟩
  let N₂ : EllipticSemiplaneLine L l₀ p₀ := ⟨n₂, hp₀_n₂, hn₂_l₀⟩
  let N₃ : EllipticSemiplaneLine L l₀ p₀ := ⟨n₃, hp₀_n₃, hn₃_l₀⟩
  have hQ₁₂ : Q₁ ≠ Q₂ := Subtype.coe_ne_coe.mp hq₂_q₁.symm
  have hQ₁₃ : Q₁ ≠ Q₃ := Subtype.coe_ne_coe.mp hq₃_q₁.symm
  have hQ₂₃ : Q₂ ≠ Q₃ := Subtype.coe_ne_coe.mp hq₃_q₂.symm
  have hN₁₂ : N₁ ≠ N₂ := Subtype.coe_ne_coe.mp hn₂_n₁.symm
  have hN₁₃ : N₁ ≠ N₃ := Subtype.coe_ne_coe.mp hn₃_n₁.symm
  have hN₂₃ : N₂ ≠ N₃ := Subtype.coe_ne_coe.mp hn₃_n₂.symm
  let c : (ellipticSemiplaneGraph P L l₀ p₀).Walk (Sum.inl Q₁) (Sum.inl Q₁) :=
    .cons ((ellipticSemiplaneGraph_adj_inl_inr (p := Q₁) (l := N₁)).mpr hn₁.1)
      (.cons ((ellipticSemiplaneGraph_adj_inr_inl (l := N₁) (p := Q₂)).mpr hq₂.1)
        (.cons ((ellipticSemiplaneGraph_adj_inl_inr (p := Q₂) (l := N₂)).mpr hn₂.1)
          (.cons ((ellipticSemiplaneGraph_adj_inr_inl (l := N₂) (p := Q₃)).mpr hq₃.1)
            (.cons ((ellipticSemiplaneGraph_adj_inl_inr (p := Q₃) (l := N₃)).mpr hn₃.1)
              (.cons ((ellipticSemiplaneGraph_adj_inr_inl (l := N₃) (p := Q₁)).mpr hn₃.2)
                .nil)))))
  have hc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [c, SimpleGraph.Walk.isPath_def, hQ₁₂.symm, hQ₁₃.symm, hQ₂₃, hN₁₂, hN₁₃, hN₂₃],
      by simp [c]⟩
  exact hc.egirth_le_length

/-- The Levi incidence graph of any elliptic semiplane derived from a projective plane has
`ℕ`-valued girth `6`. -/
@[simp, grind =] theorem girth_ellipticSemiplaneGraph [ProjectivePlane P L] (hp₀ : p₀ ∉ l₀) :
    (ellipticSemiplaneGraph P L l₀ p₀).girth = 6 := by
  rw [SimpleGraph.girth, egirth_ellipticSemiplaneGraph hp₀]; rfl

variable (P L l₀ p₀) in
/-- Canonical graph isomorphism identifying
`Configuration.ellipticSemiplaneGraph P L l₀ p₀` with the induced subgraph of
`Configuration.leviGraph P L` on vertices avoiding `l₀` and `p₀`. -/
@[expose] def ellipticSemiplaneGraphIsoInduce :
    ellipticSemiplaneGraph P L l₀ p₀ ≃g
      (leviGraph P L).induce
        {v : P ⊕ L | match v with
          | .inl p => p ∉ l₀ ∧ p ≠ p₀
          | .inr l => p₀ ∉ l ∧ l ≠ l₀} where
  toEquiv :=
    { toFun := fun
        | Sum.inl p => ⟨Sum.inl p.val, p.property⟩
        | Sum.inr l => ⟨Sum.inr l.val, l.property⟩
      invFun := fun
        | ⟨Sum.inl p, hp⟩ => Sum.inl ⟨p, hp⟩
        | ⟨Sum.inr l, hl⟩ => Sum.inr ⟨l, hl⟩
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr _ => rfl
      right_inv := fun
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr _, _⟩ => rfl }
  map_rel_iff' {u v} := by cases u <;> cases v <;> rfl

variable (P L l₀ p₀) in
/-- Definitional unfolding of the underlying equivalence of
`Configuration.ellipticSemiplaneGraphIsoInduce`. -/
lemma ellipticSemiplaneGraphIsoInduce_def :
    (ellipticSemiplaneGraphIsoInduce P L l₀ p₀).toEquiv =
      { toFun := fun
          | Sum.inl p => ⟨Sum.inl p.val, p.property⟩
          | Sum.inr l => ⟨Sum.inr l.val, l.property⟩
        invFun := fun
          | ⟨Sum.inl p, hp⟩ => Sum.inl ⟨p, hp⟩
          | ⟨Sum.inr l, hl⟩ => Sum.inr ⟨l, hl⟩
        left_inv := fun
          | Sum.inl _ => rfl
          | Sum.inr _ => rfl
        right_inv := fun
          | ⟨Sum.inl _, _⟩ => rfl
          | ⟨Sum.inr _, _⟩ => rfl } := rfl

/-- Action of `Configuration.ellipticSemiplaneGraphIsoInduce` on a point vertex
`Sum.inl p`. -/
@[simp, grind =] lemma ellipticSemiplaneGraphIsoInduce_apply_inl
    (p : EllipticSemiplanePoint P l₀ p₀) :
    ellipticSemiplaneGraphIsoInduce P L l₀ p₀ (Sum.inl p) = ⟨Sum.inl p.val, p.property⟩ := rfl

/-- Action of `Configuration.ellipticSemiplaneGraphIsoInduce` on a line vertex
`Sum.inr l`. -/
@[simp, grind =] lemma ellipticSemiplaneGraphIsoInduce_apply_inr
    (l : EllipticSemiplaneLine L l₀ p₀) :
    ellipticSemiplaneGraphIsoInduce P L l₀ p₀ (Sum.inr l) = ⟨Sum.inr l.val, l.property⟩ := rfl

/-- Action of `(Configuration.ellipticSemiplaneGraphIsoInduce P L l₀ p₀).symm` on an
induced point vertex. -/
@[simp, grind =] lemma ellipticSemiplaneGraphIsoInduce_symm_apply_inl {p : P}
    (hp : p ∉ l₀ ∧ p ≠ p₀) :
    (ellipticSemiplaneGraphIsoInduce P L l₀ p₀).symm ⟨Sum.inl p, hp⟩ = Sum.inl ⟨p, hp⟩ := rfl

/-- Action of `(Configuration.ellipticSemiplaneGraphIsoInduce P L l₀ p₀).symm` on an
induced line vertex. -/
@[simp, grind =] lemma ellipticSemiplaneGraphIsoInduce_symm_apply_inr {l : L}
    (hl : p₀ ∉ l ∧ l ≠ l₀) :
    (ellipticSemiplaneGraphIsoInduce P L l₀ p₀).symm ⟨Sum.inr l, hl⟩ = Sum.inr ⟨l, hl⟩ := rfl

/-- **Fano elliptic semiplane (`C_6`) specialization.** Deleting the non-incident line
`(⟨2⟩ : FanoCyclicLine)` and point `(0 : ZMod 7)` from the Fano plane yields a `(3_2)` symmetric
configuration whose Levi graph is `2`-regular on `6` vertices with girth `6`. -/
theorem fanoEllipticSemiplane_isSymmetric_and_girth :
    IsSymmetricConfig
        (EllipticSemiplanePoint (ZMod 7) (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7))
        (EllipticSemiplaneLine FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) 2 ∧
      Fintype.card (EllipticSemiplanePoint (ZMod 7) (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) = 3 ∧
      Fintype.card (EllipticSemiplaneLine FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) = 3 ∧
      Fintype.card
          (EllipticSemiplanePoint (ZMod 7) (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7) ⊕
            EllipticSemiplaneLine FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) = 6 ∧
      (ellipticSemiplaneGraph (ZMod 7) FanoCyclicLine (⟨2⟩ : FanoCyclicLine)
        (0 : ZMod 7)).IsRegularOfDegree 2 ∧
      (ellipticSemiplaneGraph (ZMod 7) FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)).egirth =
        6 ∧
      (ellipticSemiplaneGraph (ZMod 7) FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)).girth =
        6 := by
  have hp₀ : (0 : ZMod 7) ∉ (⟨2⟩ : FanoCyclicLine) := by
    rw [CyclicLine.mem_iff, fanoDiffSet_def]; decide
  have hsym : IsSymmetricConfig
      (EllipticSemiplanePoint (ZMod 7) (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7))
      (EllipticSemiplaneLine FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) 2 := by
    simpa only [order_fanoCyclic] using
      (instIsSymmetricConfigEllipticSemiplane (P := ZMod 7) (L := FanoCyclicLine)
        (l₀ := (⟨2⟩ : FanoCyclicLine)) (p₀ := (0 : ZMod 7)))
  have hcP : Fintype.card
      (EllipticSemiplanePoint (ZMod 7) (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) = 3 := by
    rw [fintypeCard_ellipticSemiplanePoint hp₀, order_fanoCyclic]; decide
  have hcL : Fintype.card
      (EllipticSemiplaneLine FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) = 3 := by
    rw [fintypeCard_ellipticSemiplaneLine hp₀, order_fanoCyclic]; decide
  have hcV : Fintype.card
      (EllipticSemiplanePoint (ZMod 7) (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7) ⊕
        EllipticSemiplaneLine FanoCyclicLine (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)) = 6 := by
    rw [Fintype.card_sum, hcP, hcL]
  have hreg : (ellipticSemiplaneGraph (ZMod 7) FanoCyclicLine (⟨2⟩ : FanoCyclicLine)
      (0 : ZMod 7)).IsRegularOfDegree 2 := by
    simpa only [order_fanoCyclic] using
      isRegularOfDegree_ellipticSemiplaneGraph (ZMod 7) FanoCyclicLine
        (⟨2⟩ : FanoCyclicLine) (0 : ZMod 7)
  exact ⟨hsym, hcP, hcL, hcV, hreg, egirth_ellipticSemiplaneGraph hp₀,
    girth_ellipticSemiplaneGraph hp₀⟩

end LeviGraph

end Configuration

end
