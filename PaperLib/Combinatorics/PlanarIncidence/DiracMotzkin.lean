module

public import PaperLib.Combinatorics.PlanarIncidence.SpannedLines
public import PaperLib.Combinatorics.PointPlaneIncidence.AffineChart

/-!
# Projective-to-Euclidean Realization, Beck's Weak Dirac Theorem, and the Dirac Conjectures

This module develops projective point–line incidence infrastructure, proves the
projective-to-Euclidean realization lemma for finite arrangements in the real projective plane,
establishes Beck's Weak Dirac theorem under standard Lean axioms from the Szemerédi–Trotter
point–line incidence bound, and formulates the open Strong Dirac and Klee–Wagon conjectures
together with their small-cardinality base cases, two-dimensional real affine invariance, linear
lower-bound implications, and collinear sharpness witnesses.

## Main declarations

- **Projective lines and spanned-line degrees** (`namespace Projectivization`):
  `Projectivization.Subspace.IsProjLine`,
  `Projectivization.Subspace.isProjLine_iff_finrank_submodule_eq_two`,
  `Projectivization.Subspace.IsProjLine.eq_of_mem`,
  `Projectivization.Subspace.IsProjLine.eq_span_pair`, `Projectivization.spannedProjLines`,
  `Projectivization.mem_spannedProjLines_iff_ncard`, `Projectivization.projIncidentSpannedLines`,
  `Projectivization.projIncidentLineCount`, `Projectivization.projMaxIncidentLines`.
- **Euclidean plane chart embedding and projective-to-Euclidean realization**:
  `Projectivization.euclideanPlaneChartEmbedding`,
  `Projectivization.isCollinear_image_euclideanPlaneChartEmbedding_iff`,
  `Projectivization.euclideanPlaneChartEmbedding_mem_span_pair_iff`,
  `Projectivization.exists_euclideanPlane_realization`.
- **Beck's Weak Dirac theorem** (`namespace AffineSubspace`):
  `AffineSubspace.exists_two_pow_neg_34_mul_card_le_incidentLineCount`,
  `AffineSubspace.exists_const_mul_card_le_incidentLineCount`,
  `AffineSubspace.exists_two_pow_neg_34_mul_card_le_incidentLineCount_of_finrank_two`.
- **Strong Dirac and Klee–Wagon open conjectures, base cases, invariance, and sharpness**:
  `AffineSubspace.StrongDiracConjecture`, `AffineSubspace.KleeWagonConjecture`,
  `AffineSubspace.exists_isOrdinaryPoint_of_card_le_four`,
  `AffineSubspace.ceil_card_div_three_le_maxIncidentLines_of_card_le_six`,
  `AffineSubspace.strongDiracConjecture_of_finrank_two_iff`,
  `AffineSubspace.kleeWagonConjecture_of_finrank_two_iff`,
  `AffineSubspace.inv_four_mul_ceil_add_one_mul_card_le_incidentLineCount`,
  `AffineSubspace.exists_const_mul_card_le_of_strongDiracConjecture`,
  `AffineSubspace.one_third_mul_card_le_of_kleeWagonConjecture`,
  `AffineSubspace.exists_collinear_card_eq_maxIncidentLines_eq_one`,
  `AffineSubspace.exists_collinear_lt_const_mul_card`,
  `AffineSubspace.exists_collinear_maxIncidentLines_lt_ceil_div_three`,
  `AffineSubspace.exists_collinear_maxIncidentLines_lt_ceil_div_two`.

## References

* Jan Florek, *On Dirac and Motzkin problem in discrete geometry*, arXiv:2501.18406 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Projective Lines and Spanned Projective Lines -/

namespace Subspace

section ProjLines

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A projective subspace `L : Projectivization.Subspace K V` is a *projective line* if it is the
projective span of two distinct points `x ≠ y` in `ℙ K V`. -/
def IsProjLine (L : Projectivization.Subspace K V) : Prop :=
  ∃ x y : ℙ K V, x ≠ y ∧ L = Projectivization.Subspace.span ({x, y} : Set (ℙ K V))

theorem isProjLine_def (L : Projectivization.Subspace K V) :
    L.IsProjLine =
      (∃ x y : ℙ K V, x ≠ y ∧ L = Projectivization.Subspace.span ({x, y} : Set (ℙ K V))) := rfl

@[simp, grind =]
theorem isProjLine_iff {L : Projectivization.Subspace K V} :
    L.IsProjLine ↔
      ∃ x y : ℙ K V, x ≠ y ∧ L = Projectivization.Subspace.span ({x, y} : Set (ℙ K V)) := Iff.rfl

/-- The projective span of two distinct points `x ≠ y` in `ℙ K V` is a projective line. -/
theorem isProjLine_span_pair {x y : ℙ K V} (hxy : x ≠ y) :
    (Projectivization.Subspace.span ({x, y} : Set (ℙ K V))).IsProjLine := ⟨x, y, hxy, rfl⟩

private lemma span_pair_eq_projectivization (x y : ℙ K V) :
    Projectivization.Subspace.span ({x, y} : Set (ℙ K V)) =
      (Submodule.span K ({x.rep, y.rep} : Set V)).projectivization := by
  refine span_eq_of_le ?_ ?_
  · rintro z (hz | hz) <;> rw [hz, SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro z hz; induction z using Projectivization.ind with | h w hw =>
    rw [Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair] at hz
    obtain ⟨a, b, hw_eq⟩ := hz
    by_cases ha : a = 0
    · have hmk : Projectivization.mk K w hw = y := by
        conv_rhs => rw [← Projectivization.mk_rep y]
        exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨b, by simpa [ha] using hw_eq⟩
      rw [hmk]; exact subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · by_cases hb : b = 0
      · have hmk : Projectivization.mk K w hw = x := by
          conv_rhs => rw [← Projectivization.mk_rep x]
          exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a, by simpa [hb] using hw_eq⟩
        rw [hmk]; exact subset_span _ (Set.mem_insert _ _)
      · have hax : a • x.rep ≠ 0 := smul_ne_zero ha x.rep_ne_zero
        have hby : b • y.rep ≠ 0 := smul_ne_zero hb y.rep_ne_zero
        have hsum : a • x.rep + b • y.rep ≠ 0 := hw_eq.symm ▸ hw
        have hx_mem : Projectivization.mk K (a • x.rep) hax ∈ span ({x, y} : Set (ℙ K V)) := by
          have hmk : Projectivization.mk K (a • x.rep) hax = x := by
            conv_rhs => rw [← Projectivization.mk_rep x]
            exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a, rfl⟩
          rw [hmk]; exact subset_span _ (Set.mem_insert _ _)
        have hy_mem : Projectivization.mk K (b • y.rep) hby ∈ span ({x, y} : Set (ℙ K V)) := by
          have hmk : Projectivization.mk K (b • y.rep) hby = y := by
            conv_rhs => rw [← Projectivization.mk_rep y]
            exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨b, rfl⟩
          rw [hmk]; exact subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hmem := (span ({x, y} : Set (ℙ K V))).mem_add _ _ hax hby hsum hx_mem hy_mem
        have hmk_eq : Projectivization.mk K (a • x.rep + b • y.rep) hsum =
            Projectivization.mk K w hw :=
          (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [hw_eq]⟩
        rwa [hmk_eq] at hmem

private lemma submodule_span_pair (x y : ℙ K V) :
    (Projectivization.Subspace.span ({x, y} : Set (ℙ K V))).submodule =
      Submodule.span K ({x.rep, y.rep} : Set V) := by
  rw [span_pair_eq_projectivization, Subspace.submodule.apply_symm_apply]

/-- Every projective line corresponds to a two-dimensional submodule of `V`. -/
theorem IsProjLine.finrank_submodule_eq_two {L : Projectivization.Subspace K V}
    (hL : L.IsProjLine) : Module.finrank K L.submodule = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := hL
  rw [submodule_span_pair, ← Matrix.range_cons_cons_empty x.rep y.rep ![],
    finrank_span_eq_card (linearIndependent_pair_iff_ne.mpr hxy)]; simp

/-- Two projective lines sharing two distinct points coincide. -/
theorem IsProjLine.eq_of_mem {L₁ L₂ : Projectivization.Subspace K V}
    (h₁ : L₁.IsProjLine) (h₂ : L₂.IsProjLine) {x y : ℙ K V} (hxy : x ≠ y)
    (hx₁ : x ∈ L₁) (hy₁ : y ∈ L₁) (hx₂ : x ∈ L₂) (hy₂ : y ∈ L₂) : L₁ = L₂ :=
  Subspace.submodule.injective <| Projectivization.line_unique hxy L₁.submodule L₂.submodule
    h₁.finrank_submodule_eq_two h₂.finrank_submodule_eq_two
    (by rwa [Subspace.submodule.symm_apply_apply]) (by rwa [Subspace.submodule.symm_apply_apply])
    (by rwa [Subspace.submodule.symm_apply_apply]) (by rwa [Subspace.submodule.symm_apply_apply])

/-- A projective line containing two distinct points `x ≠ y` equals `Subspace.span {x, y}`. -/
theorem IsProjLine.eq_span_pair {L : Projectivization.Subspace K V}
    (hL : L.IsProjLine) {x y : ℙ K V} (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    L = Projectivization.Subspace.span ({x, y} : Set (ℙ K V)) :=
  hL.eq_of_mem (isProjLine_span_pair hxy) hxy hx hy
    (subset_span _ (Set.mem_insert _ _))
    (subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- A projective subspace `L` is a projective line if and only if
`Module.finrank K L.submodule = 2`. -/
theorem isProjLine_iff_finrank_submodule_eq_two {L : Projectivization.Subspace K V} :
    L.IsProjLine ↔ Module.finrank K L.submodule = 2 := by
  refine ⟨IsProjLine.finrank_submodule_eq_two, fun hfin ↦ ?_⟩
  have : Module.Finite K L.submodule := Module.finite_of_finrank_eq_succ hfin
  let b : Module.Basis (Fin 2) K L.submodule := Module.finBasisOfFinrankEq K L.submodule hfin
  have hu : (b 0 : V) ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hv : (b 1 : V) ≠ 0 := fun h ↦ b.ne_zero 1 (Subtype.ext h)
  let x : ℙ K V := Projectivization.mk K (b 0 : V) hu
  let y : ℙ K V := Projectivization.mk K (b 1 : V) hv
  have hxy : x ≠ y := fun hEq ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hu hv).mp hEq
    have h0 := DFunLike.congr_fun (congrArg b.repr (Subtype.ext ha : a • b 1 = b 0)) 0
    simp at h0
  have hspan : (span ({x, y} : Set (ℙ K V))).IsProjLine := isProjLine_span_pair hxy
  have hEq : L.submodule = (span ({x, y} : Set (ℙ K V))).submodule :=
    Projectivization.line_unique hxy L.submodule (span ({x, y} : Set (ℙ K V))).submodule
      hfin hspan.finrank_submodule_eq_two
      (by rw [Subspace.submodule.symm_apply_apply]
          exact (mem_submodule_iff L hu).mp (b 0).property)
      (by rw [Subspace.submodule.symm_apply_apply]
          exact (mem_submodule_iff L hv).mp (b 1).property)
      (by rw [Subspace.submodule.symm_apply_apply]; exact subset_span _ (Set.mem_insert _ _))
      (by rw [Subspace.submodule.symm_apply_apply]
          exact subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact ⟨x, y, hxy, Subspace.submodule.injective hEq⟩

/-- Every projective line is a projectively collinear set of points. -/
theorem IsProjLine.isCollinear {L : Projectivization.Subspace K V} (hL : L.IsProjLine) :
    Projectivization.IsCollinear (L : Set (ℙ K V)) :=
  ⟨L, Module.finite_of_finrank_eq_succ hL.finrank_submodule_eq_two,
    hL.finrank_submodule_eq_two.le, Set.Subset.rfl⟩

end ProjLines

end Subspace

section SpannedProjLines

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma ncard_coe_inter_projSubspace (S : Finset (ℙ K V))
    (L : Projectivization.Subspace K V) [DecidablePred (· ∈ L)] :
    Set.ncard ((S : Set (ℙ K V)) ∩ L) = (S.filter (· ∈ L)).card := by
  have hcoe : ((S.filter (· ∈ L) : Finset (ℙ K V)) : Set (ℙ K V)) = (S : Set (ℙ K V)) ∩ L := by
    ext p; simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- The finite set $\mathcal{L}_{\mathrm{proj}}(S)$ of projective lines spanned by pairs of
distinct points in `S : Finset (ℙ K V)`. -/
noncomputable def spannedProjLines (S : Finset (ℙ K V)) :
    Finset (Projectivization.Subspace K V) := by
  classical exact S.offDiag.image fun xy ↦
    Projectivization.Subspace.span ({xy.1, xy.2} : Set (ℙ K V))

theorem spannedProjLines_def [DecidableEq (Projectivization.Subspace K V)] (S : Finset (ℙ K V)) :
    spannedProjLines S = S.offDiag.image fun xy ↦
      Projectivization.Subspace.span ({xy.1, xy.2} : Set (ℙ K V)) := by
  unfold spannedProjLines; ext L; simp

@[simp, grind =]
theorem mem_spannedProjLines_iff {L : Projectivization.Subspace K V} {S : Finset (ℙ K V)} :
    L ∈ spannedProjLines S ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ L = Projectivization.Subspace.span ({x, y} : Set (ℙ K V)) := by
  classical rw [spannedProjLines_def]; simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy, hxy⟩, h⟩ ↦ ⟨x, hx, y, hy, hxy, h.symm⟩,
    fun ⟨x, hx, y, hy, hxy, h⟩ ↦ ⟨x, y, ⟨hx, hy, hxy⟩, h.symm⟩⟩

@[simp, grind =]
theorem spannedProjLines_empty : spannedProjLines (∅ : Finset (ℙ K V)) = ∅ := by ext L; simp

@[simp, grind =]
theorem spannedProjLines_singleton (x : ℙ K V) : spannedProjLines ({x} : Finset (ℙ K V)) = ∅ := by
  ext L; simp

/-- Every element of `spannedProjLines S` is a projective line. -/
theorem isProjLine_of_mem_spannedProjLines {L : Projectivization.Subspace K V}
    {S : Finset (ℙ K V)} (h : L ∈ spannedProjLines S) : L.IsProjLine := by
  obtain ⟨x, _, y, _, hxy, rfl⟩ := mem_spannedProjLines_iff.mp h
  exact Subspace.isProjLine_span_pair hxy

/-- For any two distinct points `x, y ∈ S`, `Subspace.span {x, y}` belongs to
`spannedProjLines S`. -/
theorem span_pair_mem_spannedProjLines {S : Finset (ℙ K V)} {x y : ℙ K V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    Projectivization.Subspace.span ({x, y} : Set (ℙ K V)) ∈ spannedProjLines S :=
  mem_spannedProjLines_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩

/-- Set-cardinality characterization of `spannedProjLines S`: `L ∈ spannedProjLines S` if and only
if `L` is a projective line containing at least `2` points of `S`. -/
theorem mem_spannedProjLines_iff_ncard {L : Projectivization.Subspace K V} {S : Finset (ℙ K V)} :
    L ∈ spannedProjLines S ↔ L.IsProjLine ∧ 2 ≤ Set.ncard ((S : Set (ℙ K V)) ∩ L) := by
  classical
  rw [ncard_coe_inter_projSubspace]; constructor
  · intro h; obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_spannedProjLines_iff.mp h
    refine ⟨Subspace.isProjLine_span_pair hxy, ?_⟩
    have hsub : ({x, y} : Finset (ℙ K V)) ⊆
        S.filter (· ∈ Projectivization.Subspace.span ({x, y} : Set (ℙ K V))) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, Subspace.subset_span _ (Set.mem_insert _ _)⟩
      · exact Finset.mem_filter.mpr
          ⟨hy, Subspace.subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    exact (Finset.card_pair hxy).symm.le.trans (Finset.card_le_card hsub)
  · rintro ⟨hL, hcard⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter (· ∈ L)).card)
    rw [Finset.mem_filter] at hx hy; rw [hL.eq_span_pair hxy hx.2 hy.2]
    exact span_pair_mem_spannedProjLines hx.1 hy.1 hxy

/-- The finite set of projective lines in `spannedProjLines S` passing through `p`. -/
noncomputable def projIncidentSpannedLines (S : Finset (ℙ K V)) (p : ℙ K V) :
    Finset (Projectivization.Subspace K V) := by
  classical exact (spannedProjLines S).filter (p ∈ ·)

theorem projIncidentSpannedLines_def (S : Finset (ℙ K V)) (p : ℙ K V)
    [DecidablePred fun L : Projectivization.Subspace K V ↦ p ∈ L] :
    projIncidentSpannedLines S p = (spannedProjLines S).filter (p ∈ ·) := by
  unfold projIncidentSpannedLines; ext L; simp

@[simp, grind =]
theorem mem_projIncidentSpannedLines_iff {L : Projectivization.Subspace K V}
    {S : Finset (ℙ K V)} {p : ℙ K V} :
    L ∈ projIncidentSpannedLines S p ↔ L ∈ spannedProjLines S ∧ p ∈ L := by
  classical rw [projIncidentSpannedLines_def, Finset.mem_filter]

/-- For `p ∈ S`, the projective spanned lines of `S` through `p` are the joining lines
`Subspace.span {p, q}` for `q ∈ S.erase p`. -/
theorem projIncidentSpannedLines_eq_image_erase [DecidableEq (ℙ K V)]
    [DecidableEq (Projectivization.Subspace K V)] {S : Finset (ℙ K V)} {p : ℙ K V} (hp : p ∈ S) :
    projIncidentSpannedLines S p =
      (S.erase p).image (fun q ↦ Projectivization.Subspace.span ({p, q} : Set (ℙ K V))) := by
  ext L; simp only [mem_projIncidentSpannedLines_iff, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨hL, hpL⟩
    have hline := isProjLine_of_mem_spannedProjLines hL
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_spannedProjLines_iff.mp hL
    by_cases hap : a = p
    · subst a; exact ⟨b, ⟨hab.symm, hb⟩, rfl⟩
    · exact ⟨a, ⟨hap, ha⟩, (hline.eq_span_pair (Ne.symm hap) hpL
        (Subspace.subset_span _ (Set.mem_insert _ _))).symm⟩
  · rintro ⟨q, ⟨hqp, hq⟩, rfl⟩
    exact ⟨span_pair_mem_spannedProjLines hp hq hqp.symm,
      Subspace.subset_span _ (Set.mem_insert _ _)⟩

/-- Number of projective spanned lines of `S` incident with `p`. -/
noncomputable def projIncidentLineCount (S : Finset (ℙ K V)) (p : ℙ K V) : ℕ :=
  (projIncidentSpannedLines S p).card

theorem projIncidentLineCount_def (S : Finset (ℙ K V)) (p : ℙ K V) :
    projIncidentLineCount S p = (projIncidentSpannedLines S p).card := rfl

@[simp, grind =]
theorem projIncidentLineCount_empty (p : ℙ K V) :
    projIncidentLineCount (∅ : Finset (ℙ K V)) p = 0 := by
  simp [projIncidentLineCount_def, projIncidentSpannedLines]

@[simp, grind =]
theorem projIncidentLineCount_singleton (x p : ℙ K V) :
    projIncidentLineCount ({x} : Finset (ℙ K V)) p = 0 := by
  simp [projIncidentLineCount_def, projIncidentSpannedLines]

/-- Maximum number of projective spanned lines of `S` incident with a point of `S`. -/
noncomputable def projMaxIncidentLines (S : Finset (ℙ K V)) : ℕ := S.sup (projIncidentLineCount S)

theorem projMaxIncidentLines_def (S : Finset (ℙ K V)) :
    projMaxIncidentLines S = S.sup (projIncidentLineCount S) := rfl

@[simp, grind =]
theorem projMaxIncidentLines_empty : projMaxIncidentLines (∅ : Finset (ℙ K V)) = 0 := by
  simp [projMaxIncidentLines_def]

@[simp, grind =]
theorem projMaxIncidentLines_singleton (x : ℙ K V) :
    projMaxIncidentLines ({x} : Finset (ℙ K V)) = 0 := by simp [projMaxIncidentLines_def]

/-- Every point `p ∈ S` has projective incident-line count at most `projMaxIncidentLines S`. -/
theorem projIncidentLineCount_le_projMaxIncidentLines {S : Finset (ℙ K V)} {p : ℙ K V}
    (hp : p ∈ S) : projIncidentLineCount S p ≤ projMaxIncidentLines S := Finset.le_sup hp

theorem projMaxIncidentLines_le_iff {S : Finset (ℙ K V)} {m : ℕ} :
    projMaxIncidentLines S ≤ m ↔ ∀ p ∈ S, projIncidentLineCount S p ≤ m := Finset.sup_le_iff

end SpannedProjLines

/-! ### 2. Euclidean Plane Chart Embedding and Projective-to-Euclidean Realization -/

section EuclideanRealization

/-- Standard affine chart embedding `EuclideanSpace ℝ (Fin 2) ↪ ℙ ℝ (Fin 3 → ℝ)` at homogeneous
coordinate `2`, sending `(x, y)` to `[x : y : 1]`. -/
noncomputable def euclideanPlaneChartEmbedding : EuclideanSpace ℝ (Fin 2) ↪ ℙ ℝ (Fin 3 → ℝ) where
  toFun z := affineChartEmbedding ℝ 2 z.ofLp
  inj' _ _ h := WithLp.ofLp_injective 2 ((affineChartEmbedding ℝ 2).injective h)

theorem euclideanPlaneChartEmbedding_def :
    euclideanPlaneChartEmbedding =
      { toFun := fun z ↦ affineChartEmbedding ℝ 2 z.ofLp
        inj' := euclideanPlaneChartEmbedding.inj' } := rfl

@[simp, grind =]
theorem euclideanPlaneChartEmbedding_apply (z : EuclideanSpace ℝ (Fin 2)) :
    euclideanPlaneChartEmbedding z = affineChartEmbedding ℝ 2 z.ofLp := rfl

/-- A subset `S₀ ⊆ EuclideanSpace ℝ (Fin 2)` has projectively collinear image under
`euclideanPlaneChartEmbedding` if and only if `S₀` is affinely collinear over `ℝ`. -/
@[simp]
theorem isCollinear_image_euclideanPlaneChartEmbedding_iff
    (S₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCollinear (euclideanPlaneChartEmbedding '' S₀) ↔ Collinear ℝ S₀ := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toAffineEquiv
  have himg : euclideanPlaneChartEmbedding '' S₀ = affineChartEmbedding ℝ 2 '' (e '' S₀) := by
    rw [← Set.image_comp]; rfl
  rw [himg, isCollinear_image_affineChartEmbedding_iff,
    AffineSubspace.collinear_image_affineEquiv_iff]

/-- Inside the standard Euclidean plane chart, projective joining lines agree with Euclidean
affine joining lines: for `x ≠ y`, `euclideanPlaneChartEmbedding z` lies on the projective span of
`{euclideanPlaneChartEmbedding x, euclideanPlaneChartEmbedding y}` if and only if
`z ∈ line[ℝ, x, y]`. -/
theorem euclideanPlaneChartEmbedding_mem_span_pair_iff {x y z : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) :
    euclideanPlaneChartEmbedding z ∈
        Projectivization.Subspace.span
          ({euclideanPlaneChartEmbedding x, euclideanPlaneChartEmbedding y} :
            Set (ℙ ℝ (Fin 3 → ℝ))) ↔
      z ∈ line[ℝ, x, y] := by
  set ι := euclideanPlaneChartEmbedding
  set L := Projectivization.Subspace.span ({ι x, ι y} : Set (ℙ ℝ (Fin 3 → ℝ)))
  have hL : L.IsProjLine := Subspace.isProjLine_span_pair (ι.injective.ne hxy)
  have himg : ι '' ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) = {ι x, ι y, ι z} := by
    simp [Set.image_insert_eq]
  constructor
  · intro hzL
    have hsub : ({ι x, ι y, ι z} : Set (ℙ ℝ (Fin 3 → ℝ))) ⊆ L := by
      rintro w (hw | hw | hw) <;> rw [hw]
      · exact Subspace.subset_span _ (Set.mem_insert _ _)
      · exact Subspace.subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · exact hzL
    have hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isCollinear_image_euclideanPlaneChartEmbedding_iff _).mp
        (himg ▸ isCollinear_subset _ _ hsub hL.isCollinear)
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  · intro hz
    have hsub_aff : ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ line[ℝ, x, y] := by
      rintro w (hw | hw | hw) <;> rw [hw]
      · exact left_mem_affineSpan_pair ℝ x y
      · exact right_mem_affineSpan_pair ℝ x y
      · exact hz
    have hcol : Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) :=
      (AffineSubspace.isAffineLine_affineSpan_pair hxy).collinear.subset hsub_aff
    obtain ⟨M, hMfin, hMdim, hMsub⟩ :=
      himg ▸ (isCollinear_image_euclideanPlaneChartEmbedding_iff _).mpr hcol
    have : Module.Finite ℝ M.submodule := hMfin
    have hLM_sub : L.submodule ≤ M.submodule := Subspace.submodule.monotone <|
      Subspace.span_le_subspace_iff.mpr fun w hw ↦ by
        rcases hw with hw | hw <;> { rw [hw]; exact hMsub (by simp) }
    have h2 : 2 ≤ Module.finrank ℝ M.submodule :=
      hL.finrank_submodule_eq_two ▸ Submodule.finrank_mono hLM_sub
    have hMeq : L.submodule = M.submodule := Submodule.eq_of_le_of_finrank_eq hLM_sub
      (hL.finrank_submodule_eq_two.trans (by omega : Module.finrank ℝ M.submodule = 2).symm)
    rw [Subspace.submodule.injective hMeq]; exact hMsub (by simp)

private lemma map_symm_map_linearEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (Φ : V ≃ₗ[K] W) (p : ℙ K V) :
    Projectivization.map Φ.symm.toLinearMap Φ.symm.injective
      (Projectivization.map Φ.toLinearMap Φ.injective p) = p := by
  induction p using Projectivization.ind with | h v hv =>
  rw [map_mk, map_mk, mk_eq_mk_iff']; exact ⟨1, by simp⟩

private lemma map_map_symm_linearEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (Φ : V ≃ₗ[K] W) (q : ℙ K W) :
    Projectivization.map Φ.toLinearMap Φ.injective
      (Projectivization.map Φ.symm.toLinearMap Φ.symm.injective q) = q := by
  induction q using Projectivization.ind with | h w hw =>
  rw [map_mk, map_mk, mk_eq_mk_iff']; exact ⟨1, by simp⟩

private lemma map_linearEquiv_mem_span_pair {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (Ψ : V ≃ₗ[K] W) {a b c : ℙ K V}
    (hc : c ∈ Projectivization.Subspace.span ({a, b} : Set (ℙ K V))) :
    Projectivization.map Ψ.toLinearMap Ψ.injective c ∈
      Projectivization.Subspace.span
        ({Projectivization.map Ψ.toLinearMap Ψ.injective a,
          Projectivization.map Ψ.toLinearMap Ψ.injective b} : Set (ℙ K W)) := by
  let M : Projectivization.Subspace K V :=
    (Submodule.comap Ψ.toLinearMap (Projectivization.Subspace.span
      ({Projectivization.map Ψ.toLinearMap Ψ.injective a,
        Projectivization.map Ψ.toLinearMap Ψ.injective b} :
          Set (ℙ K W))).submodule).projectivization
  have hle : Projectivization.Subspace.span ({a, b} : Set (ℙ K V)) ≤ M := by
    rw [Subspace.span_le_subspace_iff]; rintro w (hw | hw) <;> rw [hw]
    · induction a using Projectivization.ind with | h u hu =>
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, Submodule.mem_comap,
        Subspace.mem_submodule_iff _ (map_zero Ψ.toLinearMap ▸ Ψ.injective.ne hu),
        ← map_mk Ψ.toLinearMap Ψ.injective u hu]
      exact Subspace.subset_span _ (Set.mem_insert _ _)
    · induction b using Projectivization.ind with | h u hu =>
      rw [SetLike.mem_coe, Submodule.mk_mem_projectivization_iff, Submodule.mem_comap,
        Subspace.mem_submodule_iff _ (map_zero Ψ.toLinearMap ▸ Ψ.injective.ne hu),
        ← map_mk Ψ.toLinearMap Ψ.injective u hu]
      exact Subspace.subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hcM := hle hc; induction c using Projectivization.ind with | h u hu =>
  rw [Submodule.mk_mem_projectivization_iff, Submodule.mem_comap,
    Subspace.mem_submodule_iff _ (map_zero Ψ.toLinearMap ▸ Ψ.injective.ne hu),
    ← map_mk Ψ.toLinearMap Ψ.injective u hu] at hcM
  exact hcM

private lemma map_linearEquiv_mem_span_pair_iff {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (Φ : V ≃ₗ[K] W) (x y z : ℙ K V) :
    Projectivization.map Φ.toLinearMap Φ.injective z ∈
        Projectivization.Subspace.span
          ({Projectivization.map Φ.toLinearMap Φ.injective x,
            Projectivization.map Φ.toLinearMap Φ.injective y} : Set (ℙ K W)) ↔
      z ∈ Projectivization.Subspace.span ({x, y} : Set (ℙ K V)) :=
  ⟨fun h ↦ by simpa only [map_symm_map_linearEquiv] using map_linearEquiv_mem_span_pair Φ.symm h,
    map_linearEquiv_mem_span_pair Φ⟩

private lemma isCollinear_image_map_linearEquiv {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (Ψ : V ≃ₗ[K] W) {A : Set (ℙ K V)} (hA : IsCollinear A) :
    IsCollinear (Projectivization.map Ψ.toLinearMap Ψ.injective '' A) := by
  obtain ⟨M, hMfin, hMdim, hsub⟩ := hA
  have : Module.Finite K M.submodule := hMfin
  let eM := Submodule.equivMapOfInjective Ψ.toLinearMap Ψ.injective M.submodule
  refine ⟨(M.submodule.map Ψ.toLinearMap).projectivization, ?_, ?_, ?_⟩
  · rw [Subspace.submodule.apply_symm_apply]; exact Module.Finite.equiv eM
  · rw [Subspace.submodule.apply_symm_apply, ← eM.finrank_eq]; exact hMdim
  · rintro _ ⟨p, hp, rfl⟩; induction p using Projectivization.ind with | h u hu =>
    rw [map_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    exact Submodule.mem_map_of_mem ((Subspace.mem_submodule_iff M hu).mpr (hsub hp))

private lemma isCollinear_image_map_linearEquiv_iff {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (Φ : V ≃ₗ[K] W) (T : Set (ℙ K V)) :
    IsCollinear (Projectivization.map Φ.toLinearMap Φ.injective '' T) ↔ IsCollinear T := by
  refine ⟨fun h ↦ ?_, isCollinear_image_map_linearEquiv Φ⟩
  have himg : Projectivization.map Φ.symm.toLinearMap Φ.symm.injective ''
      (Projectivization.map Φ.toLinearMap Φ.injective '' T) = T := by
    rw [Set.image_image]; ext p; simp [map_symm_map_linearEquiv]
  exact himg ▸ isCollinear_image_map_linearEquiv Φ.symm h

private lemma card_quadratic_roots_filter_le_two {v : Fin 3 → ℝ} (hv : v ≠ 0) (N : ℕ) :
    ((Finset.range N).filter (fun m : ℕ ↦
      v 0 + v 1 * (m : ℝ) + v 2 * (m : ℝ) ^ 2 = 0)).card ≤ 2 := by
  by_contra hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (not_le.mp hgt)
  rw [Finset.mem_filter] at ha hb hc
  have hab_r : (a : ℝ) - (b : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hab)
  have hac_r : (a : ℝ) - (c : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hac)
  have hbc_r : (b : ℝ) - (c : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hbc)
  have h1 : ((a : ℝ) - (b : ℝ)) * (v 1 + v 2 * ((a : ℝ) + (b : ℝ))) = 0 := by
    linear_combination ha.2 - hb.2
  have h2 : ((a : ℝ) - (c : ℝ)) * (v 1 + v 2 * ((a : ℝ) + (c : ℝ))) = 0 := by
    linear_combination ha.2 - hc.2
  have h1' : v 1 + v 2 * ((a : ℝ) + (b : ℝ)) = 0 := (mul_eq_zero.mp h1).resolve_left hab_r
  have h2' : v 1 + v 2 * ((a : ℝ) + (c : ℝ)) = 0 := (mul_eq_zero.mp h2).resolve_left hac_r
  have h3 : ((b : ℝ) - (c : ℝ)) * v 2 = 0 := by linear_combination h1' - h2'
  have hv2 : v 2 = 0 := (mul_eq_zero.mp h3).resolve_left hbc_r
  have hv1 : v 1 = 0 := by linear_combination h1' - ((a : ℝ) + (b : ℝ)) * hv2
  have hv0 : v 0 = 0 := by linear_combination ha.2 - (a : ℝ) * hv1 - (a : ℝ) ^ 2 * hv2
  exact hv (by ext i; fin_cases i <;> assumption)

private def momentChartLinearEquiv (r : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := ![u 1, u 2, u 0 + r * u 1 + r ^ 2 * u 2]
  map_add' u v := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; ring
  map_smul' c u := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; ring
  invFun w := ![w 2 - r * w 0 - r ^ 2 * w 1, w 0, w 1]
  left_inv u := by
    ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  right_inv w := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; ring

private lemma exists_momentChart_mem_affineOpen (S : Finset (ℙ ℝ (Fin 3 → ℝ))) :
    ∃ Φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      ∀ p ∈ S, Projectivization.map Φ.toLinearMap Φ.injective p ∈ affineOpen 2 := by
  classical
  let N : ℕ := 2 * S.card + 1
  let bad : ℙ ℝ (Fin 3 → ℝ) → Finset ℕ := fun p ↦
    (Finset.range N).filter (fun m : ℕ ↦ p.rep 0 + p.rep 1 * (m : ℝ) + p.rep 2 * (m : ℝ) ^ 2 = 0)
  have hbad_lt : (S.biUnion bad).card < (Finset.range N).card := by
    calc (S.biUnion bad).card
        ≤ ∑ p ∈ S, (bad p).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S, 2 :=
          Finset.sum_le_sum fun p _ ↦ card_quadratic_roots_filter_le_two p.rep_ne_zero N
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ < N := by omega
      _ = (Finset.range N).card := (Finset.card_range N).symm
  obtain ⟨m, hm⟩ := Finset.sdiff_nonempty.mpr
    (fun hsub ↦ hbad_lt.not_ge (Finset.card_le_card hsub))
  obtain ⟨hm_range, hm_good⟩ := Finset.mem_sdiff.mp hm
  refine ⟨momentChartLinearEquiv (m : ℝ), fun p hp ↦ ?_⟩
  have hgood_p : p.rep 0 + p.rep 1 * (m : ℝ) + p.rep 2 * (m : ℝ) ^ 2 ≠ 0 := fun hzero ↦
    hm_good (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hm_range, hzero⟩⟩)
  rw [← Projectivization.mk_rep p, map_mk, mk_mem_affineOpen_iff]
  change p.rep 0 + (m : ℝ) * p.rep 1 + (m : ℝ) ^ 2 * p.rep 2 ≠ 0
  exact fun hzero ↦ hgood_p (by linear_combination hzero)

/-- **Projective-to-Euclidean Realization of Finite Point–Line Arrangements**: for every finite
set `S : Finset (ℙ ℝ (Fin 3 → ℝ))`, there exist a linear automorphism
`Φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)`, a finite Euclidean point set
`𝒳 : Finset (EuclideanSpace ℝ (Fin 2))`, a map `ψ : ℙ ℝ (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2)`,
and a bijection `eL : spannedProjLines S ≃ AffineSubspace.spannedLines ℝ 𝒳` placing `Φ(S)` inside
`euclideanPlaneChartEmbedding` and preserving point–line incidences across the entire chart,
collinearity, line multiplicities, incident-line degrees, and maximum incident-line numbers. -/
theorem exists_euclideanPlane_realization (S : Finset (ℙ ℝ (Fin 3 → ℝ))) :
    ∃ (Φ : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (𝒳 : Finset (EuclideanSpace ℝ (Fin 2)))
      (ψ : ℙ ℝ (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2))
      (eL : spannedProjLines S ≃ AffineSubspace.spannedLines ℝ 𝒳),
      Set.BijOn ψ (S : Set (ℙ ℝ (Fin 3 → ℝ))) (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ p ∈ S,
        Projectivization.map Φ.toLinearMap Φ.injective p = euclideanPlaneChartEmbedding (ψ p)) ∧
      (∀ (z : EuclideanSpace ℝ (Fin 2)) (L : spannedProjLines S),
        z ∈ ((eL L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set _) ↔
          Projectivization.map Φ.symm.toLinearMap Φ.symm.injective
            (euclideanPlaneChartEmbedding z) ∈ (L : Projectivization.Subspace ℝ (Fin 3 → ℝ))) ∧
      (∀ p ∈ S, ∀ L : spannedProjLines S,
        p ∈ (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)) ↔
          ψ p ∈ ((eL L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set _)) ∧
      𝒳.card = S.card ∧
      (Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ↔
        Projectivization.IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ)))) ∧
      (∀ L : spannedProjLines S,
        Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (eL L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) =
          Set.ncard ((S : Set (ℙ ℝ (Fin 3 → ℝ))) ∩
            (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)))) ∧
      (∀ p ∈ S, AffineSubspace.incidentLineCount ℝ 𝒳 (ψ p) = projIncidentLineCount S p) ∧
      AffineSubspace.maxIncidentLines ℝ 𝒳 = projMaxIncidentLines S := by
  classical
  obtain ⟨Φ, hmem_open⟩ := exists_momentChart_mem_affineOpen S
  let ψ : ℙ ℝ (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2 (affineChart 2 (Projectivization.map Φ.toLinearMap Φ.injective p))
  have hchart : ∀ p ∈ S,
      Projectivization.map Φ.toLinearMap Φ.injective p = euclideanPlaneChartEmbedding (ψ p) :=
    fun p hp ↦ (affineChartEmbedding_affineChart (hmem_open p hp)).symm
  have hinj : Set.InjOn ψ (S : Set (ℙ ℝ (Fin 3 → ℝ))) := fun p₁ hp₁ p₂ hp₂ hEq ↦
    Projectivization.map_injective Φ.toLinearMap Φ.injective
      (by rw [hchart p₁ hp₁, hchart p₂ hp₂, hEq])
  let 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)) := S.image ψ
  have hcoe_𝒳 : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) = ψ '' (S : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    simp [𝒳]
  have hspan_chart : ∀ {x y : ℙ ℝ (Fin 3 → ℝ)}, x ∈ S → y ∈ S → x ≠ y →
      ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ line[ℝ, ψ x, ψ y] ↔
        Projectivization.map Φ.symm.toLinearMap Φ.symm.injective
          (euclideanPlaneChartEmbedding z) ∈
          Projectivization.Subspace.span ({x, y} : Set (ℙ ℝ (Fin 3 → ℝ))) := fun hx hy hxy z ↦ by
    rw [← euclideanPlaneChartEmbedding_mem_span_pair_iff (hinj.ne hx hy hxy), ← hchart _ hx,
      ← hchart _ hy, ← map_linearEquiv_mem_span_pair_iff Φ _ _
        (Projectivization.map Φ.symm.toLinearMap Φ.symm.injective (euclideanPlaneChartEmbedding z)),
      map_map_symm_linearEquiv Φ]
  let toAff : spannedProjLines S → AffineSubspace.spannedLines ℝ 𝒳 := fun L ↦
    let hex := mem_spannedProjLines_iff.mp L.property
    let hx := Classical.choose_spec hex; let hy := Classical.choose_spec hx.2
    ⟨line[ℝ, ψ (Classical.choose hex), ψ (Classical.choose hx.2)],
      AffineSubspace.affineSpan_pair_mem_spannedLines (Finset.mem_image_of_mem ψ hx.1)
        (Finset.mem_image_of_mem ψ hy.1) (hinj.ne hx.1 hy.1 hy.2.1)⟩
  have htoAff_mem : ∀ (z : EuclideanSpace ℝ (Fin 2)) (L : spannedProjLines S),
      z ∈ ((toAff L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set _) ↔
        Projectivization.map Φ.symm.toLinearMap Φ.symm.injective
          (euclideanPlaneChartEmbedding z) ∈
          (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)) := fun z L ↦ by
    let hex := mem_spannedProjLines_iff.mp L.property
    let hx := Classical.choose_spec hex; let hy := Classical.choose_spec hx.2
    change z ∈ line[ℝ, ψ (Classical.choose hex), ψ (Classical.choose hx.2)] ↔ _
    rw [hspan_chart hx.1 hy.1 hy.2.1 z, ← hy.2.2]
  have hpt_inc : ∀ p ∈ S, ∀ L : spannedProjLines S,
      p ∈ (L : Projectivization.Subspace ℝ (Fin 3 → ℝ)) ↔
        ψ p ∈ ((toAff L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set _) := fun p hp L ↦ by
    rw [htoAff_mem (ψ p) L, ← hchart p hp, map_symm_map_linearEquiv Φ p]
  have htoAff_inj : Function.Injective toAff := fun L₁ L₂ hEq ↦ Subtype.ext <| by
    obtain ⟨x, hx, y, hy, hxy, hL₁⟩ := mem_spannedProjLines_iff.mp L₁.property
    have hx₂ : x ∈ (L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)) := by
      rw [hpt_inc x hx L₂, ← hEq, ← hpt_inc x hx L₁, hL₁]
      exact Subspace.subset_span _ (Set.mem_insert _ _)
    have hy₂ : y ∈ (L₂ : Projectivization.Subspace ℝ (Fin 3 → ℝ)) := by
      rw [hpt_inc y hy L₂, ← hEq, ← hpt_inc y hy L₁, hL₁]
      exact Subspace.subset_span _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hL₁, (isProjLine_of_mem_spannedProjLines L₂.property).eq_span_pair hxy hx₂ hy₂]
  have htoAff_surj : Function.Surjective toAff := fun ℓ ↦ by
    obtain ⟨u, hu, v, hv, huv, hℓ⟩ := AffineSubspace.mem_spannedLines_iff.mp ℓ.property
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    let L : spannedProjLines S := ⟨Projectivization.Subspace.span ({x, y} : Set _),
      span_pair_mem_spannedProjLines hx hy (fun h ↦ huv (congrArg ψ h))⟩
    exact ⟨L, Subtype.ext (hℓ ▸ (AffineSubspace.isAffineLine_of_mem_spannedLines
      (toAff L).property).eq_affineSpan_pair huv
      ((hpt_inc x hx L).mp (Subspace.subset_span _ (Set.mem_insert _ _)))
      ((hpt_inc y hy L).mp (Subspace.subset_span _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))⟩
  let eL : spannedProjLines S ≃ AffineSubspace.spannedLines ℝ 𝒳 :=
    Equiv.ofBijective toAff ⟨htoAff_inj, htoAff_surj⟩
  have heL_apply : ∀ L : spannedProjLines S, eL L = toAff L := fun _ ↦ rfl
  have hcol_iff : Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ↔
      Projectivization.IsCollinear (S : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    have himg_eq : (euclideanPlaneChartEmbedding ∘ ψ) '' (S : Set (ℙ ℝ (Fin 3 → ℝ))) =
        Projectivization.map Φ.toLinearMap Φ.injective '' (S : Set (ℙ ℝ (Fin 3 → ℝ))) :=
      Set.image_congr fun p hp ↦ (hchart p hp).symm
    rw [← isCollinear_image_euclideanPlaneChartEmbedding_iff, hcoe_𝒳, ← Set.image_comp,
      himg_eq, isCollinear_image_map_linearEquiv_iff]
  have hncard_inter : ∀ L : spannedProjLines S,
      Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (eL L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) =
        Set.ncard ((S : Set (ℙ ℝ (Fin 3 → ℝ))) ∩
          (L : Projectivization.Subspace ℝ (Fin 3 → ℝ))) := fun L ↦ by
    have himg_inter : ψ '' ((S : Set (ℙ ℝ (Fin 3 → ℝ))) ∩
        (L : Projectivization.Subspace ℝ (Fin 3 → ℝ))) =
        (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (eL L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
      ext q; refine ⟨?_, ?_⟩
      · rintro ⟨p, ⟨hpS, hpL⟩, rfl⟩
        exact ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ hpS),
          by rw [heL_apply]; exact (hpt_inc p hpS L).mp hpL⟩
      · rintro ⟨hq𝒳, hqL⟩; obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq𝒳)
        exact ⟨p, ⟨hpS, (hpt_inc p hpS L).mpr (by rwa [← heL_apply])⟩, rfl⟩
    rw [← himg_inter, (hinj.mono Set.inter_subset_left).ncard_image]
  have hdeg : ∀ p ∈ S, AffineSubspace.incidentLineCount ℝ 𝒳 (ψ p) = projIncidentLineCount S p := by
    intro p hp; symm; rw [projIncidentLineCount_def, AffineSubspace.incidentLineCount_def]
    refine Finset.card_bij (fun L hL ↦
      (eL ⟨L, (mem_projIncidentSpannedLines_iff.mp hL).1⟩ :
        AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) ?_ ?_ ?_
    · intro L hL; obtain ⟨hLs, hpL⟩ := mem_projIncidentSpannedLines_iff.mp hL
      exact AffineSubspace.mem_incidentSpannedLines_iff.mpr
        ⟨(eL ⟨L, hLs⟩).property, by rw [heL_apply]; exact (hpt_inc p hp ⟨L, hLs⟩).mp hpL⟩
    · intro L₁ hL₁ L₂ hL₂ hEq
      exact congrArg Subtype.val (eL.injective (Subtype.ext hEq :
        eL ⟨L₁, (mem_projIncidentSpannedLines_iff.mp hL₁).1⟩ =
          eL ⟨L₂, (mem_projIncidentSpannedLines_iff.mp hL₂).1⟩))
    · intro ℓ hℓ; obtain ⟨hℓ𝒳, hψpℓ⟩ := AffineSubspace.mem_incidentSpannedLines_iff.mp hℓ
      let L := eL.symm ⟨ℓ, hℓ𝒳⟩
      have heL_L : (eL L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) = ℓ :=
        congrArg Subtype.val (eL.apply_symm_apply ⟨ℓ, hℓ𝒳⟩)
      exact ⟨L.val, mem_projIncidentSpannedLines_iff.mpr
        ⟨L.property, (hpt_inc p hp L).mpr (by rw [← heL_apply, heL_L]; exact hψpℓ)⟩, heL_L⟩
  have hmax : AffineSubspace.maxIncidentLines ℝ 𝒳 = projMaxIncidentLines S := by
    rw [AffineSubspace.maxIncidentLines_def, projMaxIncidentLines_def, Finset.sup_image]
    exact Finset.sup_congr rfl fun p hp ↦ hdeg p hp
  exact ⟨Φ, 𝒳, ψ, eL, hcoe_𝒳 ▸ hinj.bijOn_image, hchart,
    fun z L ↦ by rw [heL_apply]; exact htoAff_mem z L,
    fun p hp L ↦ by rw [heL_apply]; exact hpt_inc p hp L,
    Finset.card_image_of_injOn hinj, hcol_iff, hncard_inter, hdeg, hmax⟩

end EuclideanRealization

end Projectivization

namespace AffineSubspace

/-! ### 3. Beck's Weak Dirac Theorem -/

section WeakDirac

private noncomputable def affineEquivEuclideanPlane (E : Type*) {V : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V E] (hdim : Module.finrank ℝ V = 2) :
    E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let eV : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearEquiv.ofFinrankEq V
    (EuclideanSpace ℝ (Fin 2)) (hdim.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  exact (AffineEquiv.vaddConst ℝ (Nonempty.some (inferInstance : Nonempty E))).symm.trans
    eV.toAffineEquiv

private lemma sum_half_pow_Icc_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 16 n, ((1 / 2 : ℝ) ^ j) ≤ (1 / 32768 : ℝ) := by
  by_cases hn : n < 16
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have htel : ∀ m : ℕ, 15 ≤ m →
        ∑ j ∈ Finset.Icc 16 m, ((1 / 2 : ℝ) ^ j) = (1 / 2 : ℝ) ^ 15 - (1 / 2 : ℝ) ^ m := by
      refine Nat.le_induction ?_ fun m hm ih ↦ ?_
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      · rw [Finset.sum_Icc_succ_top (by omega), ih]
        linarith [show (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2) from pow_succ _ _]
    rw [htel n (by omega)]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity,
      show ((1 / 2 : ℝ) ^ 15 : ℝ) = 1 / 32768 by norm_num]

private lemma sum_two_pow_range_le (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1), ((2 : ℝ) ^ j) ≤ 2 * (2 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]; linarith [show (2 : ℝ) ^ (M + 1) = 2 * (2 : ℝ) ^ M by ring]

private lemma dyadic_shell_card_le (𝒳 : Finset (EuclideanSpace ℝ (Fin 2))) {j : ℕ} (hj : 16 ≤ j)
    (shell : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hshell : ∀ ℓ, ℓ ∈ shell ↔ ℓ ∈ spannedLines ℝ 𝒳 ∧
      2 ^ j ≤ Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ) ∧
      Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ) < 2 ^ (j + 1)) :
    (shell.card : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) ≤
      16384 * (𝒳.card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j + 64 * (𝒳.card : ℝ) * (2 : ℝ) ^ j := by
  classical
  set m : ℕ := shell.card; set n : ℕ := 𝒳.card
  by_cases hm0 : m = 0
  · simp only [hm0, Nat.cast_zero, zero_mul]; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hncard_eq : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ) = (𝒳.filter (· ∈ ℓ)).card := fun ℓ ↦ by
      have hcoe : ((𝒳.filter (· ∈ ℓ) : Finset (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) = (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ := by
        ext p; simp
      rw [← hcoe, Set.ncard_coe_finset]
    have hlow_nat : m * 2 ^ j ≤ pointLineIncidences 𝒳 shell := by
      rw [pointLineIncidences_eq_sum_lines]
      calc m * 2 ^ j = ∑ _ ∈ shell, 2 ^ j := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ ℓ ∈ shell, (𝒳.filter (· ∈ ℓ)).card :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hncard_eq ℓ ▸ ((hshell ℓ).mp hℓ).2.1
    have hst := pointLineIncidences_le_szemerediTrotter 𝒳 shell fun ℓ hℓ ↦
      (isAffineLine_of_mem_spannedLines ((hshell ℓ).mp hℓ).1).finrank_direction_eq_one
    have hlow_real : (2 : ℝ) ^ j * (m : ℝ) ≤ (pointLineIncidences 𝒳 shell : ℝ) := by
      linarith [Nat.cast_le (α := ℝ).mpr hlow_nat,
        show ((m * 2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j * (m : ℝ) by push_cast; ring]
    have h2j_ge : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
    have hhalf_le : ((2 : ℝ) ^ j / 2) * (m : ℝ) ≤ ((2 : ℝ) ^ j - 1) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
    have hineq : (2 : ℝ) ^ j * (m : ℝ) ≤
        8 * (n : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) + 8 * (n : ℝ) := by linarith
    rcases le_total ((n : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ)) (n : ℝ) with hcase | hcase
    · have hm_bound : (2 : ℝ) ^ j * (m : ℝ) ≤ 16 * (n : ℝ) := by linarith
      have hmul : (m : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) ≤ 64 * (n : ℝ) * (2 : ℝ) ^ j := by
        calc (m : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2)
            = ((2 : ℝ) ^ j * (m : ℝ)) * (4 * (2 : ℝ) ^ j) := by ring
          _ ≤ (16 * (n : ℝ)) * (4 * (2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hm_bound (by positivity)
          _ = 64 * (n : ℝ) * (2 : ℝ) ^ j := by ring
      linarith [show (0 : ℝ) ≤ 16384 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j by positivity]
    · have hm_bound : (2 : ℝ) ^ j * (m : ℝ) ≤
          16 * (n : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) := by linarith
      have hcube := pow_le_pow_left₀ (by positivity) hm_bound 3
      have hrhs_cube : (16 * (n : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
          4096 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
        have hn_pow : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hm_pow : ((m : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (m : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [mul_pow, mul_pow, hn_pow, hm_pow]; norm_num
      rw [show ((2 : ℝ) ^ j * (m : ℝ)) ^ 3 = ((2 : ℝ) ^ j) ^ 3 * (m : ℝ) ^ 3 by ring,
        hrhs_cube] at hcube
      have hm_le : ((2 : ℝ) ^ j) ^ 3 * (m : ℝ) ≤ 4096 * (n : ℝ) ^ 2 :=
        le_of_mul_le_mul_right (by linarith :
          ((2 : ℝ) ^ j) ^ 3 * (m : ℝ) * (m : ℝ) ^ 2 ≤ 4096 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2)
          (sq_pos_of_pos hm_pos)
      have hpow_inv : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
      have hmul : (m : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) ≤
          16384 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by
        calc (m : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2)
            = (m : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) := by
                rw [hpow_inv, mul_one]
          _ = (((2 : ℝ) ^ j) ^ 3 * (m : ℝ)) * (4 * (1 / 2 : ℝ) ^ j) := by ring
          _ ≤ (4096 * (n : ℝ) ^ 2) * (4 * (1 / 2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = 16384 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j := by ring
      linarith [show (0 : ℝ) ≤ 64 * (n : ℝ) * (2 : ℝ) ^ j by positivity]

private lemma two_pow_neg_35_mul_sq_le_card_spannedLines
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))} (hn_large : 1024 < 𝒳.card)
    (hrich : ∀ ℓ ∈ spannedLines ℝ 𝒳,
      (Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ) : ℝ) < (𝒳.card : ℝ) / 512) :
    (2 : ℝ) ^ (-35 : ℤ) * (𝒳.card : ℝ) ^ 2 ≤ ((spannedLines ℝ 𝒳).card : ℝ) := by
  classical
  set n : ℕ := 𝒳.card; set ℒ := spannedLines ℝ 𝒳
  let k : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℕ :=
    fun ℓ ↦ Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ)
  let ℒ_heavy := ℒ.filter fun ℓ ↦ 2 ^ 16 ≤ k ℓ
  let ℒ_light := ℒ.filter fun ℓ ↦ ¬ 2 ^ 16 ≤ k ℓ
  let shell : ℕ → Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := fun j ↦
    ℒ.filter fun ℓ ↦ 2 ^ j ≤ k ℓ ∧ k ℓ < 2 ^ (j + 1)
  let J : Finset ℕ := (Finset.Icc 16 n).filter fun j ↦ (2 : ℝ) ^ j < (n : ℝ) / 512
  have hpart_heavy : ℒ_heavy = J.biUnion shell := by
    ext ℓ; simp only [ℒ_heavy, J, shell, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨hℓ, hk16⟩ ↦ ?_, fun ⟨j, ⟨⟨hj16, _⟩, _⟩, hℓ, hj_low, _⟩ ↦
      ⟨hℓ, (Nat.pow_le_pow_right (by decide) hj16).trans hj_low⟩⟩
    let j := Nat.log 2 (k ℓ)
    have hj_low : 2 ^ j ≤ k ℓ := Nat.pow_log_le_self 2 (by omega)
    have hj_high : k ℓ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) (k ℓ)
    have hj16 : 16 ≤ j := by
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp (hk16.trans_lt hj_high); omega
    have hkn : k ℓ ≤ n := (Set.ncard_le_ncard Set.inter_subset_left
      (Finset.finite_toSet 𝒳)).trans_eq (Set.ncard_coe_finset 𝒳)
    have hjn : j ≤ n := ((Nat.pow_lt_pow_iff_right (by decide)).mp
      ((hj_low.trans hkn).trans_lt Nat.lt_two_pow_self)).le
    have hj_512 : (2 : ℝ) ^ j < (n : ℝ) / 512 := by
      have : ((2 ^ j : ℕ) : ℝ) ≤ (k ℓ : ℝ) := Nat.cast_le.mpr hj_low
      rw [Nat.cast_pow, Nat.cast_ofNat] at this; exact this.trans_lt (hrich ℓ hℓ)
    exact ⟨j, ⟨⟨hj16, hjn⟩, hj_512⟩, hℓ, hj_low, hj_high⟩
  have hdisj_shell : (J : Set ℕ).PairwiseDisjoint shell := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro ℓ h₁ h₂; simp only [shell, Finset.mem_filter] at h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt; omega
    · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt; omega
  have hsum_J_two : ∑ j ∈ J, ((2 : ℝ) ^ j) ≤ (n : ℝ) / 256 := by
    rcases J.eq_empty_or_nonempty with hJ_empty | hJ_ne
    · rw [hJ_empty, Finset.sum_empty]; positivity
    · let M := J.max' hJ_ne
      have hM_512 : (2 : ℝ) ^ M < (n : ℝ) / 512 :=
        (Finset.mem_filter.mp (Finset.max'_mem J hJ_ne)).2
      have hJ_sub : J ⊆ Finset.range (M + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J j hj))
      calc ∑ j ∈ J, ((2 : ℝ) ^ j)
          ≤ ∑ j ∈ Finset.range (M + 1), ((2 : ℝ) ^ j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ by positivity
        _ ≤ 2 * (2 : ℝ) ^ M := sum_two_pow_range_le M
        _ ≤ (n : ℝ) / 256 := by linarith
  have hsum_J_half : ∑ j ∈ J, ((1 / 2 : ℝ) ^ j) ≤ (1 / 32768 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ by positivity).trans (sum_half_pow_Icc_le n)
  have hheavy_le :
      (∑ ℓ ∈ ℒ_heavy, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ)) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by
    rw [hpart_heavy, Finset.sum_biUnion hdisj_shell]
    calc ∑ j ∈ J, ∑ ℓ ∈ shell j, ((k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ J, ((shell j).card : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc ∑ ℓ ∈ shell j, ((k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ))
              ≤ ∑ _ ∈ shell j, (4 * ((2 : ℝ) ^ j) ^ 2) := by
                refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
                have hk_lt : k ℓ ≤ 2 ^ (j + 1) := ((Finset.mem_filter.mp hℓ).2.2).le
                have hmul_nat : k ℓ * (k ℓ - 1) ≤ (2 ^ (j + 1)) ^ 2 :=
                  (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
                    (by rw [sq]; exact Nat.mul_le_mul hk_lt hk_lt)
                have hmul_real : ((k ℓ * (k ℓ - 1) : ℕ) : ℝ) ≤ (((2 ^ (j + 1)) ^ 2 : ℕ) : ℝ) :=
                  Nat.cast_le.mpr hmul_nat
                push_cast at hmul_real
                linarith [show ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * ((2 : ℝ) ^ j) ^ 2 by ring]
            _ = ((shell j).card : ℝ) * (4 * ((2 : ℝ) ^ j) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, (16384 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j + 64 * (n : ℝ) * (2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j hj ↦ dyadic_shell_card_le 𝒳
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 (shell j) fun _ ↦ Finset.mem_filter
      _ = 16384 * (n : ℝ) ^ 2 * (∑ j ∈ J, ((1 / 2 : ℝ) ^ j)) +
            64 * (n : ℝ) * (∑ j ∈ J, ((2 : ℝ) ^ j)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 16384 * (n : ℝ) ^ 2 * (1 / 32768 : ℝ) + 64 * (n : ℝ) * ((n : ℝ) / 256) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_J_half (by positivity))
            (mul_le_mul_of_nonneg_left hsum_J_two (by positivity))
      _ = (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by ring
  have htotal_pairs : (n : ℝ) * ((n : ℝ) - 1) =
      (∑ ℓ ∈ ℒ_heavy, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ)) +
        (∑ ℓ ∈ ℒ_light, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ)) := by
    have hcast : ((n * (n - 1) : ℕ) : ℝ) = ∑ ℓ ∈ ℒ, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using
        congrArg (Nat.cast (R := ℝ)) (card_mul_card_sub_one_eq_sum_spannedLines ℝ 𝒳)
    have hn1 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [← hn1, hcast, ← Finset.sum_filter_add_sum_filter_not ℒ (fun ℓ ↦ 2 ^ 16 ≤ k ℓ)]
  have hn_ge : (1025 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_large
  have htotal_low : (7 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hlight_low :
      (1 / 8 : ℝ) * (n : ℝ) ^ 2 ≤ ∑ ℓ ∈ ℒ_light, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ) := by linarith
  have hlight_up :
      ∑ ℓ ∈ ℒ_light, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ) ≤ (ℒ_light.card : ℝ) * (2 : ℝ) ^ 32 := by
    calc ∑ ℓ ∈ ℒ_light, (k ℓ : ℝ) * ((k ℓ - 1 : ℕ) : ℝ)
        ≤ ∑ _ ∈ ℒ_light, (2 : ℝ) ^ 32 := by
          refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hk_lt : k ℓ ≤ 2 ^ 16 := by have := (Finset.mem_filter.mp hℓ).2; omega
          have hmul_nat : k ℓ * (k ℓ - 1) ≤ 2 ^ 32 :=
            (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
              (by calc k ℓ * k ℓ ≤ 2 ^ 16 * 2 ^ 16 := Nat.mul_le_mul hk_lt hk_lt
                    _ = 2 ^ 32 := by norm_num)
          have hmul_real : ((k ℓ * (k ℓ - 1) : ℕ) : ℝ) ≤ ((2 ^ 32 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hmul_nat
          push_cast at hmul_real; linarith [show (4294967296 : ℝ) = (2 : ℝ) ^ 32 by norm_num]
      _ = (ℒ_light.card : ℝ) * (2 : ℝ) ^ 32 := by rw [Finset.sum_const, nsmul_eq_mul]
  calc (2 : ℝ) ^ (-35 : ℤ) * (n : ℝ) ^ 2
      = (2 : ℝ) ^ (-32 : ℤ) * ((1 / 8 : ℝ) * (n : ℝ) ^ 2) := by norm_num; ring
    _ ≤ (2 : ℝ) ^ (-32 : ℤ) * ((ℒ_light.card : ℝ) * (2 : ℝ) ^ 32) :=
        mul_le_mul_of_nonneg_left (hlight_low.trans hlight_up) (by positivity)
    _ = (ℒ_light.card : ℝ) := by norm_num; ring
    _ ≤ (ℒ.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Beck's Weak Dirac Theorem** (explicit exponent `2 ^ (-34)`): for every finite non-collinear
point set `𝒳 ⊆ EuclideanSpace ℝ (Fin 2)`, some point `x ∈ 𝒳` lies on at least
`2 ^ (-34) * 𝒳.card` spanned lines of `𝒳`. -/
theorem exists_two_pow_neg_34_mul_card_le_incidentLineCount
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ x ∈ 𝒳, (2 : ℝ) ^ (-34 : ℤ) * (𝒳.card : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  set n : ℕ := 𝒳.card
  have h𝒳_ne : 𝒳.Nonempty := nonempty_of_not_collinear hnc
  have hval34 : ((2 : ℝ) ^ (-34 : ℤ)) = 1 / 17179869184 := by norm_num
  by_cases hn_small : n ≤ 1024
  · obtain ⟨x, hx⟩ := h𝒳_ne
    have h2 : (2 : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) :=
      Nat.cast_le.mpr (two_le_incidentLineCount_of_not_collinear hnc hx)
    have hn_r : (n : ℝ) ≤ 1024 := Nat.cast_le.mpr hn_small
    exact ⟨x, hx, by rw [hval34]; linarith⟩
  · push Not at hn_small
    by_cases hrich : ∃ ℓ ∈ spannedLines ℝ 𝒳,
        (n : ℝ) / 512 ≤ (Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ) : ℝ)
    · obtain ⟨ℓ, hℓ, hℓ_rich⟩ := hrich
      have hline : ℓ.IsAffineLine := isAffineLine_of_mem_spannedLines hℓ
      obtain ⟨q, hq𝒳, hqℓ⟩ := Set.not_subset.mp
        (fun hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ ↦
          hnc (hline.collinear.subset hsub))
      have hfan : (Set.ncard ((𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∩ ℓ) : ℝ) ≤
          (incidentLineCount ℝ 𝒳 q : ℝ) :=
        Nat.cast_le.mpr (hline.ncard_inter_le_incidentLineCount hq𝒳 hqℓ)
      exact ⟨q, hq𝒳, by rw [hval34]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]⟩
    · push Not at hrich
      have hL_card := two_pow_neg_35_mul_sq_le_card_spannedLines hn_small hrich
      have h2L : 2 * ((spannedLines ℝ 𝒳).card : ℝ) ≤ ∑ x ∈ 𝒳, (incidentLineCount ℝ 𝒳 x : ℝ) := by
        exact_mod_cast two_mul_card_spannedLines_le_sum_incidentLineCount ℝ 𝒳
      have hsum_deg :
          (2 : ℝ) ^ (-34 : ℤ) * (n : ℝ) ^ 2 ≤ ∑ x ∈ 𝒳, (incidentLineCount ℝ 𝒳 x : ℝ) := by
        calc (2 : ℝ) ^ (-34 : ℤ) * (n : ℝ) ^ 2
            = 2 * ((2 : ℝ) ^ (-35 : ℤ) * (n : ℝ) ^ 2) := by norm_num; ring
          _ ≤ 2 * ((spannedLines ℝ 𝒳).card : ℝ) := mul_le_mul_of_nonneg_left hL_card (by positivity)
          _ ≤ ∑ x ∈ 𝒳, (incidentLineCount ℝ 𝒳 x : ℝ) := h2L
      by_contra hall; push Not at hall
      have hsum_lt := Finset.sum_lt_sum_of_nonempty h𝒳_ne hall
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      linarith [show (n : ℝ) * ((2 : ℝ) ^ (-34 : ℤ) * (n : ℝ)) =
        (2 : ℝ) ^ (-34 : ℤ) * (n : ℝ) ^ 2 by ring]

/-- **Beck's Weak Dirac Theorem** (existential absolute-constant form): there exists an absolute
constant `c > 0` such that every finite non-collinear point set `𝒳 ⊆ EuclideanSpace ℝ (Fin 2)`
contains a point incident with at least `c * 𝒳.card` spanned lines of `𝒳`. -/
theorem exists_const_mul_card_le_incidentLineCount :
    ∃ c : ℝ, 0 < c ∧ ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ x ∈ 𝒳, c * (𝒳.card : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) :=
  ⟨(2 : ℝ) ^ (-34 : ℤ), by positivity,
    fun _ hnc ↦ exists_two_pow_neg_34_mul_card_le_incidentLineCount hnc⟩

/-- Coordinate-free two-dimensional real affine version of Beck's Weak Dirac theorem: on any real
affine space `E` whose direction space `V` has `Module.finrank ℝ V = 2`, every finite
non-collinear point set `𝒳` contains a point incident with at least `2 ^ (-34) * 𝒳.card` spanned
lines of `𝒳`. -/
theorem exists_two_pow_neg_34_mul_card_le_incidentLineCount_of_finrank_two
    {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V E]
    (hdim : Module.finrank ℝ V = 2) {𝒳 : Finset E} (hnc : ¬ Collinear ℝ (𝒳 : Set E)) :
    ∃ x ∈ 𝒳, (2 : ℝ) ^ (-34 : ℤ) * (𝒳.card : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  let f := affineEquivEuclideanPlane E hdim
  let 𝒳' := 𝒳.map f.toEquiv.toEmbedding
  have hnc' : ¬ Collinear ℝ (𝒳' : Set (EuclideanSpace ℝ (Fin 2))) := by
    simpa [𝒳', Finset.coe_map, collinear_image_affineEquiv_iff] using hnc
  obtain ⟨y, hy, hbound⟩ := exists_two_pow_neg_34_mul_card_le_incidentLineCount hnc'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  exact ⟨x, hx, by simpa [𝒳', Finset.card_map, incidentLineCount_map_affineEquiv] using hbound⟩

end WeakDirac

/-! ### 4. Strong Dirac and Klee–Wagon Open Conjectures -/

section DiracConjectures

/-- **Strong Dirac Conjecture** (Brass–Moser–Pach): there exists a constant `c > 0` such that
every finite non-collinear point set `𝒳 ⊆ EuclideanSpace ℝ (Fin 2)` contains a point `x ∈ 𝒳`
incident with at least `⌈𝒳.card / 2⌉₊ - c` spanned lines of `𝒳`. -/
def StrongDiracConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
    ∃ x ∈ 𝒳, (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) - c ≤ (incidentLineCount ℝ 𝒳 x : ℝ)

theorem strongDiracConjecture_def :
    StrongDiracConjecture =
      (∃ c : ℝ, 0 < c ∧ ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
        ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
        ∃ x ∈ 𝒳, (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) - c ≤ (incidentLineCount ℝ 𝒳 x : ℝ)) := rfl

@[simp, grind =]
theorem strongDiracConjecture_iff :
    StrongDiracConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
        ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
        ∃ x ∈ 𝒳, (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) - c ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := Iff.rfl

/-- **Klee–Wagon Conjecture**: every finite non-collinear point set
`𝒳 ⊆ EuclideanSpace ℝ (Fin 2)` satisfies `⌈𝒳.card / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳`. -/
def KleeWagonConjecture : Prop :=
  ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
    ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
    ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳

theorem kleeWagonConjecture_def :
    KleeWagonConjecture =
      (∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
        ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
        ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳) := rfl

@[simp, grind =]
theorem kleeWagonConjecture_iff :
    KleeWagonConjecture ↔
      ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
        ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
        ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳 := Iff.rfl

end DiracConjectures

/-! ### 5. Base Cases, 2D Affine Invariance, and Conditional Implications -/

section BaseCasesAndRelations

section ArbitraryDivisionRing

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Unconditional small-cardinality base case for Motzkin's ordinary-point problem: every finite
non-collinear point set `𝒳` with `𝒳.card ≤ 4` over a division ring `K` contains an ordinary
point. -/
theorem exists_isOrdinaryPoint_of_card_le_four {𝒳 : Finset E}
    (hnc : ¬ Collinear K (𝒳 : Set E)) (hcard : 𝒳.card ≤ 4) : ∃ x, IsOrdinaryPoint K 𝒳 x := by
  rw [exists_isOrdinaryPoint_iff_of_not_collinear hnc]
  have hceil : ⌈(𝒳.card : ℝ) / 2⌉₊ ≤ 2 := by
    rw [Nat.ceil_le]; linarith [show (𝒳.card : ℝ) ≤ 4 from Nat.cast_le.mpr hcard]
  exact hceil.trans (two_le_maxIncidentLines_of_not_collinear hnc)

/-- Unconditional small-cardinality base case for the Klee–Wagon bound: every finite non-collinear
point set `𝒳` with `𝒳.card ≤ 6` over a division ring `K` satisfies
`⌈𝒳.card / 3⌉₊ ≤ maxIncidentLines K 𝒳`. -/
theorem ceil_card_div_three_le_maxIncidentLines_of_card_le_six {𝒳 : Finset E}
    (hnc : ¬ Collinear K (𝒳 : Set E)) (hcard : 𝒳.card ≤ 6) :
    ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ maxIncidentLines K 𝒳 := by
  have hceil : ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ 2 := by
    rw [Nat.ceil_le]; linarith [show (𝒳.card : ℝ) ≤ 6 from Nat.cast_le.mpr hcard]
  exact hceil.trans (two_le_maxIncidentLines_of_not_collinear hnc)

end ArbitraryDivisionRing

private lemma strongDirac_transport {V₁ E₁ V₂ E₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ E₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ E₂] (f : E₁ ≃ᵃ[ℝ] E₂) {c : ℝ}
    (H : ∀ 𝒳' : Finset E₂, ¬ Collinear ℝ (𝒳' : Set E₂) →
      ∃ y ∈ 𝒳', (⌈(𝒳'.card : ℝ) / 2⌉₊ : ℝ) - c ≤ (incidentLineCount ℝ 𝒳' y : ℝ))
    {𝒳 : Finset E₁} (hnc : ¬ Collinear ℝ (𝒳 : Set E₁)) :
    ∃ x ∈ 𝒳, (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) - c ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  let 𝒳' := 𝒳.map f.toEquiv.toEmbedding
  have hnc' : ¬ Collinear ℝ (𝒳' : Set E₂) := by
    simpa [𝒳', Finset.coe_map, collinear_image_affineEquiv_iff] using hnc
  obtain ⟨y, hy, hbound⟩ := H 𝒳' hnc'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  exact ⟨x, hx, by simpa [𝒳', Finset.card_map, incidentLineCount_map_affineEquiv] using hbound⟩

private lemma kleeWagon_transport {V₁ E₁ V₂ E₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ E₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ E₂] (f : E₁ ≃ᵃ[ℝ] E₂)
    (H : ∀ 𝒳' : Finset E₂, ¬ Collinear ℝ (𝒳' : Set E₂) →
      ⌈(𝒳'.card : ℝ) / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳')
    {𝒳 : Finset E₁} (hnc : ¬ Collinear ℝ (𝒳 : Set E₁)) :
    ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳 := by
  let 𝒳' := 𝒳.map f.toEquiv.toEmbedding
  have hnc' : ¬ Collinear ℝ (𝒳' : Set E₂) := by
    simpa [𝒳', Finset.coe_map, collinear_image_affineEquiv_iff] using hnc
  simpa [𝒳', Finset.card_map, maxIncidentLines_map_affineEquiv] using H 𝒳' hnc'

/-- Two-dimensional real affine invariance of `StrongDiracConjecture`: `StrongDiracConjecture`
holds on `EuclideanSpace ℝ (Fin 2)` if and only if it holds on any real affine space `E` whose
direction space `V` satisfies `Module.finrank ℝ V = 2`. -/
theorem strongDiracConjecture_of_finrank_two_iff {V E : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V E] (hdim : Module.finrank ℝ V = 2) :
    StrongDiracConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∀ 𝒳 : Finset E, ¬ Collinear ℝ (𝒳 : Set E) →
        ∃ x ∈ 𝒳, (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) - c ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  let f := affineEquivEuclideanPlane E hdim
  rw [strongDiracConjecture_iff]
  exact ⟨fun ⟨c, hc, H⟩ ↦ ⟨c, hc, fun _ hnc ↦ strongDirac_transport f H hnc⟩,
    fun ⟨c, hc, H⟩ ↦ ⟨c, hc, fun _ hnc ↦ strongDirac_transport f.symm H hnc⟩⟩

/-- Two-dimensional real affine invariance of `KleeWagonConjecture`: `KleeWagonConjecture` holds
on `EuclideanSpace ℝ (Fin 2)` if and only if it holds on any real affine space `E` whose direction
space `V` satisfies `Module.finrank ℝ V = 2`. -/
theorem kleeWagonConjecture_of_finrank_two_iff {V E : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V E] (hdim : Module.finrank ℝ V = 2) :
    KleeWagonConjecture ↔
      ∀ 𝒳 : Finset E, ¬ Collinear ℝ (𝒳 : Set E) → ⌈(𝒳.card : ℝ) / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳 := by
  let f := affineEquivEuclideanPlane E hdim
  rw [kleeWagonConjecture_iff]
  exact ⟨fun H _ hnc ↦ kleeWagon_transport f H hnc,
    fun H _ hnc ↦ kleeWagon_transport f.symm H hnc⟩

/-- Direct elementary deduction (independent of Szemerédi–Trotter) of a linear incident-line lower
bound with explicit constant `1 / (4 * (⌈c₀⌉₊ + 1))` from a Strong Dirac bound with additive
deficit `c₀ > 0`. -/
theorem inv_four_mul_ceil_add_one_mul_card_le_incidentLineCount {c₀ : ℝ}
    (hc₀ : ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ x ∈ 𝒳, (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) - c₀ ≤ (incidentLineCount ℝ 𝒳 x : ℝ))
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ x ∈ 𝒳,
      (1 / (4 * ((⌈c₀⌉₊ : ℝ) + 1))) * (𝒳.card : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  set M : ℝ := 4 * ((⌈c₀⌉₊ : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  by_cases hsmall : (𝒳.card : ℝ) < M
  · obtain ⟨x, hx⟩ := nonempty_of_not_collinear hnc
    have h2 : (2 : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) :=
      Nat.cast_le.mpr (two_le_incidentLineCount_of_not_collinear hnc hx)
    have hlt1 : (1 / M) * (𝒳.card : ℝ) < 1 := by
      rw [one_div, inv_mul_lt_iff₀ hM_pos, mul_one]; exact hsmall
    exact ⟨x, hx, by linarith⟩
  · push Not at hsmall
    obtain ⟨x, hx, hbound⟩ := hc₀ 𝒳 hnc
    have hceil_n : (𝒳.card : ℝ) / 2 ≤ (⌈(𝒳.card : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hceil_c : c₀ ≤ (⌈c₀⌉₊ : ℝ) := Nat.le_ceil c₀
    have hc_quarter : c₀ ≤ (𝒳.card : ℝ) / 4 := by linarith
    have hM_ge_four : (4 : ℝ) ≤ M := by linarith [show (0 : ℝ) ≤ (⌈c₀⌉₊ : ℝ) by positivity]
    have hdiv_le : (1 / M) * (𝒳.card : ℝ) ≤ (1 / 4 : ℝ) * (𝒳.card : ℝ) :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hM_ge_four)
        (Nat.cast_nonneg _)
    exact ⟨x, hx, by linarith⟩

/-- Direct conditional implication from `StrongDiracConjecture` to the linear incident-line lower
bound (proved directly via constant `1 / (4 * (⌈c₀⌉₊ + 1))` without invoking Szemerédi–Trotter). -/
theorem exists_const_mul_card_le_of_strongDiracConjecture (h : StrongDiracConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∀ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ x ∈ 𝒳, c * (𝒳.card : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  obtain ⟨c₀, -, hc₀⟩ := h
  exact ⟨1 / (4 * ((⌈c₀⌉₊ : ℝ) + 1)), by positivity,
    fun _ hnc ↦ inv_four_mul_ceil_add_one_mul_card_le_incidentLineCount hc₀ hnc⟩

/-- Conditional implication from `KleeWagonConjecture` to the linear incident-line lower bound
with constant `1 / 3`. -/
theorem one_third_mul_card_le_of_kleeWagonConjecture (h : KleeWagonConjecture)
    {𝒳 : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ x ∈ 𝒳, (1 / 3 : ℝ) * (𝒳.card : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := by
  obtain ⟨x, hx, hle⟩ := (le_maxIncidentLines_iff (nonempty_of_not_collinear hnc)).mp (h 𝒳 hnc)
  have hceil : (𝒳.card : ℝ) / 3 ≤ (⌈(𝒳.card : ℝ) / 3⌉₊ : ℝ) := Nat.le_ceil _
  have hcast : (⌈(𝒳.card : ℝ) / 3⌉₊ : ℝ) ≤ (incidentLineCount ℝ 𝒳 x : ℝ) := Nat.cast_le.mpr hle
  exact ⟨x, hx, by linarith⟩

end BaseCasesAndRelations

/-! ### 6. Necessity of Non-Collinearity -/

section CollinearSharpness

/-- For every `n ≥ 2`, there exists an `n`-point collinear set `𝒳 ⊆ EuclideanSpace ℝ (Fin 2)`
satisfying `maxIncidentLines ℝ 𝒳 = 1`. -/
theorem exists_collinear_card_eq_maxIncidentLines_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      𝒳.card = n ∧ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        maxIncidentLines ℝ 𝒳 = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have h0e₀ : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  let emb : ℕ ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun k ↦ (k : ℝ) • e₀, fun j k h ↦ Nat.cast_injective
      (by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0 : (j : ℝ) = (k : ℝ))⟩
  let 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range n).map emb
  have hcard : 𝒳.card = n := by rw [Finset.card_map, Finset.card_range]
  let ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := line[ℝ, 0, e₀]
  have hℓ : ℓ.IsAffineLine := isAffineLine_affineSpan_pair h0e₀
  have hsub : (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ := by
    intro p hp; obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hp)
    have hmem : AffineMap.lineMap (0 : EuclideanSpace ℝ (Fin 2)) e₀ (k : ℝ) ∈ ℓ :=
      AffineMap.lineMap_mem_affineSpan_pair (k : ℝ) 0 e₀
    change (k : ℝ) • e₀ ∈ ℓ; simpa [AffineMap.lineMap_apply_module] using hmem
  exact ⟨𝒳, hcard, hℓ.collinear.subset hsub,
    maxIncidentLines_eq_one_of_subset_isAffineLine hsub hℓ (by omega)⟩

/-- Without `¬ Collinear`, no linear lower bound `c * 𝒳.card ≤ maxIncidentLines ℝ 𝒳` (`c > 0`)
can hold across all finite planar sets of size `≥ 2`. -/
theorem exists_collinear_lt_const_mul_card {c : ℝ} (hc : 0 < c) :
    ∃ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      2 ≤ 𝒳.card ∧ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (maxIncidentLines ℝ 𝒳 : ℝ) < c * (𝒳.card : ℝ) := by
  let n : ℕ := max 2 (⌊1 / c⌋₊ + 1)
  obtain ⟨𝒳, hcard, hcol, hmax⟩ :=
    exists_collinear_card_eq_maxIncidentLines_eq_one (n := n) (le_max_left _ _)
  have hn_ge : ((⌊1 / c⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (le_max_right 2 (⌊1 / c⌋₊ + 1))
  push_cast at hn_ge
  have hgt_one : (1 : ℝ) < c * (n : ℝ) := by
    have := (div_lt_iff₀ hc).mp ((Nat.lt_floor_add_one (1 / c)).trans_le hn_ge); linarith
  exact ⟨𝒳, hcard ▸ le_max_left _ _, hcol, by rw [hmax, hcard, Nat.cast_one]; exact hgt_one⟩

/-- Without `¬ Collinear`, the Klee–Wagon bound `⌈𝒳.card / 3⌉₊ ≤ maxIncidentLines ℝ 𝒳` fails for
every cardinality `n ≥ 4`. -/
theorem exists_collinear_maxIncidentLines_lt_ceil_div_three {n : ℕ} (hn : 4 ≤ n) :
    ∃ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      𝒳.card = n ∧ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        maxIncidentLines ℝ 𝒳 < ⌈(𝒳.card : ℝ) / 3⌉₊ := by
  obtain ⟨𝒳, hcard, hcol, hmax⟩ :=
    exists_collinear_card_eq_maxIncidentLines_eq_one (by omega : 2 ≤ n)
  have hceil : 2 ≤ ⌈(n : ℝ) / 3⌉₊ := by
    by_contra hlt; have hle1 : ⌈(n : ℝ) / 3⌉₊ ≤ 1 := by omega
    have hle_r : (n : ℝ) / 3 ≤ (1 : ℝ) := by exact_mod_cast Nat.ceil_le.mp hle1
    linarith [show (4 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  exact ⟨𝒳, hcard, hcol, by rw [hmax, hcard]; omega⟩

/-- Without `¬ Collinear`, Motzkin's ordinary-point bound `⌈𝒳.card / 2⌉₊ ≤ maxIncidentLines ℝ 𝒳`
fails for every cardinality `n ≥ 3`. -/
theorem exists_collinear_maxIncidentLines_lt_ceil_div_two {n : ℕ} (hn : 3 ≤ n) :
    ∃ 𝒳 : Finset (EuclideanSpace ℝ (Fin 2)),
      𝒳.card = n ∧ Collinear ℝ (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) ∧
        maxIncidentLines ℝ 𝒳 < ⌈(𝒳.card : ℝ) / 2⌉₊ := by
  obtain ⟨𝒳, hcard, hcol, hmax⟩ :=
    exists_collinear_card_eq_maxIncidentLines_eq_one (by omega : 2 ≤ n)
  have hceil : 2 ≤ ⌈(n : ℝ) / 2⌉₊ := by
    by_contra hlt; have hle1 : ⌈(n : ℝ) / 2⌉₊ ≤ 1 := by omega
    have hle_r : (n : ℝ) / 2 ≤ (1 : ℝ) := by exact_mod_cast Nat.ceil_le.mp hle1
    linarith [show (3 : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
  exact ⟨𝒳, hcard, hcol, by rw [hmax, hcard]; omega⟩

end CollinearSharpness

end AffineSubspace
