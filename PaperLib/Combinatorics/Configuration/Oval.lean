/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Configuration.AffinePlane

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Ovals (Arcs), Tangent and Secant Lines, and the Bose–Qvist Bound

This module develops ovals (also called arcs — point sets with no three collinear points),
tangent, secant, and exterior lines, complete ovals, and the Bose–Qvist cardinality bound and
tangent-counting theory in finite projective planes on canonical `Configuration` carriers `(P, L)`
with `[Membership P L]` and `[ProjectivePlane P L]`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Configuration.IsOval`: point set containing no three distinct collinear points.
- `Configuration.IsTangentLine`, `Configuration.IsSecantLine`, `Configuration.IsExteriorLine`:
  line incidence classifications relative to a point set `O`.
- `Configuration.IsCompleteOval`: oval that is maximal under inclusion.
- `Configuration.stdFrameOval`: standard projective frame `{[1:0:0], [0:1:0], [0:0:1], [1:1:1]}`
  in `ℙ K (Fin 3 → K)`.

## Main results

- `Configuration.isOval_iff_ncard_inter_le_two`: finite characterization `|O ∩ l| ≤ 2`.
- `Configuration.isExteriorLine_or_isTangentLine_or_isSecantLine`,
  `Configuration.IsOval.existsUnique_mem_ne_of_isSecantLine`, `Configuration.Iso.isOval_iff`,
  `Configuration.Iso.isCompleteOval_iff`: line trichotomy, secant uniqueness, and incidence
  isomorphism invariance.
- `Configuration.ProjectivePlane.ncard_tangentLines_through_point`: in a finite projective plane of
  order `q`, the number of tangent lines to an oval `O` through `p ∈ O` equals `q + 2 - O.ncard`.
- `Configuration.ProjectivePlane.ncard_le_order_add_two_of_isOval`,
  `Configuration.ProjectivePlane.isSecantLine_of_isOval_ncard_eq_add_two`,
  `Configuration.ProjectivePlane.even_order_of_isOval_ncard_eq_add_two`,
  `Configuration.ProjectivePlane.ncard_le_order_add_one_of_isOval_of_odd`,
  `Configuration.ProjectivePlane.ncard_le_of_isOval`: Bose–Qvist oval size bounds (`≤ q + 2` for
  even `q`, `≤ q + 1` for odd `q`) and parity obstruction for hyperovals (`O.ncard = q + 2`).
- `Configuration.ProjectivePlane.isCompleteOval_of_isOval_ncard_eq_add_one_of_odd`,
  `Configuration.ProjectivePlane.isCompleteOval_of_isOval_ncard_eq_add_two`,
  `Configuration.ProjectivePlane.existsUnique_tangentLine_of_isOval_ncard_eq_add_one`,
  `Configuration.ProjectivePlane.existsUnique_secant_point_of_ne_tangent`: completeness at the
  Bose–Qvist bounds and unique tangent / unique second-intersection properties for `(q + 1)`-ovals.
- `Configuration.order_ofField_eq_card`, `Configuration.stdFrameOval_zmodTwo`,
  `Configuration.stdFrameOval_zmodThree`, `Configuration.not_isOval_stdLineAtInfinity_zmodTwo`:
  order of `PG₂(K)` and concrete sharpness / negative witnesses in `PG₂(ZMod 2)` and
  `PG₂(ZMod 3)`.

## References

* R. C. Bose, *On the Construction of Balanced Incomplete Block Designs*, Annals of Eugenics **9**
  (1939), 353–399, `doi:10.1111/j.1469-1809.1939.tb02219.x`.
* M. Hall, *Projective Planes*, Transactions of the American Mathematical Society **54** (1943),
  229–277, `doi:10.1090/s0002-9947-1943-0008892-4`.
* B. Segre, *Ovals in a Finite Projective Plane*, Canadian Journal of Mathematics **7** (1955),
  414–416, `doi:10.4153/cjm-1955-045-x`.
* P. Dembowski, *Finite Geometries*, Ergebnisse der Mathematik und ihrer Grenzgebiete **44**,
  Springer, 1968, `doi:10.1007/978-3-642-62012-6`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* Patrick J. Browne, Steven T. Dougherty, Padraig Ó Catháin, *Segre's theorem on ovals in
  Desarguesian projective planes*, arXiv:2301.05171 (2023) (source licensed under CC BY 4.0).

## Tags

oval, arc, hyperoval, projective plane, Bose–Qvist bound
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Configuration

/-! ### Ovals, tangent, secant, exterior lines, and complete ovals -/

section BasicDefs

variable {P L : Type*} [Membership P L]

variable (L) in
/-- A set of points `O : Set P` in an incidence configuration `(P, L)` is an *oval* (or *arc*) if
no three distinct points of `O` are collinear. -/
@[expose] def IsOval (O : Set P) : Prop :=
  ∀ l : L, ∀ p₁ ∈ O, ∀ p₂ ∈ O, ∀ p₃ ∈ O,
    p₁ ∈ l → p₂ ∈ l → p₃ ∈ l → p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃

variable (L) in
/-- Definitional unfolding of `Configuration.IsOval`. -/
lemma isOval_def (O : Set P) :
    IsOval L O = (∀ l : L, ∀ p₁ ∈ O, ∀ p₂ ∈ O, ∀ p₃ ∈ O,
      p₁ ∈ l → p₂ ∈ l → p₃ ∈ l → p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) := rfl

/-- Explicit characterization of `Configuration.IsOval`. -/
lemma isOval_iff {O : Set P} :
    IsOval L O ↔ ∀ l : L, ∀ p₁ ∈ O, ∀ p₂ ∈ O, ∀ p₃ ∈ O,
      p₁ ∈ l → p₂ ∈ l → p₃ ∈ l → p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := Iff.rfl

/-- The empty point set is an oval. -/
lemma isOval_empty : IsOval L (∅ : Set P) := by
  simp [isOval_iff]

/-- Every singleton point set is an oval. -/
lemma isOval_singleton (p : P) : IsOval L ({p} : Set P) := by
  simp [isOval_iff]

/-- Every two-point set is an oval. -/
lemma isOval_pair (p q : P) : IsOval L ({p, q} : Set P) := by
  intro l p₁ hp₁ p₂ hp₂ p₃ hp₃ _ _ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂ hp₃
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;> simp

/-- Any subset of an oval is an oval. -/
lemma IsOval.mono {O₁ O₂ : Set P} (hsub : O₁ ⊆ O₂) (hO₂ : IsOval L O₂) : IsOval L O₁ :=
  fun l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃ ↦
    hO₂ l p₁ (hsub hp₁) p₂ (hsub hp₂) p₃ (hsub hp₃) hl₁ hl₂ hl₃

/-- A finite point set `O` is an oval if and only if every line meets `O` in at most `2` points. -/
theorem isOval_iff_ncard_inter_le_two {O : Set P} (hfin : O.Finite := by toFinite_tac) :
    IsOval L O ↔ ∀ l : L, (O ∩ {p | p ∈ l}).ncard ≤ 2 := by
  refine ⟨fun hO l ↦ ?_, fun hcard l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃ ↦ ?_⟩
  · have hfl : (O ∩ {p | p ∈ l}).Finite := hfin.inter_of_left _
    by_contra hgt
    have h3 : 3 ≤ (O ∩ {p | p ∈ l}).ncard := by omega
    obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_card_eq h3
    have hfin_t : t.Finite := hfl.subset ht_sub
    obtain ⟨p₁, hp₁t⟩ : t.Nonempty := by
      rw [← Set.ncard_pos hfin_t]; omega
    have hcard1 : (t \ {p₁}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem hp₁t, ht_card]
    obtain ⟨p₂, p₃, hne23, hdiff⟩ := Set.ncard_eq_two.mp hcard1
    have hp₂d : p₂ ∈ t \ {p₁} := by rw [hdiff]; simp
    have hp₃d : p₃ ∈ t \ {p₁} := by rw [hdiff]; simp
    have hne12 : p₁ ≠ p₂ := Ne.symm hp₂d.2
    have hne13 : p₁ ≠ p₃ := Ne.symm hp₃d.2
    have hm₁ := ht_sub hp₁t
    have hm₂ := ht_sub hp₂d.1
    have hm₃ := ht_sub hp₃d.1
    rcases hO l p₁ hm₁.1 p₂ hm₂.1 p₃ hm₃.1 hm₁.2 hm₂.2 hm₃.2 with h | h | h
    · exact hne12 h
    · exact hne13 h
    · exact hne23 h
  · by_contra hne
    push Not at hne
    rcases hne with ⟨h12, h13, h23⟩
    have hsub : ({p₁, p₂, p₃} : Set P) ⊆ O ∩ {p | p ∈ l} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hp₁, hl₁⟩
      · exact ⟨hp₂, hl₂⟩
      · exact ⟨hp₃, hl₃⟩
    have hcard3 : ({p₁, p₂, p₃} : Set P).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
        Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (hfin.inter_of_left _)
    have hle2 := hcard l
    omega

/-- A line `l : L` is a *tangent line* to a point set `O : Set P` if `l` meets `O` in a unique
point. -/
@[expose] def IsTangentLine (O : Set P) (l : L) : Prop :=
  ∃! p : P, p ∈ O ∧ p ∈ l

/-- Definitional unfolding of `Configuration.IsTangentLine`. -/
lemma isTangentLine_def (O : Set P) (l : L) :
    IsTangentLine O l = (∃! p : P, p ∈ O ∧ p ∈ l) := rfl

/-- Explicit characterization of `Configuration.IsTangentLine`. -/
lemma isTangentLine_iff {O : Set P} {l : L} :
    IsTangentLine O l ↔ ∃! p : P, p ∈ O ∧ p ∈ l := Iff.rfl

/-- A line through a point `p ∈ O` is tangent to `O` if and only if no other point of `O` lies on
`l`. -/
lemma isTangentLine_of_mem_iff {O : Set P} {p : P} {l : L} (hpO : p ∈ O) (hpl : p ∈ l) :
    IsTangentLine O l ↔ ∀ r ∈ O, r ∈ l → r = p := by
  refine ⟨fun ⟨_, _, huniq⟩ r hrO hrl ↦ ?_,
    fun h ↦ ⟨p, ⟨hpO, hpl⟩, fun r ⟨hrO, hrl⟩ ↦ h r hrO hrl⟩⟩
  rw [huniq r ⟨hrO, hrl⟩, ← huniq p ⟨hpO, hpl⟩]

/-- A line `l : L` is a *secant line* to a point set `O : Set P` if `l` contains at least two
distinct points of `O`. -/
@[expose] def IsSecantLine (O : Set P) (l : L) : Prop :=
  ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ O ∧ p₂ ∈ O ∧ p₁ ∈ l ∧ p₂ ∈ l

/-- Definitional unfolding of `Configuration.IsSecantLine`. -/
lemma isSecantLine_def (O : Set P) (l : L) :
    IsSecantLine O l = (∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ O ∧ p₂ ∈ O ∧ p₁ ∈ l ∧ p₂ ∈ l) := rfl

/-- Explicit characterization of `Configuration.IsSecantLine`. -/
lemma isSecantLine_iff {O : Set P} {l : L} :
    IsSecantLine O l ↔ ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ p₁ ∈ O ∧ p₂ ∈ O ∧ p₁ ∈ l ∧ p₂ ∈ l := Iff.rfl

/-- A line `l : L` is an *exterior line* (passant) to a point set `O : Set P` if `l` contains no
point of `O`. -/
@[expose] def IsExteriorLine (O : Set P) (l : L) : Prop :=
  ∀ p ∈ O, p ∉ l

/-- Definitional unfolding of `Configuration.IsExteriorLine`. -/
lemma isExteriorLine_def (O : Set P) (l : L) :
    IsExteriorLine O l = (∀ p ∈ O, p ∉ l) := rfl

/-- Explicit characterization of `Configuration.IsExteriorLine`. -/
lemma isExteriorLine_iff {O : Set P} {l : L} :
    IsExteriorLine O l ↔ ∀ p ∈ O, p ∉ l := Iff.rfl

/-- Every line is either exterior, tangent, or secant to a point set `O`. -/
theorem isExteriorLine_or_isTangentLine_or_isSecantLine (O : Set P) (l : L) :
    IsExteriorLine O l ∨ IsTangentLine O l ∨ IsSecantLine O l := by
  by_cases hext : IsExteriorLine O l
  · exact Or.inl hext
  · rw [isExteriorLine_iff] at hext
    push Not at hext
    obtain ⟨p, hpO, hpl⟩ := hext
    by_cases htan : IsTangentLine O l
    · exact Or.inr (Or.inl htan)
    · rw [isTangentLine_of_mem_iff hpO hpl] at htan
      push Not at htan
      obtain ⟨r, hrO, hrl, hne⟩ := htan
      exact Or.inr (Or.inr ⟨p, r, hne.symm, hpO, hrO, hpl, hrl⟩)

/-- A line through a point `p ∈ O` is a secant line if and only if it is not a tangent line. -/
lemma isSecantLine_of_mem_iff_not_isTangentLine {O : Set P} {p : P} {l : L}
    (hpO : p ∈ O) (hpl : p ∈ l) : IsSecantLine O l ↔ ¬ IsTangentLine O l := by
  rw [isSecantLine_iff, isTangentLine_of_mem_iff hpO hpl]
  push Not
  refine ⟨fun ⟨p₁, p₂, hne, hp₁O, hp₂O, hp₁l, hp₂l⟩ ↦ ?_,
    fun ⟨r, hrO, hrl, hrne⟩ ↦ ⟨p, r, hrne.symm, hpO, hrO, hpl, hrl⟩⟩
  by_cases h1 : p₁ = p
  · exact ⟨p₂, hp₂O, hp₂l, fun h2 ↦ hne (h1.trans h2.symm)⟩
  · exact ⟨p₁, hp₁O, hp₁l, h1⟩

/-- A tangent line is not a secant line. -/
lemma IsTangentLine.not_isSecantLine {O : Set P} {l : L} (htan : IsTangentLine O l) :
    ¬ IsSecantLine O l := by
  rcases htan with ⟨p, ⟨hpO, hpl⟩, huniq⟩
  exact (isSecantLine_of_mem_iff_not_isTangentLine hpO hpl).not.mpr
    (not_not.mpr ⟨p, ⟨hpO, hpl⟩, huniq⟩)

/-- An exterior line is neither tangent nor secant. -/
lemma IsExteriorLine.not_isTangentLine_and_not_isSecantLine {O : Set P} {l : L}
    (h : IsExteriorLine O l) : ¬ IsTangentLine O l ∧ ¬ IsSecantLine O l :=
  ⟨fun ⟨p, ⟨hpO, hpl⟩, _⟩ ↦ h p hpO hpl, fun ⟨p₁, _, _, hp₁O, _, hp₁l, _⟩ ↦ h p₁ hp₁O hp₁l⟩

/-- Any secant line to an oval `O` through `p ∈ O` contains a unique point of `O` distinct from
`p`. -/
lemma IsOval.existsUnique_mem_ne_of_isSecantLine {O : Set P} {p : P} {l : L}
    (hO : IsOval L O) (hpO : p ∈ O) (hpl : p ∈ l) (hsec : IsSecantLine O l) :
    ∃! r : P, r ∈ O ∧ r ≠ p ∧ r ∈ l := by
  obtain ⟨r, hrO, hrl, hrne⟩ : ∃ r ∈ O, r ∈ l ∧ r ≠ p := by
    have hnt := (isSecantLine_of_mem_iff_not_isTangentLine hpO hpl).mp hsec
    rw [isTangentLine_of_mem_iff hpO hpl] at hnt
    push Not at hnt
    exact hnt
  refine ⟨r, ⟨hrO, hrne, hrl⟩, fun s ⟨hsO, hsne, hsl⟩ ↦ ?_⟩
  rcases hO l p hpO r hrO s hsO hpl hrl hsl with hpr | hps | hrs
  · exact absurd hpr.symm hrne
  · exact absurd hps.symm hsne
  · exact hrs.symm

variable (L) in
/-- A point set `O : Set P` is a *complete oval* (or *complete arc*) if it is an oval that is not
properly contained in any strictly larger oval. -/
@[expose] def IsCompleteOval (O : Set P) : Prop :=
  IsOval L O ∧ ∀ O' : Set P, O ⊆ O' → IsOval L O' → O' = O

variable (L) in
/-- Definitional unfolding of `Configuration.IsCompleteOval`. -/
lemma isCompleteOval_def (O : Set P) :
    IsCompleteOval L O = (IsOval L O ∧ ∀ O' : Set P, O ⊆ O' → IsOval L O' → O' = O) := rfl

/-- Explicit characterization of `Configuration.IsCompleteOval`. -/
lemma isCompleteOval_iff {O : Set P} :
    IsCompleteOval L O ↔ IsOval L O ∧ ∀ O' : Set P, O ⊆ O' → IsOval L O' → O' = O := Iff.rfl

end BasicDefs

/-! ### Incidence isomorphism invariance -/

section IsoInvariance

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]

/-- Incidence isomorphisms preserve and reflect ovals. -/
@[grind =] lemma Iso.isOval_iff (e : Iso P₁ L₁ P₂ L₂) {O : Set P₁} :
    IsOval L₂ (e.pointEquiv '' O) ↔ IsOval L₁ O := by
  simp only [Configuration.isOval_iff]
  refine ⟨fun h l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃ ↦ ?_,
    fun h l q₁ hq₁ q₂ hq₂ q₃ hq₃ hl₁ hl₂ hl₃ ↦ ?_⟩
  · have := h (e.lineEquiv l) (e.pointEquiv p₁) ⟨p₁, hp₁, rfl⟩
      (e.pointEquiv p₂) ⟨p₂, hp₂, rfl⟩ (e.pointEquiv p₃) ⟨p₃, hp₃, rfl⟩
      (e.mem_iff.mpr hl₁) (e.mem_iff.mpr hl₂) (e.mem_iff.mpr hl₃)
    simpa [e.pointEquiv.injective.eq_iff] using this
  · obtain ⟨p₁, hp₁, rfl⟩ := hq₁
    obtain ⟨p₂, hp₂, rfl⟩ := hq₂
    obtain ⟨p₃, hp₃, rfl⟩ := hq₃
    have := h (e.lineEquiv.symm l) p₁ hp₁ p₂ hp₂ p₃ hp₃
      (e.pointEquiv_mem_iff.mp hl₁) (e.pointEquiv_mem_iff.mp hl₂) (e.pointEquiv_mem_iff.mp hl₃)
    simpa [e.pointEquiv.injective.eq_iff] using this

/-- Incidence isomorphisms preserve and reflect tangent lines. -/
@[grind =] lemma Iso.isTangentLine_iff (e : Iso P₁ L₁ P₂ L₂) {O : Set P₁} {l : L₁} :
    IsTangentLine (e.pointEquiv '' O) (e.lineEquiv l) ↔ IsTangentLine O l := by
  simp only [Configuration.isTangentLine_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨q, ⟨⟨p, hpO, rfl⟩, hql⟩, huniq⟩
    refine ⟨p, ⟨hpO, e.mem_iff.mp hql⟩, fun r ⟨hrO, hrl⟩ ↦ ?_⟩
    exact e.pointEquiv.injective (huniq (e.pointEquiv r) ⟨⟨r, hrO, rfl⟩, e.mem_iff.mpr hrl⟩)
  · rcases h with ⟨p, ⟨hpO, hpl⟩, huniq⟩
    refine ⟨e.pointEquiv p, ⟨⟨p, hpO, rfl⟩, e.mem_iff.mpr hpl⟩, ?_⟩
    rintro q ⟨⟨r, hrO, rfl⟩, hrl⟩
    exact congrArg e.pointEquiv (huniq r ⟨hrO, e.mem_iff.mp hrl⟩)

/-- Incidence isomorphisms preserve and reflect secant lines. -/
@[grind =] lemma Iso.isSecantLine_iff (e : Iso P₁ L₁ P₂ L₂) {O : Set P₁} {l : L₁} :
    IsSecantLine (e.pointEquiv '' O) (e.lineEquiv l) ↔ IsSecantLine O l := by
  simp only [Configuration.isSecantLine_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨q₁, q₂, hne, ⟨p₁, hp₁O, rfl⟩, ⟨p₂, hp₂O, rfl⟩, h₁, h₂⟩
    exact ⟨p₁, p₂, fun heq ↦ hne (congrArg e.pointEquiv heq), hp₁O, hp₂O,
      e.mem_iff.mp h₁, e.mem_iff.mp h₂⟩
  · rcases h with ⟨p₁, p₂, hne, hp₁O, hp₂O, h₁, h₂⟩
    exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv.injective.ne hne,
      ⟨p₁, hp₁O, rfl⟩, ⟨p₂, hp₂O, rfl⟩, e.mem_iff.mpr h₁, e.mem_iff.mpr h₂⟩

/-- Incidence isomorphisms preserve and reflect exterior lines. -/
@[grind =] lemma Iso.isExteriorLine_iff (e : Iso P₁ L₁ P₂ L₂) {O : Set P₁} {l : L₁} :
    IsExteriorLine (e.pointEquiv '' O) (e.lineEquiv l) ↔ IsExteriorLine O l := by
  simp only [Configuration.isExteriorLine_iff]
  refine ⟨fun h p hpO hpl ↦ h (e.pointEquiv p) ⟨p, hpO, rfl⟩ (e.mem_iff.mpr hpl),
    fun h q hq hql ↦ ?_⟩
  rcases hq with ⟨p, hpO, rfl⟩
  exact h p hpO (e.mem_iff.mp hql)

/-- Incidence isomorphisms preserve and reflect complete ovals. -/
@[grind =] lemma Iso.isCompleteOval_iff (e : Iso P₁ L₁ P₂ L₂) {O : Set P₁} :
    IsCompleteOval L₂ (e.pointEquiv '' O) ↔ IsCompleteOval L₁ O := by
  simp only [Configuration.isCompleteOval_iff, e.isOval_iff]
  refine and_congr_right fun _ ↦ ⟨fun h O' hsub hO' ↦ ?_, fun h O₂ hsub hO₂ ↦ ?_⟩
  · have himg : e.pointEquiv '' O' = e.pointEquiv '' O :=
      h (e.pointEquiv '' O') (Set.image_mono hsub) (e.isOval_iff.mpr hO')
    exact e.pointEquiv.injective.image_injective himg
  · have hpre : e.pointEquiv.symm '' O₂ = O := by
      refine h (e.pointEquiv.symm '' O₂) ?_ ?_
      · intro p hp
        exact ⟨e.pointEquiv p, hsub ⟨p, hp, rfl⟩, e.pointEquiv.symm_apply_apply p⟩
      · exact (e.symm.isOval_iff (O := O₂)).mpr hO₂
    calc
      O₂ = e.pointEquiv '' (e.pointEquiv.symm '' O₂) := by
        ext q
        simp only [Set.mem_image]
        exact ⟨fun hq ↦ ⟨e.pointEquiv.symm q, ⟨q, hq, rfl⟩, e.pointEquiv.apply_symm_apply q⟩,
          fun ⟨_, ⟨r, hr, hre⟩, hq⟩ ↦ by simpa [← hq, ← hre] using hr⟩
      _ = e.pointEquiv '' O := by rw [hpre]

end IsoInvariance

/-! ### Bose–Qvist size bound and tangent counting in finite projective planes -/

namespace ProjectivePlane

section OvalBounds

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- Bijection between points of an oval `O` distinct from `p ∈ O` and secant lines to `O` through
`p`, sending `r ∈ O \ {p}` to the unique line joining `p` and `r`. -/
private noncomputable def secantThroughEquiv {O : Set P} {p : P}
    (hO : IsOval L O) (hpO : p ∈ O) :
    {r : P // r ∈ O ∧ r ≠ p} ≃ {l : L // p ∈ l ∧ IsSecantLine O l} where
  toFun r :=
    ⟨HasLines.mkLine r.property.2, (HasLines.mkLine_ax r.property.2).2,
      ⟨r.val, p, r.property.2, r.property.1, hpO, (HasLines.mkLine_ax r.property.2).1,
          (HasLines.mkLine_ax r.property.2).2⟩⟩
  invFun l :=
    let hex := hO.existsUnique_mem_ne_of_isSecantLine hpO l.property.1 l.property.2
    ⟨hex.choose, hex.choose_spec.1.1, hex.choose_spec.1.2.1⟩
  left_inv r := by
    apply Subtype.ext
    have hax := HasLines.mkLine_ax (L := L) r.property.2
    have hsec : IsSecantLine O (HasLines.mkLine r.property.2) :=
      ⟨r.val, p, r.property.2, r.property.1, hpO, hax.1, hax.2⟩
    have hex := hO.existsUnique_mem_ne_of_isSecantLine hpO hax.2 hsec
    have hch := hex.choose_spec.1
    rcases hO (HasLines.mkLine r.property.2) p hpO r.val r.property.1 hex.choose hch.1 hax.2 hax.1
        hch.2.2 with
      h | h | h
    · exact absurd h.symm r.property.2
    · exact absurd h.symm hch.2.1
    · exact h.symm
  right_inv l := by
    apply Subtype.ext
    have hex := hO.existsUnique_mem_ne_of_isSecantLine hpO l.property.1 l.property.2
    have hch := hex.choose_spec.1
    have hax := HasLines.mkLine_ax (L := L) hch.2.1
    exact PartialLinear.eq_of_ne_point hch.2.1 hax.1 hax.2 hch.2.2 l.property.1

/-- For an oval `O` and a point `p ∈ O` in a finite projective plane of order `q`, the sum of the
number of tangent lines through `p` and `O.ncard - 1` equals `q + 1`. -/
private lemma ncard_tangentLines_add_ncard_sdiff [Finite P] [Finite L] {O : Set P} {p : P}
    (hO : IsOval L O) (hpO : p ∈ O) :
    {l : L | p ∈ l ∧ IsTangentLine O l}.ncard + (O \ {p}).ncard = order P L + 1 := by
  have hsec_eq : {l : L | p ∈ l ∧ IsSecantLine O l}.ncard = (O \ {p}).ncard := by
    rw [Set.ncard_def, Set.ncard_def]
    exact congrArg ENat.toNat (ENat.card_congr (secantThroughEquiv hO hpO).symm)
  have hdisj : Disjoint {l : L | p ∈ l ∧ IsTangentLine O l} {l : L | p ∈ l ∧ IsSecantLine O l} := by
    rw [Set.disjoint_left]
    intro l htan hsec
    exact htan.2.not_isSecantLine hsec.2
  have hunion :
      {l : L | p ∈ l ∧ IsTangentLine O l} ∪ {l : L | p ∈ l ∧ IsSecantLine O l} =
        {l : L | p ∈ l} := by
    ext l
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hpl ↦ ?_⟩
    by_cases htan : IsTangentLine O l
    · exact Or.inl ⟨hpl, htan⟩
    · exact Or.inr ⟨hpl, (isSecantLine_of_mem_iff_not_isTangentLine hpO hpl).mpr htan⟩
  have htot : {l : L | p ∈ l}.ncard = order P L + 1 := by
    rw [← lineCount_eq L p, lineCount, Set.ncard_def, Set.encard_ofPred, ENat.card]
    rfl
  rw [← hsec_eq, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, htot]

/-- In a finite projective plane of order `q`, the number of tangent lines to an oval `O` passing
through a point `p ∈ O` equals `q + 2 - O.ncard`. -/
theorem ncard_tangentLines_through_point [Finite P] [Finite L] {O : Set P} {p : P}
    (hO : IsOval L O) (hpO : p ∈ O) :
    {l : L | p ∈ l ∧ IsTangentLine O l}.ncard = order P L + 2 - O.ncard := by
  have hsum := ncard_tangentLines_add_ncard_sdiff hO hpO
  have hsdiff : (O \ {p}).ncard = O.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpO
  have hpos : 0 < O.ncard := (Set.ncard_pos (Set.toFinite O)).mpr ⟨p, hpO⟩
  omega

/-- **Bose's bound (first half)**: every oval in a finite projective plane of order `q` has at most
`q + 2` points. -/
theorem ncard_le_order_add_two_of_isOval [Finite P] [Finite L] {O : Set P} (hO : IsOval L O) :
    O.ncard ≤ order P L + 2 := by
  by_cases hne : O.Nonempty
  · obtain ⟨p, hpO⟩ := hne
    have hsum := ncard_tangentLines_add_ncard_sdiff hO hpO
    have hsdiff : (O \ {p}).ncard = O.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hpO
    have hpos : 0 < O.ncard := (Set.ncard_pos (Set.toFinite O)).mpr ⟨p, hpO⟩
    omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    omega

/-- In a finite projective plane of order `q`, if an oval `O` has `q + 2` points (a hyperoval),
then every line meeting `O` is a secant line (i.e., `O` has no tangent lines). -/
theorem isSecantLine_of_isOval_ncard_eq_add_two [Finite P] [Finite L] {O : Set P} {p : P} {l : L}
    (hO : IsOval L O) (hcard : O.ncard = order P L + 2) (hpO : p ∈ O) (hpl : p ∈ l) :
    IsSecantLine O l := by
  have htan0 : {m : L | p ∈ m ∧ IsTangentLine O m}.ncard = 0 := by
    rw [ncard_tangentLines_through_point hO hpO, hcard]
    omega
  have hempty : {m : L | p ∈ m ∧ IsTangentLine O m} = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp htan0
  have hnot : ¬ IsTangentLine O l := fun htan ↦ by
    have hmem : l ∈ ({m : L | p ∈ m ∧ IsTangentLine O m} : Set L) := ⟨hpl, htan⟩
    rw [hempty] at hmem
    exact hmem
  exact (isSecantLine_of_mem_iff_not_isTangentLine hpO hpl).mpr hnot

/-- **Bose–Qvist parity theorem**: if a finite projective plane of order `q` admits an oval of size
`q + 2`, then `q` is even. -/
theorem even_order_of_isOval_ncard_eq_add_two [Finite P] [Finite L] {O : Set P}
    (hO : IsOval L O) (hcard : O.ncard = order P L + 2) : Even (order P L) := by
  -- Step 1: Exhibit an exterior point `x ∉ O` from `O.ncard = q + 2 < q² + q + 1 = Nat.card P`.
  have hne : O.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite O), hcard]
    omega
  obtain ⟨p₀, hp₀O⟩ := hne
  have hlt : O.ncard < Nat.card P := by
    classical
    cases nonempty_fintype P
    rw [Nat.card_eq_fintype_card, card_points P L, hcard]
    have h1 : 1 < order P L := one_lt_order P L
    nlinarith
  obtain ⟨x, hxO⟩ : ∃ x : P, x ∉ O := by
    by_contra hall
    push Not at hall
    have huniv : O = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, Set.ncard_univ] at hlt
    exact lt_irrefl _ hlt
  classical
  cases nonempty_fintype P
  cases nonempty_fintype L
  -- Step 2: Partition `O` into disjoint 2-element fibers along secant lines through `x ∉ O`.
  let secLines : Finset L := Finset.univ.filter fun l ↦ x ∈ l ∧ IsSecantLine O l
  let g : P → L := fun p ↦
    if h : p ≠ x then HasLines.mkLine h
    else HasLines.mkLine (show p₀ ≠ x from fun heq ↦ hxO (heq ▸ hp₀O))
  have hg : ∀ {p : P} (hpx : p ≠ x), g p = HasLines.mkLine hpx := fun hpx ↦ by
    simp only [g]
    split_ifs
    rfl
  have hmap : ∀ p ∈ O.toFinset, g p ∈ secLines := by
    intro p hp
    have hpO : p ∈ O := Set.mem_toFinset.mp hp
    have hpx : p ≠ x := fun heq ↦ hxO (heq ▸ hpO)
    have hax := HasLines.mkLine_ax (L := L) hpx
    rw [hg hpx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax.2,
      isSecantLine_of_isOval_ncard_eq_add_two hO hcard hpO hax.1⟩
  have hcard_O : (O.toFinset).card =
      ∑ l ∈ secLines, (O.toFinset.filter fun p ↦ p ∈ l).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := O.toFinset) (t := secLines) (f := g) hmap
    rw [hpart]
    refine Finset.sum_congr rfl fun l hl ↦ congrArg Finset.card ?_
    ext p
    simp only [Finset.mem_filter, Set.mem_toFinset]
    have hxl : x ∈ l := (Finset.mem_filter.mp hl).2.1
    refine ⟨fun ⟨hpO, hgeq⟩ ↦ ?_, fun ⟨hpO, hpl⟩ ↦ ?_⟩
    · have hpx : p ≠ x := fun heq ↦ hxO (heq ▸ hpO)
      rw [hg hpx] at hgeq
      exact ⟨hpO, hgeq ▸ (HasLines.mkLine_ax (L := L) hpx).1⟩
    · have hpx : p ≠ x := fun heq ↦ hxO (heq ▸ hpO)
      refine ⟨hpO, ?_⟩
      rw [hg hpx]
      have hax := HasLines.mkLine_ax (L := L) hpx
      exact PartialLinear.eq_of_ne_point hpx hax.1 hax.2 hpl hxl
  have hfiber : ∀ l ∈ secLines, (O.toFinset.filter fun p ↦ p ∈ l).card = 2 := by
    intro l hl
    have hsec : IsSecantLine O l := (Finset.mem_filter.mp hl).2.2
    obtain ⟨p₁, p₂, hne12, hp₁O, hp₂O, hp₁l, hp₂l⟩ := hsec
    have hset : O.toFinset.filter (fun p ↦ p ∈ l) = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hpO, hpl⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hO l p₁ hp₁O p₂ hp₂O p hpO hp₁l hp₂l hpl with h | h | h
        · exact absurd h hne12
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rcases h with rfl | rfl
        · exact ⟨hp₁O, hp₁l⟩
        · exact ⟨hp₂O, hp₂l⟩
    rw [hset, Finset.card_pair hne12]
  -- Step 3: Conclude `O.ncard = 2 * secLines.card`, so `order P L` is even.
  have heven_O : O.ncard = 2 * secLines.card := by
    rw [Set.ncard_eq_toFinset_card', hcard_O, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [hcard] at heven_O
  exact ⟨secLines.card - 1, by omega⟩

/-- **Bose's bound (odd-order refinement)**: every oval in a finite projective plane of odd order
`q` has at most `q + 1` points. -/
theorem ncard_le_order_add_one_of_isOval_of_odd [Finite P] [Finite L] {O : Set P}
    (hO : IsOval L O) (hodd : Odd (order P L)) : O.ncard ≤ order P L + 1 := by
  have hle : O.ncard ≤ order P L + 2 := ncard_le_order_add_two_of_isOval hO
  by_contra hgt
  have heq : O.ncard = order P L + 2 := by omega
  exact (Nat.not_even_iff_odd.mpr hodd) (even_order_of_isOval_ncard_eq_add_two hO heq)

/-- **Bose–Qvist oval size bound**: in a finite projective plane of order `q`, every oval has at
most `q + 2` points when `q` is even and at most `q + 1` points when `q` is odd. -/
theorem ncard_le_of_isOval [Finite P] [Finite L] {O : Set P} (hO : IsOval L O) :
    (Even (order P L) → O.ncard ≤ order P L + 2) ∧
      (Odd (order P L) → O.ncard ≤ order P L + 1) :=
  ⟨fun _ ↦ ncard_le_order_add_two_of_isOval hO,
    fun hodd ↦ ncard_le_order_add_one_of_isOval_of_odd hO hodd⟩

/-- An oval of size `q + 1` in a finite projective plane of odd order `q` is complete. -/
theorem isCompleteOval_of_isOval_ncard_eq_add_one_of_odd [Finite P] [Finite L] {O : Set P}
    (hO : IsOval L O) (hodd : Odd (order P L)) (hcard : O.ncard = order P L + 1) :
    IsCompleteOval L O := by
  refine ⟨hO, fun O' hsub hO' ↦ ?_⟩
  have hle : O'.ncard ≤ order P L + 1 := ncard_le_order_add_one_of_isOval_of_odd hO' hodd
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite O')).symm

/-- An oval of size `q + 2` (a hyperoval) in a finite projective plane of order `q` is complete. -/
theorem isCompleteOval_of_isOval_ncard_eq_add_two [Finite P] [Finite L] {O : Set P}
    (hO : IsOval L O) (hcard : O.ncard = order P L + 2) : IsCompleteOval L O := by
  refine ⟨hO, fun O' hsub hO' ↦ ?_⟩
  have hle : O'.ncard ≤ order P L + 2 := ncard_le_order_add_two_of_isOval hO'
  exact (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite O')).symm

/-- Through every point `p` of a `(q + 1)`-oval `O` in a finite projective plane of order `q`,
there passes a unique tangent line to `O`. -/
theorem existsUnique_tangentLine_of_isOval_ncard_eq_add_one [Finite P] [Finite L] {O : Set P}
    {p : P} (hO : IsOval L O) (hcard : O.ncard = order P L + 1) (hpO : p ∈ O) :
    ∃! l : L, p ∈ l ∧ IsTangentLine O l := by
  have htan1 : {l : L | p ∈ l ∧ IsTangentLine O l}.ncard = 1 := by
    rw [ncard_tangentLines_through_point hO hpO, hcard]
    omega
  obtain ⟨l₀, hl₀⟩ := Set.ncard_eq_one.mp htan1
  refine ⟨l₀, ?_, fun l hl ↦ ?_⟩
  · have hmem : l₀ ∈ ({l : L | p ∈ l ∧ IsTangentLine O l} : Set L) := by rw [hl₀]; simp
    exact hmem
  · have hmem : l ∈ ({l : L | p ∈ l ∧ IsTangentLine O l} : Set L) := hl
    rw [hl₀] at hmem
    exact hmem

end OvalBounds

/-- Every non-tangent line through a point `p` of an oval `O` meets `O` in a unique second point
`r ≠ p`. -/
theorem existsUnique_secant_point_of_ne_tangent {P L : Type*} [Membership P L]
    {O : Set P} {p : P} {l : L}
    (hO : IsOval L O) (hpO : p ∈ O) (hpl : p ∈ l) (hntan : ¬ IsTangentLine O l) :
    ∃! r : P, r ∈ O ∧ r ≠ p ∧ r ∈ l :=
  hO.existsUnique_mem_ne_of_isSecantLine hpO hpl
    ((isSecantLine_of_mem_iff_not_isTangentLine hpO hpl).mpr hntan)

end ProjectivePlane

/-! ### Concrete non-vacuity and sharpness witnesses in `PG₂(ZMod 2)` and `PG₂(ZMod 3)` -/

section ConcreteWitnesses

/-- The projective plane `ℙ K (Fin 3 → K)` over a finite field `K` has order `Nat.card K`. -/
theorem order_ofField_eq_card (K : Type*) [Field K] [Finite K] [DecidableEq K] :
    ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Nat.card K := by
  classical
  cases nonempty_fintype (ℙ K (Fin 3 → K))
  have hcard : Fintype.card (ℙ K (Fin 3 → K)) = Nat.card K ^ 2 + Nat.card K + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)]
    simp [Finset.sum_range_succ]
    ring
  have hpp := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  rw [hcard] at hpp
  nlinarith [ProjectivePlane.one_lt_order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))]

/-- Standard projective frame `{[1:0:0], [0:1:0], [0:0:1], [1:1:1]}` in `ℙ K (Fin 3 → K)`. -/
@[expose] def stdFrameOval (K : Type*) [Field K] : Set (ℙ K (Fin 3 → K)) :=
  {Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp),
   Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp),
   Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp),
   Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp)}

/-- Definitional unfolding of `Configuration.stdFrameOval`. -/
lemma stdFrameOval_def (K : Type*) [Field K] :
    stdFrameOval K =
      {Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp),
       Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp),
       Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp),
       Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp)} := rfl

private lemma dotProduct_fin3 {K : Type*} [Field K] (v w : Fin 3 → K) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma mk_fin3_ne {K : Type*} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ c : K, ¬ (c * v 0 = u 0 ∧ c * v 1 = u 1 ∧ c * v 2 = u 2)) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
  intro heq
  rw [Projectivization.mk_eq_mk_iff'] at heq
  obtain ⟨c, hc⟩ := heq
  exact h c ⟨congrFun hc 0, congrFun hc 1, congrFun hc 2⟩

private lemma mk_fin3_ne_of_zero_one {K : Type*} [Field K] {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : ∀ c : K, c * v 0 = u 0 → c * v 1 = u 1 → False) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv :=
  mk_fin3_ne hu hv fun c ⟨h0, h1, _⟩ ↦ h c h0 h1

private lemma stdFrame_pairwise_ne (K : Type*) [Field K] :
    let e₀ := Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp)
    let e₁ := Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp)
    let e₂ := Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp)
    let e₃ := Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp)
    e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₀ ≠ e₃ ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk_fin3_ne_of_zero_one _ _ fun _ h0 _ ↦ by simp at h0
  · exact mk_fin3_ne_of_zero_one _ _ fun _ h0 _ ↦ by simp at h0
  · exact mk_fin3_ne_of_zero_one _ _ fun _ h0 h1 ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
      exact one_ne_zero (h0.symm.trans h1)
  · exact mk_fin3_ne_of_zero_one _ _ fun _ _ h1 ↦ by simp at h1
  · exact mk_fin3_ne_of_zero_one _ _ fun _ h0 h1 ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
      exact one_ne_zero (h1.symm.trans h0)
  · exact mk_fin3_ne _ _ fun _ ⟨h0, _, h2⟩ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        mul_one] at h0 h2
      exact one_ne_zero (h2.symm.trans h0)

/-- Over any field `K`, the standard projective frame `{[1:0:0], [0:1:0], [0:0:1], [1:1:1]}` is a
`4`-element oval in `ℙ K (Fin 3 → K)`. -/
theorem isOval_stdFrameOval (K : Type*) [Field K] :
    IsOval (ℙ K (Fin 3 → K)) (stdFrameOval K) := by
  intro l p₁ hp₁ p₂ hp₂ p₃ hp₃ hl₁ hl₂ hl₃
  induction l with | h v hv =>
  have hmem : ∀ (w : Fin 3 → K) (hw : w ≠ 0),
      Projectivization.mk K w hw ∈ Projectivization.mk K v hv ↔
        w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := fun w hw ↦ by
    rw [ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3]
  have hnotall : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := fun ⟨h0, h1, h2⟩ ↦ hv (by
    ext i; fin_cases i <;> assumption)
  have he0 : Projectivization.mk K (![1, 0, 0] : Fin 3 → K) (by simp) ∈
      Projectivization.mk K v hv ↔ v 0 = 0 := by rw [hmem]; simp
  have he1 : Projectivization.mk K (![0, 1, 0] : Fin 3 → K) (by simp) ∈
      Projectivization.mk K v hv ↔ v 1 = 0 := by rw [hmem]; simp
  have he2 : Projectivization.mk K (![0, 0, 1] : Fin 3 → K) (by simp) ∈
      Projectivization.mk K v hv ↔ v 2 = 0 := by rw [hmem]; simp
  have he3 : Projectivization.mk K (![1, 1, 1] : Fin 3 → K) (by simp) ∈
      Projectivization.mk K v hv ↔ v 0 + v 1 + v 2 = 0 := by rw [hmem]; simp
  simp only [stdFrameOval, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂ hp₃
  rcases hp₁ with rfl | rfl | rfl | rfl <;>
  rcases hp₂ with rfl | rfl | rfl | rfl <;>
  rcases hp₃ with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | (simp only [he0, he1, he2, he3] at hl₁ hl₂ hl₃
       exfalso
       apply hnotall
       refine ⟨?_, ?_, ?_⟩ <;> simp_all)

/-- Over any field `K`, the standard projective frame has cardinality `4`. -/
theorem ncard_stdFrameOval (K : Type*) [Field K] : (stdFrameOval K).ncard = 4 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := stdFrame_pairwise_ne K
  rw [stdFrameOval,
    Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
    Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]),
    Set.ncard_singleton]

/-- Sharpness witness in even order `2`: in `PG₂(ZMod 2)`, the standard frame `stdFrameOval` is a
complete hyperoval of size `4 = order + 2`. -/
theorem stdFrameOval_zmodTwo :
    IsOval (ℙ (ZMod 2) (Fin 3 → ZMod 2)) (stdFrameOval (ZMod 2)) ∧
      (stdFrameOval (ZMod 2)).ncard =
        ProjectivePlane.order (ℙ (ZMod 2) (Fin 3 → ZMod 2)) (ℙ (ZMod 2) (Fin 3 → ZMod 2)) + 2 ∧
      IsCompleteOval (ℙ (ZMod 2) (Fin 3 → ZMod 2)) (stdFrameOval (ZMod 2)) := by
  have hO := isOval_stdFrameOval (ZMod 2)
  have hord : ProjectivePlane.order (ℙ (ZMod 2) (Fin 3 → ZMod 2))
      (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 2 := by
    rw [order_ofField_eq_card (ZMod 2), Nat.card_zmod]
  have hcard : (stdFrameOval (ZMod 2)).ncard =
      ProjectivePlane.order (ℙ (ZMod 2) (Fin 3 → ZMod 2)) (ℙ (ZMod 2) (Fin 3 → ZMod 2)) + 2 := by
    rw [ncard_stdFrameOval, hord]
  exact ⟨hO, hcard, ProjectivePlane.isCompleteOval_of_isOval_ncard_eq_add_two hO hcard⟩

/-- Sharpness witness in odd order `3`: in `PG₂(ZMod 3)`, the standard frame `stdFrameOval` is a
complete oval of size `4 = order + 1`. -/
theorem stdFrameOval_zmodThree :
    IsOval (ℙ (ZMod 3) (Fin 3 → ZMod 3)) (stdFrameOval (ZMod 3)) ∧
      (stdFrameOval (ZMod 3)).ncard =
        ProjectivePlane.order (ℙ (ZMod 3) (Fin 3 → ZMod 3)) (ℙ (ZMod 3) (Fin 3 → ZMod 3)) + 1 ∧
      IsCompleteOval (ℙ (ZMod 3) (Fin 3 → ZMod 3)) (stdFrameOval (ZMod 3)) := by
  have hO := isOval_stdFrameOval (ZMod 3)
  have hord : ProjectivePlane.order (ℙ (ZMod 3) (Fin 3 → ZMod 3))
      (ℙ (ZMod 3) (Fin 3 → ZMod 3)) = 3 := by
    rw [order_ofField_eq_card (ZMod 3), Nat.card_zmod]
  have hcard : (stdFrameOval (ZMod 3)).ncard =
      ProjectivePlane.order (ℙ (ZMod 3) (Fin 3 → ZMod 3)) (ℙ (ZMod 3) (Fin 3 → ZMod 3)) + 1 := by
    rw [ncard_stdFrameOval, hord]
  have hodd : Odd (ProjectivePlane.order (ℙ (ZMod 3) (Fin 3 → ZMod 3))
      (ℙ (ZMod 3) (Fin 3 → ZMod 3))) := by
    rw [hord]; exact ⟨1, rfl⟩
  exact ⟨hO, hcard,
    ProjectivePlane.isCompleteOval_of_isOval_ncard_eq_add_one_of_odd hO hodd hcard⟩

/-- Negative witness: the set of points on the standard line `[0:0:1]` in `PG₂(ZMod 2)` is not an
oval, since it contains the three distinct collinear points `[1:0:0]`, `[0:1:0]`, and `[1:1:0]`. -/
theorem not_isOval_stdLineAtInfinity_zmodTwo :
    ¬ IsOval (ℙ (ZMod 2) (Fin 3 → ZMod 2))
        {p : ℙ (ZMod 2) (Fin 3 → ZMod 2) | p ∈ stdLineAtInfinity (ZMod 2)} := by
  intro hO
  let p₁ := Projectivization.mk (ZMod 2) (![1, 0, 0] : Fin 3 → ZMod 2) (by simp)
  let p₂ := Projectivization.mk (ZMod 2) (![0, 1, 0] : Fin 3 → ZMod 2) (by simp)
  let p₃ := Projectivization.mk (ZMod 2) (![1, 1, 0] : Fin 3 → ZMod 2) (by simp)
  have hmem : ∀ (w : Fin 3 → ZMod 2) (hw : w ≠ 0),
      Projectivization.mk (ZMod 2) w hw ∈ stdLineAtInfinity (ZMod 2) ↔ w 2 = 0 := fun w hw ↦ by
    rw [stdLineAtInfinity_def, ofField.mem_iff, Projectivization.orthogonal_mk, dotProduct_fin3]
    simp
  have hl₁ : p₁ ∈ stdLineAtInfinity (ZMod 2) := (hmem _ _).mpr (by simp)
  have hl₂ : p₂ ∈ stdLineAtInfinity (ZMod 2) := (hmem _ _).mpr (by simp)
  have hl₃ : p₃ ∈ stdLineAtInfinity (ZMod 2) := (hmem _ _).mpr (by simp)
  rcases hO (stdLineAtInfinity (ZMod 2)) p₁ hl₁ p₂ hl₂ p₃ hl₃ hl₁ hl₂ hl₃ with h | h | h
  · exact mk_fin3_ne_of_zero_one _ _ (fun _ h0 _ ↦ by simp at h0) h
  · exact mk_fin3_ne_of_zero_one _ _ (fun _ h0 h1 ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
      exact one_ne_zero (h0.symm.trans h1)) h
  · exact mk_fin3_ne_of_zero_one _ _ (fun _ h0 h1 ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0 h1
      exact one_ne_zero (h1.symm.trans h0)) h

end ConcreteWitnesses

end Configuration

end
