/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Cone Collapses and Kozlov's Subdivision Collapse Theorem

Cone-attachment collapse characterizations and Kozlov's / Whitehead's barycentric-subdivision
collapse theorem on `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`, proved under
standard Lean axioms.

## Main definitions

- `PreAbstractSimplicialComplex.coneOn`: ambient-vertex cone attachment `K.coneOn x` on a
  simplicial precomplex `K`.
- `PreAbstractSimplicialComplex.coneOnEmb`: vertex embedding sending `x` to the abstract cone apex
  and all other vertices into the base.
- `PreAbstractSimplicialComplex.subdivisionSubcomplex`: the subcomplex of the first barycentric
  subdivision of `K` consisting of chains of faces lying in `P`.
- `PreAbstractSimplicialComplex.faceInclusion`: canonical face embedding induced by `K₁ ≤ K₂`.

## Main results

- `PreAbstractSimplicialComplex.isCone_coneOn`,
  `PreAbstractSimplicialComplex.map_coneOnEmb_coneOn`,
  `PreAbstractSimplicialComplex.collapsible_coneOn_iff_cone`: cone structure on `K.coneOn x` and
  its identification with `K.cone` when `{x} ∉ K`.
- `PreAbstractSimplicialComplex.collapsesTo_sup_coneOn_iff`,
  `PreAbstractSimplicialComplex.collapsesTo_coneOn_iff`: relative and absolute cone-collapse
  characterizations relating collapses of `K₁ ⊔ K₂.coneOn x` and `K.coneOn x` to collapsibility of
  the base.
- `PreAbstractSimplicialComplex.finite_faces_barycentricSubdivision`,
  `PreAbstractSimplicialComplex.ElementaryCollapsesTo.barycentricSubdivision`,
  `PreAbstractSimplicialComplex.CollapsesTo.barycentricSubdivision`,
  `PreAbstractSimplicialComplex.CollapsesTo.barycentricSubdivision_map`,
  `PreAbstractSimplicialComplex.Collapsible.barycentricSubdivision`: finiteness of first
  barycentric subdivisions and Kozlov's theorem that simplicial collapses induce collapses on
  first barycentric subdivisions.
- `AbstractSimplicialComplex.collapsesTo_subdivisionSubcomplex`: lift of relative barycentric
  subdivision collapse to `AbstractSimplicialComplex`.

## References

- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics,
  Springer-Verlag, Berlin, 2007. DOI: `10.1007/978-3-540-71962-5`.
- C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer-Verlag,
  Berlin, 1972. DOI: `10.1007/978-3-642-81735-9`.
- J. H. C. Whitehead, *Simplicial spaces, nuclei and m-groups*, Proc. London Math. Soc. (2) 45
  (1939), 243–327; reprinted in *The Mathematical Works of J. H. C. Whitehead*, Pergamon Press,
  1962. DOI: `10.1016/b978-0-08-009870-8.50018-x`.
* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Set

namespace PreAbstractSimplicialComplex

private theorem erase_nonempty_of_ne_singleton {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hne : s.Nonempty) (hneq : s ≠ {x}) : (s.erase x).Nonempty := by
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hem
  rcases hem with rfl | rfl
  · exact hne.ne_empty rfl
  · exact hneq rfl

private theorem ElementaryCollapsesTo.exists_freePair_deletion {ι : Type*}
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : ElementaryCollapsesTo K L) :
    ∃ σ τ, IsFreePair K σ τ ∧ L = deletion K σ := by
  obtain ⟨σ, τ, hfree, _, hL⟩ := h.exists_pair
  refine ⟨σ, τ, hfree, SetLike.ext fun ω ↦ ?_⟩
  exact (hL ω).trans ((mem_deletion_of_isFreePair K hfree).symm.trans mem_deletion.symm)

/-! ### 1. Cone attachments and cone-collapse equivalences -/

section ConeOn

variable {ι : Type*} [DecidableEq ι]

/-- Adjoining a cone apex `x : ι` directly inside the ambient vertex type `ι` over a
precomplex `K`: its faces are those of `K`, the singleton `{x}`, and `insert x σ` for `σ ∈ K`. -/
def coneOn (K : _root_.PreAbstractSimplicialComplex ι) (x : ι) :
    _root_.PreAbstractSimplicialComplex ι where
  faces := {τ : Finset ι | τ ∈ K ∨ τ = {x} ∨ ∃ σ ∈ K, τ = insert x σ}
  isRelLowerSet_faces := by
    rintro τ (hτ | rfl | ⟨σ, hσ, rfl⟩)
    · exact ⟨(K.isRelLowerSet_faces hτ).1, fun _ hρτ hρ ↦
        Or.inl ((K.isRelLowerSet_faces hτ).2 hρτ hρ)⟩
    · exact ⟨Finset.singleton_nonempty x, fun ρ hρx hρ ↦
        Or.inr (Or.inl (hρ.subset_singleton_iff.mp hρx))⟩
    · refine ⟨Finset.insert_nonempty x σ, fun ρ hρ hρne ↦ ?_⟩
      by_cases hxρ : x ∈ ρ
      · by_cases hρeq : ρ = {x}
        · exact Or.inr (Or.inl hρeq)
        · have herase_ne : (ρ.erase x).Nonempty := erase_nonempty_of_ne_singleton hρne hρeq
          have herase_sub : ρ.erase x ⊆ σ := fun y hy ↦ by
            rcases Finset.mem_insert.mp (hρ (Finset.mem_of_mem_erase hy)) with rfl | h
            · exact absurd rfl (Finset.ne_of_mem_erase hy)
            · exact h
          exact Or.inr (Or.inr
            ⟨ρ.erase x, (K.isRelLowerSet_faces hσ).2 herase_sub herase_ne,
              (Finset.insert_erase hxρ).symm⟩)
      · exact Or.inl ((K.isRelLowerSet_faces hσ).2
          ((Finset.subset_insert_iff_of_notMem hxρ).mp hρ) hρne)

/-- Definitional equation for the face set of `PreAbstractSimplicialComplex.coneOn`. -/
theorem coneOn_def (K : _root_.PreAbstractSimplicialComplex ι) (x : ι) :
    (coneOn K x).faces = {τ : Finset ι | τ ∈ K ∨ τ = {x} ∨ ∃ σ ∈ K, τ = insert x σ} := by rfl

/-- Membership in `coneOn K x`: a finite set is a face iff it belongs to `K`, equals `{x}`, or
is obtained by inserting `x` into a face of `K`. -/
@[simp, grind =]
theorem mem_coneOn_iff {K : _root_.PreAbstractSimplicialComplex ι} {x : ι} {τ : Finset ι} :
    τ ∈ coneOn K x ↔ τ ∈ K ∨ τ = {x} ∨ ∃ σ ∈ K, τ = insert x σ := by rfl

/-- Every face of `K` is a face of `coneOn K x`. -/
theorem le_coneOn (K : _root_.PreAbstractSimplicialComplex ι) (x : ι) : K ≤ coneOn K x :=
  fun _ h ↦ Or.inl h

/-- The cone apex `{x}` is always a face of `coneOn K x`. -/
theorem apex_mem_coneOn (K : _root_.PreAbstractSimplicialComplex ι) (x : ι) :
    ({x} : Finset ι) ∈ coneOn K x :=
  Or.inr (Or.inl rfl)

/-- Adjoining `x` to a face of `K` produces a face of `coneOn K x`. -/
theorem insert_mem_coneOn {K : _root_.PreAbstractSimplicialComplex ι} {x : ι} {σ : Finset ι}
    (hσ : σ ∈ K) : insert x σ ∈ coneOn K x :=
  Or.inr (Or.inr ⟨σ, hσ, rfl⟩)

/-- When `{x} ∉ K`, membership in `coneOn K x` splits cleanly by whether `x ∈ τ`. -/
theorem mem_coneOn_iff_of_notMem {K : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hx : ({x} : Finset ι) ∉ K) {τ : Finset ι} :
    τ ∈ coneOn K x ↔ (x ∉ τ ∧ τ ∈ K) ∨ (x ∈ τ ∧ (τ = {x} ∨ τ.erase x ∈ K)) := by
  rw [mem_coneOn_iff]
  constructor
  · rintro (hτ | rfl | ⟨σ, hσ, rfl⟩)
    · exact Or.inl ⟨notMem_of_singleton_notMem hx hτ, hτ⟩
    · exact Or.inr ⟨Finset.mem_singleton_self x, Or.inl rfl⟩
    · have hxσ : x ∉ σ := notMem_of_singleton_notMem hx hσ
      refine Or.inr ⟨Finset.mem_insert_self x σ, Or.inr ?_⟩
      rwa [Finset.erase_insert hxσ]
  · rintro (⟨_, hτ⟩ | ⟨hxτ, rfl | herase⟩)
    · exact Or.inl hτ
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨τ.erase x, herase, (Finset.insert_erase hxτ).symm⟩)

/-- `coneOn K x` satisfies the internal cone predicate at `x`. -/
theorem isCone_coneOn (K : _root_.PreAbstractSimplicialComplex ι) (x : ι) :
    IsCone (coneOn K x) x where
  apex_mem := apex_mem_coneOn K x
  insert_mem τ hτ := by
    rcases mem_coneOn_iff.mp hτ with hτ | rfl | ⟨σ, hσ, rfl⟩
    · exact insert_mem_coneOn hτ
    · rw [Finset.insert_eq_self.mpr (Finset.mem_singleton_self x)]
      exact apex_mem_coneOn K x
    · rw [Finset.insert_idem]
      exact insert_mem_coneOn hσ

/-- `coneOn` on the void complex is the one-vertex complex at `x`. -/
@[simp]
theorem coneOn_bot (x : ι) : coneOn (⊥ : _root_.PreAbstractSimplicialComplex ι) x = point x := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_coneOn_iff, mem_point]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
  rcases h with h | rfl | ⟨_, h, _⟩
  · exact h.elim
  · rfl
  · exact h.elim

/-- `coneOn` is monotone in the base complex. -/
theorem coneOn_mono {K L : _root_.PreAbstractSimplicialComplex ι} (h : K ≤ L) (x : ι) :
    coneOn K x ≤ coneOn L x := by
  rintro τ (hτ | rfl | ⟨σ, hσ, rfl⟩)
  · exact Or.inl (h hτ)
  · exact apex_mem_coneOn L x
  · exact insert_mem_coneOn (h hσ)

/-- If `K` has finitely many faces, so does `coneOn K x`. -/
theorem finite_faces_coneOn {K : _root_.PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (x : ι) : (coneOn K x).faces.Finite := by
  refine ((hfin.union (Set.finite_singleton {x})).union
    (hfin.image (insert x))).subset fun τ hτ ↦ ?_
  rcases mem_coneOn_iff.mp hτ with hτ | rfl | ⟨σ, hσ, rfl⟩
  · exact Or.inl (Or.inl hτ)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨σ, hσ, rfl⟩

/-- The canonical vertex embedding sending `x` to the cone apex `Sum.inr PUnit.unit` and all
other vertices into `Sum.inl`. -/
def coneOnEmb (x : ι) : ι ↪ ι ⊕ PUnit where
  toFun v := if v = x then Sum.inr PUnit.unit else Sum.inl v
  inj' u v huv := by
    by_cases hu : u = x <;> by_cases hv : v = x <;> simp only [hu, hv, ↓reduceIte] at huv
    · exact hu.trans hv.symm
    · cases huv
    · cases huv
    · cases huv; rfl

/-- `coneOnEmb x` sends `x` to the cone apex `Sum.inr PUnit.unit`. -/
@[simp]
theorem coneOnEmb_self (x : ι) : coneOnEmb x x = Sum.inr PUnit.unit :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- `coneOnEmb x` sends every vertex `v ≠ x` to `Sum.inl v`. -/
@[simp]
theorem coneOnEmb_of_ne {x v : ι} (h : v ≠ x) : coneOnEmb x v = Sum.inl v :=
  ite_eq_right_iff.mpr fun hvx ↦ absurd hvx h

private theorem image_coneOnEmb_of_notMem {x : ι} {ρ : Finset ι} (hx : x ∉ ρ) :
    ρ.image (coneOnEmb x) = ρ.map Function.Embedding.inl := by
  refine Finset.ext fun z ↦ ?_
  simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.inl_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, (coneOnEmb_of_ne fun h : v = x ↦ hx (h ▸ hv)).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, coneOnEmb_of_ne fun h : v = x ↦ hx (h ▸ hv)⟩

omit [DecidableEq ι] in
private theorem toLeft_map_inl {ρ : Finset ι} :
    (ρ.map (Function.Embedding.inl : ι ↪ ι ⊕ PUnit)).toLeft = ρ := by
  ext v
  simp [Finset.mem_toLeft]

/-- When `{x} ∉ K`, relabeling `coneOn K x` along `coneOnEmb x` identifies it with
`PreAbstractSimplicialComplex.cone K`. -/
theorem map_coneOnEmb_coneOn {K : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hx : ({x} : Finset ι) ∉ K) :
    (coneOn K x).map (coneOnEmb x) = cone K := by
  refine SetLike.ext fun τ ↦ ?_
  rw [mem_map_iff, mem_cone_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨Finset.image_nonempty.mpr ((coneOn K x).isRelLowerSet_faces hρ).1, ?_⟩
    rcases (mem_coneOn_iff_of_notMem hx).mp hρ with ⟨hxρ, hρK⟩ | ⟨hxρ, rfl | herase⟩
    · rw [image_coneOnEmb_of_notMem hxρ, toLeft_map_inl]
      exact Or.inr hρK
    · simp only [Finset.image_singleton, coneOnEmb_self]
      exact Or.inl (by ext v; simp)
    · have him : ρ.image (coneOnEmb x) =
          insert (Sum.inr PUnit.unit) ((ρ.erase x).map Function.Embedding.inl) := by
        conv_lhs => rw [← Finset.insert_erase hxρ]
        rw [Finset.image_insert, coneOnEmb_self,
          image_coneOnEmb_of_notMem (Finset.notMem_erase x ρ)]
      rw [him, Finset.toLeft_insert_inr, toLeft_map_inl]
      exact Or.inr herase
  · rintro ⟨hτne, hleft | hleft⟩
    · have hτeq : τ = {Sum.inr PUnit.unit} := by
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun z hz ↦ ?_⟩
        · obtain ⟨z, hz⟩ := hτne
          rcases z with v | ⟨⟨⟩⟩
          · exact absurd (hleft ▸ Finset.mem_toLeft.mpr hz) (Finset.notMem_empty _)
          · exact hz
        · rcases z with v | ⟨⟨⟩⟩
          · exact absurd (hleft ▸ Finset.mem_toLeft.mpr hz) (Finset.notMem_empty _)
          · rfl
      exact ⟨{x}, apex_mem_coneOn K x, by simp [hτeq]⟩
    · have hxleft : x ∉ τ.toLeft := notMem_of_singleton_notMem hx hleft
      have hleft_im : τ.toLeft.image (coneOnEmb x) = τ.toLeft.map Function.Embedding.inl :=
        image_coneOnEmb_of_notMem hxleft
      by_cases hxr : Sum.inr PUnit.unit ∈ τ
      · refine ⟨insert x τ.toLeft, insert_mem_coneOn hleft, ?_⟩
        rw [Finset.image_insert, coneOnEmb_self, hleft_im]
        refine Finset.ext fun z ↦ ?_
        rcases z with v | ⟨⟨⟩⟩
        · simp [Finset.mem_toLeft]
        · simp [hxr]
      · refine ⟨τ.toLeft, le_coneOn K x hleft, ?_⟩
        rw [hleft_im]
        refine Finset.ext fun z ↦ ?_
        rcases z with v | ⟨⟨⟩⟩
        · simp [Finset.mem_toLeft]
        · simp [hxr]

/-- When `{x} ∉ K`, `coneOn K x` is collapsible iff `cone K` is collapsible. -/
theorem collapsible_coneOn_iff_cone {K : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hx : ({x} : Finset ι) ∉ K) : Collapsible (coneOn K x) ↔ Collapsible (cone K) := by
  rw [← map_coneOnEmb_coneOn hx, Collapsible.map_iff_of_injective _ (coneOnEmb x).injective]

/-- An elementary collapse of `K₂` lifts to an elementary collapse of `K₁ ⊔ coneOn K₂ x` when
`K₂ ≤ K₁` and `{x} ∉ K₁`. -/
theorem ElementaryCollapsesTo.sup_coneOn
    {K₁ K₂ L₂ : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hle : K₂ ≤ K₁) (hx : ({x} : Finset ι) ∉ K₁) (hstep : ElementaryCollapsesTo K₂ L₂) :
    ElementaryCollapsesTo (K₁ ⊔ coneOn K₂ x) (K₁ ⊔ coneOn L₂ x) := by
  obtain ⟨σ, τ, hfree, rfl⟩ := hstep.exists_freePair_deletion
  have hxσ : x ∉ σ := notMem_of_singleton_notMem hx (hle hfree.lower_mem)
  have hxτ : x ∉ τ := notMem_of_singleton_notMem hx (hle hfree.upper_mem)
  have hfree' : IsFreePair (K₁ ⊔ coneOn K₂ x) (insert x σ) (insert x τ) := by
    refine ⟨Or.inr (insert_mem_coneOn hfree.lower_mem),
      Or.inr (insert_mem_coneOn hfree.upper_mem), ?_, ?_⟩
    · refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.insert_subset_insert x hfree.lower_ssubset_upper.subset, fun heq ↦ ?_⟩
      have := congrArg (fun s ↦ Finset.erase s x) heq
      rw [Finset.erase_insert hxσ, Finset.erase_insert hxτ] at this
      exact hfree.lower_ssubset_upper.ne this
    · intro ω hω hsub
      have hxω : x ∈ ω := hsub (Finset.mem_insert_self x σ)
      have hω1 : ω ∉ K₁ := fun h ↦ hx (singleton_mem_of_mem h hxω)
      rcases hω with hω | hω
      · exact (hω1 hω).elim
      · have hx2 : ({x} : Finset ι) ∉ K₂ := fun h ↦ hx (hle h)
        rcases (mem_coneOn_iff_of_notMem hx2).mp hω with ⟨hxnot, _⟩ | ⟨_, rfl | herase⟩
        · exact (hxnot hxω).elim
        · exfalso
          obtain ⟨y, hyσ⟩ := (K₂.isRelLowerSet_faces hfree.lower_mem).1
          have hyx : y ∈ ({x} : Finset ι) := hsub (Finset.mem_insert_of_mem hyσ)
          rw [Finset.mem_singleton] at hyx
          exact hxσ (hyx ▸ hyσ)
        · have hsub' : σ ⊆ ω.erase x := fun y hy ↦
            Finset.mem_erase.mpr ⟨fun hyx ↦ hxσ (hyx ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
          rcases hfree.eq_lower_or_eq_upper herase hsub' with h | h
          · exact Or.inl (by rw [← h, Finset.insert_erase hxω])
          · exact Or.inr (by rw [← h, Finset.insert_erase hxω])
  refine ElementaryCollapsesTo.of_isFreePair hfree' (SetLike.ext fun ω ↦ ?_)
  rw [mem_deletion]
  change (ω ∈ K₁ ∨ ω ∈ coneOn (deletion K₂ σ) x) ↔
    (ω ∈ K₁ ∨ ω ∈ coneOn K₂ x) ∧ ¬ insert x σ ⊆ ω
  have h1 : ∀ {ρ : Finset ι}, ρ ∈ K₁ → ¬ insert x σ ⊆ ρ := fun hρ hsub ↦
    hx (singleton_mem_of_mem hρ (hsub (Finset.mem_insert_self x σ)))
  constructor
  · rintro (hω | hω)
    · exact ⟨Or.inl hω, h1 hω⟩
    · rcases mem_coneOn_iff.mp hω with hω2 | rfl | ⟨ρ, hρ, rfl⟩
      · exact ⟨Or.inl (hle (deletion_le hω2)), h1 (hle (deletion_le hω2))⟩
      · refine ⟨Or.inr (apex_mem_coneOn K₂ x), fun hsub ↦ ?_⟩
        obtain ⟨y, hy⟩ := (K₂.isRelLowerSet_faces hfree.lower_mem).1
        have hyx := Finset.mem_singleton.mp (hsub (Finset.mem_insert_of_mem hy))
        exact hxσ (hyx ▸ hy)
      · rw [mem_deletion] at hρ
        refine ⟨Or.inr (insert_mem_coneOn hρ.1), fun hsub ↦ hρ.2 fun y hy ↦ ?_⟩
        rcases Finset.mem_insert.mp (hsub (Finset.mem_insert_of_mem hy)) with rfl | hyρ
        · exact absurd hy hxσ
        · exact hyρ
  · rintro ⟨hω | hω, hnot⟩
    · exact Or.inl hω
    · rcases mem_coneOn_iff.mp hω with hω2 | rfl | ⟨ρ, hρ, rfl⟩
      · exact Or.inl (hle hω2)
      · exact Or.inr (apex_mem_coneOn _ x)
      · refine Or.inr (insert_mem_coneOn (mem_deletion.mpr ⟨hρ, fun hσρ ↦ hnot ?_⟩))
        exact Finset.insert_subset_insert x hσρ

/-- A collapse sequence `CollapsesTo K₂ L₂` lifts to a collapse from `K₁ ⊔ coneOn K₂ x` to
`K₁ ⊔ coneOn L₂ x` when `K₂ ≤ K₁` and `{x} ∉ K₁`. -/
theorem CollapsesTo.sup_coneOn
    {K₁ K₂ L₂ : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hle : K₂ ≤ K₁) (hx : ({x} : Finset ι) ∉ K₁) (hcol : CollapsesTo K₂ L₂) :
    CollapsesTo (K₁ ⊔ coneOn K₂ x) (K₁ ⊔ coneOn L₂ x) := by
  have haux : ∀ {A B : _root_.PreAbstractSimplicialComplex ι}, CollapsesTo A B → A ≤ K₁ →
      CollapsesTo (K₁ ⊔ coneOn A x) (K₁ ⊔ coneOn B x) := by
    intro A B hAB
    induction hAB using CollapsesTo.trans_induction_on with
    | refl _ => intro _; exact CollapsesTo.refl _
    | single hstep => intro hA; exact CollapsesTo.single (hstep.sup_coneOn hA hx)
    | trans h1 _ ih1 ih2 => intro hA; exact (ih1 hA).trans (ih2 (h1.le.trans hA))
  exact haux hcol hle

/-- If `{v} ∈ K₁` and `{x} ∉ K₁`, then `K₁ ⊔ coneOn (point v) x` collapses to `K₁` in one
elementary collapse. -/
private theorem elementaryCollapsesTo_sup_coneOn_point
    {K₁ : _root_.PreAbstractSimplicialComplex ι} {v x : ι}
    (hv : ({v} : Finset ι) ∈ K₁) (hx : ({x} : Finset ι) ∉ K₁) :
    ElementaryCollapsesTo (K₁ ⊔ coneOn (point v) x) K₁ := by
  have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
  have hfree : IsFreePair (K₁ ⊔ coneOn (point v) x) {x} (insert x {v}) := by
    refine ⟨Or.inr (apex_mem_coneOn _ x),
      Or.inr (insert_mem_coneOn (mem_point.mpr rfl)),
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {v}), fun h ↦ by
          have : v ∈ ({x} : Finset ι) :=
            h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          exact hvx (Finset.mem_singleton.mp this)⟩,
      fun ω hω hsub ↦ ?_⟩
    have hxω : x ∈ ω := Finset.singleton_subset_iff.mp hsub
    rcases hω with hω | hω
    · exact absurd (singleton_mem_of_mem hω hxω) hx
    · rcases mem_coneOn_iff.mp hω with hωv | rfl | ⟨σ, hσ, rfl⟩
      · rw [mem_point] at hωv
        subst ω
        exact absurd (Finset.mem_singleton.mp hxω) hvx.symm
      · exact Or.inl rfl
      · rw [mem_point] at hσ
        subst σ
        exact Or.inr rfl
  refine ElementaryCollapsesTo.of_isFreePair hfree (SetLike.ext fun ω ↦ ?_)
  rw [mem_deletion, Finset.singleton_subset_iff]
  change ω ∈ K₁ ↔ (ω ∈ K₁ ∨ ω ∈ coneOn (point v) x) ∧ x ∉ ω
  constructor
  · intro hω
    exact ⟨Or.inl hω, notMem_of_singleton_notMem hx hω⟩
  · rintro ⟨hω | hω, hxω⟩
    · exact hω
    · rcases mem_coneOn_iff.mp hω with hωv | rfl | ⟨σ, _, rfl⟩
      · rw [mem_point] at hωv
        rwa [hωv]
      · exact absurd (Finset.mem_singleton_self x) hxω
      · exact absurd (Finset.mem_insert_self x σ) hxω

/-- A collapse step `ElementaryCollapsesTo A A'` where `{x} ∈ A'` and `x` lies in the deleted
free face `α` (`α ≠ {x}`) induces an elementary collapse `link A {x} ⟶ link A' {x}` (by deleting
`α.erase x`); if `α = {x}`, then `link A {x} = point v` is already collapsible. -/
private theorem collapsible_link_of_elementaryCollapsesTo
    {A A' : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hstep : ElementaryCollapsesTo A A') (hxA : ({x} : Finset ι) ∈ A)
    (hAx : ∀ {α : Finset ι}, α ∈ A → α ∉ A' → x ∈ α)
    (hrest : ({x} : Finset ι) ∈ A' → Collapsible (link A' {x})) :
    Collapsible (link A {x}) := by
  obtain ⟨α, β, hfree, rfl⟩ := hstep.exists_freePair_deletion
  have hαA' : α ∉ deletion A α := fun h ↦ (mem_deletion.mp h).2 Finset.Subset.rfl
  have hxα : x ∈ α := hAx hfree.lower_mem hαA'
  by_cases hαx : α = {x}
  · subst α
    have hcov : ({x} : Finset ι) ⋖ β := hfree.covBy
    obtain ⟨v, hvβ, hvx⟩ := Finset.exists_of_ssubset hcov.lt
    have hvx' : v ≠ x := by simpa using hvx
    have hβeq : β = insert v {x} := by
      have hsub1 : ({x} : Finset ι) ≤ insert v {x} := Finset.subset_insert v {x}
      have hsub2 : insert v {x} ≤ β := Finset.insert_subset_iff.mpr ⟨hvβ, hcov.lt.subset⟩
      exact ((hcov.eq_or_eq hsub1 hsub2).resolve_left fun h ↦
        hvx (h ▸ Finset.mem_insert_self v {x})).symm
    have hlink : link A {x} = point v := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_link_nonempty, mem_point, Finset.disjoint_singleton_right, Finset.union_singleton]
      constructor
      · rintro ⟨hne, hxσ, hσM⟩
        rcases hfree.eq_lower_or_eq_upper hσM
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x σ)) with h | h
        · exfalso
          obtain ⟨y, hy⟩ := hne
          have hyx : y = x := Finset.mem_singleton.mp (h ▸ Finset.mem_insert_of_mem hy)
          exact hxσ (hyx ▸ hy)
        · rw [hβeq] at h
          ext y
          simp only [Finset.mem_singleton]
          constructor
          · intro hy
            rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem hy) with rfl | hyx
            · rfl
            · exact absurd (Finset.mem_singleton.mp hyx) fun h' ↦ hxσ (h' ▸ hy)
          · intro hy
            rw [hy]
            rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_self v {x}) with hvx'' | hvσ
            · exact absurd hvx'' hvx'
            · exact hvσ
      · rintro rfl
        refine ⟨Finset.singleton_nonempty v, by simpa using hvx'.symm, ?_⟩
        rw [Finset.pair_comm]
        exact hβeq ▸ hfree.upper_mem
    rw [hlink]
    exact Collapsible.point v
  · have hnot_sub : ¬ α ⊆ {x} := fun hsub ↦
      hαx ((A.isRelLowerSet_faces hfree.lower_mem).1.subset_singleton_iff.mp hsub)
    have hcol' := hrest (mem_deletion.mpr ⟨hxA, hnot_sub⟩)
    have hxβ : x ∈ β := hfree.lower_ssubset_upper.subset hxα
    have hσα_ne : (α.erase x).Nonempty :=
      erase_nonempty_of_ne_singleton (A.isRelLowerSet_faces hfree.lower_mem).1 hαx
    have hfree_link : IsFreePair (link A {x}) (α.erase x) (β.erase x) := by
      refine ⟨mem_link_nonempty.mpr ⟨hσα_ne, Finset.disjoint_singleton_right.mpr
          (Finset.notMem_erase x α),
          by simpa only [Finset.union_singleton, Finset.insert_erase hxα] using hfree.lower_mem⟩,
        mem_link_nonempty.mpr ⟨hσα_ne.mono (Finset.erase_subset_erase x
          hfree.lower_ssubset_upper.subset), Finset.disjoint_singleton_right.mpr
          (Finset.notMem_erase x β),
          by simpa only [Finset.union_singleton, Finset.insert_erase hxβ] using hfree.upper_mem⟩,
        ?_, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.erase_subset_erase x hfree.lower_ssubset_upper.subset, fun heq ↦ ?_⟩
        have heq' := congrArg (insert x) heq
        rw [Finset.insert_erase hxα, Finset.insert_erase hxβ] at heq'
        exact hfree.lower_ssubset_upper.ne heq'
      · intro ρ hρ hsub
        rw [mem_link, Finset.disjoint_singleton_right, Finset.union_singleton] at hρ
        have hsub' : α ⊆ insert x ρ := by
          rw [← Finset.insert_erase hxα]
          exact Finset.insert_subset_insert x hsub
        rcases hfree.eq_lower_or_eq_upper hρ.2.2 hsub' with h | h
        · exact Or.inl (by
            have := congrArg (fun s ↦ Finset.erase s x) h
            rwa [Finset.erase_insert hρ.2.1] at this)
        · exact Or.inr (by
            have := congrArg (fun s ↦ Finset.erase s x) h
            rwa [Finset.erase_insert hρ.2.1] at this)
    have hlink_del : link (deletion A α) {x} = deletion (link A {x}) (α.erase x) := by
      refine SetLike.ext fun ρ ↦ ?_
      simp only [mem_link, mem_deletion, Finset.disjoint_singleton_right, Finset.union_singleton]
      constructor
      · rintro ⟨⟨hρM, _⟩, hxρ, hρxM, hnotx⟩
        refine ⟨⟨hρM, hxρ, hρxM⟩, fun hsub ↦ hnotx ?_⟩
        rw [← Finset.insert_erase hxα]
        exact Finset.insert_subset_insert x hsub
      · rintro ⟨⟨hρM, hxρ, hρxM⟩, hnot⟩
        refine ⟨⟨hρM, fun hsub ↦ hnot ?_⟩, hxρ, hρxM, fun hsub ↦ hnot ?_⟩
        · exact (Finset.erase_subset x α).trans hsub
        · intro y hy
          have hy' := Finset.mem_of_mem_erase hy
          have hne := Finset.ne_of_mem_erase hy
          rcases Finset.mem_insert.mp (hsub hy') with rfl | hyρ
          · exact absurd rfl hne
          · exact hyρ
    exact Collapsible.of_elementaryCollapsesTo
      (ElementaryCollapsesTo.of_isFreePair hfree_link hlink_del) hcol'

/-- Lifting collapsibility of the link of `{x}` backwards along a collapse `U ⟶ V` preserving `{x}`
when every deleted face contains `x`. -/
private theorem collapsible_link_of_collapsesTo_mem
    {U V : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hUV : CollapsesTo U V) (hxU : ({x} : Finset ι) ∈ U) (hxV : ({x} : Finset ι) ∈ V)
    (hUVx : ∀ ω ∈ U, ω ∉ V → x ∈ ω) (hV : Collapsible (link V {x})) :
    Collapsible (link U {x}) := by
  induction hUV using CollapsesTo.trans_induction_on with
  | refl _ => exact hV
  | single hs =>
    exact collapsible_link_of_elementaryCollapsesTo hs hxU
      (fun h1 h2 ↦ hUVx _ h1 h2) (fun _ ↦ hV)
  | @trans U' W' V' hUW hWV ihUW ihWV =>
    by_cases hxW : ({x} : Finset ι) ∈ W'
    · refine ihUW hxU hxW (fun ω hωU hωW ↦ hUVx ω hωU (fun h ↦ hωW (hWV.le h))) ?_
      exact ihWV hxW hxV (fun ω hωW hωV ↦ hUVx ω (hUW.le hωW) hωV) hV
    · have hW_le_V : W' ≤ V' := by
        intro ω hωW
        by_contra hωV
        exact hxW (singleton_mem_of_mem hωW (hUVx ω (hUW.le hωW) hωV))
      have hWVeq : W' = V' := le_antisymm hW_le_V hWV.le
      subst hWVeq
      exact ihUW hxU hxV hUVx hV

/-- For any complex `M` all of whose faces outside `K₁` contain `x` (including `{x}` itself),
collapsing `M` to `K₁` forces `link M {x}` to be collapsible. -/
private theorem collapsible_link_of_collapsesTo
    {K₁ M : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hx : ({x} : Finset ι) ∉ K₁) (hcol : CollapsesTo M K₁)
    (hMx : ∀ ω ∈ M, ω ∉ K₁ → x ∈ ω) (hxM : ({x} : Finset ι) ∈ M) :
    Collapsible (link M {x}) := by
  have hmain : ∀ {A B : _root_.PreAbstractSimplicialComplex ι}, CollapsesTo A B →
      B = K₁ → (∀ ω ∈ A, ω ∉ K₁ → x ∈ ω) → ({x} : Finset ι) ∈ A →
      Collapsible (link A {x}) := by
    intro A B hAB
    induction hAB using CollapsesTo.trans_induction_on with
    | refl _ =>
      intro hB _ hxA
      subst hB
      exact absurd hxA hx
    | @single A' B' hstep =>
      intro hB hAx hxA
      subst B'
      exact collapsible_link_of_elementaryCollapsesTo hstep hxA
        (fun h1 h2 ↦ hAx _ h1 h2) (fun h ↦ absurd h hx)
    | @trans A' P' B' h1 h2 ih1 ih2 =>
      intro hB hAx hxA
      subst B'
      rcases eq_or_ne P' K₁ with rfl | hPK₁
      · exact ih1 rfl hAx hxA
      · have hPsub : P' ≤ A' := h1.le
        have hKP : K₁ ≤ P' := h2.le
        have hxP : ({x} : Finset ι) ∈ P' := by
          obtain ⟨σ, hσP, hσK₁⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hKP hPK₁.symm)
          exact singleton_mem_of_mem hσP (hAx σ (hPsub hσP) hσK₁)
        have hPx : ∀ ω ∈ P', ω ∉ K₁ → x ∈ ω := fun ω hω hω1 ↦ hAx ω (hPsub hω) hω1
        have hcolP : Collapsible (link P' {x}) := ih2 rfl hPx hxP
        exact collapsible_link_of_collapsesTo_mem h1 hxA hxP
          (fun ω hωA hωP ↦ hAx ω hωA (fun h ↦ hωP (hKP h))) hcolP
  exact hmain hcol rfl hMx hxM

/-- The link of `{x}` in `K₁ ⊔ coneOn K₂ x` equals `K₂` whenever `K₂ ≤ K₁` and `{x} ∉ K₁`. -/
private theorem link_sup_coneOn_eq
    {K₁ K₂ : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hle : K₂ ≤ K₁) (hx : ({x} : Finset ι) ∉ K₁) :
    link (K₁ ⊔ coneOn K₂ x) {x} = K₂ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_link_nonempty, Finset.disjoint_singleton_right, Finset.union_singleton]
  have hx2 : ({x} : Finset ι) ∉ K₂ := fun h ↦ hx (hle h)
  constructor
  · rintro ⟨hσne, hxσ, hmem | hmem⟩
    · exact absurd (singleton_mem_of_mem hmem (Finset.mem_insert_self x σ)) hx
    · rcases (mem_coneOn_iff_of_notMem hx2).mp hmem with ⟨hxnot, _⟩ | ⟨_, heq | herase⟩
      · exact absurd (Finset.mem_insert_self x σ) hxnot
      · exfalso
        obtain ⟨y, hy⟩ := hσne
        have hyx : y = x := Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hy)
        exact hxσ (hyx ▸ hy)
      · rwa [Finset.erase_insert hxσ] at herase
  · intro hσ
    exact ⟨(K₂.isRelLowerSet_faces hσ).1, notMem_of_singleton_notMem hx2 hσ,
      Or.inr (insert_mem_coneOn hσ)⟩

/-- **Relative cone-collapse equivalence**: if `K₂ ≤ K₁` and `{x} ∉ K₁`, then
`K₁ ⊔ coneOn K₂ x` collapses to `K₁` if and only if `K₂` is collapsible. -/
theorem collapsesTo_sup_coneOn_iff
    {K₁ K₂ : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hle : K₂ ≤ K₁) (hx : ({x} : Finset ι) ∉ K₁) :
    CollapsesTo (K₁ ⊔ coneOn K₂ x) K₁ ↔ Collapsible K₂ := by
  constructor
  · intro hcol
    have hMx : ∀ ω ∈ K₁ ⊔ coneOn K₂ x, ω ∉ K₁ → x ∈ ω := by
      rintro ω (hω | hω) hnot
      · exact (hnot hω).elim
      · rcases mem_coneOn_iff.mp hω with hω2 | rfl | ⟨_, _, rfl⟩
        · exact (hnot (hle hω2)).elim
        · exact Finset.mem_singleton_self x
        · exact Finset.mem_insert_self x _
    have hlink := collapsible_link_of_collapsesTo hx hcol hMx
      (Or.inr (apex_mem_coneOn K₂ x))
    rwa [link_sup_coneOn_eq hle hx] at hlink
  · intro hcol2
    obtain ⟨v, hv⟩ := collapsible_iff.mp hcol2
    have hvK₁ : ({v} : Finset ι) ∈ K₁ := hle (point_le_iff.mp hv.le)
    exact (hv.sup_coneOn hle hx).trans
      (CollapsesTo.single (elementaryCollapsesTo_sup_coneOn_point hvK₁ hx))

/-- **Cone-collapse equivalence**: if `{x} ∉ K`, then `coneOn K x` collapses to `K`
if and only if `K` is collapsible. -/
theorem collapsesTo_coneOn_iff
    {K : _root_.PreAbstractSimplicialComplex ι} {x : ι}
    (hx : ({x} : Finset ι) ∉ K) :
    CollapsesTo (coneOn K x) K ↔ Collapsible K := by
  have hsup : K ⊔ coneOn K x = coneOn K x := sup_eq_right.mpr (le_coneOn K x)
  simpa only [hsup] using collapsesTo_sup_coneOn_iff (le_refl K) hx

end ConeOn

/-! ### 2. Subdivision subcomplexes and Kozlov's subdivision collapse theorem -/

section SubdivisionCollapse

variable {ι : Type*}

/-- The barycentric subdivision of a subcomplex `P` viewed inside the barycentric subdivision
of `K`: chains of faces of `K` all of whose members belong to `P`. -/
def subdivisionSubcomplex (K P : _root_.PreAbstractSimplicialComplex ι) :
    _root_.PreAbstractSimplicialComplex (TauCeti.SetLike.Face K) where
  faces := {ρ | ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K ∧
    ∀ σ ∈ ρ, σ.val ∈ P}
  isRelLowerSet_faces := by
    rintro ρ ⟨hρK, hρP⟩
    have h :=
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K).isRelLowerSet_faces
    exact ⟨h.prop_of_mem hρK, fun τ hτρ hτ ↦
      ⟨h.mem_of_le hρK hτρ hτ, fun σ hσ ↦ hρP σ (hτρ hσ)⟩⟩

/-- Definitional equation for the face set of
`PreAbstractSimplicialComplex.subdivisionSubcomplex`. -/
theorem subdivisionSubcomplex_def (K P : _root_.PreAbstractSimplicialComplex ι) :
    (subdivisionSubcomplex K P).faces =
      {ρ | ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K ∧
        ∀ σ ∈ ρ, σ.val ∈ P} := by rfl

/-- Membership in `subdivisionSubcomplex K P`: `ρ` is a face of the barycentric subdivision of
`K` every face-vertex of which belongs to `P`. -/
@[simp, grind =]
theorem mem_subdivisionSubcomplex_iff {K P : _root_.PreAbstractSimplicialComplex ι}
    {ρ : Finset (TauCeti.SetLike.Face K)} :
    ρ ∈ subdivisionSubcomplex K P ↔
      ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K ∧
        ∀ σ ∈ ρ, σ.val ∈ P := by rfl

/-- `subdivisionSubcomplex K P` is a subcomplex of the barycentric subdivision of `K`. -/
theorem subdivisionSubcomplex_le (K P : _root_.PreAbstractSimplicialComplex ι) :
    subdivisionSubcomplex K P ≤
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex :=
  fun _ h ↦ h.1

/-- `subdivisionSubcomplex K K` is the entire barycentric subdivision of `K`. -/
@[simp]
theorem subdivisionSubcomplex_self (K : _root_.PreAbstractSimplicialComplex ι) :
    subdivisionSubcomplex K K =
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_subdivisionSubcomplex_iff,
    _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  exact ⟨And.left, fun h ↦ ⟨h, fun σ _ ↦ σ.property⟩⟩

/-- `subdivisionSubcomplex K` is monotone in its second argument. -/
theorem subdivisionSubcomplex_mono (K : _root_.PreAbstractSimplicialComplex ι)
    {P Q : _root_.PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    subdivisionSubcomplex K P ≤ subdivisionSubcomplex K Q :=
  fun _ ⟨hK, hP⟩ ↦ ⟨hK, fun σ hσ ↦ h (hP σ hσ)⟩

/-- If `{v} ∈ K`, then `subdivisionSubcomplex K (point v)` is the one-vertex complex at
`⟨{v}, hv⟩`. -/
theorem subdivisionSubcomplex_point {K : _root_.PreAbstractSimplicialComplex ι} {v : ι}
    (hv : ({v} : Finset ι) ∈ K) :
    subdivisionSubcomplex K (point v) = point ⟨{v}, hv⟩ := by
  classical
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_subdivisionSubcomplex_iff, mem_point,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
  constructor
  · rintro ⟨⟨hρne, _⟩, hρv⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun σ hσ ↦ ?_⟩
    · obtain ⟨σ, hσ⟩ := hρne
      have heq : σ = ⟨{v}, hv⟩ := Subtype.ext (mem_point.mp (hρv σ hσ))
      exact heq ▸ hσ
    · exact Subtype.ext (mem_point.mp (hρv σ hσ))
  · rintro rfl
    refine ⟨⟨Finset.singleton_nonempty _, by simp⟩, fun σ hσ ↦ ?_⟩
    rw [Finset.mem_singleton.mp hσ]
    exact mem_point.mpr rfl

/-- The canonical embedding `Face K₁ ↪ Face K₂` induced by `K₁ ≤ K₂`. -/
def faceInclusion {K₁ K₂ : _root_.PreAbstractSimplicialComplex ι} (h : K₁ ≤ K₂) :
    TauCeti.SetLike.Face K₁ ↪ TauCeti.SetLike.Face K₂ where
  toFun σ := ⟨σ.val, h σ.property⟩
  inj' _ _ heq := Subtype.ext (congrArg (fun x : TauCeti.SetLike.Face K₂ ↦ x.val) heq)

/-- The underlying finite set of `faceInclusion h σ` is `σ.1`. -/
@[simp]
theorem faceInclusion_coe {K₁ K₂ : _root_.PreAbstractSimplicialComplex ι} (h : K₁ ≤ K₂)
    (σ : TauCeti.SetLike.Face K₁) : (faceInclusion h σ : Finset ι) = σ.val := by rfl

/-- Relabeling `subdivisionSubcomplex K₁ P` along `faceInclusion h` (for `P ≤ K₁ ≤ K₂`) yields
`subdivisionSubcomplex K₂ P`. -/
theorem map_faceInclusion_subdivisionSubcomplex [DecidableEq ι]
    {K₁ K₂ P : _root_.PreAbstractSimplicialComplex ι} (h₁₂ : K₁ ≤ K₂) (hP : P ≤ K₁) :
    (subdivisionSubcomplex K₁ P).map (faceInclusion h₁₂) = subdivisionSubcomplex K₂ P := by
  classical
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_map_iff, mem_subdivisionSubcomplex_iff]
  constructor
  · rintro ⟨τ, ⟨hτ1, hτP⟩, rfl⟩
    rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hτ1 ⊢
    refine ⟨⟨hτ1.1.image _, fun σ hσ ω hω ↦ ?_⟩, fun σ hσ ↦ ?_⟩
    · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hσ
      obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hω
      exact hτ1.2 σ' hσ' ω' hω'
    · obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hσ
      exact hτP σ' hσ'
  · rintro ⟨hρ2, hρP⟩
    rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ2
    let τ : Finset (TauCeti.SetLike.Face K₁) :=
      ρ.attach.image fun σ ↦ ⟨σ.val.val, hP (hρP σ.val σ.property)⟩
    refine ⟨τ, ⟨?_, fun ω hω ↦ ?_⟩, ?_⟩
    · rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff']
      refine ⟨?_, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
      · obtain ⟨σ, hσ⟩ := hρ2.1
        exact ⟨⟨σ.val, hP (hρP σ hσ)⟩,
          Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩⟩
      · obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hω₁
        obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp hω₂
        exact hρ2.2 σ₁.val σ₁.property σ₂.val σ₂.property
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hω
      exact hρP σ.val σ.property
    · refine Finset.ext fun σ ↦ ?_
      simp only [τ, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨σ', hσ'⟩, rfl⟩, rfl⟩
        exact hσ'
      · intro hσ
        exact ⟨⟨σ.val, hP (hρP σ hσ)⟩, ⟨⟨σ, hσ⟩, rfl⟩, Subtype.ext rfl⟩

/-- When `K₁ ≤ K₂`, relabeling the barycentric subdivision of `K₁` along `faceInclusion h₁₂`
yields `subdivisionSubcomplex K₂ K₁`. -/
theorem map_faceInclusion_barycentricSubdivision [DecidableEq ι]
    {K₁ K₂ : _root_.PreAbstractSimplicialComplex ι} (h₁₂ : K₁ ≤ K₂) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K₁).toPreAbstractSimplicialComplex.map (faceInclusion h₁₂) =
        subdivisionSubcomplex K₂ K₁ := by
  rw [← subdivisionSubcomplex_self K₁]
  exact map_faceInclusion_subdivisionSubcomplex h₁₂ le_rfl

/-- If `K` has finitely many faces, then so does its barycentric subdivision. -/
theorem finite_faces_barycentricSubdivision {K : _root_.PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K).toPreAbstractSimplicialComplex.faces.Finite := by
  classical
  have hpow : (Finset.image Subtype.val ''
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex.faces).Finite := by
    refine hfin.toFinset.powerset.finite_toSet.subset ?_
    rintro _ ⟨ρ, _, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro s hs
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hs
    exact hfin.mem_toFinset.mpr σ.property
  exact Set.Finite.of_finite_image hpow (Finset.image_injective Subtype.val_injective).injOn

private theorem isCone_deletion_simplex [DecidableEq ι] {σ τ : Finset ι} (hσne : σ.Nonempty)
    {a : ι} (haτ : a ∈ τ) (haσ : a ∉ σ) :
    IsCone (deletion (simplex τ) σ) a where
  apex_mem := mem_deletion.mpr
    ⟨mem_simplex.mpr ⟨Finset.singleton_nonempty a, Finset.singleton_subset_iff.mpr haτ⟩,
      fun hsub ↦ by
        obtain ⟨y, hy⟩ := hσne
        exact haσ (Finset.mem_singleton.mp (hsub hy) ▸ hy)⟩
  insert_mem ω hω := by
    rw [mem_deletion, mem_simplex] at hω ⊢
    exact ⟨⟨Finset.insert_nonempty a ω, Finset.insert_subset haτ hω.1.2⟩,
      fun hsub ↦ hω.2 ((Finset.subset_insert_iff_of_notMem haσ).mp hsub)⟩

/-- For a free pair `(σ, τ)` in `M`, only finitely many chains in `Bd(M)` contain `σ` because
every member of such a chain is a subset of `τ`. -/
private theorem finite_incident_barycentricSubdivision_of_isFreePair
    {M : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hfree : IsFreePair M σ τ) :
    {ρ : Finset (TauCeti.SetLike.Face M) |
      ρ ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        M).toPreAbstractSimplicialComplex ∧
        (⟨σ, hfree.lower_mem⟩ : TauCeti.SetLike.Face M) ∈ ρ}.Finite := by
  classical
  refine Set.Finite.of_finite_image (f := Finset.image Subtype.val) ?_
    (Finset.image_injective Subtype.val_injective).injOn
  refine τ.powerset.powerset.finite_toSet.subset ?_
  rintro _ ⟨ρ, ⟨hρB, hvσρ⟩, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro s hs
  obtain ⟨ω, hωρ, rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.mem_powerset]
  rcases TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
      hρB hωρ hvσρ with h | h
  · exact h.trans hfree.lower_ssubset_upper.subset
  · rcases hfree.eq_lower_or_eq_upper ω.property h with heq | heq
    · exact heq ▸ hfree.lower_ssubset_upper.subset
    · exact heq ▸ Finset.Subset.rfl

/-- For a free pair `(σ, τ)` in `M`, the vertex `σ` is dominated by `τ` in `Bd(M)`. -/
private theorem dominated_barycentricSubdivision_of_isFreePair [DecidableEq ι]
    {M : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hfree : IsFreePair M σ τ)
    {ρ : Finset (TauCeti.SetLike.Face M)}
    (hρ : ρ ∈ (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      M).toPreAbstractSimplicialComplex)
    (hvσρ : (⟨σ, hfree.lower_mem⟩ : TauCeti.SetLike.Face M) ∈ ρ) :
    insert (⟨τ, hfree.upper_mem⟩ : TauCeti.SetLike.Face M) ρ ∈
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        M).toPreAbstractSimplicialComplex := by
  rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ ⊢
  refine ⟨Finset.insert_nonempty _ ρ, fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
  have hcmp : ∀ ω ∈ ρ, (ω : Finset ι) ⊆ τ ∨ τ ⊆ (ω : Finset ι) := by
    intro ω hωρ
    rcases hρ.2 ω hωρ ⟨σ, hfree.lower_mem⟩ hvσρ with h | h
    · exact Or.inl (h.trans hfree.lower_ssubset_upper.subset)
    · rcases hfree.eq_lower_or_eq_upper ω.property h with heq | heq
      · exact Or.inl (heq ▸ hfree.lower_ssubset_upper.subset)
      · exact Or.inl (heq ▸ Finset.Subset.rfl)
  rcases Finset.mem_insert.mp hω₁ with rfl | hω₁ <;>
    rcases Finset.mem_insert.mp hω₂ with rfl | hω₂
  · exact Or.inl Finset.Subset.rfl
  · exact (hcmp ω₂ hω₂).symm
  · exact hcmp ω₁ hω₁
  · exact hρ.2 ω₁ hω₁ ω₂ hω₂

/-- Deleting the vertex `vσ` from `Bd(M)` decomposes as the union of `Bd_M(del_M(σ))` with the
cone at `vτ` over `Bd_M(del_{Δ(τ)}(σ))`. -/
private theorem deletion_barycentricSubdivision_eq_sup_coneOn [DecidableEq ι]
    {M : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι}
    (hfree : IsFreePair M σ τ) :
    deletion (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      M).toPreAbstractSimplicialComplex {(⟨σ, hfree.lower_mem⟩ : TauCeti.SetLike.Face M)} =
      subdivisionSubcomplex M (deletion M σ) ⊔
        coneOn (subdivisionSubcomplex M (deletion (simplex τ) σ))
          (⟨τ, hfree.upper_mem⟩ : TauCeti.SetLike.Face M) := by
  let B :=
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      M).toPreAbstractSimplicialComplex
  let vσ : TauCeti.SetLike.Face M := ⟨σ, hfree.lower_mem⟩
  let vτ : TauCeti.SetLike.Face M := ⟨τ, hfree.upper_mem⟩
  have hv_ne : vτ ≠ vσ := fun h ↦ hfree.lower_ssubset_upper.ne (congrArg Subtype.val h).symm
  let H := deletion (simplex τ) σ
  have hH_le_del : H ≤ deletion M σ := by
    intro ω hω
    change ω ∈ deletion (simplex τ) σ at hω
    rw [mem_deletion, mem_simplex] at hω
    exact mem_deletion.mpr ⟨(M.isRelLowerSet_faces hfree.upper_mem).2 hω.1.2 hω.1.1, hω.2⟩
  let K₁ := subdivisionSubcomplex M (deletion M σ)
  let K₂ := subdivisionSubcomplex M H
  have hK₂K₁ : K₂ ≤ K₁ := subdivisionSubcomplex_mono M hH_le_del
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_deletion, Finset.singleton_subset_iff]
  change (ρ ∈ B ∧ vσ ∉ ρ) ↔ (ρ ∈ K₁ ∨ ρ ∈ coneOn K₂ vτ)
  constructor
  · rintro ⟨hρB, hvσρ⟩
    by_cases hvτρ : vτ ∈ ρ
    · refine Or.inr ?_
      by_cases hρeq : ρ = {vτ}
      · exact hρeq ▸ apex_mem_coneOn K₂ vτ
      · have herase_ne : (ρ.erase vτ).Nonempty :=
          erase_nonempty_of_ne_singleton (B.isRelLowerSet_faces hρB).1 hρeq
        have herase_K₂ : ρ.erase vτ ∈ K₂ := by
          rw [mem_subdivisionSubcomplex_iff]
          refine ⟨(B.isRelLowerSet_faces hρB).2 (Finset.erase_subset vτ ρ) herase_ne,
            fun ω hω ↦ ?_⟩
          have hωρ : ω ∈ ρ := Finset.mem_of_mem_erase hω
          have hω_ne_vτ : ω ≠ vτ := Finset.ne_of_mem_erase hω
          have hω_ne_vσ : ω ≠ vσ := fun h ↦ hvσρ (h ▸ hωρ)
          have hω_sub_τ : ω.val ⊆ τ := by
            have hρB' := hρB
            rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
              TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρB'
            rcases hρB'.2.total hωρ hvτρ with h | h
            · exact h
            · exact absurd (Subtype.ext (hfree.upper_maximal ω.property h)) hω_ne_vτ
          have hω_not_σ : ¬ σ ⊆ ω.val := fun hsub ↦ by
            rcases hfree.eq_lower_or_eq_upper ω.property hsub with h | h
            · exact hω_ne_vσ (Subtype.ext h)
            · exact hω_ne_vτ (Subtype.ext h)
          exact mem_deletion.mpr
            ⟨mem_simplex.mpr ⟨(M.isRelLowerSet_faces ω.property).1, hω_sub_τ⟩, hω_not_σ⟩
        rw [← Finset.insert_erase hvτρ]
        exact insert_mem_coneOn herase_K₂
    · refine Or.inl (mem_subdivisionSubcomplex_iff.mpr ⟨hρB, fun ω hω ↦ ?_⟩)
      rw [mem_deletion]
      refine ⟨ω.property, fun hsub ↦ ?_⟩
      rcases hfree.eq_lower_or_eq_upper ω.property hsub with h | h
      · exact hvσρ ((Subtype.ext h : ω = vσ) ▸ hω)
      · exact hvτρ ((Subtype.ext h : ω = vτ) ▸ hω)
  · rintro (hρ | hρ)
    · obtain ⟨hρB, hρdel⟩ := mem_subdivisionSubcomplex_iff.mp hρ
      exact ⟨hρB, fun hvσρ ↦ (mem_deletion.mp (hρdel vσ hvσρ)).2 Finset.Subset.rfl⟩
    · rcases mem_coneOn_iff.mp hρ with hρK₂ | rfl | ⟨ρ', hρ', rfl⟩
      · obtain ⟨hρB, hρdel⟩ := mem_subdivisionSubcomplex_iff.mp (hK₂K₁ hρK₂)
        exact ⟨hρB, fun hvσρ ↦ (mem_deletion.mp (hρdel vσ hvσρ)).2 Finset.Subset.rfl⟩
      · refine ⟨?_, fun h ↦ hv_ne (Finset.mem_singleton.mp h).symm⟩
        rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
        exact ⟨Finset.singleton_nonempty vτ, by simp⟩
      · obtain ⟨hρ'B, hρ'H⟩ := mem_subdivisionSubcomplex_iff.mp hρ'
        refine ⟨?_, fun h ↦ ?_⟩
        · change insert vτ ρ' ∈
              TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision M
          rw [TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hρ'B ⊢
          refine ⟨Finset.insert_nonempty vτ ρ', fun ω₁ hω₁ ω₂ hω₂ ↦ ?_⟩
          have hω_sub : ∀ ω ∈ ρ', (ω : Finset ι) ⊆ τ := fun ω hω ↦
            (mem_simplex.mp (mem_deletion.mp (hρ'H ω hω)).1).2
          rcases Finset.mem_insert.mp hω₁ with rfl | hω₁ <;>
            rcases Finset.mem_insert.mp hω₂ with rfl | hω₂
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inr (hω_sub ω₂ hω₂)
          · exact Or.inl (hω_sub ω₁ hω₁)
          · exact hρ'B.2 ω₁ hω₁ ω₂ hω₂
        · rcases Finset.mem_insert.mp h with h | h
          · exact hv_ne h.symm
          · exact (mem_deletion.mp (hρ'H vσ h)).2 Finset.Subset.rfl

/-- Core induction on `τ.card` for Kozlov's subdivision-collapse theorem: deleting
the free face `σ` of a free pair `(σ, τ)` in `M` induces a collapse from the barycentric
subdivision of `M` to `subdivisionSubcomplex M (deletion M σ)`. -/
private theorem elementaryCollapsesTo_barycentricSubdivision_aux :
    ∀ (n : ℕ) {M : _root_.PreAbstractSimplicialComplex ι} {σ τ : Finset ι},
      IsFreePair M σ τ → τ.card ≤ n →
      CollapsesTo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          M).toPreAbstractSimplicialComplex
        (subdivisionSubcomplex M (deletion M σ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M σ τ hfree hcard
    classical
    let B :=
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        M).toPreAbstractSimplicialComplex
    let vσ : TauCeti.SetLike.Face M := ⟨σ, hfree.lower_mem⟩
    let vτ : TauCeti.SetLike.Face M := ⟨τ, hfree.upper_mem⟩
    have hv_ne : vτ ≠ vσ := fun h ↦ hfree.lower_ssubset_upper.ne (congrArg Subtype.val h).symm
    -- Step 1: `vσ` is dominated by `vτ` in `B`, so deleting `vσ` is a simplicial collapse.
    have hstep1 : CollapsesTo B (deletion B {vσ}) :=
      collapsesTo_deletion_vertex_of_dominated hv_ne
        (finite_incident_barycentricSubdivision_of_isFreePair hfree)
        (fun _ hρ hvσρ ↦ dominated_barycentricSubdivision_of_isFreePair hfree hρ hvσρ)
    -- Step 2: `H = deletion (simplex τ) σ` is a finite cone whose faces have size `< τ.card`,
    -- so `Bd_M(H)` is collapsible by the strong induction hypothesis.
    let H := deletion (simplex τ) σ
    have hH_le_del : H ≤ deletion M σ := by
      intro ω hω
      change ω ∈ deletion (simplex τ) σ at hω
      rw [mem_deletion, mem_simplex] at hω
      exact mem_deletion.mpr ⟨(M.isRelLowerSet_faces hfree.upper_mem).2 hω.1.2 hω.1.1, hω.2⟩
    have hH_le_M : H ≤ M := hH_le_del.trans deletion_le
    obtain ⟨a, haτ, haσ⟩ := Finset.exists_of_ssubset hfree.lower_ssubset_upper
    have hσne : σ.Nonempty := (M.isRelLowerSet_faces hfree.lower_mem).1
    have hH_cone : IsCone H a := isCone_deletion_simplex hσne haτ haσ
    have hH_fin : H.faces.Finite := (finite_faces_simplex τ).subset deletion_le
    have hH_col : CollapsesTo H (point a) := hH_cone.collapsesTo_point hH_fin
    have hH_sd_col : CollapsesTo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          H).toPreAbstractSimplicialComplex
        (subdivisionSubcomplex H (point a)) := by
      have aux : ∀ {A B' : _root_.PreAbstractSimplicialComplex ι},
          CollapsesTo A B' → A ≤ H →
          CollapsesTo (subdivisionSubcomplex H A) (subdivisionSubcomplex H B') := by
        intro A B' hAB'
        induction hAB' using CollapsesTo.trans_induction_on with
        | refl _ => intro _; exact CollapsesTo.refl _
        | @single A' B'' hstep =>
          intro hA'H
          obtain ⟨σ', τ', hfree', rfl⟩ := hstep.exists_freePair_deletion
          have hτ'H : τ' ∈ H := hA'H hfree'.upper_mem
          have hτ'sub : τ' ⊂ τ := by
            change τ' ∈ deletion (simplex τ) σ at hτ'H
            rw [mem_deletion, mem_simplex] at hτ'H
            exact Finset.ssubset_iff_subset_ne.mpr ⟨hτ'H.1.2, fun heq ↦
              hτ'H.2 (heq ▸ hfree.lower_ssubset_upper.subset)⟩
          have hlt_n : τ'.card < n := (Finset.card_lt_card hτ'sub).trans_le hcard
          have hcolA := ih _ hlt_n hfree' le_rfl
          have hmap := hcolA.map (faceInclusion hA'H) (faceInclusion hA'H).injective
          rwa [map_faceInclusion_barycentricSubdivision hA'H,
            map_faceInclusion_subdivisionSubcomplex hA'H deletion_le] at hmap
        | @trans A' P' B'' h1 _ ih1 ih2 =>
          intro hA'H
          exact (ih1 hA'H).trans (ih2 (h1.le.trans hA'H))
      have hres := aux hH_col le_rfl
      rwa [subdivisionSubcomplex_self] at hres
    have haH : ({a} : Finset ι) ∈ H := hH_cone.apex_mem
    have hH_collapsible :
        Collapsible
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            H).toPreAbstractSimplicialComplex :=
      collapsible_iff.mpr
        ⟨⟨{a}, haH⟩, by simpa only [subdivisionSubcomplex_point haH] using hH_sd_col⟩
    have hMH_collapsible : Collapsible (subdivisionSubcomplex M H) := by
      rw [← map_faceInclusion_barycentricSubdivision hH_le_M]
      exact hH_collapsible.map _ (faceInclusion hH_le_M).injective
    -- Step 3: Decompose `deletion B {vσ}` as `Bd_M(deletion M σ) ⊔ coneOn (Bd_M(H)) vτ` and apply
    -- the relative cone-collapse characterization.
    let K₁ := subdivisionSubcomplex M (deletion M σ)
    let K₂ := subdivisionSubcomplex M H
    have hK₂K₁ : K₂ ≤ K₁ := subdivisionSubcomplex_mono M hH_le_del
    have hvτ_notMem : ({vτ} : Finset (TauCeti.SetLike.Face M)) ∉ K₁ := by
      intro h
      have hτ_del : τ ∈ deletion M σ := (mem_subdivisionSubcomplex_iff.mp h).2 vτ
        (Finset.mem_singleton_self vτ)
      exact (mem_deletion.mp hτ_del).2 hfree.lower_ssubset_upper.subset
    have hstep2 : CollapsesTo (deletion B {vσ}) K₁ := by
      rw [deletion_barycentricSubdivision_eq_sup_coneOn hfree]
      exact (collapsesTo_sup_coneOn_iff hK₂K₁ hvτ_notMem).mpr hMH_collapsible
    exact hstep1.trans hstep2

/-- An elementary collapse of `K` induces a collapse from the barycentric subdivision of `K` to
`subdivisionSubcomplex K L`. -/
theorem ElementaryCollapsesTo.barycentricSubdivision
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : ElementaryCollapsesTo K L) :
    CollapsesTo
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex
      (subdivisionSubcomplex K L) := by
  obtain ⟨σ, τ, hfree, rfl⟩ := h.exists_freePair_deletion
  exact elementaryCollapsesTo_barycentricSubdivision_aux τ.card hfree le_rfl

/-- **Kozlov's subdivision collapse theorem**: if `K` collapses to `L`, then the first
barycentric subdivision of `K` collapses to `subdivisionSubcomplex K L`. -/
theorem CollapsesTo.barycentricSubdivision
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    CollapsesTo
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex
      (subdivisionSubcomplex K L) := by
  classical
  have aux : ∀ {A B : _root_.PreAbstractSimplicialComplex ι},
      CollapsesTo A B → A ≤ K →
      CollapsesTo (subdivisionSubcomplex K A) (subdivisionSubcomplex K B) := by
    intro A B hAB
    induction hAB using CollapsesTo.trans_induction_on with
    | refl _ => intro _; exact CollapsesTo.refl _
    | @single A' B' hstep =>
      intro hA'K
      have hmap := hstep.barycentricSubdivision.map (faceInclusion hA'K)
        (faceInclusion hA'K).injective
      rwa [map_faceInclusion_barycentricSubdivision hA'K,
        map_faceInclusion_subdivisionSubcomplex hA'K hstep.le] at hmap
    | @trans A' P B' h1 _ ih1 ih2 =>
      intro hA'K
      exact (ih1 hA'K).trans (ih2 (h1.le.trans hA'K))
  have hres := aux h le_rfl
  rwa [subdivisionSubcomplex_self] at hres

/-- **Kozlov's subdivision collapse theorem (mapped form)**: if `K` collapses to `L`,
then the barycentric subdivision of `K` collapses to the barycentric subdivision of `L` embedded
along `faceInclusion h.le`. -/
theorem CollapsesTo.barycentricSubdivision_map [DecidableEq ι]
    {K L : _root_.PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    CollapsesTo
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex
      ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        L).toPreAbstractSimplicialComplex.map (faceInclusion h.le)) := by
  rw [map_faceInclusion_barycentricSubdivision h.le]
  exact h.barycentricSubdivision

/-- If `K` is collapsible, then its first barycentric subdivision is collapsible. -/
theorem Collapsible.barycentricSubdivision
    {K : _root_.PreAbstractSimplicialComplex ι} (h : Collapsible K) :
    Collapsible
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  have hvK : ({v} : Finset ι) ∈ K := point_le_iff.mp hv.le
  refine collapsible_iff.mpr ⟨⟨{v}, hvK⟩, ?_⟩
  rw [← subdivisionSubcomplex_point hvK]
  exact hv.barycentricSubdivision

end SubdivisionCollapse

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- `AbstractSimplicialComplex.subdivisionSubcomplex` coincides with
`PreAbstractSimplicialComplex.subdivisionSubcomplex` on the underlying precomplex. -/
@[simp]
theorem subdivisionSubcomplex_toPreAbstractSimplicialComplex
    (K : AbstractSimplicialComplex ι) (P : PreAbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.subdivisionSubcomplex P = K.subdivisionSubcomplex P := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_subdivisionSubcomplex_iff, mem_subdivisionSubcomplex_iff]
  rfl

/-- Relative Kozlov collapse theorem for `AbstractSimplicialComplex.subdivisionSubcomplex`: if
`K.toPreAbstractSimplicialComplex` collapses to `L`, then the barycentric subdivision of `K`
collapses to `K.subdivisionSubcomplex L`. -/
theorem collapsesTo_subdivisionSubcomplex
    {K : AbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex ι}
    (h : PreAbstractSimplicialComplex.CollapsesTo K.toPreAbstractSimplicialComplex L) :
    PreAbstractSimplicialComplex.CollapsesTo
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (K.subdivisionSubcomplex L) := by
  rw [← subdivisionSubcomplex_toPreAbstractSimplicialComplex]
  exact h.barycentricSubdivision

end AbstractSimplicialComplex
