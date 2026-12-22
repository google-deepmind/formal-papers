/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic

/-!
# Quantitative Collins CAD Bounds and Semi-Algebraic Bipartite Homogeneity

This module constructs the canonical deterministic Collins cylindrical algebraic decomposition
`MvPolynomial.collinsCAD` of `ℝ ^ n` adapted to any finite family `F` of real multivariate
polynomials, and proves its quantitative structural properties together with the
Alon–Pach–Pinchasi–Radoičić–Sharir semi-algebraic bipartite homogeneity theorem.

## Main declarations

- `MvPolynomial.collinsCAD`: canonical deterministic Collins CAD defined recursively on dimension
  `n` using `Finset.collinsProjection` and the unique delineation (`Delineation.instSubsingleton`),
  with `collinsCAD_zero`, `mem_collinsCAD_succ_iff`, `isCAD_collinsCAD`, `signInvariant_collinsCAD`,
  `isPartition_collinsCAD`, `finite_collinsCAD`, `isConnected_of_mem_collinsCAD`, and
  `nonempty_of_mem_collinsCAD`.
- `MvPolynomial.collinsCADCell`: unique cell of `collinsCAD n F` containing `x : Fin n → ℝ`, with
  `collinsCADCell_def`, `collinsCADCell_mem`, `mem_collinsCADCell`, `collinsCADCell_eq_of_mem`, and
  `collinsCAD_eq_range_collinsCADCell`.
- `MvPolynomial.collinsCAD_refines` and `MvPolynomial.collinsCADCell_anti`: refinement monotonicity.
- `MvPolynomial.exists_ncard_collinsCAD_le`: uniform cell-count bound in `(n, D, r)`.
- `MvPolynomial.exists_subset_card_le_mem_collinsCAD`: `2 ^ (n + 1) - 2` defining-set bound.
- `MvPolynomial.finTwoProdEquivSum`, `MvPolynomial.bipartitePolyEval`,
  `MvPolynomial.exists_signInvariant_bipartite_one`, and
  `MvPolynomial.exists_signInvariant_bipartite`: semi-algebraic bipartite homogeneity.
- `MvPolynomial.collinsCAD_one_X_zero_eq`, `MvPolynomial.ncard_collinsCAD_one_X_zero`, and
  `MvPolynomial.bipartitePolyEval_witness_finTwo`: concrete nontrivial witnesses.

## References

* Zhihan Jin, István Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*,
  arXiv:2208.01010 (2022) (source licensed under CC BY 4.0).
-/

public section

open Function Set TauCeti
open scoped Polynomial

namespace MvPolynomial

/-! ### 1. Canonical Deterministic Collins CAD -/

section CollinsCADDef

private noncomputable def collinsStepStack {n : ℕ}
    (G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))) (C : Set (Fin n → ℝ)) :
    Σ k : ℕ, Fin k → C → ℝ := by
  classical
  exact if hC : IsPreconnected C ∧
      ∀ q ∈ G.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval x q) C then
    let D := Classical.choice <|
      nonempty_delineation_of_signInvariant_collinsProjection (φ := RingHom.id ℝ) hC.1
        (fun q hq ↦ by simpa only [MvPolynomial.eval₂_id] using hC.2 q hq)
    ⟨D.count, D.root⟩
  else ⟨0, Fin.elim0⟩

/-- The canonical deterministic Collins cylindrical algebraic decomposition of `ℝ ^ n` adapted to a
finite polynomial family `F : Finset (MvPolynomial (Fin n) ℝ)`.

In dimension `0`, the decomposition is `{Set.univ}`. In dimension `n + 1`, each polynomial is
viewed as a univariate polynomial in `X 0` over `MvPolynomial (Fin n) ℝ` via
`MvPolynomial.finSuccEquiv ℝ n`, and over each base cell `C` of the recursive decomposition for
the Collins projection we lift by the stack of the unique delineation of the fibers over `C`. -/
noncomputable def collinsCAD :
    (n : ℕ) → Finset (MvPolynomial (Fin n) ℝ) → Set (Set (Fin n → ℝ))
  | 0, _ => {univ}
  | n + 1, F =>
    let G := F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
    ⋃ C ∈ collinsCAD n G.collinsProjection, stackCells C (collinsStepStack G C).2

@[simp, grind =]
theorem collinsCAD_zero (F : Finset (MvPolynomial (Fin 0) ℝ)) : collinsCAD 0 F = {univ} := by
  rw [collinsCAD]

private theorem collinsStepStack_eq {n : ℕ}
    {G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} {C : Set (Fin n → ℝ)}
    (hC : IsPreconnected C ∧
      ∀ q ∈ G.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval x q) C) :
    collinsStepStack G C =
      let D := Classical.choice <|
        nonempty_delineation_of_signInvariant_collinsProjection (φ := RingHom.id ℝ) hC.1
          (fun q hq ↦ by simpa only [MvPolynomial.eval₂_id] using hC.2 q hq)
      ⟨D.count, D.root⟩ := by
  classical
  simp only [collinsStepStack]
  exact dite_eq_left hC

private theorem isCAD_and_signInvariant_collinsCAD (n : ℕ) :
    ∀ F : Finset (MvPolynomial (Fin n) ℝ),
      IsCAD n (collinsCAD n F) ∧
        ∀ f ∈ F, ∀ E ∈ collinsCAD n F, SignInvariant (fun x ↦ MvPolynomial.eval x f) E := by
  induction n with
  | zero =>
    intro F
    refine ⟨by rw [collinsCAD_zero]; exact .zero, fun f _ E hE ↦ ?_⟩
    rw [collinsCAD_zero, mem_singleton_iff] at hE
    exact hE ▸ subsingleton_of_subsingleton.signInvariant
  | succ n ih =>
    intro F
    let e := (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
    let G := F.map e
    obtain ⟨h𝒟, hproj⟩ := ih G.collinsProjection
    have hcond (C : Set (Fin n → ℝ)) (hC : C ∈ collinsCAD n G.collinsProjection) :
        IsPreconnected C ∧
          ∀ q ∈ G.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval x q) C :=
      ⟨(h𝒟.isConnected hC).isPreconnected, fun q hq ↦ hproj q hq C hC⟩
    have hsemi (C : Set (Fin n → ℝ)) (hC : C ∈ collinsCAD n G.collinsProjection) :
        IsSemialgebraicStack C (collinsStepStack G C).2 := by
      rw [collinsStepStack_eq (hcond C hC)]
      exact Delineation.isSemialgebraicStack (h𝒟.isSemialgebraic hC) (Classical.choice _)
    refine ⟨?_, fun f hf E hE ↦ ?_⟩
    · rw [collinsCAD]
      exact IsCAD.succ (fun C ↦ (collinsStepStack G C).1) (fun C ↦ (collinsStepStack G C).2)
        h𝒟 hsemi
    · rw [collinsCAD] at hE
      obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hE
      rw [collinsStepStack_eq (hcond C hC)] at hEC
      have hfG : MvPolynomial.finSuccEquiv ℝ n f ∈ G := Finset.mem_map_of_mem e hf
      simpa only [MvPolynomial.eval₂_id] using
        Delineation.signInvariant_eval₂_of_mem_stackCells (Classical.choice _) hfG hEC

/-- The canonical Collins decomposition `collinsCAD n F` is a cylindrical algebraic decomposition
of `ℝ ^ n`. -/
theorem isCAD_collinsCAD (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) :
    IsCAD n (collinsCAD n F) :=
  (isCAD_and_signInvariant_collinsCAD n F).1

/-- Every polynomial in `F` is sign-invariant on every cell of `collinsCAD n F`. -/
theorem signInvariant_collinsCAD {n : ℕ} {F : Finset (MvPolynomial (Fin n) ℝ)}
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ F) {E : Set (Fin n → ℝ)}
    (hE : E ∈ collinsCAD n F) : SignInvariant (fun x ↦ MvPolynomial.eval x f) E :=
  (isCAD_and_signInvariant_collinsCAD n F).2 f hf E hE

/-- The cells of `collinsCAD n F` partition `ℝ ^ n`. -/
theorem isPartition_collinsCAD (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) :
    Setoid.IsPartition (collinsCAD n F) :=
  (isCAD_collinsCAD n F).isPartition

/-- The canonical Collins decomposition has finitely many cells. -/
theorem finite_collinsCAD (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) :
    (collinsCAD n F).Finite :=
  (isCAD_collinsCAD n F).finite

/-- Every cell of `collinsCAD n F` is connected. -/
theorem isConnected_of_mem_collinsCAD {n : ℕ} {F : Finset (MvPolynomial (Fin n) ℝ)}
    {E : Set (Fin n → ℝ)} (hE : E ∈ collinsCAD n F) : IsConnected E :=
  (isCAD_collinsCAD n F).isConnected hE

/-- Every cell of `collinsCAD n F` is nonempty. -/
theorem nonempty_of_mem_collinsCAD {n : ℕ} {F : Finset (MvPolynomial (Fin n) ℝ)}
    {E : Set (Fin n → ℝ)} (hE : E ∈ collinsCAD n F) : E.Nonempty :=
  (isConnected_of_mem_collinsCAD hE).nonempty

/-- Membership in `collinsCAD (n + 1) F` is equivalent to belonging to the stack of the unique
delineation of `F.map (finSuccEquiv ℝ n)` over a cell of the projected Collins CAD. -/
theorem mem_collinsCAD_succ_iff {n : ℕ} {F : Finset (MvPolynomial (Fin (n + 1)) ℝ)}
    {E : Set (Fin (n + 1) → ℝ)} :
    E ∈ collinsCAD (n + 1) F ↔
      ∃ C ∈ collinsCAD n
          (F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding).collinsProjection,
        ∃ D : Delineation (fun (p : F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding)
          (x : C) ↦ p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val)),
          E ∈ stackCells C D.root := by
  let G := F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
  have hcond {C : Set (Fin n → ℝ)} (hC : C ∈ collinsCAD n G.collinsProjection) :
      IsPreconnected C ∧
        ∀ q ∈ G.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval x q) C :=
    ⟨(isConnected_of_mem_collinsCAD hC).isPreconnected, fun q hq ↦ signInvariant_collinsCAD hq hC⟩
  rw [collinsCAD]
  constructor
  · intro hE
    obtain ⟨C, hC, hEC⟩ := mem_iUnion₂.1 hE
    rw [collinsStepStack_eq (hcond hC)] at hEC
    exact ⟨C, hC, _, hEC⟩
  · rintro ⟨C, hC, D, hE⟩
    have : Nonempty C := (nonempty_of_mem_collinsCAD hC).to_subtype
    refine mem_iUnion₂.2 ⟨C, hC, ?_⟩
    rw [collinsStepStack_eq (hcond hC)]
    dsimp only
    rwa [Subsingleton.elim (Classical.choice _) D]

private theorem nonempty_delineation_of_mem_collinsCAD_proj {n : ℕ}
    {F : Finset (MvPolynomial (Fin (n + 1)) ℝ)} {C : Set (Fin n → ℝ)}
    (hC : C ∈ collinsCAD n
      (F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding).collinsProjection) :
    Nonempty (Delineation (fun (p : F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding)
      (x : C) ↦ p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val))) :=
  nonempty_delineation_of_signInvariant_collinsProjection (φ := RingHom.id ℝ)
    (isConnected_of_mem_collinsCAD hC).isPreconnected
    (fun q hq ↦ by simpa only [MvPolynomial.eval₂_id] using signInvariant_collinsCAD hq hC)

/-- The unique cell of `collinsCAD n F` containing the point `x : Fin n → ℝ`. -/
noncomputable def collinsCADCell (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  ((isPartition_collinsCAD n F).2 x).choose

theorem collinsCADCell_def (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    collinsCADCell n F x = ((isPartition_collinsCAD n F).2 x).choose := by
  rw [collinsCADCell]

@[simp]
theorem collinsCADCell_mem (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    collinsCADCell n F x ∈ collinsCAD n F :=
  ((isPartition_collinsCAD n F).2 x).choose_spec.1.1

@[simp]
theorem mem_collinsCADCell (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    x ∈ collinsCADCell n F x :=
  ((isPartition_collinsCAD n F).2 x).choose_spec.1.2

/-- Any cell of `collinsCAD n F` containing `x` equals `collinsCADCell n F x`. -/
theorem collinsCADCell_eq_of_mem {n : ℕ} {F : Finset (MvPolynomial (Fin n) ℝ)}
    {E : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hE : E ∈ collinsCAD n F) (hx : x ∈ E) :
    collinsCADCell n F x = E :=
  (((isPartition_collinsCAD n F).2 x).choose_spec.2 E ⟨hE, hx⟩).symm

/-- The cells of `collinsCAD n F` are precisely the range of `collinsCADCell n F`. -/
theorem collinsCAD_eq_range_collinsCADCell (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)) :
    collinsCAD n F = range (collinsCADCell n F) := by
  ext E
  refine ⟨fun hE ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ collinsCADCell_mem n F x⟩
  obtain ⟨x, hx⟩ := nonempty_of_mem_collinsCAD hE
  exact ⟨x, collinsCADCell_eq_of_mem hE hx⟩

end CollinsCADDef

/-! ### 2. Refinement Monotonicity -/

section Refinement

private theorem exists_threshold_of_antitone {k : ℕ} (P : Fin k → Prop)
    (hP : ∀ {i j : Fin k}, i ≤ j → P j → P i) :
    ∃ l : Fin (k + 1), ∀ i : Fin k, (i.castSucc < l ↔ P i) ∧ (l ≤ i.castSucc ↔ ¬ P i) := by
  classical
  let s := Finset.univ.filter P
  have hs_le : s.card ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨⟨s.card, Nat.lt_succ_of_le hs_le⟩, fun i ↦ ?_⟩
  have hlt : (i.castSucc : Fin (k + 1)) < ⟨s.card, Nat.lt_succ_of_le hs_le⟩ ↔ P i := by
    simp only [Fin.lt_def, Fin.val_castSucc]
    refine ⟨fun h ↦ by_contra fun hPi ↦ ?_, fun hPi ↦ ?_⟩
    · have hsub : s ⊆ Finset.Iio i := fun a ha ↦ Finset.mem_Iio.2 <| by_contra fun hge ↦
        hPi (hP (le_of_not_gt hge) (Finset.mem_filter.1 ha).2)
      have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
    · have hsub : Finset.Iic i ⊆ s := fun a ha ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ a, hP (Finset.mem_Iic.1 ha) hPi⟩
      have := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega
  exact ⟨hlt, by rw [← not_lt, hlt]⟩

private theorem exists_strictMono_root_eq_of_subset {n : ℕ}
    {G₁ G₂ : Finset (Polynomial (MvPolynomial (Fin n) ℝ))} (hG : G₁ ⊆ G₂)
    {C₁ C₂ : Set (Fin n → ℝ)} (hC₂ : IsConnected C₂) (hC₂₁ : C₂ ⊆ C₁)
    (D₁ : Delineation
      (fun (p : G₁) (x : C₁) ↦ p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val)))
    (D₂ : Delineation
      (fun (p : G₂) (x : C₂) ↦ p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val))) :
    ∃ σ : Fin D₁.count → Fin D₂.count, StrictMono σ ∧
      ∀ i (x : C₂), D₁.root i ⟨x.val, hC₂₁ x.property⟩ = D₂.root (σ i) x := by
  have hconn : ConnectedSpace C₂ := isConnected_iff_connectedSpace.1 hC₂
  let D₁' := D₁.comp (Set.inclusion hC₂₁) (continuous_inclusion hC₂₁)
  have hcount : D₁'.count = D₁.count := D₁.comp_count _ _
  have hex (i : Fin D₁'.count) : ∃ j : Fin D₂.count, ∀ x : C₂, D₁'.root i x = D₂.root j x := by
    have hcover (x : C₂) : ∃ j : Fin D₂.count, D₁'.root i x = D₂.root j x := by
      have hmem : D₁'.root i x ∈ range (fun a ↦ D₁'.root a x) := ⟨i, rfl⟩
      rw [D₁'.range_root x] at hmem
      obtain ⟨p, hp0, hproot⟩ := hmem
      obtain ⟨j, hj⟩ := D₂.exists_root_eq ⟨p.val, hG p.property⟩ x hp0 (D₁'.root i x) hproot
      exact ⟨j, hj.symm⟩
    let S (j : Fin D₂.count) : Set C₂ := {x | D₁'.root i x = D₂.root j x}
    have hclosed (j : Fin D₂.count) : IsClosed (S j) :=
      isClosed_eq (D₁'.continuous_root i) (D₂.continuous_root j)
    obtain ⟨x₀⟩ := hconn.toNonempty
    obtain ⟨j₀, hj₀⟩ := hcover x₀
    have hopen : IsOpen (S j₀) := by
      rw [← isClosed_compl_iff]
      have hcompl : (S j₀)ᶜ = ⋃ j ∈ ({j : Fin D₂.count | j ≠ j₀} : Set _), S j := by
        ext x; simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq]
        refine ⟨fun hx ↦ ?_, fun ⟨j, hne, hj⟩ hx ↦
          hne ((D₂.strictMono_root x).injective (hj.symm.trans hx))⟩
        obtain ⟨j, hj⟩ := hcover x; exact ⟨j, fun h ↦ hx (h ▸ hj), hj⟩
      rw [hcompl]
      exact (toFinite _).isClosed_biUnion fun j _ ↦ hclosed j
    have huniv : S j₀ = univ :=
      (isClopen_iff.1 ⟨hclosed j₀, hopen⟩).resolve_left (Set.Nonempty.ne_empty ⟨x₀, hj₀⟩)
    exact ⟨j₀, fun x ↦ show x ∈ S j₀ by rw [huniv]; exact mem_univ x⟩
  choose σ' hσ' using hex
  let σ : Fin D₁.count → Fin D₂.count := fun i ↦ σ' (Fin.cast hcount.symm i)
  have hσ (i : Fin D₁.count) (x : C₂) : D₁.root i ⟨x.val, hC₂₁ x.property⟩ = D₂.root (σ i) x := by
    simpa [σ, D₁', D₁.comp_root] using hσ' (Fin.cast hcount.symm i) x
  refine ⟨σ, fun i₁ i₂ hlt ↦ ?_, hσ⟩
  obtain ⟨x₀⟩ := hconn.toNonempty
  have h1 : D₂.root (σ i₁) x₀ < D₂.root (σ i₂) x₀ := by
    rw [← hσ i₁ x₀, ← hσ i₂ x₀]; exact D₁.strictMono_root ⟨x₀.val, hC₂₁ x₀.property⟩ hlt
  exact by_contra fun hge ↦ not_lt.2 ((D₂.strictMono_root x₀).monotone (le_of_not_gt hge)) h1

/-- **Refinement monotonicity of `collinsCAD`.** Enlarging the polynomial family refines the
canonical Collins decomposition: every cell of `collinsCAD n F₂` is contained in a cell of
`collinsCAD n F₁` whenever `F₁ ⊆ F₂`. -/
theorem collinsCAD_refines {n : ℕ} {F₁ F₂ : Finset (MvPolynomial (Fin n) ℝ)} (hF : F₁ ⊆ F₂)
    {E₂ : Set (Fin n → ℝ)} (hE₂ : E₂ ∈ collinsCAD n F₂) :
    ∃ E₁ ∈ collinsCAD n F₁, E₂ ⊆ E₁ := by
  induction n with
  | zero =>
    rw [collinsCAD_zero, mem_singleton_iff] at hE₂
    exact ⟨univ, by simp, hE₂.subset⟩
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
    have hG : F₁.map e ⊆ F₂.map e := Finset.map_subset_map.2 hF
    obtain ⟨C₂, hC₂, D₂, hE₂s⟩ := mem_collinsCAD_succ_iff.1 hE₂
    obtain ⟨C₁, hC₁, hC₂₁⟩ := ih (Finset.collinsProjection_mono hG) hC₂
    obtain ⟨D₁⟩ := nonempty_delineation_of_mem_collinsCAD_proj hC₁
    obtain ⟨σ, hσ_mono, hσ_eq⟩ :=
      exists_strictMono_root_eq_of_subset hG (isConnected_of_mem_collinsCAD hC₂) hC₂₁ D₁ D₂
    rcases mem_stackCells.1 hE₂s with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hj : ∃ i, σ i = j
      · obtain ⟨i, rfl⟩ := hj
        refine ⟨cylinder C₁ '' sectionSet D₁.root i,
          mem_collinsCAD_succ_iff.2 ⟨C₁, hC₁, D₁, image_cylinder_sectionSet_mem_stackCells i⟩,
          fun y hy ↦ ?_⟩
        obtain ⟨hyC₂, hysec⟩ := mem_image_cylinder.1 hy
        refine mem_image_cylinder.2 ⟨hC₂₁ hyC₂, ?_⟩
        rw [mem_sectionSet] at hysec ⊢; rwa [hσ_eq i ⟨Fin.tail y, hyC₂⟩]
      · push Not at hj
        obtain ⟨l, hl⟩ := exists_threshold_of_antitone (fun i : Fin D₁.count ↦ σ i < j)
          (fun hle hlt ↦ lt_of_le_of_lt (hσ_mono.monotone hle) hlt)
        refine ⟨cylinder C₁ '' sectorSet D₁.root l,
          mem_collinsCAD_succ_iff.2 ⟨C₁, hC₁, D₁, image_cylinder_sectorSet_mem_stackCells l⟩,
          fun y hy ↦ ?_⟩
        obtain ⟨hyC₂, hysec⟩ := mem_image_cylinder.1 hy
        rw [mem_sectionSet] at hysec
        refine mem_image_cylinder.2 ⟨hC₂₁ hyC₂, mem_sectorSet.2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
        · rw [hσ_eq i ⟨Fin.tail y, hyC₂⟩, ← hysec]
          exact D₂.strictMono_root ⟨Fin.tail y, hyC₂⟩ ((hl i).1.1 hi)
        · rw [hσ_eq i ⟨Fin.tail y, hyC₂⟩, ← hysec]
          exact D₂.strictMono_root ⟨Fin.tail y, hyC₂⟩
            (lt_of_le_of_ne (not_lt.1 ((hl i).2.1 hi)) (hj i).symm)
    · obtain ⟨l, hl⟩ := exists_threshold_of_antitone
        (fun i : Fin D₁.count ↦ (σ i).castSucc < j)
        (fun hle hlt ↦ lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 (hσ_mono.monotone hle)) hlt)
      refine ⟨cylinder C₁ '' sectorSet D₁.root l,
        mem_collinsCAD_succ_iff.2 ⟨C₁, hC₁, D₁, image_cylinder_sectorSet_mem_stackCells l⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨hyC₂, hysec⟩ := mem_image_cylinder.1 hy
      rw [mem_sectorSet] at hysec
      refine mem_image_cylinder.2 ⟨hC₂₁ hyC₂, mem_sectorSet.2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
      · rw [hσ_eq i ⟨Fin.tail y, hyC₂⟩]; exact hysec.1 (σ i) ((hl i).1.1 hi)
      · rw [hσ_eq i ⟨Fin.tail y, hyC₂⟩]; exact hysec.2 (σ i) (not_lt.1 ((hl i).2.1 hi))

/-- Enlarging the polynomial family shrinks the canonical Collins CAD cell containing any point. -/
theorem collinsCADCell_anti {n : ℕ} {F₁ F₂ : Finset (MvPolynomial (Fin n) ℝ)} (hF : F₁ ⊆ F₂)
    (x : Fin n → ℝ) : collinsCADCell n F₂ x ⊆ collinsCADCell n F₁ x := by
  obtain ⟨E₁, hE₁, hsub⟩ := collinsCAD_refines hF (collinsCADCell_mem n F₂ x)
  rwa [collinsCADCell_eq_of_mem hE₁ (hsub (mem_collinsCADCell n F₂ x))]

end Refinement

/-! ### 3. Uniform Cell-Count Bound -/

section CellCountBound

private theorem natDegree_finSuccEquiv_le_totalDegree {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ n f).natDegree ≤ f.totalDegree := by
  by_cases h0 : MvPolynomial.finSuccEquiv ℝ n f = 0
  · simp [h0]
  · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f
      (MvPolynomial.finSuccEquiv ℝ n f).natDegree (Polynomial.leadingCoeff_ne_zero.2 h0)
    omega

private theorem totalDegree_coeff_finSuccEquiv_le {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (i : ℕ) : ((MvPolynomial.finSuccEquiv ℝ n f).coeff i).totalDegree ≤ f.totalDegree := by
  by_cases h0 : (MvPolynomial.finSuccEquiv ℝ n f).coeff i = 0
  · simp [h0]
  · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f i h0; omega

private theorem card_reducta_le {R : Type*} [Semiring R] (p : R[X]) :
    p.reducta.card ≤ p.natDegree + 2 := by
  classical
  have hsub : p.reducta ⊆ (Finset.range (p.natDegree + 2)).image p.reductum := fun r hr ↦ by
    obtain ⟨k, rfl⟩ := Polynomial.mem_reducta.1 hr
    refine Finset.mem_image.2 ⟨min k (p.natDegree + 1), Finset.mem_range.2 (by omega), ?_⟩
    rw [← Polynomial.reductum_reductum, Polynomial.reductum_natDegree_add_one]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem natDegree_reducta_le {R : Type*} [Semiring R] {p r : R[X]}
    (hr : r ∈ p.reducta) : r.natDegree ≤ p.natDegree := by
  obtain ⟨k, rfl⟩ := Polynomial.mem_reducta.1 hr
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
  rw [Polynomial.coeff_reductum]; split_ifs
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
  · rfl

private theorem totalDegree_coeff_reducta_le {n D : ℕ}
    {p r : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hp : ∀ i, (p.coeff i).totalDegree ≤ D) (hr : r ∈ p.reducta) (i : ℕ) :
    (r.coeff i).totalDegree ≤ D := by
  obtain ⟨k, rfl⟩ := Polynomial.mem_reducta.1 hr
  rw [Polynomial.coeff_reductum]; split_ifs <;> simp [hp]

private theorem totalDegree_coeff_derivative_le {n D : ℕ}
    {r : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hr : ∀ i, (r.coeff i).totalDegree ≤ D) (i : ℕ) :
    (r.derivative.coeff i).totalDegree ≤ D := by
  rw [Polynomial.coeff_derivative,
    show ((i : MvPolynomial (Fin n) ℝ) + 1) = MvPolynomial.C ((i : ℝ) + 1) by simp]
  exact (MvPolynomial.totalDegree_mul _ _).trans <| by
    rw [MvPolynomial.totalDegree_C, add_zero]; exact hr (i + 1)

private theorem totalDegree_psc_le {n D m k j : ℕ}
    {r s : Polynomial (MvPolynomial (Fin n) ℝ)}
    (hr : ∀ i, (r.coeff i).totalDegree ≤ D) (hs : ∀ i, (s.coeff i).totalDegree ≤ D)
    (hm : m ≤ D) (hk : k ≤ D) :
    (Polynomial.psc r s m k j).totalDegree ≤ 2 * D ^ 2 := by
  rw [Polynomial.psc_def, Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hsign : ((Equiv.Perm.sign σ : ℤ) •
      ∏ a : Fin ((m - j) + (k - j)), Polynomial.subresultantMatrix r s m k j (σ a) a).totalDegree ≤
      (∏ a : Fin ((m - j) + (k - j)),
        Polynomial.subresultantMatrix r s m k j (σ a) a).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simp [h, MvPolynomial.totalDegree_neg]
  refine hsign.trans ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  have hentry (a b : Fin ((m - j) + (k - j))) :
      (Polynomial.subresultantMatrix r s m k j a b).totalDegree ≤ D := by
    induction b using Fin.addCases with
    | left b => rw [Polynomial.subresultantMatrix_castAdd]; split_ifs <;> simp [hs]
    | right b => rw [Polynomial.subresultantMatrix_natAdd]; split_ifs <;> simp [hr]
  calc ∑ a : Fin ((m - j) + (k - j)),
        (Polynomial.subresultantMatrix r s m k j (σ a) a).totalDegree
      ≤ ∑ _a : Fin ((m - j) + (k - j)), D := Finset.sum_le_sum fun a _ ↦ hentry (σ a) a
    _ = ((m - j) + (k - j)) * D := by simp
    _ ≤ (2 * D) * D := Nat.mul_le_mul_right D (by omega)
    _ = 2 * D ^ 2 := by ring

private theorem totalDegree_mem_collinsProjection_le {n D : ℕ}
    {G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hdeg : ∀ p ∈ G, p.natDegree ≤ D)
    (hcoeff : ∀ p ∈ G, ∀ i, (p.coeff i).totalDegree ≤ D)
    {q : MvPolynomial (Fin n) ℝ} (hq : q ∈ G.collinsProjection) :
    q.totalDegree ≤ 2 * D ^ 2 + D := by
  rcases Finset.mem_collinsProjection.1 hq with
    ⟨p, hp, r, hr, i, -, rfl⟩ |
    ⟨p, hp, r, hr, j, -, rfl⟩ |
    ⟨p, hp, r, hr, p', hp', s, hs, j, -, rfl⟩
  · exact (totalDegree_coeff_reducta_le (hcoeff p hp) hr i).trans (Nat.le_add_left D _)
  · have hrc := totalDegree_coeff_reducta_le (hcoeff p hp) hr
    have hrdeg := (natDegree_reducta_le hr).trans (hdeg p hp)
    exact (totalDegree_psc_le hrc (totalDegree_coeff_derivative_le hrc) hrdeg
      (((Polynomial.natDegree_derivative_le r).trans (Nat.sub_le _ _)).trans hrdeg)).trans
      (Nat.le_add_right _ D)
  · exact (totalDegree_psc_le (totalDegree_coeff_reducta_le (hcoeff p hp) hr)
      (totalDegree_coeff_reducta_le (hcoeff p' hp') hs)
      ((natDegree_reducta_le hr).trans (hdeg p hp))
      ((natDegree_reducta_le hs).trans (hdeg p' hp'))).trans (Nat.le_add_right _ D)

private theorem card_biUnion_range_image_le {α β : Type*} [DecidableEq β]
    (T : Finset α) (m : α → ℕ) (f : α → ℕ → β) (D : ℕ) (hm : ∀ u ∈ T, m u ≤ D) :
    (T.biUnion fun u ↦ (Finset.range (m u + 1)).image (f u)).card ≤ T.card * (D + 1) := by
  calc _ ≤ ∑ u ∈ T, ((Finset.range (m u + 1)).image (f u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ T, (D + 1) := Finset.sum_le_sum fun u hu ↦ Finset.card_image_le.trans <| by
        rw [Finset.card_range]; exact Nat.add_le_add_right (hm u hu) 1
    _ = T.card * (D + 1) := by simp

private theorem card_collinsProjection_le {n D r : ℕ}
    {G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hcard : G.card ≤ r) (hdeg : ∀ p ∈ G, p.natDegree ≤ D) :
    G.collinsProjection.card ≤
      2 * (r * (D + 2)) * (D + 1) + (r * (D + 2)) ^ 2 * (D + 1) := by
  classical
  let T := G.biUnion Polynomial.reducta
  have hT_card : T.card ≤ r * (D + 2) := by
    calc T.card ≤ ∑ p ∈ G, p.reducta.card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ G, (D + 2) := Finset.sum_le_sum fun p hp ↦
          (card_reducta_le p).trans (Nat.add_le_add_right (hdeg p hp) 2)
      _ = G.card * (D + 2) := by simp
      _ ≤ r * (D + 2) := Nat.mul_le_mul_right (D + 2) hcard
  have hT_deg {u} (hu : u ∈ T) : u.natDegree ≤ D := by
    obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.1 hu
    exact (natDegree_reducta_le hup).trans (hdeg p hp)
  let S₁ := T.biUnion fun u ↦ (Finset.range (u.natDegree + 1)).image u.coeff
  let S₂ := T.biUnion fun u ↦
    (Finset.range (min u.natDegree u.derivative.natDegree + 1)).image
      (Polynomial.psc u u.derivative u.natDegree u.derivative.natDegree)
  let S₃ := T.biUnion fun u ↦ T.biUnion fun v ↦
    (Finset.range (min u.natDegree v.natDegree + 1)).image
      (Polynomial.psc u v u.natDegree v.natDegree)
  have hsub : G.collinsProjection ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro a ha
    rcases Finset.mem_collinsProjection.1 ha with
      ⟨p, hp, u, hu, i, hi, rfl⟩ |
      ⟨p, hp, u, hu, j, hj, rfl⟩ |
      ⟨p, hp, u, hu, q, hq, v, hv, j, hj, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ <| Finset.mem_biUnion.2
        ⟨u, Finset.mem_biUnion.2 ⟨p, hp, hu⟩,
          Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ <| Finset.mem_biUnion.2
        ⟨u, Finset.mem_biUnion.2 ⟨p, hp, hu⟩,
          Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩)
    · exact Finset.mem_union_right _ <| Finset.mem_biUnion.2
        ⟨u, Finset.mem_biUnion.2 ⟨p, hp, hu⟩, Finset.mem_biUnion.2
          ⟨v, Finset.mem_biUnion.2 ⟨q, hq, hv⟩,
            Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩⟩⟩
  have hS₁ : S₁.card ≤ T.card * (D + 1) :=
    card_biUnion_range_image_le T Polynomial.natDegree (fun u ↦ u.coeff) D fun u hu ↦ hT_deg hu
  have hS₂ : S₂.card ≤ T.card * (D + 1) :=
    card_biUnion_range_image_le T (fun u ↦ min u.natDegree u.derivative.natDegree)
      (fun u ↦ Polynomial.psc u u.derivative u.natDegree u.derivative.natDegree) D
      fun u hu ↦ (min_le_left _ _).trans (hT_deg hu)
  have hS₃ : S₃.card ≤ T.card ^ 2 * (D + 1) := by
    calc S₃.card ≤ ∑ u ∈ T, (T.biUnion fun v ↦
          (Finset.range (min u.natDegree v.natDegree + 1)).image
            (Polynomial.psc u v u.natDegree v.natDegree)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ T, T.card * (D + 1) := Finset.sum_le_sum fun u hu ↦
          card_biUnion_range_image_le T (fun v ↦ min u.natDegree v.natDegree)
            (fun v ↦ Polynomial.psc u v u.natDegree v.natDegree) D
            fun _ _ ↦ (min_le_left _ _).trans (hT_deg hu)
      _ = T.card ^ 2 * (D + 1) := by simp [sq, mul_assoc]
  calc G.collinsProjection.card
      ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card + S₃.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 2 * T.card * (D + 1) + T.card ^ 2 * (D + 1) := by linarith
    _ ≤ 2 * (r * (D + 2)) * (D + 1) + (r * (D + 2)) ^ 2 * (D + 1) := by gcongr

private theorem ncard_stackCells_le {n k : ℕ} (C : Set (Fin n → ℝ)) (θ : Fin k → C → ℝ) :
    (stackCells C θ).ncard ≤ 2 * k + 1 := by
  have h1 : (range fun i : Fin k ↦ cylinder C '' sectionSet θ i).ncard ≤ k := by
    rw [← image_univ]
    exact (Set.ncard_image_le (toFinite _)).trans (by simp)
  have h2 : (range fun j : Fin (k + 1) ↦ cylinder C '' sectorSet θ j).ncard ≤ k + 1 := by
    rw [← image_univ]
    exact (Set.ncard_image_le (toFinite _)).trans (by simp)
  have hsub : stackCells C θ ⊆
      (range fun i ↦ cylinder C '' sectionSet θ i) ∪
        range fun j ↦ cylinder C '' sectorSet θ j := fun _ h ↦ mem_stackCells.1 h
  calc (stackCells C θ).ncard
      ≤ ((range fun i ↦ cylinder C '' sectionSet θ i) ∪
          range fun j ↦ cylinder C '' sectorSet θ j).ncard :=
        Set.ncard_le_ncard hsub ((finite_range _).union (finite_range _))
    _ ≤ (range fun i ↦ cylinder C '' sectionSet θ i).ncard +
        (range fun j ↦ cylinder C '' sectorSet θ j).ncard := Set.ncard_union_le _ _
    _ ≤ 2 * k + 1 := by omega

/-- **Uniform cell-count bound for Collins CAD.** For any ambient dimension `n`, total-degree
bound `D`, and family size bound `r`, there exists a uniform constant `M` bounding the number of
cells of `collinsCAD n F` for every family `F` of at most `r` polynomials in `n` variables of
total degree at most `D`. -/
theorem exists_ncard_collinsCAD_le (n D r : ℕ) :
    ∃ M : ℕ, ∀ (F : Finset (MvPolynomial (Fin n) ℝ)),
      F.card ≤ r → (∀ f ∈ F, f.totalDegree ≤ D) → (collinsCAD n F).ncard ≤ M := by
  induction n generalizing D r with
  | zero => exact ⟨1, fun F _ _ ↦ by simp [collinsCAD_zero]⟩
  | succ n ih =>
    let D' := 2 * D ^ 2 + D
    let r' := 2 * (r * (D + 2)) * (D + 1) + (r * (D + 2)) ^ 2 * (D + 1)
    obtain ⟨M₀, hM₀⟩ := ih D' r'
    refine ⟨M₀ * (2 * r * D + 1), fun F hcard hdeg ↦ ?_⟩
    classical
    let e := (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
    let G := F.map e
    have hG_card : G.card ≤ r := by simpa [G] using hcard
    have hG_deg : ∀ p ∈ G, p.natDegree ≤ D := fun p hp ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 hp
      exact (natDegree_finSuccEquiv_le_totalDegree f).trans (hdeg f hf)
    have hG_coeff : ∀ p ∈ G, ∀ i, (p.coeff i).totalDegree ≤ D := fun p hp i ↦ by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 hp
      exact (totalDegree_coeff_finSuccEquiv_le f i).trans (hdeg f hf)
    let 𝒟fin := (finite_collinsCAD n G.collinsProjection).toFinset
    have h𝒟fin_card : 𝒟fin.card ≤ M₀ := by
      rw [← Set.ncard_eq_toFinset_card _ (finite_collinsCAD n G.collinsProjection)]
      exact hM₀ G.collinsProjection (card_collinsProjection_le hG_card hG_deg)
        (fun q hq ↦ totalDegree_mem_collinsProjection_le hG_deg hG_coeff hq)
    have hstack_bound (C : Set (Fin n → ℝ)) (hC : C ∈ collinsCAD n G.collinsProjection) :
        ∃ S : Finset (Set (Fin (n + 1) → ℝ)), S.card ≤ 2 * r * D + 1 ∧
          ∀ E, (∃ D : Delineation (fun (p : G) (x : C) ↦
            p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val)), E ∈ stackCells C D.root) →
            E ∈ S := by
      obtain ⟨D₀⟩ := nonempty_delineation_of_mem_collinsCAD_proj hC
      have : Nonempty C := (nonempty_of_mem_collinsCAD hC).to_subtype
      obtain ⟨x₀⟩ := ‹Nonempty C›
      have hcount : D₀.count ≤ r * D := by
        have hcard_eq : D₀.count =
            (Finset.univ.image fun i : Fin D₀.count ↦ D₀.root i x₀).card := by
          rw [Finset.card_image_of_injective _ (D₀.strictMono_root x₀).injective, Finset.card_fin]
        rw [hcard_eq, ← D₀.biUnion_roots_toFinset_eq x₀]
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ p : G,
          ((p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x₀.val)).roots.toFinset).card
            ≤ ∑ _p : G, D := Finset.sum_le_sum fun p _ ↦
              (Multiset.toFinset_card_le _).trans <|
                (Polynomial.card_roots' _).trans <|
                  Polynomial.natDegree_map_le.trans (hG_deg p.val p.property)
          _ = G.card * D := by simp
          _ ≤ r * D := Nat.mul_le_mul_right D hG_card
      refine ⟨(finite_stackCells C D₀.root).toFinset, ?_, fun E ⟨D₁, hE₁⟩ ↦ ?_⟩
      · rw [← Set.ncard_eq_toFinset_card _ (finite_stackCells C D₀.root)]
        exact (ncard_stackCells_le C D₀.root).trans (by nlinarith)
      · rw [Set.Finite.mem_toFinset, Subsingleton.elim D₀ D₁]; exact hE₁
    choose S hScard hSmem using fun C : 𝒟fin ↦
      hstack_bound C.val ((Set.Finite.mem_toFinset _).1 C.property)
    have hsub : (finite_collinsCAD (n + 1) F).toFinset ⊆ 𝒟fin.attach.biUnion S := by
      intro E hE
      rw [Set.Finite.mem_toFinset, mem_collinsCAD_succ_iff] at hE
      obtain ⟨C, hC, D₁, hED⟩ := hE
      have hC' : C ∈ 𝒟fin := (Set.Finite.mem_toFinset _).2 hC
      exact Finset.mem_biUnion.2 ⟨⟨C, hC'⟩, Finset.mem_attach _ _, hSmem ⟨C, hC'⟩ E ⟨D₁, hED⟩⟩
    rw [Set.ncard_eq_toFinset_card _ (finite_collinsCAD (n + 1) F)]
    exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun C _ ↦ hScard C).trans <| by
        simpa using Nat.mul_le_mul_right (2 * r * D + 1) h𝒟fin_card

end CellCountBound

/-! ### 4. Bounded Defining-Set Property -/

section DefiningSet

private theorem exists_pullback_card_le_two {n : ℕ}
    {F : Finset (MvPolynomial (Fin (n + 1)) ℝ)} {a : MvPolynomial (Fin n) ℝ}
    (ha : a ∈ (F.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding).collinsProjection) :
    ∃ W ⊆ F, W.card ≤ 2 ∧
      a ∈ (W.map (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding).collinsProjection := by
  classical
  let e := (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
  rcases Finset.mem_collinsProjection.1 ha with
    ⟨p, hp, r, hr, i, hi, rfl⟩ |
    ⟨p, hp, r, hr, j, hj, rfl⟩ |
    ⟨p, hp, r, hr, q, hq, s, hs, j, hj, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨{f}, Finset.singleton_subset_iff.2 hf, by simp,
      Finset.coeff_mem_collinsProjection
        (Finset.mem_map_of_mem e (Finset.mem_singleton_self f)) hr hi⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨{f}, Finset.singleton_subset_iff.2 hf, by simp,
      Finset.psc_derivative_mem_collinsProjection
        (Finset.mem_map_of_mem e (Finset.mem_singleton_self f)) hr hj⟩
  · obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_map.1 hp
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_map.1 hq
    exact ⟨{f₁, f₂}, Finset.insert_subset_iff.2 ⟨hf₁, Finset.singleton_subset_iff.2 hf₂⟩,
      Finset.card_le_two, Finset.psc_mem_collinsProjection
        (Finset.mem_map_of_mem e (Finset.mem_insert_self f₁ {f₂})) hr
        (Finset.mem_map_of_mem e (Finset.mem_insert_of_mem (Finset.mem_singleton_self f₂))) hs hj⟩

/-- **Bounded defining-set property of Collins CAD.** Every cell `E ∈ collinsCAD n F` is already a
cell of `collinsCAD n S` for some subfamily `S ⊆ F` of cardinality at most `2 ^ (n + 1) - 2`. -/
theorem exists_subset_card_le_mem_collinsCAD (n : ℕ)
    (F : Finset (MvPolynomial (Fin n) ℝ)) {E : Set (Fin n → ℝ)}
    (hE : E ∈ collinsCAD n F) :
    ∃ S ⊆ F, S.card ≤ 2 ^ (n + 1) - 2 ∧ E ∈ collinsCAD n S := by
  induction n with
  | zero => exact ⟨∅, Finset.empty_subset F, by simp, by simpa [collinsCAD_zero] using hE⟩
  | succ n ih =>
    classical
    let e := (MvPolynomial.finSuccEquiv ℝ n).toEquiv.toEmbedding
    let G := F.map e
    obtain ⟨C, hC, D_F, hE_stack⟩ := mem_collinsCAD_succ_iff.1 hE
    obtain ⟨T, hT_sub, hT_card, hC_T⟩ := ih G.collinsProjection hC
    choose W hW_sub hW_card hW_mem using fun a : T ↦ exists_pullback_card_le_two (hT_sub a.property)
    let S₀ := T.attach.biUnion W
    have hS₀_sub : S₀ ⊆ F := Finset.biUnion_subset.2 fun a _ ↦ hW_sub a
    have hS₀_card : S₀.card ≤ 2 * (2 ^ (n + 1) - 2) :=
      Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum fun a _ ↦ hW_card a).trans <| by
          simpa [mul_comm] using Nat.mul_le_mul_left 2 hT_card
    have hT_proj : T ⊆ (S₀.map e).collinsProjection := fun a ha ↦
      Finset.collinsProjection_mono (Finset.map_subset_map.2
        (Finset.subset_biUnion_of_mem W (Finset.mem_attach T ⟨a, ha⟩))) (hW_mem ⟨a, ha⟩)
    have hC_sandwich : ∀ S : Finset (MvPolynomial (Fin (n + 1)) ℝ), S₀ ⊆ S → S ⊆ F →
        C ∈ collinsCAD n (S.map e).collinsProjection := by
      intro S hS₀S hSF
      have hTS := hT_proj.trans (Finset.collinsProjection_mono (Finset.map_subset_map.2 hS₀S))
      have hSG : (S.map e).collinsProjection ⊆ G.collinsProjection :=
        Finset.collinsProjection_mono (Finset.map_subset_map.2 hSF)
      obtain ⟨C_S, hC_S, hCC_S⟩ := collinsCAD_refines hSG hC
      obtain ⟨C_T, hC_T', hC_SC_T⟩ := collinsCAD_refines hTS hC_S
      obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_collinsCAD hC
      have hEq_CT : C = C_T :=
        (collinsCADCell_eq_of_mem hC_T hx₀).symm.trans
          (collinsCADCell_eq_of_mem hC_T' (hC_SC_T (hCC_S hx₀)))
      rwa [← Subset.antisymm (hEq_CT ▸ hC_SC_T) hCC_S]
    have hroot_wit (i : Fin D_F.count) :
        ∃ f, ∃ hf : f ∈ F, 0 < D_F.multiplicity ⟨e f, Finset.mem_map_of_mem e hf⟩ i := by
      obtain ⟨⟨p, hp⟩, hpos⟩ := D_F.exists_multiplicity_pos i
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 hp
      exact ⟨f, hf, hpos⟩
    have hroot_in_range : ∀ {S : Finset (MvPolynomial (Fin (n + 1)) ℝ)} (_hSF : S ⊆ F)
        (D_S : Delineation (fun (p : S.map e) (x : C) ↦
          p.val.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.val)))
        (σ : Fin D_S.count → Fin D_F.count)
        (_hσ : ∀ a (x : C), D_S.root a x = D_F.root (σ a) x)
        (i : Fin D_F.count) {f : MvPolynomial (Fin (n + 1)) ℝ} (_hfS : f ∈ S) (hfF : f ∈ F)
        (_hpos : 0 < D_F.multiplicity ⟨e f, Finset.mem_map_of_mem e hfF⟩ i),
        ∃ a : Fin D_S.count, σ a = i := by
      intro S _ D_S σ hσ i f hfS hfF hpos
      obtain ⟨x₀, hx₀⟩ := nonempty_of_mem_collinsCAD hC
      obtain ⟨hneq, hroot⟩ := (D_F.multiplicity_pos_iff (⟨x₀, hx₀⟩ : C)).1 hpos
      obtain ⟨a, ha⟩ := D_S.exists_root_eq ⟨e f, Finset.mem_map_of_mem e hfS⟩
        ⟨x₀, hx₀⟩ hneq (D_F.root i ⟨x₀, hx₀⟩) hroot
      exact ⟨a, (D_F.strictMono_root ⟨x₀, hx₀⟩).injective (by rw [← hσ a ⟨x₀, hx₀⟩, ha])⟩
    have hpow_step : 2 * (2 ^ (n + 1) - 2) + 2 = 2 ^ (n + 2) - 2 := by
      have h2 : 2 ≤ 2 ^ (n + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n + 1)
      have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
      omega
    rcases mem_stackCells.1 hE_stack with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨f, hfF, hpos⟩ := hroot_wit i
      let S := insert f S₀
      have hSF : S ⊆ F := Finset.insert_subset_iff.2 ⟨hfF, hS₀_sub⟩
      have hScard : S.card ≤ 2 ^ (n + 2) - 2 := (Finset.card_insert_le f S₀).trans (by omega)
      have hC_S := hC_sandwich S (Finset.subset_insert f S₀) hSF
      obtain ⟨D_S⟩ := nonempty_delineation_of_mem_collinsCAD_proj hC_S
      obtain ⟨σ, _, hσ_eq⟩ := exists_strictMono_root_eq_of_subset
        (Finset.map_subset_map.2 hSF) (isConnected_of_mem_collinsCAD hC) Subset.rfl D_S D_F
      obtain ⟨a, ha⟩ := hroot_in_range hSF D_S σ hσ_eq i (Finset.mem_insert_self f S₀) hfF hpos
      refine ⟨S, hSF, hScard, mem_collinsCAD_succ_iff.2 ⟨C, hC_S, D_S, ?_⟩⟩
      have hsec_eq : sectionSet D_S.root a = sectionSet D_F.root i := by
        ext z; simp only [mem_sectionSet, hσ_eq a z.1, ha]
      exact hsec_eq ▸ image_cylinder_sectionSet_mem_stackCells a
    · have hbd (g : Fin D_F.count → Fin (D_F.count + 1)) (hg : Injective g) :
          ∃ S_b ⊆ F, S_b.card ≤ 1 ∧ ∀ i : Fin D_F.count, g i = j →
            ∃ f ∈ S_b, ∃ hfF : f ∈ F,
              0 < D_F.multiplicity ⟨e f, Finset.mem_map_of_mem e hfF⟩ i := by
        by_cases h : ∃ i, g i = j
        · obtain ⟨i₀, hi₀⟩ := h; obtain ⟨f, hfF, hpos⟩ := hroot_wit i₀
          refine ⟨{f}, Finset.singleton_subset_iff.2 hfF, by simp, fun i hi ↦ ?_⟩
          have hii₀ : i = i₀ := hg (hi.trans hi₀.symm); subst hii₀
          exact ⟨f, Finset.mem_singleton_self f, hfF, hpos⟩
        · exact ⟨∅, Finset.empty_subset F, by simp, fun i hi ↦ (h ⟨i, hi⟩).elim⟩
      obtain ⟨S_lo, hlo_sub, hlo_card, hlo_wit⟩ := hbd Fin.succ (Fin.succ_injective _)
      obtain ⟨S_hi, hhi_sub, hhi_card, hhi_wit⟩ := hbd Fin.castSucc (Fin.castSucc_injective _)
      let S := S₀ ∪ (S_lo ∪ S_hi)
      have hSF : S ⊆ F := Finset.union_subset hS₀_sub (Finset.union_subset hlo_sub hhi_sub)
      have hScard : S.card ≤ 2 ^ (n + 2) - 2 :=
        (Finset.card_union_le _ _).trans <|
          (Nat.add_le_add_left (Finset.card_union_le _ _) _).trans (by omega)
      have hC_S := hC_sandwich S Finset.subset_union_left hSF
      obtain ⟨D_S⟩ := nonempty_delineation_of_mem_collinsCAD_proj hC_S
      obtain ⟨σ, hσ_mono, hσ_eq⟩ := exists_strictMono_root_eq_of_subset
        (Finset.map_subset_map.2 hSF) (isConnected_of_mem_collinsCAD hC) Subset.rfl D_S D_F
      obtain ⟨l, hl⟩ := exists_threshold_of_antitone
        (fun a : Fin D_S.count ↦ (σ a).castSucc < j)
        (fun hle hlt ↦ lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.2 (hσ_mono.monotone hle)) hlt)
      refine ⟨S, hSF, hScard, mem_collinsCAD_succ_iff.2 ⟨C, hC_S, D_S, ?_⟩⟩
      have hsec_eq : sectorSet D_S.root l = sectorSet D_F.root j := by
        ext z
        constructor
        · intro hz
          rw [mem_sectorSet_iff_of_monotone fun x ↦ (D_F.strictMono_root x).monotone]
          rw [mem_sectorSet] at hz
          refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · obtain ⟨f, hf_lo, hfF, hpos⟩ := hlo_wit i hi
            obtain ⟨a, ha⟩ := hroot_in_range hSF D_S σ hσ_eq i
              (Finset.mem_union_right _ (Finset.mem_union_left _ hf_lo)) hfF hpos
            rw [← ha, ← hσ_eq a z.1]
            exact hz.1 a ((hl a).1.2 (by rw [ha, ← hi]; exact Fin.castSucc_lt_succ))
          · obtain ⟨f, hf_hi, hfF, hpos⟩ := hhi_wit i hi
            obtain ⟨a, ha⟩ := hroot_in_range hSF D_S σ hσ_eq i
              (Finset.mem_union_right _ (Finset.mem_union_right _ hf_hi)) hfF hpos
            rw [← ha, ← hσ_eq a z.1]
            exact hz.2 a ((hl a).2.2 (by rw [ha, hi]; exact lt_irrefl _))
        · intro hz
          rw [mem_sectorSet] at hz ⊢
          exact ⟨fun a ha ↦ by rw [hσ_eq a z.1]; exact hz.1 (σ a) ((hl a).1.1 ha),
            fun a ha ↦ by rw [hσ_eq a z.1]; exact hz.2 (σ a) (not_lt.1 ((hl a).2.1 ha))⟩
      exact hsec_eq ▸ image_cylinder_sectorSet_mem_stackCells l

end DefiningSet

/-! ### 5. Semi-Algebraic Bipartite Homogeneity -/

section BipartiteHomogeneity

/-- Canonical equivalence identifying `Fin 2 × Fin d` with the disjoint sum `Fin d ⊕ Fin d`. -/
def finTwoProdEquivSum (d : ℕ) : Fin 2 × Fin d ≃ Fin d ⊕ Fin d where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun s := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i)) s
  left_inv := by rintro ⟨i, j⟩; fin_cases i <;> rfl
  right_inv := by rintro (j | j) <;> rfl

@[simp]
theorem finTwoProdEquivSum_apply_zero (d : ℕ) (i : Fin d) :
    finTwoProdEquivSum d (0, i) = Sum.inl i := by rw [finTwoProdEquivSum]; rfl

@[simp]
theorem finTwoProdEquivSum_apply_one (d : ℕ) (i : Fin d) :
    finTwoProdEquivSum d (1, i) = Sum.inr i := by rw [finTwoProdEquivSum]; rfl

@[simp]
theorem finTwoProdEquivSum_symm_inl (d : ℕ) (i : Fin d) :
    (finTwoProdEquivSum d).symm (Sum.inl i) = (0, i) := by rw [finTwoProdEquivSum]; rfl

@[simp]
theorem finTwoProdEquivSum_symm_inr (d : ℕ) (i : Fin d) :
    (finTwoProdEquivSum d).symm (Sum.inr i) = (1, i) := by rw [finTwoProdEquivSum]; rfl

/-- Evaluation of a bipartite polynomial `f : MvPolynomial (Fin d ⊕ Fin d) ℝ` at a pair of points
`x, y : Fin d → ℝ`. -/
noncomputable def bipartitePolyEval {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x y) f

theorem bipartitePolyEval_def {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval f x y = MvPolynomial.eval (Sum.elim x y) f := by
  rw [bipartitePolyEval]

@[simp, grind =]
theorem bipartitePolyEval_C {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval (MvPolynomial.C c : MvPolynomial (Fin d ⊕ Fin d) ℝ) x y = c := by
  simp [bipartitePolyEval_def]

@[simp, grind =]
theorem bipartitePolyEval_X_inl {d : ℕ} (i : Fin d) (x y : Fin d → ℝ) :
    bipartitePolyEval (MvPolynomial.X (Sum.inl i)) x y = x i := by simp [bipartitePolyEval_def]

@[simp, grind =]
theorem bipartitePolyEval_X_inr {d : ℕ} (i : Fin d) (x y : Fin d → ℝ) :
    bipartitePolyEval (MvPolynomial.X (Sum.inr i)) x y = y i := by simp [bipartitePolyEval_def]

@[simp, grind =]
theorem bipartitePolyEval_add {d : ℕ} (f g : MvPolynomial (Fin d ⊕ Fin d) ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval (f + g) x y = bipartitePolyEval f x y + bipartitePolyEval g x y := by
  simp [bipartitePolyEval_def]

@[simp, grind =]
theorem bipartitePolyEval_sub {d : ℕ} (f g : MvPolynomial (Fin d ⊕ Fin d) ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval (f - g) x y = bipartitePolyEval f x y - bipartitePolyEval g x y := by
  simp [bipartitePolyEval_def]

@[simp, grind =]
theorem bipartitePolyEval_mul {d : ℕ} (f g : MvPolynomial (Fin d ⊕ Fin d) ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval (f * g) x y = bipartitePolyEval f x y * bipartitePolyEval g x y := by
  simp [bipartitePolyEval_def]

@[simp, grind =]
theorem bipartitePolyEval_neg {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval (-f) x y = -bipartitePolyEval f x y := by simp [bipartitePolyEval_def]

/-- Bridge identifying `bipartitePolyEval` after renaming along `finTwoProdEquivSum d` with
evaluation of a polynomial on `Fin 2 × Fin d` at `![x, y]`. -/
theorem bipartitePolyEval_rename_finTwoProdEquivSum {d : ℕ}
    (g : MvPolynomial (Fin 2 × Fin d) ℝ) (x y : Fin d → ℝ) :
    bipartitePolyEval (MvPolynomial.rename (finTwoProdEquivSum d) g) x y =
      MvPolynomial.eval (fun p : Fin 2 × Fin d ↦ ![x, y] p.1 p.2) g := by
  rw [bipartitePolyEval_def, MvPolynomial.eval_rename,
    show Sum.elim x y ∘ finTwoProdEquivSum d = fun p : Fin 2 × Fin d ↦ ![x, y] p.1 p.2 by
      funext ⟨i, j⟩; fin_cases i <;> simp]

private noncomputable def polyFixRight {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (y : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun j ↦ MvPolynomial.C (y j))) f

private theorem eval_polyFixRight {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) (x y : Fin d → ℝ) :
    MvPolynomial.eval x (polyFixRight f y) = bipartitePolyEval f x y := by
  rw [polyFixRight, bipartitePolyEval_def]
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    cases s <;>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Sum.elim_inl, Sum.elim_inr, hp]

private theorem totalDegree_polyFixRight_le {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin d) ℝ)
    (y : Fin d → ℝ) : (polyFixRight f y).totalDegree ≤ f.totalDegree := by
  rw [polyFixRight]
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine ((MvPolynomial.totalDegree_mul _ _).trans ?_).trans (MvPolynomial.le_totalDegree hm)
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  cases s with
  | inl i =>
    simp only [Sum.elim_inl]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  | inr j =>
    simp only [Sum.elim_inr]; rw [← map_pow, MvPolynomial.totalDegree_C]; exact Nat.zero_le _

private theorem two_pow_mul_choose_le {r w : ℕ} (hw : w ≤ 2 * r) :
    2 ^ w * (2 * r - w).choose r ≤ (2 * r).choose r := by
  induction w with
  | zero => simp
  | succ w ih =>
    by_cases hwr : w + 1 ≤ r
    · have hm : 2 * r - w = (2 * r - (w + 1)) + 1 := by omega
      have hstep : 2 * (2 * r - (w + 1)).choose r ≤ (2 * r - w).choose r := by
        have hid := Nat.choose_mul_succ_eq (2 * r - (w + 1)) r
        have hmul : 2 * (2 * r - (w + 1)).choose r * ((2 * r - (w + 1)) + 1 - r) ≤
            ((2 * r - (w + 1)) + 1).choose r * ((2 * r - (w + 1)) + 1 - r) := by
          rw [← hid]
          calc 2 * (2 * r - (w + 1)).choose r * ((2 * r - (w + 1)) + 1 - r)
              = (2 * r - (w + 1)).choose r * (2 * ((2 * r - (w + 1)) + 1 - r)) := by ring
            _ ≤ (2 * r - (w + 1)).choose r * ((2 * r - (w + 1)) + 1) :=
                Nat.mul_le_mul_left _ (by omega)
        rw [hm]; exact Nat.le_of_mul_le_mul_right hmul (by omega)
      calc 2 ^ (w + 1) * (2 * r - (w + 1)).choose r
          = 2 ^ w * (2 * (2 * r - (w + 1)).choose r) := by rw [pow_succ]; ring
        _ ≤ 2 ^ w * (2 * r - w).choose r := Nat.mul_le_mul_left _ hstep
        _ ≤ (2 * r).choose r := ih (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]; exact Nat.zero_le _

private theorem exists_pow_lt_two_pow (C k : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ C * (8 * t + 1) ^ k < 2 ^ t := by
  have hsq : ∀ m : ℕ, 5 ≤ m → m ^ 2 < 2 ^ m := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
      have h2 : m ^ 2 = m * m := sq m
      have h3 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
      nlinarith
  let s := max (max 5 (C + 1)) (8 * (k + 1) + 2)
  have hs5 : 5 ≤ s := le_trans (le_max_left 5 (C + 1)) (le_max_left _ _)
  have hsC : C + 1 ≤ s := le_trans (le_max_right 5 (C + 1)) (le_max_left _ _)
  have hsk : 8 * (k + 1) + 2 ≤ s := le_max_right _ _
  have h2s : s ^ 2 < 2 ^ s := hsq s hs5
  refine ⟨(k + 1) * s, by nlinarith, ?_⟩
  calc C * (8 * ((k + 1) * s) + 1) ^ k
      ≤ C * (2 ^ s) ^ k :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by nlinarith) k)
    _ < 2 ^ s * (2 ^ s) ^ k := Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
    _ = 2 ^ ((k + 1) * s) := by rw [← pow_succ', ← pow_mul, mul_comm]

private theorem card_powerset_filter_le {α : Type*} (S : Finset α) (k : ℕ) :
    (S.powerset.filter (fun T ↦ T.card ≤ k)).card ≤ (S.card + 1) ^ k := by
  classical
  let φ : (Fin k → Option S) → Finset α :=
    fun g ↦ (Finset.univ.image g).biUnion fun o ↦ o.elim ∅ fun a ↦ {a.val}
  have hsub : S.powerset.filter (fun T ↦ T.card ≤ k) ⊆ Finset.univ.image φ := by
    intro T hT
    obtain ⟨hTS, hTk⟩ := Finset.mem_filter.1 hT
    have hTS' : T ⊆ S := Finset.mem_powerset.1 hTS
    let g : Fin k → Option S := fun i ↦
      if h : i.val < T.card then
        some ⟨(T.equivFin.symm ⟨i.val, h⟩).val, hTS' (T.equivFin.symm ⟨i.val, h⟩).property⟩
      else none
    refine Finset.mem_image.2 ⟨g, Finset.mem_univ g, ?_⟩
    ext x
    simp only [φ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨o, ⟨i, rfl⟩, hx⟩
      dsimp only [g] at hx; split_ifs at hx with hi
      · rw [Option.elim_some, Finset.mem_singleton] at hx
        exact hx ▸ (T.equivFin.symm ⟨i.val, hi⟩).property
      · simp at hx
    · intro hx
      let j := T.equivFin ⟨x, hx⟩
      refine ⟨some ⟨x, hTS' hx⟩, ⟨⟨j.val, lt_of_lt_of_le j.isLt hTk⟩, ?_⟩, by simp⟩
      simp only [g, j.isLt, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq]
      exact congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨x, hx⟩)
  exact (Finset.card_le_card hsub).trans <|
    Finset.card_image_le.trans (by simp [Fintype.card_pi, Fintype.card_option])

private theorem card_powersetCard_le_four_mul_filter {α : Type*} [DecidableEq α]
    {M W : Finset α} {r : ℕ} (hWM : W ⊆ M) (hr : 1 ≤ r) (hrM : r ≤ M.card)
    (hW : M.card ≤ 2 * W.card) :
    (M.powersetCard r).card ≤
      4 * ((M.powersetCard r).filter (fun T ↦ r ≤ 4 * (T ∩ W).card)).card := by
  let S_all := M.powersetCard r
  let S_good := S_all.filter (fun T ↦ r ≤ 4 * (T ∩ W).card)
  have hsum_exact : ∑ T ∈ S_all, (T ∩ W).card = W.card * (M.card - 1).choose (r - 1) := by
    have h1 : ∑ T ∈ S_all, (T ∩ W).card = ∑ y ∈ W, (S_all.filter (fun T ↦ y ∈ T)).card := by
      calc _ = ∑ T ∈ S_all, ∑ y ∈ W, if y ∈ T then 1 else 0 := Finset.sum_congr rfl fun T _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [and_comm]
        _ = ∑ y ∈ W, ∑ T ∈ S_all, if y ∈ T then 1 else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
    rw [h1]
    have hfiber (y : α) (hy : y ∈ W) :
        (S_all.filter (fun T ↦ y ∈ T)).card = (M.card - 1).choose (r - 1) := by
      have hyM : y ∈ M := hWM hy
      have hbij : S_all.filter (fun T ↦ y ∈ T) =
          ((M.erase y).powersetCard (r - 1)).image (insert y) := by
        ext T; simp only [S_all, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
        refine ⟨fun ⟨⟨hTM, hTc⟩, hyT⟩ ↦ ⟨T.erase y,
            ⟨Finset.erase_subset_erase y hTM, by rw [Finset.card_erase_of_mem hyT, hTc]⟩,
            Finset.insert_erase hyT⟩,
          fun ⟨T', ⟨hT'M, hT'c⟩, hT⟩ ↦ ?_⟩
        subst hT
        have hyT' : y ∉ T' := fun h ↦ (Finset.mem_erase.1 (hT'M h)).1 rfl
        exact ⟨⟨Finset.insert_subset_iff.2 ⟨hyM, hT'M.trans (Finset.erase_subset y M)⟩,
          by rw [Finset.card_insert_of_notMem hyT', hT'c]; omega⟩, Finset.mem_insert_self y T'⟩
      rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem hyM]
      intro T₁ hT₁ T₂ hT₂ heq
      have h1' : y ∉ T₁ := fun h ↦ (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₁).1 h)).1 rfl
      have h2' : y ∉ T₂ := fun h ↦ (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hT₂).1 h)).1 rfl
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using congrArg (·.erase y) heq
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hM_mul : M.card * (M.card - 1).choose (r - 1) = r * S_all.card := by
    rw [Finset.card_powersetCard]
    have h := Nat.add_one_mul_choose_eq (M.card - 1) (r - 1)
    rw [show M.card - 1 + 1 = M.card by omega, show r - 1 + 1 = r by omega] at h; rw [h, mul_comm]
  have hsum_lower : r * S_all.card ≤ 2 * ∑ T ∈ S_all, (T ∩ W).card :=
    Nat.le_of_mul_le_mul_left (calc M.card * (r * S_all.card)
        ≤ 2 * W.card * (r * S_all.card) := Nat.mul_le_mul_right _ hW
      _ = M.card * (2 * ∑ T ∈ S_all, (T ∩ W).card) := by rw [← hM_mul, hsum_exact]; ring) (by omega)
  have hsum_upper : 4 * ∑ T ∈ S_all, (T ∩ W).card ≤ 4 * r * S_good.card + r * S_all.card := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not S_all
      (fun T ↦ r ≤ 4 * (T ∩ W).card)]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ T ∈ S_good, 4 * (T ∩ W).card
          ≤ ∑ _T ∈ S_good, (4 * r) := Finset.sum_le_sum fun T hT ↦ by
            have hTc := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := W)); omega
        _ = 4 * r * S_good.card := by simp [mul_comm]
    · calc ∑ T ∈ S_all.filter (fun T ↦ ¬ r ≤ 4 * (T ∩ W).card), 4 * (T ∩ W).card
          ≤ ∑ _T ∈ S_all.filter (fun T ↦ ¬ r ≤ 4 * (T ∩ W).card), r :=
            Finset.sum_le_sum fun T hT ↦ by have := (Finset.mem_filter.1 hT).2; omega
        _ ≤ r * S_all.card := by
            simpa [mul_comm] using Nat.mul_le_mul_right r (Finset.card_filter_le _ _)
  have hassoc : 4 * r * S_good.card = r * (4 * S_good.card) := by ring
  exact Nat.le_of_mul_le_mul_left (by omega : r * S_all.card ≤ r * (4 * S_good.card)) (by omega)

private theorem exists_subset_half_signInvariant {α : Type*} (S : Finset α) (g : α → ℝ)
    (h0 : ∀ x ∈ S, g x ≠ 0) :
    ∃ S' ⊆ S, S.card ≤ 2 * S'.card ∧ SignInvariant g (S' : Set α) := by
  classical
  let Spos := S.filter (fun x ↦ 0 < g x)
  let Sneg := S.filter (fun x ↦ g x < 0)
  have hcov : S ⊆ Spos ∪ Sneg := fun x hx ↦
    (lt_or_gt_of_ne (h0 x hx)).elim
      (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩))
      (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩))
  have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  by_cases hcmp : Sneg.card ≤ Spos.card
  · refine ⟨Spos, Finset.filter_subset _ _, by omega, signInvariant_def.2 fun x hx y hy ↦ ?_⟩
    simp [sign_pos (Finset.mem_filter.1 hx).2, sign_pos (Finset.mem_filter.1 hy).2]
  · refine ⟨Sneg, Finset.filter_subset _ _, by omega, signInvariant_def.2 fun x hx y hy ↦ ?_⟩
    simp [sign_neg (Finset.mem_filter.1 hx).2, sign_neg (Finset.mem_filter.1 hy).2]

private theorem card_filter_powersetCard_heavy_le {d D t M_k : ℕ}
    (hM_k : ∀ F : Finset (MvPolynomial (Fin d) ℝ), F.card ≤ 2 ^ (d + 1) - 2 →
      (∀ g ∈ F, g.totalDegree ≤ D) → (collinsCAD d F).ncard ≤ M_k)
    {f : MvPolynomial (Fin d ⊕ Fin d) ℝ} (hfdeg : f.totalDegree ≤ D)
    {A B U : Finset (Fin d → ℝ)} (hUB : U ⊆ B) (hUcard : U.card = 2 * (4 * t))
    (hnonzero : ∀ x ∈ A, ∀ y ∈ B, bipartitePolyEval f x y ≠ 0)
    (cross : Set (Fin d → ℝ) → Finset (Fin d → ℝ))
    (hcross : ∀ E y, y ∈ cross E ↔ y ∈ B ∧ ∃ x ∈ E, bipartitePolyEval f x y = 0)
    (P : Finset (Fin d → ℝ) → Prop) [DecidablePred P]
    (hP : ∀ R, P R → ∃ E ∈ collinsCAD d (R.image (polyFixRight f)),
      (∃ x ∈ A, x ∈ E) ∧ 4 * t ≤ 4 * (U ∩ cross E).card) :
    2 ^ t * ((U.powersetCard (4 * t)).filter P).card ≤
      (2 * (4 * t) + 1) ^ (2 ^ (d + 1) - 2) * M_k * (2 * (4 * t)).choose (4 * t) := by
  classical
  let k := 2 ^ (d + 1) - 2
  let r := 4 * t
  let FU := U.image (polyFixRight f)
  let subS := FU.powerset.filter (fun S ↦ S.card ≤ k)
  let Cand := subS.biUnion fun S ↦ (finite_collinsCAD d S).toFinset
  have hCand : Cand.card ≤ (2 * r + 1) ^ k * M_k := by
    have hFUc : FU.card ≤ 2 * r := Finset.card_image_le.trans hUcard.le
    calc Cand.card ≤ ∑ S ∈ subS, ((finite_collinsCAD d S).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ subS, M_k := Finset.sum_le_sum fun S hS ↦ by
          rw [← Set.ncard_eq_toFinset_card _ (finite_collinsCAD d S)]
          obtain ⟨hSFU, hSk⟩ := Finset.mem_filter.1 hS
          refine hM_k S hSk fun g hg ↦ ?_
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hSFU hg)
          exact (totalDegree_polyFixRight_le f y).trans hfdeg
      _ = subS.card * M_k := by simp
      _ ≤ (2 * r + 1) ^ k * M_k := Nat.mul_le_mul_right M_k <|
          (card_powerset_filter_le FU k).trans (Nat.pow_le_pow_left (by omega) k)
  let Cand_h := Cand.filter (fun E ↦ r ≤ 4 * (U ∩ cross E).card)
  have hcover : (U.powersetCard r).filter P ⊆
      Cand_h.biUnion (fun E ↦ (U \ (U ∩ cross E)).powersetCard r) := by
    intro R hR
    obtain ⟨hRpc, hPR⟩ := Finset.mem_filter.1 hR
    obtain ⟨E, hE, ⟨x₀, hx₀A, hx₀E⟩, hEh⟩ := hP R hPR
    obtain ⟨hRU, hRcard⟩ := Finset.mem_powersetCard.1 hRpc
    obtain ⟨S, hSFR, hSk, hES⟩ :=
      exists_subset_card_le_mem_collinsCAD d (R.image (polyFixRight f)) hE
    have hEC : E ∈ Cand_h := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
      ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (hSFR.trans (Finset.image_subset_image hRU)), hSk⟩,
        (Set.Finite.mem_toFinset _).2 hES⟩, hEh⟩
    refine Finset.mem_biUnion.2 ⟨E, hEC, Finset.mem_powersetCard.2 ⟨fun y hyR ↦ ?_, hRcard⟩⟩
    refine Finset.mem_sdiff.2 ⟨hRU hyR, fun hyi ↦ ?_⟩
    obtain ⟨_, x₁, hx₁E, hx₁0⟩ := (hcross E y).1 (Finset.mem_inter.1 hyi).2
    have hEq := signInvariant_def.1
      (signInvariant_collinsCAD (Finset.mem_image_of_mem (polyFixRight f) hyR) hE) x₀ hx₀E x₁ hx₁E
    rw [eval_polyFixRight, eval_polyFixRight, hx₁0, sign_zero, sign_eq_zero_iff] at hEq
    exact hnonzero x₀ hx₀A y (hUB (hRU hyR)) hEq
  calc 2 ^ t * ((U.powersetCard r).filter P).card
      ≤ ∑ E ∈ Cand_h, 2 ^ t * ((U \ (U ∩ cross E)).powersetCard r).card := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ ≤ ∑ _E ∈ Cand_h, (2 * r).choose r := Finset.sum_le_sum fun E hE ↦ by
        have htw : t ≤ (U ∩ cross E).card := by have := (Finset.mem_filter.1 hE).2; omega
        have hw2r : (U ∩ cross E).card ≤ 2 * r :=
          (Finset.card_le_card Finset.inter_subset_left).trans hUcard.le
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset Finset.inter_subset_left, hUcard]
        exact (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by omega) htw)).trans (two_pow_mul_choose_le hw2r)
    _ ≤ (2 * r + 1) ^ k * M_k * (2 * r).choose r := by
        simp only [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hCand)

private theorem exists_good_sample {d D t M_k : ℕ} (ht1 : 1 ≤ t)
    (hM_k : ∀ F : Finset (MvPolynomial (Fin d) ℝ), F.card ≤ 2 ^ (d + 1) - 2 →
      (∀ g ∈ F, g.totalDegree ≤ D) → (collinsCAD d F).ncard ≤ M_k)
    (ht_bound : 4 * M_k * (8 * t + 1) ^ (2 ^ (d + 1) - 2) < 2 ^ t)
    {f : MvPolynomial (Fin d ⊕ Fin d) ℝ} (hfdeg : f.totalDegree ≤ D)
    {A B : Finset (Fin d → ℝ)} (hBlarge : 2 * (4 * t) ≤ B.card)
    (hnonzero : ∀ x ∈ A, ∀ y ∈ B, bipartitePolyEval f x y ≠ 0) :
    ∃ FR : Finset (MvPolynomial (Fin d) ℝ), FR.card ≤ 4 * t ∧
      (∀ g ∈ FR, g.totalDegree ≤ D) ∧
      ∀ E ∈ collinsCAD d FR, (∃ x ∈ A, x ∈ E) →
        ∃ B_uncut ⊆ B, B.card ≤ 2 * B_uncut.card ∧
          ∀ y ∈ B_uncut, ∀ x ∈ E, bipartitePolyEval f x y ≠ 0 := by
  classical
  let k := 2 ^ (d + 1) - 2
  let r := 4 * t
  let F_of (R : Finset (Fin d → ℝ)) := R.image (polyFixRight f)
  let cross (E : Set (Fin d → ℝ)) := B.filter (fun y ↦ ∃ x ∈ E, bipartitePolyEval f x y = 0)
  suffices hex : ∃ R ∈ B.powersetCard r,
      ∀ E ∈ collinsCAD d (F_of R), (∃ x ∈ A, x ∈ E) → 2 * (cross E).card ≤ B.card by
    obtain ⟨R, hR, hRgood⟩ := hex
    refine ⟨F_of R, Finset.card_image_le.trans (Finset.mem_powersetCard.1 hR).2.le, fun g hg ↦ ?_,
      fun E hE hEA ↦ ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hg
      exact (totalDegree_polyFixRight_le f y).trans hfdeg
    · have hEcross : 2 * (cross E).card ≤ B.card := hRgood E hE hEA
      have hsd : (B \ cross E).card = B.card - (cross E).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ B)
      refine ⟨B \ cross E, Finset.sdiff_subset, by omega, fun y hy x hx h0 ↦ ?_⟩
      exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hy).1, x, hx, h0⟩)
  by_contra hall_bad; push Not at hall_bad
  let P (U R : Finset (Fin d → ℝ)) : Prop :=
    ∃ E ∈ collinsCAD d (F_of R), (∃ x ∈ A, x ∈ E) ∧ r ≤ 4 * (U ∩ cross E).card
  have hdouble :
      ∑ R ∈ B.powersetCard r, ((B.powersetCard (2 * r)).filter (fun U ↦ R ⊆ U ∧ P U R)).card =
      ∑ U ∈ B.powersetCard (2 * r), ((U.powersetCard r).filter (fun R ↦ P U R)).card := by
    calc _ = ∑ R ∈ B.powersetCard r, ∑ U ∈ B.powersetCard (2 * r),
              if R ⊆ U ∧ P U R then 1 else 0 := Finset.sum_congr rfl fun R _ ↦ by
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ U ∈ B.powersetCard (2 * r), ∑ R ∈ B.powersetCard r,
              if R ⊆ U ∧ P U R then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun U hU ↦ by
            rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext R
            simp only [Finset.mem_filter, Finset.mem_powersetCard]
            exact ⟨fun ⟨⟨_, hRc⟩, hRU, hP⟩ ↦ ⟨⟨hRU, hRc⟩, hP⟩,
              fun ⟨⟨hRU, hRc⟩, hP⟩ ↦ ⟨⟨hRU.trans (Finset.mem_powersetCard.1 hU).1, hRc⟩, hRU, hP⟩⟩
  have hbinom_id : B.card.choose (2 * r) * (2 * r).choose r =
      B.card.choose r * (B.card - r).choose r := by
    simpa [two_mul] using Nat.choose_mul (n := B.card) (k := 2 * r) (s := r) (by omega)
  have hlower : B.card.choose (2 * r) * (2 * r).choose r ≤
      4 * ∑ R ∈ B.powersetCard r,
        ((B.powersetCard (2 * r)).filter (fun U ↦ R ⊆ U ∧ P U R)).card := by
    rw [hbinom_id, Finset.mul_sum]
    calc B.card.choose r * (B.card - r).choose r
        = ∑ _R ∈ B.powersetCard r, (B.card - r).choose r := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
      _ ≤ _ := Finset.sum_le_sum fun R hR ↦ by
          obtain ⟨hRB, hRcard⟩ := Finset.mem_powersetCard.1 hR
          obtain ⟨E, hE, ⟨x₀, hx₀A, hx₀E⟩, hEcross⟩ := hall_bad R hR
          have hcross_sub : cross E ⊆ B \ R := fun y hy ↦ by
            obtain ⟨hyB, x₁, hx₁E, hx₁0⟩ := Finset.mem_filter.1 hy
            refine Finset.mem_sdiff.2 ⟨hyB, fun hyR ↦ ?_⟩
            have hEq := signInvariant_def.1
              (signInvariant_collinsCAD (Finset.mem_image_of_mem (polyFixRight f) hyR) hE)
              x₀ hx₀E x₁ hx₁E
            rw [eval_polyFixRight, eval_polyFixRight, hx₁0, sign_zero, sign_eq_zero_iff] at hEq
            exact hnonzero x₀ hx₀A y (hRB hyR) hEq
          have hBR : (B \ R).card = B.card - r := by rw [Finset.card_sdiff_of_subset hRB, hRcard]
          have hmk := card_powersetCard_le_four_mul_filter hcross_sub
            (by omega : 1 ≤ r) (by omega) (by omega)
          rw [Finset.card_powersetCard, hBR] at hmk
          refine hmk.trans (Nat.mul_le_mul_left 4 ?_)
          let Sgood := ((B \ R).powersetCard r).filter (fun T ↦ r ≤ 4 * (T ∩ cross E).card)
          have hdisj_of {T} (hT : T ∈ Sgood) : Disjoint R T :=
            Finset.disjoint_left.2 fun x hxR hxT ↦
              (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1
                (Finset.mem_filter.1 hT).1).1 hxT)).2 hxR
          have hinj : Set.InjOn (fun T ↦ R ∪ T) Sgood := fun T₁ hT₁ T₂ hT₂ heq ↦ by
            simpa [Finset.union_sdiff_cancel_left (hdisj_of hT₁),
              Finset.union_sdiff_cancel_left (hdisj_of hT₂)] using congrArg (· \ R) heq
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card fun U hU ↦ ?_
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hU
          obtain ⟨hTpc, hTgood⟩ := Finset.mem_filter.1 hT
          obtain ⟨hTBR, hTcard⟩ := Finset.mem_powersetCard.1 hTpc
          refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
            ⟨Finset.union_subset hRB (hTBR.trans Finset.sdiff_subset),
              by rw [Finset.card_union_of_disjoint (hdisj_of hT), hRcard, hTcard]; omega⟩,
            Finset.subset_union_left, ⟨E, hE, ⟨x₀, hx₀A, hx₀E⟩, hTgood.trans (Nat.mul_le_mul_left 4
              (Finset.card_le_card (Finset.inter_subset_inter_right Finset.subset_union_right)))⟩⟩
  have hupper : 2 ^ t * ∑ U ∈ B.powersetCard (2 * r),
      ((U.powersetCard r).filter (fun R ↦ P U R)).card ≤
      (2 * r + 1) ^ k * M_k * (B.card.choose (2 * r) * (2 * r).choose r) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _U ∈ B.powersetCard (2 * r), (2 * r + 1) ^ k * M_k * (2 * r).choose r :=
          Finset.sum_le_sum fun U hU ↦ card_filter_powersetCard_heavy_le hM_k hfdeg
            (Finset.mem_powersetCard.1 hU).1 (Finset.mem_powersetCard.1 hU).2 hnonzero
            cross (fun E y ↦ Finset.mem_filter) (P U) (fun _ h ↦ h)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]; ring
  have hpos : 0 < B.card.choose (2 * r) * (2 * r).choose r :=
    Nat.mul_pos (Nat.choose_pos hBlarge) (Nat.choose_pos (by omega))
  have hcomb : 2 ^ t * (B.card.choose (2 * r) * (2 * r).choose r) ≤
      (4 * M_k * (8 * t + 1) ^ k) * (B.card.choose (2 * r) * (2 * r).choose r) := by
    calc _ ≤ 2 ^ t * (4 * ∑ R ∈ B.powersetCard r,
            ((B.powersetCard (2 * r)).filter (fun U ↦ R ⊆ U ∧ P U R)).card) :=
          Nat.mul_le_mul_left _ hlower
      _ = 4 * (2 ^ t * ∑ U ∈ B.powersetCard (2 * r),
            ((U.powersetCard r).filter (fun R ↦ P U R)).card) := by rw [hdouble]; ring
      _ ≤ 4 * ((2 * r + 1) ^ k * M_k * (B.card.choose (2 * r) * (2 * r).choose r)) :=
          Nat.mul_le_mul_left 4 hupper
      _ = _ := by have h2r : 2 * r + 1 = 8 * t + 1 := by omega
                  rw [h2r]; ring
  exact absurd (Nat.le_of_mul_le_mul_right hcomb hpos) (not_le.2 ht_bound)

/-- **APPRS05 Semi-Algebraic Bipartite Homogeneity Theorem (single polynomial).** For any
dimension `d` and total-degree bound `D`, there exists `c > 0` such that for every polynomial
`f : MvPolynomial (Fin d ⊕ Fin d) ℝ` of total degree at most `D` and every pair of finite sets
`A, B : Finset (Fin d → ℝ)` on whose product `f` does not vanish, there exist subsets `A' ⊆ A`
and `B' ⊆ B` of sizes at least `c * A.card` and `c * B.card` on which `bipartitePolyEval f` is
sign-invariant. -/
theorem exists_signInvariant_bipartite_one (d D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : MvPolynomial (Fin d ⊕ Fin d) ℝ) (A B : Finset (Fin d → ℝ)),
      f.totalDegree ≤ D →
      (∀ x ∈ A, ∀ y ∈ B, bipartitePolyEval f x y ≠ 0) →
      ∃ A' ⊆ A, ∃ B' ⊆ B,
        c * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ c * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
        SignInvariant (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ bipartitePolyEval f z.1 z.2)
          ((A' : Set (Fin d → ℝ)) ×ˢ (B' : Set (Fin d → ℝ))) := by
  let k := 2 ^ (d + 1) - 2
  obtain ⟨M_k, hM_k⟩ := exists_ncard_collinsCAD_le d D k
  obtain ⟨t, ht1, ht_bound⟩ := exists_pow_lt_two_pow (4 * M_k) k
  let r := 4 * t
  obtain ⟨M_r, hM_r⟩ := exists_ncard_collinsCAD_le d D r
  let K : ℕ := max (max M_r 1) (max (2 * r) 4)
  have h1K : 1 ≤ K := le_trans (le_max_right M_r 1) (le_max_left _ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 h1K
  refine ⟨1 / (K : ℝ), one_div_pos.2 hK_pos, fun f A B hfdeg hnonzero ↦ ?_⟩
  classical
  by_cases hAB : A = ∅ ∨ B = ∅
  · have hdiv1 : (1 : ℝ) / (K : ℝ) ≤ 1 := by rw [div_le_one hK_pos]; exact_mod_cast h1K
    refine ⟨A, Subset.rfl, B, Subset.rfl, by nlinarith [Nat.cast_nonneg (α := ℝ) A.card],
      by nlinarith [Nat.cast_nonneg (α := ℝ) B.card], by rcases hAB with rfl | rfl <;> simp⟩
  push Not at hAB
  obtain ⟨hAne, hBne⟩ := hAB
  have h4K : 4 ≤ K := le_trans (le_max_right (2 * r) 4) (le_max_right _ _)
  by_cases hBsmall : B.card < 2 * r
  · obtain ⟨y₀, hy₀⟩ := hBne
    obtain ⟨A', hA'A, hA'c, hsign⟩ := exists_subset_half_signInvariant A
      (fun x ↦ bipartitePolyEval f x y₀) (fun x hx ↦ hnonzero x hx y₀ hy₀)
    refine ⟨A', hA'A, {y₀}, Finset.singleton_subset_iff.2 hy₀, ?_, ?_,
      signInvariant_def.2 fun ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ↦ ?_⟩
    · rw [one_div, inv_mul_le_iff₀ hK_pos]
      exact_mod_cast hA'c.trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ K))
    · rw [one_div, inv_mul_le_iff₀ hK_pos]
      have h2rK : 2 * r ≤ K := le_trans (le_max_left (2 * r) 4) (le_max_right _ _)
      exact_mod_cast (show B.card ≤ K * ({y₀} : Finset (Fin d → ℝ)).card by simp; omega)
    · simp only [Finset.coe_singleton, mem_singleton_iff] at hy₁ hy₂
      subst hy₁; subst hy₂; exact signInvariant_def.1 hsign x₁ hx₁ x₂ hx₂
  obtain ⟨FR, hFR_card, hFR_deg, hFR_good⟩ :=
    exists_good_sample ht1 hM_k ht_bound hfdeg (Nat.le_of_not_lt hBsmall) hnonzero
  let 𝒞fin := (finite_collinsCAD d FR).toFinset
  have h𝒞fin_card : 𝒞fin.card ≤ M_r := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_collinsCAD d FR)]
    exact hM_r FR hFR_card hFR_deg
  have hA_sum : A.card ≤ ∑ E ∈ 𝒞fin, (A.filter (fun x ↦ x ∈ E)).card :=
    (Finset.card_le_card fun x hx ↦ Finset.mem_biUnion.2
      ⟨collinsCADCell d FR x, (Set.Finite.mem_toFinset _).2 (collinsCADCell_mem d FR x),
        Finset.mem_filter.2 ⟨hx, mem_collinsCADCell d FR x⟩⟩).trans Finset.card_biUnion_le
  have hex_heavy : ∃ E ∈ 𝒞fin, A.card ≤ M_r * (A.filter (fun x ↦ x ∈ E)).card := by
    by_contra hnone; push Not at hnone
    obtain ⟨x₀, _⟩ := hAne
    have h𝒞ne : 𝒞fin.Nonempty :=
      ⟨collinsCADCell d FR x₀, (Set.Finite.mem_toFinset _).2 (collinsCADCell_mem d FR x₀)⟩
    have hlt := Finset.sum_lt_sum_of_nonempty h𝒞ne hnone
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    have := Nat.mul_le_mul_left M_r hA_sum
    have := Nat.mul_le_mul_right A.card h𝒞fin_card
    omega
  obtain ⟨E, hEfin, hEA_card⟩ := hex_heavy
  have hE : E ∈ collinsCAD d FR := (Set.Finite.mem_toFinset _).1 hEfin
  let A' := A.filter (fun x ↦ x ∈ E)
  have hA'ne : A'.Nonempty := Finset.card_pos.1 <| by_contra fun h0 ↦ by
    have hApos : 0 < A.card := Finset.card_pos.2 hAne
    have hA'0 : A'.card = 0 := Nat.eq_zero_of_not_pos h0
    dsimp only [A'] at hA'0; rw [hA'0, mul_zero] at hEA_card; omega
  obtain ⟨x₀, hx₀A'⟩ := hA'ne
  obtain ⟨hx₀A, hx₀E⟩ := Finset.mem_filter.1 hx₀A'
  obtain ⟨B_uncut, hBuB, hBuncut, hBu_ne⟩ := hFR_good E hE ⟨x₀, hx₀A, hx₀E⟩
  obtain ⟨B', hB'u, hB'c, hB'sign⟩ := exists_subset_half_signInvariant B_uncut
    (fun y ↦ bipartitePolyEval f x₀ y) (fun y hy ↦ hnonzero x₀ hx₀A y (hBuB hy))
  have hsign_y (y : Fin d → ℝ) (hy : y ∈ B_uncut) :
      SignInvariant (fun x ↦ bipartitePolyEval f x y) E := by
    have hcont : ContinuousOn (fun x ↦ bipartitePolyEval f x y) E := by
      have : (fun x ↦ bipartitePolyEval f x y) = fun x ↦ MvPolynomial.eval x (polyFixRight f y) :=
        funext fun x ↦ (eval_polyFixRight f x y).symm
      exact this ▸ (MvPolynomial.continuous_eval (polyFixRight f y)).continuousOn
    exact (isConnected_of_mem_collinsCAD hE).isPreconnected.signInvariant hcont (hBu_ne y hy)
  refine ⟨A', Finset.filter_subset _ _, B', hB'u.trans hBuB, ?_, ?_,
    signInvariant_def.2 fun ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ ↦ ?_⟩
  · rw [one_div, inv_mul_le_iff₀ hK_pos]
    have hMrK : M_r ≤ K := le_trans (le_max_left M_r 1) (le_max_left _ _)
    exact_mod_cast hEA_card.trans (Nat.mul_le_mul_right _ hMrK)
  · rw [one_div, inv_mul_le_iff₀ hK_pos]
    exact_mod_cast (show B.card ≤ K * B'.card by
      calc B.card ≤ 4 * B'.card := by omega
        _ ≤ K * B'.card := Nat.mul_le_mul_right _ h4K)
  · rw [signInvariant_def.1 (hsign_y y₁ (hB'u hy₁)) x₁ (Finset.mem_filter.1 hx₁).2 x₀ hx₀E,
      signInvariant_def.1 (hsign_y y₂ (hB'u hy₂)) x₂ (Finset.mem_filter.1 hx₂).2 x₀ hx₀E]
    exact signInvariant_def.1 hB'sign y₁ hy₁ y₂ hy₂

/-- **APPRS05 Semi-Algebraic Bipartite Homogeneity Theorem (finite family).** For any dimension
`d`, total-degree bound `D`, and family size `m`, there exists `c > 0` such that for every tuple
of `m` polynomials `f : Fin m → MvPolynomial (Fin d ⊕ Fin d) ℝ` of total degree at most `D` and
every pair of finite sets `A, B : Finset (Fin d → ℝ)` on whose product no `f j` vanishes, there
exist subsets `A' ⊆ A` and `B' ⊆ B` of sizes at least `c * A.card` and `c * B.card` on which
every `bipartitePolyEval (f j)` is simultaneously sign-invariant. -/
theorem exists_signInvariant_bipartite (d D m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : Fin m → MvPolynomial (Fin d ⊕ Fin d) ℝ)
      (A B : Finset (Fin d → ℝ)),
      (∀ j, (f j).totalDegree ≤ D) →
      (∀ j, ∀ x ∈ A, ∀ y ∈ B, bipartitePolyEval (f j) x y ≠ 0) →
      ∃ A' ⊆ A, ∃ B' ⊆ B,
        c * (A.card : ℝ) ≤ (A'.card : ℝ) ∧ c * (B.card : ℝ) ≤ (B'.card : ℝ) ∧
        ∀ j, SignInvariant (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ bipartitePolyEval (f j) z.1 z.2)
          ((A' : Set (Fin d → ℝ)) ×ˢ (B' : Set (Fin d → ℝ))) := by
  obtain ⟨c₁, hc₁, hone⟩ := exists_signInvariant_bipartite_one d D
  refine ⟨c₁ ^ m, pow_pos hc₁ m, ?_⟩
  induction m with
  | zero => exact fun _ A B _ _ ↦ ⟨A, Subset.rfl, B, Subset.rfl, by simp, by simp, fun j ↦ j.elim0⟩
  | succ m ih =>
    intro f A B hdeg hnonzero
    obtain ⟨A₁, hA₁A, B₁, hB₁B, hA₁c, hB₁c, hsign₁⟩ :=
      ih (fun j ↦ f j.castSucc) A B (fun j ↦ hdeg j.castSucc)
        (fun j x hx y hy ↦ hnonzero j.castSucc x hx y hy)
    obtain ⟨A', hA'A₁, B', hB'B₁, hA'c, hB'c, hsign_last⟩ :=
      hone (f (Fin.last m)) A₁ B₁ (hdeg (Fin.last m))
        (fun x hx y hy ↦ hnonzero (Fin.last m) x (hA₁A hx) y (hB₁B hy))
    refine ⟨A', hA'A₁.trans hA₁A, B', hB'B₁.trans hB₁B, ?_, ?_, fun j ↦ ?_⟩
    · calc c₁ ^ (m + 1) * (A.card : ℝ) = c₁ * (c₁ ^ m * (A.card : ℝ)) := by rw [pow_succ]; ring
        _ ≤ c₁ * (A₁.card : ℝ) := mul_le_mul_of_nonneg_left hA₁c hc₁.le
        _ ≤ (A'.card : ℝ) := hA'c
    · calc c₁ ^ (m + 1) * (B.card : ℝ) = c₁ * (c₁ ^ m * (B.card : ℝ)) := by rw [pow_succ]; ring
        _ ≤ c₁ * (B₁.card : ℝ) := mul_le_mul_of_nonneg_left hB₁c hc₁.le
        _ ≤ (B'.card : ℝ) := hB'c
    · exact Fin.lastCases hsign_last (fun j' ↦ (hsign₁ j').mono
        (Set.prod_mono (Finset.coe_subset.2 hA'A₁) (Finset.coe_subset.2 hB'B₁))) j

end BipartiteHomogeneity

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Exact cell decomposition of `collinsCAD 1 {X 0}` into the origin and the two open rays. -/
theorem collinsCAD_one_X_zero_eq :
    collinsCAD 1 {MvPolynomial.X (0 : Fin 1)} =
      {{x : Fin 1 → ℝ | x 0 = 0}, {x : Fin 1 → ℝ | x 0 < 0}, {x : Fin 1 → ℝ | 0 < x 0}} := by
  let F : Finset (MvPolynomial (Fin 1) ℝ) := {MvPolynomial.X (0 : Fin 1)}
  have hG : F.map (MvPolynomial.finSuccEquiv ℝ 0).toEquiv.toEmbedding = {Polynomial.X} := by
    ext p; simp [F, MvPolynomial.finSuccEquiv_X_zero]
  have huniv : (univ : Set (Fin 0 → ℝ)) ∈ collinsCAD 0
      (F.map (MvPolynomial.finSuccEquiv ℝ 0).toEquiv.toEmbedding).collinsProjection := by
    simp [collinsCAD_zero]
  obtain ⟨D⟩ := nonempty_delineation_of_mem_collinsCAD_proj huniv
  have hrange (x : (univ : Set (Fin 0 → ℝ))) : range (fun i ↦ D.root i x) = {0} := by
    rw [D.range_root x]; ext t; simp only [mem_ofPred_eq, mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨p, hp, _, hr⟩ ↦ by
        rw [hG, Finset.mem_singleton] at hp; subst hp; simpa [Polynomial.IsRoot] using hr,
      fun ht ↦ ⟨Polynomial.X, by rw [hG]; exact Finset.mem_singleton_self _, by simp, by simp [ht]⟩⟩
  have hcount : D.count = 1 := by
    let x₀ : (univ : Set (Fin 0 → ℝ)) := ⟨Fin.elim0, mem_univ _⟩
    have h := congrArg (fun s : Set ℝ ↦ Nat.card s) (hrange x₀)
    rw [Nat.card_range_of_injective (D.strictMono_root x₀).injective] at h; simpa using h
  have hroot0 (i : Fin D.count) (x : (univ : Set (Fin 0 → ℝ))) : D.root i x = 0 := by
    have : D.root i x ∈ range (fun a ↦ D.root a x) := ⟨i, rfl⟩
    rwa [hrange x, mem_singleton_iff] at this
  have hcell_eq : collinsCAD 1 F = stackCells (univ : Set (Fin 0 → ℝ)) D.root := by
    ext E; rw [mem_collinsCAD_succ_iff]
    refine ⟨fun ⟨C, hC, D', hE⟩ ↦ ?_, fun hE ↦ ⟨univ, huniv, D, hE⟩⟩
    rw [collinsCAD_zero, mem_singleton_iff] at hC; subst hC
    have : Nonempty (univ : Set (Fin 0 → ℝ)) := ⟨⟨Fin.elim0, mem_univ _⟩⟩
    rwa [Subsingleton.elim D' D] at hE
  have hsec0 (i : Fin D.count) :
      cylinder (univ : Set (Fin 0 → ℝ)) '' sectionSet D.root i = {y : Fin 1 → ℝ | y 0 = 0} := by
    ext y; rw [mem_image_cylinder]; simp [hroot0 i, eq_comm]
  have hsect_lt (j : Fin (D.count + 1)) (hj : j.val = 0) :
      cylinder (univ : Set (Fin 0 → ℝ)) '' sectorSet D.root j = {y : Fin 1 → ℝ | y 0 < 0} := by
    ext y; rw [mem_image_cylinder]
    simp only [mem_univ, mem_sectorSet, hroot0, exists_true_left, mem_ofPred_eq]
    exact ⟨fun ⟨_, h2⟩ ↦ h2 ⟨0, by omega⟩ (Fin.le_def.2 (by omega)),
      fun hy ↦ ⟨fun i hi ↦ by have : i.val < j.val := hi; omega, fun _ _ ↦ hy⟩⟩
  have hsect_gt (j : Fin (D.count + 1)) (hj : j.val = 1) :
      cylinder (univ : Set (Fin 0 → ℝ)) '' sectorSet D.root j = {y : Fin 1 → ℝ | 0 < y 0} := by
    ext y; rw [mem_image_cylinder]
    simp only [mem_univ, mem_sectorSet, hroot0, exists_true_left, mem_ofPred_eq]
    exact ⟨fun ⟨h1, _⟩ ↦ h1 ⟨0, by omega⟩ (Fin.lt_def.2 (by rw [Fin.val_castSucc]; omega)),
      fun hy ↦ ⟨fun _ _ ↦ hy, fun i hi ↦ by have : j.val ≤ i.val := hi; omega⟩⟩
  rw [hcell_eq]; ext E; rw [mem_stackCells]; simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl (hsec0 i)
    · rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
      · exact Or.inr (Or.inl (hsect_lt j hj))
      · exact Or.inr (Or.inr (hsect_gt j hj))
  · rcases h with rfl | rfl | rfl
    · exact Or.inl ⟨⟨0, by omega⟩, hsec0 _⟩
    · exact Or.inr ⟨⟨0, by omega⟩, hsect_lt _ rfl⟩
    · exact Or.inr ⟨⟨1, by omega⟩, hsect_gt _ rfl⟩

/-- Concrete nontrivial cell-count witness: `collinsCAD 1 {X 0}` has exactly `3` cells, contains
the positive ray `{x | 0 < x 0}`, and does not contain `Set.univ`. -/
theorem ncard_collinsCAD_one_X_zero :
    (collinsCAD 1 {MvPolynomial.X (0 : Fin 1)}).ncard = 3 ∧
      {x : Fin 1 → ℝ | 0 < x 0} ∈ collinsCAD 1 {MvPolynomial.X (0 : Fin 1)} ∧
      (univ : Set (Fin 1 → ℝ)) ∉ collinsCAD 1 {MvPolynomial.X (0 : Fin 1)} := by
  rw [collinsCAD_one_X_zero_eq]
  have h12 : ({x : Fin 1 → ℝ | x 0 = 0} : Set (Fin 1 → ℝ)) ≠ {x | x 0 < 0} := fun h ↦ by
    have : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ {x : Fin 1 → ℝ | x 0 < 0} := h ▸ rfl; norm_num at this
  have h13 : ({x : Fin 1 → ℝ | x 0 = 0} : Set (Fin 1 → ℝ)) ≠ {x | 0 < x 0} := fun h ↦ by
    have : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ {x : Fin 1 → ℝ | 0 < x 0} := h ▸ rfl; norm_num at this
  have h23 : ({x : Fin 1 → ℝ | x 0 < 0} : Set (Fin 1 → ℝ)) ≠ {x | 0 < x 0} := fun h ↦ by
    have : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ {x : Fin 1 → ℝ | 0 < x 0} := h ▸ (by norm_num)
    norm_num at this
  refine ⟨?_, by simp, ?_⟩
  · rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
      Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ {x | x 0 = 0} := h ▸ mem_univ _; norm_num at this
    · have : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ {x | x 0 < 0} := h ▸ mem_univ _; norm_num at this
    · have : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈ {x | 0 < x 0} := h ▸ mem_univ _; norm_num at this

/-- Concrete nontrivial `Fin 2 × Fin 2` bipartite witness on `ℝ ^ 2`: for
`f = X (inl 0) - X (inr 0)` on `A = {![0, 0], ![2, 0]}` and `B = {![1, 0], ![3, 0]}` in `ℝ ^ 2`,
`f` is everywhere nonzero on `A × B`, fails to be sign-invariant on all of `A × B`, and is
sign-invariant on the sub-rectangle `{![0, 0]} × B`. -/
theorem bipartitePolyEval_witness_finTwo :
    let f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
      MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inr 0)
    let a₀ : Fin 2 → ℝ := ![0, 0]
    let A : Finset (Fin 2 → ℝ) := {a₀, ![2, 0]}
    let B : Finset (Fin 2 → ℝ) := {![1, 0], ![3, 0]}
    A.card = 2 ∧ B.card = 2 ∧ (∀ x ∈ A, ∀ y ∈ B, bipartitePolyEval f x y ≠ 0) ∧
      ¬ SignInvariant (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ bipartitePolyEval f z.1 z.2)
          ((A : Set (Fin 2 → ℝ)) ×ˢ (B : Set (Fin 2 → ℝ))) ∧
      SignInvariant (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ bipartitePolyEval f z.1 z.2)
          (({a₀} : Set (Fin 2 → ℝ)) ×ˢ (B : Set (Fin 2 → ℝ))) := by
  classical
  dsimp only
  have ha_ne : (![0, 0] : Fin 2 → ℝ) ≠ ![2, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
  have hb_ne : (![1, 0] : Fin 2 → ℝ) ≠ ![3, 0] := fun h ↦ by have := congrFun h 0; norm_num at this
  refine ⟨by simp [ha_ne], by simp [hb_ne], ?_, ?_, signInvariant_def.2 ?_⟩
  · intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  · intro hsi
    have hEq := signInvariant_def.1 hsi ((![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ))
      (by simp) ((![2, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)) (by simp)
    norm_num [bipartitePolyEval_sub, bipartitePolyEval_X_inl, bipartitePolyEval_X_inr] at hEq
  · rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
    rw [mem_singleton_iff] at hx₁ hx₂; subst hx₁; subst hx₂
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
      norm_num [bipartitePolyEval_sub, bipartitePolyEval_X_inl, bipartitePolyEval_X_inr]

end Witnesses

end MvPolynomial
