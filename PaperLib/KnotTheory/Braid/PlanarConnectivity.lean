/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.KnotTheory.PDCode.Circle
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
public import TauCeti.KnotTheory.PDCode.Planar

import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic
import TauCeti.KnotTheory.PDCode.Oriented.ClaspInsertion
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Two.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Two.Basic

/-!
# Connectivity Reduction for Planar Oriented PD-Codes

This module proves that every planar oriented planar-diagram (PD) code with at least one crossing
is Reidemeister equivalent to a connected planar oriented PD-code having no crossing-free circle
components, and derives the full dichotomy (0-crossing unlink versus connected crossing-rich
diagram) for nonempty planar oriented PD-codes under standard Lean axioms.

## Main results

* `PaperLib.OrientedPDCode.adjoinCircle_isPlanar_iff`: adjoining a crossing-free oriented circle
  preserves planarity of the underlying PD-code.
* `PaperLib.OrientedPDCode.exists_crossinglessComponentCount_eq_zero_of_pos`: any planar oriented
  PD-code with at least one crossing is Reidemeister equivalent to a planar oriented PD-code with
  at least one crossing and no crossing-free circle components.
* `PaperLib.OrientedPDCode.exists_connected_of_pos`: any planar oriented PD-code with at least one
  crossing is Reidemeister equivalent to a connected planar oriented PD-code with the same number
  of crossing-free circle components.
* `PaperLib.OrientedPDCode.exists_connected_planar_reidemeisterEquiv`: every nonempty planar
  oriented PD-code is Reidemeister equivalent either to a nonempty 0-crossing diagram or to a
  connected planar oriented PD-code with no crossing-free circle components.

## References

* J. W. Alexander, *A lemma on systems of knotted curves*, Proc. Natl. Acad. Sci. USA 9 (1923),
  93-95.
* P. Vogel, *Representation of links by braids: a new algorithm*, Comment. Math. Helv. 65 (1990),
  104-113.
-/

public section

namespace PaperLib.OrientedPDCode

open TauCeti TauCeti.OrientedPDCode

private lemma toPermutationTriple_adjoinCircle {m : ℕ} (D : PDCode m) :
    D.adjoinCircle.toPermutationTriple = D.toPermutationTriple := by
  apply PermutationTriple.ext_of_two
  · simp [PDCode.toPermutationTriple_σ0, PDCode.crossingRotation_def]
  · simp [PDCode.toPermutationTriple_σ1]

/-- Adjoining a crossing-free oriented circle preserves planarity of the underlying PD-code. -/
theorem adjoinCircle_isPlanar_iff {m : ℕ} (D : OrientedPDCode m) (o : Bool) :
    (D.adjoinCircle o).toPDCode.IsPlanar ↔ D.toPDCode.IsPlanar := by
  rw [toPDCode_adjoinCircle, PDCode.isPlanar_def, PDCode.isPlanar_def,
    toPermutationTriple_adjoinCircle]

/-- Every planar oriented PD-code with at least one crossing is Reidemeister equivalent to a planar
oriented PD-code with at least one crossing and no crossing-free circle components. -/
theorem exists_crossinglessComponentCount_eq_zero_of_pos
    {m : ℕ} (D : OrientedPDCode m) (hm : 0 < m) (hplanar : D.toPDCode.IsPlanar) :
    ∃ (m' : ℕ) (D' : OrientedPDCode m'),
      0 < m' ∧ ReidemeisterEquiv D D' ∧ D'.toPDCode.IsPlanar ∧
      D'.crossinglessComponentCount = 0 := by
  suffices ∀ (k : ℕ) {m : ℕ} (D : OrientedPDCode m),
      0 < m → D.toPDCode.IsPlanar → D.crossinglessComponentCount = k →
      ∃ (m' : ℕ) (D' : OrientedPDCode m'),
        0 < m' ∧ ReidemeisterEquiv D D' ∧ D'.toPDCode.IsPlanar ∧
        D'.crossinglessComponentCount = 0 from
    this D.crossinglessComponentCount D hm hplanar rfl
  intro k
  induction k with
  | zero =>
    intro m D hm hplanar hk
    exact ⟨m, D, hm, .refl D, hplanar, hk⟩
  | succ k ih =>
    intro m D hm hplanar hk
    have hne : D.crossinglessComponents ≠ 0 := by
      intro h0
      have hcard := D.card_crossinglessComponents
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨o, ho⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨D₀, rfl⟩ := exists_eq_adjoinCircle_of_mem ho
    let p : Fin (4 * m) := ⟨0, by omega⟩
    let D₁ : OrientedPDCode (m + 2) := D₀.insertCircleClasp p o true
    have hplanar₀ : D₀.toPDCode.IsPlanar := (adjoinCircle_isPlanar_iff D₀ o).mp hplanar
    have hplanar₁ : D₁.toPDCode.IsPlanar := by
      rw [toPDCode_insertCircleClasp, PDCode.isPlanar_insertCircleClasp_iff]
      exact hplanar₀
    have hk₁ : D₁.crossinglessComponentCount = k := by
      have h1 : D₁.crossinglessComponentCount = D₀.crossinglessComponentCount := by
        rw [← D₁.card_crossinglessComponents, crossinglessComponents_insertCircleClasp,
          D₀.card_crossinglessComponents]
      have h2 : (D₀.adjoinCircle o).crossinglessComponentCount =
          D₀.crossinglessComponentCount + 1 := by
        rw [← (D₀.adjoinCircle o).card_crossinglessComponents, crossinglessComponents_adjoinCircle,
          Multiset.card_cons, D₀.card_crossinglessComponents]
      omega
    obtain ⟨m', D', hm', hEq', hP', hZero'⟩ := ih D₁ (by omega) hplanar₁ hk₁
    exact ⟨m', D', hm', (reidemeisterEquiv_insertCircleClasp D₀ p o true).trans hEq', hP', hZero'⟩

private lemma isConnected_of_card_monodromyOrbit_le_one {m : ℕ} (D : OrientedPDCode m)
    (hm : 0 < m) (hcard : Nat.card D.toPermutationTriple.MonodromyOrbit ≤ 1) :
    D.toPermutationTriple.IsConnected := by
  rw [PermutationTriple.isConnected_iff]
  refine ⟨by omega, ?_⟩
  have hsub : Subsingleton D.toPermutationTriple.MonodromyOrbit :=
    Finite.card_le_one_iff_subsingleton.mp hcard
  refine ⟨fun x y ↦ ?_⟩
  have hq : (Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * m))) y :
      D.toPermutationTriple.MonodromyOrbit) =
      Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * m))) x :=
    Subsingleton.elim _ _
  have hrel : MulAction.orbitRel D.toPermutationTriple.monodromyGroup (Fin (4 * m)) y x :=
    Quotient.exact hq
  exact hrel

private lemma exists_not_mem_orbit_of_one_lt_card {m : ℕ} (D : OrientedPDCode m)
    (hcard : 1 < Nat.card D.toPermutationTriple.MonodromyOrbit) :
    ∃ p q : Fin (4 * m), q ∉ MulAction.orbit D.toPermutationTriple.monodromyGroup p := by
  have hnt : Nontrivial D.toPermutationTriple.MonodromyOrbit :=
    Finite.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨O₁, O₂, hne⟩ := exists_pair_ne D.toPermutationTriple.MonodromyOrbit
  obtain ⟨p, rfl⟩ := Quotient.exists_rep O₁
  obtain ⟨q, rfl⟩ := Quotient.exists_rep O₂
  refine ⟨p, q, fun hmem ↦ hne ?_⟩
  exact (Quotient.sound hmem).symm

/-- Every planar oriented PD-code with at least one crossing is Reidemeister equivalent to a
connected planar oriented PD-code having the same number of crossing-free circle components. -/
theorem exists_connected_of_pos
    {m : ℕ} (D : OrientedPDCode m) (hm : 0 < m) (hplanar : D.toPDCode.IsPlanar) :
    ∃ (m' : ℕ) (D' : OrientedPDCode m'),
      ReidemeisterEquiv D D' ∧ D'.toPDCode.IsPlanar ∧
      D'.toPermutationTriple.IsConnected ∧
      D'.crossinglessComponentCount = D.crossinglessComponentCount := by
  suffices ∀ (c : ℕ) {m : ℕ} (D : OrientedPDCode m),
      0 < m → D.toPDCode.IsPlanar → Nat.card D.toPermutationTriple.MonodromyOrbit = c →
      ∃ (m' : ℕ) (D' : OrientedPDCode m'),
        ReidemeisterEquiv D D' ∧ D'.toPDCode.IsPlanar ∧
        D'.toPermutationTriple.IsConnected ∧
        D'.crossinglessComponentCount = D.crossinglessComponentCount from
    this (Nat.card D.toPermutationTriple.MonodromyOrbit) D hm hplanar rfl
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro m D hm hplanar hc
    by_cases hc1 : c ≤ 1
    · exact ⟨m, D, .refl D, hplanar,
        isConnected_of_card_monodromyOrbit_le_one D hm (hc.trans_le hc1), rfl⟩
    · have hlt : 1 < Nat.card D.toPermutationTriple.MonodromyOrbit := by omega
      obtain ⟨p, q, hnotmem⟩ := exists_not_mem_orbit_of_one_lt_card D hlt
      have hqp : q ≠ p := by
        rintro rfl
        exact hnotmem (MulAction.mem_orbit_self q)
      have hqe : q ≠ D.edgePair.val p := by
        intro h
        exact hnotmem ⟨⟨D.edgePair.val, D.toPDCode.edgePair_mem_monodromyGroup⟩, h.symm⟩
      let D₁ : OrientedPDCode (m + 2) := D.insertClasp p q true hqp hqe
      have hEq₁ : ReidemeisterEquiv D D₁ :=
        reidemeisterEquiv_insertClasp D p q true hqp hqe (Or.inr hnotmem)
      have hplanar₁ : D₁.toPDCode.IsPlanar := by
        rw [toPDCode_insertClasp,
          PDCode.isPlanar_insertClasp_iff_of_not_mem_orbit D.toPDCode p q true hqp hqe hnotmem]
        exact hplanar
      have hcard₁ : Nat.card D₁.toPermutationTriple.MonodromyOrbit + 1 = c := by
        rw [← hc, toPDCode_insertClasp]
        exact PDCode.card_monodromyOrbit_insertClasp_add_one_of_not_mem_orbit
          D.toPDCode p q true hqp hqe hnotmem
      have hcount₁ : D₁.crossinglessComponentCount = D.crossinglessComponentCount := by
        rw [← D₁.card_crossinglessComponents, crossinglessComponents_insertClasp,
          D.card_crossinglessComponents]
      obtain ⟨m', D', hEq', hP', hConn', hCount'⟩ :=
        ih (Nat.card D₁.toPermutationTriple.MonodromyOrbit) (by omega) D₁ (by omega) hplanar₁ rfl
      exact ⟨m', D', hEq₁.trans hEq', hP', hConn', hCount'.trans hcount₁⟩

/-- Every nonempty planar oriented PD-code is Reidemeister equivalent either to a nonempty
0-crossing oriented PD-code or to a connected planar oriented PD-code with no crossing-free circle
components. -/
theorem exists_connected_planar_reidemeisterEquiv
    {m : ℕ} (D : OrientedPDCode m) (hplanar : D.toPDCode.IsPlanar)
    (hpos : 0 < D.toPDCode.componentCount) :
    (∃ (D₀ : OrientedPDCode 0), ReidemeisterEquiv D D₀ ∧ 0 < D₀.toPDCode.componentCount) ∨
    (∃ (m' : ℕ) (D' : OrientedPDCode m'),
      ReidemeisterEquiv D D' ∧ D'.toPDCode.IsPlanar ∧
      D'.toPermutationTriple.IsConnected ∧ D'.crossinglessComponentCount = 0) := by
  cases m with
  | zero => exact Or.inl ⟨D, .refl D, hpos⟩
  | succ k =>
    obtain ⟨m₁, D₁, hm₁, hEq₁, hP₁, hZero₁⟩ :=
      exists_crossinglessComponentCount_eq_zero_of_pos D (Nat.succ_pos k) hplanar
    obtain ⟨m₂, D₂, hEq₂, hP₂, hConn₂, hCount₂⟩ :=
      exists_connected_of_pos D₁ hm₁ hP₁
    exact Or.inr ⟨m₂, D₂, hEq₁.trans hEq₂, hP₂, hConn₂, hCount₂.trans hZero₁⟩

end PaperLib.OrientedPDCode
