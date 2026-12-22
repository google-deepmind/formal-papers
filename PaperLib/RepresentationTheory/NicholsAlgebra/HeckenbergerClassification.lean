module

public import PaperLib.Algebra.QuantumGroup.BraidedLieAlgebra
public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.ClassicalForkChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.PBWBasis
import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoClassification
import PaperLib.RepresentationTheory.NicholsAlgebra.RankTwoClosure
import PaperLib.RepresentationTheory.NicholsAlgebra.RankThreeChambers
import PaperLib.RepresentationTheory.NicholsAlgebra.TypeBChambers

/-!
# Heckenberger's Classification of Arithmetic Generalized Dynkin Diagrams

This module formalizes the classification predicates and published external pillars for
finite-dimensional Nichols algebras of diagonal type, Nichols braided Lie algebras, and
arithmetic generalized Dynkin diagrams in characteristic zero: Weyl-groupoid equivalence
(`IsWeylEquiv`), diagram extensions (`chainAttachRight`, `chainAttachFork`), Table C
(`IsTableCDiagram`, `IsHeckenbergerClassical`), classical families (`IsClassicalType1`..`7`,
`IsClassicalType1To7`), rank-2 Table 1 (`IsHeckenbergerRankTwoGDD`, `gddOrderTriple`,
`heckenbergerSporadicOrderTriples`), rank-3 Table 2 (`IsHeckenbergerRankThreeGDD`), published
classification pillars, quasi-affine corollaries, and unconditional Table 1/2 and sharpness
witnesses proved under standard Lean axioms.

## References

* I. Heckenberger, *Invent. Math.* **164** (2006), 175–188;
  *Algebr. Represent. Theory* **11** (2008), 115–132; *Adv. Math.* **220** (2009), 59–124.
* I. Angiono, *J. Reine Angew. Math.* **683** (2013), 189–251.
* W. Wu, S. Zhang, Y.-Z. Zhang, *Int. J. Math.* **26** (2015), 1550082.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Finite-order necessity and propagation along Weyl-groupoid reflections -/

section FinOrderPropagation

variable {I K : Type*} [Field K]

private lemma sub_one_mul_qInt_local (u : K) (n : ℕ) :
    (u - 1) * QAnalogue.qInt u n = u ^ n - 1 := by
  induction n with
  | zero => simp [QAnalogue.qInt_zero]
  | succ k ih => rw [QAnalogue.qInt_succ, mul_add, ih, pow_succ]; ring

/-- If `NicholsAlgebra (valMatrix q)` is finite-dimensional over `K`, then every reflected diagonal
entry `reflMatrixWord q w i i` has finite multiplicative order. -/
theorem isOfFinOrder_reflMatrixWord_of_finite (q : Matrix I I Kˣ)
    (hfin : Module.Finite K (NicholsAlgebra (valMatrix q))) (w : List I) (i : I) :
    IsOfFinOrder (reflMatrixWord q w i i) := by
  have hlt := lt_top_iff_ne_top.mpr (quantumTruncOrder_ne_top_of_finite _ i
    (finite_nicholsAlgebra_reflMatrixWord q w hfin))
  rcases quantumTruncOrder_lt_top_iff.mp hlt with ⟨n, _, hq0⟩
  have hmul := sub_one_mul_qInt_local ((reflMatrixWord q w i i : Kˣ) : K) n
  rw [valMatrix_apply] at hq0; rw [hq0, mul_zero] at hmul
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, by omega, Units.ext (by simpa using sub_eq_zero.mp hmul.symm)⟩

end FinOrderPropagation

namespace GeneralizedDynkinDiagram

/-! ### 2. Weyl-groupoid chamber equivalence and diagram extension constructors -/

section Extensions

variable {K : Type*} [Field K]

/-- Two generalized Dynkin diagrams `D₁, D₂` over `Kˣ` on `I` are Weyl-groupoid equivalent when
`D₁ = ofBraiding q` and `D₂` is isomorphic to `ofBraiding (reflMatrixWord q w)` for some diagonal
unit braiding `q` and reflection word `w : List I`. -/
def IsWeylEquiv {I : Type*} (D₁ D₂ : GeneralizedDynkinDiagram I Kˣ) : Prop :=
  ∃ (q : Matrix I I Kˣ) (w : List I), ofBraiding q = D₁ ∧ D₂.IsIso (ofBraiding (reflMatrixWord q w))

theorem isWeylEquiv_def {I : Type*} (D₁ D₂ : GeneralizedDynkinDiagram I Kˣ) :
    IsWeylEquiv D₁ D₂ = ∃ (q : Matrix I I Kˣ) (w : List I),
      ofBraiding q = D₁ ∧ D₂.IsIso (ofBraiding (reflMatrixWord q w)) := by rfl

theorem isWeylEquiv_iff {I : Type*} {D₁ D₂ : GeneralizedDynkinDiagram I Kˣ} :
    IsWeylEquiv D₁ D₂ ↔ ∃ (q : Matrix I I Kˣ) (w : List I),
      ofBraiding q = D₁ ∧ D₂.IsIso (ofBraiding (reflMatrixWord q w)) := by rfl

theorem IsWeylEquiv.refl {I : Type*} [LinearOrder I] (D : GeneralizedDynkinDiagram I Kˣ) :
    IsWeylEquiv D D := ⟨D.toUpperBraiding, [], ofBraiding_toUpperBraiding D,
  by rw [reflMatrixWord_nil, ofBraiding_toUpperBraiding]; exact IsIso.refl D⟩

theorem IsIso.isWeylEquiv {I : Type*} [LinearOrder I] {D₁ D₂ : GeneralizedDynkinDiagram I Kˣ}
    (h : D₁.IsIso D₂) : IsWeylEquiv D₁ D₂ :=
  ⟨D₁.toUpperBraiding, [], ofBraiding_toUpperBraiding D₁,
    by rw [reflMatrixWord_nil, ofBraiding_toUpperBraiding]; exact h.symm⟩

/-- Arithmeticity is preserved forward along `IsWeylEquiv`. -/
theorem IsArithmetic.of_isWeylEquiv {I : Type*} {D₁ D₂ : GeneralizedDynkinDiagram I Kˣ}
    (harith : D₁.IsArithmetic) (hw : IsWeylEquiv D₁ D₂) : D₂.IsArithmetic := by
  rw [isArithmetic_def] at harith; rcases harith with ⟨q₀, rfl, hq₀⟩
  rcases hw with ⟨q, w, hq_eq, hiso⟩
  have hq := (ofBraiding_eq_iff_isTwistEquiv.mp hq_eq.symm).isArithmeticBraiding_iff.mp hq₀
  exact hiso.isArithmetic_iff.mpr ((isArithmetic_ofBraiding_iff _).mpr (hq.reflMatrixWord w))

end Extensions

section ClassicalAndTableC

/-- Right-extension of `simpleChainGDD (n - 1) q S` on `{0, …, n - 2}` by attaching vertex
`n - 1` (with vertex label `dR`) to vertex `n - 2` via edge label `eR`. -/
@[expose]
noncomputable def chainAttachRight {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) : GeneralizedDynkinDiagram (Fin n) Kˣ where
  vertexLabel k :=
    if hk : k.val < n - 1 then (simpleChainGDD (n - 1) q S).vertexLabel ⟨k.val, hk⟩ else dR
  edgeLabel i j :=
    if hi : i.val < n - 1 then
      if hj : j.val < n - 1 then (simpleChainGDD (n - 1) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if i.val = n - 2 ∧ j.val = n - 1 then eR else 1
    else if j.val < n - 1 then if j.val = n - 2 ∧ i.val = n - 1 then eR else 1 else 1
  edgeLabel_self i := by split_ifs <;> [exact (simpleChainGDD (n - 1) q S).edgeLabel_self _; rfl]
  edgeLabel_symm i j := by by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1 <;>
    simp [hi, hj, (simpleChainGDD (n - 1) q S).edgeLabel_symm]

@[simp] theorem chainAttachRight_vertexLabel_of_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) {k : Fin n} (hk : k.val < n - 1) :
    (chainAttachRight n q S eR dR).vertexLabel k =
      (simpleChainGDD (n - 1) q S).vertexLabel ⟨k.val, hk⟩ := by simp [chainAttachRight, hk]

@[simp] theorem chainAttachRight_vertexLabel_of_not_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) {k : Fin n} (hk : ¬ k.val < n - 1) :
    (chainAttachRight n q S eR dR).vertexLabel k = dR := by simp [chainAttachRight, hk]

@[simp] theorem chainAttachRight_edgeLabel_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 1))) (eR dR : Kˣ) {i j : Fin n} (hi : i.val < n - 1)
    (hj : j.val < n - 1) : (chainAttachRight n q S eR dR).edgeLabel i j =
      (simpleChainGDD (n - 1) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  simp [chainAttachRight, hi, hj]

@[simp] theorem chainAttachRight_edgeLabel_attach {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (q : Kˣ) (S : Finset (Fin (n - 1))) (eR dR : Kˣ) :
    (chainAttachRight n q S eR dR).edgeLabel ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = eR := by
  simp [chainAttachRight, show n - 2 < n - 1 by omega]

/-- Fork-extension of `simpleChainGDD (n - 2) q S` on `{0, …, n - 3}` by attaching vertices
`n - 2` (label `dF₁`, edge `eF₁` to `n - 3`) and `n - 1` (label `dF₂`, edge `eF₂` to `n - 3`),
with mutual edge `eL` between `n - 2` and `n - 1`. -/
@[expose]
noncomputable def chainAttachFork {K : Type*} [CommRing K] (n : ℕ) (q : Kˣ)
    (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    GeneralizedDynkinDiagram (Fin n) Kˣ where
  vertexLabel k :=
    if hk : k.val < n - 2 then (simpleChainGDD (n - 2) q S).vertexLabel ⟨k.val, hk⟩
    else if k.val = n - 2 then dF₁ else dF₂
  edgeLabel i j :=
    if i = j then 1 else if hi : i.val < n - 2 then
      if hj : j.val < n - 2 then (simpleChainGDD (n - 2) q S).edgeLabel ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else if i.val = n - 3 ∧ j.val = n - 2 then eF₁
      else if i.val = n - 3 ∧ j.val = n - 1 then eF₂ else 1
    else if j.val < n - 2 then
      if j.val = n - 3 ∧ i.val = n - 2 then eF₁
      else if j.val = n - 3 ∧ i.val = n - 1 then eF₂ else 1
    else eL
  edgeLabel_self _ := by simp
  edgeLabel_symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hi : i.val < n - 2 <;> by_cases hj : j.val < n - 2 <;>
        simp [hij, Ne.symm hij, hi, hj, (simpleChainGDD (n - 2) q S).edgeLabel_symm]

@[simp] theorem chainAttachFork_vertexLabel_of_lt {K : Type*} [CommRing K] {n : ℕ} (q : Kˣ)
    (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) {k : Fin n} (hk : k.val < n - 2) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel k =
      (simpleChainGDD (n - 2) q S).vertexLabel ⟨k.val, hk⟩ := by simp [chainAttachFork, hk]

@[simp] theorem chainAttachFork_vertexLabel_first {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel ⟨n - 2, by omega⟩ = dF₁ := by
  simp [chainAttachFork]

@[simp] theorem chainAttachFork_vertexLabel_second {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).vertexLabel ⟨n - 1, by omega⟩ = dF₂ := by
  simp [chainAttachFork, show ¬ n - 1 < n - 2 by omega, show n - 1 ≠ n - 2 by omega]

@[simp] theorem chainAttachFork_edgeLabel_first {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n)
    (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ =
      eF₁ := by
  simp [chainAttachFork, Fin.ext_iff, show n - 3 ≠ n - 2 by omega, show n - 3 < n - 2 by omega]

@[simp] theorem chainAttachFork_edgeLabel_leaves {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n)
    (q : Kˣ) (S : Finset (Fin (n - 2))) (eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    (chainAttachFork n q S eF₁ eF₂ dF₁ dF₂ eL).edgeLabel ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ =
      eL := by
  simp [chainAttachFork, Fin.ext_iff, show n - 2 ≠ n - 1 by omega, show ¬ n - 1 < n - 2 by omega]

/-- A diagram `E` on `Fin m` appears in Rows 1–10 of Heckenberger's Table C (*Adv. Math.* **220**,
2009, Table C, rank `m ≥ 5`): Rows 1–2 (`C_{m, q⁻¹, S}`), Row 3 (`C_{m-1, q^2, ∅}` + `q⁻², [q]`),
Row 4, Rows 5–6, Rows 7/9/10, Rows 8/10 (`q, q, 1` fork), and Rows 9/10 (`-1, -1, q^2` fork). -/
def IsTableCDiagram {K : Type*} [CommRing K] {m : ℕ}
    (E : GeneralizedDynkinDiagram (Fin m) Kˣ) : Prop :=
  5 ≤ m ∧
    ((∃ (q : Kˣ) (S : Finset (Fin m)), q ≠ 1 ∧ E.IsIso (simpleChainGDD m q⁻¹ S)) ∨
      (∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ E.IsIso (chainAttachRight m (q ^ 2) ∅ (q⁻¹ ^ 2) q)) ∨
      (∃ (q : Kˣ) (S : Finset (Fin (m - 1))), (q : K) ^ 4 ≠ 1 ∧
        ((S.Nonempty ∧ E.IsIso (chainAttachRight m (q ^ 2) S (q⁻¹ ^ 2) q)) ∨
          E.IsIso (chainAttachRight m (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹)))) ∨
      (∃ (q : Kˣ) (S : Finset (Fin (m - 1))), IsPrimitiveRoot (q : K) 3 ∧
        E.IsIso (chainAttachRight m (-q⁻¹) S (-q) q)) ∨
      (∃ (q : Kˣ) (S : Finset (Fin (m - 1))), (q : K) ^ 2 ≠ 1 ∧
        E.IsIso (chainAttachRight m q S (q⁻¹ ^ 2) (q ^ 2))) ∨
      (∃ (q : Kˣ) (S : Finset (Fin (m - 2))), q ≠ 1 ∧
        E.IsIso (chainAttachFork m q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := q) (dF₂ := q)
          (eL := 1))) ∨
      (∃ (q : Kˣ) (S : Finset (Fin (m - 2))), (q : K) ^ 2 ≠ 1 ∧
        E.IsIso (chainAttachFork m q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := -1) (dF₂ := -1)
          (eL := q ^ 2))))

theorem isTableCDiagram_def {K : Type*} [CommRing K] {m : ℕ}
    (E : GeneralizedDynkinDiagram (Fin m) Kˣ) :
    IsTableCDiagram E = (5 ≤ m ∧
      ((∃ (q : Kˣ) (S : Finset (Fin m)), q ≠ 1 ∧ E.IsIso (simpleChainGDD m q⁻¹ S)) ∨
        (∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ E.IsIso (chainAttachRight m (q ^ 2) ∅ (q⁻¹ ^ 2) q)) ∨
        (∃ (q : Kˣ) (S : Finset (Fin (m - 1))), (q : K) ^ 4 ≠ 1 ∧
          ((S.Nonempty ∧ E.IsIso (chainAttachRight m (q ^ 2) S (q⁻¹ ^ 2) q)) ∨
            E.IsIso (chainAttachRight m (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹)))) ∨
        (∃ (q : Kˣ) (S : Finset (Fin (m - 1))), IsPrimitiveRoot (q : K) 3 ∧
          E.IsIso (chainAttachRight m (-q⁻¹) S (-q) q)) ∨
        (∃ (q : Kˣ) (S : Finset (Fin (m - 1))), (q : K) ^ 2 ≠ 1 ∧
          E.IsIso (chainAttachRight m q S (q⁻¹ ^ 2) (q ^ 2))) ∨
        (∃ (q : Kˣ) (S : Finset (Fin (m - 2))), q ≠ 1 ∧
          E.IsIso (chainAttachFork m q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := q) (dF₂ := q)
            (eL := 1))) ∨
        (∃ (q : Kˣ) (S : Finset (Fin (m - 2))), (q : K) ^ 2 ≠ 1 ∧
          E.IsIso (chainAttachFork m q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := -1) (dF₂ := -1)
            (eL := q ^ 2))))) := by rfl

/-- Following Heckenberger (*Adv. Math.* **220**, 2009, Table C), a diagram `D` on `Fin n` is
*classical* when it is connected and isomorphic to an induced sub-diagram of Table C. -/
def IsHeckenbergerClassical {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : Prop :=
  D.IsConnected ∧ ∃ (m : ℕ) (E : GeneralizedDynkinDiagram (Fin m) Kˣ) (f : Fin n ↪ Fin m),
    IsTableCDiagram E ∧ D.IsIso (E.induce f)

theorem isHeckenbergerClassical_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsHeckenbergerClassical D = (D.IsConnected ∧
      ∃ (m : ℕ) (E : GeneralizedDynkinDiagram (Fin m) Kˣ) (f : Fin n ↪ Fin m),
        IsTableCDiagram E ∧ D.IsIso (E.induce f)) := by rfl
/-- Classical Type 1 (`n ≥ 2`, `q^2 ≠ 1`): `C_{n-1, q, S}` attached by `q⁻²` to `[q^2]`. -/
def IsClassicalType1 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 2 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin (n - 1))),
  (q : K) ^ 2 ≠ 1 ∧ D.IsIso (chainAttachRight n q S (q⁻¹ ^ 2) (q ^ 2))
theorem isClassicalType1_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType1 D = (2 ≤ n ∧ ∃ (q : Kˣ)
      (S : Finset (Fin (n - 1))), (q : K) ^ 2 ≠ 1 ∧
      D.IsIso (chainAttachRight n q S (q⁻¹ ^ 2) (q ^ 2))) := by rfl
/-- Classical Type 2 (`n ≥ 2`, `q^2 ≠ 1`): `C_{n-1, q^2, S}` attached by `q⁻²` to `[q]`. -/
def IsClassicalType2 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 2 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin (n - 1))),
  (q : K) ^ 2 ≠ 1 ∧ D.IsIso (chainAttachRight n (q ^ 2) S (q⁻¹ ^ 2) q)
theorem isClassicalType2_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType2 D = (2 ≤ n ∧ ∃ (q : Kˣ)
      (S : Finset (Fin (n - 1))), (q : K) ^ 2 ≠ 1 ∧
      D.IsIso (chainAttachRight n (q ^ 2) S (q⁻¹ ^ 2) q)) := by rfl
/-- Classical Type 3 (`n ≥ 2`, `q^2 ≠ 1`): `C_{n-1, q⁻², S}` attached by `q^2` to `[-q⁻¹]`. -/
def IsClassicalType3 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 2 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin (n - 1))),
  (q : K) ^ 2 ≠ 1 ∧ D.IsIso (chainAttachRight n (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹))
theorem isClassicalType3_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType3 D = (2 ≤ n ∧ ∃ (q : Kˣ)
      (S : Finset (Fin (n - 1))), (q : K) ^ 2 ≠ 1 ∧
      D.IsIso (chainAttachRight n (q⁻¹ ^ 2) S (q ^ 2) (-q⁻¹))) := by rfl
/-- Classical Type 4 (`n ≥ 2`, `q ∈ R_3`): `C_{n-1, -q⁻¹, S}` attached by `-q` to `[q]`. -/
def IsClassicalType4 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 2 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin (n - 1))),
  IsPrimitiveRoot (q : K) 3 ∧ D.IsIso (chainAttachRight n (-q⁻¹) S (-q) q)
theorem isClassicalType4_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType4 D = (2 ≤ n ∧ ∃ (q : Kˣ)
      (S : Finset (Fin (n - 1))), IsPrimitiveRoot (q : K) 3 ∧
      D.IsIso (chainAttachRight n (-q⁻¹) S (-q) q)) := by rfl
/-- Classical Type 5 (`n ≥ 3`, `q ≠ 1`): `C_{n-2, q, S}` with fork `(q⁻¹, q⁻¹, [q], [q], 1)`. -/
def IsClassicalType5 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 3 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin (n - 2))),
  q ≠ 1 ∧ D.IsIso (chainAttachFork n q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := q) (dF₂ := q) (eL := 1))
theorem isClassicalType5_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType5 D = (3 ≤ n ∧ ∃ (q : Kˣ)
      (S : Finset (Fin (n - 2))), q ≠ 1 ∧
      D.IsIso (chainAttachFork n q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := q) (dF₂ := q) (eL := 1))) :=
  by rfl
/-- Classical Type 6 (`n ≥ 3`, `q^2 ≠ 1`): `C_{n-2, q, S}` with fork
`(q⁻¹, q⁻¹, [-1], [-1], q^2)`. -/
def IsClassicalType6 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 3 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin (n - 2))),
  (q : K) ^ 2 ≠ 1 ∧
    D.IsIso (chainAttachFork n q S (eF₁ := q⁻¹) (eF₂ := q⁻¹) (dF₁ := -1) (dF₂ := -1) (eL := q ^ 2))
theorem isClassicalType6_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType6 D = (3 ≤ n ∧ ∃ (q : Kˣ)
      (S : Finset (Fin (n - 2))), (q : K) ^ 2 ≠ 1 ∧ D.IsIso (chainAttachFork n q S (eF₁ := q⁻¹)
        (eF₂ := q⁻¹) (dF₁ := -1) (dF₂ := -1) (eL := q ^ 2))) := by rfl
/-- Classical Type 7 (`n ≥ 1`, `q ≠ 1`): `C_{n, q⁻¹, S}`. -/
def IsClassicalType7 {K : Type*} [CommRing K] {n : ℕ} (D : GeneralizedDynkinDiagram (Fin n) Kˣ) :
    Prop := 1 ≤ n ∧ ∃ (q : Kˣ) (S : Finset (Fin n)), q ≠ 1 ∧ D.IsIso (simpleChainGDD n q⁻¹ S)
theorem isClassicalType7_def {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : IsClassicalType7 D = (1 ≤ n ∧
      ∃ (q : Kˣ) (S : Finset (Fin n)), q ≠ 1 ∧ D.IsIso (simpleChainGDD n q⁻¹ S)) := by rfl
/-- Union of the seven explicit classical diagram families Types 1–7. -/
def IsClassicalType1To7 {K : Type*} [CommRing K] {n : ℕ}
    (D : GeneralizedDynkinDiagram (Fin n) Kˣ) : Prop :=
  IsClassicalType1 D ∨ IsClassicalType2 D ∨ IsClassicalType3 D ∨ IsClassicalType4 D ∨
    IsClassicalType5 D ∨ IsClassicalType6 D ∨ IsClassicalType7 D
@[simp] theorem isClassicalType1To7_iff {K : Type*} [CommRing K] {n : ℕ}
    {D : GeneralizedDynkinDiagram (Fin n) Kˣ} : IsClassicalType1To7 D ↔
      IsClassicalType1 D ∨ IsClassicalType2 D ∨ IsClassicalType3 D ∨ IsClassicalType4 D ∨
        IsClassicalType5 D ∨ IsClassicalType6 D ∨ IsClassicalType7 D := by rfl

end ClassicalAndTableC

/-! ### 3. Heckenberger's Table 1 (rank 2) and sporadic order triples `Ω` -/

section RankTwoTable

variable {K : Type*} [CommRing K]

/-- Multiplicative order triple `(ord(d₀), ord(e₀₁), ord(d₁)) ∈ ℕ∞ × ℕ∞ × ℕ∞` of a rank-2
generalized Dynkin diagram `D`. -/
noncomputable def gddOrderTriple {G : Type*} [CommGroup G]
    (D : GeneralizedDynkinDiagram (Fin 2) G) : ℕ∞ × ℕ∞ × ℕ∞ :=
  (mulOrderENat (D.vertexLabel 0), mulOrderENat (D.edgeLabel 0 1), mulOrderENat (D.vertexLabel 1))
@[simp] theorem gddOrderTriple_mkFin2 {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ : G) : gddOrderTriple
    (mkFin2 d₀ e₀₁ d₁) = (mulOrderENat d₀, mulOrderENat e₀₁, mulOrderENat d₁) := by
  simp [gddOrderTriple]
/-- Row 6 of Heckenberger's Table 1: `[ξ] —(q⁻¹)— [q]` with `ξ ∈ R_3` and `q ≠ 1, q^3 ≠ 1`. -/
def IsTableA1Row6 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ ξ q : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧ q ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧ D.IsIso (mkFin2 ξ q⁻¹ q)
theorem isTableA1Row6_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTableA1Row6 D = ∃ ξ q : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧ q ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
      D.IsIso (mkFin2 ξ q⁻¹ q) := by rfl
/-- Row 11 of Heckenberger's Table 1 (`G₂` type): `[q] —(q⁻³)— [q^3]` with `q^2 ≠ 1` and
`q^3 ≠ 1` (`ord(q) > 3`). -/
def IsTableA1Row11 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧ D.IsIso (mkFin2 q (q⁻¹ ^ 3) (q ^ 3))
theorem isTableA1Row11_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTableA1Row11 D = ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
      D.IsIso (mkFin2 q (q⁻¹ ^ 3) (q ^ 3)) := by rfl
/-- Row 8 of Heckenberger's Table 1 (`q ∈ R_{12}`, 5 chambers). -/
def IsTableA1Row8 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)) ∨
    D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1)) ∨
    D.IsIso (mkFin2 (-q ^ 3) q (-1)) ∨ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1)))
theorem isTableA1Row8_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : IsTableA1Row8 D = ∃ q : Kˣ,
    IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 2) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) (-q) (-1)) ∨
      D.IsIso (mkFin2 (-q ^ 3) q (-1)) ∨ D.IsIso (mkFin2 (-q ^ 3) (-q⁻¹) (-1))) := by rfl
/-- Row 9 of Heckenberger's Table 1 (`q ∈ R_{12}`, 3 chambers). -/
def IsTableA1Row9 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2)) ∨
    D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1)))
theorem isTableA1Row9_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : IsTableA1Row9 D = ∃ q : Kˣ,
    IsPrimitiveRoot (q : K) 12 ∧ (D.IsIso (mkFin2 (-q ^ 2) q (-q ^ 2)) ∨
      D.IsIso (mkFin2 (-q ^ 2) (q ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹) (-q ^ 3) (-1))) := by rfl
/-- Row 10 of Heckenberger's Table 1 (`q ∈ R_9`, 3 chambers). -/
def IsTableA1Row10 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 9 ∧ (D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)) ∨
    D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) q (-1)))
theorem isTableA1Row10_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : IsTableA1Row10 D = ∃ q : Kˣ,
    IsPrimitiveRoot (q : K) 9 ∧ (D.IsIso (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)) ∨
      D.IsIso (mkFin2 (q ^ 3) q⁻¹ (-1)) ∨ D.IsIso (mkFin2 (-q ^ 2) q (-1))) := by rfl
/-- Row 12 of Heckenberger's Table 1 (`q ∈ R_8`, 3 chambers). -/
def IsTableA1Row12 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 8 ∧ (D.IsIso (mkFin2 (q ^ 2) q q⁻¹) ∨
    D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1)) ∨ D.IsIso (mkFin2 q (-q) (-1)))
theorem isTableA1Row12_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : IsTableA1Row12 D = ∃ q : Kˣ,
    IsPrimitiveRoot (q : K) 8 ∧ (D.IsIso (mkFin2 (q ^ 2) q q⁻¹) ∨
      D.IsIso (mkFin2 (q ^ 2) (-q⁻¹) (-1)) ∨ D.IsIso (mkFin2 q (-q) (-1))) := by rfl
/-- Row 13 of Heckenberger's Table 1 (`q ∈ R_{24}`, 4 chambers). -/
def IsTableA1Row13 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 24 ∧ (D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)) ∨
    D.IsIso (mkFin2 (q ^ 6) q q⁻¹) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1)) ∨
    D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1)))
theorem isTableA1Row13_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTableA1Row13 D = ∃ q : Kˣ, IsPrimitiveRoot (q : K) 24 ∧
      (D.IsIso (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)) ∨ D.IsIso (mkFin2 (q ^ 6) q q⁻¹) ∨
        D.IsIso (mkFin2 (-q⁻¹ ^ 4) (q ^ 5) (-1)) ∨ D.IsIso (mkFin2 q (q⁻¹ ^ 5) (-1))) := by rfl
/-- Row 14 of Heckenberger's Table 1 (`q ∈ R_5`, 2 chambers). -/
def IsTableA1Row14 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 5 ∧
    (D.IsIso (mkFin2 q (q ^ 2) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1)))
theorem isTableA1Row14_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTableA1Row14 D = ∃ q : Kˣ, IsPrimitiveRoot (q : K) 5 ∧
      (D.IsIso (mkFin2 q (q ^ 2) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q⁻¹ ^ 2) (-1))) := by rfl
/-- Row 15 of Heckenberger's Table 1 (`q ∈ R_{20}`, 4 chambers). -/
def IsTableA1Row15 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 20 ∧
    (D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)))
theorem isTableA1Row15_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : IsTableA1Row15 D = ∃ q : Kˣ,
    IsPrimitiveRoot (q : K) 20 ∧ (D.IsIso (mkFin2 q (q⁻¹ ^ 3) (-1)) ∨
      D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (q ^ 3) (-1)) ∨
      D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1))) := by rfl
/-- Row 16 of Heckenberger's Table 1 (`q ∈ R_{15}`, 4 chambers). -/
def IsTableA1Row16 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 15 ∧
    (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4)) ∨
      D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1)))
theorem isTableA1Row16_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTableA1Row16 D = ∃ q : Kˣ, IsPrimitiveRoot (q : K) 15 ∧
      (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 4) (-q⁻¹ ^ 4)) ∨
        D.IsIso (mkFin2 (q ^ 5) (-q⁻¹ ^ 2) (-1)) ∨ D.IsIso (mkFin2 (q ^ 3) (-q ^ 2) (-1))) := by rfl
/-- Row 17 of Heckenberger's Table 1 (`q ∈ R_7`, 2 chambers). -/
def IsTableA1Row17 (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 7 ∧
    (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1)))
theorem isTableA1Row17_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsTableA1Row17 D = ∃ q : Kˣ, IsPrimitiveRoot (q : K) 7 ∧
      (D.IsIso (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)) ∨ D.IsIso (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-1))) := by rfl
/-- Union of the nine sporadic cyclotomic rank-2 rows (Rows 8, 9, 10, 12, 13, 14, 15, 16, 17). -/
def IsTableA1SporadicRow (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  IsTableA1Row8 D ∨ IsTableA1Row9 D ∨ IsTableA1Row10 D ∨ IsTableA1Row12 D ∨
    IsTableA1Row13 D ∨ IsTableA1Row14 D ∨ IsTableA1Row15 D ∨ IsTableA1Row16 D ∨ IsTableA1Row17 D
@[simp] theorem isTableA1SporadicRow_iff {D : GeneralizedDynkinDiagram (Fin 2) Kˣ} :
    IsTableA1SporadicRow D ↔ IsTableA1Row8 D ∨ IsTableA1Row9 D ∨ IsTableA1Row10 D ∨
      IsTableA1Row12 D ∨ IsTableA1Row13 D ∨ IsTableA1Row14 D ∨ IsTableA1Row15 D ∨
      IsTableA1Row16 D ∨ IsTableA1Row17 D := by rfl
/-- Complete list of connected rank-2 arithmetic generalized Dynkin diagrams in Heckenberger's
Table 1 (*Algebr. Represent. Theory* **11**, 2008; *Adv. Math.* **220**, 2009): classical rank-2
families (Types 1–4 and 7), Row 6, Row 11 (`G₂`), and the nine sporadic cyclotomic rows. -/
def IsHeckenbergerRankTwoGDD (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) : Prop :=
  let D' := mkFin2 (d₀ := D.vertexLabel 0) (e₀₁ := D.edgeLabel 0 1) (d₁ := D.vertexLabel 1)
  IsClassicalType1To7 D' ∨ IsTableA1Row6 D' ∨ IsTableA1Row11 D' ∨ IsTableA1SporadicRow D'
theorem isHeckenbergerRankTwoGDD_def (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsHeckenbergerRankTwoGDD D = (IsClassicalType1To7 D ∨ IsTableA1Row6 D ∨
      IsTableA1Row11 D ∨ IsTableA1SporadicRow D) := by
  rw [IsHeckenbergerRankTwoGDD, ← eq_mkFin2 D]
@[simp] theorem isHeckenbergerRankTwoGDD_iff {D : GeneralizedDynkinDiagram (Fin 2) Kˣ} :
    IsHeckenbergerRankTwoGDD D ↔ IsClassicalType1To7 D ∨ IsTableA1Row6 D ∨
      IsTableA1Row11 D ∨ IsTableA1SporadicRow D := by
  rw [isHeckenbergerRankTwoGDD_def]
/-- Symmetric closure of the order triples `(ord(d₀), ord(e₀₁), ord(d₁))` achieved by the sporadic
arithmetic rank-2 diagrams in Rows 8, 9, 10, 12, 13, 14, 15, 16, 17 of Heckenberger's Table 1. -/
def heckenbergerSporadicOrderTriples : Set (ℕ∞ × ℕ∞ × ℕ∞) :=
  { t | let sym (a b c : ℕ) : Prop :=
      t = ((a : ℕ∞), (b : ℕ∞), (c : ℕ∞)) ∨ t = ((c : ℕ∞), (b : ℕ∞), (a : ℕ∞))
    sym 3 4 3 ∨ sym 3 12 2 ∨ sym 4 12 2 ∨ sym 3 12 3 ∨ sym 3 4 2 ∨ sym 12 4 2 ∨ sym 18 9 3 ∨
      sym 3 9 2 ∨ sym 18 9 2 ∨ sym 4 8 8 ∨ sym 4 8 2 ∨ sym 8 8 2 ∨ sym 4 24 3 ∨ sym 4 24 24 ∨
      sym 3 24 2 ∨ sym 24 24 2 ∨ sym 5 5 2 ∨ sym 10 5 2 ∨ sym 20 20 2 ∨ sym 5 20 2 ∨ sym 30 10 3 ∨
      sym 5 30 30 ∨ sym 3 30 2 ∨ sym 5 30 2 ∨ sym 14 14 2 }
theorem mem_heckenbergerSporadicOrderTriples_iff {t : ℕ∞ × ℕ∞ × ℕ∞} :
    t ∈ heckenbergerSporadicOrderTriples ↔ let sym (a b c : ℕ) : Prop :=
      t = ((a : ℕ∞), (b : ℕ∞), (c : ℕ∞)) ∨ t = ((c : ℕ∞), (b : ℕ∞), (a : ℕ∞))
      sym 3 4 3 ∨ sym 3 12 2 ∨ sym 4 12 2 ∨ sym 3 12 3 ∨ sym 3 4 2 ∨ sym 12 4 2 ∨ sym 18 9 3 ∨
      sym 3 9 2 ∨ sym 18 9 2 ∨ sym 4 8 8 ∨ sym 4 8 2 ∨ sym 8 8 2 ∨ sym 4 24 3 ∨ sym 4 24 24 ∨
      sym 3 24 2 ∨ sym 24 24 2 ∨ sym 5 5 2 ∨ sym 10 5 2 ∨ sym 20 20 2 ∨ sym 5 20 2 ∨ sym 30 10 3 ∨
      sym 5 30 30 ∨ sym 3 30 2 ∨ sym 5 30 2 ∨ sym 14 14 2 := by rfl

end RankTwoTable

/-! ### 4. Heckenberger's Table 2 (rank 3) -/

section RankThreeTable

variable {K : Type*} [Field K]

/-- Row 7 of Table 2 (`G(3)`, `ord(q) > 3`, generated by `[-1] —(q⁻¹)— [q] —(q⁻³)— [q^3]`). -/
def IsTableA2Row7 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
    IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := q⁻¹) (d₁ := q) (e₁₂ := q⁻¹ ^ 3) (d₂ := q ^ 3)) D
theorem isTableA2Row7_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row7 D = ∃ q : Kˣ, (q : K) ^ 2 ≠ 1 ∧ (q : K) ^ 3 ≠ 1 ∧
      IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := q⁻¹) (d₁ := q) (e₁₂ := q⁻¹ ^ 3)
        (d₂ := q ^ 3)) D := by rfl
/-- Row 9 of Table 2 (`D(2, 1; α)`, `q ≠ 1`, `r ≠ 1`, `q r ≠ 1`). -/
def IsTableA2Row9 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ q r : Kˣ, q ≠ 1 ∧ r ≠ 1 ∧ q * r ≠ 1 ∧
    IsWeylEquiv (mkChain3 (d₀ := q) (e₀₁ := q⁻¹) (d₁ := -1) (e₁₂ := r⁻¹) (d₂ := r)) D
theorem isTableA2Row9_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row9 D = ∃ q r : Kˣ, q ≠ 1 ∧ r ≠ 1 ∧ q * r ≠ 1 ∧
      IsWeylEquiv (mkChain3 (d₀ := q) (e₀₁ := q⁻¹) (d₁ := -1) (e₁₂ := r⁻¹) (d₂ := r)) D := by rfl
/-- Row 13 of Table 2 (`q ∈ R_3 ∪ R_6`, generated by `[q] —(q⁻¹)— [q] —(q⁻²)— [-1]`). -/
def IsTableA2Row13 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ q : Kˣ, (IsPrimitiveRoot (q : K) 3 ∨ IsPrimitiveRoot (q : K) 6) ∧
    IsWeylEquiv (mkChain3 (d₀ := q) (e₀₁ := q⁻¹) (d₁ := q) (e₁₂ := q⁻¹ ^ 2) (d₂ := -1)) D
theorem isTableA2Row13_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row13 D = ∃ q : Kˣ, (IsPrimitiveRoot (q : K) 3 ∨ IsPrimitiveRoot (q : K) 6) ∧
      IsWeylEquiv (mkChain3 (d₀ := q) (e₀₁ := q⁻¹) (d₁ := q) (e₁₂ := q⁻¹ ^ 2) (d₂ := -1)) D := by
  rfl
/-- Row 15 of Table 2 (`q ∈ R_3`, generated by `[-1] —(q⁻²)— [q] —(q⁻¹)— [-1]`). -/
def IsTableA2Row15 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ q : Kˣ, IsPrimitiveRoot (q : K) 3 ∧
    IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := q⁻¹ ^ 2) (d₁ := q) (e₁₂ := q⁻¹) (d₂ := -1)) D
theorem isTableA2Row15_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row15 D = ∃ q : Kˣ, IsPrimitiveRoot (q : K) 3 ∧
      IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := q⁻¹ ^ 2) (d₁ := q) (e₁₂ := q⁻¹)
        (d₂ := -1)) D := by rfl
/-- Row 16 of Table 2 (`ξ ∈ R_3`, generated by `[-1] —(ξ⁻¹)— [ξ] —((-ξ)⁻¹)— [-ξ]`). -/
def IsTableA2Row16 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ ξ : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧
    IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := ξ⁻¹) (d₁ := ξ) (e₁₂ := (-ξ)⁻¹) (d₂ := -ξ)) D
theorem isTableA2Row16_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row16 D = ∃ ξ : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧
      IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := ξ⁻¹) (d₁ := ξ) (e₁₂ := (-ξ)⁻¹)
        (d₂ := -ξ)) D := by rfl
/-- Row 17 of Table 2 (`ξ ∈ R_3`, generated by `[-1] —(ξ⁻¹)— [ξ] —(-1)— [-1]`). -/
def IsTableA2Row17 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ ξ : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧
    IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := ξ⁻¹) (d₁ := ξ) (e₁₂ := -1) (d₂ := -1)) D
theorem isTableA2Row17_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row17 D = ∃ ξ : Kˣ, IsPrimitiveRoot (ξ : K) 3 ∧
      IsWeylEquiv (mkChain3 (d₀ := -1) (e₀₁ := ξ⁻¹) (d₁ := ξ) (e₁₂ := -1) (d₂ := -1)) D := by rfl
/-- Row 18 of Table 2 (`ζ ∈ R_9`, generated by `[ζ⁻³] —(ζ^4)— [ζ⁻⁴] —(ζ^8)— [ζ⁻⁸]`). -/
def IsTableA2Row18 (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  ∃ ζ : Kˣ, IsPrimitiveRoot (ζ : K) 9 ∧
    IsWeylEquiv (mkChain3 (d₀ := ζ⁻¹ ^ 3) (e₀₁ := ζ ^ 4) (d₁ := ζ⁻¹ ^ 4) (e₁₂ := ζ ^ 8)
      (d₂ := ζ⁻¹ ^ 8)) D
theorem isTableA2Row18_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsTableA2Row18 D = ∃ ζ : Kˣ, IsPrimitiveRoot (ζ : K) 9 ∧
      IsWeylEquiv (mkChain3 (d₀ := ζ⁻¹ ^ 3) (e₀₁ := ζ ^ 4) (d₁ := ζ⁻¹ ^ 4) (e₁₂ := ζ ^ 8)
        (d₂ := ζ⁻¹ ^ 8)) D := by rfl
private lemma fin3_gdd_ext {G : Type*} [CommGroup G] {D₁ D₂ : GeneralizedDynkinDiagram (Fin 3) G}
    (hv0 : D₁.vertexLabel 0 = D₂.vertexLabel 0) (hv1 : D₁.vertexLabel 1 = D₂.vertexLabel 1)
    (hv2 : D₁.vertexLabel 2 = D₂.vertexLabel 2) (he01 : D₁.edgeLabel 0 1 = D₂.edgeLabel 0 1)
    (he12 : D₁.edgeLabel 1 2 = D₂.edgeLabel 1 2) (he02 : D₁.edgeLabel 0 2 = D₂.edgeLabel 0 2) :
    D₁ = D₂ := by
  ext i j <;> [fin_cases i; (fin_cases i <;> fin_cases j)] <;>
    simp only [Fin.zero_eta, Fin.isValue, edgeLabel_self] <;>
    first | assumption | rwa [D₁.edgeLabel_symm, D₂.edgeLabel_symm]
private lemma fin3_omit {G : Type*} [CommGroup G] (D : GeneralizedDynkinDiagram (Fin 3) G)
    {d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G} (h2 : D.omitVertex 2 = mkFin2 d₀ e₀₁ d₁)
    (h0 : D.omitVertex 0 = mkFin2 d₁ e₁₂ d₂) (h1 : D.omitVertex 1 = mkFin2 d₀ e₀₂ d₂) :
    D.vertexLabel 0 = d₀ ∧ D.vertexLabel 1 = d₁ ∧ D.vertexLabel 2 = d₂ ∧
      D.edgeLabel 0 1 = e₀₁ ∧ D.edgeLabel 1 2 = e₁₂ ∧ D.edgeLabel 0 2 = e₀₂ := by
  have hv0 := omitVertex_vertexLabel D 2 0; have hv1 := omitVertex_vertexLabel D 2 1
  have hv2 := omitVertex_vertexLabel D 0 1; have he01 := omitVertex_edgeLabel D 2 0 1
  have he12 := omitVertex_edgeLabel D 0 0 1; have he02 := omitVertex_edgeLabel D 1 0 1
  simp only [h2, h0, h1, mkFin2_vertexLabel_zero, mkFin2_vertexLabel_one,
    mkFin2_edgeLabel_zero_one] at hv0 hv1 hv2 he01 he12 he02
  exact ⟨hv0.symm, hv1.symm, hv2.symm, he01.symm, he12.symm, he02.symm⟩

private lemma mkCycle3_labels {G : Type*} [CommGroup G] (d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G) :
    let D := mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂
    D.vertexLabel 0 = d₀ ∧ D.vertexLabel 1 = d₁ ∧ D.vertexLabel 2 = d₂ ∧
      D.edgeLabel 0 1 = e₀₁ ∧ D.edgeLabel 1 2 = e₁₂ ∧ D.edgeLabel 0 2 = e₀₂ :=
  fin3_omit _ (mkCycle3_omitVertex_two _ _ _ _ _ _) (mkCycle3_omitVertex_zero _ _ _ _ _ _)
    (mkCycle3_omitVertex_one _ _ _ _ _ _)

private lemma eq_mkCycle3 {G : Type*} [CommGroup G] (D : GeneralizedDynkinDiagram (Fin 3) G) :
    D = mkCycle3 (d₀ := D.vertexLabel 0) (d₁ := D.vertexLabel 1) (d₂ := D.vertexLabel 2)
      (e₀₁ := D.edgeLabel 0 1) (e₁₂ := D.edgeLabel 1 2) (e₀₂ := D.edgeLabel 0 2) :=
  let h := mkCycle3_labels (D.vertexLabel 0) (D.vertexLabel 1) (D.vertexLabel 2)
    (D.edgeLabel 0 1) (D.edgeLabel 1 2) (D.edgeLabel 0 2)
  fin3_gdd_ext h.1.symm h.2.1.symm h.2.2.1.symm h.2.2.2.1.symm h.2.2.2.2.1.symm h.2.2.2.2.2.symm

/-- Complete list of connected rank-3 arithmetic generalized Dynkin diagrams in Heckenberger's
Table 2 (*Adv. Math.* **220**, 2009, Table 2): Types 1–7 and Rows 7, 9, 13, 15, 16, 17, 18. -/
def IsHeckenbergerRankThreeGDD (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) : Prop :=
  let D' := mkCycle3 (d₀ := D.vertexLabel 0) (d₁ := D.vertexLabel 1) (d₂ := D.vertexLabel 2)
    (e₀₁ := D.edgeLabel 0 1) (e₁₂ := D.edgeLabel 1 2) (e₀₂ := D.edgeLabel 0 2)
  IsClassicalType1To7 D' ∨ IsTableA2Row7 D' ∨ IsTableA2Row9 D' ∨ IsTableA2Row13 D' ∨
    IsTableA2Row15 D' ∨ IsTableA2Row16 D' ∨ IsTableA2Row17 D' ∨ IsTableA2Row18 D'
theorem isHeckenbergerRankThreeGDD_def (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    IsHeckenbergerRankThreeGDD D = (IsClassicalType1To7 D ∨ IsTableA2Row7 D ∨ IsTableA2Row9 D ∨
      IsTableA2Row13 D ∨ IsTableA2Row15 D ∨ IsTableA2Row16 D ∨ IsTableA2Row17 D ∨
      IsTableA2Row18 D) := by rw [IsHeckenbergerRankThreeGDD, ← eq_mkCycle3 D]

@[simp] theorem isHeckenbergerRankThreeGDD_iff {D : GeneralizedDynkinDiagram (Fin 3) Kˣ} :
    IsHeckenbergerRankThreeGDD D ↔ IsClassicalType1To7 D ∨ IsTableA2Row7 D ∨ IsTableA2Row9 D ∨
      IsTableA2Row13 D ∨ IsTableA2Row15 D ∨ IsTableA2Row16 D ∨ IsTableA2Row17 D ∨
      IsTableA2Row18 D := by rw [isHeckenbergerRankThreeGDD_def]

end RankThreeTable

end GeneralizedDynkinDiagram

/-! ### 5. Published external pillars (`megatheorem`) and `@[megatheorem_corollary]` consequences -/

section Pillars

/-- **Heckenberger–Angiono PBW finiteness theorem** (I. Heckenberger, *Invent. Math.* **164**,
2006, Theorem 2; *Adv. Math.* **220**, 2009; I. Angiono, *J. Reine Angew. Math.* **683**, 2013,
Theorem 4.13): in char `0`, an arithmetic braiding `q` with finite-order reflected diagonals has
finite-dimensional `NicholsAlgebra (valMatrix q)`. -/
@[megatheorem_corollary]
theorem heckenberger_finite_nicholsAlgebra_of_isArithmetic
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ)
    (hq : IsArithmeticBraiding q)
    (hord : ∀ (w : List I) (i : I), IsOfFinOrder (reflMatrixWord q w i i)) :
    Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  PaperLib.NicholsAlgebra.finite_nicholsAlgebra_of_isArithmetic_pbw q hq hord

/-- **Wu–Zhang–Zhang braided Lie finiteness theorem** (W. Wu, S. Zhang, Y.-Z. Zhang,
*Int. J. Math.* **26**, 2015, 1550082, Theorem 4.3): in char `0`, if `q i i ≠ 1` for all `i` and
`nicholsBraidedLieAlgebra (valMatrix q)` is finite-dimensional, so is `NicholsAlgebra`. -/
@[megatheorem_corollary]
theorem wu_zhang_zhang_finite_nicholsAlgebra_of_finite_nicholsBraidedLie
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ)
    (hdiag : ∀ i : I, q i i ≠ 1)
    (hfin : Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q))) :
    Module.Finite K (NicholsAlgebra (valMatrix q)) :=
  PaperLib.NicholsAlgebra.finite_nicholsAlgebra_of_finite_nicholsBraidedLie_pbw q hdiag hfin

/-- Necessary and sufficient criterion for finite-dimensionality of `NicholsAlgebra (valMatrix q)`
in characteristic zero. -/
@[megatheorem_corollary]
theorem finite_nicholsAlgebra_iff_isArithmeticBraiding
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ) :
    Module.Finite K (NicholsAlgebra (valMatrix q)) ↔
      IsArithmeticBraiding q ∧ ∀ (w : List I) (i : I), IsOfFinOrder (reflMatrixWord q w i i) :=
  ⟨fun h ↦ ⟨isArithmeticBraiding_of_finite_nicholsAlgebra q h,
      fun w i ↦ isOfFinOrder_reflMatrixWord_of_finite q h w i⟩,
    fun ⟨hq, hord⟩ ↦ heckenberger_finite_nicholsAlgebra_of_isArithmetic q hq hord⟩

/-- When every entry `q i j` has finite multiplicative order, `NicholsAlgebra (valMatrix q)` is
finite-dimensional over `K` iff `q` is arithmetic. -/
@[megatheorem_corollary]
theorem finite_nicholsAlgebra_iff_isArithmeticBraiding_of_isOfFinOrder
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ)
    (hord : ∀ i j : I, IsOfFinOrder (q i j)) :
    Module.Finite K (NicholsAlgebra (valMatrix q)) ↔ IsArithmeticBraiding q :=
  (finite_nicholsAlgebra_iff_isArithmeticBraiding q).trans
    ⟨And.left, fun hq ↦ ⟨hq, fun w i ↦ isOfFinOrder_reflMatrixWord hord w i i⟩⟩

/-- When `q i i ≠ 1` for all `i : I` and every entry of `q` has finite multiplicative order,
`nicholsBraidedLieAlgebra (valMatrix q)` is finite-dimensional iff `q` is arithmetic. -/
@[megatheorem_corollary]
theorem finite_nicholsBraidedLieAlgebra_iff_isArithmeticBraiding_of_diag_ne_one
    {I K : Type*} [Field K] [CharZero K] [Finite I] (q : Matrix I I Kˣ)
    (hdiag : ∀ i : I, q i i ≠ 1) (hord : ∀ i j : I, IsOfFinOrder (q i j)) :
    Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ↔ IsArithmeticBraiding q :=
  ⟨fun h ↦ (finite_nicholsAlgebra_iff_isArithmeticBraiding_of_isOfFinOrder q hord).mp
      (wu_zhang_zhang_finite_nicholsAlgebra_of_finite_nicholsBraidedLie q hdiag h),
    fun hq ↦ finite_nicholsBraidedLieAlgebra_of_finite (valMatrix q)
      ((finite_nicholsAlgebra_iff_isArithmeticBraiding_of_isOfFinOrder q hord).mpr hq)⟩

/-- For a connected braiding of rank `≥ 2` (`Nontrivial I`) with finite-order entries,
`nicholsBraidedLieAlgebra (valMatrix q)` is finite-dimensional iff `q` is arithmetic. -/
@[megatheorem_corollary]
theorem finite_nicholsBraidedLieAlgebra_iff_isArithmeticBraiding_of_connected
    {I K : Type*} [Field K] [CharZero K] [Finite I] [Nontrivial I] (q : Matrix I I Kˣ)
    (hconn : (diagramGraph q).Connected)
    (hord : ∀ i j : I, IsOfFinOrder (q i j)) :
    Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) ↔ IsArithmeticBraiding q :=
  ⟨fun h ↦ (finite_nicholsBraidedLieAlgebra_iff_isArithmeticBraiding_of_diag_ne_one q
      (diag_ne_one_of_connected_of_finite_nicholsBraidedLieAlgebra q hconn h) hord).mp h,
    fun hq ↦ finite_nicholsBraidedLieAlgebra_of_finite (valMatrix q)
      ((finite_nicholsAlgebra_iff_isArithmeticBraiding_of_isOfFinOrder q hord).mpr hq)⟩

namespace GeneralizedDynkinDiagram

/-- **Heckenberger's Table C arithmeticity theorem** (I. Heckenberger, *Adv. Math.* **220**, 2009,
Table C): in char `0`, every classical generalized Dynkin diagram is arithmetic. -/
theorem heckenberger_classical_isArithmetic
    {K : Type*} [Field K] [CharZero K] {n : ℕ} {D : GeneralizedDynkinDiagram (Fin n) Kˣ}
    (hcl : IsHeckenbergerClassical D) : D.IsArithmetic := by
  rcases hcl.2 with ⟨m, E, f, ⟨hm, hc⟩, hi⟩
  refine hi.isArithmetic_iff.mpr (IsArithmetic.induce ?_ f)
  rcases hc with ⟨q, S, hq, h⟩ | ⟨q, hq, h⟩ | ⟨q, S, hq, ⟨_, h⟩ | h⟩ | ⟨q, S, hq, h⟩ |
    ⟨q, S, hq, h⟩ | ⟨q, S, hq, h⟩ | ⟨q, S, hq, h⟩ <;>
  [exact h.isArithmetic_iff.mpr (isArithmetic_simpleChainGDD (inv_ne_one.mpr hq) S);
   refine h.isArithmetic_iff.mpr (isArithmetic_typeB_bosonic (by omega) hq _ ?_ ?_ ?_ ?_ ?_);
   refine h.isArithmetic_iff.mpr (isArithmetic_typeB_super_even (by omega) hq S _ ?_ ?_ ?_ ?_ ?_);
   refine h.isArithmetic_iff.mpr (isArithmetic_typeB_super_odd (by omega) hq S _ ?_ ?_ ?_ ?_ ?_);
   refine h.isArithmetic_iff.mpr (isArithmetic_typeB_prim3 (by omega) hq S _ ?_ ?_ ?_ ?_ ?_);
   refine h.isArithmetic_iff.mpr (isArithmetic_typeC_super (by omega) hq S _ ?_ ?_ ?_ ?_ ?_);
   refine h.isArithmetic_iff.mpr
     (isArithmetic_typeD_fork_even (by omega) hq S _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_);
   refine h.isArithmetic_iff.mpr
     (isArithmetic_typeD_fork_odd (by omega) hq S _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)]
  all_goals solve
    | (intro _ k; simp [k]) | (intro _ _ a b; simp [a, b]) | simp
    | exact chainAttachRight_edgeLabel_attach (by omega) _ _ _ _
    | exact chainAttachFork_vertexLabel_first (by omega) _ _ _ _ _ _ _
    | exact chainAttachFork_vertexLabel_second (by omega) _ _ _ _ _ _ _
    | exact chainAttachFork_edgeLabel_first (by omega) _ _ _ _ _ _ _
    | exact chainAttachFork_edgeLabel_leaves (by omega) _ _ _ _ _ _ _
    | (intro i hi; simp [chainAttachRight, show i.val < m - 1 by omega, show i.val ≠ m -
        2 by omega])
    | (intro i j a b; by_cases h : i = j <;> [subst h; simp [chainAttachFork, h, a, b]]; simp)
    | simp [chainAttachFork, Fin.ext_iff, show m - 3 ≠ m - 1 by omega,
        show m - 3 < m - 2 by omega, show ¬ m - 1 < m - 2 by omega, show m - 1 ≠ m - 2 by omega]
    | (intro i hi; simp [chainAttachFork, Fin.ext_iff, show i.val ≠ m - 2 by omega,
        show i.val < m - 2 by omega, show i.val ≠ m - 3 by omega])
    | (intro i hi; simp [chainAttachFork, Fin.ext_iff, show i.val ≠ m - 1 by omega,
        show i.val < m - 2 by omega, show ¬ m - 1 < m - 2 by omega, show i.val ≠ m - 3 by omega])

private lemma chainAttachRight_two {K : Type*} [CommRing K] (q : Kˣ)
    (S : Finset (Fin 1)) (eR dR : Kˣ) :
    chainAttachRight 2 q S eR dR = mkFin2 (if (0 : Fin 1) ∈ S then -1 else q) eR dR := by
  ext i j <;> [fin_cases i; (fin_cases i <;> fin_cases j)] <;>
    simp [chainAttachRight, simpleChainGDD_vertexLabel_of_not_lt]

private lemma isHeckenbergerRankTwoGDD_iff_isTable1RankTwoGDD {K : Type*} [Field K]
    (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    IsHeckenbergerRankTwoGDD D ↔ PaperLib.NicholsAlgebra.IsTable1RankTwoGDD D := by
  rw [isHeckenbergerRankTwoGDD_def, isClassicalType1To7_iff, isTableA1SporadicRow_iff,
    PaperLib.NicholsAlgebra.isTable1RankTwoGDD_def]
  have hswap : ∀ (a b c : Kˣ), (mkFin2 a b c).IsIso (mkFin2 c b a) := fun a b c ↦
    isIso_iff.mpr ⟨Equiv.swap (0 : Fin 2) 1, fun i ↦ by fin_cases i <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  have hcar : ∀ (q : Kˣ) (S : Finset (Fin 1)) (eR dR : Kˣ),
      D.IsIso (chainAttachRight 2 q S eR dR) →
      D.IsIso (mkFin2 (-1) eR dR) ∨ D.IsIso (mkFin2 q eR dR) := fun q S eR dR h ↦ by
    rw [chainAttachRight_two] at h
    by_cases h0 : (0 : Fin 1) ∈ S <;> [exact Or.inl (by simpa [h0] using h);
      exact Or.inr (by simpa [h0] using h)]
  constructor
  · rintro ((⟨_, q, S, hq, h⟩ | ⟨_, q, S, hq, h⟩ | ⟨_, q, S, hq, h⟩ | ⟨_, q, S, hq, h⟩ |
        ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, h7⟩) | h6 | h11 | hsp)
    · rcases hcar _ _ _ _ h with h | h
      · exact Or.inl ⟨q ^ 2, fun h1 ↦ hq (by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1),
          Or.inr (Or.inl (by simpa [inv_pow] using h))⟩
      · exact Or.inr (Or.inl ⟨q, hq, Or.inl (h.trans (hswap _ _ _))⟩)
    · exact (hcar _ _ _ _ h).elim (fun h ↦ Or.inr (Or.inl ⟨q, hq, Or.inr (Or.inr (Or.inl h))⟩))
        (fun h ↦ Or.inr (Or.inl ⟨q, hq, Or.inl h⟩))
    · exact (hcar _ _ _ _ h).elim (fun h ↦ Or.inr (Or.inl ⟨q, hq, Or.inr (Or.inr (Or.inr h))⟩))
        (fun h ↦ Or.inr (Or.inl ⟨q, hq, Or.inr (Or.inl h)⟩))
    · exact (hcar _ _ _ _ h).elim (fun h ↦ Or.inr (Or.inr (Or.inl ⟨q, hq, Or.inr h⟩)))
        (fun h ↦ Or.inr (Or.inr (Or.inl ⟨q, hq, Or.inl h⟩)))
    · omega
    · omega
    · exact Or.inl ((PaperLib.NicholsAlgebra.exists_simpleChainGDD_two_iff D).mp h7)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsp))))
  · have hE : ∀ {q eR dR : Kˣ}, D.IsIso (mkFin2 q eR dR) →
        D.IsIso (chainAttachRight 2 q ∅ eR dR) := fun h ↦ by
      rw [chainAttachRight_two]; simpa using h
    have hZ : ∀ {q eR dR : Kˣ}, D.IsIso (mkFin2 (-1) eR dR) →
        D.IsIso (chainAttachRight 2 q {0} eR dR) := fun h ↦ by
      rw [chainAttachRight_two]; simpa using h
    rintro (h7 | ⟨q, hq, h | h | h | h⟩ | ⟨q, hq, h | h⟩ | h6 | h11 | hsp)
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by decide, (PaperLib.NicholsAlgebra.exists_simpleChainGDD_two_iff D).mpr h7⟩))))))
    · exact Or.inl (Or.inr (Or.inl ⟨by decide, q, ∅, hq, hE h⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by decide, q, ∅, hq, hE h⟩)))
    · exact Or.inl (Or.inr (Or.inl ⟨by decide, q, {0}, hq, hZ h⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by decide, q, {0}, hq, hZ h⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, q, ∅, hq, hE h⟩))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, q, {0}, hq, hZ h⟩))))
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (Or.inl h11))
    · exact Or.inr (Or.inr (Or.inr hsp))

/-- **Heckenberger's rank-2 classification theorem** (I. Heckenberger, *Algebr. Represent. Theory*
**11**, 2008, Theorem 4 and Table 1; *Adv. Math.* **220**, 2009, Table 1): in characteristic zero,
a connected rank-2 diagram `D` on `Fin 2` is arithmetic iff `D` satisfies
`IsHeckenbergerRankTwoGDD`. -/
theorem heckenberger_rankTwo_isArithmetic_iff
    {K : Type*} [Field K] [CharZero K] (D : GeneralizedDynkinDiagram (Fin 2) Kˣ)
    (hconn : D.IsConnected) :
    D.IsArithmetic ↔ IsHeckenbergerRankTwoGDD D :=
  (PaperLib.NicholsAlgebra.isArithmetic_fin2_iff_isTable1RankTwoGDD D hconn).trans
    (isHeckenbergerRankTwoGDD_iff_isTable1RankTwoGDD D).symm

/-- **Heckenberger's rank-3 classification theorem** (I. Heckenberger, *Adv. Math.* **220**, 2009,
Theorem 4.9 and Table 2): in characteristic zero, a connected rank-3 diagram `D` on `Fin 3` is
arithmetic iff `D` satisfies `IsHeckenbergerRankThreeGDD`. -/
megatheorem heckenberger_rankThree_isArithmetic_iff
    {K : Type*} [Field K] [CharZero K] (D : GeneralizedDynkinDiagram (Fin 3) Kˣ)
    (hconn : D.IsConnected) :
    D.IsArithmetic ↔ IsHeckenbergerRankThreeGDD D

/-- Every quasi-affine generalized Dynkin diagram has infinite-dimensional Nichols algebra. -/
theorem IsQuasiAffine.not_finite_nicholsAlgebra
    {I K : Type*} [Field K] [CharZero K] {D : GeneralizedDynkinDiagram I Kˣ}
    (hqa : D.IsQuasiAffine) {q : Matrix I I Kˣ} (hq : ofBraiding q = D) :
    ¬ Module.Finite K (NicholsAlgebra (valMatrix q)) := fun hfin ↦
  (isQuasiAffine_iff.mp hqa).2.2.1 (hq ▸ isArithmetic_ofBraiding_of_finite_nicholsAlgebra q hfin)

/-- Every quasi-affine diagram on finite `I` has infinite-dimensional Nichols braided Lie
algebra. -/
@[megatheorem_corollary]
theorem IsQuasiAffine.not_finite_nicholsBraidedLieAlgebra
    {I K : Type*} [Field K] [CharZero K] [Finite I] {D : GeneralizedDynkinDiagram I Kˣ}
    (hqa : D.IsQuasiAffine) {q : Matrix I I Kˣ} (hq : ofBraiding q = D) :
    ¬ Module.Finite K (nicholsBraidedLieAlgebra (valMatrix q)) := fun hfin ↦
  IsQuasiAffine.not_finite_nicholsAlgebra hqa hq <|
    wu_zhang_zhang_finite_nicholsAlgebra_of_finite_nicholsBraidedLie q
      (fun i ↦ by have hv := hqa.vertexLabel_ne_one i; rwa [← hq, ofBraiding_vertexLabel] at hv)
      hfin

/-- Every proper finite-order sub-braiding of a quasi-affine diagram has finite-dimensional
Nichols algebra. -/
@[megatheorem_corollary]
theorem IsQuasiAffine.finite_nicholsAlgebra_submatrix
    {I J K : Type*} [Field K] [CharZero K] [Finite J] {D : GeneralizedDynkinDiagram I Kˣ}
    (hqa : D.IsQuasiAffine) {q : Matrix I I Kˣ} (hq : ofBraiding q = D)
    (hord : ∀ i₁ i₂ : I, IsOfFinOrder (q i₁ i₂)) (f : J ↪ I)
    (hnsurj : ¬ Function.Surjective f) :
    Module.Finite K (NicholsAlgebra (valMatrix (q.submatrix f f))) :=
  (finite_nicholsAlgebra_iff_isArithmeticBraiding_of_isOfFinOrder (q.submatrix f f)
    (fun j₁ j₂ ↦ hord (f j₁) (f j₂))).mpr <| (isArithmetic_ofBraiding_iff _).mp <| by
      rw [ofBraiding_submatrix, hq]; exact hqa.isArithmetic_induce_of_not_surjective hnsurj

/-- Every proper finite-order sub-braiding of a quasi-affine diagram has finite-dimensional
Nichols braided Lie algebra. -/
@[megatheorem_corollary]
theorem IsQuasiAffine.finite_nicholsBraidedLieAlgebra_submatrix
    {I J K : Type*} [Field K] [CharZero K] [Finite J] {D : GeneralizedDynkinDiagram I Kˣ}
    (hqa : D.IsQuasiAffine) {q : Matrix I I Kˣ} (hq : ofBraiding q = D)
    (hord : ∀ i₁ i₂ : I, IsOfFinOrder (q i₁ i₂)) (f : J ↪ I)
    (hnsurj : ¬ Function.Surjective f) :
    Module.Finite K (nicholsBraidedLieAlgebra (valMatrix (q.submatrix f f))) :=
  finite_nicholsBraidedLieAlgebra_of_finite (valMatrix (q.submatrix f f))
    (IsQuasiAffine.finite_nicholsAlgebra_submatrix hqa hq hord f hnsurj)

/-- Explicit Table 1 characterization of rank-2 quasi-affine generalized Dynkin diagrams in
characteristic zero. -/
theorem isQuasiAffine_fin2_iff_not_isHeckenbergerRankTwoGDD
    {K : Type*} [Field K] [CharZero K] (D : GeneralizedDynkinDiagram (Fin 2) Kˣ) :
    D.IsQuasiAffine ↔ D.IsConnected ∧ ¬ IsHeckenbergerRankTwoGDD D ∧
        D.vertexLabel 0 ≠ 1 ∧ D.vertexLabel 1 ≠ 1 :=
  (isQuasiAffine_fin2_iff D).trans
    ⟨fun ⟨hc, hna, hv⟩ ↦ ⟨hc, fun t ↦ hna ((heckenberger_rankTwo_isArithmetic_iff D hc).mpr t),
        hv 0, hv 1⟩,
      fun ⟨hc, hnt, h0, h1⟩ ↦ ⟨hc, fun a ↦ hnt ((heckenberger_rankTwo_isArithmetic_iff D hc).mp a),
        fun i ↦ by fin_cases i <;> assumption⟩⟩

/-- Explicit Table 2 characterization of rank-3 quasi-affine generalized Dynkin diagrams in
characteristic zero. -/
@[megatheorem_corollary]
theorem isQuasiAffine_fin3_iff_not_isHeckenbergerRankThreeGDD
    {K : Type*} [Field K] [CharZero K] (D : GeneralizedDynkinDiagram (Fin 3) Kˣ) :
    D.IsQuasiAffine ↔ D.IsConnected ∧ ¬ IsHeckenbergerRankThreeGDD D ∧
        ∀ k : Fin 3, (D.omitVertex k).IsArithmetic :=
  (isQuasiAffine_fin_succ_iff (by decide : 1 ≤ 2) D).trans
    ⟨fun ⟨hc, hna, ho⟩ ↦
        ⟨hc, fun t ↦ hna ((heckenberger_rankThree_isArithmetic_iff D hc).mpr t), ho⟩,
      fun ⟨hc, hnt, ho⟩ ↦
        ⟨hc, fun a ↦ hnt ((heckenberger_rankThree_isArithmetic_iff D hc).mp a), ho⟩⟩

/-! ### 6. Unmarked base-case, Table 1/2 disjunct, and sharpness witnesses under standard axioms -/

section Witnesses

private lemma inv_pow_ne_one_of_sq {K : Type*} [CommRing K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    q⁻¹ ^ 2 ≠ 1 := inv_pow q 2 ▸ inv_ne_one.mpr fun h ↦ hq2 (by simpa using congrArg Units.val h)
private lemma val_sq_ne_one {K : Type*} [CommRing K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) : q ≠ 1 :=
  fun h ↦ hq2 (by rw [h, Units.val_one, one_pow])
private lemma pow_val_ne_one {K : Type*} [CommRing K] {q : Kˣ} {n : ℕ} (h : (q : K) ^ n ≠ 1) :
    q ^ n ≠ 1 := fun h1 ↦ h (by simpa using congrArg Units.val h1)
private lemma prim_pow_ne_one {K : Type*} [CommRing K] {q : Kˣ} {M k : ℕ}
    (hq : IsPrimitiveRoot (q : K) M) (hk : 0 < k) (hkM : k < M) : q ^ k ≠ 1 :=
  fun h ↦ hq.pow_ne_one_of_pos_of_lt hk.ne' hkM (by simpa using congrArg Units.val h)
private lemma prim_inv_pow_ne_one {K : Type*} [CommRing K] {q : Kˣ} {M k : ℕ}
    (hq : IsPrimitiveRoot (q : K) M) (hk : 0 < k) (hkM : k < M) : q⁻¹ ^ k ≠ 1 :=
  inv_pow q k ▸ inv_ne_one.mpr (prim_pow_ne_one hq hk hkM)
private lemma neg_prim_pow_ne_one {K : Type*} [CommRing K] {q : Kˣ} {M k : ℕ}
    (hq : IsPrimitiveRoot (q : K) M) (hndvd : ¬ M ∣ 2 * k) : -(q ^ k) ≠ 1 := fun h ↦
  hndvd <| hq.dvd_of_pow_eq_one (2 * k) (by
    have hv : -((q : K) ^ k) = 1 := by simpa using congrArg Units.val h
    rw [mul_comm, pow_mul, ← neg_sq, hv, one_pow])
private lemma neg_inv_prim_pow_ne_one {K : Type*} [CommRing K] {q : Kˣ} {M k : ℕ}
    (hq : IsPrimitiveRoot (q : K) M) (hndvd : ¬ M ∣ 2 * k) : -(q⁻¹ ^ k) ≠ 1 := by
  rw [inv_pow, ← inv_neg]
  exact inv_ne_one.mpr (neg_prim_pow_ne_one hq hndvd)
private lemma mkChain3_labels {G : Type*} [CommGroup G] (d₀ e₀₁ d₁ e₁₂ d₂ : G) :
    let D := mkChain3 d₀ e₀₁ d₁ e₁₂ d₂
    D.vertexLabel 0 = d₀ ∧ D.vertexLabel 1 = d₁ ∧ D.vertexLabel 2 = d₂ ∧
      D.edgeLabel 0 1 = e₀₁ ∧ D.edgeLabel 1 2 = e₁₂ ∧ D.edgeLabel 0 2 = 1 :=
  fin3_omit _ (mkChain3_omitVertex_two _ _ _ _ _) (mkChain3_omitVertex_zero _ _ _ _ _)
    (mkChain3_omitVertex_one _ _ _ _ _)
private lemma chainAttachRight_two_empty {K : Type*} [CommRing K] (d₀ eR dR : Kˣ) :
    chainAttachRight 2 d₀ ∅ eR dR = mkFin2 d₀ eR dR := by
  ext i j <;> [fin_cases i; (fin_cases i <;> fin_cases j)] <;> simp [chainAttachRight]
private lemma chainAttachRight_three_empty {K : Type*} [CommRing K] (d eR dR : Kˣ) :
    chainAttachRight 3 d ∅ eR dR = mkChain3 d d⁻¹ d eR dR := by
  have hl := mkChain3_labels d d⁻¹ d eR dR; refine fin3_gdd_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [chainAttachRight, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2]
private lemma chainAttachFork_three_empty {K : Type*} [CommRing K] (d eF₁ eF₂ dF₁ dF₂ eL : Kˣ) :
    chainAttachFork 3 d ∅ eF₁ eF₂ dF₁ dF₂ eL = mkCycle3 d dF₁ dF₂ eF₁ eL eF₂ := by
  have hl := mkCycle3_labels d dF₁ dF₂ eF₁ eL eF₂; refine fin3_gdd_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [chainAttachFork, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2]
private lemma simpleChainGDD_three_empty {K : Type*} [CommRing K] (q : Kˣ) :
    simpleChainGDD 3 q⁻¹ ∅ = mkChain3 q⁻¹ q q⁻¹ q q⁻¹ := by
  have hl := mkChain3_labels q⁻¹ q q⁻¹ q q⁻¹; refine fin3_gdd_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2]
private lemma isConnected_fin3 {G : Type*} [CommGroup G] (D : GeneralizedDynkinDiagram (Fin 3) G)
    (h01 : D.edgeLabel 0 1 ≠ 1) (h2 : D.edgeLabel 0 2 ≠ 1 ∨ D.edgeLabel 1 2 ≠ 1) :
    D.IsConnected := by
  have a01 := (graph_adj D 0 1).mpr h01; rw [isConnected_iff]; refine ⟨fun i j ↦ ?_⟩
  rcases h2 with h02 | h12 <;>
    [have a := (graph_adj D 0 2).mpr h02; have a := (graph_adj D 1 2).mpr h12]
  all_goals (fin_cases i <;> fin_cases j <;> dsimp)
  all_goals
    first
      | exact .refl _ | exact a01.reachable | exact a.reachable | exact a01.symm.reachable
      | exact a.symm.reachable | exact a01.symm.reachable.trans a.reachable
      | exact a.symm.reachable.trans a01.symm.reachable | exact a01.reachable.trans a.reachable
      | exact a.symm.reachable.trans a01.reachable
private lemma isConnected_mkChain3_of_ne_one {G : Type*} [CommGroup G] {d₀ e₀₁ d₁ e₁₂ d₂ : G}
    (h01 : e₀₁ ≠ 1) (h12 : e₁₂ ≠ 1) : (mkChain3 d₀ e₀₁ d₁ e₁₂ d₂).IsConnected :=
  let hl := mkChain3_labels d₀ e₀₁ d₁ e₁₂ d₂
  isConnected_fin3 _ (hl.2.2.2.1.symm ▸ h01) (Or.inr (hl.2.2.2.2.1.symm ▸ h12))
private lemma isConnected_mkCycle3_of_ne_one {G : Type*} [CommGroup G] {d₀ d₁ d₂ e₀₁ e₁₂ e₀₂ : G}
    (h01 : e₀₁ ≠ 1) (h02 : e₀₂ ≠ 1) : (mkCycle3 d₀ d₁ d₂ e₀₁ e₁₂ e₀₂).IsConnected :=
  let hl := mkCycle3_labels d₀ d₁ d₂ e₀₁ e₁₂ e₀₂
  isConnected_fin3 _ (hl.2.2.2.1.symm ▸ h01) (Or.inl (hl.2.2.2.2.2.symm ▸ h02))
private lemma mkFin2_sp {K : Type*} [Field K] {d₀ e d₁ : Kˣ} {R : Prop} (he : e ≠ 1) (hr : R)
    (hs : R → IsTableA1SporadicRow (mkFin2 d₀ e d₁)) (ha : (mkFin2 d₀ e d₁).IsArithmetic) :
    (mkFin2 d₀ e d₁).IsConnected ∧ R ∧ IsTableA1SporadicRow (mkFin2 d₀ e d₁) ∧
      IsHeckenbergerRankTwoGDD (mkFin2 d₀ e d₁) ∧ (mkFin2 d₀ e d₁).IsArithmetic :=
  ⟨(isConnected_mkFin2_iff _ _ _).mpr he, hr, hs hr,
    isHeckenbergerRankTwoGDD_iff.mpr (Or.inr (Or.inr (Or.inr (hs hr)))), ha⟩
private lemma mk_cl_pair {K : Type*} [Field K] {n : ℕ}
    {D D' : GeneralizedDynkinDiagram (Fin n) Kˣ} {C : Prop} (hc_eq : D = D') (hC : C)
    (h17 : C → IsClassicalType1To7 D) (hconn : D'.IsConnected) (ha : D'.IsArithmetic) :
    D.IsConnected ∧ C ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  have h17' := h17 hC; hc_eq ▸ ⟨hconn, hC, hc_eq ▸ h17', ha⟩
/-- Unconditional rank-2 Classical Type 7 (`A₂`) witness under standard Lean axioms. -/
theorem rankTwo_classicalType7_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    (drinfeldJimboA2GDD q).IsConnected ∧ IsClassicalType7 (drinfeldJimboA2GDD q) ∧
      IsClassicalType1To7 (drinfeldJimboA2GDD q) ∧ (drinfeldJimboA2GDD q).IsArithmetic := by
  have hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr hq
  have h7 : IsClassicalType7 (drinfeldJimboA2GDD q) := ⟨by decide, q⁻¹, ∅, hqi, by
    rw [drinfeldJimboA2GDD_def, isIso_iff]; refine ⟨⟨Equiv.refl _,
      fun i ↦ by fin_cases i <;> simp,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [(simpleChainGDD 2 q ∅).edgeLabel_symm]⟩⟩⟩
  exact ⟨by rw [drinfeldJimboA2GDD_def, isConnected_mkFin2_iff]; exact hqi, h7,
    by rw [isClassicalType1To7_iff]; tauto, isArithmetic_drinfeldJimboA2GDD.mpr hq⟩
/-- Unconditional base-case witness under standard Lean axioms: for every `q ≠ 1`, the
Drinfeld–Jimbo `A₂` diagram `[q] —(q⁻¹)— [q]` is connected, arithmetic, and in Table 1. -/
theorem drinfeldJimboA2_arithmetic_and_rankTwo_table {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    (drinfeldJimboA2GDD q).IsConnected ∧ (drinfeldJimboA2GDD q).IsArithmetic ∧
      IsHeckenbergerRankTwoGDD (drinfeldJimboA2GDD q) :=
  let h := rankTwo_classicalType7_arithmetic hq
  ⟨h.1, h.2.2.2, isHeckenbergerRankTwoGDD_iff.mpr (Or.inl h.2.2.1)⟩
/-- Unconditional witness for rank-2 Classical Type 1 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankTwo_classicalType1_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachRight 2 q ∅ (q⁻¹ ^ 2) (q ^ 2)
    D.IsConnected ∧ IsClassicalType1 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair (chainAttachRight_two_empty q _ _) ⟨by decide, q, ∅, hq2, IsIso.refl _⟩ Or.inl
    ((isConnected_mkFin2_iff _ _ _).mpr (inv_pow_ne_one_of_sq hq2)) (isArithmetic_tableA1Type1 hq2)
/-- Unconditional witness for rank-2 Classical Type 2 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankTwo_classicalType2_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachRight 2 (q ^ 2) ∅ (q⁻¹ ^ 2) q
    D.IsConnected ∧ IsClassicalType2 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair (chainAttachRight_two_empty _ _ q) ⟨by decide, q, ∅, hq2, IsIso.refl _⟩
    (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    ((isConnected_mkFin2_iff _ _ _).mpr (inv_pow_ne_one_of_sq hq2)) (isArithmetic_tableA1Type2 hq2)
/-- Unconditional witness for rank-2 Classical Type 3 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankTwo_classicalType3_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachRight 2 (q⁻¹ ^ 2) ∅ (q ^ 2) (-q⁻¹)
    D.IsConnected ∧ IsClassicalType3 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair (chainAttachRight_two_empty _ _ _) ⟨by decide, q, ∅, hq2, IsIso.refl _⟩
    (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    ((isConnected_mkFin2_iff _ _ _).mpr (pow_val_ne_one hq2)) (isArithmetic_tableA1Type3 hq2)
/-- Unconditional witness for rank-2 Classical Type 4 (`q ∈ R_3`) under standard Lean axioms. -/
theorem rankTwo_classicalType4_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    let D := chainAttachRight 2 (-q⁻¹) ∅ (-q) q
    D.IsConnected ∧ IsClassicalType4 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair (chainAttachRight_two_empty _ _ _) ⟨by decide, q, ∅, hq, IsIso.refl _⟩
    (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    ((isConnected_mkFin2_iff _ _ _).mpr (pow_one q ▸ neg_prim_pow_ne_one hq (by decide)))
    (isArithmetic_tableA1Type4 hq)
/-- Unconditional witness for rank-2 Table 1 Row 6 under standard Lean axioms. -/
theorem rankTwo_tableA1Row6_arithmetic {K : Type*} [Field K] {ξ q : Kˣ}
    (hξ : IsPrimitiveRoot (ξ : K) 3) (hq1 : q ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D := mkFin2 ξ q⁻¹ q
    D.IsConnected ∧ IsTableA1Row6 D ∧ IsHeckenbergerRankTwoGDD D ∧ D.IsArithmetic :=
  have hr : IsTableA1Row6 (mkFin2 ξ q⁻¹ q) := ⟨ξ, q, hξ, hq1, hq3, IsIso.refl _⟩
  ⟨(isConnected_mkFin2_iff _ _ _).mpr (inv_ne_one.mpr hq1), hr,
    isHeckenbergerRankTwoGDD_iff.mpr (Or.inr (Or.inl hr)), isArithmetic_tableA1Row6 hξ hq1 hq3⟩
/-- Unconditional witness for rank-2 Table 1 Row 11 (`G_2`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row11_arithmetic {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D := mkFin2 q (q⁻¹ ^ 3) (q ^ 3)
    D.IsConnected ∧ IsTableA1Row11 D ∧ IsHeckenbergerRankTwoGDD D ∧ D.IsArithmetic :=
  have hr : IsTableA1Row11 (mkFin2 q (q⁻¹ ^ 3) (q ^ 3)) := ⟨q, hq2, hq3, IsIso.refl _⟩
  ⟨(isConnected_mkFin2_iff _ _ _).mpr (inv_pow q 3 ▸ inv_ne_one.mpr (pow_val_ne_one hq3)), hr,
    isHeckenbergerRankTwoGDD_iff.mpr (Or.inr (Or.inr (Or.inl hr))),
    isArithmetic_tableA1Row11 hq2 hq3⟩

/-- Unconditional witness for rank-2 Table 1 Row 8 (`q ∈ R_{12}`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row8_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 12) :
    let D := mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)
    D.IsConnected ∧ IsTableA1Row8 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (neg_prim_pow_ne_one hq (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩ Or.inl
    (isArithmetic_tableA1Row8 hq)

/-- Unconditional witness for rank-2 Table 1 Row 9 (`q ∈ R_{12}`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row9_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 12) :
    let D := mkFin2 (-q ^ 2) q (-q ^ 2)
    D.IsConnected ∧ IsTableA1Row9 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (pow_one q ▸ prim_pow_ne_one hq (by decide) (by decide))
    ⟨q, hq, Or.inl (IsIso.refl _)⟩ (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto)
    (isArithmetic_tableA1Row9 hq)

/-- Unconditional witness for rank-2 Table 1 Row 10 (`q ∈ R_9`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row10_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 9) :
    let D := mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)
    D.IsConnected ∧ IsTableA1Row10 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (prim_inv_pow_ne_one hq (by decide) (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row10 hq)

/-- Unconditional witness for rank-2 Table 1 Row 12 (`q ∈ R_8`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row12_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 8) :
    let D := mkFin2 (q ^ 2) q q⁻¹
    D.IsConnected ∧ IsTableA1Row12 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (pow_one q ▸ prim_pow_ne_one hq (by decide) (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row12 hq)

/-- Unconditional witness for rank-2 Table 1 Row 13 (`q ∈ R_{24}`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row13_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 24) :
    let D := mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)
    D.IsConnected ∧ IsTableA1Row13 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (pow_one q⁻¹ ▸ neg_inv_prim_pow_ne_one hq (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row13 hq)

/-- Unconditional witness for rank-2 Table 1 Row 14 (`q ∈ R_5`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row14_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 5) :
    let D := mkFin2 q (q ^ 2) (-1)
    D.IsConnected ∧ IsTableA1Row14 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (prim_pow_ne_one hq (by decide) (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row14 hq)

/-- Unconditional witness for rank-2 Table 1 Row 15 (`q ∈ R_{20}`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row15_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 20) :
    let D := mkFin2 q (q⁻¹ ^ 3) (-1)
    D.IsConnected ∧ IsTableA1Row15 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (prim_inv_pow_ne_one hq (by decide) (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row15 hq)

/-- Unconditional witness for rank-2 Table 1 Row 16 (`q ∈ R_{15}`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row16_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 15) :
    let D := mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)
    D.IsConnected ∧ IsTableA1Row16 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (neg_inv_prim_pow_ne_one hq (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row16 hq)

/-- Unconditional witness for rank-2 Table 1 Row 17 (`q ∈ R_7`) under standard Lean axioms. -/
theorem rankTwo_tableA1Row17_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 7) :
    let D := mkFin2 (-q) (-q⁻¹ ^ 3) (-1)
    D.IsConnected ∧ IsTableA1Row17 D ∧ IsTableA1SporadicRow D ∧ IsHeckenbergerRankTwoGDD D ∧
      D.IsArithmetic :=
  mkFin2_sp (neg_inv_prim_pow_ne_one hq (by decide)) ⟨q, hq, Or.inl (IsIso.refl _)⟩
    (fun h ↦ by rw [isTableA1SporadicRow_iff]; tauto) (isArithmetic_tableA1Row17 hq)

/-- Unconditional witness for rank-3 Classical Type 1 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankThree_classicalType1_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachRight 3 q ∅ (q⁻¹ ^ 2) (q ^ 2)
    D.IsConnected ∧ IsClassicalType1 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair (chainAttachRight_three_empty q _ _) ⟨by decide, q, ∅, hq2, IsIso.refl _⟩ Or.inl
    (isConnected_mkChain3_of_ne_one (inv_ne_one.mpr (val_sq_ne_one hq2))
      (inv_pow_ne_one_of_sq hq2)) (isArithmetic_tableA2Type1 hq2)

/-- Unconditional witness for rank-3 Classical Type 2 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankThree_classicalType2_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachRight 3 (q ^ 2) ∅ (q⁻¹ ^ 2) q
    D.IsConnected ∧ IsClassicalType2 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair ((chainAttachRight_three_empty (q ^ 2) (q⁻¹ ^ 2) q).trans (by rw [inv_pow]))
    ⟨by decide, q, ∅, hq2, IsIso.refl _⟩ (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    (isConnected_mkChain3_of_ne_one (inv_pow_ne_one_of_sq hq2) (inv_pow_ne_one_of_sq hq2))
    (isArithmetic_tableA2Type2 hq2)

/-- Unconditional witness for rank-3 Classical Type 3 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankThree_classicalType3_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachRight 3 (q⁻¹ ^ 2) ∅ (q ^ 2) (-q⁻¹)
    D.IsConnected ∧ IsClassicalType3 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair ((chainAttachRight_three_empty _ (q ^ 2) (-q⁻¹)).trans (by rw [inv_pow, inv_inv]))
    ⟨by decide, q, ∅, hq2, IsIso.refl _⟩ (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    (isConnected_mkChain3_of_ne_one (pow_val_ne_one hq2) (pow_val_ne_one hq2))
    (isArithmetic_tableA2Type3 hq2)

/-- Unconditional witness for rank-3 Classical Type 4 (`q ∈ R_3`) under standard Lean axioms. -/
theorem rankThree_classicalType4_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    let D := chainAttachRight 3 (-q⁻¹) ∅ (-q) q
    D.IsConnected ∧ IsClassicalType4 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  let hnq : -q ≠ 1 := pow_one q ▸ neg_prim_pow_ne_one hq (by decide)
  mk_cl_pair ((chainAttachRight_three_empty (-q⁻¹) (-q) q).trans (by rw [inv_neg, inv_inv]))
    ⟨by decide, q, ∅, hq, IsIso.refl _⟩ (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    (isConnected_mkChain3_of_ne_one hnq hnq) (isArithmetic_tableA2Type4 hq)

/-- Unconditional witness for rank-3 Classical Type 5 (`q ≠ 1`) under standard Lean axioms. -/
theorem rankThree_classicalType5_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    let D := chainAttachFork 3 q ∅ q⁻¹ q⁻¹ q q 1
    D.IsConnected ∧ IsClassicalType5 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  mk_cl_pair (chainAttachFork_three_empty q q⁻¹ q⁻¹ q q 1) ⟨by decide, q, ∅, hq, IsIso.refl _⟩
    (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    (isConnected_mkCycle3_of_ne_one (inv_ne_one.mpr hq) (inv_ne_one.mpr hq))
    (isArithmetic_tableA2Type5 hq)

/-- Unconditional witness for rank-3 Classical Type 6 (`q^2 ≠ 1`) under standard Lean axioms. -/
theorem rankThree_classicalType6_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) :
    let D := chainAttachFork 3 q ∅ q⁻¹ q⁻¹ (-1) (-1) (q ^ 2)
    D.IsConnected ∧ IsClassicalType6 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic :=
  let hqi : q⁻¹ ≠ 1 := inv_ne_one.mpr (val_sq_ne_one hq2)
  mk_cl_pair (chainAttachFork_three_empty q q⁻¹ q⁻¹ (-1) (-1) (q ^ 2))
    ⟨by decide, q, ∅, hq2, IsIso.refl _⟩ (fun h ↦ by rw [isClassicalType1To7_iff]; tauto)
    (isConnected_mkCycle3_of_ne_one hqi hqi) (isArithmetic_tableA2Type6 hq2)

/-- Unconditional witness for rank-3 Classical Type 7 (`q ≠ 1`) under standard Lean axioms. -/
theorem rankThree_classicalType7_arithmetic {K : Type*} [Field K] {q : Kˣ} (hq : q ≠ 1) :
    let D := simpleChainGDD 3 q⁻¹ ∅
    D.IsConnected ∧ IsClassicalType7 D ∧ IsClassicalType1To7 D ∧ D.IsArithmetic := by
  let C := mkChain3 q⁻¹ q q⁻¹ q q⁻¹; let Y := mkCycle3 q⁻¹ q⁻¹ q⁻¹ q 1 q
  have hl1 := mkChain3_labels q⁻¹ q q⁻¹ q q⁻¹; have hl2 := mkCycle3_labels q⁻¹ q⁻¹ q⁻¹ q 1 q
  have c1 := C.edgeLabel_symm 1 0; have c2 := C.edgeLabel_symm 2 1; have c3 := C.edgeLabel_symm 2 0
  have y1 := Y.edgeLabel_symm 1 0; have y2 := Y.edgeLabel_symm 2 1; have y3 := Y.edgeLabel_symm 2 0
  have hiso : C.IsIso Y := isIso_iff.mpr ⟨⟨
    Equiv.swap 0 1,
    fun i ↦ by fin_cases i <;> simp [C, Y, Equiv.swap_apply_def, hl1.1, hl1.2.1, hl1.2.2.1,
      hl2.1, hl2.2.1, hl2.2.2.1],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C, Y, Equiv.swap_apply_def, c1, c2, c3,
      y1, y2, y3, hl1.2.2.2.1, hl1.2.2.2.2.1, hl1.2.2.2.2.2, hl2.2.2.2.1, hl2.2.2.2.2.1,
      hl2.2.2.2.2.2]⟩⟩
  exact mk_cl_pair (simpleChainGDD_three_empty q) ⟨by decide, q, ∅, hq, IsIso.refl _⟩
    (fun h ↦ by rw [isClassicalType1To7_iff]; tauto) (isConnected_mkChain3_of_ne_one hq hq)
    (hiso.isArithmetic_iff.mpr (isArithmetic_tableA2Type5 (inv_ne_one.mpr hq)))

private lemma no_prim_rat {m : ℕ} (hm : 3 ≤ m) (q : ℚˣ) : ¬ IsPrimitiveRoot (q : ℚ) m := fun hp ↦ by
  have ha : |(q : ℚ)| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg (q : ℚ)) (n := m) (by omega)).mp
      (by rw [← abs_pow, hp.pow_eq_one, abs_one])
  rcases eq_or_eq_neg_of_abs_eq ha with hq | hq <;> [exact hp.ne_one (by omega) hq;
    exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_pow_eq_one 2 (by rw [hq]; norm_num)))
      (by omega)]

/-- Sharpness witness for the connectedness hypothesis `hconn : D.IsConnected` in
`heckenberger_rankTwo_isArithmetic_iff` (proved under standard Lean axioms): the disconnected
diagram `[-1]   [-1]` (`mkFin2 (-1) 1 (-1)`) over `ℚ` is unconditionally arithmetic yet is not
connected and does not belong to `IsHeckenbergerRankTwoGDD`. -/
theorem disconnected_arithmetic_not_rankTwo_table :
    (mkFin2 (-1 : ℚˣ) 1 (-1)).IsArithmetic ∧ ¬ (mkFin2 (-1 : ℚˣ) 1 (-1)).IsConnected ∧
      ¬ IsHeckenbergerRankTwoGDD (mkFin2 (-1 : ℚˣ) 1 (-1)) := by
  have hc : ∀ {D' : GeneralizedDynkinDiagram (Fin 2) ℚˣ},
      (mkFin2 (-1 : ℚˣ) 1 (-1)).IsIso D' → D'.edgeLabel 0 1 = 1 := fun hiso ↦ by
    rcases isIso_iff.mp hiso with ⟨e⟩
    have hne : e.equiv.symm 0 ≠ e.equiv.symm 1 := e.equiv.symm.injective.ne (by decide)
    rw [← Equiv.apply_symm_apply e.equiv 0, ← Equiv.apply_symm_apply e.equiv 1, e.edgeLabel_eq]
    generalize e.equiv.symm 0 = a at hne ⊢; generalize e.equiv.symm 1 = b at hne ⊢
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | simp
  refine ⟨isArithmetic_mkFin2_one (by decide) (by decide),
    by rw [isConnected_mkFin2_iff]; exact not_not.mpr rfl, ?_⟩
  rw [isHeckenbergerRankTwoGDD_iff]
  rintro (hcl | ⟨_, q, _, hq1, _, hiso⟩ | ⟨q, _, hq3, hiso⟩ | hsp)
  · rw [isClassicalType1To7_iff] at hcl
    rcases hcl with ⟨_, q, S, hq2, h⟩ | ⟨_, q, S, hq2, h⟩ | ⟨_, q, S, hq2, h⟩ |
        ⟨_, q, _, hq3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, q, S, hq1, h⟩ <;>
    [exact inv_pow_ne_one_of_sq hq2
      ((chainAttachRight_edgeLabel_attach (by decide) _ S _ _).symm.trans (hc h));
     exact inv_pow_ne_one_of_sq hq2
      ((chainAttachRight_edgeLabel_attach (by decide) _ S _ _).symm.trans (hc h));
     (have he := (chainAttachRight_edgeLabel_attach (by decide) (q⁻¹ ^ 2) S _ _).symm.trans (hc h)
      exact hq2 (by simpa using congrArg Units.val he));
     exact no_prim_rat (by decide) q hq3; omega; omega;
     (have he := hc h
      rw [simpleChainGDD_edgeLabel_succ q⁻¹ S (rfl : (1 : Fin 3).val = (0 : Fin 3).val + 1)] at he
      by_cases hm : (1 : Fin 2) ∈ S <;> exact hq1 (by simpa [hm] using he))]
  · exact inv_ne_one.mpr hq1 (by simpa using hc hiso)
  · exact hq3 (by simpa using congrArg Units.val (by simpa using hc hiso : q ^ 3 = 1))
  · rcases hsp with ⟨q, hp, _⟩ | ⟨q, hp, _⟩ | ⟨q, hp, _⟩ | ⟨q, hp, _⟩ | ⟨q, hp, _⟩ |
        ⟨q, hp, _⟩ | ⟨q, hp, _⟩ | ⟨q, hp, _⟩ | ⟨q, hp, _⟩ <;> exact no_prim_rat (by decide) q hp

/-- Non-degenerate rank-2 witness exercising `heckenberger_rankTwo_isArithmetic_iff` in both
directions over `ℚˣ`: `[2] —(2⁻³)— [8]` (Row 11) is arithmetic, whereas `[1] —(2)— [2]` is not. -/
theorem heckenberger_rankTwo_g2_and_unit_boundary :
    let u2 : ℚˣ := Units.mk0 2 (by decide)
    (mkFin2 u2 (u2⁻¹ ^ 3) (u2 ^ 3)).IsArithmetic ∧
      ¬ IsHeckenbergerRankTwoGDD (mkFin2 (1 : ℚˣ) u2 u2) := by
  intro u2
  have hc : (mkFin2 (1 : ℚˣ) u2 u2).IsConnected := (isConnected_mkFin2_iff _ _ _).mpr (by decide)
  have hna : ¬ (mkFin2 (1 : ℚˣ) u2 u2).IsArithmetic :=
    not_isArithmetic_of_vertexLabel_eq_one (mkFin2_vertexLabel_zero (1 : ℚˣ) u2 u2)
  exact ⟨isArithmetic_tableA1Row11 (by decide) (by decide),
    fun ht ↦ hna ((heckenberger_rankTwo_isArithmetic_iff _ hc).mpr ht)⟩

/-- Base-chamber membership and parameters for Row 7 of Table 2 (`[-1] —(q⁻¹)— [q] —(q⁻³)— [q^3]`),
proved under standard Lean axioms. -/
theorem isTableA2Row7_mkChain3 {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D := mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)
    D.IsConnected ∧ IsTableA2Row7 D ∧ IsHeckenbergerRankThreeGDD D ∧
      D.vertexLabel 0 = -1 ∧ D.vertexLabel 1 = q ∧ D.vertexLabel 2 = q ^ 3 ∧
      D.edgeLabel 0 1 = q⁻¹ ∧ D.edgeLabel 1 2 = q⁻¹ ^ 3 ∧ D.edgeLabel 0 2 = 1 :=
  ⟨isConnected_mkChain3_of_ne_one (inv_ne_one.mpr (val_sq_ne_one hq2))
      (inv_pow q 3 ▸ inv_ne_one.mpr (pow_val_ne_one hq3)),
    ⟨q, hq2, hq3, IsWeylEquiv.refl _⟩,
    isHeckenbergerRankThreeGDD_iff.mpr (Or.inr (Or.inl ⟨q, hq2, hq3, IsWeylEquiv.refl _⟩)),
    mkChain3_labels (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)⟩

/-- Base-chamber membership and parameters for Row 9 of Table 2 (`[q] —(q⁻¹)— [-1] —(r⁻¹)— [r]`),
proved under standard Lean axioms. -/
theorem isTableA2Row9_mkChain3 {K : Type*} [Field K] {q r : Kˣ}
    (hq : q ≠ 1) (hr : r ≠ 1) (hqr : q * r ≠ 1) :
    let D := mkChain3 q q⁻¹ (-1) r⁻¹ r
    D.IsConnected ∧ IsTableA2Row9 D ∧ IsHeckenbergerRankThreeGDD D ∧
      D.vertexLabel 0 = q ∧ D.vertexLabel 1 = -1 ∧ D.vertexLabel 2 = r ∧
      D.edgeLabel 0 1 = q⁻¹ ∧ D.edgeLabel 1 2 = r⁻¹ ∧ D.edgeLabel 0 2 = 1 :=
  ⟨isConnected_mkChain3_of_ne_one (inv_ne_one.mpr hq) (inv_ne_one.mpr hr),
    ⟨q, r, hq, hr, hqr, IsWeylEquiv.refl _⟩,
    isHeckenbergerRankThreeGDD_iff.mpr
      (Or.inr (Or.inr (Or.inl ⟨q, r, hq, hr, hqr, IsWeylEquiv.refl _⟩))),
    mkChain3_labels q q⁻¹ (-1) r⁻¹ r⟩

/-- Base-chamber membership and explicit vertex/edge parameters for the cyclotomic exceptional
Rows 13, 15, 16, 17, and 18 of Heckenberger's Table 2, proved under standard Lean axioms. -/
theorem tableA2_cyclotomic_mkChain3 {K : Type*} [Field K] [CharZero K] :
    (∀ {q : Kˣ}, (IsPrimitiveRoot (q : K) 3 ∨ IsPrimitiveRoot (q : K) 6) →
      let D := mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)
      D.IsConnected ∧ IsTableA2Row13 D ∧ D.vertexLabel 0 = q ∧ D.vertexLabel 1 = q ∧
        D.vertexLabel 2 = -1 ∧ D.edgeLabel 0 1 = q⁻¹ ∧ D.edgeLabel 1 2 = q⁻¹ ^ 2) ∧
    (∀ {q : Kˣ}, IsPrimitiveRoot (q : K) 3 →
      let D15 := mkChain3 (-1) (q⁻¹ ^ 2) q q⁻¹ (-1)
      let D16 := mkChain3 (-1) q⁻¹ q (-q)⁻¹ (-q)
      let D17 := mkChain3 (-1) q⁻¹ q (-1) (-1)
      (D15.IsConnected ∧ IsTableA2Row15 D15 ∧ D15.vertexLabel 1 = q ∧
        D15.edgeLabel 0 1 = q⁻¹ ^ 2 ∧ D15.edgeLabel 1 2 = q⁻¹) ∧
      (D16.IsConnected ∧ IsTableA2Row16 D16 ∧ D16.vertexLabel 1 = q ∧
        D16.vertexLabel 2 = -q ∧ D16.edgeLabel 0 1 = q⁻¹ ∧ D16.edgeLabel 1 2 = (-q)⁻¹) ∧
      (D17.IsConnected ∧ IsTableA2Row17 D17 ∧ D17.vertexLabel 1 = q ∧
        D17.edgeLabel 0 1 = q⁻¹ ∧ D17.edgeLabel 1 2 = -1)) ∧
    (∀ {ζ : Kˣ}, IsPrimitiveRoot (ζ : K) 9 →
      let D18 := mkChain3 (ζ⁻¹ ^ 3) (ζ ^ 4) (ζ⁻¹ ^ 4) (ζ ^ 8) (ζ⁻¹ ^ 8)
      D18.IsConnected ∧ IsTableA2Row18 D18 ∧ D18.vertexLabel 0 = ζ⁻¹ ^ 3 ∧
        D18.vertexLabel 1 = ζ⁻¹ ^ 4 ∧ D18.vertexLabel 2 = ζ⁻¹ ^ 8 ∧
        D18.edgeLabel 0 1 = ζ ^ 4 ∧ D18.edgeLabel 1 2 = ζ ^ 8) := by
  refine ⟨fun {q} hq ↦ ?_, fun {q} hq3 ↦ ?_, fun {ζ} hζ ↦ ?_⟩
  · have hl := mkChain3_labels q q⁻¹ q (q⁻¹ ^ 2) (-1)
    have hp := hq.elim (prim_inv_pow_ne_one (k := 1) · (by decide) (by decide))
      (prim_inv_pow_ne_one (k := 1) · (by decide) (by decide))
    exact ⟨isConnected_mkChain3_of_ne_one (pow_one q⁻¹ ▸ hp)
        (hq.elim (prim_inv_pow_ne_one (k := 2) · (by decide) (by decide))
          (prim_inv_pow_ne_one (k := 2) · (by decide) (by decide))),
      ⟨q, hq, IsWeylEquiv.refl _⟩, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1⟩
  · have h1 : q⁻¹ ≠ 1 := pow_one q⁻¹ ▸ prim_inv_pow_ne_one hq3 (by decide) (by decide)
    have h2 : q⁻¹ ^ 2 ≠ 1 := prim_inv_pow_ne_one hq3 (by decide) (by decide)
    have hn : (-q)⁻¹ ≠ 1 := inv_ne_one.mpr (pow_one q ▸ neg_prim_pow_ne_one hq3 (by decide))
    have hm1 : (-1 : Kˣ) ≠ 1 := mt (congrArg Units.val) (by norm_num)
    have h15 := mkChain3_labels (-1) (q⁻¹ ^ 2) q q⁻¹ (-1)
    have h16 := mkChain3_labels (-1) q⁻¹ q (-q)⁻¹ (-q)
    have h17 := mkChain3_labels (-1) q⁻¹ q (-1) (-1)
    exact ⟨⟨isConnected_mkChain3_of_ne_one h2 h1, ⟨q, hq3, IsWeylEquiv.refl _⟩,
        h15.2.1, h15.2.2.2.1, h15.2.2.2.2.1⟩,
      ⟨isConnected_mkChain3_of_ne_one h1 hn, ⟨q, hq3, IsWeylEquiv.refl _⟩,
        h16.2.1, h16.2.2.1, h16.2.2.2.1, h16.2.2.2.2.1⟩,
      ⟨isConnected_mkChain3_of_ne_one h1 hm1, ⟨q, hq3, IsWeylEquiv.refl _⟩,
        h17.2.1, h17.2.2.2.1, h17.2.2.2.2.1⟩⟩
  · have hl := mkChain3_labels (ζ⁻¹ ^ 3) (ζ ^ 4) (ζ⁻¹ ^ 4) (ζ ^ 8) (ζ⁻¹ ^ 8)
    have h48 := prim_pow_ne_one (k := 4) hζ (by decide) (by decide)
    exact ⟨isConnected_mkChain3_of_ne_one h48 (prim_pow_ne_one (k := 8) hζ (by decide) (by decide)),
      ⟨ζ, hζ, IsWeylEquiv.refl _⟩, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1⟩

/-- Unconditional witness for rank-3 Table 2 Row 7 (`G(3)`) under standard Lean axioms. -/
theorem rankThree_tableA2Row7_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    let D := mkChain3 (-1) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)
    D.IsConnected ∧ IsTableA2Row7 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := isTableA2Row7_mkChain3 hq2 hq3
  ⟨hw.1, hw.2.1, hw.2.2.1, isArithmetic_tableA2Row7 hq2 hq3⟩

/-- Unconditional witness for rank-3 Table 2 Row 9 (`D(2, 1; α)`) under standard Lean axioms. -/
theorem rankThree_tableA2Row9_arithmetic {K : Type*} [Field K] [CharZero K] {q r : Kˣ}
    (hq : q ≠ 1) (hr : r ≠ 1) (hqr : q * r ≠ 1) :
    let D := mkChain3 q q⁻¹ (-1) r⁻¹ r
    D.IsConnected ∧ IsTableA2Row9 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := isTableA2Row9_mkChain3 hq hr hqr
  ⟨hw.1, hw.2.1, hw.2.2.1, isArithmetic_tableA2Row9 hq hr hqr⟩

/-- Unconditional witness for rank-3 Table 2 Row 13 under standard Lean axioms. -/
theorem rankThree_tableA2Row13_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3 ∨ IsPrimitiveRoot (q : K) 6) :
    let D := mkChain3 q q⁻¹ q (q⁻¹ ^ 2) (-1)
    D.IsConnected ∧ IsTableA2Row13 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := (tableA2_cyclotomic_mkChain3 (K := K)).1 hq
  ⟨hw.1, hw.2.1, by rw [isHeckenbergerRankThreeGDD_iff]; tauto, isArithmetic_tableA2Row13 hq⟩

/-- Unconditional witness for rank-3 Table 2 Row 15 (`q ∈ R_3`) under standard Lean axioms. -/
theorem rankThree_tableA2Row15_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    let D := mkChain3 (-1) (q⁻¹ ^ 2) q q⁻¹ (-1)
    D.IsConnected ∧ IsTableA2Row15 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := ((tableA2_cyclotomic_mkChain3 (K := K)).2.1 hq).1
  ⟨hw.1, hw.2.1, by rw [isHeckenbergerRankThreeGDD_iff]; tauto, isArithmetic_tableA2Row15 hq⟩

/-- Unconditional witness for rank-3 Table 2 Row 16 (`q ∈ R_3`) under standard Lean axioms. -/
theorem rankThree_tableA2Row16_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    let D := mkChain3 (-1) q⁻¹ q (-q)⁻¹ (-q)
    D.IsConnected ∧ IsTableA2Row16 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := ((tableA2_cyclotomic_mkChain3 (K := K)).2.1 hq).2.1
  ⟨hw.1, hw.2.1, by rw [isHeckenbergerRankThreeGDD_iff]; tauto, isArithmetic_tableA2Row16 hq⟩

/-- Unconditional witness for rank-3 Table 2 Row 17 (`q ∈ R_3`) under standard Lean axioms. -/
theorem rankThree_tableA2Row17_arithmetic {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) :
    let D := mkChain3 (-1) q⁻¹ q (-1) (-1)
    D.IsConnected ∧ IsTableA2Row17 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := ((tableA2_cyclotomic_mkChain3 (K := K)).2.1 hq).2.2
  ⟨hw.1, hw.2.1, by rw [isHeckenbergerRankThreeGDD_iff]; tauto, isArithmetic_tableA2Row17 hq⟩

/-- Unconditional witness for rank-3 Table 2 Row 18 (`ζ ∈ R_9`) under standard Lean axioms. -/
theorem rankThree_tableA2Row18_arithmetic {K : Type*} [Field K] [CharZero K] {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) 9) :
    let D := mkChain3 (ζ⁻¹ ^ 3) (ζ ^ 4) (ζ⁻¹ ^ 4) (ζ ^ 8) (ζ⁻¹ ^ 8)
    D.IsConnected ∧ IsTableA2Row18 D ∧ IsHeckenbergerRankThreeGDD D ∧ D.IsArithmetic :=
  let hw := (tableA2_cyclotomic_mkChain3 (K := K)).2.2 hζ
  ⟨hw.1, hw.2.1, by rw [isHeckenbergerRankThreeGDD_iff]; tauto, isArithmetic_tableA2Row18 hζ⟩

/-- Unconditional concrete witnesses over `ℚˣ` for Rows 7 and 9 of Heckenberger's Table 2,
proved under standard Lean axioms. -/
private theorem rat_tableA2Row7_and_row9_witnesses :
    let u2 : ℚˣ := Units.mk0 2 (by decide)
    (mkChain3 (-1 : ℚˣ) u2⁻¹ u2 (u2⁻¹ ^ 3) (u2 ^ 3)).IsConnected ∧
      IsTableA2Row7 (mkChain3 (-1 : ℚˣ) u2⁻¹ u2 (u2⁻¹ ^ 3) (u2 ^ 3)) ∧
      (mkChain3 (-1 : ℚˣ) (-1) (-1) u2⁻¹ u2).IsConnected ∧
      IsTableA2Row9 (mkChain3 (-1 : ℚˣ) (-1) (-1) u2⁻¹ u2) := by
  intro u2; have h7 := isTableA2Row7_mkChain3 (q := u2) (by decide) (by decide)
  have h9 := isTableA2Row9_mkChain3 (q := (-1 : ℚˣ)) (r := u2) (by decide) (by decide)
    (mt (congrArg Units.val) (by norm_num [u2]))
  exact ⟨h7.1, h7.2.1, h9.1, h9.2.1⟩

private def signedSqSub (K : Type*) [CommRing K] : Subgroup Kˣ where
  carrier := {u | ∃ s : Kˣ, u = s ^ 2 ∨ u = -(s ^ 2)}
  mul_mem' := by rintro _ _ ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ <;> exact ⟨a * b, by simp [mul_pow]⟩
  one_mem' := ⟨1, Or.inl (one_pow 2).symm⟩
  inv_mem' := by rintro _ ⟨a, rfl | rfl⟩ <;> exact ⟨a⁻¹, by simp [inv_pow]⟩

private lemma signedSq_reflect {I K : Type*} [Field K] (i : I) (c : I → ℤ) (Q : Matrix I I Kˣ)
    (hm : ∀ a b : I, mutualBraiding Q a b ∈ signedSqSub K) :
    ∀ a b : I, mutualBraiding (reflectBraiding i c Q) a b ∈ signedSqSub K := fun a b ↦ by
  rw [mutualBraiding_reflectBraiding]
  have hsq : Q i i ^ (2 * c a * c b) ∈ signedSqSub K := ⟨_, Or.inl (by
    rw [show 2 * c a * c b = c a * c b * 2 by ring, zpow_mul, zpow_two, ← sq])⟩
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hm a b) hsq)
    (Subgroup.zpow_mem _ (hm i b) _)) (Subgroup.zpow_mem _ (hm i a) _)

private lemma signedSq_word {K : Type*} [Field K] :
    ∀ (w : List (Fin 3)) (Q₀ : Matrix (Fin 3) (Fin 3) Kˣ),
      (∀ a b, mutualBraiding (reflMatrixWord Q₀ w) a b ∈ signedSqSub K) →
      (∀ a b, mutualBraiding Q₀ a b ∈ signedSqSub K) ∧
        ((∀ k, Q₀ k k ∈ signedSqSub K) → ∀ a, reflMatrixWord Q₀ w a a ∈ signedSqSub K)
  | [], _, h => ⟨h, fun hd a ↦ hd a⟩
  | i :: w, Q₀, h => by
    rcases signedSq_word w (reflMatrix Q₀ i) (reflMatrixWord_cons Q₀ i w ▸ h) with ⟨hm1, hf1⟩
    have hm0 : ∀ a b, mutualBraiding Q₀ a b ∈ signedSqSub K := by
      simpa [reflMatrix, reflectBraiding_reflectBraiding (braidedCartanInt_self _ i)] using
        signedSq_reflect i (braidedCartanInt (valMatrix Q₀) i) (reflMatrix Q₀ i) hm1
    exact ⟨hm0, fun hd a ↦ hf1 (fun j ↦ by
      rw [reflMatrix, reflectBraiding_diag]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hd j) (Subgroup.zpow_mem _ (hd i) _))
        (Subgroup.zpow_mem _ (hm0 i j) _)) a⟩

private lemma weyl_not_signedSq {K : Type*} [Field K] {B D : GeneralizedDynkinDiagram (Fin 3) Kˣ}
    (hDe : ∀ E, D.IsIso E → ∀ a b : Fin 3, E.edgeLabel a b ∈ signedSqSub K)
    (hDv : ∀ E, D.IsIso E → ¬ (∀ a : Fin 3, E.vertexLabel a ∈ signedSqSub K))
    (himp : (∀ i j : Fin 3, B.edgeLabel i j ∈ signedSqSub K) →
      ∀ k : Fin 3, B.vertexLabel k ∈ signedSqSub K) : ¬ IsWeylEquiv B D := by
  rintro ⟨Q, w, rfl, hiso⟩
  have hm (Q₀ : Matrix (Fin 3) (Fin 3) Kˣ) : (∀ a b, mutualBraiding Q₀ a b ∈ signedSqSub K) ↔
      ∀ a b, (ofBraiding Q₀).edgeLabel a b ∈ signedSqSub K := ⟨fun h a b ↦ if hab : a = b then
        by subst hab; rw [edgeLabel_self]; exact Subgroup.one_mem _
        else (ofBraiding_edgeLabel_of_ne Q₀ hab).symm ▸ h a b, fun h a b ↦ if hab : a = b then
        ⟨_, Or.inl (by subst hab; rw [mutualBraiding_def, sq])⟩
        else (ofBraiding_edgeLabel_of_ne Q₀ hab) ▸ h a b⟩
  rcases signedSq_word w Q ((hm _).mpr (hDe _ hiso)) with ⟨hmQ, hfwd⟩
  exact hDv _ hiso fun a ↦ by
    have hk : ∀ k : Fin 3, Q k k ∈ signedSqSub K := fun k ↦ by
      simpa [ofBraiding_vertexLabel] using himp ((hm Q).mp hmQ) k
    simpa [ofBraiding_vertexLabel] using hfwd hk a

private lemma not_two_mem_signedSqSub : (Units.mk0 2 (by decide) : ℚˣ) ∉ signedSqSub ℚ := by
  rintro ⟨s, hs | hs⟩
  · have hr : (((s : ℚ).num : ℚ) / (s : ℚ).den) ^ 2 = 2 := by
      rw [Rat.num_div_den]; simpa using (congrArg Units.val hs).symm
    have hq : (s : ℚ).num ^ 2 = 2 * ((s : ℚ).den : ℤ) ^ 2 := by
      exact_mod_cast (by rw [div_pow, div_eq_iff (by positivity)] at hr; linarith :
        ((s : ℚ).num : ℚ) ^ 2 = 2 * ((s : ℚ).den : ℚ) ^ 2)
    have habs : (s : ℚ).num.natAbs ^ 2 = 2 * (s : ℚ).den ^ 2 := by
      simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hq
    have hfac := congrArg (fun n : ℕ ↦ n.factorization 2) habs
    rw [Nat.factorization_pow, Nat.factorization_mul (by decide) (pow_ne_zero 2 (Rat.den_nz _)),
      Nat.factorization_pow, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Nat.prime_two.factorization_self] at hfac; omega
  · have hv : (2 : ℚ) = -((s : ℚ) ^ 2) := by simpa using congrArg Units.val hs
    nlinarith [sq_nonneg (s : ℚ)]

/-- Soundness regression witness under standard Lean axioms: `mkChain3 (-1 : ℚˣ) (-1) 2 (-1) 2⁻¹`
is connected, non-arithmetic, and outside `IsHeckenbergerRankThreeGDD`. -/
theorem permuted_chain3_not_arithmetic_and_not_rankThree_table :
    let u2 : ℚˣ := Units.mk0 2 (by decide)
    let D := mkChain3 (-1 : ℚˣ) (-1) u2 (-1) u2⁻¹
    D.IsConnected ∧ ¬ D.IsArithmetic ∧ ¬ IsHeckenbergerRankThreeGDD D := by
  intro u2 D; have hlbl := mkChain3_labels (-1 : ℚˣ) (-1) u2 (-1) u2⁻¹
  have hneg : (-1 : ℚˣ) ∈ signedSqSub ℚ := ⟨1, Or.inr (by simp)⟩
  have hqpos : ∀ t : ℕ, (0 : ℚ) < QAnalogue.qInt (2 : ℚ) (t + 1) := Nat.rec
    (by rw [QAnalogue.qInt_one_right]; norm_num)
    fun _ ih ↦ by rw [QAnalogue.qInt_succ]; exact add_pos ih (by positivity)
  have hedges_pm1 : ∀ E : GeneralizedDynkinDiagram (Fin 3) ℚˣ, D.IsIso E → ∀ a b : Fin 3,
      E.edgeLabel a b = 1 ∨ E.edgeLabel a b = -1 := fun E hi a b ↦ by
    rcases isIso_iff.mp hi with ⟨e⟩
    rw [← Equiv.apply_symm_apply e.equiv a, ← Equiv.apply_symm_apply e.equiv b, e.edgeLabel_eq]
    generalize e.equiv.symm a = i; generalize e.equiv.symm b = j
    fin_cases i <;> fin_cases j <;> first
      | exact Or.inl (D.edgeLabel_self _) | exact Or.inr hlbl.2.2.2.1
      | exact Or.inr hlbl.2.2.2.2.1 | exact Or.inl hlbl.2.2.2.2.2
      | (rw [D.edgeLabel_symm]; exact Or.inr hlbl.2.2.2.1)
      | (rw [D.edgeLabel_symm]; exact Or.inr hlbl.2.2.2.2.1)
      | (rw [D.edgeLabel_symm]; exact Or.inl hlbl.2.2.2.2.2)
  have hedges_sq : ∀ E, D.IsIso E → ∀ a b : Fin 3, E.edgeLabel a b ∈ signedSqSub ℚ := fun E hi a b ↦
    (hedges_pm1 E hi a b).elim (fun h ↦ h ▸ Subgroup.one_mem _) (fun h ↦ h ▸ hneg)
  have hnot_vsq : ∀ E, D.IsIso E → ¬ (∀ a : Fin 3, E.vertexLabel a ∈ signedSqSub ℚ) :=
    fun E hi h ↦ not_two_mem_signedSqSub <| by
      rcases isIso_iff.mp hi with ⟨e⟩
      have hv := h (e.equiv 1); rwa [e.vertexLabel_eq 1, hlbl.2.1] at hv
  have hno_sq : ∀ {x : ℚˣ} {E : GeneralizedDynkinDiagram (Fin 3) ℚˣ}, D.IsIso E →
      E.edgeLabel 1 2 = x ^ 2 → x ^ 2 ≠ 1 → False := fun {x} {_} hi he hx2 ↦
    (he ▸ hedges_pm1 _ hi 1 2).elim hx2 fun hm ↦ by
      have hv : ((x : ℚˣ) : ℚ) ^ 2 = -1 := by simpa using congrArg Units.val hm
      nlinarith [sq_nonneg (x : ℚ)]
  refine ⟨isConnected_mkChain3_of_ne_one (by decide) (by decide), ?_, ?_⟩
  · rw [isArithmetic_iff_toUpperBraiding, isArithmeticBraiding_iff]; rintro ⟨hadm, _, _⟩
    rcases (isAdmissibleAt_of_ne_iff (by decide : (1 : Fin 3) ≠ 0)).mp (hadm [] 1 0) with ⟨m, hm⟩
    rw [reflMatrixWord_nil, serreFactor_def, valMatrix_apply, toUpperBraiding_apply_self,
      mutualBraiding_valMatrix, mutualBraiding_toUpperBraiding_of_ne _ (by decide),
      D.edgeLabel_symm 1 0, hlbl.2.1, hlbl.2.2.2.1] at hm
    change QAnalogue.qInt (2 : ℚ) (m + 1) * (1 - (2 : ℚ) ^ m * (-1)) = 0 at hm
    exact mul_ne_zero (ne_of_gt (hqpos m))
      (ne_of_gt (by linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 2) m])) hm
  · rw [isHeckenbergerRankThreeGDD_iff]
    rintro (hcl | ⟨q, _, _, hw⟩ | ⟨q, r, _, _, _, hw⟩ | ⟨q, hp | hp, _⟩ |
        ⟨q, hp, _⟩ | ⟨ξ, hp, _⟩ | ⟨ξ, hp, _⟩ | ⟨ζ, hp, _⟩)
    · rw [isClassicalType1To7_iff] at hcl
      have h23 : 2 ≤ 3 := by decide
      rcases hcl with ⟨_, q, S, hq2, h⟩ | ⟨_, q, S, hq2, h⟩ | ⟨_, q, S, hq2, h⟩ |
          ⟨_, q, _, hq3, _⟩ | ⟨_, q, S, hq1, h⟩ | ⟨_, q, S, hq2, h⟩ | ⟨_, q, S, hq1, h⟩
      · exact hno_sq h (chainAttachRight_edgeLabel_attach h23 _ S _ _) (inv_pow_ne_one_of_sq hq2)
      · exact hno_sq h (chainAttachRight_edgeLabel_attach h23 _ S _ _) (inv_pow_ne_one_of_sq hq2)
      · exact hno_sq h (chainAttachRight_edgeLabel_attach h23 _ S _ _) (pow_val_ne_one hq2)
      · exact no_prim_rat (by decide) q hq3
      · have hpm : q⁻¹ = 1 ∨ q⁻¹ = -1 :=
          (chainAttachFork_edgeLabel_first (by decide) q S q⁻¹ q⁻¹ q q 1).symm ▸
            hedges_pm1 _ h ⟨3 - 3, by decide⟩ ⟨3 - 2, by decide⟩
        obtain rfl : q = -1 := hpm.elim (fun h1 ↦ absurd (inv_eq_one.mp h1) hq1)
          (fun hm ↦ by simpa using congrArg Inv.inv hm)
        refine hnot_vsq _ h fun a ↦ ?_; fin_cases a <;> dsimp
        · rw [chainAttachFork_vertexLabel_of_lt _ S _ _ _ _ _ (by decide)]
          by_cases h0 : (0 : Fin 1) ∈ S <;> simp [h0, hneg]
        · exact (chainAttachFork_vertexLabel_first h23 (-1 : ℚˣ) S _ _ _ _ _).symm ▸ hneg
        · exact (chainAttachFork_vertexLabel_second h23 (-1 : ℚˣ) S _ _ _ _ _).symm ▸ hneg
      · exact hno_sq h (chainAttachFork_edgeLabel_leaves h23 q S _ _ _ _ _) (pow_val_ne_one hq2)
      · have hpm := hedges_pm1 _ h 0 1
        rw [simpleChainGDD_edgeLabel_succ q⁻¹ S (rfl : (1 : Fin 3).val =
            (0 : Fin 3).val + 1)] at hpm
        obtain rfl : q = -1 := by
          by_cases h1S : (1 : Fin 3) ∈ S <;> simp only [h1S, ↓reduceIte, inv_inv] at hpm
          · exact hpm.elim (fun h1 ↦ absurd (inv_eq_one.mp h1) hq1)
              (fun hm ↦ by simpa using congrArg Inv.inv hm)
          · exact hpm.elim (fun h1 ↦ absurd h1 hq1) id
        refine hnot_vsq _ h fun a ↦ ?_; fin_cases a <;> dsimp <;>
          (try rw [simpleChainGDD_vertexLabel_of_lt _ S (by decide)];
           try rw [simpleChainGDD_vertexLabel_of_not_lt _ S (by decide)];
           split_ifs <;> simp [hneg])
    · refine weyl_not_signedSq hedges_sq hnot_vsq (fun hes k ↦ ?_) hw
      have hl := mkChain3_labels (-1 : ℚˣ) q⁻¹ q (q⁻¹ ^ 3) (q ^ 3)
      have hq_sq : q ∈ signedSqSub ℚ := inv_inv q ▸ Subgroup.inv_mem _ (hl.2.2.2.1 ▸ hes 0 1)
      fin_cases k <;> [exact hl.1.symm ▸ hneg; exact hl.2.1.symm ▸ hq_sq;
        exact hl.2.2.1.symm ▸ Subgroup.pow_mem _ hq_sq 3]
    · refine weyl_not_signedSq hedges_sq hnot_vsq (fun hes k ↦ ?_) hw
      have hl := mkChain3_labels q q⁻¹ (-1 : ℚˣ) r⁻¹ r
      have hq_sq : q ∈ signedSqSub ℚ := inv_inv q ▸ Subgroup.inv_mem _ (hl.2.2.2.1 ▸ hes 0 1)
      have hr_sq : r ∈ signedSqSub ℚ := inv_inv r ▸ Subgroup.inv_mem _ (hl.2.2.2.2.1 ▸ hes 1 2)
      fin_cases k <;>
        [exact hl.1.symm ▸ hq_sq; exact hl.2.1.symm ▸ hneg; exact hl.2.2.1.symm ▸ hr_sq]
    all_goals exact no_prim_rat (by decide) _ hp

end Witnesses
end GeneralizedDynkinDiagram
end Pillars
end PaperLib.NicholsAlgebra
