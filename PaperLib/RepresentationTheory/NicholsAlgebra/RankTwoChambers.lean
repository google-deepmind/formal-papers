module

public import PaperLib.RepresentationTheory.NicholsAlgebra.ArithmeticRootSystem

import PaperLib.RepresentationTheory.NicholsAlgebra.FiniteChamberArithmetic
import Mathlib.Tactic

/-!
# Rank-Two Table 1 Finite-Chamber Arithmeticity

This module proves under standard Lean axioms that every generalized Dynkin diagram in
Heckenberger's Table 1 (connected rank-2 classification) is arithmetic (`IsArithmetic`):

* the decoupled rank-2 diagram `[d₀]   [d₁]` (`e₀₁ = 1`, `d₀ ≠ 1`, `d₁ ≠ 1`);
* the infinite parametric families: Classical Types 1, 2, 3 (`q^2 ≠ 1`), Row 6 (`ξ ∈ R_3`,
  `q ≠ 1`, `q^3 ≠ 1`), and Row 11 (`G_2` type, `q^2 ≠ 1`, `q^3 ≠ 1`);
* Classical Type 4 (`q ∈ R_3`) and all nine sporadic cyclotomic rank-2 rows (Rows 8, 9, 10, 12, 13,
  14, 15, 16, and 17) in characteristic zero, certified via kernel-verified `SignedChamberSpec`
  tables.

## Main definitions

All results are stated directly on `NicholsAlgebra.GeneralizedDynkinDiagram.mkFin2` and
`NicholsAlgebra.GeneralizedDynkinDiagram.IsArithmetic`; no new public carriers are introduced
(all finite-chamber specifications and root tables are kept `private`).

## Main results

* `PaperLib.NicholsAlgebra.isArithmetic_mkFin2_one`
* `PaperLib.NicholsAlgebra.isArithmetic_tableA1Type1`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Type2`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Type3`
* `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row6`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row11`
* `PaperLib.NicholsAlgebra.isArithmetic_tableA1Type4`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row8`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row9`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row10`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row12`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row13`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row14`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row15`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row16`,
  `PaperLib.NicholsAlgebra.isArithmetic_tableA1Row17`

## References

* I. Heckenberger, *Rank 2 Nichols algebras with finite arithmetic root system*,
  Algebr. Represent. Theory **11** (2008), 115–132.
* I. Heckenberger, *Classification of arithmetic root systems*,
  Adv. Math. **220** (2009), 59–124, Table 1.
* Zhengtang Tan, Shouchuan Zhang, *Classification of quasi-affine Generalized Dynkin Diagrams
  with Rank 3 and Rank 2*, arXiv:2406.12867 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NicholsAlgebra

open _root_.NicholsAlgebra _root_.NicholsAlgebra.GeneralizedDynkinDiagram

/-! ### 1. Private helpers for rank-2 finite-chamber verification -/

private def pairsToFinset (ps : List (ℤ × ℤ)) : Finset (Fin 2 → ℤ) :=
  ps.toFinset.image fun p ↦ ![p.1, p.2]

private def stepPair (c : Fin 2 → ℤ) (i : Fin 2) (p : ℤ × ℤ) : ℤ × ℤ :=
  let dot := p.1 * c 0 + p.2 * c 1
  if i = 0 then (p.1 - dot, p.2) else (p.1, p.2 - dot)

private def isClosedPairs (C : ℕ) (cartan : Fin C → Fin 2 → Fin 2 → ℤ)
    (trans : Fin C → Fin 2 → Fin C) (ps : Fin C → List (ℤ × ℤ)) : Bool :=
  (List.finRange C).all fun t ↦
    (ps t).contains (1, 0) && (ps t).contains (0, 1) &&
    (List.finRange 2).all fun i ↦
      (ps (trans t i)).all fun p ↦
        (ps t).contains (stepPair (cartan t i) i p)

private lemma single_mem_pairsToFinset {C : ℕ} {cartan : Fin C → Fin 2 → Fin 2 → ℤ}
    {trans : Fin C → Fin 2 → Fin C} {ps : Fin C → List (ℤ × ℤ)}
    (hcl : isClosedPairs C cartan trans ps = true) (t : Fin C) (j : Fin 2) :
    (fun k : Fin 2 ↦ if k = j then (1 : ℤ) else 0) ∈ pairsToFinset (ps t) := by
  rw [isClosedPairs, List.all_eq_true] at hcl
  have ht := hcl t (List.mem_finRange t)
  simp only [Bool.and_eq_true, List.contains_iff_mem] at ht
  rw [pairsToFinset, Finset.mem_image]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · refine ⟨(1, 0), List.mem_toFinset.mpr ht.1.1, ?_⟩
    ext k; fin_cases k <;> rfl
  · refine ⟨(0, 1), List.mem_toFinset.mpr ht.1.2, ?_⟩
    ext k; fin_cases k <;> rfl

private lemma step_mem_pairsToFinset {C : ℕ} {cartan : Fin C → Fin 2 → Fin 2 → ℤ}
    {trans : Fin C → Fin 2 → Fin C} {ps : Fin C → List (ℤ × ℤ)}
    (hcl : isClosedPairs C cartan trans ps = true) (t : Fin C) (i : Fin 2)
    {v : Fin 2 → ℤ} (hv : v ∈ pairsToFinset (ps (trans t i))) :
    (fun k : Fin 2 ↦ v k - if k = i then ∑ a : Fin 2, v a * cartan t i a else 0) ∈
      pairsToFinset (ps t) := by
  rw [isClosedPairs, List.all_eq_true] at hcl
  have ht := hcl t (List.mem_finRange t)
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ht
  rw [pairsToFinset, Finset.mem_image] at hv ⊢
  rcases hv with ⟨p, hp, rfl⟩
  have hp_mem : p ∈ ps (trans t i) := List.mem_toFinset.mp hp
  have hstep := ht.2 i (List.mem_finRange i) p hp_mem
  refine ⟨stepPair (cartan t i) i p, List.mem_toFinset.mpr hstep, ?_⟩
  ext k
  fin_cases i <;> fin_cases k <;> simp [stepPair, Fin.sum_univ_two]

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma adm_mkFin2_aux {K : Type*} [Field K] (d₀ e₀₁ d₁ : Kˣ) {i j : Fin 2}
    (hij : i ≠ j) (m : ℕ) (hd : (mkFin2 d₀ e₀₁ d₁).vertexLabel i ≠ 1)
    (hz : ((mkFin2 d₀ e₀₁ d₁).vertexLabel i : K) ^ (m + 1) = 1 ∨
      ((mkFin2 d₀ e₀₁ d₁).vertexLabel i : K) ^ m * (e₀₁ : K) = 1)
    (hmin : ∀ s < m,
      ((mkFin2 d₀ e₀₁ d₁).vertexLabel i : K) ^ (s + 1) ≠ 1 ∧
      ((mkFin2 d₀ e₀₁ d₁).vertexLabel i : K) ^ s * (e₀₁ : K) ≠ 1) :
    IsAdmissibleAt (valMatrix (mkFin2 d₀ e₀₁ d₁).toUpperBraiding) i j ∧
      braidedCartanInt (valMatrix (mkFin2 d₀ e₀₁ d₁).toUpperBraiding) i j = -(m : ℤ) := by
  have hqii : valMatrix (mkFin2 d₀ e₀₁ d₁).toUpperBraiding i i ≠ 1 := by
    intro h1
    apply hd
    apply Units.ext
    simpa [valMatrix_apply, toUpperBraiding_apply_self] using h1
  have hdiag :
      valMatrix (mkFin2 d₀ e₀₁ d₁).toUpperBraiding i i =
        ((mkFin2 d₀ e₀₁ d₁).vertexLabel i : K) := by
    rw [valMatrix_apply, toUpperBraiding_apply_self]
  have hmut : mutualBraiding (valMatrix (mkFin2 d₀ e₀₁ d₁).toUpperBraiding) i j = (e₀₁ : K) := by
    rw [mutualBraiding_valMatrix, mutualBraiding_toUpperBraiding_of_ne _ hij]
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · rw [mkFin2_edgeLabel_zero_one]
    · rw [mkFin2_edgeLabel_one_zero]
    · exact absurd rfl hij
  refine isAdmissibleAt_and_braidedCartanInt_of_serreFactor hij ?_ ?_
  · rw [serreFactor_eq_zero_iff_pow_or_mul hqii m, hdiag, hmut]
    exact hz
  · intro s hs h0
    rw [serreFactor_eq_zero_iff_pow_or_mul hqii s, hdiag, hmut] at h0
    rcases h0 with h1 | h2
    · exact (hmin s hs).1 h1
    · exact (hmin s hs).2 h2

private lemma refl_mkFin2_zero {K : Type*} [CommRing K] (d₀ e₀₁ d₁ : Kˣ)
    {c : Fin 2 → ℤ} (hc : c 0 = 2) :
    ofBraiding (reflectBraiding 0 c (mkFin2 d₀ e₀₁ d₁).toUpperBraiding) =
      mkFin2 d₀ (d₀ ^ (2 * c 1) * e₀₁⁻¹) (d₁ * d₀ ^ (c 1 ^ 2) * e₀₁ ^ (-c 1)) := by
  rw [eq_mkFin2 (ofBraiding (reflectBraiding 0 c (mkFin2 d₀ e₀₁ d₁).toUpperBraiding)),
    ofBraiding_reflectBraiding_vertexLabel _ hc 0,
    ofBraiding_reflectBraiding_vertexLabel _ hc 1,
    ofBraiding_reflectBraiding_edgeLabel_of_ne _ hc (by decide : (0 : Fin 2) ≠ 1),
    ofBraiding_toUpperBraiding]
  simp

private lemma refl_mkFin2_one {K : Type*} [CommRing K] (d₀ e₀₁ d₁ : Kˣ)
    {c : Fin 2 → ℤ} (hc : c 1 = 2) :
    ofBraiding (reflectBraiding 1 c (mkFin2 d₀ e₀₁ d₁).toUpperBraiding) =
      mkFin2 (d₀ * d₁ ^ (c 0 ^ 2) * e₀₁ ^ (-c 0)) (d₁ ^ (2 * c 0) * e₀₁⁻¹) d₁ := by
  rw [eq_mkFin2 (ofBraiding (reflectBraiding 1 c (mkFin2 d₀ e₀₁ d₁).toUpperBraiding)),
    ofBraiding_reflectBraiding_vertexLabel _ hc 0,
    ofBraiding_reflectBraiding_vertexLabel _ hc 1,
    ofBraiding_reflectBraiding_edgeLabel_of_ne _ hc (by decide : (0 : Fin 2) ≠ 1),
    ofBraiding_toUpperBraiding]
  simp

private lemma ne_one_of_val_sq_ne_one {K : Type*} [CommRing K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : q ≠ 1 :=
  fun h ↦ hq2 (by rw [h, Units.val_one, one_pow])

private lemma val_ne_one_of_val_sq_ne_one {K : Type*} [CommRing K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : (q : K) ≠ 1 :=
  fun h ↦ hq2 (by rw [h, one_pow])

private lemma sq_ne_one_of_val_sq_ne_one {K : Type*} [CommRing K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : q ^ 2 ≠ 1 :=
  fun h ↦ hq2 (by simpa using congrArg Units.val h)

private lemma val_inv_pow_ne_one {K : Type*} [Field K] {q : Kˣ} {m : ℕ}
    (hm : (q : K) ^ m ≠ 1) : ((q⁻¹ : Kˣ) : K) ^ m ≠ 1 := by
  intro h
  apply hm
  have h1 : (q : K) ^ m * ((q⁻¹ : Kˣ) : K) ^ m = 1 := by
    rw [← mul_pow, Units.val_inv_eq_inv_val, mul_inv_cancel₀ q.ne_zero, one_pow]
  rwa [h, mul_one] at h1

private lemma neg_inv_ne_one_of_sq {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : (-q⁻¹ : Kˣ) ≠ 1 := by
  intro h
  apply val_inv_pow_ne_one hq2
  have hv : (-((q⁻¹ : Kˣ) : K)) = 1 := by simpa using congrArg Units.val h
  calc
    ((q⁻¹ : Kˣ) : K) ^ 2 = (-((q⁻¹ : Kˣ) : K)) ^ 2 := (neg_sq _).symm
    _ = 1 := by rw [hv, one_pow]

private lemma inv_pow_eq_pow {G : Type*} [Group G] {q : G} {M k r : ℕ}
    (hq : q ^ M = 1) (hkr : k + r = M) : q ^ r = q⁻¹ ^ k := by
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_add, add_comm, hkr, hq])

private lemma mkFin2_of_spec (C M : ℕ) (spec : SignedChamberSpec)
    (hcheck : spec.check 2 C M = true) {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) M) {d₀ e₀₁ d₁ : Kˣ}
    (h0 : (spec.getDiag 0 0).eval q = d₀)
    (h01 : (spec.getEdge 0 0 1).eval q = e₀₁)
    (h1 : (spec.getDiag 0 1).eval q = d₁)
    (hC : 0 < C := by decide) :
    (mkFin2 d₀ e₀₁ d₁).IsArithmetic := by
  have heq : spec.toGDD 2 C q ⟨0, hC⟩ = mkFin2 d₀ e₀₁ d₁ := by
    rw [eq_mkFin2 (spec.toGDD 2 C q ⟨0, hC⟩), SignedChamberSpec.toGDD_vertexLabel,
      SignedChamberSpec.toGDD_edgeLabel_of_lt 2 C spec q ⟨0, hC⟩ (by decide : (0 : Fin 2).val < 1),
      SignedChamberSpec.toGDD_vertexLabel]
    change mkFin2 ((spec.getDiag 0 0).eval q) ((spec.getEdge 0 0 1).eval q)
      ((spec.getDiag 0 1).eval q) = mkFin2 d₀ e₀₁ d₁
    rw [h0, h01, h1]
  rw [← heq]
  exact isArithmetic_of_signedChamberSpec 2 C M spec hcheck hq ⟨0, hC⟩

/-! ### 2. Decoupled rank-2 diagram and parametric Table 1 families -/

private def decoupledPairs : List (ℤ × ℤ) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

private def type1Pairs : List (ℤ × ℤ) :=
  [(-2, -1), (-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1), (2, 1)]

private def type3Pairs : List (ℤ × ℤ) :=
  [(-1, -2), (-1, -1), (-1, 0), (0, -1), (0, 1), (1, 0), (1, 1), (1, 2)]

private def row11Pairs : List (ℤ × ℤ) :=
  [(-3, -2), (-3, -1), (-2, -1), (-1, -1), (-1, 0), (0, -1),
   (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)]

/-- Any decoupled rank-2 generalized Dynkin diagram `mkFin2 d₀ 1 d₁` with `d₀ ≠ 1` and `d₁ ≠ 1`
is arithmetic under standard Lean axioms. -/
theorem isArithmetic_mkFin2_one {K : Type*} [Field K] {d₀ d₁ : Kˣ}
    (hd0 : d₀ ≠ 1) (hd1 : d₁ ≠ 1) : (mkFin2 d₀ 1 d₁).IsArithmetic := by
  let cartan : Fin 1 → Fin 2 → Fin 2 → ℤ := fun _ ↦ ![![2, 0], ![0, 2]]
  let trans : Fin 1 → Fin 2 → Fin 1 := fun _ _ ↦ 0
  have hcl : isClosedPairs 1 cartan trans (fun _ ↦ decoupledPairs) = true := by decide
  refine isArithmetic_of_finite_chamber (fun _ ↦ mkFin2 d₀ 1 d₁) cartan trans
    (fun _ ↦ pairsToFinset decoupledPairs) ?_ ?_ ?_ ?_
    (fun t j ↦ single_mem_pairsToFinset hcl t j)
    (fun t i _ hv ↦ step_mem_pairsToFinset hcl t i hv) 0
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> simp [hd0, hd1]
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> decide
  · intro t i j hij
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine adm_mkFin2_aux d₀ 1 d₁ hij 0 (by simpa using hd0) (Or.inr (by simp))
        (fun _ hs ↦ by omega)
    · refine adm_mkFin2_aux d₀ 1 d₁ hij 0 (by simpa using hd1) (Or.inr (by simp))
        (fun _ hs ↦ by omega)
    · exact absurd rfl hij
  · intro t i
    rcases fin_two_cases i with rfl | rfl
    · rw [refl_mkFin2_zero d₀ 1 d₁ rfl]
      congr 1 <;> simp [cartan]
    · rw [refl_mkFin2_one d₀ 1 d₁ rfl]
      congr 1 <;> simp [cartan]

/-- Classical Type 1 (`[q] —(q⁻²)— [q^2]`, `q^2 ≠ 1`) is arithmetic over any field `K` under
standard Lean axioms. -/
theorem isArithmetic_tableA1Type1 {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : (mkFin2 q (q⁻¹ ^ 2) (q ^ 2)).IsArithmetic := by
  have hq1 : q ≠ 1 := ne_one_of_val_sq_ne_one hq2
  have hqK1 : (q : K) ≠ 1 := val_ne_one_of_val_sq_ne_one hq2
  have hq2u : q ^ 2 ≠ 1 := sq_ne_one_of_val_sq_ne_one hq2
  have hqi2 : ((q⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := val_inv_pow_ne_one hq2
  let cartan : Fin 1 → Fin 2 → Fin 2 → ℤ := fun _ ↦ ![![2, -2], ![-1, 2]]
  let trans : Fin 1 → Fin 2 → Fin 1 := fun _ _ ↦ 0
  have hcl : isClosedPairs 1 cartan trans (fun _ ↦ type1Pairs) = true := by decide
  refine isArithmetic_of_finite_chamber (fun _ ↦ mkFin2 q (q⁻¹ ^ 2) (q ^ 2)) cartan trans
    (fun _ ↦ pairsToFinset type1Pairs) ?_ ?_ ?_ ?_
    (fun t j ↦ single_mem_pairsToFinset hcl t j)
    (fun t i _ hv ↦ step_mem_pairsToFinset hcl t i hv) 0
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> simp [hq1, hq2u]
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> decide
  · intro _ i j hij
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine adm_mkFin2_aux q (q⁻¹ ^ 2) (q ^ 2) hij 2 (by simpa using hq1) ?_ ?_
      · right
        simp [Units.val_inv_eq_inv_val]
      · intro s hs
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact ⟨by simpa using hqK1, by simpa [Units.val_pow_eq_pow_val] using hqi2⟩
        · refine ⟨by simpa using hq2, fun h ↦ hqK1 ?_⟩
          have h' : (q : K) * (q : K)⁻¹ ^ 2 = 1 := by
            simpa [Units.val_inv_eq_inv_val] using h
          field_simp at h'
          exact h'.symm
    · refine adm_mkFin2_aux q (q⁻¹ ^ 2) (q ^ 2) hij 1 (by simpa using hq2u) ?_ ?_
      · right
        simp [Units.val_inv_eq_inv_val]
      · intro s hs
        obtain rfl : s = 0 := by omega
        exact ⟨by simpa [Units.val_pow_eq_pow_val] using hq2,
          by simpa [Units.val_pow_eq_pow_val] using hqi2⟩
    · exact absurd rfl hij
  · intro _ i
    rcases fin_two_cases i with rfl | rfl
    · rw [refl_mkFin2_zero q (q⁻¹ ^ 2) (q ^ 2) rfl]
      have hc1 : cartan 0 0 1 = -2 := rfl
      rw [hc1]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)
    · rw [refl_mkFin2_one q (q⁻¹ ^ 2) (q ^ 2) rfl]
      have hc0 : cartan 0 1 0 = -1 := rfl
      rw [hc0]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)

/-- Classical Type 2 (`[q^2] —(q⁻²)— [q]`, `q^2 ≠ 1`) is arithmetic over any field `K` under
standard Lean axioms. -/
theorem isArithmetic_tableA1Type2 {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : (mkFin2 (q ^ 2) (q⁻¹ ^ 2) q).IsArithmetic :=
  (isIso_mkFin2_iff.mpr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).isArithmetic_iff.mpr
    (isArithmetic_tableA1Type1 hq2)

/-- Classical Type 3 (`[q⁻²] —(q²)— [-q⁻¹]`, `q^2 ≠ 1`) is arithmetic over any field `K` under
standard Lean axioms. -/
theorem isArithmetic_tableA1Type3 {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) : (mkFin2 (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)).IsArithmetic := by
  have hqi2 : ((q⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := val_inv_pow_ne_one hq2
  have hqi2u : q⁻¹ ^ 2 ≠ 1 := sq_ne_one_of_val_sq_ne_one hqi2
  have hneg1 : (-q⁻¹ : Kˣ) ≠ 1 := neg_inv_ne_one_of_sq hq2
  have hnegK1 : ((-q⁻¹ : Kˣ) : K) ≠ 1 := fun h ↦ hneg1 (Units.ext h)
  have hnegK2 : ((-q⁻¹ : Kˣ) : K) ^ 2 ≠ 1 := by
    simpa [Units.val_neg, neg_sq, Units.val_pow_eq_pow_val] using hqi2
  have hneg_q : ((-q⁻¹ : Kˣ) : K) * (q : K) ^ 2 ≠ 1 := by
    intro h
    apply hq2
    have hq_neg : (q : K) = -1 := by
      have h' : -(q : K) = 1 := by
        calc
          -(q : K) = -(((q⁻¹ : Kˣ) : K) * (q : K) ^ 2) := by
            rw [Units.val_inv_eq_inv_val, sq, ← mul_assoc, inv_mul_cancel₀ q.ne_zero, one_mul]
          _ = (-((q⁻¹ : Kˣ) : K)) * (q : K) ^ 2 := by ring
          _ = 1 := by simpa using h
      exact neg_eq_iff_eq_neg.mp h'
    rw [hq_neg, neg_one_sq]
  let cartan : Fin 1 → Fin 2 → Fin 2 → ℤ := fun _ ↦ ![![2, -1], ![-2, 2]]
  let trans : Fin 1 → Fin 2 → Fin 1 := fun _ _ ↦ 0
  have hcl : isClosedPairs 1 cartan trans (fun _ ↦ type3Pairs) = true := by decide
  refine isArithmetic_of_finite_chamber (fun _ ↦ mkFin2 (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹)) cartan trans
    (fun _ ↦ pairsToFinset type3Pairs) ?_ ?_ ?_ ?_
    (fun t j ↦ single_mem_pairsToFinset hcl t j)
    (fun t i _ hv ↦ step_mem_pairsToFinset hcl t i hv) 0
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> simp [sq_ne_one_of_val_sq_ne_one hq2, hneg1]
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> decide
  · intro _ i j hij
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine adm_mkFin2_aux (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹) hij 1 (by simpa using hqi2u) ?_ ?_
      · right
        simp [Units.val_inv_eq_inv_val]
      · intro s hs
        obtain rfl : s = 0 := by omega
        exact ⟨by simpa [Units.val_pow_eq_pow_val] using hqi2,
          by simpa [Units.val_pow_eq_pow_val] using hq2⟩
    · refine adm_mkFin2_aux (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹) hij 2 (by simpa using hneg1) ?_ ?_
      · right
        simp [Units.val_inv_eq_inv_val]
      · intro s hs
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact ⟨by simpa using hnegK1, by simpa [Units.val_pow_eq_pow_val] using hq2⟩
        · exact ⟨by simpa using hnegK2, by simpa [Units.val_pow_eq_pow_val] using hneg_q⟩
    · exact absurd rfl hij
  · intro _ i
    rcases fin_two_cases i with rfl | rfl
    · rw [refl_mkFin2_zero (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹) rfl]
      have hc1 : cartan 0 0 1 = -1 := rfl
      rw [hc1]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)
    · rw [refl_mkFin2_one (q⁻¹ ^ 2) (q ^ 2) (-q⁻¹) rfl]
      have hc0 : cartan 0 1 0 = -2 := rfl
      rw [hc0]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)

/-- Row 6 of Heckenberger's Table 1 (`[ξ] —(q⁻¹)— [q]` with `ξ ∈ R_3`, `q ≠ 1`, `q^3 ≠ 1`) is
arithmetic over an arbitrary field under standard Lean axioms. -/
theorem isArithmetic_tableA1Row6 {K : Type*} [Field K] {ξ q : Kˣ}
    (hξ : IsPrimitiveRoot (ξ : K) 3) (hq1 : q ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    (mkFin2 ξ q⁻¹ q).IsArithmetic := by
  have hξu3 : ξ ^ 3 = 1 := Units.ext (by simpa using hξ.pow_eq_one)
  have hξ1 : ξ ≠ 1 := fun h ↦ hξ.ne_one (by decide) (by simpa using congrArg Units.val h)
  have hξ2 : (ξ : K) ^ 2 ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hqK1 : (q : K) ≠ 1 := fun h ↦ hq1 (Units.ext h)
  have hqiK1 : ((q⁻¹ : Kˣ) : K) ≠ 1 := by
    rw [Units.val_inv_eq_inv_val, Ne, inv_eq_one]
    exact hqK1
  have hξq : ξ * q⁻¹ ≠ 1 := fun h ↦ hq3 <| by
    have hq_eq : q = ξ := (mul_inv_eq_one.mp h).symm
    rw [hq_eq]
    exact hξ.pow_eq_one
  have hξiq : ξ⁻¹ * q ≠ 1 := fun h ↦ hξq <| by
    have h' := congrArg (·⁻¹) h
    simpa [mul_comm] using h'
  have hξqK : ((ξ * q⁻¹ : Kˣ) : K) ≠ 1 := fun h ↦ hξq (Units.ext h)
  have hξiqK : ((ξ⁻¹ * q : Kˣ) : K) ≠ 1 := fun h ↦ hξiq (Units.ext h)
  let chamber : Fin 2 → GeneralizedDynkinDiagram (Fin 2) Kˣ :=
    ![mkFin2 ξ q⁻¹ q, mkFin2 ξ (ξ⁻¹ * q) (ξ * q⁻¹)]
  let cartan : Fin 2 → Fin 2 → Fin 2 → ℤ := fun _ ↦ ![![2, -2], ![-1, 2]]
  let trans : Fin 2 → Fin 2 → Fin 2 := ![![1, 0], ![0, 1]]
  have hcl : isClosedPairs 2 cartan trans (fun _ ↦ type1Pairs) = true := by decide
  refine isArithmetic_of_finite_chamber chamber cartan trans (fun _ ↦ pairsToFinset type1Pairs)
    ?_ ?_ ?_ ?_ (fun t j ↦ single_mem_pairsToFinset hcl t j)
    (fun t i _ hv ↦ step_mem_pairsToFinset hcl t i hv) 0
  · intro t i
    rcases fin_two_cases t with rfl | rfl <;> rcases fin_two_cases i with rfl | rfl <;>
      simp [chamber, hξ1, hq1, hξq]
  · intro t i
    rcases fin_two_cases t with rfl | rfl <;> rcases fin_two_cases i with rfl | rfl <;> decide
  · intro t i j hij
    rcases fin_two_cases t with rfl | rfl <;> rcases fin_two_cases i with rfl | rfl <;>
      rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine adm_mkFin2_aux ξ q⁻¹ q hij 2 (by simpa using hξ1)
        (Or.inl (by simpa using hξ.pow_eq_one)) ?_
      intro s hs
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact ⟨by simpa using hξ.ne_one (by decide), by simpa using hqiK1⟩
      · exact ⟨by simpa using hξ2, fun h ↦ hξqK (by simpa [Units.val_mul] using h)⟩
    · refine adm_mkFin2_aux ξ q⁻¹ q hij 1 (by simpa using hq1) ?_ ?_
      · right; simp [Units.val_inv_eq_inv_val]
      · intro s hs
        obtain rfl : s = 0 := by omega
        exact ⟨by simpa using hqK1, by simpa using hqiK1⟩
    · exact absurd rfl hij
    · exact absurd rfl hij
    · refine adm_mkFin2_aux ξ (ξ⁻¹ * q) (ξ * q⁻¹) hij 2 (by simpa using hξ1)
        (Or.inl (by simpa using hξ.pow_eq_one)) ?_
      intro s hs
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
      · exact ⟨by simpa using hξ.ne_one (by decide), by simpa using hξiqK⟩
      · refine ⟨by simpa using hξ2, fun h ↦ hqK1 ?_⟩
        simpa [Units.val_mul, Units.val_inv_eq_inv_val, ← mul_assoc,
          mul_inv_cancel₀ ξ.ne_zero] using h
    · refine adm_mkFin2_aux ξ (ξ⁻¹ * q) (ξ * q⁻¹) hij 1 (by simpa using hξq) ?_ ?_
      · right
        simp only [mkFin2_vertexLabel_one, pow_one, ← Units.val_mul]
        have hmul : (ξ * q⁻¹) * (ξ⁻¹ * q) = 1 := Units.ext (by push_cast; field_simp)
        rw [hmul, Units.val_one]
      · intro s hs
        obtain rfl : s = 0 := by omega
        exact ⟨by simpa using hξqK, by simpa using hξiqK⟩
    · exact absurd rfl hij
  · intro t i
    rcases fin_two_cases t with rfl | rfl <;> rcases fin_two_cases i with rfl | rfl
    · dsimp [chamber, trans]
      rw [refl_mkFin2_zero ξ q⁻¹ q rfl]
      have hc1 : cartan 0 0 1 = -2 := rfl
      rw [hc1]
      congr 1
      · calc
          ξ ^ (2 * (-2 : ℤ)) * (q⁻¹)⁻¹ = (ξ ^ 3)⁻¹ * (ξ⁻¹ * q) :=
            Units.ext (by push_cast; field_simp)
          _ = ξ⁻¹ * q := by rw [hξu3, inv_one, one_mul]
      · calc
          q * ξ ^ ((-2 : ℤ) ^ 2) * (q⁻¹) ^ (-(-2 : ℤ)) = (ξ ^ 3) * (ξ * q⁻¹) :=
            Units.ext (by push_cast; field_simp)
          _ = ξ * q⁻¹ := by rw [hξu3, one_mul]
    · dsimp [chamber, trans]
      rw [refl_mkFin2_one ξ q⁻¹ q rfl]
      have hc0 : cartan 0 1 0 = -1 := rfl
      rw [hc0]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)
    · dsimp [chamber, trans]
      rw [refl_mkFin2_zero ξ (ξ⁻¹ * q) (ξ * q⁻¹) rfl]
      have hc1 : cartan 1 0 1 = -2 := rfl
      rw [hc1]
      congr 1
      · calc
          ξ ^ (2 * (-2 : ℤ)) * (ξ⁻¹ * q)⁻¹ = (ξ ^ 3)⁻¹ * q⁻¹ :=
            Units.ext (by push_cast; field_simp)
          _ = q⁻¹ := by rw [hξu3, inv_one, one_mul]
      · calc
          (ξ * q⁻¹) * ξ ^ ((-2 : ℤ) ^ 2) * (ξ⁻¹ * q) ^ (-(-2 : ℤ)) = ξ ^ 3 * q :=
            Units.ext (by push_cast; field_simp)
          _ = q := by rw [hξu3, one_mul]
    · dsimp [chamber, trans]
      rw [refl_mkFin2_one ξ (ξ⁻¹ * q) (ξ * q⁻¹) rfl]
      have hc0 : cartan 1 1 0 = -1 := rfl
      rw [hc0]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)

/-- Row 11 of Heckenberger's Table 1 (`G_2` type: `[q] —(q⁻³)— [q^3]`, `q^2 ≠ 1`, `q^3 ≠ 1`) is
arithmetic over any field `K` under standard Lean axioms. -/
theorem isArithmetic_tableA1Row11 {K : Type*} [Field K] {q : Kˣ}
    (hq2 : (q : K) ^ 2 ≠ 1) (hq3 : (q : K) ^ 3 ≠ 1) :
    (mkFin2 q (q⁻¹ ^ 3) (q ^ 3)).IsArithmetic := by
  have hq1 : q ≠ 1 := ne_one_of_val_sq_ne_one hq2
  have hqK1 : (q : K) ≠ 1 := val_ne_one_of_val_sq_ne_one hq2
  have hq3u : q ^ 3 ≠ 1 := fun h ↦ hq3 (by simpa using congrArg Units.val h)
  have hqi3 : ((q⁻¹ : Kˣ) : K) ^ 3 ≠ 1 := val_inv_pow_ne_one hq3
  let cartan : Fin 1 → Fin 2 → Fin 2 → ℤ := fun _ ↦ ![![2, -3], ![-1, 2]]
  let trans : Fin 1 → Fin 2 → Fin 1 := fun _ _ ↦ 0
  have hcl : isClosedPairs 1 cartan trans (fun _ ↦ row11Pairs) = true := by decide
  refine isArithmetic_of_finite_chamber (fun _ ↦ mkFin2 q (q⁻¹ ^ 3) (q ^ 3)) cartan trans
    (fun _ ↦ pairsToFinset row11Pairs) ?_ ?_ ?_ ?_
    (fun t j ↦ single_mem_pairsToFinset hcl t j)
    (fun t i _ hv ↦ step_mem_pairsToFinset hcl t i hv) 0
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> simp [hq1, hq3u]
  · intro _ i
    rcases fin_two_cases i with rfl | rfl <;> decide
  · intro _ i j hij
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hij
    · refine adm_mkFin2_aux q (q⁻¹ ^ 3) (q ^ 3) hij 3 (by simpa using hq1) ?_ ?_
      · right
        simp [Units.val_inv_eq_inv_val]
      · intro s hs
        rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
        · exact ⟨by simpa using hqK1, by simpa [Units.val_pow_eq_pow_val] using hqi3⟩
        · refine ⟨by simpa using hq2, fun h ↦ hq2 ?_⟩
          have h' : (q : K) * (q : K)⁻¹ ^ 3 = 1 := by
            simpa [Units.val_inv_eq_inv_val] using h
          field_simp at h'
          exact h'.symm
        · refine ⟨by simpa using hq3, fun h ↦ hqK1 ?_⟩
          have h' : (q : K) ^ 2 * (q : K)⁻¹ ^ 3 = 1 := by
            simpa [Units.val_inv_eq_inv_val] using h
          field_simp at h'
          exact h'.symm
    · refine adm_mkFin2_aux q (q⁻¹ ^ 3) (q ^ 3) hij 1 (by simpa using hq3u) ?_ ?_
      · right
        simp [Units.val_inv_eq_inv_val]
      · intro s hs
        obtain rfl : s = 0 := by omega
        exact ⟨by simpa [Units.val_pow_eq_pow_val] using hq3,
          by simpa [Units.val_pow_eq_pow_val] using hqi3⟩
    · exact absurd rfl hij
  · intro _ i
    rcases fin_two_cases i with rfl | rfl
    · rw [refl_mkFin2_zero q (q⁻¹ ^ 3) (q ^ 3) rfl]
      have hc1 : cartan 0 0 1 = -3 := rfl
      rw [hc1]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)
    · rw [refl_mkFin2_one q (q⁻¹ ^ 3) (q ^ 3) rfl]
      have hc0 : cartan 0 1 0 = -1 := rfl
      rw [hc0]
      congr 1 <;> exact Units.ext (by push_cast; field_simp)

/-! ### 3. Cyclotomic rank-2 chamber specifications (Classical Type 4 and sporadic Rows 8–17) -/

private def r2Type4Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 2⟩, ⟨false, 1⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨true, 1⟩], [⟨true, 1⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -1], [-2, 2]],
  ]
  transTbl := [
    [0, 0],
  ]
  rootsTbl := [
    [[-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1], [1, 0],
     [1, 1], [1, 2]],
  ]

private def r2Row8Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 10⟩, ⟨true, 2⟩],
    [⟨false, 4⟩, ⟨false, 6⟩],
    [⟨false, 6⟩, ⟨false, 8⟩],
    [⟨false, 9⟩, ⟨false, 6⟩],
    [⟨false, 6⟩, ⟨false, 9⟩],
    [⟨false, 9⟩, ⟨false, 6⟩],
    [⟨false, 6⟩, ⟨false, 9⟩],
    [⟨false, 8⟩, ⟨false, 6⟩],
    [⟨false, 6⟩, ⟨false, 4⟩],
    [⟨false, 8⟩, ⟨false, 4⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨true, 3⟩], [⟨true, 3⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 11⟩], [⟨false, 11⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 7⟩], [⟨false, 7⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 1⟩], [⟨false, 1⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 5⟩], [⟨false, 5⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 5⟩], [⟨false, 5⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 1⟩], [⟨false, 1⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 7⟩], [⟨false, 7⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 11⟩], [⟨false, 11⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 9⟩], [⟨false, 9⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -2], [-2, 2]],
    [[2, -2], [-1, 2]],
    [[2, -1], [-2, 2]],
    [[2, -3], [-1, 2]],
    [[2, -1], [-3, 2]],
    [[2, -3], [-1, 2]],
    [[2, -1], [-3, 2]],
    [[2, -2], [-1, 2]],
    [[2, -1], [-2, 2]],
    [[2, -2], [-2, 2]],
  ]
  transTbl := [
    [1, 2],
    [0, 3],
    [4, 0],
    [5, 1],
    [2, 6],
    [3, 7],
    [8, 4],
    [9, 5],
    [6, 9],
    [7, 8],
  ]
  rootsTbl := [
    [[-2, -1], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [2, 1]],
    [[-3, -2], [-2, -1], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [2, 1], [3, 2]],
    [[-2, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [2, 3]],
    [[-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [2, 1], [3, 1]],
    [[-1, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [1, 3]],
    [[-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [2, 1], [3, 1]],
    [[-1, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [1, 3]],
    [[-3, -2], [-2, -1], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [2, 1], [3, 2]],
    [[-2, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [2, 3]],
    [[-2, -1], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [2, 1]],
  ]

private def r2Row9Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 2⟩, ⟨true, 2⟩],
    [⟨false, 8⟩, ⟨false, 6⟩],
    [⟨false, 6⟩, ⟨false, 8⟩],
    [⟨false, 5⟩, ⟨false, 6⟩],
    [⟨false, 6⟩, ⟨false, 5⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨false, 1⟩], [⟨false, 1⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 3⟩], [⟨false, 3⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 3⟩], [⟨false, 3⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 9⟩], [⟨false, 9⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 9⟩], [⟨false, 9⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -2], [-2, 2]],
    [[2, -2], [-1, 2]],
    [[2, -1], [-2, 2]],
    [[2, -3], [-1, 2]],
    [[2, -1], [-3, 2]],
  ]
  transTbl := [
    [1, 2],
    [0, 3],
    [4, 0],
    [3, 1],
    [2, 4],
  ]
  rootsTbl := [
    [[-2, -1], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [2, 1]],
    [[-3, -2], [-2, -1], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [2, 1], [3, 2]],
    [[-2, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [2, 3]],
    [[-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [2, 1], [3, 1]],
    [[-1, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1], [0, 1],
     [1, 0], [1, 1], [1, 2], [1, 3]],
  ]

private def r2Row10Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 1⟩, ⟨false, 3⟩],
    [⟨true, 0⟩, ⟨false, 3⟩],
    [⟨true, 0⟩, ⟨true, 2⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨false, 7⟩], [⟨false, 7⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 8⟩], [⟨false, 8⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 1⟩], [⟨false, 1⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -2], [-2, 2]],
    [[2, -1], [-2, 2]],
    [[2, -1], [-4, 2]],
  ]
  transTbl := [
    [0, 1],
    [2, 0],
    [1, 2],
  ]
  rootsTbl := [
    [[-3, -2], [-2, -1], [-1, -2], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [1, 2], [2, 1], [3, 2]],
    [[-3, -4], [-2, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [1, 2], [2, 3], [3, 4]],
    [[-1, -4], [-1, -3], [-1, -2], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [1, 2], [1, 3], [1, 4]],
  ]

private def r2Row12Spec : SignedChamberSpec where
  diagTbl := [
    [⟨false, 2⟩, ⟨false, 7⟩],
    [⟨false, 2⟩, ⟨false, 4⟩],
    [⟨false, 1⟩, ⟨false, 4⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨false, 1⟩], [⟨false, 1⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 3⟩], [⟨false, 3⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 5⟩], [⟨false, 5⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -3], [-1, 2]],
    [[2, -3], [-1, 2]],
    [[2, -3], [-1, 2]],
  ]
  transTbl := [
    [1, 0],
    [0, 2],
    [2, 1],
  ]
  rootsTbl := [
    [[-3, -2], [-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [2, 1], [3, 1], [3, 2]],
    [[-3, -2], [-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [2, 1], [3, 1], [3, 2]],
    [[-3, -2], [-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [2, 1], [3, 1], [3, 2]],
  ]

private def r2Row13Spec : SignedChamberSpec where
  diagTbl := [
    [⟨false, 6⟩, ⟨true, 20⟩],
    [⟨false, 6⟩, ⟨false, 23⟩],
    [⟨false, 12⟩, ⟨false, 8⟩],
    [⟨false, 12⟩, ⟨false, 1⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨true, 23⟩], [⟨true, 23⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 1⟩], [⟨false, 1⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 5⟩], [⟨false, 5⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 19⟩], [⟨false, 19⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -3], [-2, 2]],
    [[2, -3], [-1, 2]],
    [[2, -1], [-2, 2]],
    [[2, -1], [-5, 2]],
  ]
  transTbl := [
    [1, 2],
    [0, 1],
    [3, 0],
    [2, 3],
  ]
  rootsTbl := [
    [[-4, -3], [-3, -2], [-3, -1], [-2, -1], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [2, 1], [3, 1], [3, 2], [4, 3]],
    [[-5, -3], [-5, -2], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [5, 2], [5, 3]],
    [[-4, -5], [-3, -5], [-3, -4], [-2, -3], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [2, 3], [3, 4], [3, 5], [4, 5]],
    [[-2, -5], [-1, -5], [-1, -4], [-1, -3], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [1, 3], [1, 4], [1, 5], [2, 5]],
  ]

private def r2Row14Spec : SignedChamberSpec where
  diagTbl := [
    [⟨false, 1⟩, ⟨true, 0⟩],
    [⟨true, 3⟩, ⟨true, 0⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨false, 2⟩], [⟨false, 2⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 3⟩], [⟨false, 3⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -3], [-1, 2]],
    [[2, -4], [-1, 2]],
  ]
  transTbl := [
    [0, 1],
    [1, 0],
  ]
  rootsTbl := [
    [[-5, -3], [-4, -3], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [4, 3], [5, 3]],
    [[-5, -2], [-4, -1], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [4, 1], [5, 2]],
  ]

private def r2Row15Spec : SignedChamberSpec where
  diagTbl := [
    [⟨false, 1⟩, ⟨true, 0⟩],
    [⟨false, 8⟩, ⟨false, 10⟩],
    [⟨false, 8⟩, ⟨false, 10⟩],
    [⟨false, 11⟩, ⟨false, 10⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨false, 17⟩], [⟨false, 17⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 3⟩], [⟨false, 3⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 13⟩], [⟨false, 13⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨false, 7⟩], [⟨false, 7⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -3], [-1, 2]],
    [[2, -4], [-1, 2]],
    [[2, -4], [-1, 2]],
    [[2, -3], [-1, 2]],
  ]
  transTbl := [
    [0, 1],
    [2, 0],
    [1, 3],
    [3, 2],
  ]
  rootsTbl := [
    [[-5, -3], [-4, -3], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [4, 3], [5, 3]],
    [[-5, -2], [-4, -1], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [4, 1], [5, 2]],
    [[-5, -2], [-4, -1], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [4, 1], [5, 2]],
    [[-5, -3], [-4, -3], [-3, -2], [-3, -1], [-2, -1], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [2, 1],
     [3, 1], [3, 2], [4, 3], [5, 3]],
  ]

private def r2Row16Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 1⟩, ⟨false, 5⟩],
    [⟨true, 0⟩, ⟨false, 5⟩],
    [⟨true, 0⟩, ⟨false, 3⟩],
    [⟨true, 11⟩, ⟨false, 3⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨true, 12⟩], [⟨true, 12⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨true, 13⟩], [⟨true, 13⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨true, 2⟩], [⟨true, 2⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨true, 4⟩], [⟨true, 4⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -3], [-2, 2]],
    [[2, -1], [-2, 2]],
    [[2, -1], [-4, 2]],
    [[2, -1], [-4, 2]],
  ]
  transTbl := [
    [0, 1],
    [2, 0],
    [1, 3],
    [3, 2],
  ]
  rootsTbl := [
    [[-5, -2], [-3, -2], [-3, -1], [-2, -1], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [2, 1], [3, 1], [3, 2], [5, 2]],
    [[-5, -8], [-3, -5], [-3, -4], [-2, -3], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [2, 3], [3, 4], [3, 5], [5, 8]],
    [[-3, -8], [-2, -5], [-1, -4], [-1, -3], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [1, 3], [1, 4], [2, 5], [3, 8]],
    [[-3, -4], [-2, -3], [-1, -4], [-1, -3], [-1, -2], [-1, -1],
     [-1, 0], [0, -1], [0, 1], [1, 0], [1, 1], [1, 2],
     [1, 3], [1, 4], [2, 3], [3, 4]],
  ]

private def r2Row17Spec : SignedChamberSpec where
  diagTbl := [
    [⟨true, 1⟩, ⟨true, 0⟩],
    [⟨true, 5⟩, ⟨true, 0⟩],
  ]
  edgeTbl := [
    [[⟨false, 0⟩, ⟨true, 4⟩], [⟨true, 4⟩, ⟨false, 0⟩]],
    [[⟨false, 0⟩, ⟨true, 3⟩], [⟨true, 3⟩, ⟨false, 0⟩]],
  ]
  cartanTbl := [
    [[2, -3], [-1, 2]],
    [[2, -5], [-1, 2]],
  ]
  transTbl := [
    [0, 1],
    [1, 0],
  ]
  rootsTbl := [
    [[-8, -5], [-7, -5], [-7, -4], [-5, -4], [-5, -3], [-4, -3],
     [-3, -2], [-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [2, 1], [3, 1], [3, 2],
     [4, 3], [5, 3], [5, 4], [7, 4], [7, 5], [8, 5]],
    [[-8, -3], [-7, -3], [-7, -2], [-5, -2], [-5, -1], [-4, -1],
     [-3, -2], [-3, -1], [-2, -1], [-1, -1], [-1, 0], [0, -1],
     [0, 1], [1, 0], [1, 1], [2, 1], [3, 1], [3, 2],
     [4, 1], [5, 1], [5, 2], [7, 2], [7, 3], [8, 3]],
  ]

/-- Classical Type 4 (`[-q⁻¹] —(-q)— [q]` with `q ∈ R_3`) is arithmetic in characteristic zero
under standard Lean axioms. -/
theorem isArithmetic_tableA1Type4 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 3) : (mkFin2 (-q⁻¹) (-q) q).IsArithmetic := by
  have hpow : q ^ 3 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 1 3 r2Type4Spec (by decide) hq ?_ ?_ ?_
  · change (-1 : Kˣ) * q ^ 2 = -q⁻¹
    rw [inv_pow_eq_pow hpow (by decide : 1 + 2 = 3), pow_one, neg_one_mul]
  · change (-1 : Kˣ) * q ^ 1 = -q
    simp
  · change (1 : Kˣ) * q ^ 1 = q
    simp

/-- Row 8 of Heckenberger's Table 1 (`[-q⁻²] —(-q³)— [-q²]`, `q ∈ R_{12}`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row8 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 12) :
    (mkFin2 (-q⁻¹ ^ 2) (-q ^ 3) (-q ^ 2)).IsArithmetic := by
  have hpow : q ^ 12 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 10 12 r2Row8Spec (by decide) hq ?_ ?_ ?_
  · change (-1 : Kˣ) * q ^ 10 = -q⁻¹ ^ 2
    rw [inv_pow_eq_pow hpow (by decide : 2 + 10 = 12), neg_one_mul]
  · change (-1 : Kˣ) * q ^ 3 = -q ^ 3
    simp
  · change (-1 : Kˣ) * q ^ 2 = -q ^ 2
    simp

/-- Row 9 of Heckenberger's Table 1 (`[-q²] —(q)— [-q²]`, `q ∈ R_{12}`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row9 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 12) :
    (mkFin2 (-q ^ 2) q (-q ^ 2)).IsArithmetic := by
  refine mkFin2_of_spec 5 12 r2Row9Spec (by decide) hq ?_ ?_ ?_
  · change (-1 : Kˣ) * q ^ 2 = -q ^ 2
    simp
  · change (1 : Kˣ) * q ^ 1 = q
    simp
  · change (-1 : Kˣ) * q ^ 2 = -q ^ 2
    simp

/-- Row 10 of Heckenberger's Table 1 (`[-q] —(q⁻²)— [q³]`, `q ∈ R_9`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row10 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 9) :
    (mkFin2 (-q) (q⁻¹ ^ 2) (q ^ 3)).IsArithmetic := by
  have hpow : q ^ 9 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 3 9 r2Row10Spec (by decide) hq ?_ ?_ ?_
  · change (-1 : Kˣ) * q ^ 1 = -q
    simp
  · change (1 : Kˣ) * q ^ 7 = q⁻¹ ^ 2
    rw [inv_pow_eq_pow hpow (by decide : 2 + 7 = 9), one_mul]
  · change (1 : Kˣ) * q ^ 3 = q ^ 3
    simp

/-- Row 12 of Heckenberger's Table 1 (`[q²] —(q)— [q⁻¹]`, `q ∈ R_8`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row12 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 8) :
    (mkFin2 (q ^ 2) q q⁻¹).IsArithmetic := by
  have hpow : q ^ 8 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 3 8 r2Row12Spec (by decide) hq ?_ ?_ ?_
  · change (1 : Kˣ) * q ^ 2 = q ^ 2
    simp
  · change (1 : Kˣ) * q ^ 1 = q
    simp
  · change (1 : Kˣ) * q ^ 7 = q⁻¹
    rw [inv_pow_eq_pow hpow (by decide : 1 + 7 = 8), pow_one, one_mul]

/-- Row 13 of Heckenberger's Table 1 (`[q⁶] —(-q⁻¹)— [-q⁻⁴]`, `q ∈ R_{24}`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row13 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 24) :
    (mkFin2 (q ^ 6) (-q⁻¹) (-q⁻¹ ^ 4)).IsArithmetic := by
  have hpow : q ^ 24 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 4 24 r2Row13Spec (by decide) hq ?_ ?_ ?_
  · change (1 : Kˣ) * q ^ 6 = q ^ 6
    simp
  · change (-1 : Kˣ) * q ^ 23 = -q⁻¹
    rw [inv_pow_eq_pow hpow (by decide : 1 + 23 = 24), pow_one, neg_one_mul]
  · change (-1 : Kˣ) * q ^ 20 = -q⁻¹ ^ 4
    rw [inv_pow_eq_pow hpow (by decide : 4 + 20 = 24), neg_one_mul]

/-- Row 14 of Heckenberger's Table 1 (`[q] —(q²)— [-1]`, `q ∈ R_5`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row14 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 5) :
    (mkFin2 q (q ^ 2) (-1)).IsArithmetic := by
  refine mkFin2_of_spec 2 5 r2Row14Spec (by decide) hq ?_ ?_ ?_
  · change (1 : Kˣ) * q ^ 1 = q
    simp
  · change (1 : Kˣ) * q ^ 2 = q ^ 2
    simp
  · change (-1 : Kˣ) * q ^ 0 = -1
    simp

/-- Row 15 of Heckenberger's Table 1 (`[q] —(q⁻³)— [-1]`, `q ∈ R_{20}`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row15 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 20) :
    (mkFin2 q (q⁻¹ ^ 3) (-1)).IsArithmetic := by
  have hpow : q ^ 20 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 4 20 r2Row15Spec (by decide) hq ?_ ?_ ?_
  · change (1 : Kˣ) * q ^ 1 = q
    simp
  · change (1 : Kˣ) * q ^ 17 = q⁻¹ ^ 3
    rw [inv_pow_eq_pow hpow (by decide : 3 + 17 = 20), one_mul]
  · change (-1 : Kˣ) * q ^ 0 = -1
    simp

/-- Row 16 of Heckenberger's Table 1 (`[-q] —(-q⁻³)— [q⁵]`, `q ∈ R_{15}`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row16 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 15) :
    (mkFin2 (-q) (-q⁻¹ ^ 3) (q ^ 5)).IsArithmetic := by
  have hpow : q ^ 15 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 4 15 r2Row16Spec (by decide) hq ?_ ?_ ?_
  · change (-1 : Kˣ) * q ^ 1 = -q
    simp
  · change (-1 : Kˣ) * q ^ 12 = -q⁻¹ ^ 3
    rw [inv_pow_eq_pow hpow (by decide : 3 + 12 = 15), neg_one_mul]
  · change (1 : Kˣ) * q ^ 5 = q ^ 5
    simp

/-- Row 17 of Heckenberger's Table 1 (`[-q] —(-q⁻³)— [-1]`, `q ∈ R_7`) is arithmetic in
characteristic zero under standard Lean axioms. -/
theorem isArithmetic_tableA1Row17 {K : Type*} [Field K] [CharZero K] {q : Kˣ}
    (hq : IsPrimitiveRoot (q : K) 7) :
    (mkFin2 (-q) (-q⁻¹ ^ 3) (-1)).IsArithmetic := by
  have hpow : q ^ 7 = 1 := Units.ext (by simpa using hq.pow_eq_one)
  refine mkFin2_of_spec 2 7 r2Row17Spec (by decide) hq ?_ ?_ ?_
  · change (-1 : Kˣ) * q ^ 1 = -q
    simp
  · change (-1 : Kˣ) * q ^ 4 = -q⁻¹ ^ 3
    rw [inv_pow_eq_pow hpow (by decide : 3 + 4 = 7), neg_one_mul]
  · change (-1 : Kˣ) * q ^ 0 = -1
    simp

example :
    let u2 : ℚˣ := Units.mk0 2 (by decide)
    (mkFin2 u2 (u2⁻¹ ^ 3) (u2 ^ 3)).IsArithmetic := by
  intro u2
  exact isArithmetic_tableA1Row11 (q := u2) (by norm_num [u2]) (by norm_num [u2])

end PaperLib.NicholsAlgebra
