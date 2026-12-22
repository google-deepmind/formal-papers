/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Open-Cube Compactification and 1D Slice-Boundary Induction for `ℝ_{rexp}`

Unnests `Real.rexpUnaryFun` from `IsTermFun Real.rexpFunctionFamily` and
`IsQFDefinableIn Real.rexpFunctionFamily`, clears rational denominators along the homeomorphism
`v ↦ v / (1 - v²)` (`Real.cubeToReal`) to represent any existentially `rexp`-definable set on
`(-1, 1)^n` as a finite union of projections of basic exponential open-cube sets
(`Real.exists_fin_basicExpOpenCube_of_isExistentialDefinableIn_rexp`), and proves the 1D
slice-boundary criterion (`Real.isExistentialDefinableIn_rexp_compl_of_openCube_frontier`).

## Main declarations

* `Real.exists_fin_basicExpOpenCube_of_isExistentialDefinableIn_rexp`: single-branch open-cube
  compactification of any existentially `rexp`-definable set.
* `Real.isExistentialDefinableIn_rexp_compl_of_openCube_frontier`: reduction of complement closure
  for `IsExistentialDefinableIn Real.rexpFunctionFamily` to uniformly finite existential capture
  of 1D slice frontiers of basic open-cube exponential sets.
-/

@[expose] public section

open Filter Set Topology

namespace Real

open FirstOrder.Language

/-! ### Section 1: Denominator Clearing and Unnesting for `Real.rexpFunctionFamily` -/

/-- Polynomial denominator clearing under `xᵢ = vᵢ / (1 - vᵢ²)`. -/
private noncomputable def clearCubeDenom {N : ℕ} {α : Type*}
    (P : MvPolynomial (Fin N ⊕ α) ℝ) : MvPolynomial (Fin N ⊕ α) ℝ :=
  ∑ m ∈ P.support,
    MvPolynomial.monomial m (P.coeff m) *
      ∏ i : Fin N, (1 - MvPolynomial.X (Sum.inl i) ^ 2) ^ (P.totalDegree - m (Sum.inl i))

private lemma eval_clearCubeDenom {N : ℕ} {α : Type*} (P : MvPolynomial (Fin N ⊕ α) ℝ)
    (v : Fin N → ℝ) (hv : v ∈ wOpenCube N) (y : α → ℝ) :
    MvPolynomial.eval (Sum.elim v y) (clearCubeDenom P) =
      (∏ i : Fin N, (1 - (v i) ^ 2) ^ P.totalDegree) *
        MvPolynomial.eval (Sum.elim (cubeToRealVec v) y) P := by
  classical
  have h1 : ∀ m ∈ P.support,
      MvPolynomial.eval (Sum.elim v y)
        (MvPolynomial.monomial m (P.coeff m) *
          ∏ i : Fin N, (1 - MvPolynomial.X (Sum.inl i) ^ 2) ^ (P.totalDegree - m (Sum.inl i))) =
      (∏ i : Fin N, (1 - (v i) ^ 2) ^ P.totalDegree) *
        MvPolynomial.eval (Sum.elim (cubeToRealVec v) y) (MvPolynomial.monomial m (P.coeff m)) := by
    intro m hm
    rw [map_mul, map_prod, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hm_le : ∀ i : Fin N, m (Sum.inl i) ≤ P.totalDegree := fun i ↦ by
      have hle : m (Sum.inl i) ≤ m.sum (fun _ k ↦ k) := by
        by_cases hi : Sum.inl i ∈ m.support
        · exact Finset.single_le_sum (f := fun s ↦ m s) (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      exact hle.trans (MvPolynomial.le_totalDegree hm)
    let w : Fin N ⊕ α → ℝ := Sum.elim (fun i ↦ 1 - (v i) ^ 2) (fun _ ↦ 1)
    have hprod_w : m.prod (fun s k ↦ (w s) ^ k) =
        ∏ i : Fin N, (1 - (v i) ^ 2) ^ m (Sum.inl i) := by
      let S_inl : Finset (Fin N ⊕ α) := Finset.univ.image (Sum.inl : Fin N → Fin N ⊕ α)
      rw [Finsupp.prod]
      have heq1 : ∏ s ∈ m.support, w s ^ m s = ∏ s ∈ (m.support ∪ S_inl), w s ^ m s := by
        refine Finset.prod_subset (Finset.subset_union_left (s₁ := m.support) (s₂ := S_inl))
          fun s _ hs ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
      rw [heq1]
      have heq2 : ∏ s ∈ (m.support ∪ S_inl), w s ^ m s = ∏ s ∈ S_inl, w s ^ m s := by
        refine (Finset.prod_subset (Finset.subset_union_right (s₁ := m.support) (s₂ := S_inl))
          fun s _ hs2 ↦ ?_).symm
        rcases s with i | a
        · exact (hs2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim
        · simp [w]
      rw [heq2, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      rfl
    have hprod_mul : m.prod (fun s k ↦ (Sum.elim (cubeToRealVec v) y s) ^ k) *
        m.prod (fun s k ↦ (w s) ^ k) =
        m.prod (fun s k ↦ (Sum.elim v y s) ^ k) := by
      rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [← mul_pow]
      congr 1
      rcases s with i | a
      · simp only [Sum.elim_inl, cubeToRealVec_apply, w, cubeToReal_def]
        have hi := mem_wUnitCube_iff.mp hv i
        exact div_mul_cancel₀ (v i) (by nlinarith [hi.1, hi.2] : 1 - (v i) ^ 2 ≠ 0)
      · simp [w]
    have hpow_comb : (∏ i : Fin N, (1 - (v i) ^ 2) ^ m (Sum.inl i)) *
        (∏ i : Fin N, (1 - (v i) ^ 2) ^ (P.totalDegree - m (Sum.inl i))) =
        ∏ i : Fin N, (1 - (v i) ^ 2) ^ P.totalDegree := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add, Nat.add_sub_of_le (hm_le i)]
    have hterm : ∏ i : Fin N, MvPolynomial.eval (Sum.elim v y)
        ((1 - MvPolynomial.X (Sum.inl i) ^ 2) ^ (P.totalDegree - m (Sum.inl i))) =
        ∏ i : Fin N, (1 - (v i) ^ 2) ^ (P.totalDegree - m (Sum.inl i)) :=
      Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hterm, ← hprod_mul, hprod_w]
    calc P.coeff m * (m.prod (fun s k ↦ Sum.elim (cubeToRealVec v) y s ^ k) *
          ∏ i : Fin N, (1 - v i ^ 2) ^ m (Sum.inl i)) *
          ∏ i : Fin N, (1 - v i ^ 2) ^ (P.totalDegree - m (Sum.inl i))
        = ((∏ i : Fin N, (1 - v i ^ 2) ^ m (Sum.inl i)) *
            ∏ i : Fin N, (1 - v i ^ 2) ^ (P.totalDegree - m (Sum.inl i))) *
            (P.coeff m * m.prod (fun s k ↦ Sum.elim (cubeToRealVec v) y s ^ k)) := by ring
      _ = (∏ i : Fin N, (1 - v i ^ 2) ^ P.totalDegree) *
            (P.coeff m * m.prod (fun s k ↦ Sum.elim (cubeToRealVec v) y s ^ k)) := by
          rw [hpow_comb]
  rw [clearCubeDenom, map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]

/-- Evaluation of a polynomial in ambient variables `x : Fin N → ℝ` and auxiliary bounded
exponential variables `(z, exp z)` (`z : Fin r → ℝ`). -/
private noncomputable def evalPolyExp {N r : ℕ}
    (P : MvPolynomial (Fin N ⊕ (Fin r ⊕ Fin r)) ℝ) (x : Fin N → ℝ) (z : Fin r → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x (Sum.elim z (fun a ↦ Real.exp (z a)))) P

private lemma evalPolyExp_C {N r : ℕ} (c : ℝ) (x : Fin N → ℝ) (z : Fin r → ℝ) :
    evalPolyExp (N := N) (r := r) (MvPolynomial.C c) x z = c := by simp [evalPolyExp]

private lemma evalPolyExp_add {N r : ℕ} (P Q : MvPolynomial (Fin N ⊕ (Fin r ⊕ Fin r)) ℝ)
    (x : Fin N → ℝ) (z : Fin r → ℝ) :
    evalPolyExp (P + Q) x z = evalPolyExp P x z + evalPolyExp Q x z := by simp [evalPolyExp]

private lemma evalPolyExp_sub {N r : ℕ} (P Q : MvPolynomial (Fin N ⊕ (Fin r ⊕ Fin r)) ℝ)
    (x : Fin N → ℝ) (z : Fin r → ℝ) :
    evalPolyExp (P - Q) x z = evalPolyExp P x z - evalPolyExp Q x z := by simp [evalPolyExp]

private lemma evalPolyExp_mul {N r : ℕ} (P Q : MvPolynomial (Fin N ⊕ (Fin r ⊕ Fin r)) ℝ)
    (x : Fin N → ℝ) (z : Fin r → ℝ) :
    evalPolyExp (P * Q) x z = evalPolyExp P x z * evalPolyExp Q x z := by simp [evalPolyExp]

private def liftAuxLeft {N r₁ r₂ : ℕ} :
    Fin N ⊕ (Fin r₁ ⊕ Fin r₁) → Fin N ⊕ (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) :=
  Sum.elim Sum.inl (Sum.elim (fun a ↦ Sum.inr (Sum.inl (Fin.castAdd r₂ a)))
    (fun a ↦ Sum.inr (Sum.inr (Fin.castAdd r₂ a))))

private def liftAuxRight {N r₁ r₂ : ℕ} :
    Fin N ⊕ (Fin r₂ ⊕ Fin r₂) → Fin N ⊕ (Fin (r₁ + r₂) ⊕ Fin (r₁ + r₂)) :=
  Sum.elim Sum.inl (Sum.elim (fun a ↦ Sum.inr (Sum.inl (Fin.natAdd r₁ a)))
    (fun a ↦ Sum.inr (Sum.inr (Fin.natAdd r₁ a))))

private lemma evalPolyExp_rename_liftAuxLeft {N r₁ r₂ : ℕ}
    (P : MvPolynomial (Fin N ⊕ (Fin r₁ ⊕ Fin r₁)) ℝ)
    (x : Fin N → ℝ) (z₁ : Fin r₁ → ℝ) (z₂ : Fin r₂ → ℝ) :
    evalPolyExp (MvPolynomial.rename (liftAuxLeft (r₂ := r₂)) P) x (Fin.append z₁ z₂) =
      evalPolyExp P x z₁ := by
  rw [evalPolyExp, evalPolyExp, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  rcases s with i | (a | a) <;> simp [liftAuxLeft]

private lemma evalPolyExp_rename_liftAuxRight {N r₁ r₂ : ℕ}
    (P : MvPolynomial (Fin N ⊕ (Fin r₂ ⊕ Fin r₂)) ℝ)
    (x : Fin N → ℝ) (z₁ : Fin r₁ → ℝ) (z₂ : Fin r₂ → ℝ) :
    evalPolyExp (MvPolynomial.rename (liftAuxRight (r₁ := r₁)) P) x (Fin.append z₁ z₂) =
      evalPolyExp P x z₂ := by
  rw [evalPolyExp, evalPolyExp, MvPolynomial.eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  rcases s with i | (a | a) <;> simp [liftAuxRight]

/-- A basic unnested condition on `(x, z)` with `z ∈ (-1, 1)^r`. -/
private structure UnnestBranch (N : ℕ) where
  r : ℕ
  p : ℕ
  q : ℕ
  eqs : Fin p → MvPolynomial (Fin N ⊕ (Fin r ⊕ Fin r)) ℝ
  poss : Fin q → MvPolynomial (Fin N ⊕ (Fin r ⊕ Fin r)) ℝ

private def UnnestBranch.Holds {N : ℕ} (B : UnnestBranch N) (x : Fin N → ℝ)
    (z : Fin B.r → ℝ) : Prop :=
  z ∈ wOpenCube B.r ∧
    (∀ i : Fin B.p, evalPolyExp (B.eqs i) x z = 0) ∧
    (∀ j : Fin B.q, 0 < evalPolyExp (B.poss j) x z)

private noncomputable abbrev UnnestBranch.pair {N : ℕ} (B₁ B₂ : UnnestBranch N) :
    UnnestBranch N where
  r := B₁.r + B₂.r
  p := B₁.p + B₂.p
  q := B₁.q + B₂.q
  eqs := Fin.addCases (fun i ↦ MvPolynomial.rename liftAuxLeft (B₁.eqs i))
    (fun j ↦ MvPolynomial.rename liftAuxRight (B₂.eqs j))
  poss := Fin.addCases (fun i ↦ MvPolynomial.rename liftAuxLeft (B₁.poss i))
    (fun j ↦ MvPolynomial.rename liftAuxRight (B₂.poss j))

private lemma UnnestBranch.holds_pair_iff {N : ℕ} (B₁ B₂ : UnnestBranch N)
    (x : Fin N → ℝ) (z₁ : Fin B₁.r → ℝ) (z₂ : Fin B₂.r → ℝ) :
    (B₁.pair B₂).Holds x (Fin.append z₁ z₂) ↔ B₁.Holds x z₁ ∧ B₂.Holds x z₂ := by
  change (Fin.append z₁ z₂ ∈ wOpenCube (B₁.r + B₂.r) ∧
      (∀ i, evalPolyExp ((B₁.pair B₂).eqs i) x (Fin.append z₁ z₂) = 0) ∧
      (∀ j, 0 < evalPolyExp ((B₁.pair B₂).poss j) x (Fin.append z₁ z₂))) ↔
    B₁.Holds x z₁ ∧ B₂.Holds x z₂
  rw [openUnitCube_append_iff]
  simp only [UnnestBranch.Holds, UnnestBranch.pair]
  constructor
  · rintro ⟨⟨hz₁, hz₂⟩, heq, hpos⟩
    refine ⟨⟨hz₁, fun i ↦ ?_, fun j ↦ ?_⟩, ⟨hz₂, fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · simpa [evalPolyExp_rename_liftAuxLeft] using heq (Fin.castAdd B₂.p i)
    · simpa [evalPolyExp_rename_liftAuxLeft] using hpos (Fin.castAdd B₂.q j)
    · simpa [evalPolyExp_rename_liftAuxRight] using heq (Fin.natAdd B₁.p i)
    · simpa [evalPolyExp_rename_liftAuxRight] using hpos (Fin.natAdd B₁.q j)
  · rintro ⟨⟨hz₁, heq₁, hpos₁⟩, ⟨hz₂, heq₂, hpos₂⟩⟩
    refine ⟨⟨hz₁, hz₂⟩, fun u ↦ ?_, fun u ↦ ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · simp [evalPolyExp_rename_liftAuxLeft, heq₁ i]
      · simp [evalPolyExp_rename_liftAuxRight, heq₂ j]
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
      · simp [evalPolyExp_rename_liftAuxLeft, hpos₁ i]
      · simp [evalPolyExp_rename_liftAuxRight, hpos₂ j]

private noncomputable abbrev UnnestBranch.addEq {N : ℕ} (B : UnnestBranch N)
    (P : MvPolynomial (Fin N ⊕ (Fin B.r ⊕ Fin B.r)) ℝ) : UnnestBranch N where
  r := B.r
  p := B.p + 1
  q := B.q
  eqs := Fin.snoc B.eqs P
  poss := B.poss

private lemma UnnestBranch.holds_addEq_iff {N : ℕ} (B : UnnestBranch N)
    (P : MvPolynomial (Fin N ⊕ (Fin B.r ⊕ Fin B.r)) ℝ) (x : Fin N → ℝ) (z : Fin B.r → ℝ) :
    (B.addEq P).Holds x z ↔ B.Holds x z ∧ evalPolyExp P x z = 0 := by
  simp only [UnnestBranch.Holds, UnnestBranch.addEq]
  constructor
  · rintro ⟨hz, heq, hpos⟩
    exact ⟨⟨hz, fun i ↦ by simpa using heq i.castSucc, hpos⟩, by simpa using heq (Fin.last B.p)⟩
  · rintro ⟨⟨hz, heq, hpos⟩, hP⟩
    refine ⟨hz, fun i ↦ Fin.lastCases (by simpa using hP) (fun j ↦ by simpa using heq j) i, hpos⟩

private noncomputable abbrev UnnestBranch.addPos {N : ℕ} (B : UnnestBranch N)
    (Q : MvPolynomial (Fin N ⊕ (Fin B.r ⊕ Fin B.r)) ℝ) : UnnestBranch N where
  r := B.r
  p := B.p
  q := B.q + 1
  eqs := B.eqs
  poss := Fin.snoc B.poss Q

private lemma UnnestBranch.holds_addPos_iff {N : ℕ} (B : UnnestBranch N)
    (Q : MvPolynomial (Fin N ⊕ (Fin B.r ⊕ Fin B.r)) ℝ) (x : Fin N → ℝ) (z : Fin B.r → ℝ) :
    (B.addPos Q).Holds x z ↔ B.Holds x z ∧ 0 < evalPolyExp Q x z := by
  simp only [UnnestBranch.Holds, UnnestBranch.addPos]
  constructor
  · rintro ⟨hz, heq, hpos⟩
    exact ⟨⟨hz, heq, fun j ↦ by simpa using hpos j.castSucc⟩, by simpa using hpos (Fin.last B.q)⟩
  · rintro ⟨⟨hz, heq, hpos⟩, hQ⟩
    refine ⟨hz, heq, fun j ↦ Fin.lastCases (by simpa using hQ) (fun i ↦ by simpa using hpos i) j⟩

private noncomputable abbrev UnnestBranch.addVar {N : ℕ} (B : UnnestBranch N) : UnnestBranch N where
  r := B.r + 1
  p := B.p
  q := B.q
  eqs := fun i ↦ MvPolynomial.rename (liftAuxLeft (r₂ := 1)) (B.eqs i)
  poss := fun j ↦ MvPolynomial.rename (liftAuxLeft (r₂ := 1)) (B.poss j)

private lemma UnnestBranch.holds_addVar_iff {N : ℕ} (B : UnnestBranch N)
    (x : Fin N → ℝ) (z : Fin B.r → ℝ) (t : ℝ) :
    B.addVar.Holds x (Fin.append z ![t]) ↔ B.Holds x z ∧ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  change (Fin.append z ![t] ∈ wOpenCube (B.r + 1) ∧
      (∀ i, evalPolyExp (B.addVar.eqs i) x (Fin.append z ![t]) = 0) ∧
      (∀ j, 0 < evalPolyExp (B.addVar.poss j) x (Fin.append z ![t]))) ↔
    B.Holds x z ∧ t ∈ Set.Ioo (-1 : ℝ) 1
  rw [openUnitCube_append_iff]
  simp only [UnnestBranch.Holds, UnnestBranch.addVar, evalPolyExp_rename_liftAuxLeft]
  have ht : ![t] ∈ wOpenCube 1 ↔ t ∈ Set.Ioo (-1 : ℝ) 1 := by
    simp only [mem_wUnitCube_iff]
    exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [ht]; tauto

/-- A term-valued unnested branch pairing `B : UnnestBranch N` with a polynomial `poly`. -/
private structure TermBranch (N : ℕ) where
  branch : UnnestBranch N
  poly : MvPolynomial (Fin N ⊕ (Fin branch.r ⊕ Fin branch.r)) ℝ

/-- Unnesting of a `rexpFunctionFamily` term function into a finite list of `TermBranch`es. -/
private lemma exists_unnest_of_isTermFun_rexp {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : IsTermFun rexpFunctionFamily f) :
    ∃ l : List (TermBranch N),
      (∀ x : Fin N → ℝ, ∃ tb ∈ l, ∃ z : Fin tb.branch.r → ℝ, tb.branch.Holds x z) ∧
      (∀ tb ∈ l, ∀ (x : Fin N → ℝ) (z : Fin tb.branch.r → ℝ),
        tb.branch.Holds x z → f x = evalPolyExp tb.poly x z) := by
  induction hf with
  | proj i =>
    refine ⟨[⟨⟨0, 0, 0, Fin.elim0, Fin.elim0⟩, MvPolynomial.X (Sum.inl i)⟩],
      fun _ ↦ ⟨_, List.mem_cons_self, Fin.elim0, by simp [UnnestBranch.Holds]⟩,
      fun tb htb _ _ _ ↦ by
        rcases List.mem_singleton.mp htb with rfl; simp [evalPolyExp]⟩
  | const c =>
    refine ⟨[⟨⟨0, 0, 0, Fin.elim0, Fin.elim0⟩, MvPolynomial.C c⟩],
      fun _ ↦ ⟨_, List.mem_cons_self, Fin.elim0, by simp [UnnestBranch.Holds]⟩,
      fun tb htb _ _ _ ↦ by
        rcases List.mem_singleton.mp htb with rfl; simp [evalPolyExp]⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, hcov₁, heq₁⟩
    rcases ih₂ with ⟨l₂, hcov₂, heq₂⟩
    let comb (tb₁ tb₂ : TermBranch N) : TermBranch N :=
      ⟨tb₁.branch.pair tb₂.branch,
        MvPolynomial.rename liftAuxLeft tb₁.poly + MvPolynomial.rename liftAuxRight tb₂.poly⟩
    refine ⟨l₁.flatMap fun tb₁ ↦ l₂.map fun tb₂ ↦ comb tb₁ tb₂, ?_, ?_⟩
    · intro x
      obtain ⟨tb₁, h1, z₁, hz₁⟩ := hcov₁ x
      obtain ⟨tb₂, h2, z₂, hz₂⟩ := hcov₂ x
      refine ⟨comb tb₁ tb₂, List.mem_flatMap.mpr ⟨tb₁, h1, List.mem_map.mpr ⟨tb₂, h2, rfl⟩⟩,
        Fin.append z₁ z₂,
        (UnnestBranch.holds_pair_iff tb₁.branch tb₂.branch x z₁ z₂).mpr ⟨hz₁, hz₂⟩⟩
    · intro tb htb x z hz
      rcases List.mem_flatMap.mp htb with ⟨tb₁, h1, hmap⟩
      rcases List.mem_map.mp hmap with ⟨tb₂, h2, rfl⟩
      have hsplit : z = Fin.append (z ∘ Fin.castAdd tb₂.branch.r) (z ∘ Fin.natAdd tb₁.branch.r) :=
        by ext u; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp [Function.comp_apply]
      rw [hsplit] at hz ⊢
      obtain ⟨hz₁, hz₂⟩ := (UnnestBranch.holds_pair_iff tb₁.branch tb₂.branch x _ _).mp hz
      dsimp only [comb]
      rw [evalPolyExp_add, evalPolyExp_rename_liftAuxLeft, evalPolyExp_rename_liftAuxRight,
        heq₁ tb₁ h1 x _ hz₁, heq₂ tb₂ h2 x _ hz₂]
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, hcov₁, heq₁⟩
    rcases ih₂ with ⟨l₂, hcov₂, heq₂⟩
    let comb (tb₁ tb₂ : TermBranch N) : TermBranch N :=
      ⟨tb₁.branch.pair tb₂.branch,
        MvPolynomial.rename liftAuxLeft tb₁.poly * MvPolynomial.rename liftAuxRight tb₂.poly⟩
    refine ⟨l₁.flatMap fun tb₁ ↦ l₂.map fun tb₂ ↦ comb tb₁ tb₂, ?_, ?_⟩
    · intro x
      obtain ⟨tb₁, h1, z₁, hz₁⟩ := hcov₁ x
      obtain ⟨tb₂, h2, z₂, hz₂⟩ := hcov₂ x
      refine ⟨comb tb₁ tb₂, List.mem_flatMap.mpr ⟨tb₁, h1, List.mem_map.mpr ⟨tb₂, h2, rfl⟩⟩,
        Fin.append z₁ z₂,
        (UnnestBranch.holds_pair_iff tb₁.branch tb₂.branch x z₁ z₂).mpr ⟨hz₁, hz₂⟩⟩
    · intro tb htb x z hz
      rcases List.mem_flatMap.mp htb with ⟨tb₁, h1, hmap⟩
      rcases List.mem_map.mp hmap with ⟨tb₂, h2, rfl⟩
      have hsplit : z = Fin.append (z ∘ Fin.castAdd tb₂.branch.r) (z ∘ Fin.natAdd tb₁.branch.r) :=
        by ext u; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp [Function.comp_apply]
      rw [hsplit] at hz ⊢
      obtain ⟨hz₁, hz₂⟩ := (UnnestBranch.holds_pair_iff tb₁.branch tb₂.branch x _ _).mp hz
      dsimp only [comb]
      rw [evalPolyExp_mul, evalPolyExp_rename_liftAuxLeft, evalPolyExp_rename_liftAuxRight,
        heq₁ tb₁ h1 x _ hz₁, heq₂ tb₂ h2 x _ hz₂]
  | @apply k h hh g hg ih =>
    match k with
    | 0 => exact hh.elim
    | _ + 2 => exact hh.elim
    | 1 =>
      rcases mem_rexpFunctionFamily_one_iff.mp hh with rfl
      rcases ih 0 with ⟨l, hcov, heq⟩
      let b0 (tb : TermBranch N) : TermBranch N :=
        ⟨tb.branch.addVar.addEq
            (MvPolynomial.X (Sum.inr (Sum.inl (Fin.natAdd tb.branch.r 0))) -
              MvPolynomial.rename (liftAuxLeft (r₂ := 1)) tb.poly),
          MvPolynomial.X (Sum.inr (Sum.inr (Fin.natAdd tb.branch.r 0)))⟩
      let b1 (tb : TermBranch N) : TermBranch N :=
        ⟨tb.branch.addEq (tb.poly - 1), MvPolynomial.C (Real.exp 1)⟩
      let b2 (tb : TermBranch N) : TermBranch N :=
        ⟨tb.branch.addEq (tb.poly + 1), MvPolynomial.C (Real.exp (-1))⟩
      let b3 (tb : TermBranch N) : TermBranch N :=
        ⟨tb.branch.addPos (tb.poly - 1), 0⟩
      let b4 (tb : TermBranch N) : TermBranch N :=
        ⟨tb.branch.addPos (-1 - tb.poly), 0⟩
      refine ⟨l.flatMap fun tb ↦ [b0 tb, b1 tb, b2 tb, b3 tb, b4 tb], ?_, ?_⟩
      · intro x
        obtain ⟨tb, htb, z, hz⟩ := hcov x
        set y := evalPolyExp tb.poly x z
        by_cases hlt1 : y < 1
        · by_cases hgt : -1 < y
          · refine ⟨b0 tb, List.mem_flatMap.mpr ⟨tb, htb, by simp⟩, Fin.append z ![y], ?_⟩
            dsimp only [b0]
            rw [UnnestBranch.holds_addEq_iff, UnnestBranch.holds_addVar_iff]
            refine ⟨⟨hz, hgt, hlt1⟩, ?_⟩
            rw [evalPolyExp_sub, evalPolyExp_rename_liftAuxLeft]
            simp [evalPolyExp, y]
          · by_cases heqm1 : y = -1
            · refine ⟨b2 tb, List.mem_flatMap.mpr ⟨tb, htb, by simp⟩, z, ?_⟩
              dsimp only [b2]
              rw [UnnestBranch.holds_addEq_iff, evalPolyExp_add]
              have h1 : evalPolyExp (N := N) (r := tb.branch.r) 1 x z = 1 := by simp [evalPolyExp]
              exact ⟨hz, by rw [h1]; change y + 1 = 0; linarith⟩
            · refine ⟨b4 tb, List.mem_flatMap.mpr ⟨tb, htb, by simp⟩, z, ?_⟩
              dsimp only [b4]
              rw [UnnestBranch.holds_addPos_iff, evalPolyExp_sub]
              have hltm1 : y < -1 := lt_of_le_of_ne (not_lt.mp hgt) heqm1
              have hneg1 : evalPolyExp (N := N) (r := tb.branch.r) (-1) x z = -1 := by
                simp [evalPolyExp]
              exact ⟨hz, by rw [hneg1]; linarith⟩
        · by_cases heq1 : y = 1
          · refine ⟨b1 tb, List.mem_flatMap.mpr ⟨tb, htb, by simp⟩, z, ?_⟩
            dsimp only [b1]
            rw [UnnestBranch.holds_addEq_iff, evalPolyExp_sub]
            have h1 : evalPolyExp (N := N) (r := tb.branch.r) 1 x z = 1 := by simp [evalPolyExp]
            exact ⟨hz, by rw [h1]; change y - 1 = 0; linarith⟩
          · refine ⟨b3 tb, List.mem_flatMap.mpr ⟨tb, htb, by simp⟩, z, ?_⟩
            dsimp only [b3]
            rw [UnnestBranch.holds_addPos_iff, evalPolyExp_sub]
            have hgt1 : 1 < y := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heq1)
            have h1 : evalPolyExp (N := N) (r := tb.branch.r) 1 x z = 1 := by simp [evalPolyExp]
            exact ⟨hz, by rw [h1]; linarith⟩
      · intro tb' htb' x z hz
        have hvec : (fun j : Fin 1 ↦ g j x) = ![g 0 x] := by ext j; fin_cases j; rfl
        dsimp only
        rw [hvec]
        rcases List.mem_flatMap.mp htb' with ⟨tb, htb, hmem⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · dsimp only [b0] at hz ⊢
          have hsplit : z = Fin.append (z ∘ Fin.castAdd 1) ![z (Fin.natAdd tb.branch.r 0)] := by
            ext u; refine Fin.addCases (fun _ ↦ ?_) (fun j ↦ ?_) u
            · simp [Function.comp_apply]
            · fin_cases j; simp
          rw [hsplit] at hz ⊢
          rw [UnnestBranch.holds_addEq_iff, UnnestBranch.holds_addVar_iff] at hz
          obtain ⟨⟨hzB, ht⟩, hteq⟩ := hz
          rw [evalPolyExp_sub, evalPolyExp_rename_liftAuxLeft] at hteq
          have hval : z (Fin.natAdd tb.branch.r 0) = g 0 x := by
            rw [heq tb htb x _ hzB]
            have hX : evalPolyExp (N := N) (r := tb.branch.r + 1)
                (MvPolynomial.X (Sum.inr (Sum.inl (Fin.natAdd tb.branch.r 0)))) x
                (Fin.append (z ∘ Fin.castAdd 1) ![z (Fin.natAdd tb.branch.r 0)]) =
                z (Fin.natAdd tb.branch.r 0) := by simp [evalPolyExp]
            linarith
          have hmemIcc : g 0 x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hval ▸ ht.1.le, hval ▸ ht.2.le⟩
          rw [rexpUnaryFun_of_mem_Icc hmemIcc]
          simp [evalPolyExp, hval]
        · dsimp only [b1] at hz ⊢
          rw [UnnestBranch.holds_addEq_iff, evalPolyExp_sub] at hz
          have h1 : evalPolyExp (N := N) (r := tb.branch.r) 1 x z = 1 := by simp [evalPolyExp]
          have hg1 : g 0 x = 1 := by rw [heq tb htb x z hz.1]; linarith [hz.2]
          rw [rexpUnaryFun_of_mem_Icc (by simp [hg1]), hg1, evalPolyExp_C]; rfl
        · dsimp only [b2] at hz ⊢
          rw [UnnestBranch.holds_addEq_iff, evalPolyExp_add] at hz
          have h1 : evalPolyExp (N := N) (r := tb.branch.r) 1 x z = 1 := by simp [evalPolyExp]
          have hgm1 : g 0 x = -1 := by rw [heq tb htb x z hz.1]; linarith [hz.2]
          rw [rexpUnaryFun_of_mem_Icc (by simp [hgm1]), hgm1, evalPolyExp_C]; rfl
        · dsimp only [b3] at hz ⊢
          rw [UnnestBranch.holds_addPos_iff, evalPolyExp_sub] at hz
          have h1 : evalPolyExp (N := N) (r := tb.branch.r) 1 x z = 1 := by simp [evalPolyExp]
          have hgt : 1 < g 0 x := by rw [heq tb htb x z hz.1]; linarith [hz.2]
          rw [rexpUnaryFun_of_notMem_Icc fun h ↦ by
            simp only [Matrix.cons_val_zero] at h; linarith [h.2]]
          simp [evalPolyExp]
        · dsimp only [b4] at hz ⊢
          rw [UnnestBranch.holds_addPos_iff, evalPolyExp_sub] at hz
          have hm1 : evalPolyExp (N := N) (r := tb.branch.r) (-1) x z = -1 := by simp [evalPolyExp]
          have hlt : g 0 x < -1 := by rw [heq tb htb x z hz.1]; linarith [hz.2]
          rw [rexpUnaryFun_of_notMem_Icc fun h ↦ by
            simp only [Matrix.cons_val_zero] at h; linarith [h.1]]
          simp [evalPolyExp]

/-- A finite union of projections of `UnnestBranch`es. -/
private def IsUnnestedExpSet {N : ℕ} (S : Set (Fin N → ℝ)) : Prop :=
  ∃ l : List (UnnestBranch N),
    S = {x : Fin N → ℝ | ∃ B ∈ l, ∃ z : Fin B.r → ℝ, B.Holds x z}

private lemma isUnnestedExpSet_empty {N : ℕ} : IsUnnestedExpSet (∅ : Set (Fin N → ℝ)) :=
  ⟨[], by ext x; simp⟩

private lemma isUnnestedExpSet_univ {N : ℕ} : IsUnnestedExpSet (Set.univ : Set (Fin N → ℝ)) :=
  ⟨[⟨0, 0, 0, Fin.elim0, Fin.elim0⟩], by
    ext x; simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
    exact ⟨_, List.mem_cons_self, Fin.elim0, by simp [UnnestBranch.Holds]⟩⟩

private lemma isUnnestedExpSet_union {N : ℕ} {S₁ S₂ : Set (Fin N → ℝ)}
    (h₁ : IsUnnestedExpSet S₁) (h₂ : IsUnnestedExpSet S₂) : IsUnnestedExpSet (S₁ ∪ S₂) := by
  rcases h₁ with ⟨l₁, rfl⟩; rcases h₂ with ⟨l₂, rfl⟩
  refine ⟨l₁ ++ l₂, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun h ↦ h.elim (fun ⟨B, hB, z, hz⟩ ↦ ⟨B, Or.inl hB, z, hz⟩)
      (fun ⟨B, hB, z, hz⟩ ↦ ⟨B, Or.inr hB, z, hz⟩),
    fun ⟨B, hB, z, hz⟩ ↦ hB.elim (fun h1 ↦ Or.inl ⟨B, h1, z, hz⟩) (fun h2 ↦ Or.inr ⟨B, h2, z, hz⟩)⟩

private lemma isUnnestedExpSet_inter {N : ℕ} {S₁ S₂ : Set (Fin N → ℝ)}
    (h₁ : IsUnnestedExpSet S₁) (h₂ : IsUnnestedExpSet S₂) : IsUnnestedExpSet (S₁ ∩ S₂) := by
  rcases h₁ with ⟨l₁, rfl⟩; rcases h₂ with ⟨l₂, rfl⟩
  refine ⟨l₁.flatMap fun B₁ ↦ l₂.map fun B₂ ↦ B₁.pair B₂, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨B₁, h1, z₁, hz₁⟩, ⟨B₂, h2, z₂, hz₂⟩⟩
    exact ⟨B₁.pair B₂, List.mem_flatMap.mpr ⟨B₁, h1, List.mem_map.mpr ⟨B₂, h2, rfl⟩⟩,
      Fin.append z₁ z₂, (UnnestBranch.holds_pair_iff B₁ B₂ x z₁ z₂).mpr ⟨hz₁, hz₂⟩⟩
  · rintro ⟨B, hB, z, hz⟩
    rcases List.mem_flatMap.mp hB with ⟨B₁, h1, hmap⟩
    rcases List.mem_map.mp hmap with ⟨B₂, h2, rfl⟩
    have hsplit : z = Fin.append (z ∘ Fin.castAdd B₂.r) (z ∘ Fin.natAdd B₁.r) := by
      ext u; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp [Function.comp_apply]
    rw [hsplit] at hz
    obtain ⟨hz₁, hz₂⟩ := (UnnestBranch.holds_pair_iff B₁ B₂ x _ _).mp hz
    exact ⟨⟨B₁, h1, _, hz₁⟩, ⟨B₂, h2, _, hz₂⟩⟩

private lemma isUnnestedExpSet_and_compl_of_isQFDefinableIn_rexp {N : ℕ}
    {S : Set (Fin N → ℝ)} (hS : IsQFDefinableIn rexpFunctionFamily S) :
    IsUnnestedExpSet S ∧ IsUnnestedExpSet Sᶜ := by
  induction hS with
  | @sublevel f g hf hg =>
    rcases exists_unnest_of_isTermFun_rexp hf with ⟨l₁, hcov₁, heq₁⟩
    rcases exists_unnest_of_isTermFun_rexp hg with ⟨l₂, hcov₂, heq₂⟩
    let pairTB (tb₁ tb₂ : TermBranch N) : TermBranch N :=
      ⟨tb₁.branch.pair tb₂.branch,
        MvPolynomial.rename liftAuxRight tb₂.poly - MvPolynomial.rename liftAuxLeft tb₁.poly⟩
    let lp : List (TermBranch N) := l₁.flatMap fun tb₁ ↦ l₂.map fun tb₂ ↦ pairTB tb₁ tb₂
    have hcovP : ∀ x : Fin N → ℝ, ∃ tb ∈ lp, ∃ z : Fin tb.branch.r → ℝ, tb.branch.Holds x z := by
      intro x
      obtain ⟨tb₁, h1, z₁, hz₁⟩ := hcov₁ x; obtain ⟨tb₂, h2, z₂, hz₂⟩ := hcov₂ x
      exact ⟨pairTB tb₁ tb₂, List.mem_flatMap.mpr ⟨tb₁, h1, List.mem_map.mpr ⟨tb₂, h2, rfl⟩⟩,
        Fin.append z₁ z₂,
        (UnnestBranch.holds_pair_iff tb₁.branch tb₂.branch x z₁ z₂).mpr ⟨hz₁, hz₂⟩⟩
    have hdiff : ∀ tb ∈ lp, ∀ (x : Fin N → ℝ) (z : Fin tb.branch.r → ℝ),
        tb.branch.Holds x z → evalPolyExp tb.poly x z = g x - f x := by
      intro tb htb x z hz
      rcases List.mem_flatMap.mp htb with ⟨tb₁, h1, hmap⟩
      rcases List.mem_map.mp hmap with ⟨tb₂, h2, rfl⟩
      have hsplit : z = Fin.append (z ∘ Fin.castAdd tb₂.branch.r) (z ∘ Fin.natAdd tb₁.branch.r) :=
        by ext u; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp [Function.comp_apply]
      rw [hsplit] at hz ⊢
      obtain ⟨hz₁, hz₂⟩ := (UnnestBranch.holds_pair_iff tb₁.branch tb₂.branch x _ _).mp hz
      dsimp only [pairTB]
      rw [evalPolyExp_sub, evalPolyExp_rename_liftAuxRight, evalPolyExp_rename_liftAuxLeft,
        heq₁ tb₁ h1 x _ hz₁, heq₂ tb₂ h2 x _ hz₂]
    have heqSet : IsUnnestedExpSet {x : Fin N → ℝ | f x = g x} := by
      refine ⟨lp.map fun tb ↦ tb.branch.addEq tb.poly, Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hfg
        obtain ⟨tb, htb, z, hz⟩ := hcovP x
        refine ⟨tb.branch.addEq tb.poly, List.mem_map.mpr ⟨tb, htb, rfl⟩, z, ?_⟩
        rw [UnnestBranch.holds_addEq_iff]
        exact ⟨hz, by rw [hdiff tb htb x z hz, hfg, sub_self]⟩
      · rintro ⟨B, hB, z, hz⟩
        rcases List.mem_map.mp hB with ⟨tb, htb, rfl⟩
        rw [UnnestBranch.holds_addEq_iff] at hz
        rw [hdiff tb htb x z hz.1, sub_eq_zero] at hz
        exact hz.2.symm
    have hltSet : IsUnnestedExpSet {x : Fin N → ℝ | f x < g x} := by
      refine ⟨lp.map fun tb ↦ tb.branch.addPos tb.poly, Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hfg
        obtain ⟨tb, htb, z, hz⟩ := hcovP x
        refine ⟨tb.branch.addPos tb.poly, List.mem_map.mpr ⟨tb, htb, rfl⟩, z, ?_⟩
        rw [UnnestBranch.holds_addPos_iff]
        exact ⟨hz, by rw [hdiff tb htb x z hz]; linarith⟩
      · rintro ⟨B, hB, z, hz⟩
        rcases List.mem_map.mp hB with ⟨tb, htb, rfl⟩
        rw [UnnestBranch.holds_addPos_iff] at hz
        rw [hdiff tb htb x z hz.1] at hz
        linarith [hz.2]
    have hgtSet : IsUnnestedExpSet {x : Fin N → ℝ | g x < f x} := by
      refine ⟨lp.map fun tb ↦ tb.branch.addPos (-tb.poly), Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hfg
        obtain ⟨tb, htb, z, hz⟩ := hcovP x
        refine ⟨tb.branch.addPos (-tb.poly), List.mem_map.mpr ⟨tb, htb, rfl⟩, z, ?_⟩
        rw [UnnestBranch.holds_addPos_iff]
        have hneg : evalPolyExp (-tb.poly) x z = -(evalPolyExp tb.poly x z) := by simp [evalPolyExp]
        exact ⟨hz, by rw [hneg, hdiff tb htb x z hz]; linarith⟩
      · rintro ⟨B, hB, z, hz⟩
        rcases List.mem_map.mp hB with ⟨tb, htb, rfl⟩
        rw [UnnestBranch.holds_addPos_iff] at hz
        have hneg : evalPolyExp (-tb.poly) x z = -(evalPolyExp tb.poly x z) := by simp [evalPolyExp]
        rw [hneg, hdiff tb htb x z hz.1] at hz
        linarith [hz.2]
    refine ⟨?_, ?_⟩
    · convert isUnnestedExpSet_union heqSet hltSet using 1
      ext x; simp [le_iff_eq_or_lt]
    · convert hgtSet using 1
      ext x; simp
  | empty => exact ⟨isUnnestedExpSet_empty, by rw [Set.compl_empty]; exact isUnnestedExpSet_univ⟩
  | univ => exact ⟨isUnnestedExpSet_univ, by rw [Set.compl_univ]; exact isUnnestedExpSet_empty⟩
  | compl _ ih => exact ⟨ih.2, by rw [compl_compl]; exact ih.1⟩
  | union _ _ ih₁ ih₂ =>
    exact ⟨isUnnestedExpSet_union ih₁.1 ih₂.1,
      by rw [Set.compl_union]; exact isUnnestedExpSet_inter ih₁.2 ih₂.2⟩
  | inter _ _ ih₁ ih₂ =>
    exact ⟨isUnnestedExpSet_inter ih₁.1 ih₂.1,
      by rw [Set.compl_inter]; exact isUnnestedExpSet_union ih₁.2 ih₂.2⟩

/-- **Single-Branch Open-Cube Compactification**: for every existentially `rexp`-definable set
`E ⊆ ℝ^n`, its pullback `{v ∈ (-1, 1)^n | cubeToRealVec v ∈ E}` is a finite union of coordinate
projections of basic exponential-polynomial open-cube sets `IsBasicExpOpenCubeSet`. -/
theorem exists_fin_basicExpOpenCube_of_isExistentialDefinableIn_rexp {n : ℕ}
    {E : Set (Fin n → ℝ)} (hE : IsExistentialDefinableIn rexpFunctionFamily E) :
    ∃ (L : ℕ) (m : Fin L → ℕ) (X : ∀ l : Fin L, Set (Fin (n + m l) → ℝ)),
      (∀ l : Fin L, IsBasicExpOpenCubeSet (X l)) ∧
      {v : Fin n → ℝ | v ∈ wOpenCube n ∧ cubeToRealVec v ∈ E} =
        ⋃ l : Fin L, {v : Fin n → ℝ | ∃ y : Fin (m l) → ℝ, Fin.append v y ∈ X l} := by
  rcases hE with ⟨q, A, hA_qf, rfl⟩
  obtain ⟨branches, hA_eq⟩ := (isUnnestedExpSet_and_compl_of_isQFDefinableIn_rexp hA_qf).1
  let L : ℕ := branches.length
  let B : Fin L → UnnestBranch (n + q) := fun l ↦ branches.get l
  let m : Fin L → ℕ := fun l ↦ q + (B l).r
  let ren (l : Fin L) :
      Fin (n + q) ⊕ (Fin (B l).r ⊕ Fin (B l).r) → Fin (n + m l) ⊕ Fin (n + m l) :=
    Sum.elim
      (Fin.addCases (fun i ↦ Sum.inl (Fin.castAdd (m l) i))
        (fun j ↦ Sum.inl (Fin.natAdd n (Fin.castAdd (B l).r j))))
      (Sum.elim
        (fun a ↦ Sum.inl (Fin.natAdd n (Fin.natAdd q a)))
        (fun a ↦ Sum.inr (Fin.natAdd n (Fin.natAdd q a))))
  let P (l : Fin L) (i : Fin (B l).p) : MvPolynomial (Fin (n + m l) ⊕ Fin (n + m l)) ℝ :=
    MvPolynomial.rename (ren l) (clearCubeDenom ((B l).eqs i))
  let Q (l : Fin L) (j : Fin (B l).q) : MvPolynomial (Fin (n + m l) ⊕ Fin (n + m l)) ℝ :=
    MvPolynomial.rename (ren l) (clearCubeDenom ((B l).poss j))
  let X (l : Fin L) : Set (Fin (n + m l) → ℝ) :=
    {u : Fin (n + m l) → ℝ | u ∈ wOpenCube (n + m l) ∧
      (∀ i : Fin (B l).p, evalExpPoly le_rfl (P l i) u = 0) ∧
      (∀ j : Fin (B l).q, 0 < evalExpPoly le_rfl (Q l j) u)}
  have heval_ren : ∀ (l : Fin L) (R : MvPolynomial (Fin (n + q) ⊕ (Fin (B l).r ⊕ Fin (B l).r)) ℝ)
      (v : Fin n → ℝ) (w : Fin q → ℝ) (z : Fin (B l).r → ℝ),
      v ∈ wOpenCube n → w ∈ wOpenCube q →
      evalExpPoly le_rfl (MvPolynomial.rename (ren l) (clearCubeDenom R))
          (Fin.append v (Fin.append w z)) =
        (∏ idx : Fin (n + q), (1 - (Fin.append v w idx) ^ 2) ^ R.totalDegree) *
          evalPolyExp R (Fin.append (cubeToRealVec v) (cubeToRealVec w)) z := by
    intro l R v w z hv hw
    rw [evalExpPoly_def, MvPolynomial.eval_rename]
    have hcomp : Sum.elim (Fin.append v (Fin.append w z))
          (fun j : Fin (n + m l) ↦ Real.exp (Fin.append v (Fin.append w z) j)) ∘ ren l =
        Sum.elim (Fin.append v w) (Sum.elim z (fun a ↦ Real.exp (z a))) := by
      ext s
      rcases s with u | (a | a)
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
        · simp only [Function.comp_apply, ren, Sum.elim_inl, Fin.addCases_left, Fin.append_left]
          dsimp only [m]
          exact Fin.append_left v (Fin.append w z) i
        · simp only [Function.comp_apply, ren, Sum.elim_inl, Fin.addCases_right]
          dsimp only [m]
          rw [Fin.append_right, Fin.append_left, Fin.append_right]
      · simp [ren]
      · simp [ren]
    rw [hcomp, eval_clearCubeDenom R (Fin.append v w) (openUnitCube_append_iff.mpr ⟨hv, hw⟩)]
    have hcube : cubeToRealVec (Fin.append v w) =
        Fin.append (cubeToRealVec v) (cubeToRealVec w) := by
      ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [cubeToRealVec_apply]
    rw [hcube]; rfl
  have hprod_pos : ∀ (D : ℕ) (v : Fin n → ℝ) (w : Fin q → ℝ),
      v ∈ wOpenCube n → w ∈ wOpenCube q →
      0 < ∏ idx : Fin (n + q), (1 - (Fin.append v w idx) ^ 2) ^ D := by
    intro D v w hv hw
    refine Finset.prod_pos fun idx _ ↦ pow_pos ?_ D
    have hidx := mem_wUnitCube_iff.mp (openUnitCube_append_iff.mpr ⟨hv, hw⟩) idx
    nlinarith [hidx.1, hidx.2]
  refine ⟨L, m, X, fun l ↦ ⟨(B l).p, (B l).q, P l, Q l, rfl⟩, Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hv, u, huA⟩
    rw [hA_eq] at huA
    rcases huA with ⟨b, hb_mem, z, hzB⟩
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hb_mem
    let w : Fin q → ℝ := realToCubeVec u
    have hw : w ∈ wOpenCube q := realToCubeVec_mem_openUnitCube u
    have hu_eq : cubeToRealVec w = u := cubeToRealVec_realToCubeVec u
    refine ⟨l, Fin.append w z, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · exact openUnitCube_append_iff.mpr ⟨hv, openUnitCube_append_iff.mpr ⟨hw, hzB.1⟩⟩
    · dsimp only [P]
      rw [heval_ren l ((B l).eqs i) v w z hv hw, hu_eq, hzB.2.1 i, mul_zero]
    · dsimp only [Q]
      rw [heval_ren l ((B l).poss j) v w z hv hw, hu_eq]
      exact mul_pos (hprod_pos _ v w hv hw) (hzB.2.2 j)
  · rintro ⟨l, y, hy_cube, hyP, hyQ⟩
    let w : Fin q → ℝ := y ∘ Fin.castAdd (B l).r
    let z : Fin (B l).r → ℝ := y ∘ Fin.natAdd q
    have hy_split : y = Fin.append w z := by
      ext u; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp [w, z]
    rw [hy_split] at hy_cube hyP hyQ
    obtain ⟨hv, hwz⟩ := openUnitCube_append_iff.mp hy_cube
    obtain ⟨hw, hz⟩ := openUnitCube_append_iff.mp hwz
    refine ⟨hv, cubeToRealVec w, ?_⟩
    rw [hA_eq]
    refine ⟨B l, List.get_mem branches l, z, hz, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h0 := hyP i
      dsimp only [P] at h0
      rw [heval_ren l ((B l).eqs i) v w z hv hw] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hprod_pos _ v w hv hw).ne'
    · have hp := hyQ j
      dsimp only [Q] at hp
      rw [heval_ren l ((B l).poss j) v w z hv hw] at hp
      exact pos_of_mul_pos_right hp (hprod_pos _ v w hv hw).le

/-! ### Section 2: 1D Slice-Boundary Induction Criterion -/

private lemma frontier_iUnion_fin_subset {ι : Type*} [Finite ι] {X : Type*}
    [TopologicalSpace X] (A : ι → Set X) :
    frontier (⋃ i, A i) ⊆ ⋃ i, frontier (A i) := by
  intro x hx
  have hcl : x ∈ closure (⋃ i, A i) := hx.1
  rw [closure_iUnion_of_finite] at hcl
  rcases Set.mem_iUnion.mp hcl with ⟨i, hxi⟩
  exact Set.mem_iUnion.mpr ⟨i, hxi, fun hint ↦ hx.2 (interior_mono (Set.subset_iUnion A i) hint)⟩

private lemma mem_iff_of_isConnected_disjoint_frontier {I A : Set ℝ}
    (hI : IsConnected I) (hdisj : Disjoint I (frontier A)) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    a ∈ A ↔ b ∈ A := by
  have hsub : I ⊆ interior A ∪ (closure A)ᶜ := fun x hx ↦ by
    by_cases hcl : x ∈ closure A
    · left
      by_contra hnot
      exact Set.disjoint_left.mp hdisj hx ⟨hcl, hnot⟩
    · exact Or.inr hcl
  have hopenV : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
  have hdisjUV : ∀ x, ¬ (x ∈ interior A ∧ x ∈ (closure A)ᶜ) :=
    fun _ ⟨h1, h2⟩ ↦ h2 (subset_closure (interior_subset h1))
  have hstep : ∀ {p q : ℝ}, p ∈ I → q ∈ I → p ∈ A → q ∈ A := fun {p q} hp hq hpA ↦ by
    have hp_int : p ∈ interior A := by
      by_contra hnot
      exact Set.disjoint_left.mp hdisj hp ⟨subset_closure hpA, hnot⟩
    by_contra hqnotA
    have hq_V : q ∈ (closure A)ᶜ := by
      rcases hsub hq with h | h
      · exact (hqnotA (interior_subset h)).elim
      · exact h
    obtain ⟨x, _, hxU, hxV⟩ :=
      hI.isPreconnected (interior A) (closure A)ᶜ isOpen_interior hopenV hsub
        ⟨p, hp, hp_int⟩ ⟨q, hq, hq_V⟩
    exact hdisjUV x ⟨hxU, hxV⟩
  exact ⟨hstep ha hb, hstep hb ha⟩

private lemma realToCube_mem_frontier_iff {A : Set ℝ} {s : ℝ} :
    realToCube s ∈ frontier (realToCube '' A) ↔ s ∈ frontier A := by
  have hcl : ∀ (T : Set ℝ) (t : ℝ), realToCube t ∈ closure (realToCube '' T) ↔ t ∈ closure T := by
    intro T t
    constructor
    · intro h
      have hw : realToCube t ∈ Set.Ioo (-1 : ℝ) 1 := realToCube_mem_Ioo t
      rw [mem_closure_iff] at h ⊢
      intro U hU htU
      let V : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ cubeToReal ⁻¹' U
      have hV_open : IsOpen V := by
        refine isOpen_iff_mem_nhds.mpr fun w hwV ↦ ?_
        have hcont : ContinuousAt cubeToReal w :=
          continuousOn_cubeToReal.continuousAt (isOpen_Ioo.mem_nhds hwV.1)
        exact Filter.inter_mem (isOpen_Ioo.mem_nhds hwV.1)
          (hcont.preimage_mem_nhds (hU.mem_nhds hwV.2))
      have hVt : realToCube t ∈ V := ⟨hw, by simpa [cubeToReal_realToCube] using htU⟩
      obtain ⟨y, hyV, u, huT, rfl⟩ := h V hV_open hVt
      exact ⟨u, by simpa [cubeToReal_realToCube] using hyV.2, huT⟩
    · intro ht
      exact image_closure_subset_closure_image continuous_realToCube ⟨t, ht, rfl⟩
  have hint : ∀ (T : Set ℝ) (t : ℝ),
      realToCube t ∈ interior (realToCube '' T) ↔ t ∈ interior T := by
    intro T t
    constructor
    · intro h
      rw [mem_interior] at h ⊢
      rcases h with ⟨U, hUsub, hUopen, hUt⟩
      refine ⟨realToCube ⁻¹' U, ?_, hUopen.preimage continuous_realToCube, hUt⟩
      intro u hu
      obtain ⟨v, hvT, hveq⟩ := hUsub hu
      have hvu : v = u := by
        have := congrArg cubeToReal hveq
        rwa [cubeToReal_realToCube, cubeToReal_realToCube] at this
      rwa [← hvu]
    · intro h
      rw [mem_interior] at h ⊢
      rcases h with ⟨U, hUsub, hUopen, hUt⟩
      let V : Set ℝ := Set.Ioo (-1 : ℝ) 1 ∩ cubeToReal ⁻¹' U
      have hV_open : IsOpen V := by
        refine isOpen_iff_mem_nhds.mpr fun w hwV ↦ ?_
        have hcont : ContinuousAt cubeToReal w :=
          continuousOn_cubeToReal.continuousAt (isOpen_Ioo.mem_nhds hwV.1)
        exact Filter.inter_mem (isOpen_Ioo.mem_nhds hwV.1)
          (hcont.preimage_mem_nhds (hUopen.mem_nhds hwV.2))
      refine ⟨V, ?_, hV_open, ⟨realToCube_mem_Ioo t, by simpa [cubeToReal_realToCube] using hUt⟩⟩
      intro w hwV
      exact ⟨cubeToReal w, hUsub hwV.2, realToCube_cubeToReal hwV.1⟩
  simp only [frontier, Set.mem_sdiff, hcl, hint]

/-- Strict-mono enumeration of a finite set of reals of cardinality `k` is unique and surjective. -/
private lemma exists_unique_strictMono_of_ncard_eq {S : Set ℝ} {k : ℕ}
    (hfin : S.Finite) (hcard : S.ncard = k) :
    ∃! b : Fin k → ℝ, StrictMono b ∧ Set.range b = S := by
  let fs : Finset ℝ := hfin.toFinset
  have hfs_card : fs.card = k := by
    rw [← Set.ncard_eq_toFinset_card S hfin]; exact hcard
  let b₀ : Fin k → ℝ := fun i ↦ fs.orderEmbOfFin hfs_card i
  have hb₀_mono : StrictMono b₀ := (fs.orderEmbOfFin hfs_card).strictMono
  have hb₀_range : Set.range b₀ = S := by
    ext x
    simp only [b₀, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem fs hfs_card i)
    · intro hx
      have hxfs : x ∈ (fs : Set ℝ) := hfin.mem_toFinset.mpr hx
      rw [← Finset.range_orderEmbOfFin fs hfs_card] at hxfs
      exact hxfs
  refine ⟨b₀, ⟨hb₀_mono, hb₀_range⟩, fun b ⟨hb_mono, hb_range⟩ ↦ ?_⟩
  let emb : Fin k ↪o ℝ := OrderEmbedding.ofStrictMono b hb_mono
  have heq : emb = fs.orderEmbOfFin hfs_card :=
    Finset.orderEmbOfFin_unique' hfs_card fun i ↦ by
      have : b i ∈ S := hb_range ▸ ⟨i, rfl⟩
      exact hfin.mem_toFinset.mpr this
  exact funext fun i ↦ congrFun (congrArg DFunLike.coe heq) i

private lemma strictMono_range_eq_of_subset_ncard {S : Set ℝ} {k : ℕ}
    (hfin : S.Finite) (hcard : S.ncard = k) {b : Fin k → ℝ}
    (hmono : StrictMono b) (hsub : ∀ i : Fin k, b i ∈ S) :
    Set.range b = S := by
  have hsub' : Set.range b ⊆ S := by rintro _ ⟨i, rfl⟩; exact hsub i
  refine Set.eq_of_subset_of_ncard_le hsub' ?_ hfin
  rw [Set.ncard_range_of_injective hmono.injective, Nat.card_eq_fintype_card, Fintype.card_fin,
    hcard]

private lemma le_ncard_iff_exists_strictMono {S : Set ℝ} (hfin : S.Finite) (k : ℕ) :
    k ≤ S.ncard ↔ ∃ b : Fin k → ℝ, StrictMono b ∧ ∀ i : Fin k, b i ∈ S := by
  constructor
  · intro hle
    obtain ⟨b₀, ⟨hb₀_mono, hb₀_range⟩, _⟩ := exists_unique_strictMono_of_ncard_eq hfin rfl
    refine ⟨fun i ↦ b₀ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩, fun _ _ h ↦ hb₀_mono h, fun i ↦ ?_⟩
    have hm : b₀ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ ∈ Set.range b₀ := ⟨_, rfl⟩
    rwa [hb₀_range] at hm
  · rintro ⟨b, hmono, hsub⟩
    have hsub' : Set.range b ⊆ S := by rintro _ ⟨i, rfl⟩; exact hsub i
    have hle := Set.ncard_le_ncard hsub' hfin
    rwa [Set.ncard_range_of_injective hmono.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle

/-- Lifting frontier capture from basic open-cube exponential sets to arbitrary existentially
`rexp`-definable sets in `ℝ^{n + 1}`. -/
private lemma exists_frontier_capture_all_of_openCube
    (hFront : ∀ (n m : ℕ) (X : Set (Fin ((n + 1) + m) → ℝ)),
      IsBasicExpOpenCubeSet X →
      let E : Set (Fin (n + 1) → ℝ) := {z | ∃ y : Fin m → ℝ, Fin.append z y ∈ X}
      ∃ (B : Set (Fin (n + 1) → ℝ)) (K : ℕ),
        IsExistentialDefinableIn rexpFunctionFamily B ∧
        (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ B}).Finite ∧
          ({s : ℝ | Fin.snoc x s ∈ B}).ncard ≤ K) ∧
        (∀ x : Fin n → ℝ, frontier {s : ℝ | Fin.snoc x s ∈ E} ∩ Set.Ioo (-1 : ℝ) 1 ⊆
          {s : ℝ | Fin.snoc x s ∈ B}))
    {n : ℕ} {E : Set (Fin (n + 1) → ℝ)} (hE : IsExistentialDefinableIn rexpFunctionFamily E) :
    ∃ (B : Set (Fin (n + 1) → ℝ)) (K : ℕ),
      IsExistentialDefinableIn rexpFunctionFamily B ∧
      (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ B}).Finite ∧
        ({s : ℝ | Fin.snoc x s ∈ B}).ncard ≤ K) ∧
      (∀ x : Fin n → ℝ, frontier {s : ℝ | Fin.snoc x s ∈ E} ⊆ {s : ℝ | Fin.snoc x s ∈ B}) := by
  obtain ⟨L, m, X, hX_basic, hE_cube⟩ :=
    exists_fin_basicExpOpenCube_of_isExistentialDefinableIn_rexp hE
  choose Bl Kl hBl_ex hBl_fin hBl_front using fun l : Fin L ↦ hFront n (m l) (X l) (hX_basic l)
  let B' : Set (Fin (n + 1) → ℝ) := ⋃ l : Fin L, Bl l
  have hB'_ex : IsExistentialDefinableIn rexpFunctionFamily B' :=
    IsExistentialDefinableIn.iUnion Bl hBl_ex
  let K : ℕ := ∑ l : Fin L, Kl l
  have hB'_fin : ∀ v : Fin n → ℝ,
      ({w : ℝ | Fin.snoc v w ∈ B'}).Finite ∧ ({w : ℝ | Fin.snoc v w ∈ B'}).ncard ≤ K := by
    intro v
    have heq : {w : ℝ | Fin.snoc v w ∈ B'} = ⋃ l : Fin L, {w : ℝ | Fin.snoc v w ∈ Bl l} := by
      ext w; simp [B']
    rw [heq]
    have hfin : (⋃ l : Fin L, {w : ℝ | Fin.snoc v w ∈ Bl l}).Finite :=
      Set.finite_iUnion fun l ↦ (hBl_fin l v).1
    refine ⟨hfin, ?_⟩
    have hcard_le : ∀ (s : Finset (Fin L)),
        (⋃ l ∈ s, {w : ℝ | Fin.snoc v w ∈ Bl l}).ncard ≤ ∑ l ∈ s, Kl l := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hbi : (⋃ l ∈ insert a s, {w : ℝ | Fin.snoc v w ∈ Bl l}) =
            {w : ℝ | Fin.snoc v w ∈ Bl a} ∪ ⋃ l ∈ s, {w : ℝ | Fin.snoc v w ∈ Bl l} := by
          ext w; simp [Finset.mem_insert]
        rw [Finset.sum_insert ha, hbi]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hBl_fin a v).2 ih)
    simpa [K] using hcard_le Finset.univ
  let B : Set (Fin (n + 1) → ℝ) :=
    {z : Fin (n + 1) → ℝ | ∃ u : Fin (n + 1) → ℝ,
      u ∈ wOpenCube (n + 1) ∧ (∀ i : Fin (n + 1), z i * (1 - (u i) ^ 2) = u i) ∧ u ∈ B'}
  have hB_ex : IsExistentialDefinableIn rexpFunctionFamily B := by
    have h1 : IsExistentialDefinableIn rexpFunctionFamily
        {w : Fin ((n + 1) + (n + 1)) → ℝ | (w ∘ Fin.natAdd (n + 1)) ∈ wOpenCube (n + 1)} :=
      IsExistentialDefinableIn.of_isQFDefinableIn
        ((isQFDefinableIn_openUnitCube rexpFunctionFamily (n + 1)).preimage_coord
          (Fin.natAdd (n + 1)))
    have h2 : IsExistentialDefinableIn rexpFunctionFamily
        (⋂ i : Fin (n + 1), {w : Fin ((n + 1) + (n + 1)) → ℝ |
          w (Fin.castAdd (n + 1) i) * (1 - (w (Fin.natAdd (n + 1) i)) ^ 2) =
            w (Fin.natAdd (n + 1) i)}) :=
      IsExistentialDefinableIn.iInter _ fun i ↦
        IsExistentialDefinableIn.of_isQFDefinableIn (IsQFDefinableIn.eqLocus
          ((IsTermFun.proj (Fin.castAdd (n + 1) i)).mul
            ((IsTermFun.const 1).sub ((IsTermFun.proj (Fin.natAdd (n + 1) i)).pow 2)))
          (IsTermFun.proj (Fin.natAdd (n + 1) i)))
    have h3 : IsExistentialDefinableIn rexpFunctionFamily
        {w : Fin ((n + 1) + (n + 1)) → ℝ | (w ∘ Fin.natAdd (n + 1)) ∈ B'} :=
      hB'_ex.rexp_coord (Fin.natAdd (n + 1))
    refine ((h1.inter h2).inter h3).proj_append.of_eq (Set.ext fun z ↦ ?_)
    simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine exists_congr fun u ↦ ?_
    have hnat : Fin.append z u ∘ Fin.natAdd (n + 1) = u := funext (Fin.append_right z u)
    simp only [hnat, Fin.append_left, Fin.append_right]
    tauto
  have hB_mem_iff : ∀ z : Fin (n + 1) → ℝ, z ∈ B ↔ realToCubeVec z ∈ B' := by
    intro z
    constructor
    · rintro ⟨u, hu_cube, heq, huB'⟩
      have hu_eq : u = realToCubeVec z := by
        ext i
        have hci : cubeToReal (u i) = z i :=
          (cubeToReal_eq_iff (mem_wUnitCube_iff.mp hu_cube i)).mpr (heq i)
        rw [realToCubeVec_apply, ← hci, realToCube_cubeToReal (mem_wUnitCube_iff.mp hu_cube i)]
      rwa [← hu_eq]
    · intro hzB'
      refine ⟨realToCubeVec z, realToCubeVec_mem_openUnitCube z, fun i ↦ ?_, hzB'⟩
      exact (cubeToReal_eq_iff (realToCube_mem_Ioo (z i))).mp (cubeToReal_realToCube (z i))
  have hsnoc_rc : ∀ (x : Fin n → ℝ) (s : ℝ),
      realToCubeVec (Fin.snoc x s) = Fin.snoc (realToCubeVec x) (realToCube s) := by
    intro x s; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [realToCubeVec_apply]
  refine ⟨B, K, hB_ex, fun x ↦ ?_, fun x s hs ↦ ?_⟩
  · let S' : Set ℝ := {w : ℝ | Fin.snoc (realToCubeVec x) w ∈ B'}
    have hsub : {s : ℝ | Fin.snoc x s ∈ B} ⊆ cubeToReal '' S' := by
      intro s hs
      have hs' : realToCube s ∈ S' := by
        simpa [S', hB_mem_iff, hsnoc_rc] using hs
      exact ⟨realToCube s, hs', cubeToReal_realToCube s⟩
    have hS'_fin := hB'_fin (realToCubeVec x)
    exact ⟨(hS'_fin.1.image cubeToReal).subset hsub,
      (Set.ncard_le_ncard hsub (hS'_fin.1.image cubeToReal)).trans
        ((Set.ncard_image_le hS'_fin.1).trans hS'_fin.2)⟩
  · rw [Set.mem_ofPred_eq, hB_mem_iff, hsnoc_rc]
    have hslice_eq : realToCube '' {t : ℝ | Fin.snoc x t ∈ E} =
        ⋃ l : Fin L, {w : ℝ | ∃ y : Fin (m l) → ℝ,
          Fin.append (Fin.snoc (realToCubeVec x) w) y ∈ X l} := by
      ext w
      constructor
      · rintro ⟨t, htE, rfl⟩
        have hmem : Fin.snoc (realToCubeVec x) (realToCube t) ∈
            {u : Fin (n + 1) → ℝ | u ∈ wOpenCube (n + 1) ∧ cubeToRealVec u ∈ E} := by
          rw [← hsnoc_rc]
          exact ⟨realToCubeVec_mem_openUnitCube _, by rwa [cubeToRealVec_realToCubeVec]⟩
        rw [hE_cube] at hmem
        simpa using hmem
      · intro hw
        have hmem : Fin.snoc (realToCubeVec x) w ∈
            ⋃ l : Fin L, {u : Fin (n + 1) → ℝ | ∃ y : Fin (m l) → ℝ, Fin.append u y ∈ X l} := by
          simpa using hw
        rw [← hE_cube] at hmem
        have hw_Ioo : w ∈ Set.Ioo (-1 : ℝ) 1 := by
          simpa using mem_wUnitCube_iff.mp hmem.1 (Fin.last n)
        refine ⟨cubeToReal w, ?_, realToCube_cubeToReal hw_Ioo⟩
        have hc : cubeToRealVec (Fin.snoc (realToCubeVec x) w) = Fin.snoc x (cubeToReal w) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [cubeToRealVec_apply]
          · simp [cubeToRealVec_apply, realToCubeVec_apply, cubeToReal_realToCube]
        simpa [hc] using hmem.2
    have hfr := realToCube_mem_frontier_iff.mpr hs
    rw [hslice_eq] at hfr
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (frontier_iUnion_fin_subset _ hfr)
    exact Set.mem_iUnion.mpr ⟨l, hBl_front l (realToCubeVec x) ⟨hl, realToCube_mem_Ioo s⟩⟩

/-- **1D Slice-Boundary Induction Criterion**: if every basic exponential open-cube set projection
admits a uniformly finite existentially `rexp`-definable 1D slice-frontier capture inside `(-1, 1)`,
then `IsExistentialDefinableIn Real.rexpFunctionFamily` is closed under complement in every
dimension. -/
theorem isExistentialDefinableIn_rexp_compl_of_openCube_frontier
    (hFront : ∀ (n m : ℕ) (X : Set (Fin ((n + 1) + m) → ℝ)),
      IsBasicExpOpenCubeSet X →
      let E : Set (Fin (n + 1) → ℝ) := {z | ∃ y : Fin m → ℝ, Fin.append z y ∈ X}
      ∃ (B : Set (Fin (n + 1) → ℝ)) (K : ℕ),
        IsExistentialDefinableIn rexpFunctionFamily B ∧
        (∀ x : Fin n → ℝ, ({s : ℝ | Fin.snoc x s ∈ B}).Finite ∧
          ({s : ℝ | Fin.snoc x s ∈ B}).ncard ≤ K) ∧
        (∀ x : Fin n → ℝ, frontier {s : ℝ | Fin.snoc x s ∈ E} ∩ Set.Ioo (-1 : ℝ) 1 ⊆
          {s : ℝ | Fin.snoc x s ∈ B})) :
    ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn rexpFunctionFamily S →
        IsExistentialDefinableIn rexpFunctionFamily Sᶜ := by
  intro n
  induction n with
  | zero =>
    intro S _
    by_cases hne : Sᶜ.Nonempty
    · refine IsExistentialDefinableIn.univ.of_eq (Set.ext fun x ↦ ?_)
      rcases hne with ⟨y, hy⟩
      have hxy : x = y := Subsingleton.elim x y
      simp [hxy, hy]
    · exact IsExistentialDefinableIn.empty.of_eq (Set.not_nonempty_iff_eq_empty.mp hne).symm
  | succ n ih =>
    intro S hS
    obtain ⟨B, K, hB_ex, hB_fin, hB_front⟩ := exists_frontier_capture_all_of_openCube hFront hS
    let TupleB (k : ℕ) : Set (Fin (n + k) → ℝ) :=
      {z : Fin (n + k) → ℝ |
        (∀ i j : Fin k, i < j → z (Fin.natAdd n i) < z (Fin.natAdd n j)) ∧
        (∀ i : Fin k, Fin.snoc (z ∘ Fin.castAdd k) (z (Fin.natAdd n i)) ∈ B)}
    have hTupleB_ex : ∀ k : ℕ, IsExistentialDefinableIn rexpFunctionFamily (TupleB k) := fun k ↦ by
      have h1 : IsExistentialDefinableIn rexpFunctionFamily
          (⋂ p : Fin k × Fin k, if p.1 < p.2 then
            {z : Fin (n + k) → ℝ | z (Fin.natAdd n p.1) < z (Fin.natAdd n p.2)} else Set.univ) :=
        IsExistentialDefinableIn.iInter _ fun p ↦ by
          by_cases hlt : p.1 < p.2
          · simp only [hlt, ↓reduceIte]
            exact IsExistentialDefinableIn.of_isQFDefinableIn
              (IsQFDefinableIn.ltLocus (IsTermFun.proj _) (IsTermFun.proj _))
          · simp only [hlt, ↓reduceIte]; exact IsExistentialDefinableIn.univ
      have h2 : IsExistentialDefinableIn rexpFunctionFamily
          (⋂ i : Fin k, {z : Fin (n + k) → ℝ |
            Fin.snoc (z ∘ Fin.castAdd k) (z (Fin.natAdd n i)) ∈ B}) :=
        IsExistentialDefinableIn.iInter _ fun i ↦
          (hB_ex.rexp_coord (Fin.snoc (Fin.castAdd k) (Fin.natAdd n i))).of_eq (by
            ext z; simp only [Set.mem_ofPred_eq]
            exact iff_of_eq (congrArg (· ∈ B) (funext fun u ↦
              Fin.lastCases (by simp) (fun j ↦ by simp) u)))
      refine (h1.inter h2).of_eq (Set.ext fun z ↦ ?_)
      simp only [TupleB, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
      constructor
      · rintro ⟨hlt, hB⟩; refine ⟨fun i j hij ↦ ?_, hB⟩
        have := hlt i j; simp only [hij, ↓reduceIte] at this; exact this
      · rintro ⟨hlt, hB⟩; refine ⟨fun i j ↦ ?_, hB⟩
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; exact hlt i j hij
        · simp only [hij, ↓reduceIte]; trivial
    let G (k : ℕ) : Set (Fin n → ℝ) :=
      {x : Fin n → ℝ | ∃ b : Fin k → ℝ, Fin.append x b ∈ TupleB k}
    have hG_ex : ∀ k : ℕ, IsExistentialDefinableIn rexpFunctionFamily (G k) :=
      fun k ↦ (hTupleB_ex k).proj_append
    have hG_iff : ∀ (k : ℕ) (x : Fin n → ℝ), x ∈ G k ↔ k ≤ ({s : ℝ | Fin.snoc x s ∈ B}).ncard := by
      intro k x
      rw [le_ncard_iff_exists_strictMono (hB_fin x).1 k]
      simp only [G, TupleB, Set.mem_ofPred_eq]
      refine exists_congr fun b ↦ ?_
      have hleft : Fin.append x b ∘ Fin.castAdd k = x := funext (Fin.append_left x b)
      simp only [hleft, Fin.append_right]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 i j hij, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun i j hij ↦ h1 hij, h2⟩⟩
    let Ek (k : ℕ) : Set (Fin n → ℝ) := G k ∩ (G (k + 1))ᶜ
    have hEk_ex : ∀ k : ℕ, IsExistentialDefinableIn rexpFunctionFamily (Ek k) :=
      fun k ↦ (hG_ex k).inter (ih (G (k + 1)) (hG_ex (k + 1)))
    have hEk_iff : ∀ (k : ℕ) (x : Fin n → ℝ),
        x ∈ Ek k ↔ ({s : ℝ | Fin.snoc x s ∈ B}).ncard = k := by
      intro k x
      simp only [Ek, Set.mem_inter_iff, Set.mem_compl_iff, hG_iff]
      omega
    have liftInit : ∀ {T : Set (Fin n → ℝ)}, IsExistentialDefinableIn rexpFunctionFamily T →
        IsExistentialDefinableIn rexpFunctionFamily {z : Fin (n + 1) → ℝ | Fin.init z ∈ T} :=
      fun hT ↦ hT.rexp_coord Fin.castSucc
    have hSample_compl_ex : ∀ (k : ℕ) (τ : (Fin k → ℝ) → ℝ),
        IsTermFun rexpFunctionFamily τ →
        IsExistentialDefinableIn rexpFunctionFamily
          {x : Fin n → ℝ | ∃ b : Fin k → ℝ, Fin.append x b ∈ TupleB k ∧
            Fin.snoc x (τ b) ∈ S}ᶜ := fun k τ hτ ↦ by
      refine ih _ ?_
      have hS_comp : IsExistentialDefinableIn rexpFunctionFamily
          {w : Fin (n + k) → ℝ | Fin.snoc (w ∘ Fin.castAdd k) (τ (w ∘ Fin.natAdd n)) ∈ S} := by
        let g : Fin (n + 1) → (Fin (n + k) → ℝ) → ℝ :=
          Fin.snoc (fun i w ↦ w (Fin.castAdd k i)) (fun w ↦ τ (w ∘ Fin.natAdd n))
        have hg : ∀ i, IsTermFun rexpFunctionFamily (g i) := fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa only [g, Fin.snoc_last] using hτ.comp_coord (Fin.natAdd n)
          · simpa only [g, Fin.snoc_castSucc] using IsTermFun.proj (Fin.castAdd k j)
        refine (hS.comp g hg).of_eq (Set.ext fun w ↦ ?_)
        simp only [Set.mem_ofPred_eq]
        exact iff_of_eq (congrArg (· ∈ S) (funext fun i ↦
          Fin.lastCases (by simp [g]) (fun j ↦ by simp [g]) i))
      refine ((hTupleB_ex k).inter hS_comp).proj_append.of_eq (Set.ext fun x ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine exists_congr fun b ↦ ?_
      have hleft : Fin.append x b ∘ Fin.castAdd k = x := funext (Fin.append_left x b)
      have hright : Fin.append x b ∘ Fin.natAdd n = b := funext (Fin.append_right x b)
      rw [hleft, hright]
    have hPiece_ex : ∀ (k : ℕ) (C : Set (Fin n → ℝ)) (R : Set (Fin (k + 1) → ℝ)),
        IsExistentialDefinableIn rexpFunctionFamily C →
        IsQFDefinableIn rexpFunctionFamily R →
        IsExistentialDefinableIn rexpFunctionFamily
          {z : Fin (n + 1) → ℝ | Fin.init z ∈ Ek k ∧ Fin.init z ∈ C ∧
            ∃ b : Fin k → ℝ, Fin.append (Fin.init z) b ∈ TupleB k ∧
              Fin.snoc b (z (Fin.last n)) ∈ R} := fun k C R hC hR ↦ by
      let perm : Fin (n + k) → Fin ((n + 1) + k) :=
        Fin.addCases (fun i ↦ Fin.castAdd k i.castSucc) (fun j ↦ Fin.natAdd (n + 1) j)
      let permR : Fin (k + 1) → Fin ((n + 1) + k) :=
        Fin.snoc (fun j ↦ Fin.natAdd (n + 1) j) (Fin.castAdd k (Fin.last n))
      have hT_ex := (hTupleB_ex k).rexp_coord perm
      have hR_ex := IsExistentialDefinableIn.of_isQFDefinableIn (hR.preimage_coord permR)
      have hproj := (hT_ex.inter hR_ex).proj_append
      refine ((liftInit (hEk_ex k)).inter ((liftInit hC).inter hproj)).of_eq (Set.ext fun z ↦ ?_)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun b ↦ ?_
      have hp1 : Fin.append z b ∘ perm = Fin.append (Fin.init z) b := by
        ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
        · simp [perm, Fin.init]
        · simp [perm]
      have hp2 : Fin.append z b ∘ permR = Fin.snoc b (z (Fin.last n)) := by
        ext u; refine Fin.lastCases ?_ (fun j ↦ ?_) u <;> simp [permR]
      rw [hp1, hp2]
    let PieceK (k : ℕ) : Set (Fin (n + 1) → ℝ) :=
      match k with
      | 0 => {z : Fin (n + 1) → ℝ | Fin.init z ∈ Ek 0 ∧
          Fin.init z ∈ {x : Fin n → ℝ | Fin.snoc x 0 ∈ S}ᶜ}
      | k' + 1 =>
        let Cpt (j : Fin (k' + 1)) : Set (Fin n → ℝ) :=
          {x : Fin n → ℝ | ∃ b : Fin (k' + 1) → ℝ,
            Fin.append x b ∈ TupleB (k' + 1) ∧ Fin.snoc x (b j) ∈ S}ᶜ
        let Cleft : Set (Fin n → ℝ) :=
          {x : Fin n → ℝ | ∃ b : Fin (k' + 1) → ℝ,
            Fin.append x b ∈ TupleB (k' + 1) ∧ Fin.snoc x (b 0 - 1) ∈ S}ᶜ
        let Cright : Set (Fin n → ℝ) :=
          {x : Fin n → ℝ | ∃ b : Fin (k' + 1) → ℝ,
            Fin.append x b ∈ TupleB (k' + 1) ∧ Fin.snoc x (b (Fin.last k') + 1) ∈ S}ᶜ
        let Cmid (j : Fin k') : Set (Fin n → ℝ) :=
          {x : Fin n → ℝ | ∃ b : Fin (k' + 1) → ℝ,
            Fin.append x b ∈ TupleB (k' + 1) ∧
              Fin.snoc x ((b j.castSucc + b j.succ) / 2) ∈ S}ᶜ
        (⋃ j : Fin (k' + 1), {z : Fin (n + 1) → ℝ | Fin.init z ∈ Ek (k' + 1) ∧
            Fin.init z ∈ Cpt j ∧ ∃ b : Fin (k' + 1) → ℝ,
              Fin.append (Fin.init z) b ∈ TupleB (k' + 1) ∧ z (Fin.last n) = b j}) ∪
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ Ek (k' + 1) ∧ Fin.init z ∈ Cleft ∧
            ∃ b : Fin (k' + 1) → ℝ, Fin.append (Fin.init z) b ∈ TupleB (k' + 1) ∧
              z (Fin.last n) < b 0} ∪
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ Ek (k' + 1) ∧ Fin.init z ∈ Cright ∧
            ∃ b : Fin (k' + 1) → ℝ, Fin.append (Fin.init z) b ∈ TupleB (k' + 1) ∧
              b (Fin.last k') < z (Fin.last n)} ∪
        (⋃ j : Fin k', {z : Fin (n + 1) → ℝ | Fin.init z ∈ Ek (k' + 1) ∧
            Fin.init z ∈ Cmid j ∧ ∃ b : Fin (k' + 1) → ℝ,
              Fin.append (Fin.init z) b ∈ TupleB (k' + 1) ∧
                b j.castSucc < z (Fin.last n) ∧ z (Fin.last n) < b j.succ})
    have hPieceK_ex : ∀ k : ℕ, IsExistentialDefinableIn rexpFunctionFamily (PieceK k) := by
      intro k
      cases k with
      | zero =>
        have h0 : IsExistentialDefinableIn rexpFunctionFamily {x : Fin n → ℝ | Fin.snoc x 0 ∈ S} :=
          (hS.comp (Fin.snoc (fun i x ↦ x i) (fun _ ↦ 0)) (fun i ↦ by
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa using IsTermFun.const 0
            · simpa using IsTermFun.proj j)).of_eq (Set.ext fun x ↦ by
              simp only [Set.mem_ofPred_eq]
              exact iff_of_eq (congrArg (· ∈ S) (funext fun i ↦
                Fin.lastCases (by simp) (fun j ↦ by simp) i)))
        exact (liftInit (hEk_ex 0)).inter (liftInit (ih _ h0))
      | succ k' =>
        refine IsExistentialDefinableIn.union
          (IsExistentialDefinableIn.union (IsExistentialDefinableIn.union ?_ ?_) ?_) ?_
        · refine IsExistentialDefinableIn.iUnion _ fun j : Fin (k' + 1) ↦
            (hPiece_ex (k' + 1) _ {w : Fin ((k' + 1) + 1) → ℝ |
                w (Fin.last (k' + 1)) = w j.castSucc}
              (hSample_compl_ex (k' + 1) (fun b ↦ b j) (IsTermFun.proj j))
              (IsQFDefinableIn.eqLocus (IsTermFun.proj _) (IsTermFun.proj _))).of_eq (by
                ext z; simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc])
        · exact (hPiece_ex (k' + 1) _ {w : Fin ((k' + 1) + 1) → ℝ |
              w (Fin.last (k' + 1)) < w (0 : Fin (k' + 1)).castSucc}
            (hSample_compl_ex (k' + 1) (fun b ↦ b 0 - 1)
              ((IsTermFun.proj 0).sub (IsTermFun.const 1)))
            (IsQFDefinableIn.ltLocus (IsTermFun.proj _) (IsTermFun.proj _))).of_eq (by
              ext z; simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc])
        · exact (hPiece_ex (k' + 1) _ {w : Fin ((k' + 1) + 1) → ℝ |
              w (Fin.last k').castSucc < w (Fin.last (k' + 1))}
            (hSample_compl_ex (k' + 1) (fun b ↦ b (Fin.last k') + 1)
              ((IsTermFun.proj (Fin.last k')).add (IsTermFun.const 1)))
            (IsQFDefinableIn.ltLocus (IsTermFun.proj _) (IsTermFun.proj _))).of_eq (by
              ext z; simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc])
        · refine IsExistentialDefinableIn.iUnion _ fun j : Fin k' ↦
            (hPiece_ex (k' + 1) _ {w : Fin ((k' + 1) + 1) → ℝ |
                w j.castSucc.castSucc < w (Fin.last (k' + 1)) ∧
                w (Fin.last (k' + 1)) < w j.succ.castSucc}
              (hSample_compl_ex (k' + 1) (fun b ↦ (b j.castSucc + b j.succ) / 2)
                ((((IsTermFun.proj j.castSucc).add (IsTermFun.proj j.succ)).mul
                  (IsTermFun.const (1 / 2))).of_eq (funext fun b ↦ by ring)))
              ((IsQFDefinableIn.ltLocus (IsTermFun.proj _) (IsTermFun.proj _)).inter
                (IsQFDefinableIn.ltLocus (IsTermFun.proj _) (IsTermFun.proj _)))).of_eq (by
                  ext z; simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc])
    refine (IsExistentialDefinableIn.iUnion (fun k : Fin (K + 1) ↦ PieceK k.val)
      fun k ↦ hPieceK_ex k.val).of_eq (Set.ext fun z ↦ ?_)
    set x : Fin n → ℝ := Fin.init z
    set s : ℝ := z (Fin.last n)
    have hz_eq : Fin.snoc x s = z := Fin.snoc_init_self z
    set Bx : Set ℝ := {t : ℝ | Fin.snoc x t ∈ B}
    set Sx : Set ℝ := {t : ℝ | Fin.snoc x t ∈ S}
    have hBx_fin : Bx.Finite := (hB_fin x).1
    have hBx_card_le : Bx.ncard ≤ K := (hB_fin x).2
    have hTuple_iff : ∀ {k : ℕ} (hk : Bx.ncard = k) (b : Fin k → ℝ),
        Fin.append x b ∈ TupleB k ↔ StrictMono b ∧ Set.range b = Bx := by
      intro k hk b
      have hleft : Fin.append x b ∘ Fin.castAdd k = x := funext (Fin.append_left x b)
      simp only [TupleB, Set.mem_ofPred_eq, hleft, Fin.append_right]
      constructor
      · rintro ⟨h1, h2⟩
        have hm : StrictMono b := fun _ _ hij ↦ h1 _ _ hij
        exact ⟨hm, strictMono_range_eq_of_subset_ncard hBx_fin hk hm h2⟩
      · rintro ⟨hm, hr⟩
        refine ⟨fun _ _ hij ↦ hm hij, fun i ↦ ?_⟩
        have hi : b i ∈ Bx := hr ▸ ⟨i, rfl⟩
        exact hi
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨k, hklt⟩, hzP⟩
      cases k with
      | zero =>
        rcases hzP with ⟨hx0, hxnot⟩
        have hcard0 : Bx.ncard = 0 := (hEk_iff 0 x).mp hx0
        have hBx_empty : Bx = ∅ := (Set.ncard_eq_zero hBx_fin).mp hcard0
        have hdisj : Disjoint (Set.univ : Set ℝ) (frontier Sx) :=
          Set.disjoint_iff.mpr fun t ⟨_, htf⟩ ↦ by
            have : t ∈ Bx := hB_front x htf; rw [hBx_empty] at this; exact this
        intro hzS
        have hsSx : s ∈ Sx := by simpa [Sx, hz_eq] using hzS
        have h0Sx : (0 : ℝ) ∈ Sx :=
          (mem_iff_of_isConnected_disjoint_frontier isConnected_univ hdisj
            (Set.mem_univ 0) (Set.mem_univ s)).mpr hsSx
        exact hxnot h0Sx
      | succ k' =>
        intro hzS
        have hsSx : s ∈ Sx := by simpa [Sx, hz_eq] using hzS
        rcases hzP with ((hpt | hleft) | hright) | hmid
        · rcases Set.mem_iUnion.mp hpt with ⟨j, _, hC, b, hbT, hsb⟩
          refine hC ⟨b, hbT, ?_⟩
          change b j ∈ Sx
          rwa [← hsb]
        · rcases hleft with ⟨hxE, hC, b, hbT, hlt⟩
          have hcard := (hEk_iff (k' + 1) x).mp hxE
          obtain ⟨hb_mono, hb_range⟩ := (hTuple_iff hcard b).mp hbT
          have hdisj : Disjoint (Set.Iio (b 0)) (frontier Sx) :=
            Set.disjoint_left.mpr fun t ht htf ↦ by
              have htB : t ∈ Bx := hB_front x htf
              rw [← hb_range] at htB; rcases htB with ⟨i, rfl⟩
              exact not_lt.mpr (hb_mono.monotone (Fin.zero_le i)) ht
          have hmem : b 0 - 1 ∈ Sx :=
            (mem_iff_of_isConnected_disjoint_frontier isConnected_Iio hdisj
              (by linarith : b 0 - 1 < b 0) hlt).mpr hsSx
          exact hC ⟨b, hbT, hmem⟩
        · rcases hright with ⟨hxE, hC, b, hbT, hgt⟩
          have hcard := (hEk_iff (k' + 1) x).mp hxE
          obtain ⟨hb_mono, hb_range⟩ := (hTuple_iff hcard b).mp hbT
          have hdisj : Disjoint (Set.Ioi (b (Fin.last k'))) (frontier Sx) :=
            Set.disjoint_left.mpr fun t ht htf ↦ by
              have htB : t ∈ Bx := hB_front x htf
              rw [← hb_range] at htB; rcases htB with ⟨i, rfl⟩
              exact not_lt.mpr (hb_mono.monotone (Fin.le_last i)) ht
          have hmem : b (Fin.last k') + 1 ∈ Sx :=
            (mem_iff_of_isConnected_disjoint_frontier isConnected_Ioi hdisj
              (by linarith : b (Fin.last k') < b (Fin.last k') + 1) hgt).mpr hsSx
          exact hC ⟨b, hbT, hmem⟩
        · rcases Set.mem_iUnion.mp hmid with ⟨j, hxE, hC, b, hbT, hlo, hhi⟩
          have hcard := (hEk_iff (k' + 1) x).mp hxE
          obtain ⟨hb_mono, hb_range⟩ := (hTuple_iff hcard b).mp hbT
          have hdisj : Disjoint (Set.Ioo (b j.castSucc) (b j.succ)) (frontier Sx) :=
            Set.disjoint_left.mpr fun t ⟨ht1, ht2⟩ htf ↦ by
              have htB : t ∈ Bx := hB_front x htf
              rw [← hb_range] at htB; rcases htB with ⟨i, rfl⟩
              have hi_gt : j.val < i.val := hb_mono.lt_iff_lt.mp ht1
              have hi_lt : i.val < j.val + 1 := hb_mono.lt_iff_lt.mp ht2
              omega
          have hbj_lt : b j.castSucc < b j.succ := hb_mono (Fin.castSucc_lt_succ (i := j))
          have hmid_in : (b j.castSucc + b j.succ) / 2 ∈ Set.Ioo (b j.castSucc) (b j.succ) :=
            ⟨by linarith, by linarith⟩
          have hmem : (b j.castSucc + b j.succ) / 2 ∈ Sx :=
            (mem_iff_of_isConnected_disjoint_frontier (isConnected_Ioo hbj_lt) hdisj hmid_in
              ⟨hlo, hhi⟩).mpr hsSx
          exact hC ⟨b, hbT, hmem⟩
    · intro hznotS
      have hsnotSx : s ∉ Sx := fun h ↦ hznotS (by simpa [Sx, hz_eq] using h)
      obtain ⟨k0, hcard⟩ : ∃ k0, Bx.ncard = k0 := ⟨Bx.ncard, rfl⟩
      have hk0_le : k0 ≤ K := hcard ▸ hBx_card_le
      refine ⟨⟨k0, Nat.lt_succ_of_le hk0_le⟩, ?_⟩
      cases k0 with
      | zero =>
        have hBx_empty : Bx = ∅ := (Set.ncard_eq_zero hBx_fin).mp hcard
        have hdisj : Disjoint (Set.univ : Set ℝ) (frontier Sx) :=
          Set.disjoint_iff.mpr fun t ⟨_, htf⟩ ↦ by
            have : t ∈ Bx := hB_front x htf; rw [hBx_empty] at this; exact this
        refine ⟨(hEk_iff 0 x).mpr hcard, fun h0 ↦ hsnotSx ?_⟩
        exact (mem_iff_of_isConnected_disjoint_frontier isConnected_univ hdisj
          (Set.mem_univ 0) (Set.mem_univ s)).mp h0
      | succ k' =>
        obtain ⟨b, ⟨hb_mono, hb_range⟩, hb_uniq⟩ :=
          exists_unique_strictMono_of_ncard_eq hBx_fin hcard
        have hbT : Fin.append x b ∈ TupleB (k' + 1) := (hTuple_iff hcard b).mpr ⟨hb_mono, hb_range⟩
        have hb_only : ∀ b' : Fin (k' + 1) → ℝ, Fin.append x b' ∈ TupleB (k' + 1) → b' = b :=
          fun b' hb' ↦ hb_uniq b' ((hTuple_iff hcard b').mp hb')
        have hxE : x ∈ Ek (k' + 1) := (hEk_iff (k' + 1) x).mpr hcard
        by_cases hsB : ∃ j : Fin (k' + 1), s = b j
        · rcases hsB with ⟨j, hsb⟩
          left; left; left
          refine Set.mem_iUnion.mpr ⟨j, hxE, ?_, b, hbT, hsb⟩
          rintro ⟨b', hb'T, hb'S⟩
          rw [hb_only b' hb'T, ← hsb] at hb'S
          exact hsnotSx hb'S
        · push Not at hsB
          by_cases hlt0 : s < b 0
          · left; left; right
            have hdisj : Disjoint (Set.Iio (b 0)) (frontier Sx) :=
              Set.disjoint_left.mpr fun t ht htf ↦ by
                have htB : t ∈ Bx := hB_front x htf
                rw [← hb_range] at htB; rcases htB with ⟨i, rfl⟩
                exact not_lt.mpr (hb_mono.monotone (Fin.zero_le i)) ht
            refine ⟨hxE, ?_, b, hbT, hlt0⟩
            rintro ⟨b', hb'T, hb'S⟩
            rw [hb_only b' hb'T] at hb'S
            exact hsnotSx ((mem_iff_of_isConnected_disjoint_frontier isConnected_Iio hdisj
              (by linarith : b 0 - 1 < b 0) hlt0).mp hb'S)
          · by_cases hgtL : b (Fin.last k') < s
            · left; right
              have hdisj : Disjoint (Set.Ioi (b (Fin.last k'))) (frontier Sx) :=
                Set.disjoint_left.mpr fun t ht htf ↦ by
                  have htB : t ∈ Bx := hB_front x htf
                  rw [← hb_range] at htB; rcases htB with ⟨i, rfl⟩
                  exact not_lt.mpr (hb_mono.monotone (Fin.le_last i)) ht
              refine ⟨hxE, ?_, b, hbT, hgtL⟩
              rintro ⟨b', hb'T, hb'S⟩
              rw [hb_only b' hb'T] at hb'S
              exact hsnotSx ((mem_iff_of_isConnected_disjoint_frontier isConnected_Ioi hdisj
                (by linarith : b (Fin.last k') < b (Fin.last k') + 1) hgtL).mp hb'S)
            · right
              have hle0 : b 0 < s := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm (hsB 0))
              have hleL : s < b (Fin.last k') := lt_of_le_of_ne (not_lt.mp hgtL) (hsB (Fin.last k'))
              let I : Finset (Fin (k' + 1)) := Finset.univ.filter (fun i ↦ b i < s)
              have hI_ne : I.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle0⟩⟩
              let m0 : Fin (k' + 1) := I.max' hI_ne
              have hm0_lt : b m0 < s := (Finset.mem_filter.mp (Finset.max'_mem I hI_ne)).2
              have hm0_ne_last : m0 ≠ Fin.last k' := fun h ↦ by rw [h] at hm0_lt; linarith
              have hm0_val : m0.val < k' :=
                lt_of_le_of_ne (Nat.lt_succ_iff.mp m0.isLt) (fun h ↦ hm0_ne_last (Fin.ext h))
              let j : Fin k' := ⟨m0.val, hm0_val⟩
              have hj_cast : j.castSucc = m0 := Fin.ext rfl
              have hj_succ_gt : s < b j.succ := by
                have hnot : j.succ ∉ I := fun hmem ↦ by
                  have hle := Finset.le_max' I j.succ hmem
                  change m0.val + 1 ≤ m0.val at hle
                  omega
                have hge : s ≤ b j.succ := not_lt.mp fun h ↦
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                exact lt_of_le_of_ne hge (hsB j.succ)
              have hdisj : Disjoint (Set.Ioo (b j.castSucc) (b j.succ)) (frontier Sx) :=
                Set.disjoint_left.mpr fun t ⟨ht1, ht2⟩ htf ↦ by
                  have htB : t ∈ Bx := hB_front x htf
                  rw [← hb_range] at htB; rcases htB with ⟨i, rfl⟩
                  have hi_gt : j.val < i.val := hb_mono.lt_iff_lt.mp ht1
                  have hi_lt : i.val < j.val + 1 := hb_mono.lt_iff_lt.mp ht2
                  omega
              have hbj_lt : b j.castSucc < b j.succ := hb_mono (Fin.castSucc_lt_succ (i := j))
              have hmid_in : (b j.castSucc + b j.succ) / 2 ∈ Set.Ioo (b j.castSucc) (b j.succ) :=
                ⟨by linarith, by linarith⟩
              refine Set.mem_iUnion.mpr ⟨j, hxE, ?_, b, hbT, hj_cast ▸ hm0_lt, hj_succ_gt⟩
              rintro ⟨b', hb'T, hb'S⟩
              rw [hb_only b' hb'T] at hb'S
              exact hsnotSx ((mem_iff_of_isConnected_disjoint_frontier (isConnected_Ioo hbj_lt)
                hdisj hmid_in ⟨hj_cast ▸ hm0_lt, hj_succ_gt⟩).mp hb'S)

end Real
