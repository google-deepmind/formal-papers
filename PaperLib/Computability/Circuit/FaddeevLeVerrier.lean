/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.Computability.Circuit.StraightLineProgram

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier

/-!
# Faddeev–Le Verrier Straight-Line Programs for Determinant and Adjugate

This module constructs an explicit division-free algebraic straight-line program of size
$O(n^4)$ computing the universal determinant $\det(A)$ and all $n^2$ entries of the universal
adjugate $\mathrm{adj}(A)$ of an $n \times n$ generic matrix $A$ over any commutative
$\mathbb{Q}$-algebra $K$, using the Faddeev–Le Verrier recurrence (1840), together with
compositional extensions computing $\det(J)$ and $\mathrm{adj}(J) \cdot v$ for any matrix $J$
and vector $v$ already represented by a straight-line program.

## Main definitions

- `Computability.genericMatrix`: the `n × n` universal indeterminate matrix over `K` in
  `MvPolynomial (Fin (n * n)) K`.

## Main results

- `Computability.genericMatrix_def`, `Computability.genericMatrix_apply`: definitional and
  entrywise characterization of `genericMatrix`.
- `Computability.map_aeval_genericMatrix`, `Computability.aeval_genericMatrix_det`,
  `Computability.aeval_genericMatrix_adjugate`: universal specialization of `genericMatrix`, its
  determinant, and its adjugate entries in any commutative `K`-algebra.
- `Computability.StraightLineProgram.exists_slp_det_adjugate`,
  `Computability.StraightLineProgram.exists_slp_det_adjugate_le`,
  `Computability.StraightLineProgram.evalNodes_det_adjugate`: `O(n^4)`-gate division-free
  straight-line program simultaneously computing the universal determinant and adjugate, together
  with its evaluation corollary.
- `Computability.StraightLineProgram.exists_slp_det_and_adjugate_mulVec`,
  `Computability.StraightLineProgram.exists_slp_det_and_adjugate_mulVec_le`,
  `Computability.StraightLineProgram.evalNodes_det_and_adjugate_mulVec`: compositional extension
  computing `J.det` and `J.adjugate *ᵥ v` in `O(n^4)` additional gates, together with its
  evaluation corollary.

## References

- U. J. J. Le Verrier, *Sur les variations séculaires des éléments des orbites pour les sept
  planètes principales*, Journal de Mathématiques Pures et Appliquées 5 (1840), 220–254.
- L. Csanky, *Fast parallel matrix inversion algorithms*, SIAM Journal on Computing 5 (1976),
  618–623, doi:10.1137/0205040.
- S. J. Berkowitz, *On computing the determinant in small parallel time using a small number of
  processors*, Information Processing Letters 18 (1984), 147–150,
  doi:10.1016/0020-0190(84)90018-8.
- M. Mahajan and V. Vinay, *Determinant: Combinatorics, Algorithms, and Complexity*, Chicago
  Journal of Theoretical Computer Science (1997), Article 5.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften 315, Springer, 1997, ISBN 3-540-60582-7.
- X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science, Now Publishers, 2010,
  doi:10.1561/9781601984814.
* Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial
  Rings*, arXiv:2504.21708 (2025) (source licensed under CC BY 4.0).

## Tags

straight-line program, algebraic circuit, Faddeev-Le Verrier, determinant, adjugate
-/

public section

namespace Computability

open scoped Matrix

/-! ### Universal Indeterminate Matrix and Specialization -/

/-- The `n × n` universal indeterminate matrix over `K`, whose `(i, j)`-th entry is the variable
`MvPolynomial.X (finProdFinEquiv (i, j))` in `MvPolynomial (Fin (n * n)) K`. -/
noncomputable def genericMatrix (K : Type*) [CommSemiring K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (finProdFinEquiv (i, j))

/-- Definitional unfolding of `genericMatrix`. -/
theorem genericMatrix_def (K : Type*) [CommSemiring K] (n : ℕ) :
    genericMatrix K n = Matrix.of fun i j ↦ MvPolynomial.X (finProdFinEquiv (i, j)) := by rfl

/-- Entrywise evaluation of `genericMatrix`. -/
@[simp] theorem genericMatrix_apply (K : Type*) [CommSemiring K] (n : ℕ) (i j : Fin n) :
    genericMatrix K n i j = MvPolynomial.X (finProdFinEquiv (i, j)) := by rfl

section GenericSpecialization

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Evaluating the entries of `genericMatrix K n` at the flattened entries of `M` recovers `M`. -/
theorem map_aeval_genericMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    (genericMatrix K n).map
      (MvPolynomial.aeval fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      M := by
  ext i j
  simp only [Matrix.map_apply, genericMatrix_apply, MvPolynomial.aeval_X, Equiv.symm_apply_apply]

/-- Evaluating `(genericMatrix K n).det` at the flattened entries of `M` yields `M.det`. -/
theorem aeval_genericMatrix_det {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    MvPolynomial.aeval
      (fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (genericMatrix K n).det = M.det := by
  let φ : MvPolynomial (Fin (n * n)) K →+* A :=
    (MvPolynomial.aeval
      (fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).toRingHom
  change φ (genericMatrix K n).det = M.det
  rw [RingHom.map_det]
  have hmap : φ.mapMatrix (genericMatrix K n) = M := map_aeval_genericMatrix M
  rw [hmap]

/-- Evaluating `((genericMatrix K n).adjugate i j)` at the flattened entries of `M` yields
`M.adjugate i j`. -/
theorem aeval_genericMatrix_adjugate {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    MvPolynomial.aeval
      (fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      ((genericMatrix K n).adjugate i j) = M.adjugate i j := by
  let φ : MvPolynomial (Fin (n * n)) K →+* A :=
    (MvPolynomial.aeval
      (fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)).toRingHom
  have hadj := congrArg (fun N ↦ N i j) (RingHom.map_adjugate φ (genericMatrix K n))
  have hmap : φ.mapMatrix (genericMatrix K n) = M := map_aeval_genericMatrix M
  rw [hmap] at hadj
  simpa [φ, RingHom.mapMatrix_apply, Matrix.map_apply] using hadj

end GenericSpecialization

/-! ### Internal Straight-Line Program Building Blocks -/

section Helpers

variable {K : Type*} [CommRing K]

/-- Appends `M` inner products of length `d` (`2 * d * M` gates total) onto `γ`, preserving all
prior nodes. -/
private lemma appendDotProducts {N L d : ℕ} (γ : StraightLineProgram K N L)
    (zeroIdx : Fin (N + L)) (hzero : γ.polyNodes zeroIdx = 0) :
    ∀ {M : ℕ} (a b : Fin M → Fin d → Fin (N + L)),
      ∃ (L' : ℕ) (_ : L' = L + 2 * d * M) (γ' : StraightLineProgram K N L')
        (outIdx : Fin M → Fin (N + L')),
        (∀ k : Fin (N + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
        (∀ r : Fin M, γ'.polyNodes (outIdx r) =
          ∑ j : Fin d, γ.polyNodes (a r j) * γ.polyNodes (b r j))
  | 0, _, _ =>
    ⟨L, by simp, γ, fun r ↦ r.elim0, fun _ ↦ rfl, fun r ↦ r.elim0⟩
  | m + 1, a, b => by
    obtain ⟨L₁, hL₁, γ₁, out₁, hpres₁, hval₁⟩ :=
      appendDotProducts γ zeroIdx hzero (fun r ↦ a r.castSucc) (fun r ↦ b r.castSucc)
    let z₁ : Fin (N + L₁) := ⟨zeroIdx.val, by omega⟩
    have hz₁ : γ₁.polyNodes z₁ = 0 := (hpres₁ zeroIdx).trans hzero
    let aLast : Fin d → Fin (N + L₁) := fun j ↦ ⟨(a (Fin.last m) j).val, by omega⟩
    let bLast : Fin d → Fin (N + L₁) := fun j ↦ ⟨(b (Fin.last m) j).val, by omega⟩
    let γ₂ : StraightLineProgram K N (L₁ + 2 * d) := γ₁.dotProductNodes z₁ aLast bLast
    have hL₂ : L₁ + 2 * d = L + 2 * d * (m + 1) := by rw [hL₁]; ring
    let out₂ : Fin (m + 1) → Fin (N + (L₁ + 2 * d)) := fun r ↦
      if h : r.val < m then
        ⟨(out₁ ⟨r.val, h⟩).val, by omega⟩
      else
        StraightLineProgram.dotProductOutIdx z₁ d
    refine ⟨L₁ + 2 * d, hL₂, γ₂, out₂, ?_, ?_⟩
    · intro k
      exact (γ₁.dotProductNodes_polyNodes_castLE z₁ aLast bLast ⟨k.val, by omega⟩).trans
        (hpres₁ k)
    · intro r
      by_cases h : r.val < m
      · have hout : out₂ r = ⟨(out₁ ⟨r.val, h⟩).val, by omega⟩ := dite_eq_left h
        have hr : (⟨r.val, h⟩ : Fin m).castSucc = r := by ext; rfl
        rw [hout, γ₁.dotProductNodes_polyNodes_castLE z₁ aLast bLast (out₁ ⟨r.val, h⟩),
          hval₁ ⟨r.val, h⟩, hr]
      · have hout : out₂ r = StraightLineProgram.dotProductOutIdx z₁ d := dite_eq_right h
        have hr : r = Fin.last m := by ext; simp only [Fin.val_last]; omega
        rw [hout, hr, γ₁.dotProductNodes_polyNodes_outIdx z₁ aLast bLast hz₁]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hpres₁ (a (Fin.last m) j), hpres₁ (b (Fin.last m) j)]

/-- Appends `M` instructions depending only on the existing `N + L` nodes of `γ`, preserving all
prior nodes and evaluating each appended node to `(f r).eval γ.polyNodes`. -/
private lemma appendInstrFamily {N L : ℕ} (γ : StraightLineProgram K N L) :
    ∀ {M : ℕ} (f : Fin M → SLPInstr K (N + L)),
      ∃ (L' : ℕ) (_ : L' = L + M) (γ' : StraightLineProgram K N L')
        (outIdx : Fin M → Fin (N + L')),
        (∀ k : Fin (N + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
        (∀ r : Fin M, γ'.polyNodes (outIdx r) = (f r).eval γ.polyNodes)
  | 0, _ =>
    ⟨L, by simp, γ, fun r ↦ r.elim0, fun _ ↦ rfl, fun r ↦ r.elim0⟩
  | m + 1, f => by
    obtain ⟨L₁, hL₁, γ₁, out₁, hpres₁, hval₁⟩ :=
      appendInstrFamily γ (fun r ↦ f r.castSucc)
    let instr : SLPInstr K (N + L₁) :=
      (f (Fin.last m)).mapIdx fun k ↦ ⟨k.val, by omega⟩
    let γ₂ : StraightLineProgram K N (L₁ + 1) := γ₁.snoc instr
    let out₂ : Fin (m + 1) → Fin (N + (L₁ + 1)) := fun r ↦
      if h : r.val < m then
        ⟨(out₁ ⟨r.val, h⟩).val, by omega⟩
      else
        StraightLineProgram.lastIdx N L₁
    refine ⟨L₁ + 1, by omega, γ₂, out₂, ?_, ?_⟩
    · intro k
      exact (γ₁.polyNodes_snoc_castLE instr ⟨k.val, by omega⟩).trans (hpres₁ k)
    · intro r
      by_cases h : r.val < m
      · have hout : out₂ r = ⟨(out₁ ⟨r.val, h⟩).val, by omega⟩ := dite_eq_left h
        have hr : (⟨r.val, h⟩ : Fin m).castSucc = r := by ext; rfl
        rw [hout, StraightLineProgram.polyNodes_snoc_castLE, hval₁ ⟨r.val, h⟩, hr]
      · have hout : out₂ r = StraightLineProgram.lastIdx N L₁ := dite_eq_right h
        have hr : r = Fin.last m := by ext; simp only [Fin.val_last]; omega
        rw [hout, hr, StraightLineProgram.polyNodes_snoc_last, SLPInstr.eval_mapIdx]
        have hfun : (fun k : Fin (N + L) ↦ γ₁.polyNodes ⟨k.val, by omega⟩) = γ.polyNodes :=
          funext hpres₁
        rw [hfun]

/-- Appends `M` scalar-multiplication gates scaling `idx r` by `s : K`, preserving all prior
nodes. -/
private lemma appendScalarMulFamily {N L M : ℕ} (γ : StraightLineProgram K N L) (s : K)
    (idx : Fin M → Fin (N + L)) :
    ∃ (L' : ℕ) (_ : L' = L + M) (γ' : StraightLineProgram K N L')
      (outIdx : Fin M → Fin (N + L')),
      (∀ k : Fin (N + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      (∀ r : Fin M, γ'.polyNodes (outIdx r) = MvPolynomial.C s * γ.polyNodes (idx r)) := by
  obtain ⟨L', hL', γ', outIdx, hpres, hval⟩ :=
    appendInstrFamily γ (fun r ↦ SLPInstr.scalarOp .mul s (idx r))
  refine ⟨L', hL', γ', outIdx, hpres, fun r ↦ ?_⟩
  rw [hval r, SLPInstr.eval_scalarOp, ArithOp.eval_mul]
  rfl

/-- Appends `n` addition gates to compute `P + c • 1` from node indices for `P` and `c`. -/
private lemma appendDiagAdd {N L n : ℕ} (γ : StraightLineProgram K N L)
    (PIdx : Fin n → Fin n → Fin (N + L)) (cIdx : Fin (N + L)) :
    ∃ (L' : ℕ) (_ : L' = L + n) (γ' : StraightLineProgram K N L')
      (QIdx : Fin n → Fin n → Fin (N + L')),
      (∀ k : Fin (N + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      (∀ i j : Fin n, γ'.polyNodes (QIdx i j) =
        (Matrix.of (fun r s ↦ γ.polyNodes (PIdx r s)) + γ.polyNodes cIdx • 1) i j) := by
  obtain ⟨L', hL', γ', diagIdx, hpres, hdiag⟩ :=
    appendInstrFamily γ (fun i : Fin n ↦ SLPInstr.binaryOp .add (PIdx i i) cIdx)
  let QIdx : Fin n → Fin n → Fin (N + L') := fun i j ↦
    if i = j then diagIdx i else ⟨(PIdx i j).val, by omega⟩
  refine ⟨L', hL', γ', QIdx, hpres, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    have hq : QIdx i i = diagIdx i := ite_eq_left rfl
    rw [hq, hdiag i, SLPInstr.eval_binaryOp, ArithOp.eval_add]
    simp
  · have hq : QIdx i j = ⟨(PIdx i j).val, by omega⟩ := ite_eq_right hij
    rw [hq, hpres (PIdx i j)]
    simp [hij]

/-- Rational division identity in `MvPolynomial σ K` when `[Algebra ℚ K]`: multiplying
`-((m + 1) * x)` by `C (algebraMap ℚ K (-(1 / (m + 1 : ℚ))))` recovers `x`. -/
private lemma C_neg_inv_nat_mul_neg_trace [Algebra ℚ K] {σ : Type*} (m : ℕ)
    (x t : MvPolynomial σ K) (h : ((m + 1 : ℕ) : MvPolynomial σ K) * x = -t) :
    MvPolynomial.C (algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))) * t = x := by
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hcast : ((m + 1 : ℕ) : MvPolynomial σ K) =
      MvPolynomial.C (algebraMap ℚ K ((m + 1 : ℕ) : ℚ)) := by
    simp
  have hinv : MvPolynomial.C (algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))) *
      ((m + 1 : ℕ) : MvPolynomial σ K) = -1 := by
    rw [hcast, ← map_mul, ← map_mul]
    have hq : -(1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ) = -1 := by
      field_simp [hm]
    rw [hq, map_neg, map_one, map_neg, map_one]
  calc
    MvPolynomial.C (algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))) * t
      = -(MvPolynomial.C (algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))) * (-t)) := by ring
    _ = -(MvPolynomial.C (algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))) *
          (((m + 1 : ℕ) : MvPolynomial σ K) * x)) := by rw [← h]
    _ = -((MvPolynomial.C (algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))) *
          ((m + 1 : ℕ) : MvPolynomial σ K)) * x) := by ring
    _ = -((-1 : MvPolynomial σ K) * x) := by rw [hinv]
    _ = x := by ring

/-- Iterative Faddeev–Le Verrier straight-line program computing `A.faddeevMatrix m` in
`2 + m * (2 * n ^ 3 + 2 * n + 1)` gates for `A = genericMatrix K n` and `0 < n`. -/
private lemma faddeevIter [Algebra ℚ K] {n : ℕ} (hn : 0 < n) :
    ∀ m : ℕ,
      ∃ (L : ℕ) (_ : L = 2 + m * (2 * n ^ 3 + 2 * n + 1))
        (γ : StraightLineProgram K (n * n) L)
        (zeroIdx : Fin (n * n + L))
        (MIdx : Fin n → Fin n → Fin (n * n + L)),
        γ.polyNodes zeroIdx = 0 ∧
        ∀ i j : Fin n, γ.polyNodes (MIdx i j) = (genericMatrix K n).faddeevMatrix m i j
  | 0 => by
    -- Base step: synthesize constants 0 and 1 to represent `B₀(A) = Iₙ` in 2 gates.
    have hn2 : 0 < n * n := Nat.mul_pos hn hn
    let γ₀ : StraightLineProgram K (n * n) 0 := .nil
    let γ₁ : StraightLineProgram K (n * n) 1 := γ₀.appendZero hn2
    let z₁ : Fin (n * n + 1) := StraightLineProgram.lastIdx (n * n) 0
    have hz₁ : γ₁.polyNodes z₁ = 0 := γ₀.polyNodes_appendZero_last hn2
    let γ₂ : StraightLineProgram K (n * n) 2 := γ₁.appendOne z₁
    let z₂ : Fin (n * n + 2) := ⟨z₁.val, by omega⟩
    let o₂ : Fin (n * n + 2) := StraightLineProgram.lastIdx (n * n) 1
    have hz₂ : γ₂.polyNodes z₂ = 0 := (γ₁.polyNodes_appendOne_castLE z₁ z₁).trans hz₁
    have ho₂ : γ₂.polyNodes o₂ = 1 := γ₁.polyNodes_appendOne_last z₁ hz₁
    let MIdx : Fin n → Fin n → Fin (n * n + 2) := fun i j ↦ if i = j then o₂ else z₂
    refine ⟨2, by simp, γ₂, z₂, MIdx, hz₂, fun i j ↦ ?_⟩
    rw [Matrix.faddeevMatrix_zero]
    by_cases hij : i = j
    · subst hij
      have hm : MIdx i i = o₂ := ite_eq_left rfl
      rw [hm, ho₂]
      simp
    · have hm : MIdx i j = z₂ := ite_eq_right hij
      rw [hm, hz₂]
      simp [hij]
  | m + 1 => by
    obtain ⟨L, hL, γ, zeroIdx, MIdx, hzero, hM⟩ := faddeevIter hn m
    let A := genericMatrix K n
    let AIdx : Fin n → Fin n → Fin (n * n + L) := fun i j ↦
      StraightLineProgram.varIdx L (finProdFinEquiv (i, j))
    have hA : ∀ i j : Fin n, γ.polyNodes (AIdx i j) = A i j := fun i j ↦ by
      simp [A, AIdx]
    -- Step 1: compute the `n × n` matrix product `P = A * Bₘ(A)` in `2 * n ^ 3` gates.
    obtain ⟨L₁, hL₁, γ₁, PFlatIdx, hpres₁, hPFlat⟩ :=
      appendDotProducts γ zeroIdx hzero (M := n * n) (d := n)
        (fun r j ↦ AIdx (finProdFinEquiv.symm r).1 j)
        (fun r j ↦ MIdx j (finProdFinEquiv.symm r).2)
    let PIdx : Fin n → Fin n → Fin (n * n + L₁) := fun i j ↦ PFlatIdx (finProdFinEquiv (i, j))
    have hP : ∀ i j : Fin n, γ₁.polyNodes (PIdx i j) = (A * A.faddeevMatrix m) i j := fun i j ↦ by
      rw [hPFlat (finProdFinEquiv (i, j)), Equiv.symm_apply_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hA i k, hM k j]
    -- Step 2: sum diagonal entries of `P` to compute `tr(A * Bₘ(A))` in `n` gates.
    let z₁ : Fin (n * n + L₁) := ⟨zeroIdx.val, by omega⟩
    have hz₁ : γ₁.polyNodes z₁ = 0 := (hpres₁ zeroIdx).trans hzero
    let γ₂ : StraightLineProgram K (n * n) (L₁ + n) :=
      γ₁.sumNodes z₁ (fun i : Fin n ↦ PIdx i i)
    let trIdx : Fin (n * n + (L₁ + n)) := StraightLineProgram.sumNodesOutIdx z₁ n
    have htr : γ₂.polyNodes trIdx = (A * A.faddeevMatrix m).trace := by
      rw [γ₁.sumNodes_polyNodes_outIdx z₁ (fun i : Fin n ↦ PIdx i i) hz₁, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ hP i i
    -- Step 3: scale the trace by `-(1 / (m + 1))` to obtain `c_{m+1}` in 1 gate.
    let q : K := algebraMap ℚ K (-(1 / ((m + 1 : ℕ) : ℚ)))
    let γ₃ : StraightLineProgram K (n * n) (L₁ + n + 1) :=
      γ₂.snoc (SLPInstr.scalarOp .mul q trIdx)
    let cIdx : Fin (n * n + (L₁ + n + 1)) := StraightLineProgram.lastIdx (n * n) (L₁ + n)
    have hc : γ₃.polyNodes cIdx = A.charpolyRev.coeff (m + 1) := by
      rw [StraightLineProgram.polyNodes_snoc_last]
      simp only [SLPInstr.eval_scalarOp, ArithOp.eval_mul]
      rw [htr]
      exact C_neg_inv_nat_mul_neg_trace m (A.charpolyRev.coeff (m + 1))
        (A * A.faddeevMatrix m).trace
        (A.mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix m)
    -- Step 4: add `c_{m+1}` to the diagonal of `P` to obtain `B_{m+1}(A)` in `n` gates.
    let PIdx₃ : Fin n → Fin n → Fin (n * n + (L₁ + n + 1)) :=
      fun i j ↦ ⟨(PIdx i j).val, by omega⟩
    have hP₃ : ∀ i j : Fin n, γ₃.polyNodes (PIdx₃ i j) = (A * A.faddeevMatrix m) i j := fun i j ↦
      (γ₂.polyNodes_snoc_castLE (SLPInstr.scalarOp .mul q trIdx) ⟨(PIdx i j).val, by omega⟩).trans
        ((γ₁.sumNodes_polyNodes_castLE z₁ (fun r : Fin n ↦ PIdx r r) (PIdx i j)).trans (hP i j))
    obtain ⟨L₄, hL₄, γ₄, M'Idx, hpres₄, hM'⟩ := appendDiagAdd γ₃ PIdx₃ cIdx
    let z₄ : Fin (n * n + L₄) := ⟨zeroIdx.val, by omega⟩
    have hz₄ : γ₄.polyNodes z₄ = 0 :=
      (hpres₄ ⟨zeroIdx.val, by omega⟩).trans
        ((γ₂.polyNodes_snoc_castLE (SLPInstr.scalarOp .mul q trIdx) ⟨zeroIdx.val, by omega⟩).trans
          ((γ₁.sumNodes_polyNodes_castLE z₁ (fun r : Fin n ↦ PIdx r r) z₁).trans hz₁))
    have hL₄_eq : L₄ = 2 + (m + 1) * (2 * n ^ 3 + 2 * n + 1) := by
      rw [hL₄, hL₁, hL]; ring
    refine ⟨L₄, hL₄_eq, γ₄, z₄, M'Idx, hz₄, fun i j ↦ ?_⟩
    rw [hM' i j, Matrix.faddeevMatrix_succ]
    have hmat : Matrix.of (fun r s ↦ γ₃.polyNodes (PIdx₃ r s)) = A * A.faddeevMatrix m := by
      ext r s : 1; exact hP₃ r s
    rw [hmat, hc]

end Helpers

/-! ### Faddeev–Le Verrier `O(n^4)` Determinant and Adjugate Straight-Line Program -/

section DetAdjugate

/-- **Faddeev–Le Verrier determinant and adjugate circuit**: for every `n > 0` and every
commutative `ℚ`-algebra `K`, there exists a division-free straight-line program in `n * n`
variables of length `L ≤ 2 * n ^ 4 + 3 * n ^ 2 + 2` simultaneously computing the universal
determinant `(genericMatrix K n).det` and all `n ^ 2` entries of `(genericMatrix K n).adjugate`. -/
theorem StraightLineProgram.exists_slp_det_adjugate
    {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) :
    ∃ (L : ℕ) (_ : L ≤ 2 * n ^ 4 + 3 * n ^ 2 + 2) (γ : StraightLineProgram K (n * n) L)
      (detIdx : Fin (n * n + L)) (adjIdx : Fin n → Fin n → Fin (n * n + L)),
      γ.polyNodes detIdx = (genericMatrix K n).det ∧
      ∀ i j : Fin n, γ.polyNodes (adjIdx i j) = (genericMatrix K n).adjugate i j := by
  cases n with
  | zero => omega
  | succ k =>
  -- Step 1: iterate Faddeev–Le Verrier `k = n - 1` times to compute `B_{n-1}(A)`.
  obtain ⟨L₀, hL₀, γ₀, zeroIdx, MIdx, hzero, hM⟩ := faddeevIter (K := K) hn k
  let A := genericMatrix K (k + 1)
  let AIdx : Fin (k + 1) → Fin (k + 1) → Fin ((k + 1) * (k + 1) + L₀) := fun i j ↦
    StraightLineProgram.varIdx L₀ (finProdFinEquiv (i, j))
  have hA : ∀ i j : Fin (k + 1), γ₀.polyNodes (AIdx i j) = A i j := fun i j ↦ by
    simp [A, AIdx]
  -- Step 2: compute diagonal entries and trace of `A * B_{n-1}(A)`.
  obtain ⟨L₁, hL₁, γ₁, diagIdx, hpres₁, hdiag⟩ :=
    appendDotProducts γ₀ zeroIdx hzero (M := k + 1) (d := k + 1)
      (fun i j ↦ AIdx i j) (fun i j ↦ MIdx j i)
  let z₁ : Fin ((k + 1) * (k + 1) + L₁) := ⟨zeroIdx.val, by omega⟩
  have hz₁ : γ₁.polyNodes z₁ = 0 := (hpres₁ zeroIdx).trans hzero
  let γ₂ : StraightLineProgram K ((k + 1) * (k + 1)) (L₁ + (k + 1)) :=
    γ₁.sumNodes z₁ diagIdx
  let trIdx : Fin ((k + 1) * (k + 1) + (L₁ + (k + 1))) :=
    StraightLineProgram.sumNodesOutIdx z₁ (k + 1)
  have htr : γ₂.polyNodes trIdx = (A * A.faddeevMatrix k).trace := by
    rw [γ₁.sumNodes_polyNodes_outIdx z₁ diagIdx hz₁, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiag i, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA i j, hM j i]
  -- Step 3: scale `tr(A * B_{n-1}(A))` by `(-1)^n * (-(1 / n))` to obtain `det(A)`.
  let q : K := algebraMap ℚ K (-(1 / ((k + 1 : ℕ) : ℚ)))
  let sDet : K := (-1 : K) ^ (k + 1) * q
  let γ₃ : StraightLineProgram K ((k + 1) * (k + 1)) (L₁ + (k + 1) + 1) :=
    γ₂.snoc (SLPInstr.scalarOp .mul sDet trIdx)
  let detIdx₃ : Fin ((k + 1) * (k + 1) + (L₁ + (k + 1) + 1)) :=
    StraightLineProgram.lastIdx ((k + 1) * (k + 1)) (L₁ + (k + 1))
  have hdet₃ : γ₃.polyNodes detIdx₃ = A.det := by
    rw [StraightLineProgram.polyNodes_snoc_last]
    simp only [SLPInstr.eval_scalarOp, ArithOp.eval_mul]
    rw [htr]
    have hcoeff0 : MvPolynomial.C q * (A * A.faddeevMatrix k).trace = A.charpoly.coeff 0 := by
      have htrRec := A.mul_coeff_charpoly_sub_succ_eq_neg_trace_mul_faddeevMatrix (m := k)
        (by simp)
      simp only [Fintype.card_fin, Nat.sub_self] at htrRec
      exact C_neg_inv_nat_mul_neg_trace k (A.charpoly.coeff 0)
        (A * A.faddeevMatrix k).trace htrRec
    have hdetEq : A.det = (-1 : MvPolynomial (Fin ((k + 1) * (k + 1))) K) ^ (k + 1) *
        A.charpoly.coeff 0 := by
      simpa using A.det_eq_sign_charpoly_coeff
    rw [hdetEq, ← hcoeff0]
    change MvPolynomial.C sDet * (A * A.faddeevMatrix k).trace = _
    simp [sDet, mul_assoc]
  -- Step 4: scale all `n^2` entries of `B_{n-1}(A)` by `(-1)^{n-1}` to obtain `adj(A)`.
  let MFlat₃ : Fin ((k + 1) * (k + 1)) → Fin ((k + 1) * (k + 1) + (L₁ + (k + 1) + 1)) :=
    fun r ↦ ⟨(MIdx (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2).val, by omega⟩
  have hMFlat₃ : ∀ r : Fin ((k + 1) * (k + 1)),
      γ₃.polyNodes (MFlat₃ r) =
        A.faddeevMatrix k (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 := fun r ↦
    (γ₂.polyNodes_snoc_castLE (SLPInstr.scalarOp .mul sDet trIdx)
      ⟨(MIdx (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2).val, by omega⟩).trans
      ((γ₁.sumNodes_polyNodes_castLE z₁ diagIdx
        ⟨(MIdx (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2).val, by omega⟩).trans
        ((hpres₁ (MIdx (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)).trans (hM _ _)))
  obtain ⟨L₄, hL₄, γ₄, adjFlatIdx, hpres₄, hadjFlat⟩ :=
    appendScalarMulFamily γ₃ ((-1 : K) ^ k) MFlat₃
  have hL₄_le : L₄ ≤ 2 * (k + 1) ^ 4 + 3 * (k + 1) ^ 2 + 2 := by
    have hgap : L₄ + 2 * k * (k + 1) ^ 2 = 2 * (k + 1) ^ 4 + 3 * (k + 1) ^ 2 + 2 := by
      rw [hL₄, hL₁, hL₀]; ring
    omega
  let detIdx : Fin ((k + 1) * (k + 1) + L₄) := ⟨detIdx₃.val, by omega⟩
  let adjIdx : Fin (k + 1) → Fin (k + 1) → Fin ((k + 1) * (k + 1) + L₄) :=
    fun i j ↦ adjFlatIdx (finProdFinEquiv (i, j))
  refine ⟨L₄, hL₄_le, γ₄, detIdx, adjIdx, ?_, ?_⟩
  · exact (hpres₄ detIdx₃).trans hdet₃
  · intro i j
    rw [hadjFlat (finProdFinEquiv (i, j)), hMFlat₃ (finProdFinEquiv (i, j)),
      Equiv.symm_apply_apply]
    have htop := congrArg (fun N ↦ N i j)
      (A.faddeevMatrix_eq_sign_smul_adjugate (m := k) (by simp))
    rw [htop]
    simp only [Matrix.smul_apply, smul_eq_mul, map_pow, map_neg, map_one]
    rw [← mul_assoc, ← mul_pow]
    simp [A]

/-- Simplified `O(n^4)` gate-count corollary: for `0 < n`, `det` and all `n ^ 2` entries of
`adjugate` are computed by a straight-line program of length `L ≤ 7 * n ^ 4`. -/
theorem StraightLineProgram.exists_slp_det_adjugate_le
    {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n) :
    ∃ (L : ℕ) (_ : L ≤ 7 * n ^ 4) (γ : StraightLineProgram K (n * n) L)
      (detIdx : Fin (n * n + L)) (adjIdx : Fin n → Fin n → Fin (n * n + L)),
      γ.polyNodes detIdx = (genericMatrix K n).det ∧
      ∀ i j : Fin n, γ.polyNodes (adjIdx i j) = (genericMatrix K n).adjugate i j := by
  obtain ⟨L, hL, γ, detIdx, adjIdx, hdet, hadj⟩ :=
    StraightLineProgram.exists_slp_det_adjugate (K := K) hn
  have h1 : 1 ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
  exact ⟨L, by nlinarith, γ, detIdx, adjIdx, hdet, hadj⟩

/-- Evaluation corollary in any commutative `K`-algebra `A`: any straight-line program computing
`(genericMatrix K n).det` and `(genericMatrix K n).adjugate` evaluates at the flattened entries of
any matrix `M : Matrix (Fin n) (Fin n) A` to `M.det` and `M.adjugate`. -/
theorem StraightLineProgram.evalNodes_det_adjugate
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {n L : ℕ}
    (γ : StraightLineProgram K (n * n) L) (detIdx : Fin (n * n + L))
    (adjIdx : Fin n → Fin n → Fin (n * n + L))
    (hdet : γ.polyNodes detIdx = (genericMatrix K n).det)
    (hadj : ∀ i j : Fin n, γ.polyNodes (adjIdx i j) = (genericMatrix K n).adjugate i j)
    (M : Matrix (Fin n) (Fin n) A) :
    γ.evalNodes (fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) detIdx =
        M.det ∧
      ∀ i j : Fin n,
        γ.evalNodes (fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
          (adjIdx i j) = M.adjugate i j := by
  constructor
  · rw [γ.evalNodes_eq_aeval_polyNodes, hdet]
    exact aeval_genericMatrix_det M
  · intro i j
    rw [γ.evalNodes_eq_aeval_polyNodes, hadj i j]
    exact aeval_genericMatrix_adjugate M i j

end DetAdjugate

/-! ### Circuit Composition for `det(J)` and `adj(J) *ᵥ v` -/

section ComposeAdjugateMulVec

/-- **Compositional determinant and adjugate-vector product circuit**: given any straight-line
program `γ` in `n > 0` variables computing the entries of an `n × n` matrix `J` and a vector `v`,
composing with the Faddeev–Le Verrier circuit and `n` inner products extends `γ` by at most
`2 * n ^ 4 + 5 * n ^ 2 + 3` gates to preserve all nodes of `γ` and compute `J.det` and all
entries of `J.adjugate *ᵥ v`. -/
theorem StraightLineProgram.exists_slp_det_and_adjugate_mulVec
    {K : Type*} [CommRing K] [Algebra ℚ K] {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L)
    (matIdx : Fin n → Fin n → Fin (n + L)) (vecIdx : Fin n → Fin (n + L)) :
    let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
      Matrix.of fun i j ↦ γ.polyNodes (matIdx i j)
    let v : Fin n → MvPolynomial (Fin n) K := fun i ↦ γ.polyNodes (vecIdx i)
    ∃ (L' : ℕ) (_ : L' ≤ L + (2 * n ^ 4 + 5 * n ^ 2 + 3)) (_ : L ≤ L')
      (γ' : StraightLineProgram K n L') (detIdx : Fin (n + L'))
      (mulVecIdx : Fin n → Fin (n + L')),
      (∀ k : Fin (n + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      γ'.polyNodes detIdx = J.det ∧
      (∀ i : Fin n, γ'.polyNodes (mulVecIdx i) = (J.adjugate *ᵥ v) i) := by
  intro J v
  -- Step 1: compose `γ` with the universal Faddeev–Le Verrier circuit for `det(J)` and `adj(J)`.
  obtain ⟨L_FL, hL_FL, γ_FL, detFL, adjFL, hdetFL, hadjFL⟩ :=
    StraightLineProgram.exists_slp_det_adjugate (K := K) hn
  let outs : Fin (n * n) → Fin (n + L) :=
    fun k ↦ matIdx (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let γ₁ : StraightLineProgram K n (L + L_FL) := γ.compose outs γ_FL
  let detIdx₁ : Fin (n + (L + L_FL)) := StraightLineProgram.composeIdx outs L_FL detFL
  let adjIdx₁ : Fin n → Fin n → Fin (n + (L + L_FL)) :=
    fun i j ↦ StraightLineProgram.composeIdx outs L_FL (adjFL i j)
  have houts_eq : (fun k : Fin (n * n) ↦ γ.polyNodes (outs k)) =
      (fun k : Fin (n * n) ↦ J (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
    funext k; rfl
  have hdet₁ : γ₁.polyNodes detIdx₁ = J.det := by
    rw [γ.compose_polyNodes_right outs γ_FL detFL, hdetFL, houts_eq]
    exact aeval_genericMatrix_det J
  have hadj₁ : ∀ i j : Fin n, γ₁.polyNodes (adjIdx₁ i j) = J.adjugate i j := by
    intro i j
    rw [γ.compose_polyNodes_right outs γ_FL (adjFL i j), hadjFL i j, houts_eq]
    exact aeval_genericMatrix_adjugate J i j
  -- Step 2: append a zero node and `n` inner products for `J.adjugate *ᵥ v`.
  let γ₂ : StraightLineProgram K n (L + L_FL + 1) := γ₁.appendZero hn
  let z₂ : Fin (n + (L + L_FL + 1)) := StraightLineProgram.lastIdx n (L + L_FL)
  have hz₂ : γ₂.polyNodes z₂ = 0 := γ₁.polyNodes_appendZero_last hn
  let adjIdx₂ : Fin n → Fin n → Fin (n + (L + L_FL + 1)) :=
    fun i j ↦ ⟨(adjIdx₁ i j).val, by omega⟩
  let vecIdx₂ : Fin n → Fin (n + (L + L_FL + 1)) :=
    fun j ↦ ⟨(vecIdx j).val, by omega⟩
  obtain ⟨L', hL', γ', mulVecIdx, hpres', hmul⟩ :=
    appendDotProducts γ₂ z₂ hz₂ (M := n) (d := n) adjIdx₂ (fun _ j ↦ vecIdx₂ j)
  have hL'_le : L' ≤ L + (2 * n ^ 4 + 5 * n ^ 2 + 3) := by
    have hsq : 2 * n * n = 2 * n ^ 2 := by ring
    omega
  have hge : L ≤ L' := by omega
  let detIdx : Fin (n + L') := ⟨detIdx₁.val, by omega⟩
  refine ⟨L', hL'_le, hge, γ', detIdx, mulVecIdx, ?_, ?_, ?_⟩
  · intro k
    exact (hpres' ⟨k.val, by omega⟩).trans
      ((γ₁.polyNodes_appendZero_castLE hn ⟨k.val, by omega⟩).trans
        (γ.compose_polyNodes_left outs γ_FL k))
  · exact (hpres' ⟨detIdx₁.val, by omega⟩).trans
      ((γ₁.polyNodes_appendZero_castLE hn detIdx₁).trans hdet₁)
  · intro i
    rw [hmul i, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : γ₂.polyNodes (adjIdx₂ i j) = J.adjugate i j :=
      (γ₁.polyNodes_appendZero_castLE hn (adjIdx₁ i j)).trans (hadj₁ i j)
    have hv : γ₂.polyNodes (vecIdx₂ j) = v j :=
      (γ₁.polyNodes_appendZero_castLE hn ⟨(vecIdx j).val, by omega⟩).trans
        (γ.compose_polyNodes_left outs γ_FL (vecIdx j))
    rw [ha, hv]

/-- Simplified `O(n^4)` gate-count corollary for `exists_slp_det_and_adjugate_mulVec`: the extended
straight-line program has length `L' ≤ L + 10 * n ^ 4`. -/
theorem StraightLineProgram.exists_slp_det_and_adjugate_mulVec_le
    {K : Type*} [CommRing K] [Algebra ℚ K] {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L)
    (matIdx : Fin n → Fin n → Fin (n + L)) (vecIdx : Fin n → Fin (n + L)) :
    let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) :=
      Matrix.of fun i j ↦ γ.polyNodes (matIdx i j)
    let v : Fin n → MvPolynomial (Fin n) K := fun i ↦ γ.polyNodes (vecIdx i)
    ∃ (L' : ℕ) (_ : L' ≤ L + 10 * n ^ 4) (_ : L ≤ L')
      (γ' : StraightLineProgram K n L') (detIdx : Fin (n + L'))
      (mulVecIdx : Fin n → Fin (n + L')),
      (∀ k : Fin (n + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      γ'.polyNodes detIdx = J.det ∧
      (∀ i : Fin n, γ'.polyNodes (mulVecIdx i) = (J.adjugate *ᵥ v) i) := by
  intro J v
  obtain ⟨L', hL', hge, γ', detIdx, mulVecIdx, hpres, hdet, hmul⟩ :=
    StraightLineProgram.exists_slp_det_and_adjugate_mulVec hn γ matIdx vecIdx
  have h1 : 1 ≤ n ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ n ^ 4 := by nlinarith
  exact ⟨L', by nlinarith, hge, γ', detIdx, mulVecIdx, hpres, hdet, hmul⟩

/-- Evaluation corollary in any commutative `K`-algebra `A`: if `γ'` computes `J.det` at `detIdx`
and `(J.adjugate *ᵥ v) i` at `mulVecIdx i`, then evaluating `γ'` at any `x : Fin n → A` yields
`(J.map (MvPolynomial.aeval x)).det` and
`((J.map (MvPolynomial.aeval x)).adjugate *ᵥ (fun j ↦ MvPolynomial.aeval x (v j))) i`. -/
theorem StraightLineProgram.evalNodes_det_and_adjugate_mulVec
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] {n L' : ℕ}
    (γ' : StraightLineProgram K n L')
    (J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
    (v : Fin n → MvPolynomial (Fin n) K)
    (detIdx : Fin (n + L')) (mulVecIdx : Fin n → Fin (n + L'))
    (hdet : γ'.polyNodes detIdx = J.det)
    (hmul : ∀ i : Fin n, γ'.polyNodes (mulVecIdx i) = (J.adjugate *ᵥ v) i)
    (x : Fin n → A) :
    γ'.evalNodes x detIdx = (J.map (MvPolynomial.aeval x)).det ∧
      ∀ i : Fin n, γ'.evalNodes x (mulVecIdx i) =
        ((J.map (MvPolynomial.aeval x)).adjugate *ᵥ (fun j ↦ MvPolynomial.aeval x (v j))) i := by
  let φ : MvPolynomial (Fin n) K →+* A := (MvPolynomial.aeval x).toRingHom
  constructor
  · rw [γ'.evalNodes_eq_aeval_polyNodes, hdet]
    exact RingHom.map_det φ J
  · intro i
    rw [γ'.evalNodes_eq_aeval_polyNodes, hmul i, Matrix.mulVec, Matrix.mulVec, dotProduct,
      dotProduct, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    have hadj := congrArg (fun N ↦ N i j) (RingHom.map_adjugate φ J)
    have hadj' : MvPolynomial.aeval x (J.adjugate i j) =
        (J.map (MvPolynomial.aeval x)).adjugate i j := by
      simpa [φ, RingHom.mapMatrix_apply, Matrix.map_apply] using hadj
    rw [hadj']

end ComposeAdjugateMulVec

end Computability
