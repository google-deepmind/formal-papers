module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.NumberTheory.Real.Irrational

/-!
# Parametric Mixed-Integer Quadratic Programming Definitions and Matrix Rationality

This module establishes foundational definitions, algebraic and topological APIs, and
nontriviality witnesses for parametric mixed-integer quadratic programs (MIQPs) over finite
coordinate types `ι` and `κ` with an arbitrary integer-constrained coordinate subset `S : Set ι`:
$$\min_{y \in \mathbb{R}^\iota} \; y^\top Q y + c^\top y
\qquad \text{subject to} \qquad A y \le \eta,\quad y_i \in \mathbb{Z}\ \forall i \in S.$$

1. **Matrix rationality (`PaperLib.Matrix.IsRational`)**: existential rational lift
   `∃ B : Matrix κ ι ℚ, A = B.map (Rat.cast : ℚ → ℝ)`, coordinatewise characterization, closure
   under zero, identity, diagonal, negation, addition, subtraction, rational scalar multiplication,
   transpose, submatrices, block constructors (`Matrix.fromBlocks`, `Matrix.toBlocks*`,
   `Matrix.toBlock`), and matrix multiplication, plus the bridge to
   `TauCeti.IsRationalPolyhedron` for rational half-space polyhedra.
2. **Parametric MIQP core definitions**:
   - Quadratic-linear objective `PaperLib.Optimization.mixedIntQuadObj`
     ($q_c(y) = y^\top Q y + c^\top y$) and its exact bridge `mixedIntQuadObj_eq_qpObj` to
     `Optimization.qpObj (2 • Q) c y`, together with continuity, scaling, and symmetric increment
     identities.
   - Feasible set mapping `PaperLib.Optimization.mixedIntFeasibleSet`
     ($H(\eta) = \{y \mid A y \le \eta\} \cap \mathrm{mixedIntPoints}(S)$), feasible parameter
     domain `PaperLib.Optimization.mixedIntFeasibleDom`
     ($\Gamma = \{\eta \mid H(\eta) \neq \emptyset\}$), optimal value function
     `PaperLib.Optimization.mixedIntQuadVal` ($V(c, \eta) = \inf q_c(H(\eta))$), and finiteness
     domain `PaperLib.Optimization.mixedIntQuadDom`
     ($E = \{(c, \eta) \mid \eta \in \Gamma \land \mathrm{BddBelow}(q_c(H(\eta)))\}$).
   - Sublevel set `PaperLib.Optimization.mixedIntQuadSublevel`
     ($N(c, \eta, a) = \{y \in H(\eta) \mid q_c(y) \le a\}$), sublevel domain
     `PaperLib.Optimization.mixedIntQuadSublevelDom` ($E_N$), junk-free $\varepsilon$-optimal
     solution set `PaperLib.Optimization.mixedIntQuadEpsOptSet` ($\psi_\varepsilon$, returning
     `∅` outside $E$), and exact optimal solution set `PaperLib.Optimization.mixedIntQuadOptSet`.
   - Bank–Hansel integer-projection domains `PaperLib.Optimization.mixedIntProjEqDom`
     ($\hat{\Gamma}(\eta_0)$) and `PaperLib.Optimization.mixedIntProjSupersetDom`
     ($\Gamma^*(\eta_0)$) via `Set.domRestrict S`, together with fiber-nonemptiness
     characterizations, inclusion $\hat{\Gamma}(\eta_0) \subseteq \Gamma^*(\eta_0)$, continuous-QP
     ($S = \emptyset$) simplifications, and leading-$s$-coordinate
     (`{i : Fin n | (i : ℕ) < s}`) specializations.
3. **Topological properties and `Fin 2` counterexamples**: closedness of `mixedIntPoints`,
   `mixedIntFeasibleSet`, `mixedIntQuadSublevel`, `mixedIntQuadEpsOptSet`, and
   `mixedIntQuadOptSet`; monotonicity in $\varepsilon$, $a$, $\eta$, and $S$; and concrete
   `Fin 2` counterexamples showing $\sqrt{2} I_2$ is not rational and
   $\hat{\Gamma}(0) \subsetneq \Gamma^*(0)$.

## Main declarations

- `PaperLib.Matrix.IsRational`, `PaperLib.Matrix.isRational_iff_forall_exists_rat`,
  `PaperLib.Matrix.IsRational.isRationalPolyhedron_halfspacePolyhedron`: matrix rationality
  predicate, entrywise characterization, algebraic/block closure rules, and rational-polyhedron
  bridge.
- `PaperLib.Optimization.mixedIntQuadObj`, `PaperLib.Optimization.mixedIntQuadObj_eq_qpObj`,
  `PaperLib.Optimization.mixedIntQuadObj_add`, `PaperLib.Optimization.continuous_mixedIntQuadObj`:
  MIQP quadratic-linear objective, `qpObj` bridge, symmetric increment identity, and continuity.
- `PaperLib.Optimization.mixedIntFeasibleSet`, `PaperLib.Optimization.mixedIntFeasibleDom`,
  `PaperLib.Optimization.isClosed_mixedIntPoints`,
  `PaperLib.Optimization.isClosed_mixedIntFeasibleSet`: feasible set mapping, feasible parameter
  domain, and closedness.
- `PaperLib.Optimization.mixedIntQuadVal`, `PaperLib.Optimization.mixedIntQuadDom`,
  `PaperLib.Optimization.mixedIntQuadSublevel`, `PaperLib.Optimization.mixedIntQuadSublevelDom`,
  `PaperLib.Optimization.isClosed_mixedIntQuadSublevel`: optimal value function, finiteness domain,
  and sublevel sets.
- `PaperLib.Optimization.mixedIntQuadEpsOptSet`, `PaperLib.Optimization.mixedIntQuadOptSet`,
  `PaperLib.Optimization.isClosed_mixedIntQuadEpsOptSet`,
  `PaperLib.Optimization.mixedIntQuadEpsOptSet_eq_empty_of_neg`: junk-free $\varepsilon$-optimal
  and exact optimal solution sets.
- `PaperLib.Optimization.mixedIntProjEqDom`, `PaperLib.Optimization.mixedIntProjSupersetDom`,
  `PaperLib.Optimization.mixedIntProjEqDom_subset_mixedIntProjSupersetDom`,
  `PaperLib.Optimization.mixedIntProjSupersetDom_empty`,
  `PaperLib.Optimization.mem_mixedIntProjSupersetDom_iff_fiber_nonempty`: Bank–Hansel projection
  domains.
- `PaperLib.Optimization.leadingCoords`,
  `PaperLib.Optimization.mem_mixedIntFeasibleSet_leadingCoords_iff`: leading-$s$-coordinate
  (`{i : Fin n | (i : ℕ) < s}`) specializations.
- `PaperLib.Optimization.not_isRational_sqrt_two_smul_one_fin_two`,
  `PaperLib.Optimization.mixedIntProjEqDom_ssubset_mixedIntProjSupersetDom_fin_two`: concrete
  `Fin 2` non-rationality and strict-inclusion counterexamples.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Matrix

/-! ### Rational Matrices -/

namespace PaperLib.Matrix

open _root_.Matrix

section RationalMatrices

variable {ι κ μ ν : Type*}

/-- A real matrix `A : Matrix κ ι ℝ` is rational if it is the entrywise cast of a rational matrix
`B : Matrix κ ι ℚ`. -/
@[expose] def IsRational (A : Matrix κ ι ℝ) : Prop :=
  ∃ B : Matrix κ ι ℚ, A = B.map (Rat.cast : ℚ → ℝ)

lemma isRational_def (A : Matrix κ ι ℝ) :
    IsRational A = ∃ B : Matrix κ ι ℚ, A = B.map (Rat.cast : ℚ → ℝ) := rfl

@[grind =] lemma isRational_iff {A : Matrix κ ι ℝ} :
    IsRational A ↔ ∃ B : Matrix κ ι ℚ, A = B.map (Rat.cast : ℚ → ℝ) := Iff.rfl

/-- A real matrix is rational if and only if every entry lies in the image of `ℚ` in `ℝ`. -/
theorem isRational_iff_forall_exists_rat {A : Matrix κ ι ℝ} :
    IsRational A ↔ ∀ i j, ∃ q : ℚ, A i j = (q : ℝ) := by
  constructor
  · rintro ⟨B, rfl⟩ i j; exact ⟨B i j, rfl⟩
  · intro h; choose B hB using h; exact ⟨Matrix.of B, by ext i j; exact hB i j⟩

lemma isRational_map_ratCast (B : Matrix κ ι ℚ) :
    IsRational (B.map (Rat.cast : ℚ → ℝ)) := ⟨B, rfl⟩

lemma isRational_map_intCast (B : Matrix κ ι ℤ) :
    IsRational (B.map (Int.cast : ℤ → ℝ)) :=
  ⟨B.map (Int.cast : ℤ → ℚ), by ext i j; simp⟩

lemma isRational_zero : IsRational (0 : Matrix κ ι ℝ) := ⟨0, by ext i j; simp⟩

lemma isRational_one [DecidableEq ι] : IsRational (1 : Matrix ι ι ℝ) :=
  ⟨1, by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩

lemma isRational_diagonal [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, ∃ q : ℚ, d i = (q : ℝ)) :
    IsRational (Matrix.diagonal d) := by
  rw [isRational_iff_forall_exists_rat]
  intro i j
  by_cases h : i = j
  · subst h; simpa [Matrix.diagonal_apply_eq] using hd i
  · exact ⟨0, by simp [Matrix.diagonal_apply_ne, h]⟩

lemma IsRational.neg {A : Matrix κ ι ℝ} (hA : IsRational A) : IsRational (-A) := by
  rcases hA with ⟨B, rfl⟩; exact ⟨-B, by ext i j; simp⟩

lemma isRational_neg_iff {A : Matrix κ ι ℝ} : IsRational (-A) ↔ IsRational A :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsRational.neg⟩

lemma IsRational.add {A B : Matrix κ ι ℝ} (hA : IsRational A) (hB : IsRational B) :
    IsRational (A + B) := by
  rcases hA with ⟨A', rfl⟩; rcases hB with ⟨B', rfl⟩; exact ⟨A' + B', by ext i j; simp⟩

lemma IsRational.sub {A B : Matrix κ ι ℝ} (hA : IsRational A) (hB : IsRational B) :
    IsRational (A - B) := by
  rcases hA with ⟨A', rfl⟩; rcases hB with ⟨B', rfl⟩; exact ⟨A' - B', by ext i j; simp⟩

lemma IsRational.smul_ratCast {A : Matrix κ ι ℝ} (hA : IsRational A) (q : ℚ) :
    IsRational ((q : ℝ) • A) := by
  rcases hA with ⟨B, rfl⟩; exact ⟨q • B, by ext i j; simp⟩

lemma IsRational.rat_smul {A : Matrix κ ι ℝ} (hA : IsRational A) (q : ℚ) :
    IsRational (q • A) := by
  rcases hA with ⟨B, rfl⟩; exact ⟨q • B, by ext i j; simp [Rat.smul_def]⟩

lemma IsRational.zsmul {A : Matrix κ ι ℝ} (hA : IsRational A) (k : ℤ) : IsRational (k • A) := by
  have heq : k • A = ((k : ℚ) : ℝ) • A := by ext i j; simp
  rw [heq]; exact hA.smul_ratCast (k : ℚ)

lemma IsRational.nsmul {A : Matrix κ ι ℝ} (hA : IsRational A) (k : ℕ) : IsRational (k • A) := by
  have heq : k • A = ((k : ℚ) : ℝ) • A := by ext i j; simp
  rw [heq]; exact hA.smul_ratCast (k : ℚ)

lemma IsRational.transpose {A : Matrix κ ι ℝ} (hA : IsRational A) : IsRational Aᵀ := by
  rcases hA with ⟨B, rfl⟩; exact ⟨Bᵀ, by ext i j; rfl⟩

lemma isRational_transpose_iff {A : Matrix κ ι ℝ} : IsRational Aᵀ ↔ IsRational A :=
  ⟨fun h ↦ transpose_transpose A ▸ h.transpose, IsRational.transpose⟩

lemma IsRational.submatrix {A : Matrix κ ι ℝ} (hA : IsRational A) (r : μ → κ) (c : ν → ι) :
    IsRational (A.submatrix r c) := by
  rcases hA with ⟨B, rfl⟩; exact ⟨B.submatrix r c, by ext i j; rfl⟩

lemma IsRational.toBlock {A : Matrix κ ι ℝ} (hA : IsRational A) (p : κ → Prop) (q : ι → Prop) :
    IsRational (A.toBlock p q) := hA.submatrix Subtype.val Subtype.val

lemma IsRational.toBlocks₁₁ {M : Matrix (κ ⊕ μ) (ι ⊕ ν) ℝ} (hM : IsRational M) :
    IsRational M.toBlocks₁₁ := hM.submatrix Sum.inl Sum.inl

lemma IsRational.toBlocks₁₂ {M : Matrix (κ ⊕ μ) (ι ⊕ ν) ℝ} (hM : IsRational M) :
    IsRational M.toBlocks₁₂ := hM.submatrix Sum.inl Sum.inr

lemma IsRational.toBlocks₂₁ {M : Matrix (κ ⊕ μ) (ι ⊕ ν) ℝ} (hM : IsRational M) :
    IsRational M.toBlocks₂₁ := hM.submatrix Sum.inr Sum.inl

lemma IsRational.toBlocks₂₂ {M : Matrix (κ ⊕ μ) (ι ⊕ ν) ℝ} (hM : IsRational M) :
    IsRational M.toBlocks₂₂ := hM.submatrix Sum.inr Sum.inr

/-- A `2 × 2` block matrix `Matrix.fromBlocks A B C D` is rational if and only if all four blocks
are rational. -/
theorem isRational_fromBlocks_iff {A : Matrix κ ι ℝ} {B : Matrix κ ν ℝ}
    {C : Matrix μ ι ℝ} {D : Matrix μ ν ℝ} :
    IsRational (Matrix.fromBlocks A B C D) ↔
      IsRational A ∧ IsRational B ∧ IsRational C ∧ IsRational D := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [toBlocks_fromBlocks₁₁] using h.toBlocks₁₁
    · simpa [toBlocks_fromBlocks₁₂] using h.toBlocks₁₂
    · simpa [toBlocks_fromBlocks₂₁] using h.toBlocks₂₁
    · simpa [toBlocks_fromBlocks₂₂] using h.toBlocks₂₂
  · rintro ⟨⟨A', rfl⟩, ⟨B', rfl⟩, ⟨C', rfl⟩, ⟨D', rfl⟩⟩
    exact ⟨Matrix.fromBlocks A' B' C' D', (Matrix.fromBlocks_map A' B' C' D' _).symm⟩

lemma IsRational.fromBlocks {A : Matrix κ ι ℝ} {B : Matrix κ ν ℝ}
    {C : Matrix μ ι ℝ} {D : Matrix μ ν ℝ}
    (hA : IsRational A) (hB : IsRational B) (hC : IsRational C) (hD : IsRational D) :
    IsRational (Matrix.fromBlocks A B C D) :=
  isRational_fromBlocks_iff.mpr ⟨hA, hB, hC, hD⟩

lemma IsRational.mul [Fintype ι] {A : Matrix κ ι ℝ} {B : Matrix ι μ ℝ}
    (hA : IsRational A) (hB : IsRational B) : IsRational (A * B) := by
  rcases hA with ⟨A', rfl⟩; rcases hB with ⟨B', rfl⟩
  exact ⟨A' * B', by ext i j; simp [Matrix.mul_apply]⟩

/-- Bridge to rational polyhedra: if `A : Matrix κ ι ℝ` is rational and `b : κ → ℝ` has
rational entries, then `A.halfspacePolyhedron b` is a `TauCeti.IsRationalPolyhedron` for
`TauCeti.Toric.isIntegralLattice_intCast_compLeft ι`. -/
theorem IsRational.isRationalPolyhedron_halfspacePolyhedron [Finite κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : IsRational A) {b : κ → ℝ} (hb : ∀ i, ∃ q : ℚ, b i = (q : ℝ)) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft ι)
      (A.halfspacePolyhedron b) := by
  rcases hA with ⟨A', rfl⟩
  choose b' hb' using hb
  have hb_eq : b = fun i ↦ (b' i : ℝ) := funext hb'
  rw [hb_eq]
  exact isRationalPolyhedron_rat_halfspacePolyhedron A' b'

/-- Bridge to rational polyhedra for a rational matrix `A` and an explicit rational
right-hand side `b : κ → ℚ`. -/
theorem IsRational.isRationalPolyhedron_halfspacePolyhedron_rat [Finite κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : IsRational A) (b : κ → ℚ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft ι)
      (A.halfspacePolyhedron (fun i ↦ (b i : ℝ))) :=
  hA.isRationalPolyhedron_halfspacePolyhedron fun i ↦ ⟨b i, rfl⟩

/-- A homogeneous half-space cone `A.halfspacePolyhedron 0` of a rational matrix `A` is a rational
polyhedron. -/
theorem IsRational.isRationalPolyhedron_halfspacePolyhedron_zero [Finite κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : IsRational A) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft ι)
      (A.halfspacePolyhedron 0) :=
  hA.isRationalPolyhedron_halfspacePolyhedron fun _ ↦ ⟨0, by simp⟩

end RationalMatrices

end PaperLib.Matrix

/-! ### Parametric Mixed-Integer Quadratic Programming Definitions -/

namespace PaperLib.Optimization

open _root_.Optimization
open PaperLib.Matrix (IsRational)

section Objective

variable {ι : Type*} [Fintype ι]

/-- Parametric MIQP quadratic-linear objective $q_c(y) = y^\top Q y + c^\top y$. -/
@[expose] def mixedIntQuadObj (Q : Matrix ι ι ℝ) (c y : ι → ℝ) : ℝ :=
  y ⬝ᵥ (Q *ᵥ y) + c ⬝ᵥ y

@[grind =] lemma mixedIntQuadObj_def (Q : Matrix ι ι ℝ) (c y : ι → ℝ) :
    mixedIntQuadObj Q c y = y ⬝ᵥ (Q *ᵥ y) + c ⬝ᵥ y := rfl

lemma mixedIntQuadObj_zero (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    mixedIntQuadObj Q c 0 = 0 := by simp [mixedIntQuadObj_def]

lemma mixedIntQuadObj_zero_mat (c y : ι → ℝ) :
    mixedIntQuadObj (0 : Matrix ι ι ℝ) c y = c ⬝ᵥ y := by simp [mixedIntQuadObj_def]

lemma mixedIntQuadObj_zero_lin (Q : Matrix ι ι ℝ) (y : ι → ℝ) :
    mixedIntQuadObj Q 0 y = y ⬝ᵥ (Q *ᵥ y) := by simp [mixedIntQuadObj_def]

/-- Exact bridge between `PaperLib.Optimization.mixedIntQuadObj` and `Optimization.qpObj`:
$y^\top Q y + c^\top y = c^\top y + \tfrac{1}{2} y^\top (2 Q) y$. -/
theorem mixedIntQuadObj_eq_qpObj (Q : Matrix ι ι ℝ) (c y : ι → ℝ) :
    mixedIntQuadObj Q c y = qpObj (2 • Q) c y := by
  rw [mixedIntQuadObj_def, qpObj_def, Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul]
  norm_num; ring

/-- Shifting the linear cost parameter adds the corresponding linear term. -/
theorem mixedIntQuadObj_add_lin (Q : Matrix ι ι ℝ) (c d y : ι → ℝ) :
    mixedIntQuadObj Q (c + d) y = mixedIntQuadObj Q c y + d ⬝ᵥ y := by
  rw [mixedIntQuadObj_def, mixedIntQuadObj_def, add_dotProduct]; ring

/-- Scaling identity for `PaperLib.Optimization.mixedIntQuadObj` along a ray `t • y`. -/
theorem mixedIntQuadObj_smul (Q : Matrix ι ι ℝ) (c y : ι → ℝ) (t : ℝ) :
    mixedIntQuadObj Q c (t • y) = t ^ 2 * (y ⬝ᵥ (Q *ᵥ y)) + t * (c ⬝ᵥ y) := by
  rw [mixedIntQuadObj_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- Second-order increment identity for `PaperLib.Optimization.mixedIntQuadObj` with symmetric
`Q`. -/
theorem mixedIntQuadObj_add {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c y d : ι → ℝ) :
    mixedIntQuadObj Q c (y + d) =
      mixedIntQuadObj Q c y + (c + 2 • (Q *ᵥ y)) ⬝ᵥ d + d ⬝ᵥ (Q *ᵥ d) := by
  have h2Q : (2 • Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, hQ.eq]
  rw [mixedIntQuadObj_eq_qpObj, qpObj_add h2Q c y d, ← mixedIntQuadObj_eq_qpObj,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul]
  norm_num; ring

/-- Second-order difference identity for `PaperLib.Optimization.mixedIntQuadObj` with symmetric
`Q`. -/
theorem mixedIntQuadObj_sub_eq {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c y z : ι → ℝ) :
    mixedIntQuadObj Q c z - mixedIntQuadObj Q c y =
      (c + 2 • (Q *ᵥ y)) ⬝ᵥ (z - y) + (z - y) ⬝ᵥ (Q *ᵥ (z - y)) := by
  have hz := mixedIntQuadObj_add hQ c y (z - y)
  rw [add_sub_cancel] at hz
  linarith

/-- Continuity of `y ↦ mixedIntQuadObj Q c y`. -/
theorem continuous_mixedIntQuadObj (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    Continuous (mixedIntQuadObj Q c) := by
  have heq : mixedIntQuadObj Q c = qpObj (2 • Q) c := funext (mixedIntQuadObj_eq_qpObj Q c)
  rw [heq]; exact continuous_qpObj (2 • Q) c

/-- Joint continuity of `(c, y) ↦ mixedIntQuadObj Q c y`. -/
theorem continuous_mixedIntQuadObj_uncurry (Q : Matrix ι ι ℝ) :
    Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ mixedIntQuadObj Q p.1 p.2 := by
  have hlin : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2 :=
    continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hquad : Continuous fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 ⬝ᵥ (Q *ᵥ p.2) := by
    have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 ⬝ᵥ (Q *ᵥ p.2)) =
        (mixedIntQuadObj Q 0) ∘ Prod.snd := by ext p; simp [mixedIntQuadObj_def]
    rw [heq]; exact (continuous_mixedIntQuadObj Q 0).comp continuous_snd
  simp only [mixedIntQuadObj_def]
  exact hquad.add hlin

end Objective

/-! ### Feasible Set Mapping, Feasible Domain, Value Function, and Sublevel Sets -/

section FeasibleAndValue

variable {ι κ : Type*} [Fintype ι]

/-- Closedness of `mixedIntPoints S` in the product topology on `α → ℝ`. -/
theorem isClosed_mixedIntPoints {α : Type*} (S : Set α) : IsClosed (mixedIntPoints S) := by
  have heq : mixedIntPoints S =
      ⋂ i ∈ S, (fun x : α → ℝ ↦ x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [mem_mixedIntPoints_iff, Set.mem_range]
  rw [heq]
  exact isClosed_biInter fun i _ ↦
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i)

/-- The parametric mixed-integer feasible set
$H(\eta) = \{y \in \mathbb{R}^\iota \mid A y \le \eta\} \cap \mathrm{mixedIntPoints}(S)$. -/
@[expose] def mixedIntFeasibleSet (A : Matrix κ ι ℝ) (S : Set ι) (η : κ → ℝ) : Set (ι → ℝ) :=
  A.halfspacePolyhedron η ∩ mixedIntPoints S

lemma mixedIntFeasibleSet_def (A : Matrix κ ι ℝ) (S : Set ι) (η : κ → ℝ) :
    mixedIntFeasibleSet A S η = A.halfspacePolyhedron η ∩ mixedIntPoints S := rfl

@[grind =] lemma mem_mixedIntFeasibleSet_iff {A : Matrix κ ι ℝ} {S : Set ι}
    {η : κ → ℝ} {y : ι → ℝ} :
    y ∈ mixedIntFeasibleSet A S η ↔ A *ᵥ y ≤ η ∧ ∀ i ∈ S, ∃ z : ℤ, (z : ℝ) = y i := Iff.rfl

@[simp] lemma mixedIntFeasibleSet_empty (A : Matrix κ ι ℝ) (η : κ → ℝ) :
    mixedIntFeasibleSet A (∅ : Set ι) η = A.halfspacePolyhedron η := by
  simp [mixedIntFeasibleSet_def]

@[simp] lemma mixedIntFeasibleSet_univ (A : Matrix κ ι ℝ) (η : κ → ℝ) :
    mixedIntFeasibleSet A (Set.univ : Set ι) η = A.halfspacePolyhedron η ∩ intPoints ι := by
  simp [mixedIntFeasibleSet_def]

lemma zero_mem_mixedIntFeasibleSet_zero (A : Matrix κ ι ℝ) (S : Set ι) :
    (0 : ι → ℝ) ∈ mixedIntFeasibleSet A S 0 :=
  mem_mixedIntFeasibleSet_iff.mpr ⟨by simp, fun _ _ ↦ ⟨0, by simp⟩⟩

lemma mixedIntFeasibleSet_mono_rhs {A : Matrix κ ι ℝ} {S : Set ι} {η₁ η₂ : κ → ℝ}
    (h : η₁ ≤ η₂) : mixedIntFeasibleSet A S η₁ ⊆ mixedIntFeasibleSet A S η₂ :=
  fun _ hy ↦ ⟨hy.1.trans h, hy.2⟩

lemma mixedIntFeasibleSet_anti_coords {A : Matrix κ ι ℝ} {S₁ S₂ : Set ι} (h : S₁ ⊆ S₂)
    (η : κ → ℝ) : mixedIntFeasibleSet A S₂ η ⊆ mixedIntFeasibleSet A S₁ η :=
  Set.inter_subset_inter_right _ (mixedIntPoints_anti h)

/-- Every parametric mixed-integer feasible set `mixedIntFeasibleSet A S η` is closed. -/
theorem isClosed_mixedIntFeasibleSet (A : Matrix κ ι ℝ) (S : Set ι) (η : κ → ℝ) :
    IsClosed (mixedIntFeasibleSet A S η) :=
  (A.isClosed_halfspacePolyhedron η).inter (isClosed_mixedIntPoints S)

/-- The feasible parameter domain $\Gamma = \{\eta \in \mathbb{R}^\kappa \mid H(\eta) \neq
\emptyset\}$ of a parametric mixed-integer constraint system. -/
@[expose] def mixedIntFeasibleDom (A : Matrix κ ι ℝ) (S : Set ι) : Set (κ → ℝ) :=
  {η | (mixedIntFeasibleSet A S η).Nonempty}

lemma mixedIntFeasibleDom_def (A : Matrix κ ι ℝ) (S : Set ι) :
    mixedIntFeasibleDom A S = {η | (mixedIntFeasibleSet A S η).Nonempty} := rfl

@[simp, grind =] lemma mem_mixedIntFeasibleDom_iff {A : Matrix κ ι ℝ} {S : Set ι} {η : κ → ℝ} :
    η ∈ mixedIntFeasibleDom A S ↔ (mixedIntFeasibleSet A S η).Nonempty := Iff.rfl

lemma zero_mem_mixedIntFeasibleDom (A : Matrix κ ι ℝ) (S : Set ι) :
    (0 : κ → ℝ) ∈ mixedIntFeasibleDom A S := ⟨0, zero_mem_mixedIntFeasibleSet_zero A S⟩

lemma mem_mixedIntFeasibleDom_of_le {A : Matrix κ ι ℝ} {S : Set ι} {η₁ η₂ : κ → ℝ}
    (hη₁ : η₁ ∈ mixedIntFeasibleDom A S) (hle : η₁ ≤ η₂) : η₂ ∈ mixedIntFeasibleDom A S :=
  hη₁.mono (mixedIntFeasibleSet_mono_rhs hle)

lemma mixedIntFeasibleDom_anti_coords {A : Matrix κ ι ℝ} {S₁ S₂ : Set ι} (h : S₁ ⊆ S₂) :
    mixedIntFeasibleDom A S₂ ⊆ mixedIntFeasibleDom A S₁ :=
  fun _ hη ↦ hη.mono (mixedIntFeasibleSet_anti_coords h _)

/-- The parametric MIQP optimal value function
$V(c, \eta) = \inf \{q_c(y) \mid y \in H(\eta)\}$.

Note: `sInf` on `ℝ` defaults to `0` when $H(\eta)$ is empty or $q_c(H(\eta))$ is unbounded below;
meaningful optimal-value statements are guarded by `(c, η) ∈ mixedIntQuadDom Q A S`. -/
@[expose] noncomputable def mixedIntQuadVal (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) : ℝ :=
  sInf (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η)

@[grind =] lemma mixedIntQuadVal_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) :
    mixedIntQuadVal Q A S c η = sInf (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) := rfl

/-- The finiteness domain
$E = \{(c, \eta) \in \mathbb{R}^\iota \times \mathbb{R}^\kappa \mid \eta \in \Gamma \land
\mathrm{BddBelow}(q_c(H(\eta)))\}$ on which the MIQP infimum is finite. -/
@[expose] def mixedIntQuadDom (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι) :
    Set ((ι → ℝ) × (κ → ℝ)) :=
  {p | p.2 ∈ mixedIntFeasibleDom A S ∧
    BddBelow (mixedIntQuadObj Q p.1 '' mixedIntFeasibleSet A S p.2)}

lemma mixedIntQuadDom_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι) :
    mixedIntQuadDom Q A S =
      {p | p.2 ∈ mixedIntFeasibleDom A S ∧
        BddBelow (mixedIntQuadObj Q p.1 '' mixedIntFeasibleSet A S p.2)} := rfl

@[simp, grind =] lemma mem_mixedIntQuadDom_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} :
    (c, η) ∈ mixedIntQuadDom Q A S ↔
      η ∈ mixedIntFeasibleDom A S ∧
        BddBelow (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) := Iff.rfl

/-- For `(c, η) ∈ mixedIntQuadDom Q A S`, `mixedIntQuadVal Q A S c η` is a lower bound on the
objective over `mixedIntFeasibleSet A S η`. -/
theorem mixedIntQuadVal_le_of_mem {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {y : ι → ℝ} (hy : y ∈ mixedIntFeasibleSet A S η) :
    mixedIntQuadVal Q A S c η ≤ mixedIntQuadObj Q c y :=
  csInf_le hdom.2 ⟨y, hy, rfl⟩

/-- For `(c, η) ∈ mixedIntQuadDom Q A S`, any lower bound `m` on `mixedIntQuadObj Q c` over
`mixedIntFeasibleSet A S η` satisfies `m ≤ mixedIntQuadVal Q A S c η`. -/
theorem le_mixedIntQuadVal_of_forall {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S) {m : ℝ}
    (hm : ∀ y ∈ mixedIntFeasibleSet A S η, m ≤ mixedIntQuadObj Q c y) :
    m ≤ mixedIntQuadVal Q A S c η :=
  le_csInf (hdom.1.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hm y hy)

/-- `mixedIntQuadVal` is antitone in the right-hand side `η` on `mixedIntQuadDom`. -/
theorem mixedIntQuadVal_anti_rhs {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η₁ η₂ : κ → ℝ} (hη₁ : η₁ ∈ mixedIntFeasibleDom A S)
    (hdom₂ : (c, η₂) ∈ mixedIntQuadDom Q A S) (hle : η₁ ≤ η₂) :
    mixedIntQuadVal Q A S c η₂ ≤ mixedIntQuadVal Q A S c η₁ :=
  csInf_le_csInf hdom₂.2 (hη₁.image _) (Set.image_mono (mixedIntFeasibleSet_mono_rhs hle))

/-- The parametric MIQP sublevel set
$N(c, \eta, a) = \{y \in H(\eta) \mid q_c(y) \le a\}$. -/
@[expose] def mixedIntQuadSublevel (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (a : ℝ) : Set (ι → ℝ) :=
  {y | y ∈ mixedIntFeasibleSet A S η ∧ mixedIntQuadObj Q c y ≤ a}

lemma mixedIntQuadSublevel_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (a : ℝ) :
    mixedIntQuadSublevel Q A S c η a =
      {y | y ∈ mixedIntFeasibleSet A S η ∧ mixedIntQuadObj Q c y ≤ a} := rfl

@[simp, grind =] lemma mem_mixedIntQuadSublevel_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} {a : ℝ} {y : ι → ℝ} :
    y ∈ mixedIntQuadSublevel Q A S c η a ↔
      y ∈ mixedIntFeasibleSet A S η ∧ mixedIntQuadObj Q c y ≤ a := Iff.rfl

lemma mixedIntQuadSublevel_subset_feasible (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (a : ℝ) :
    mixedIntQuadSublevel Q A S c η a ⊆ mixedIntFeasibleSet A S η := fun _ hy ↦ hy.1

lemma mixedIntQuadSublevel_mono_level {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) :
    mixedIntQuadSublevel Q A S c η a₁ ⊆ mixedIntQuadSublevel Q A S c η a₂ :=
  fun _ hy ↦ ⟨hy.1, hy.2.trans h⟩

lemma mixedIntQuadSublevel_mono_rhs {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η₁ η₂ : κ → ℝ} (h : η₁ ≤ η₂) (a : ℝ) :
    mixedIntQuadSublevel Q A S c η₁ a ⊆ mixedIntQuadSublevel Q A S c η₂ a :=
  fun _ hy ↦ ⟨mixedIntFeasibleSet_mono_rhs h hy.1, hy.2⟩

/-- Every MIQP sublevel set `mixedIntQuadSublevel Q A S c η a` is closed. -/
theorem isClosed_mixedIntQuadSublevel (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (a : ℝ) :
    IsClosed (mixedIntQuadSublevel Q A S c η a) :=
  (isClosed_mixedIntFeasibleSet A S η).inter
    (isClosed_le (continuous_mixedIntQuadObj Q c) continuous_const)

/-- The sublevel parameter domain
$E_N = \{(c, \eta, a) \mid (c, \eta) \in E \land N(c, \eta, a) \neq \emptyset\}$. -/
@[expose] def mixedIntQuadSublevelDom (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι) :
    Set ((ι → ℝ) × (κ → ℝ) × ℝ) :=
  {q | (q.1, q.2.1) ∈ mixedIntQuadDom Q A S ∧
    (mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2).Nonempty}

lemma mixedIntQuadSublevelDom_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι) :
    mixedIntQuadSublevelDom Q A S =
      {q | (q.1, q.2.1) ∈ mixedIntQuadDom Q A S ∧
        (mixedIntQuadSublevel Q A S q.1 q.2.1 q.2.2).Nonempty} := rfl

@[simp, grind =] lemma mem_mixedIntQuadSublevelDom_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} {a : ℝ} :
    (c, η, a) ∈ mixedIntQuadSublevelDom Q A S ↔
      (c, η) ∈ mixedIntQuadDom Q A S ∧ (mixedIntQuadSublevel Q A S c η a).Nonempty := Iff.rfl

lemma mem_mixedIntQuadSublevelDom_of_le {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {a₁ a₂ : ℝ} (h : (c, η, a₁) ∈ mixedIntQuadSublevelDom Q A S)
    (hle : a₁ ≤ a₂) : (c, η, a₂) ∈ mixedIntQuadSublevelDom Q A S :=
  ⟨h.1, h.2.mono (mixedIntQuadSublevel_mono_level hle)⟩

/-- Whenever `(c, η) ∈ mixedIntQuadDom Q A S` and `0 < ε`, the sublevel set at level
`V(c, η) + ε` is nonempty, so `(c, η, V(c, η) + ε) ∈ E_N`. -/
theorem mem_mixedIntQuadSublevelDom_val_add_of_pos {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S)
    {ε : ℝ} (hε : 0 < ε) :
    (c, η, mixedIntQuadVal Q A S c η + ε) ∈ mixedIntQuadSublevelDom Q A S := by
  refine ⟨hdom, ?_⟩
  have hlt : mixedIntQuadVal Q A S c η < mixedIntQuadVal Q A S c η + ε := by linarith
  obtain ⟨_, ⟨y, hy, rfl⟩, hylt⟩ := exists_lt_of_csInf_lt (hdom.1.image _) hlt
  exact ⟨y, hy, hylt.le⟩

end FeasibleAndValue

/-! ### Junk-Free $\varepsilon$-Optimal and Exact Optimal Solution Sets -/

section SuboptimalSets

variable {ι κ : Type*} [Fintype ι]

/-- Junk-free $\varepsilon$-optimal solution set $\psi_\varepsilon(c, \eta, \varepsilon)$:
equals $\{y \in H(\eta) \mid q_c(y) \le V(c, \eta) + \varepsilon\}$ when $(c, \eta) \in E$, and
`∅` outside $E$. Guarding by `(c, η) ∈ mixedIntQuadDom Q A S` prevents totalized `sInf = 0` values
from creating spurious points when the problem is unbounded below. -/
@[expose] noncomputable def mixedIntQuadEpsOptSet (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (ε : ℝ) : Set (ι → ℝ) :=
  {y | (c, η) ∈ mixedIntQuadDom Q A S ∧ y ∈ mixedIntFeasibleSet A S η ∧
    mixedIntQuadObj Q c y ≤ mixedIntQuadVal Q A S c η + ε}

lemma mixedIntQuadEpsOptSet_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (ε : ℝ) :
    mixedIntQuadEpsOptSet Q A S c η ε =
      {y | (c, η) ∈ mixedIntQuadDom Q A S ∧ y ∈ mixedIntFeasibleSet A S η ∧
        mixedIntQuadObj Q c y ≤ mixedIntQuadVal Q A S c η + ε} := rfl

@[grind =] lemma mem_mixedIntQuadEpsOptSet_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} {ε : ℝ} {y : ι → ℝ} :
    y ∈ mixedIntQuadEpsOptSet Q A S c η ε ↔
      (c, η) ∈ mixedIntQuadDom Q A S ∧ y ∈ mixedIntFeasibleSet A S η ∧
        mixedIntQuadObj Q c y ≤ mixedIntQuadVal Q A S c η + ε := Iff.rfl

/-- Intrinsic universal characterization of `mixedIntQuadEpsOptSet` avoiding `sInf`: a point `y` is
$\varepsilon$-optimal if and only if it is feasible and `q_c(y) ≤ q_c(y') + ε` for every feasible
point `y'`. -/
theorem mem_mixedIntQuadEpsOptSet_iff_forall {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {ε : ℝ} {y : ι → ℝ} :
    y ∈ mixedIntQuadEpsOptSet Q A S c η ε ↔
      y ∈ mixedIntFeasibleSet A S η ∧
        ∀ y' ∈ mixedIntFeasibleSet A S η, mixedIntQuadObj Q c y ≤ mixedIntQuadObj Q c y' + ε := by
  constructor
  · rintro ⟨hdom, hy, hle⟩
    refine ⟨hy, fun y' hy' ↦ ?_⟩
    have hval := mixedIntQuadVal_le_of_mem hdom hy'
    linarith
  · rintro ⟨hy, hall⟩
    have hbdd : BddBelow (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) := by
      refine ⟨mixedIntQuadObj Q c y - ε, ?_⟩
      rintro _ ⟨y', hy', rfl⟩; linarith [hall y' hy']
    have hdom : (c, η) ∈ mixedIntQuadDom Q A S := ⟨⟨y, hy⟩, hbdd⟩
    refine ⟨hdom, hy, ?_⟩
    have hle : mixedIntQuadObj Q c y - ε ≤ mixedIntQuadVal Q A S c η :=
      le_mixedIntQuadVal_of_forall hdom fun y' hy' ↦ by linarith [hall y' hy']
    linarith

/-- On `mixedIntQuadDom Q A S`, `mixedIntQuadEpsOptSet` coincides with the sublevel set at level
`mixedIntQuadVal Q A S c η + ε`. -/
theorem mixedIntQuadEpsOptSet_eq_sublevel {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S) (ε : ℝ) :
    mixedIntQuadEpsOptSet Q A S c η ε =
      mixedIntQuadSublevel Q A S c η (mixedIntQuadVal Q A S c η + ε) := by
  ext y; simp [mem_mixedIntQuadEpsOptSet_iff, hdom]

/-- Outside `mixedIntQuadDom Q A S`, `mixedIntQuadEpsOptSet` is empty. -/
theorem mixedIntQuadEpsOptSet_eq_empty_of_notMem_dom {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ}
    {S : Set ι} {c : ι → ℝ} {η : κ → ℝ} (hndom : (c, η) ∉ mixedIntQuadDom Q A S) (ε : ℝ) :
    mixedIntQuadEpsOptSet Q A S c η ε = ∅ := by
  ext y; simp [mem_mixedIntQuadEpsOptSet_iff, hndom]

lemma mem_mixedIntQuadDom_of_epsOptSet_nonempty {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {ε : ℝ}
    (hne : (mixedIntQuadEpsOptSet Q A S c η ε).Nonempty) :
    (c, η) ∈ mixedIntQuadDom Q A S := let ⟨_, hy⟩ := hne; hy.1

lemma mixedIntQuadEpsOptSet_subset_feasible (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (ε : ℝ) :
    mixedIntQuadEpsOptSet Q A S c η ε ⊆ mixedIntFeasibleSet A S η := fun _ hy ↦ hy.2.1

lemma mixedIntQuadEpsOptSet_mono_eps {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    mixedIntQuadEpsOptSet Q A S c η ε₁ ⊆ mixedIntQuadEpsOptSet Q A S c η ε₂ :=
  fun _ ⟨hdom, hy, hle⟩ ↦ ⟨hdom, hy, by linarith⟩

/-- If `mixedIntQuadEpsOptSet Q A S c η ε` is nonempty, then `0 ≤ ε`. -/
theorem nonneg_of_epsOptSet_nonempty {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {ε : ℝ}
    (hne : (mixedIntQuadEpsOptSet Q A S c η ε).Nonempty) : 0 ≤ ε := by
  obtain ⟨y, hdom, hy, hle⟩ := hne
  linarith [mixedIntQuadVal_le_of_mem hdom hy]

/-- Whenever `ε < 0`, `mixedIntQuadEpsOptSet Q A S c η ε` is empty. -/
theorem mixedIntQuadEpsOptSet_eq_empty_of_neg (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) {ε : ℝ} (hε : ε < 0) :
    mixedIntQuadEpsOptSet Q A S c η ε = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  intro hy; linarith [nonneg_of_epsOptSet_nonempty ⟨y, hy⟩]

/-- Whenever `(c, η) ∈ mixedIntQuadDom Q A S` and `0 < ε`, `mixedIntQuadEpsOptSet Q A S c η ε` is
nonempty. -/
theorem nonempty_mixedIntQuadEpsOptSet_of_pos {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S) {ε : ℝ} (hε : 0 < ε) :
    (mixedIntQuadEpsOptSet Q A S c η ε).Nonempty := by
  rw [mixedIntQuadEpsOptSet_eq_sublevel hdom ε]
  exact (mem_mixedIntQuadSublevelDom_val_add_of_pos hdom hε).2

/-- Every $\varepsilon$-optimal solution set `mixedIntQuadEpsOptSet Q A S c η ε` is closed. -/
theorem isClosed_mixedIntQuadEpsOptSet (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) (ε : ℝ) :
    IsClosed (mixedIntQuadEpsOptSet Q A S c η ε) := by
  by_cases hdom : (c, η) ∈ mixedIntQuadDom Q A S
  · rw [mixedIntQuadEpsOptSet_eq_sublevel hdom ε]; exact isClosed_mixedIntQuadSublevel Q A S c η _
  · rw [mixedIntQuadEpsOptSet_eq_empty_of_notMem_dom hdom ε]; exact isClosed_empty

/-- The exact optimal solution set $\psi_0(c, \eta) = \psi_\varepsilon(c, \eta, 0)$. -/
@[expose] noncomputable def mixedIntQuadOptSet (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) : Set (ι → ℝ) :=
  mixedIntQuadEpsOptSet Q A S c η 0

lemma mixedIntQuadOptSet_def (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) :
    mixedIntQuadOptSet Q A S c η = mixedIntQuadEpsOptSet Q A S c η 0 := rfl

@[grind =] lemma mem_mixedIntQuadOptSet_iff {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {y : ι → ℝ} :
    y ∈ mixedIntQuadOptSet Q A S c η ↔
      (c, η) ∈ mixedIntQuadDom Q A S ∧ y ∈ mixedIntFeasibleSet A S η ∧
        mixedIntQuadObj Q c y ≤ mixedIntQuadVal Q A S c η := by
  simp [mixedIntQuadOptSet_def, mem_mixedIntQuadEpsOptSet_iff]

lemma mixedIntQuadOptSet_subset_epsOptSet {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    mixedIntQuadOptSet Q A S c η ⊆ mixedIntQuadEpsOptSet Q A S c η ε :=
  mixedIntQuadEpsOptSet_mono_eps hε

/-- Exact optimality characterization via `IsLeast`: `y ∈ mixedIntQuadOptSet Q A S c η` if and only
if `y ∈ H(η)` and `q_c(y)` is the least element of `q_c '' H(η)`. -/
theorem mem_mixedIntQuadOptSet_iff_isLeast {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} {y : ι → ℝ} :
    y ∈ mixedIntQuadOptSet Q A S c η ↔
      y ∈ mixedIntFeasibleSet A S η ∧
        IsLeast (mixedIntQuadObj Q c '' mixedIntFeasibleSet A S η) (mixedIntQuadObj Q c y) := by
  rw [mixedIntQuadOptSet_def, mem_mixedIntQuadEpsOptSet_iff_forall]
  constructor
  · rintro ⟨hy, hall⟩
    refine ⟨hy, ⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨y', hy', rfl⟩; simpa using hall y' hy'
  · rintro ⟨hy, _, hlb⟩
    refine ⟨hy, fun y' hy' ↦ ?_⟩; simpa using hlb ⟨y', hy', rfl⟩

/-- On `mixedIntQuadDom`, `y ∈ mixedIntQuadOptSet` if and only if `y` is feasible and attains the
exact infimum value `mixedIntQuadVal Q A S c η`. -/
theorem mem_mixedIntQuadOptSet_iff_eq_val {Q : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {S : Set ι}
    {c : ι → ℝ} {η : κ → ℝ} (hdom : (c, η) ∈ mixedIntQuadDom Q A S) {y : ι → ℝ} :
    y ∈ mixedIntQuadOptSet Q A S c η ↔
      y ∈ mixedIntFeasibleSet A S η ∧ mixedIntQuadObj Q c y = mixedIntQuadVal Q A S c η := by
  rw [mem_mixedIntQuadOptSet_iff]
  refine ⟨fun ⟨_, hy, hle⟩ ↦ ⟨hy, le_antisymm hle (mixedIntQuadVal_le_of_mem hdom hy)⟩,
    fun ⟨hy, heq⟩ ↦ ⟨hdom, hy, heq.le⟩⟩

/-- Every exact optimal solution set `mixedIntQuadOptSet Q A S c η` is closed. -/
theorem isClosed_mixedIntQuadOptSet (Q : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (S : Set ι)
    (c : ι → ℝ) (η : κ → ℝ) :
    IsClosed (mixedIntQuadOptSet Q A S c η) :=
  isClosed_mixedIntQuadEpsOptSet Q A S c η 0

end SuboptimalSets

/-! ### Bank–Hansel Integer-Projection Domains -/

section ProjectionDomains

variable {ι κ : Type*} [Fintype ι]

/-- The Bank–Hansel constant-projection domain
$\hat{\Gamma}(\eta_0) = \{\eta \in \Gamma \mid \Pi_S H(\eta) = \Pi_S H(\eta_0)\}$, where
$\Pi_S = \mathrm{Set.domRestrict}\ S : (\iota \to \mathbb{R}) \to (S \to \mathbb{R})$ restricts a
decision vector to its integer-constrained coordinates. -/
@[expose] def mixedIntProjEqDom (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) : Set (κ → ℝ) :=
  {η | η ∈ mixedIntFeasibleDom A S ∧
    S.domRestrict '' mixedIntFeasibleSet A S η = S.domRestrict '' mixedIntFeasibleSet A S η₀}

lemma mixedIntProjEqDom_def (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) :
    mixedIntProjEqDom A S η₀ =
      {η | η ∈ mixedIntFeasibleDom A S ∧
        S.domRestrict '' mixedIntFeasibleSet A S η =
          S.domRestrict '' mixedIntFeasibleSet A S η₀} := rfl

@[simp, grind =] lemma mem_mixedIntProjEqDom_iff {A : Matrix κ ι ℝ} {S : Set ι} {η₀ η : κ → ℝ} :
    η ∈ mixedIntProjEqDom A S η₀ ↔
      η ∈ mixedIntFeasibleDom A S ∧
        S.domRestrict '' mixedIntFeasibleSet A S η =
          S.domRestrict '' mixedIntFeasibleSet A S η₀ := Iff.rfl

/-- The Bank–Hansel superset-projection domain
$\Gamma^*(\eta_0) = \{\eta \in \Gamma \mid \Pi_S H(\eta_0) \subseteq \Pi_S H(\eta)\}$, capturing
parameters $\eta$ that preserve every integer projection feasible at $\eta_0$. -/
@[expose] def mixedIntProjSupersetDom (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) : Set (κ → ℝ) :=
  {η | η ∈ mixedIntFeasibleDom A S ∧
    S.domRestrict '' mixedIntFeasibleSet A S η₀ ⊆ S.domRestrict '' mixedIntFeasibleSet A S η}

lemma mixedIntProjSupersetDom_def (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) :
    mixedIntProjSupersetDom A S η₀ =
      {η | η ∈ mixedIntFeasibleDom A S ∧
        S.domRestrict '' mixedIntFeasibleSet A S η₀ ⊆
          S.domRestrict '' mixedIntFeasibleSet A S η} := rfl

@[simp, grind =] lemma mem_mixedIntProjSupersetDom_iff {A : Matrix κ ι ℝ} {S : Set ι}
    {η₀ η : κ → ℝ} :
    η ∈ mixedIntProjSupersetDom A S η₀ ↔
      η ∈ mixedIntFeasibleDom A S ∧
        S.domRestrict '' mixedIntFeasibleSet A S η₀ ⊆
          S.domRestrict '' mixedIntFeasibleSet A S η := Iff.rfl

lemma mixedIntProjEqDom_subset_feasibleDom (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) :
    mixedIntProjEqDom A S η₀ ⊆ mixedIntFeasibleDom A S := fun _ h ↦ h.1

lemma mixedIntProjSupersetDom_subset_feasibleDom (A : Matrix κ ι ℝ) (S : Set ι) (η₀ : κ → ℝ) :
    mixedIntProjSupersetDom A S η₀ ⊆ mixedIntFeasibleDom A S := fun _ h ↦ h.1

lemma self_mem_mixedIntProjEqDom {A : Matrix κ ι ℝ} {S : Set ι} {η₀ : κ → ℝ}
    (hη₀ : η₀ ∈ mixedIntFeasibleDom A S) : η₀ ∈ mixedIntProjEqDom A S η₀ := ⟨hη₀, rfl⟩

lemma self_mem_mixedIntProjSupersetDom {A : Matrix κ ι ℝ} {S : Set ι} {η₀ : κ → ℝ}
    (hη₀ : η₀ ∈ mixedIntFeasibleDom A S) : η₀ ∈ mixedIntProjSupersetDom A S η₀ :=
  ⟨hη₀, Subset.rfl⟩

lemma mem_mixedIntProjEqDom_symm {A : Matrix κ ι ℝ} {S : Set ι} {η₀ η₁ : κ → ℝ}
    (hη₀ : η₀ ∈ mixedIntFeasibleDom A S) (h : η₁ ∈ mixedIntProjEqDom A S η₀) :
    η₀ ∈ mixedIntProjEqDom A S η₁ := ⟨hη₀, h.2.symm⟩

lemma mem_mixedIntProjSupersetDom_trans {A : Matrix κ ι ℝ} {S : Set ι} {η₀ η₁ η₂ : κ → ℝ}
    (h₁ : η₁ ∈ mixedIntProjSupersetDom A S η₀) (h₂ : η₂ ∈ mixedIntProjSupersetDom A S η₁) :
    η₂ ∈ mixedIntProjSupersetDom A S η₀ := ⟨h₂.1, h₁.2.trans h₂.2⟩

/-- Constant-projection inclusion $\hat{\Gamma}(\eta_0) \subseteq \Gamma^*(\eta_0)$. -/
theorem mixedIntProjEqDom_subset_mixedIntProjSupersetDom (A : Matrix κ ι ℝ) (S : Set ι)
    (η₀ : κ → ℝ) :
    mixedIntProjEqDom A S η₀ ⊆ mixedIntProjSupersetDom A S η₀ :=
  fun _ ⟨hη, heq⟩ ↦ ⟨hη, heq.superset⟩

/-- Any $\eta_1 \in \hat{\Gamma}(\eta_0)$ defines the same constant-projection cell:
$\hat{\Gamma}(\eta_1) = \hat{\Gamma}(\eta_0)$. -/
theorem mixedIntProjEqDom_eq_of_mem {A : Matrix κ ι ℝ} {S : Set ι} {η₀ η₁ : κ → ℝ}
    (h : η₁ ∈ mixedIntProjEqDom A S η₀) :
    mixedIntProjEqDom A S η₁ = mixedIntProjEqDom A S η₀ := by
  ext η; simp only [mem_mixedIntProjEqDom_iff, h.2]

/-- Upward monotonicity of $\Gamma^*$: if $\eta_0 \in \Gamma$ and $\eta_0 \le \eta$, then
$\eta \in \Gamma^*(\eta_0)$. -/
theorem mem_mixedIntProjSupersetDom_of_le {A : Matrix κ ι ℝ} {S : Set ι} {η₀ η : κ → ℝ}
    (hη₀ : η₀ ∈ mixedIntFeasibleDom A S) (hle : η₀ ≤ η) :
    η ∈ mixedIntProjSupersetDom A S η₀ :=
  ⟨mem_mixedIntFeasibleDom_of_le hη₀ hle, Set.image_mono (mixedIntFeasibleSet_mono_rhs hle)⟩

/-- Mutual $\Gamma^*$ membership characterizes $\hat{\Gamma}$ membership. -/
theorem mem_mixedIntProjEqDom_iff_superset_and {A : Matrix κ ι ℝ} {S : Set ι} {η₀ η : κ → ℝ}
    (hη₀ : η₀ ∈ mixedIntFeasibleDom A S) :
    η ∈ mixedIntProjEqDom A S η₀ ↔
      η ∈ mixedIntProjSupersetDom A S η₀ ∧ η₀ ∈ mixedIntProjSupersetDom A S η := by
  simp only [mem_mixedIntProjEqDom_iff, mem_mixedIntProjSupersetDom_iff, hη₀, true_and]
  exact ⟨fun ⟨hη, heq⟩ ↦ ⟨⟨hη, heq.superset⟩, heq.subset⟩,
    fun ⟨⟨hη, h1⟩, h2⟩ ↦ ⟨hη, Subset.antisymm h2 h1⟩⟩

/-- Fiber-nonemptiness characterization of $\eta \in \Gamma^*(\eta_0)$: $\eta \in \Gamma$ and for
every $y_0 \in H(\eta_0)$, the fixed-integer-coordinate fiber
$\{y \in H(\eta) \mid \forall i \in S, y_i = (y_0)_i\}$ is nonempty. -/
theorem mem_mixedIntProjSupersetDom_iff_fiber_nonempty {A : Matrix κ ι ℝ} {S : Set ι}
    {η₀ η : κ → ℝ} :
    η ∈ mixedIntProjSupersetDom A S η₀ ↔
      η ∈ mixedIntFeasibleDom A S ∧
        ∀ y₀ ∈ mixedIntFeasibleSet A S η₀,
          ({y ∈ mixedIntFeasibleSet A S η | ∀ i ∈ S, y i = y₀ i}).Nonempty := by
  rw [mem_mixedIntProjSupersetDom_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsub y₀ hy₀ ↦ ?_, fun hfib _ ⟨y₀, hy₀, hy₀_eq⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hres⟩ := hsub ⟨y₀, hy₀, rfl⟩
    exact ⟨y, hy, fun i hi ↦ Set.domRestrict_eq_domRestrict_iff.mp hres hi⟩
  · obtain ⟨y, hy, heq⟩ := hfib y₀ hy₀
    exact ⟨y, hy, (Set.domRestrict_eq_domRestrict_iff.mpr heq).trans hy₀_eq⟩

/-- Equivalent fiber characterization using `A *ᵥ y ≤ η` directly (since matching `y₀ ∈ H(η₀)` on
`S` automatically preserves integrality on `S`). -/
theorem mem_mixedIntProjSupersetDom_iff_halfspace_fiber {A : Matrix κ ι ℝ} {S : Set ι}
    {η₀ η : κ → ℝ} :
    η ∈ mixedIntProjSupersetDom A S η₀ ↔
      η ∈ mixedIntFeasibleDom A S ∧
        ∀ y₀ ∈ mixedIntFeasibleSet A S η₀,
          ∃ y : ι → ℝ, A *ᵥ y ≤ η ∧ ∀ i ∈ S, y i = y₀ i := by
  rw [mem_mixedIntProjSupersetDom_iff_fiber_nonempty]
  refine and_congr_right fun _ ↦ forall₂_congr fun y₀ hy₀ ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hy, heq⟩; exact ⟨y, hy.1, heq⟩
  · rintro ⟨y, hAy, heq⟩
    refine ⟨y, ⟨hAy, fun i hi ↦ ?_⟩, heq⟩
    rw [heq i hi]; exact hy₀.2 i hi

/-- Without integer constraints (`S = ∅`), the superset-projection domain $\Gamma^*(\eta_0)$ equals
the full feasible parameter domain $\Gamma$ for every $\eta_0$. -/
@[simp] theorem mixedIntProjSupersetDom_empty (A : Matrix κ ι ℝ) (η₀ : κ → ℝ) :
    mixedIntProjSupersetDom A (∅ : Set ι) η₀ = mixedIntFeasibleDom A ∅ := by
  ext η
  rw [mem_mixedIntProjSupersetDom_iff_fiber_nonempty]
  refine ⟨fun h ↦ h.1, fun hη ↦ ⟨hη, fun _ _ ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := hη
  exact ⟨y, hy, fun _ h ↦ h.elim⟩

/-- Without integer constraints (`S = ∅`), whenever $\eta_0 \in \Gamma$, the constant-projection
domain $\hat{\Gamma}(\eta_0)$ equals the full feasible parameter domain $\Gamma$. -/
theorem mixedIntProjEqDom_empty_of_mem (A : Matrix κ ι ℝ) {η₀ : κ → ℝ}
    (hη₀ : η₀ ∈ mixedIntFeasibleDom A ∅) :
    mixedIntProjEqDom A (∅ : Set ι) η₀ = mixedIntFeasibleDom A ∅ := by
  ext η
  rw [mem_mixedIntProjEqDom_iff_superset_and hη₀, mixedIntProjSupersetDom_empty,
    mixedIntProjSupersetDom_empty]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hη₀⟩⟩

end ProjectionDomains

/-! ### Leading-$s$-Coordinate Specializations (`Fin n`) -/

section LeadingCoords

/-- Leading-$s$-coordinate index subset `{i : Fin n | (i : ℕ) < s}` corresponding to the
paper convention $y_1, \dots, y_s \in \mathbb{Z}$ on `Fin n → ℝ`. -/
@[expose] def leadingCoords (n s : ℕ) : Set (Fin n) := {i | (i : ℕ) < s}

lemma leadingCoords_def (n s : ℕ) : leadingCoords n s = {i : Fin n | (i : ℕ) < s} := rfl

@[simp, grind =] lemma mem_leadingCoords_iff {n s : ℕ} {i : Fin n} :
    i ∈ leadingCoords n s ↔ (i : ℕ) < s := Iff.rfl

@[simp] lemma leadingCoords_zero (n : ℕ) : leadingCoords n 0 = ∅ := by ext i; simp

lemma leadingCoords_eq_univ_of_le {n s : ℕ} (h : n ≤ s) : leadingCoords n s = Set.univ := by
  ext i; simp [Nat.lt_of_lt_of_le i.isLt h]

@[simp] lemma leadingCoords_self (n : ℕ) : leadingCoords n n = Set.univ :=
  leadingCoords_eq_univ_of_le le_rfl

lemma leadingCoords_mono {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    leadingCoords n s₁ ⊆ leadingCoords n s₂ := fun _ hi ↦ lt_of_lt_of_le hi h

/-- Feasibility characterization for leading-$s$ integer coordinates: $y \in H(\eta)$ iff
$A y \le \eta$ and $y_i \in \mathbb{Z}$ for all $i < s$. -/
theorem mem_mixedIntFeasibleSet_leadingCoords_iff {m n s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {η : Fin m → ℝ} {y : Fin n → ℝ} :
    y ∈ mixedIntFeasibleSet A (leadingCoords n s) η ↔
      A *ᵥ y ≤ η ∧ ∀ i : Fin n, (i : ℕ) < s → ∃ z : ℤ, (z : ℝ) = y i := Iff.rfl

/-- Direct feasibility characterization for `{i : Fin n | (i : ℕ) < s}`. -/
theorem mem_mixedIntFeasibleSet_setOf_lt_iff {m n s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {η : Fin m → ℝ} {y : Fin n → ℝ} :
    y ∈ mixedIntFeasibleSet A {i : Fin n | (i : ℕ) < s} η ↔
      A *ᵥ y ≤ η ∧ ∀ i : Fin n, (i : ℕ) < s → ∃ z : ℤ, (z : ℝ) = y i := Iff.rfl

lemma mixedIntFeasibleSet_leadingCoords_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (η : Fin m → ℝ) :
    mixedIntFeasibleSet A (leadingCoords n 0) η = A.halfspacePolyhedron η := by simp

lemma mixedIntFeasibleSet_leadingCoords_of_le {m n s : ℕ} (h : n ≤ s)
    (A : Matrix (Fin m) (Fin n) ℝ) (η : Fin m → ℝ) :
    mixedIntFeasibleSet A (leadingCoords n s) η = A.halfspacePolyhedron η ∩ intPoints (Fin n) := by
  rw [leadingCoords_eq_univ_of_le h, mixedIntFeasibleSet_univ]

lemma mixedIntProjSupersetDom_leadingCoords_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (η₀ : Fin m → ℝ) :
    mixedIntProjSupersetDom A (leadingCoords n 0) η₀ = mixedIntFeasibleDom A ∅ := by simp

end LeadingCoords

/-! ### Counterexamples (`Fin 2`) -/

section Counterexamples

/-- Concrete non-rational matrix counterexample:
`Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)` is not rational. -/
theorem not_isRational_sqrt_two_smul_one_fin_two :
    ¬ IsRational (Real.sqrt 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  obtain ⟨q, hq⟩ := Matrix.isRational_iff_forall_exists_rat.mp h 0 0
  have hsq : Real.sqrt 2 = (q : ℝ) := by simpa using hq
  exact irrational_sqrt_two ⟨q, hsq.symm⟩

/-- Strict Bank–Hansel projection-domain inclusion $\hat{\Gamma}(0) \subsetneq \Gamma^*(0)$ on
`Fin 2` for $A = I_2$ and $S = \mathrm{univ}$: $\eta_1 = (1, 0)$ lies in $\Gamma^*(0)$ because
$\Pi_S H(0) \subseteq \Pi_S H(\eta_1)$, but acquires the new integer point $(1, 0) \notin H(0)$. -/
theorem mixedIntProjEqDom_ssubset_mixedIntProjSupersetDom_fin_two :
    mixedIntProjEqDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 ⊂
      mixedIntProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 := by
  refine LE.le.ssubset_of_not_superset
    (mixedIntProjEqDom_subset_mixedIntProjSupersetDom _ _ 0) fun hsub ↦ ?_
  let η₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hle : (0 : Fin 2 → ℝ) ≤ η₁ := fun i ↦ by fin_cases i <;> simp [η₁]
  have hsup : η₁ ∈ mixedIntProjSupersetDom (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 :=
    mem_mixedIntProjSupersetDom_of_le (zero_mem_mixedIntFeasibleDom _ _) hle
  have hη₁_feas : η₁ ∈ mixedIntFeasibleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ η₁ := by
    refine mem_mixedIntFeasibleSet_iff.mpr ⟨by simp, fun i _ ↦ ?_⟩
    fin_cases i
    · exact ⟨1, by simp [η₁]⟩
    · exact ⟨0, by simp [η₁]⟩
  have heq := (mem_mixedIntProjEqDom_iff.mp (hsub hsup)).2
  have hmem : (Set.univ : Set (Fin 2)).domRestrict η₁ ∈
      (Set.univ : Set (Fin 2)).domRestrict ''
        mixedIntFeasibleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) Set.univ 0 := by
    rw [← heq]; exact ⟨η₁, hη₁_feas, rfl⟩
  obtain ⟨y, hy0, hy_res⟩ := hmem
  have hy0_eq : y 0 = 1 := by
    simpa [η₁] using Set.domRestrict_eq_domRestrict_iff.mp hy_res (Set.mem_univ (0 : Fin 2))
  have hle0 : y 0 ≤ 0 := by simpa using hy0.1 0
  linarith

end Counterexamples

end PaperLib.Optimization
