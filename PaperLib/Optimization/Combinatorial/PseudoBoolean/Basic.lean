module

public import PaperLib.Combinatorics.BooleanFunction.ApproximateDegree
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Multilinear Pseudo-Boolean Polynomials, Möbius Inversion, Sign Classes, and Conic BPO Duality

This module develops (under standard Lean axioms) the foundational multilinear representation,
Möbius inversion, degree and sign hierarchies, binary non-negativity cone, and conic
linear-programming duality of pseudo-Boolean optimization on the canonical hypercube coefficient
space $(\iota \to \mathrm{Bool}) \to R$:

1. **Multilinear representation, degree slices, and evaluations**: monomial degree `monomialDeg`,
   unit coordinate exponents `unitExp`, degree slices `degSlice`, coordinate-slice projections
   `projSlice`, constant polynomials `constPoly`, multilinear extension evaluation `evalReal`,
   hypercube evaluation `evalCube`, and the `R`-linear isomorphism `multilinearEquiv` onto the
   submodule `multilinearSubmodule` of squarefree multivariate polynomials in `MvPolynomial ι R`.
2. **Möbius inversion, uniqueness, and multilinear extremality on $[0, 1]^\iota$**: the inclusion–
   exclusion Möbius transform `mobiusCoeff`, mutually inverse identities `mobiusCoeff_evalCube` and
   `evalCube_mobiusCoeff`, the bundled linear equivalence `evalCubeLinearEquiv`, coordinatewise
   affine decomposition of `evalReal`, and vertex extremality
   `exists_evalCube_le_evalReal_of_mem_Icc` and `exists_evalReal_le_evalCube_of_mem_Icc` on the unit
   cube $[0, 1]^\iota$.
3. **Degree, affine/linear classes, NNS/NPS sign classes, and binary non-negativity**: multilinear
   polynomial degree `polyDegree`, affine (`IsAffinePoly`) and homogeneous linear
   (`IsHomogLinearPoly`) classes, negative-nonlinear-sign (`IsNNS`, submodular-sign) and
   positive-nonlinear-sign (`IsNPS`, supermodular-sign) convex cones, binary non-negativity
   `IsBinaryNonneg` and its equivalence with non-negativity of `evalReal` on $[0, 1]^\iota$, the
   pointed cone `binaryNonnegCone`, and non-vacuity / separation witnesses on `Fin 2`.
4. **Polyhedrality of `binaryNonnegCone` and conic BPO duality**: finite half-space polyhedrality
   `isConvexPolyhedron_binaryNonnegCone` and topological closedness `isClosed_binaryNonnegCone`,
   the binary polynomial optimization minimum `bpoMinVal`, primal attainment `isLeast_bpoMinVal`,
   and exact conic duality `le_bpoMinVal_iff_sub_constPoly_mem_binaryNonnegCone` and
   `isGreatest_bpoDual`.

## Main definitions

- `PaperLib.Optimization.PseudoBoolean.monomialDeg`,
  `PaperLib.Optimization.PseudoBoolean.unitExp`,
  `PaperLib.Optimization.PseudoBoolean.degSlice`,
  `PaperLib.Optimization.PseudoBoolean.projSlice`,
  `PaperLib.Optimization.PseudoBoolean.constPoly`: monomial degree, unit exponents, degree
  slices, coordinate projections, and constant pseudo-Boolean polynomials.
- `PaperLib.Optimization.PseudoBoolean.evalReal`,
  `PaperLib.Optimization.PseudoBoolean.evalRealLinearMap`,
  `PaperLib.Optimization.PseudoBoolean.evalCube`,
  `PaperLib.Optimization.PseudoBoolean.evalCubeLinearMap`: multilinear evaluation on
  $\iota \to R$, cube evaluation on $\iota \to \mathrm{Bool}$, and their $R$-linear maps.
- `PaperLib.Optimization.PseudoBoolean.boolExp`,
  `PaperLib.Optimization.PseudoBoolean.toMvPolynomial`,
  `PaperLib.Optimization.PseudoBoolean.multilinearSubmodule`,
  `PaperLib.Optimization.PseudoBoolean.multilinearEquiv`: squarefree `MvPolynomial` embedding
  and submodule isomorphism.
- `PaperLib.Optimization.PseudoBoolean.mobiusCoeff`,
  `PaperLib.Optimization.PseudoBoolean.evalCubeLinearEquiv`: Möbius transform and bundled
  linear automorphism on $(\iota \to \mathrm{Bool}) \to R$.
- `PaperLib.Optimization.PseudoBoolean.polyDegree`,
  `PaperLib.Optimization.PseudoBoolean.IsAffinePoly`,
  `PaperLib.Optimization.PseudoBoolean.IsHomogLinearPoly`,
  `PaperLib.Optimization.PseudoBoolean.IsNNS`, `PaperLib.Optimization.PseudoBoolean.IsNPS`,
  `PaperLib.Optimization.PseudoBoolean.IsBinaryNonneg`,
  `PaperLib.Optimization.PseudoBoolean.binaryNonnegCone`,
  `PaperLib.Optimization.PseudoBoolean.bpoMinVal`: multilinear degree, affine/linear subspaces,
  NNS/NPS sign cones, the pointed cone of binary non-negative pseudo-Boolean polynomials, and
  the BPO optimal value.

## Main results

- `PaperLib.Optimization.PseudoBoolean.evalReal_boolIndicator`,
  `PaperLib.Optimization.PseudoBoolean.evalReal_toReal`,
  `PaperLib.Optimization.PseudoBoolean.eval_toMvPolynomial`,
  `PaperLib.Optimization.PseudoBoolean.evalBool_toMvPolynomial`: indicator bridges and
  evaluation compatibility with `MvPolynomial`.
- `PaperLib.Optimization.PseudoBoolean.mobiusCoeff_evalCube`,
  `PaperLib.Optimization.PseudoBoolean.evalCube_mobiusCoeff`,
  `PaperLib.Optimization.PseudoBoolean.evalCube_inj`,
  `PaperLib.Optimization.PseudoBoolean.evalCube_eq_iff`,
  `PaperLib.Optimization.PseudoBoolean.exists_evalCube_le_evalReal_of_mem_Icc`,
  `PaperLib.Optimization.PseudoBoolean.exists_evalReal_le_evalCube_of_mem_Icc`: Möbius inversion,
  multilinear uniqueness, and vertex extremality on $[0, 1]^\iota$.
- `PaperLib.Optimization.PseudoBoolean.isAffinePoly_iff_polyDegree_le_one`,
  `PaperLib.Optimization.PseudoBoolean.isAffinePoly_iff_isNNS_and_isNPS`,
  `PaperLib.Optimization.PseudoBoolean.isBinaryNonneg_iff_forall_mem_Icc`: degree/sign
  characterizations and equivalence between binary and $[0, 1]^\iota$ non-negativity.
- `PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_binaryNonnegCone`,
  `PaperLib.Optimization.PseudoBoolean.isClosed_binaryNonnegCone`,
  `PaperLib.Optimization.PseudoBoolean.isLeast_bpoMinVal`,
  `PaperLib.Optimization.PseudoBoolean.le_bpoMinVal_iff_sub_constPoly_mem_binaryNonnegCone`,
  `PaperLib.Optimization.PseudoBoolean.isGreatest_bpoDual`: polyhedrality, primal attainment,
  and conic duality for binary polynomial optimization.

## References

- Endre Boros and Peter L. Hammer, *Pseudo-Boolean optimization*, Discrete Applied Mathematics
  123 (2002), no. 1–3, 155–225, `doi:10.1016/s0166-218x(01)00341-9`.
- Yves Crama and Peter L. Hammer, *Boolean Functions: Theory, Algorithms, and Applications*,
  Cambridge University Press, 2011, `doi:10.1017/cbo9780511852008`.
- George L. Nemhauser and Laurence A. Wolsey, *Integer and Combinatorial Optimization*,
  John Wiley & Sons, 1988, `doi:10.1002/9781118627372`.
* Liding Xu, Leo Liberti, *Relaxations for binary polynomial optimization via signed
  certificates*, arXiv:2405.13447 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Optimization.PseudoBoolean

/-! ### Monomial Degree, Unit Exponents, Degree Slices, and Coordinate Projections -/

section MonomialDegAndSlices

variable {ι : Type*} [Fintype ι]

/-- The multilinear monomial degree $|\alpha| := |\{i \in \iota \mid \alpha_i = \mathrm{true}\}|$
of an exponent vector $\alpha : \iota \to \mathrm{Bool}$. -/
@[expose] def monomialDeg (α : ι → Bool) : ℕ := (BooleanFunction.boolSupport α).card

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.monomialDeg`. -/
lemma monomialDeg_def (α : ι → Bool) : monomialDeg α = (BooleanFunction.boolSupport α).card := rfl

/-- The all-`false` exponent vector has monomial degree $0$. -/
@[simp, grind =]
lemma monomialDeg_const_false : monomialDeg (fun _ : ι ↦ false) = 0 := by
  rw [monomialDeg_def, BooleanFunction.boolSupport_const_false, Finset.card_empty]

/-- The all-`true` exponent vector has monomial degree $|\iota|$. -/
@[simp, grind =]
lemma monomialDeg_const_true : monomialDeg (fun _ : ι ↦ true) = Fintype.card ι := by
  rw [monomialDeg_def, BooleanFunction.boolSupport_const_true, Finset.card_univ]

/-- An exponent vector $\alpha$ has monomial degree $0$ iff $\alpha$ is identically `false`. -/
lemma monomialDeg_eq_zero_iff {α : ι → Bool} : monomialDeg α = 0 ↔ α = fun _ ↦ false := by
  rw [monomialDeg_def, Finset.card_eq_zero, ← BooleanFunction.boolSupport_const_false,
    BooleanFunction.boolSupport_inj]

/-- Every multilinear exponent $\alpha : \iota \to \mathrm{Bool}$ has degree at most $|\iota|$. -/
lemma monomialDeg_le_card (α : ι → Bool) : monomialDeg α ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- Monomial degree is monotone with respect to the pointwise order on $\iota \to \mathrm{Bool}$. -/
lemma monomialDeg_mono {β α : ι → Bool} (h : β ≤ α) : monomialDeg β ≤ monomialDeg α := by
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [BooleanFunction.mem_boolSupport_iff] at hi ⊢
  have hle := h i
  rw [hi] at hle
  cases hα : α i
  · rw [hα] at hle
    exact False.elim ((by decide : ¬ (true ≤ false)) hle)
  · rfl

/-- The finite slice $\mathbb{B}_{a:b} := \{\alpha \mid a \le |\alpha| \le b\}$ of multilinear
exponents with degree in $[a, b]$. -/
noncomputable def degSlice (a b : ℕ) : Finset (ι → Bool) := by
  classical exact Finset.univ.filter fun α ↦ a ≤ monomialDeg α ∧ monomialDeg α ≤ b

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.degSlice`. -/
lemma degSlice_def (a b : ℕ) :
    degSlice (ι := ι) a b = by
      classical exact Finset.univ.filter fun α ↦ a ≤ monomialDeg α ∧ monomialDeg α ≤ b := by
  rfl

/-- Membership in `degSlice a b` holds if and only if $a \le |\alpha| \le b$. -/
@[simp, grind =]
lemma mem_degSlice_iff {a b : ℕ} {α : ι → Bool} :
    α ∈ degSlice a b ↔ a ≤ monomialDeg α ∧ monomialDeg α ≤ b := by
  classical simp [degSlice]

/-- Membership in `degSlice 0 0` holds if and only if $\alpha$ is identically `false`. -/
lemma mem_degSlice_zero_zero_iff {α : ι → Bool} : α ∈ degSlice 0 0 ↔ α = fun _ ↦ false := by
  simp [monomialDeg_eq_zero_iff]

/-- Membership in `degSlice 1 1` holds iff `BooleanFunction.boolSupport α` is a singleton. -/
lemma mem_degSlice_one_one_iff {α : ι → Bool} :
    α ∈ degSlice 1 1 ↔ ∃ j : ι, BooleanFunction.boolSupport α = {j} := by
  rw [mem_degSlice_iff, ← Nat.le_antisymm_iff, eq_comm, monomialDeg_def, Finset.card_eq_one]

end MonomialDegAndSlices

section UnitExp

variable {ι : Type*} [DecidableEq ι]

/-- The unit coordinate exponent $e^j : \iota \to \mathrm{Bool}$, equal to `true` iff $i = j$. -/
@[expose] def unitExp (j : ι) : ι → Bool := fun i ↦ decide (i = j)

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.unitExp`. -/
lemma unitExp_def (j : ι) : unitExp j = fun i ↦ decide (i = j) := rfl

/-- Evaluating `unitExp j` at coordinate $j$ yields `true`. -/
@[simp, grind =]
lemma unitExp_same (j : ι) : unitExp j j = true := by simp [unitExp]

/-- Evaluating `unitExp j` at $i \ne j$ yields `false`. -/
lemma unitExp_of_ne {i j : ι} (h : i ≠ j) : unitExp j i = false := by simp [unitExp, h]

/-- Over a finite index type, the Boolean support of `unitExp j` is `{j}`. -/
@[simp, grind =]
lemma boolSupport_unitExp [Fintype ι] (j : ι) :
    BooleanFunction.boolSupport (unitExp j) = {j} := by
  ext i
  rw [BooleanFunction.mem_boolSupport_iff, Finset.mem_singleton, unitExp_def, decide_eq_true_iff]

/-- Over a finite index type, every unit exponent `unitExp j` has monomial degree $1$. -/
@[simp, grind =]
lemma monomialDeg_unitExp [Fintype ι] (j : ι) : monomialDeg (unitExp j) = 1 := by
  rw [monomialDeg_def, boolSupport_unitExp, Finset.card_singleton]

/-- Over a finite index type with decidable equality, $\alpha \in \mathrm{degSlice}\,1\,1$ iff
$\alpha = \mathrm{unitExp}\,j$ for some $j \in \iota$. -/
lemma mem_degSlice_one_one_iff_exists_unitExp [Fintype ι] {α : ι → Bool} :
    α ∈ degSlice 1 1 ↔ ∃ j : ι, α = unitExp j := by
  rw [mem_degSlice_one_one_iff]
  exact exists_congr fun j ↦ by rw [← boolSupport_unitExp j, BooleanFunction.boolSupport_inj]

end UnitExp

section ProjSliceAndConstPoly

/-- Coordinate projection `projSlice A f` onto $A$, vanishing outside $A$. -/
noncomputable def projSlice {ι R : Type*} [Zero R] (A : Finset (ι → Bool))
    (f : (ι → Bool) → R) : (ι → Bool) → R := by
  classical exact fun α ↦ if α ∈ A then f α else 0

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.projSlice`. -/
lemma projSlice_def {ι R : Type*} [Zero R] (A : Finset (ι → Bool)) (f : (ι → Bool) → R) :
    projSlice A f = by classical exact fun α ↦ if α ∈ A then f α else 0 := by
  rfl

/-- Evaluating `projSlice A f` at $\alpha \in A$ returns $f(\alpha)$. -/
@[simp, grind =]
lemma projSlice_apply_of_mem {ι R : Type*} [Zero R] {A : Finset (ι → Bool)}
    (f : (ι → Bool) → R) {α : ι → Bool} (hα : α ∈ A) : projSlice A f α = f α := by
  classical simp [projSlice, hα]

/-- Evaluating `projSlice A f` at $\alpha \notin A$ returns $0$. -/
@[simp, grind =]
lemma projSlice_apply_of_notMem {ι R : Type*} [Zero R] {A : Finset (ι → Bool)}
    (f : (ι → Bool) → R) {α : ι → Bool} (hα : α ∉ A) : projSlice A f α = 0 := by
  classical simp [projSlice, hα]

/-- `PaperLib.Optimization.PseudoBoolean.projSlice` is idempotent. -/
@[simp, grind =]
lemma projSlice_idem {ι R : Type*} [Zero R] (A : Finset (ι → Bool)) (f : (ι → Bool) → R) :
    projSlice A (projSlice A f) = projSlice A f := by
  ext α; by_cases hα : α ∈ A <;> simp [hα]

/-- Complementary slice decomposition $f|_A + f|_{A^c} = f$ on the finite Boolean hypercube. -/
lemma projSlice_add_projSlice_compl {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (A : Finset (ι → Bool)) (f : (ι → Bool) → R) :
    projSlice A f + projSlice Aᶜ f = f := by
  ext α; by_cases hα : α ∈ A <;> simp [hα]

/-- The constant pseudo-Boolean polynomial placing $c$ at degree $0$ and $0$ elsewhere. -/
@[expose] def constPoly {ι R : Type*} [Fintype ι] [Zero R] (c : R) : (ι → Bool) → R :=
  fun α ↦ if monomialDeg α = 0 then c else 0

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.constPoly`. -/
lemma constPoly_def {ι R : Type*} [Fintype ι] [Zero R] (c : R) :
    constPoly (ι := ι) c = fun α ↦ if monomialDeg α = 0 then c else 0 := rfl

/-- Evaluating `constPoly c` at the all-`false` exponent returns $c$. -/
@[simp, grind =]
lemma constPoly_const_false {ι R : Type*} [Fintype ι] [Zero R] (c : R) :
    constPoly c (fun _ : ι ↦ false) = c := by simp [constPoly]

/-- Evaluating `constPoly c` at any positive-degree exponent returns $0$. -/
lemma constPoly_of_monomialDeg_pos {ι R : Type*} [Fintype ι] [Zero R] (c : R)
    {α : ι → Bool} (h : 0 < monomialDeg α) : constPoly c α = 0 := by
  simp [constPoly, h.ne']

/-- Evaluating `constPoly c` at any exponent distinct from `fun _ ↦ false` returns $0$. -/
lemma constPoly_of_ne_const_false {ι R : Type*} [Fintype ι] [Zero R] (c : R)
    {α : ι → Bool} (h : α ≠ fun _ ↦ false) : constPoly c α = 0 := by
  simp [constPoly, mt monomialDeg_eq_zero_iff.mp h]

/-- The constant polynomial with scalar $0$ is the zero coefficient vector. -/
@[simp, grind =]
lemma constPoly_zero {ι R : Type*} [Fintype ι] [Zero R] :
    constPoly (0 : R) = (0 : (ι → Bool) → R) := by ext α; simp [constPoly]

/-- `PaperLib.Optimization.PseudoBoolean.constPoly` preserves addition. -/
lemma constPoly_add {ι R : Type*} [Fintype ι] [AddZeroClass R] (c d : R) :
    constPoly (ι := ι) (c + d) = constPoly c + constPoly d := by
  ext α; by_cases h : monomialDeg α = 0 <;> simp [constPoly, h]

/-- `PaperLib.Optimization.PseudoBoolean.constPoly` preserves negation. -/
lemma constPoly_neg {ι R : Type*} [Fintype ι] [NegZeroClass R] (c : R) :
    constPoly (ι := ι) (-c) = -constPoly c := by
  ext α; by_cases h : monomialDeg α = 0 <;> simp [constPoly, h]

/-- `PaperLib.Optimization.PseudoBoolean.constPoly` preserves subtraction. -/
lemma constPoly_sub {ι R : Type*} [Fintype ι] [SubNegZeroMonoid R] (c d : R) :
    constPoly (ι := ι) (c - d) = constPoly c - constPoly d := by
  ext α; by_cases h : monomialDeg α = 0 <;> simp [constPoly, h]

/-- `PaperLib.Optimization.PseudoBoolean.constPoly` commutes with scalar multiplication. -/
lemma constPoly_smul {ι S R : Type*} [Fintype ι] [Zero S] [Zero R] [SMulWithZero S R]
    (s : S) (c : R) : constPoly (ι := ι) (s • c) = s • constPoly c := by
  ext α; by_cases h : monomialDeg α = 0 <;> simp [constPoly, h]

end ProjSliceAndConstPoly

/-! ### Multilinear Extension Evaluation, Hypercube Evaluation, and `MvPolynomial` Bridges -/

section Evaluations

/-- Multilinear polynomial evaluation $f(x) := \sum_{\alpha \in \{0,1\}^\iota} f_\alpha
\prod_{i : \alpha_i = 1} x_i$ at $x : \iota \to R$. -/
noncomputable def evalReal {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : (ι → Bool) → R) (x : ι → R) : R := by
  classical exact ∑ α : ι → Bool, f α * ∏ i ∈ BooleanFunction.boolSupport α, x i

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.evalReal`. -/
lemma evalReal_def {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : (ι → Bool) → R) (x : ι → R) :
    evalReal f x = by
      classical exact ∑ α : ι → Bool, f α * ∏ i ∈ BooleanFunction.boolSupport α, x i := by
  rfl

/-- Explicit sum formula for `evalReal` when `[DecidableEq ι]` is available. -/
lemma evalReal_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (f : (ι → Bool) → R) (x : ι → R) :
    evalReal f x = ∑ α : ι → Bool, f α * ∏ i ∈ BooleanFunction.boolSupport α, x i := by
  rw [evalReal_def]
  refine congr_arg (Finset.sum · _) ?_
  ext α
  simp

/-- Evaluating the zero coefficient vector via `evalReal` yields $0$. -/
@[simp, grind =]
lemma evalReal_zero {ι R : Type*} [Fintype ι] [CommSemiring R] (x : ι → R) :
    evalReal (0 : (ι → Bool) → R) x = 0 := by classical simp [evalReal]

/-- `PaperLib.Optimization.PseudoBoolean.evalReal` is additive in $f$. -/
lemma evalReal_add {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f g : (ι → Bool) → R) (x : ι → R) :
    evalReal (f + g) x = evalReal f x + evalReal g x := by
  classical simp [evalReal, add_mul, Finset.sum_add_distrib]

/-- `PaperLib.Optimization.PseudoBoolean.evalReal` preserves negation in $f$. -/
lemma evalReal_neg {ι R : Type*} [Fintype ι] [CommRing R]
    (f : (ι → Bool) → R) (x : ι → R) : evalReal (-f) x = -evalReal f x := by
  classical simp [evalReal]

/-- `PaperLib.Optimization.PseudoBoolean.evalReal` preserves subtraction in $f$. -/
lemma evalReal_sub {ι R : Type*} [Fintype ι] [CommRing R]
    (f g : (ι → Bool) → R) (x : ι → R) :
    evalReal (f - g) x = evalReal f x - evalReal g x := by
  classical simp [evalReal, sub_mul, Finset.sum_sub_distrib]

/-- `PaperLib.Optimization.PseudoBoolean.evalReal` is homogeneous in $f$. -/
lemma evalReal_smul {ι R : Type*} [Fintype ι] [CommSemiring R]
    (c : R) (f : (ι → Bool) → R) (x : ι → R) : evalReal (c • f) x = c * evalReal f x := by
  classical simp [evalReal, mul_assoc, Finset.mul_sum]

/-- Evaluating `constPoly c` at any point $x : \iota \to R$ returns $c$. -/
@[simp, grind =]
lemma evalReal_constPoly {ι R : Type*} [Fintype ι] [CommSemiring R] (c : R) (x : ι → R) :
    evalReal (constPoly c) x = c := by
  classical
  rw [evalReal_def, Finset.sum_eq_single (fun _ ↦ false)]
  · simp
  · exact fun α _ hne ↦ by rw [constPoly_of_ne_const_false c hne, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Evaluation at a fixed $x : \iota \to R$ as an $R$-linear functional. -/
@[expose] noncomputable def evalRealLinearMap {ι R : Type*} [Fintype ι] [CommSemiring R]
    (x : ι → R) : ((ι → Bool) → R) →ₗ[R] R where
  toFun f := evalReal f x
  map_add' f g := evalReal_add f g x
  map_smul' c f := by simp [evalReal_smul]

/-- Applying `evalRealLinearMap x` to $f$ computes `evalReal f x`. -/
@[simp, grind =]
lemma evalRealLinearMap_apply {ι R : Type*} [Fintype ι] [CommSemiring R]
    (x : ι → R) (f : (ι → Bool) → R) : evalRealLinearMap x f = evalReal f x := rfl

/-- Combinatorial hypercube evaluation $f(x) := \sum_{\alpha \le x} f_\alpha$ at
$x : \iota \to \mathrm{Bool}$. -/
noncomputable def evalCube {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f : (ι → Bool) → R) (x : ι → Bool) : R := by
  classical exact ∑ α ∈ Finset.univ.filter (· ≤ x), f α

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.evalCube`. -/
lemma evalCube_def {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f : (ι → Bool) → R) (x : ι → Bool) :
    evalCube f x = by classical exact ∑ α ∈ Finset.univ.filter (· ≤ x), f α := by
  rfl

/-- Explicit sum formula for `evalCube` when `[DecidableEq ι]` is available. -/
lemma evalCube_eq_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid R]
    (f : (ι → Bool) → R) (x : ι → Bool) :
    evalCube f x = ∑ α ∈ Finset.univ.filter (· ≤ x), f α := by
  rw [evalCube_def]
  refine congr_arg (Finset.sum · f) ?_
  ext α
  simp

/-- Evaluating the zero coefficient vector on the hypercube yields $0$. -/
@[simp, grind =]
lemma evalCube_zero {ι R : Type*} [Fintype ι] [AddCommMonoid R] (x : ι → Bool) :
    evalCube (0 : (ι → Bool) → R) x = 0 := by classical simp [evalCube]

/-- `PaperLib.Optimization.PseudoBoolean.evalCube` is additive in $f$. -/
lemma evalCube_add {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f g : (ι → Bool) → R) (x : ι → Bool) :
    evalCube (f + g) x = evalCube f x + evalCube g x := by
  classical simp [evalCube, Finset.sum_add_distrib]

/-- `PaperLib.Optimization.PseudoBoolean.evalCube` preserves negation in $f$. -/
lemma evalCube_neg {ι R : Type*} [Fintype ι] [AddCommGroup R]
    (f : (ι → Bool) → R) (x : ι → Bool) : evalCube (-f) x = -evalCube f x := by
  classical simp [evalCube]

/-- `PaperLib.Optimization.PseudoBoolean.evalCube` preserves subtraction in $f$. -/
lemma evalCube_sub {ι R : Type*} [Fintype ι] [AddCommGroup R]
    (f g : (ι → Bool) → R) (x : ι → Bool) :
    evalCube (f - g) x = evalCube f x - evalCube g x := by
  classical simp [evalCube, Finset.sum_sub_distrib]

/-- `PaperLib.Optimization.PseudoBoolean.evalCube` is homogeneous in $f$. -/
lemma evalCube_smul {ι R : Type*} [Fintype ι] [Semiring R]
    (c : R) (f : (ι → Bool) → R) (x : ι → Bool) : evalCube (c • f) x = c * evalCube f x := by
  classical simp [evalCube, Finset.mul_sum]

/-- Evaluating `constPoly c` at any Boolean configuration $x : \iota \to \mathrm{Bool}$ returns
$c$. -/
@[simp, grind =]
lemma evalCube_constPoly {ι R : Type*} [Fintype ι] [AddCommMonoid R] (c : R) (x : ι → Bool) :
    evalCube (constPoly c) x = c := by
  classical
  rw [evalCube_def, Finset.sum_eq_single (fun _ ↦ false)]
  · simp
  · exact fun _ _ hne ↦ constPoly_of_ne_const_false c hne
  · exact fun h ↦
      False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Bool.false_le _⟩))

/-- Hypercube evaluation at a fixed $x : \iota \to \mathrm{Bool}$ as an $R$-linear functional. -/
@[expose] noncomputable def evalCubeLinearMap {ι R : Type*} [Fintype ι] [Semiring R]
    (x : ι → Bool) : ((ι → Bool) → R) →ₗ[R] R where
  toFun f := evalCube f x
  map_add' f g := evalCube_add f g x
  map_smul' c f := by simp [evalCube_smul]

/-- Applying `evalCubeLinearMap x` to $f$ computes `evalCube f x`. -/
@[simp, grind =]
lemma evalCubeLinearMap_apply {ι R : Type*} [Fintype ι] [Semiring R]
    (x : ι → Bool) (f : (ι → Bool) → R) : evalCubeLinearMap x f = evalCube f x := rfl

/-- Evaluating `evalReal f` on the $\{0, 1\}$-indicator of $x$ agrees with `evalCube f x`. -/
lemma evalReal_boolIndicator {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : (ι → Bool) → R) (x : ι → Bool) :
    evalReal f (fun i ↦ if x i then (1 : R) else 0) = evalCube f x := by
  classical
  rw [evalReal_def, evalCube_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hle : α ≤ x
  · have hprod : (∏ i ∈ BooleanFunction.boolSupport α, (if x i then (1 : R) else 0)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hαi := BooleanFunction.mem_boolSupport_iff.mp hi
      have hle_i := hle i
      rw [hαi] at hle_i
      cases hxi : x i
      · rw [hxi] at hle_i
        exact False.elim ((by decide : ¬ (true ≤ false)) hle_i)
      · simp
    simp [hle, hprod]
  · have hex : ∃ i : ι, α i = true ∧ x i = false := by
      by_contra! h
      apply hle
      intro i
      cases hαi : α i
      · exact Bool.false_le _
      · cases hxi : x i
        · exact False.elim (h i hαi hxi)
        · exact le_rfl
    obtain ⟨i, hαi, hxi⟩ := hex
    have hprod : (∏ j ∈ BooleanFunction.boolSupport α, (if x j then (1 : R) else 0)) = 0 :=
      Finset.prod_eq_zero (BooleanFunction.mem_boolSupport_iff.mpr hαi) (by simp [hxi])
    simp [hle, hprod]

/-- Over $\mathbb{R}$, evaluating `evalReal f` on `Bool.toReal ∘ x` agrees with `evalCube f x`. -/
lemma evalReal_toReal {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    evalReal f (fun i ↦ (x i).toReal) = evalCube f x := by
  simp_rw [Bool.toReal_def]
  exact evalReal_boolIndicator f x

end Evaluations

section MvPolynomialBridge

/-- The $R$-submodule of multilinear (squarefree) polynomials in $R[X_i : i \in \iota]$, consisting
of polynomials whose support monomials have degree at most $1$ in every coordinate $i \in \iota$. -/
@[expose] def multilinearSubmodule {ι R : Type*} [CommSemiring R] :
    Submodule R (MvPolynomial ι R) where
  carrier := {p | ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1}
  zero_mem' m hm := by simp at hm
  add_mem' {p q} hp hq m hm i := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hpm | hqm
    · exact hp m hpm i
    · exact hq m hqm i
  smul_mem' c {p} hp m hm i := by
    rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hm
    exact hp m (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)) i

/-- Membership in `multilinearSubmodule` holds iff every support monomial has coordinate degree at
most $1$. -/
@[grind =]
lemma mem_multilinearSubmodule_iff {ι R : Type*} [CommSemiring R] {p : MvPolynomial ι R} :
    p ∈ multilinearSubmodule (ι := ι) (R := R) ↔ ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1 := Iff.rfl

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Canonical squarefree multi-index $\iota \to_0 \mathbb{N}$ associated to a Boolean exponent
$\alpha : \iota \to \mathrm{Bool}$. -/
@[expose] def boolExp (α : ι → Bool) : ι →₀ ℕ where
  support := BooleanFunction.boolSupport α
  toFun i := if α i then 1 else 0
  mem_support_toFun i := by rw [BooleanFunction.mem_boolSupport_iff]; cases α i <;> simp

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.boolExp`. -/
lemma boolExp_def (α : ι → Bool) :
    boolExp α =
      ⟨BooleanFunction.boolSupport α, fun i ↦ if α i then 1 else 0, fun i ↦ by
        rw [BooleanFunction.mem_boolSupport_iff]; cases α i <;> simp⟩ := rfl

/-- The support of `boolExp α` is `BooleanFunction.boolSupport α`. -/
@[simp, grind =]
lemma support_boolExp (α : ι → Bool) : (boolExp α).support = BooleanFunction.boolSupport α := rfl

/-- Coordinatewise evaluation of `boolExp α` at $i \in \iota$. -/
@[simp, grind =]
lemma boolExp_apply (α : ι → Bool) (i : ι) : boolExp α i = if α i then 1 else 0 := rfl

private lemma boolExp_injective : Function.Injective (boolExp (ι := ι)) := by
  intro α β h
  ext i
  have hi : boolExp α i = boolExp β i := congr_arg (fun m : ι →₀ ℕ ↦ m i) h
  rw [boolExp_apply, boolExp_apply] at hi
  cases hα : α i <;> cases hβ : β i <;> simp_all

private lemma boolExp_decide_eq_one {m : ι →₀ ℕ} (hm : ∀ i : ι, m i ≤ 1) :
    boolExp (fun i ↦ decide (m i = 1)) = m := by
  ext i
  have hi : m i = 0 ∨ m i = 1 := by have := hm i; omega
  rcases hi with h | h <;> simp [h]

/-- Embed a multilinear coefficient vector $f : (\iota \to \mathrm{Bool}) \to R$ as
$\sum_{\alpha \in \{0,1\}^\iota} f_\alpha X^\alpha \in R[X_i : i \in \iota]$. -/
noncomputable def toMvPolynomial (f : (ι → Bool) → R) : MvPolynomial ι R := by
  classical exact ∑ α : ι → Bool, MvPolynomial.monomial (boolExp α) (f α)

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.toMvPolynomial`. -/
lemma toMvPolynomial_def (f : (ι → Bool) → R) :
    toMvPolynomial f = by
      classical exact ∑ α : ι → Bool, MvPolynomial.monomial (boolExp α) (f α) := by
  rfl

/-- Extracting the coefficient of `boolExp α` in `toMvPolynomial f` recovers `f α`. -/
@[simp, grind =]
lemma coeff_toMvPolynomial_boolExp (f : (ι → Bool) → R) (α : ι → Bool) :
    (toMvPolynomial f).coeff (boolExp α) = f α := by
  classical
  rw [toMvPolynomial_def, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · simp
  · exact fun β _ hne ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hne (boolExp_injective h.symm))
  · exact fun h ↦ False.elim (h (Finset.mem_univ α))

/-- Every polynomial produced by `toMvPolynomial` belongs to `multilinearSubmodule`. -/
lemma toMvPolynomial_mem_multilinearSubmodule (f : (ι → Bool) → R) :
    toMvPolynomial f ∈ multilinearSubmodule (ι := ι) (R := R) := by
  classical
  intro m hm i
  rw [MvPolynomial.mem_support_iff, toMvPolynomial_def, MvPolynomial.coeff_sum] at hm
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [MvPolynomial.coeff_monomial] at hα
  split_ifs at hα with heq
  · subst heq
    rw [boolExp_apply]
    split_ifs <;> omega
  · exact False.elim (hα rfl)

/-- Canonical $R$-linear isomorphism between $(\iota \to \mathrm{Bool}) \to R$ and
`PaperLib.Optimization.PseudoBoolean.multilinearSubmodule`. -/
@[expose] noncomputable def multilinearEquiv :
    ((ι → Bool) → R) ≃ₗ[R] multilinearSubmodule (ι := ι) (R := R) where
  toFun f := ⟨toMvPolynomial f, toMvPolynomial_mem_multilinearSubmodule f⟩
  map_add' f g := by classical ext m : 2; simp [toMvPolynomial_def, Finset.sum_add_distrib]
  map_smul' c f := by
    classical ext m : 2; simp [toMvPolynomial_def, Finset.smul_sum, MvPolynomial.smul_monomial]
  invFun p α := (p : MvPolynomial ι R).coeff (boolExp α)
  left_inv f := funext (coeff_toMvPolynomial_boolExp f)
  right_inv p := by
    classical
    ext m
    dsimp only
    by_cases hm : ∀ i : ι, m i ≤ 1
    · rw [← boolExp_decide_eq_one hm, coeff_toMvPolynomial_boolExp]
    · have hnot : m ∉ (p : MvPolynomial ι R).support := fun hmem ↦ hm (p.property m hmem)
      rw [MvPolynomial.notMem_support_iff.mp hnot, toMvPolynomial_def, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      rintro rfl
      exact False.elim (hm fun i ↦ by rw [boolExp_apply]; split_ifs <;> omega)

/-- Coercing `multilinearEquiv f` to `MvPolynomial ι R` recovers `toMvPolynomial f`. -/
@[simp, grind =]
lemma coe_multilinearEquiv_apply (f : (ι → Bool) → R) :
    (multilinearEquiv f : MvPolynomial ι R) = toMvPolynomial f := rfl

/-- Applying `multilinearEquiv.symm` extracts the coefficient of `boolExp α`. -/
@[simp, grind =]
lemma multilinearEquiv_symm_apply (p : multilinearSubmodule (ι := ι) (R := R)) (α : ι → Bool) :
    multilinearEquiv.symm p α = (p : MvPolynomial ι R).coeff (boolExp α) := rfl

/-- Evaluating `toMvPolynomial f` via `MvPolynomial.eval` coincides with `evalReal f`. -/
lemma eval_toMvPolynomial (f : (ι → Bool) → R) (x : ι → R) :
    MvPolynomial.eval x (toMvPolynomial f) = evalReal f x := by
  classical
  rw [toMvPolynomial_def, evalReal_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod, support_boolExp]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by simp [BooleanFunction.mem_boolSupport_iff.mp hi]

/-- Evaluating `toMvPolynomial f` via `BooleanFunction.evalBool` coincides with `evalCube f`. -/
lemma evalBool_toMvPolynomial (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    BooleanFunction.evalBool (toMvPolynomial f) x = evalCube f x := by
  rw [BooleanFunction.evalBool_def, eval_toMvPolynomial, evalReal_toReal]

end MvPolynomialBridge

/-! ### Möbius Inversion, Uniqueness, and Multilinear Extremality on $[0, 1]^\iota$ -/

section MobiusAndExtremality

/-- The Möbius transform $(\mathcal{M} g)_\alpha := \sum_{\beta \le \alpha}
(-1)^{|\alpha| - |\beta|} g(\beta)$ recovering multilinear coefficients from hypercube values. -/
noncomputable def mobiusCoeff {ι R : Type*} [Fintype ι] [CommRing R]
    (g : (ι → Bool) → R) (α : ι → Bool) : R := by
  classical
  exact ∑ β ∈ Finset.univ.filter (· ≤ α), (-1 : R) ^ (monomialDeg α - monomialDeg β) * g β

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.mobiusCoeff`. -/
lemma mobiusCoeff_def {ι R : Type*} [Fintype ι] [CommRing R]
    (g : (ι → Bool) → R) (α : ι → Bool) :
    mobiusCoeff g α = by
      classical
      exact ∑ β ∈ Finset.univ.filter (· ≤ α),
        (-1 : R) ^ (monomialDeg α - monomialDeg β) * g β := by
  rfl

private lemma neg_one_pow_sub_eq_mul {R : Type*} [CommRing R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ (a - b) = (-1 : R) ^ a * (-1 : R) ^ b := by
  have hsq : ((-1 : R) ^ b) * ((-1 : R) ^ b) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (a - b) = (-1 : R) ^ (a - b) * (((-1 : R) ^ b) * ((-1 : R) ^ b)) := by
      rw [hsq, mul_one]
    _ = (-1 : R) ^ (a - b + b) * (-1 : R) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : R) ^ a * (-1 : R) ^ b := by rw [Nat.sub_add_cancel h]

private lemma monomialDeg_flipCoord_of_eq_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Bool} {i₀ : ι} (hβ : β i₀ = false) :
    monomialDeg (BooleanFunction.flipCoord i₀ β) = monomialDeg β + 1 := by
  have hsupp : BooleanFunction.boolSupport (BooleanFunction.flipCoord i₀ β) =
      insert i₀ (BooleanFunction.boolSupport β) := by
    ext j
    rw [BooleanFunction.mem_boolSupport_iff, Finset.mem_insert, BooleanFunction.mem_boolSupport_iff]
    by_cases hj : j = i₀
    · subst hj; simp [hβ]
    · simp [hj, BooleanFunction.flipCoord_of_ne β hj]
  have hnotmem : i₀ ∉ BooleanFunction.boolSupport β := by simp [hβ]
  rw [monomialDeg_def, hsupp, Finset.card_insert_of_notMem hnotmem, monomialDeg_def]

private lemma flipCoord_mem_Icc_of_false_of_true {ι : Type*} [DecidableEq ι]
    {γ α β : ι → Bool} {i₀ : ι} (hγ : γ i₀ = false) (hα : α i₀ = true)
    (hγβ : γ ≤ β) (hβα : β ≤ α) :
    γ ≤ BooleanFunction.flipCoord i₀ β ∧ BooleanFunction.flipCoord i₀ β ≤ α := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j = i₀
    · subst hj; rw [hγ]; exact Bool.false_le _
    · rw [BooleanFunction.flipCoord_of_ne β hj]; exact hγβ j
  · by_cases hj : j = i₀
    · subst hj; rw [hα]; exact Bool.le_true _
    · rw [BooleanFunction.flipCoord_of_ne β hj]; exact hβα j

private lemma sum_Icc_neg_one_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {γ α : ι → Bool} (hγα : γ ≤ α) :
    (∑ β ∈ Finset.univ.filter (fun β ↦ γ ≤ β ∧ β ≤ α), (-1 : R) ^ monomialDeg β) =
      if γ = α then (-1 : R) ^ monomialDeg α else 0 := by
  by_cases hne : γ = α
  · subst hne
    have hflt : Finset.univ.filter (fun β : ι → Bool ↦ γ ≤ β ∧ β ≤ γ) = {γ} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    simp [hflt]
  · simp only [hne, ↓reduceIte]
    have hex : ∃ i₀ : ι, γ i₀ = false ∧ α i₀ = true := by
      by_contra! h
      apply hne
      ext i
      have hle := hγα i
      cases hγi : γ i <;> cases hαi : α i
      · rfl
      · exact False.elim (h i hγi hαi)
      · rw [hγi, hαi] at hle
        exact False.elim ((by decide : ¬ (true ≤ false)) hle)
      · rfl
    obtain ⟨i₀, hγ0, hα1⟩ := hex
    let S := Finset.univ.filter (fun β : ι → Bool ↦ γ ≤ β ∧ β ≤ α)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun β ↦ β i₀ = false)]
    have hbij : (∑ β ∈ S.filter (fun β ↦ ¬ β i₀ = false), (-1 : R) ^ monomialDeg β) =
        ∑ β ∈ S.filter (fun β ↦ β i₀ = false), -((-1 : R) ^ monomialDeg β) := by
      refine Finset.sum_bij (fun β _ ↦ BooleanFunction.flipCoord i₀ β) ?_ ?_ ?_ ?_
      · intro β hβ
        rcases Finset.mem_filter.mp hβ with ⟨hβS, hβ1⟩
        rcases Finset.mem_filter.mp hβS with ⟨-, hγβ, hβα⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          flipCoord_mem_Icc_of_false_of_true hγ0 hα1 hγβ hβα⟩, ?_⟩
        simp [Bool.eq_true_of_not_eq_false hβ1]
      · exact fun β₁ _ β₂ _ h ↦ by simpa using congr_arg (BooleanFunction.flipCoord i₀) h
      · intro β hβ
        rcases Finset.mem_filter.mp hβ with ⟨hβS, hβ0⟩
        rcases Finset.mem_filter.mp hβS with ⟨-, hγβ, hβα⟩
        exact ⟨BooleanFunction.flipCoord i₀ β, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            flipCoord_mem_Icc_of_false_of_true hγ0 hα1 hγβ hβα⟩, by simp [hβ0]⟩,
          BooleanFunction.flipCoord_flipCoord i₀ β⟩
      · intro β hβ
        have hβtrue := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hβ).2
        have h0 : BooleanFunction.flipCoord i₀ β i₀ = false := by simp [hβtrue]
        have hdeg : monomialDeg β = monomialDeg (BooleanFunction.flipCoord i₀ β) + 1 := by
          simpa using monomialDeg_flipCoord_of_eq_false h0
        rw [hdeg, pow_succ, mul_neg_one]
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma sum_filter_le_comm {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (x : ι → Bool) (F : (ι → Bool) → (ι → Bool) → M) :
    (∑ α ∈ Finset.univ.filter (· ≤ x), ∑ β ∈ Finset.univ.filter (· ≤ α), F α β) =
      ∑ β ∈ Finset.univ.filter (· ≤ x),
        ∑ α ∈ Finset.univ.filter (fun α ↦ β ≤ α ∧ α ≤ x), F α β := by
  trans (∑ α : ι → Bool, ∑ β : ι → Bool, if β ≤ α ∧ α ≤ x then F α β else 0)
  · simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hα : α ≤ x <;> simp [hα]
  · rw [Finset.sum_comm]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : β ≤ x
    · simp [hβ]
    · simp only [hβ, ↓reduceIte]
      have hzero : (∑ α : ι → Bool, if β ≤ α ∧ α ≤ x then F α β else (0 : M)) = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [ite_eq_right_iff]
        rintro ⟨hβα, hαx⟩
        exact False.elim (hβ (hβα.trans hαx))
      exact hzero

private lemma sum_Icc_neg_one_pow_sub {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {γ α : ι → Bool} (hγα : γ ≤ α) :
    (∑ β ∈ Finset.univ.filter (fun β ↦ γ ≤ β ∧ β ≤ α),
      (-1 : R) ^ (monomialDeg α - monomialDeg β)) = if γ = α then 1 else 0 := by
  have hcongr : (∑ β ∈ Finset.univ.filter (fun β ↦ γ ≤ β ∧ β ≤ α),
      (-1 : R) ^ (monomialDeg α - monomialDeg β)) =
      (-1 : R) ^ monomialDeg α *
        ∑ β ∈ Finset.univ.filter (fun β ↦ γ ≤ β ∧ β ≤ α), (-1 : R) ^ monomialDeg β := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β hβ ↦
      neg_one_pow_sub_eq_mul (monomialDeg_mono (Finset.mem_filter.mp hβ).2.2)
  rw [hcongr, sum_Icc_neg_one_pow hγα]
  split_ifs with heq
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · rw [mul_zero]

/-- **Left Möbius Inversion**: applying `mobiusCoeff` to `evalCube f` recovers $f$. -/
theorem mobiusCoeff_evalCube {ι R : Type*} [Fintype ι] [CommRing R] (f : (ι → Bool) → R) :
    mobiusCoeff (evalCube f) = f := by
  classical
  ext α
  rw [mobiusCoeff_def]
  simp_rw [evalCube_def, Finset.mul_sum]
  rw [sum_filter_le_comm]
  have hinner : ∀ γ ∈ Finset.univ.filter (· ≤ α),
      (∑ β ∈ Finset.univ.filter (fun β ↦ γ ≤ β ∧ β ≤ α),
        (-1 : R) ^ (monomialDeg α - monomialDeg β) * f γ) = if γ = α then f α else 0 := by
    intro γ hγ
    simp_rw [mul_comm _ (f γ), ← Finset.mul_sum]
    rw [sum_Icc_neg_one_pow_sub (Finset.mem_filter.mp hγ).2]
    split_ifs with heq <;> simp [heq]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- **Right Möbius Inversion**: evaluating `mobiusCoeff g` via `evalCube` recovers $g$. -/
theorem evalCube_mobiusCoeff {ι R : Type*} [Fintype ι] [CommRing R] (g : (ι → Bool) → R) :
    evalCube (mobiusCoeff g) = g := by
  classical
  ext x
  rw [evalCube_def]
  simp_rw [mobiusCoeff_def]
  rw [sum_filter_le_comm]
  have hinner : ∀ β ∈ Finset.univ.filter (· ≤ x),
      (∑ α ∈ Finset.univ.filter (fun α ↦ β ≤ α ∧ α ≤ x),
        (-1 : R) ^ (monomialDeg α - monomialDeg β) * g β) = if β = x then g x else 0 := by
    intro β hβ
    have hpull : (∑ α ∈ Finset.univ.filter (fun α ↦ β ≤ α ∧ α ≤ x),
        (-1 : R) ^ (monomialDeg α - monomialDeg β) * g β) =
        ((-1 : R) ^ monomialDeg β * g β) *
          ∑ α ∈ Finset.univ.filter (fun α ↦ β ≤ α ∧ α ≤ x), (-1 : R) ^ monomialDeg α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [neg_one_pow_sub_eq_mul (monomialDeg_mono (Finset.mem_filter.mp hα).2.1)]
      ring
    rw [hpull, sum_Icc_neg_one_pow (Finset.mem_filter.mp hβ).2]
    split_ifs with heq
    · subst heq
      have hsq : (-1 : R) ^ monomialDeg β * (-1 : R) ^ monomialDeg β = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        ((-1 : R) ^ monomialDeg β * g β) * (-1 : R) ^ monomialDeg β =
            ((-1 : R) ^ monomialDeg β * (-1 : R) ^ monomialDeg β) * g β := by ring
        _ = g β := by rw [hsq, one_mul]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hinner]
  simp

/-- Bundled $R$-linear automorphism on $(\iota \to \mathrm{Bool}) \to R$ pairing `evalCube` with
its Möbius inverse `mobiusCoeff`. -/
@[expose] noncomputable def evalCubeLinearEquiv {ι R : Type*} [Fintype ι] [CommRing R] :
    ((ι → Bool) → R) ≃ₗ[R] ((ι → Bool) → R) where
  toFun := evalCube
  map_add' f g := funext (evalCube_add f g)
  map_smul' c f := funext (evalCube_smul c f)
  invFun := mobiusCoeff
  left_inv := mobiusCoeff_evalCube
  right_inv := evalCube_mobiusCoeff

/-- Applying `evalCubeLinearEquiv` computes `evalCube f`. -/
@[simp, grind =]
lemma evalCubeLinearEquiv_apply {ι R : Type*} [Fintype ι] [CommRing R] (f : (ι → Bool) → R) :
    evalCubeLinearEquiv f = evalCube f := rfl

/-- Applying `evalCubeLinearEquiv.symm` computes `mobiusCoeff g`. -/
@[simp, grind =]
lemma evalCubeLinearEquiv_symm_apply {ι R : Type*} [Fintype ι] [CommRing R] (g : (ι → Bool) → R) :
    evalCubeLinearEquiv.symm g = mobiusCoeff g := rfl

/-- Hypercube evaluation `evalCube` is injective over any commutative ring $R$. -/
lemma evalCube_inj {ι R : Type*} [Fintype ι] [CommRing R] :
    Function.Injective (evalCube (ι := ι) (R := R)) := evalCubeLinearEquiv.injective

/-- Two multilinear coefficient vectors over a commutative ring $R$ have identical hypercube
evaluations if and only if they are equal. -/
lemma evalCube_eq_iff {ι R : Type*} [Fintype ι] [CommRing R] {f g : (ι → Bool) → R} :
    evalCube f = evalCube g ↔ f = g := evalCube_inj.eq_iff

/-- **Coordinatewise Affine Decomposition**: for every coordinate $i_0 \in \iota$, `evalReal f y`
splits as $(1 - y_{i_0})\,f(y[i_0 \mapsto 0]) + y_{i_0}\,f(y[i_0 \mapsto 1])$. -/
lemma evalReal_eq_one_sub_mul_update_zero_add_mul_update_one {ι R : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] (f : (ι → Bool) → R) (y : ι → R) (i₀ : ι) :
    evalReal f y =
      (1 - y i₀) * evalReal f (Function.update y i₀ 0) +
        y i₀ * evalReal f (Function.update y i₀ 1) := by
  rw [evalReal_eq_sum, evalReal_eq_sum, evalReal_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hi : i₀ ∈ BooleanFunction.boolSupport α
  · have hp_y : (∏ j ∈ BooleanFunction.boolSupport α, y j) =
        y i₀ * ∏ j ∈ (BooleanFunction.boolSupport α).erase i₀, y j :=
      (Finset.mul_prod_erase (BooleanFunction.boolSupport α) y hi).symm
    have hp_0 : (∏ j ∈ BooleanFunction.boolSupport α, Function.update y i₀ 0 j) = 0 :=
      Finset.prod_eq_zero hi (by simp)
    have hp_1 : (∏ j ∈ BooleanFunction.boolSupport α, Function.update y i₀ 1 j) =
        ∏ j ∈ (BooleanFunction.boolSupport α).erase i₀, y j := by
      rw [← Finset.mul_prod_erase (BooleanFunction.boolSupport α) (Function.update y i₀ 1) hi,
        Function.update_self, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) 1 y
    rw [hp_y, hp_0, hp_1]
    ring
  · have hp_0 : (∏ j ∈ BooleanFunction.boolSupport α, Function.update y i₀ 0 j) =
        ∏ j ∈ BooleanFunction.boolSupport α, y j :=
      Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (by rintro rfl; exact hi hj) 0 y
    have hp_1 : (∏ j ∈ BooleanFunction.boolSupport α, Function.update y i₀ 1 j) =
        ∏ j ∈ BooleanFunction.boolSupport α, y j :=
      Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (by rintro rfl; exact hi hj) 1 y
    rw [hp_0, hp_1]
    ring

private lemma exists_evalCube_le_evalReal_aux {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∀ (k : ℕ) {y : ι → ℝ}, (∀ i, y i ∈ Set.Icc 0 1) →
      (Finset.univ.filter fun i : ι ↦ y i ≠ 0 ∧ y i ≠ 1).card = k →
      ∃ x : ι → Bool, evalCube f x ≤ evalReal f y
  | 0, y, _, hcard => by
    let x : ι → Bool := fun i ↦ decide (y i = 1)
    have hyx : y = fun i ↦ (x i).toReal := by
      ext i
      have hnot : i ∉ Finset.univ.filter (fun j : ι ↦ y j ≠ 0 ∧ y j ≠ 1) := by
        rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty i
      have hor : y i = 0 ∨ y i = 1 := by
        by_contra! h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      rcases hor with h | h <;> simp [x, h]
    exact ⟨x, by rw [hyx, evalReal_toReal]⟩
  | k + 1, y, hy, hcard => by
    classical
    have hne : (Finset.univ.filter fun i : ι ↦ y i ≠ 0 ∧ y i ≠ 1).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    have hy_upd : ∀ b ∈ ({0, 1} : Set ℝ), ∀ i, Function.update y i₀ b i ∈ Set.Icc (0 : ℝ) 1 := by
      intro b hb i
      by_cases h : i = i₀
      · subst h; rcases hb with rfl | rfl <;> simp
      · simpa [h] using hy i
    have hcard_upd : ∀ b ∈ ({0, 1} : Set ℝ),
        (Finset.univ.filter fun i : ι ↦
          Function.update y i₀ b i ≠ 0 ∧ Function.update y i₀ b i ≠ 1).card = k := by
      intro b hb
      have hflt : (Finset.univ.filter fun i : ι ↦
          Function.update y i₀ b i ≠ 0 ∧ Function.update y i₀ b i ≠ 1) =
          (Finset.univ.filter fun i : ι ↦ y i ≠ 0 ∧ y i ≠ 1).erase i₀ := by
        ext i
        by_cases h : i = i₀
        · subst h; rcases hb with rfl | rfl <;> simp
        · simp [h]
      have herase := Finset.card_erase_add_one hi₀
      rw [hflt]
      omega
    obtain ⟨x₀, hx₀⟩ := exists_evalCube_le_evalReal_aux f k
      (hy_upd 0 (by simp)) (hcard_upd 0 (by simp))
    obtain ⟨x₁, hx₁⟩ := exists_evalCube_le_evalReal_aux f k
      (hy_upd 1 (by simp)) (hcard_upd 1 (by simp))
    rcases hy i₀ with ⟨hyi_nonneg, hyi_le_one⟩
    rw [evalReal_eq_one_sub_mul_update_zero_add_mul_update_one f y i₀]
    rcases le_total (evalCube f x₀) (evalCube f x₁) with h01 | h10
    · exact ⟨x₀, by nlinarith⟩
    · exact ⟨x₁, by nlinarith⟩

/-- **Multilinear Minimum Attainment on $[0, 1]^\iota$**: for every $f : (\iota \to \mathrm{Bool})
\to \mathbb{R}$ and $y \in [0, 1]^\iota$, there exists $x : \iota \to \mathrm{Bool}$ with
`evalCube f x ≤ evalReal f y`. -/
theorem exists_evalCube_le_evalReal_of_mem_Icc {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) {y : ι → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    ∃ x : ι → Bool, evalCube f x ≤ evalReal f y :=
  exists_evalCube_le_evalReal_aux f _ hy rfl

/-- **Multilinear Maximum Attainment on $[0, 1]^\iota$**: for every $f : (\iota \to \mathrm{Bool})
\to \mathbb{R}$ and $y \in [0, 1]^\iota$, there exists $z : \iota \to \mathrm{Bool}$ with
`evalReal f y ≤ evalCube f z`. -/
theorem exists_evalReal_le_evalCube_of_mem_Icc {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) {y : ι → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    ∃ z : ι → Bool, evalReal f y ≤ evalCube f z := by
  obtain ⟨z, hz⟩ := exists_evalCube_le_evalReal_of_mem_Icc (-f) hy
  rw [evalCube_neg, evalReal_neg, neg_le_neg_iff] at hz
  exact ⟨z, hz⟩

end MobiusAndExtremality

/-! ### Degree, Affine/Linear Classes, NNS/NPS Sign Cones, and Binary Non-Negativity -/

section DegreeAndSignClasses

/-- The multilinear polynomial degree $\deg(f) := \max\{|\alpha| \mid f_\alpha \ne 0\}$ of a
coefficient vector $f : (\iota \to \mathrm{Bool}) \to R$ (equal to $0$ when $f = 0$). -/
noncomputable def polyDegree {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) : ℕ := by
  classical exact (Finset.univ.filter fun α ↦ f α ≠ 0).sup monomialDeg

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.polyDegree`. -/
lemma polyDegree_def {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) :
    polyDegree f = by
      classical exact (Finset.univ.filter fun α ↦ f α ≠ 0).sup monomialDeg := by
  rfl

/-- The zero coefficient vector has multilinear degree $0$. -/
@[simp, grind =]
lemma polyDegree_zero {ι R : Type*} [Fintype ι] [Zero R] :
    polyDegree (0 : (ι → Bool) → R) = 0 := by classical simp [polyDegree]

/-- Upper-bound characterization: $\deg(f) \le d$ iff $f_\alpha = 0$ whenever $|\alpha| > d$. -/
lemma polyDegree_le_iff {ι R : Type*} [Fintype ι] [Zero R] {f : (ι → Bool) → R} {d : ℕ} :
    polyDegree f ≤ d ↔ ∀ α : ι → Bool, d < monomialDeg α → f α = 0 := by
  classical
  rw [polyDegree_def, Finset.sup_le_iff]
  refine ⟨fun h α hlt ↦ ?_, fun h α hmem ↦ ?_⟩
  · by_contra hne
    exact hlt.not_ge (h α (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hne⟩))
  · by_contra hnotle
    exact (Finset.mem_filter.mp hmem).2 (h α (lt_of_not_ge hnotle))

/-- Any exponent $\alpha$ with $f_\alpha \ne 0$ satisfies $|\alpha| \le \deg(f)$. -/
lemma monomialDeg_le_polyDegree_of_ne_zero {ι R : Type*} [Fintype ι] [Zero R]
    {f : (ι → Bool) → R} {α : ι → Bool} (h : f α ≠ 0) : monomialDeg α ≤ polyDegree f := by
  classical
  rw [polyDegree_def]
  exact Finset.le_sup (f := monomialDeg) (Finset.mem_filter.mpr ⟨Finset.mem_univ α, h⟩)

/-- Every multilinear polynomial on $\iota \to \mathrm{Bool}$ has degree at most $|\iota|$. -/
lemma polyDegree_le_card {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) :
    polyDegree f ≤ Fintype.card ι :=
  polyDegree_le_iff.mpr fun α hlt ↦ absurd (monomialDeg_le_card α) hlt.not_ge

/-- Every nonzero multilinear polynomial $f \ne 0$ has a nonzero coefficient attaining
$|\alpha| = \deg(f)$. -/
lemma exists_monomialDeg_eq_polyDegree_of_ne_zero {ι R : Type*} [Fintype ι] [Zero R]
    {f : (ι → Bool) → R} (hf : f ≠ 0) :
    ∃ α : ι → Bool, f α ≠ 0 ∧ monomialDeg α = polyDegree f := by
  classical
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ι → Bool, f α₀ ≠ 0 := by by_contra! h; exact hf (funext h)
  have hne : (Finset.univ.filter fun α : ι → Bool ↦ f α ≠ 0).Nonempty :=
    ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ α₀, hα₀⟩⟩
  obtain ⟨α, hmem, hsup⟩ := Finset.exists_mem_eq_sup _ hne monomialDeg
  exact ⟨α, (Finset.mem_filter.mp hmem).2, by rw [polyDegree_def, hsup]⟩

/-- Predicate characterizing affine pseudo-Boolean polynomials ($f_\alpha = 0$ whenever
$|\alpha| \ge 2$). -/
@[expose] def IsAffinePoly {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) : Prop :=
  ∀ α : ι → Bool, 2 ≤ monomialDeg α → f α = 0

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.IsAffinePoly`. -/
lemma isAffinePoly_def {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) :
    IsAffinePoly f = ∀ α : ι → Bool, 2 ≤ monomialDeg α → f α = 0 := rfl

/-- Characterization of `PaperLib.Optimization.PseudoBoolean.IsAffinePoly`. -/
@[grind =]
lemma isAffinePoly_iff {ι R : Type*} [Fintype ι] [Zero R] {f : (ι → Bool) → R} :
    IsAffinePoly f ↔ ∀ α : ι → Bool, 2 ≤ monomialDeg α → f α = 0 := Iff.rfl

/-- A multilinear polynomial is affine if and only if `polyDegree f ≤ 1`. -/
lemma isAffinePoly_iff_polyDegree_le_one {ι R : Type*} [Fintype ι] [Zero R] {f : (ι → Bool) → R} :
    IsAffinePoly f ↔ polyDegree f ≤ 1 := by rw [isAffinePoly_iff, polyDegree_le_iff]; rfl

/-- Predicate characterizing homogeneous linear pseudo-Boolean polynomials ($f_\alpha = 0$ for
$|\alpha| \ne 1$). -/
@[expose] def IsHomogLinearPoly {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) : Prop :=
  ∀ α : ι → Bool, monomialDeg α ≠ 1 → f α = 0

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.IsHomogLinearPoly`. -/
lemma isHomogLinearPoly_def {ι R : Type*} [Fintype ι] [Zero R] (f : (ι → Bool) → R) :
    IsHomogLinearPoly f = ∀ α : ι → Bool, monomialDeg α ≠ 1 → f α = 0 := rfl

/-- Characterization of `PaperLib.Optimization.PseudoBoolean.IsHomogLinearPoly`. -/
@[grind =]
lemma isHomogLinearPoly_iff {ι R : Type*} [Fintype ι] [Zero R] {f : (ι → Bool) → R} :
    IsHomogLinearPoly f ↔ ∀ α : ι → Bool, monomialDeg α ≠ 1 → f α = 0 := Iff.rfl

/-- Every homogeneous linear pseudo-Boolean polynomial is affine. -/
lemma IsHomogLinearPoly.isAffinePoly {ι R : Type*} [Fintype ι] [Zero R] {f : (ι → Bool) → R}
    (hf : IsHomogLinearPoly f) : IsAffinePoly f := fun α hα ↦ hf α (by omega)

/-- Every constant polynomial `constPoly c` is affine. -/
lemma isAffinePoly_constPoly {ι R : Type*} [Fintype ι] [Zero R] (c : R) :
    IsAffinePoly (constPoly (ι := ι) c) := fun _ hα ↦ constPoly_of_monomialDeg_pos c (by omega)

/-- Affine pseudo-Boolean polynomials are closed under addition. -/
lemma IsAffinePoly.add {ι R : Type*} [Fintype ι] [AddZeroClass R] {f g : (ι → Bool) → R}
    (hf : IsAffinePoly f) (hg : IsAffinePoly g) : IsAffinePoly (f + g) :=
  fun α hα ↦ by simp [hf α hα, hg α hα]

/-- Affine pseudo-Boolean polynomials are closed under negation. -/
lemma IsAffinePoly.neg {ι R : Type*} [Fintype ι] [NegZeroClass R] {f : (ι → Bool) → R}
    (hf : IsAffinePoly f) : IsAffinePoly (-f) := fun α hα ↦ by simp [hf α hα]

/-- Affine pseudo-Boolean polynomials are closed under subtraction. -/
lemma IsAffinePoly.sub {ι R : Type*} [Fintype ι] [SubNegZeroMonoid R] {f g : (ι → Bool) → R}
    (hf : IsAffinePoly f) (hg : IsAffinePoly g) : IsAffinePoly (f - g) :=
  fun α hα ↦ by simp [hf α hα, hg α hα]

/-- Affine pseudo-Boolean polynomials are closed under scalar multiplication. -/
lemma IsAffinePoly.smul {ι S R : Type*} [Fintype ι] [Zero S] [Zero R] [SMulWithZero S R]
    (c : S) {f : (ι → Bool) → R} (hf : IsAffinePoly f) : IsAffinePoly (c • f) :=
  fun α hα ↦ by simp [hf α hα]

/-- Homogeneous linear pseudo-Boolean polynomials are closed under addition. -/
lemma IsHomogLinearPoly.add {ι R : Type*} [Fintype ι] [AddZeroClass R] {f g : (ι → Bool) → R}
    (hf : IsHomogLinearPoly f) (hg : IsHomogLinearPoly g) : IsHomogLinearPoly (f + g) :=
  fun α hα ↦ by simp [hf α hα, hg α hα]

/-- Homogeneous linear pseudo-Boolean polynomials are closed under scalar multiplication. -/
lemma IsHomogLinearPoly.smul {ι S R : Type*} [Fintype ι] [Zero S] [Zero R] [SMulWithZero S R]
    (c : S) {f : (ι → Bool) → R} (hf : IsHomogLinearPoly f) : IsHomogLinearPoly (c • f) :=
  fun α hα ↦ by simp [hf α hα]

/-- **Negative Nonlinear Sign (`IsNNS`)**: all nonlinear coefficients ($|\alpha| \ge 2$) satisfy
$f_\alpha \le 0$. -/
@[expose] def IsNNS {ι R : Type*} [Fintype ι] [Zero R] [LE R] (f : (ι → Bool) → R) : Prop :=
  ∀ α : ι → Bool, 2 ≤ monomialDeg α → f α ≤ 0

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.IsNNS`. -/
lemma isNNS_def {ι R : Type*} [Fintype ι] [Zero R] [LE R] (f : (ι → Bool) → R) :
    IsNNS f = ∀ α : ι → Bool, 2 ≤ monomialDeg α → f α ≤ 0 := rfl

/-- Characterization of `PaperLib.Optimization.PseudoBoolean.IsNNS`. -/
@[grind =]
lemma isNNS_iff {ι R : Type*} [Fintype ι] [Zero R] [LE R] {f : (ι → Bool) → R} :
    IsNNS f ↔ ∀ α : ι → Bool, 2 ≤ monomialDeg α → f α ≤ 0 := Iff.rfl

/-- **Positive Nonlinear Sign (`IsNPS`)**: all nonlinear coefficients ($|\alpha| \ge 2$) satisfy
$0 \le f_\alpha$. -/
@[expose] def IsNPS {ι R : Type*} [Fintype ι] [Zero R] [LE R] (f : (ι → Bool) → R) : Prop :=
  ∀ α : ι → Bool, 2 ≤ monomialDeg α → 0 ≤ f α

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.IsNPS`. -/
lemma isNPS_def {ι R : Type*} [Fintype ι] [Zero R] [LE R] (f : (ι → Bool) → R) :
    IsNPS f = ∀ α : ι → Bool, 2 ≤ monomialDeg α → 0 ≤ f α := rfl

/-- Characterization of `PaperLib.Optimization.PseudoBoolean.IsNPS`. -/
@[grind =]
lemma isNPS_iff {ι R : Type*} [Fintype ι] [Zero R] [LE R] {f : (ι → Bool) → R} :
    IsNPS f ↔ ∀ α : ι → Bool, 2 ≤ monomialDeg α → 0 ≤ f α := Iff.rfl

/-- Negation swaps `IsNPS` and `IsNNS`: `IsNPS (-f) ↔ IsNNS f`. -/
@[grind =]
lemma isNPS_neg_iff {ι R : Type*} [Fintype ι] [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {f : (ι → Bool) → R} : IsNPS (-f) ↔ IsNNS f := by
  simp [isNPS_iff, isNNS_iff]

/-- Negation swaps `IsNNS` and `IsNPS`: `IsNNS (-f) ↔ IsNPS f`. -/
@[grind =]
lemma isNNS_neg_iff {ι R : Type*} [Fintype ι] [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] {f : (ι → Bool) → R} : IsNNS (-f) ↔ IsNPS f := by
  simp [isNNS_iff, isNPS_iff]

/-- Every affine pseudo-Boolean polynomial belongs to `IsNNS`. -/
lemma IsAffinePoly.isNNS {ι R : Type*} [Fintype ι] [Zero R] [Preorder R] {f : (ι → Bool) → R}
    (hf : IsAffinePoly f) : IsNNS f := fun α hα ↦ by rw [hf α hα]

/-- Every affine pseudo-Boolean polynomial belongs to `IsNPS`. -/
lemma IsAffinePoly.isNPS {ι R : Type*} [Fintype ι] [Zero R] [Preorder R] {f : (ι → Bool) → R}
    (hf : IsAffinePoly f) : IsNPS f := fun α hα ↦ by rw [hf α hα]

/-- Over a partially ordered coefficient type, `IsAffinePoly f ↔ IsNNS f ∧ IsNPS f`. -/
lemma isAffinePoly_iff_isNNS_and_isNPS {ι R : Type*} [Fintype ι] [Zero R] [PartialOrder R]
    {f : (ι → Bool) → R} : IsAffinePoly f ↔ IsNNS f ∧ IsNPS f :=
  ⟨fun hf ↦ ⟨hf.isNNS, hf.isNPS⟩, fun ⟨hnns, hnps⟩ α hα ↦ le_antisymm (hnns α hα) (hnps α hα)⟩

/-- `PaperLib.Optimization.PseudoBoolean.IsNNS` is closed under addition. -/
lemma IsNNS.add {ι R : Type*} [Fintype ι] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f g : (ι → Bool) → R} (hf : IsNNS f) (hg : IsNNS g) : IsNNS (f + g) :=
  fun α hα ↦ add_nonpos (hf α hα) (hg α hα)

/-- `PaperLib.Optimization.PseudoBoolean.IsNNS` is closed under multiplication by nonnegative
scalars. -/
lemma IsNNS.smul_of_nonneg {ι S R : Type*} [Fintype ι] [Semiring S] [PartialOrder S]
    [AddCommMonoid R] [PartialOrder R] [Module S R] [PosSMulMono S R]
    {c : S} (hc : 0 ≤ c) {f : (ι → Bool) → R} (hf : IsNNS f) : IsNNS (c • f) :=
  fun α hα ↦ smul_nonpos_of_nonneg_of_nonpos hc (hf α hα)

/-- `PaperLib.Optimization.PseudoBoolean.IsNPS` is closed under addition. -/
lemma IsNPS.add {ι R : Type*} [Fintype ι] [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f g : (ι → Bool) → R} (hf : IsNPS f) (hg : IsNPS g) : IsNPS (f + g) :=
  fun α hα ↦ add_nonneg (hf α hα) (hg α hα)

/-- `PaperLib.Optimization.PseudoBoolean.IsNPS` is closed under multiplication by nonnegative
scalars. -/
lemma IsNPS.smul_of_nonneg {ι S R : Type*} [Fintype ι] [Semiring S] [PartialOrder S]
    [AddCommMonoid R] [PartialOrder R] [Module S R] [PosSMulMono S R]
    {c : S} (hc : 0 ≤ c) {f : (ι → Bool) → R} (hf : IsNPS f) : IsNPS (c • f) :=
  fun α hα ↦ smul_nonneg hc (hf α hα)

/-- Non-vacuity and strict separation witness on any nontrivial finite index type $\iota$: there
exists $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ with `IsNNS f` and `¬ IsAffinePoly f`. -/
lemma exists_isNNS_and_not_isAffinePoly {ι : Type*} [Fintype ι] [Nontrivial ι] :
    ∃ f : (ι → Bool) → ℝ, IsNNS f ∧ ¬ IsAffinePoly f := by
  refine ⟨fun α ↦ if monomialDeg α = Fintype.card ι then -1 else 0, fun α _ ↦ ?_, fun haff ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · have hcard : 2 ≤ monomialDeg (fun _ : ι ↦ true) := by
      rw [monomialDeg_const_true]; exact Fintype.one_lt_card
    have h0 := haff (fun _ ↦ true) hcard
    simp at h0

/-- Non-vacuity witness on `Fin 2`: there exists $f$ in `IsNNS` that is not affine. -/
lemma exists_isNNS_and_not_isAffinePoly_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ, IsNNS f ∧ ¬ IsAffinePoly f := exists_isNNS_and_not_isAffinePoly

/-- Negative witness on `Fin 2`: there exists $f$ failing `IsNNS`. -/
lemma exists_not_isNNS_fin_two : ∃ f : (Fin 2 → Bool) → ℝ, ¬ IsNNS f := by
  refine ⟨fun α ↦ if monomialDeg α = 2 then 1 else 0, fun h ↦ ?_⟩
  have hle := h (fun _ ↦ true) (by simp)
  simp at hle
  linarith

/-- Non-vacuity witness on `Fin 2`: there exists $f$ in `IsNPS` that is not affine. -/
lemma exists_isNPS_and_not_isAffinePoly_fin_two :
    ∃ f : (Fin 2 → Bool) → ℝ, IsNPS f ∧ ¬ IsAffinePoly f := by
  obtain ⟨f, hnns, hnaff⟩ := exists_isNNS_and_not_isAffinePoly_fin_two
  exact ⟨-f, isNPS_neg_iff.mpr hnns, fun haff ↦ hnaff (by simpa using haff.neg)⟩

/-- Negative witness on `Fin 2`: there exists $f$ failing `IsNPS`. -/
lemma exists_not_isNPS_fin_two : ∃ f : (Fin 2 → Bool) → ℝ, ¬ IsNPS f := by
  obtain ⟨f, hnot⟩ := exists_not_isNNS_fin_two
  exact ⟨-f, fun h ↦ hnot (isNPS_neg_iff.mp h)⟩

/-- **Binary Non-Negativity (`IsBinaryNonneg`)**: `0 ≤ evalCube f x` for all
$x : \iota \to \mathrm{Bool}$. -/
@[expose] def IsBinaryNonneg {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x : ι → Bool, 0 ≤ evalCube f x

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.IsBinaryNonneg`. -/
lemma isBinaryNonneg_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    IsBinaryNonneg f = ∀ x : ι → Bool, 0 ≤ evalCube f x := rfl

/-- Characterization of `PaperLib.Optimization.PseudoBoolean.IsBinaryNonneg`. -/
@[grind =]
lemma isBinaryNonneg_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} :
    IsBinaryNonneg f ↔ ∀ x : ι → Bool, 0 ≤ evalCube f x := Iff.rfl

/-- **Equivalence of Binary and Continuous Box Non-Negativity**: `IsBinaryNonneg f` holds iff
`0 ≤ evalReal f y` for all $y \in [0, 1]^\iota$. -/
theorem isBinaryNonneg_iff_forall_mem_Icc {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} :
    IsBinaryNonneg f ↔ ∀ y : ι → ℝ, (∀ i, y i ∈ Set.Icc 0 1) → 0 ≤ evalReal f y := by
  refine ⟨fun hf y hy ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_evalCube_le_evalReal_of_mem_Icc f hy
    exact (hf x).trans hx
  · rw [← evalReal_toReal]
    exact h (fun i ↦ (x i).toReal) fun i ↦ ⟨Bool.toReal_nonneg (x i), Bool.toReal_le_one (x i)⟩

/-- Positive witness on `Fin 2` satisfying `IsBinaryNonneg`. -/
lemma exists_isBinaryNonneg_fin_two : ∃ f : (Fin 2 → Bool) → ℝ, IsBinaryNonneg f :=
  ⟨constPoly 1, fun _ ↦ by simp⟩

/-- Negative witness on `Fin 2` failing `IsBinaryNonneg`. -/
lemma exists_not_isBinaryNonneg_fin_two : ∃ f : (Fin 2 → Bool) → ℝ, ¬ IsBinaryNonneg f := by
  refine ⟨constPoly (-1), fun h ↦ ?_⟩
  have h0 := h (fun _ ↦ false)
  simp at h0
  linarith

/-- The pointed convex cone of binary non-negative pseudo-Boolean polynomials on $\iota$. -/
@[expose] noncomputable def binaryNonnegCone (ι : Type*) [Fintype ι] :
    PointedCone ℝ ((ι → Bool) → ℝ) where
  carrier := {f | IsBinaryNonneg f}
  zero_mem' _ := by simp
  add_mem' {f g} hf hg x := by rw [evalCube_add]; exact add_nonneg (hf x) (hg x)
  smul_mem' c {f} hf x := by
    change 0 ≤ evalCube ((c : ℝ) • f) x
    rw [evalCube_smul]
    exact mul_nonneg c.val_nonneg (hf x)

/-- Membership in `binaryNonnegCone` is equivalent to `IsBinaryNonneg`. -/
@[simp, grind =]
lemma mem_binaryNonnegCone_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ℝ} :
    f ∈ binaryNonnegCone ι ↔ IsBinaryNonneg f := Iff.rfl

end DegreeAndSignClasses

/-! ### Polyhedrality of `binaryNonnegCone` and Conic BPO Duality -/

section PolyhedralityAndBPODuality

variable {ι : Type*} [Fintype ι]

/-- **Polyhedrality of the Binary Non-Negativity Cone**: `binaryNonnegCone ι` is a convex
polyhedron in `(ι → Bool) → ℝ` cut out by `-evalCube f x ≤ 0` ($x \in \{0,1\}^\iota$). -/
theorem isConvexPolyhedron_binaryNonnegCone :
    TauCeti.IsConvexPolyhedron (binaryNonnegCone ι : Set ((ι → Bool) → ℝ)) := by
  have hsum : ∀ s : Finset (ι → Bool), Continuous (fun f : (ι → Bool) → ℝ ↦ ∑ α ∈ s, f α) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hfun : (fun f : (ι → Bool) → ℝ ↦ ∑ α ∈ insert a s, f α) =
          (fun p ↦ p a) + fun f ↦ ∑ α ∈ s, f α := by
        ext f
        exact Finset.sum_insert ha
      rw [hfun]
      exact (continuous_apply a).add ih
  have hcont : ∀ x : ι → Bool, Continuous (fun f : (ι → Bool) → ℝ ↦ -evalCube f x) := fun x ↦ by
    classical
    simp only [evalCube_def]
    exact (hsum _).neg
  let g : (ι → Bool) → (((ι → Bool) → ℝ) →ᴬ[ℝ] ℝ) := fun x ↦
    (ContinuousLinearMap.mk (-evalCubeLinearMap x) (hcont x)).toContinuousAffineMap
  have hset : (binaryNonnegCone ι : Set ((ι → Bool) → ℝ)) = {f | ∀ x : ι → Bool, g x f ≤ 0} := by
    ext f
    change IsBinaryNonneg f ↔ ∀ x : ι → Bool, -evalCube f x ≤ 0
    simp [isBinaryNonneg_iff]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- `PaperLib.Optimization.PseudoBoolean.binaryNonnegCone` is closed in `(ι → Bool) → ℝ`. -/
theorem isClosed_binaryNonnegCone : IsClosed (binaryNonnegCone ι : Set ((ι → Bool) → ℝ)) :=
  isConvexPolyhedron_binaryNonnegCone.isClosed

/-- The optimal value $\min_{x \in \{0,1\}^\iota} f(x)$ of binary polynomial optimization (BPO). -/
noncomputable def bpoMinVal (f : (ι → Bool) → ℝ) : ℝ := sInf (Set.range (evalCube f))

/-- Definitional unfolding of `PaperLib.Optimization.PseudoBoolean.bpoMinVal`. -/
lemma bpoMinVal_def (f : (ι → Bool) → ℝ) : bpoMinVal f = sInf (Set.range (evalCube f)) := by
  rfl

/-- **Primal Attainment of BPO**: `bpoMinVal f` is the least element of `Set.range (evalCube f)`. -/
theorem isLeast_bpoMinVal (f : (ι → Bool) → ℝ) : IsLeast (Set.range (evalCube f)) (bpoMinVal f) :=
  (Set.finite_range (evalCube f)).isCompact.isLeast_sInf ⟨evalCube f (fun _ ↦ false), _, rfl⟩

/-- There exists a binary minimizer $x^\star : \iota \to \mathrm{Bool}$ attaining
`evalCube f x^\star = bpoMinVal f`. -/
lemma exists_evalCube_eq_bpoMinVal (f : (ι → Bool) → ℝ) :
    ∃ x : ι → Bool, evalCube f x = bpoMinVal f := (isLeast_bpoMinVal f).1

/-- At every Boolean configuration $x : \iota \to \mathrm{Bool}$, `bpoMinVal f ≤ evalCube f x`. -/
lemma bpoMinVal_le_evalCube (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    bpoMinVal f ≤ evalCube f x := (isLeast_bpoMinVal f).2 ⟨x, rfl⟩

/-- A scalar $c \in \mathbb{R}$ is at most `bpoMinVal f` iff $c \le f(x)$ for all
$x : \iota \to \mathrm{Bool}$. -/
lemma le_bpoMinVal_iff {f : (ι → Bool) → ℝ} {c : ℝ} :
    c ≤ bpoMinVal f ↔ ∀ x : ι → Bool, c ≤ evalCube f x := by
  refine ⟨fun hc x ↦ hc.trans (bpoMinVal_le_evalCube f x), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_evalCube_eq_bpoMinVal f
  exact hx ▸ h x

/-- **Conic Feasibility Characterization of BPO Lower Bounds**: $c \le \mathrm{bpoMinVal}\,f$ iff
$f - \mathrm{constPoly}(c) \in \mathrm{binaryNonnegCone}\,\iota$. -/
lemma le_bpoMinVal_iff_sub_constPoly_mem_binaryNonnegCone {f : (ι → Bool) → ℝ} {c : ℝ} :
    c ≤ bpoMinVal f ↔ f - constPoly c ∈ binaryNonnegCone ι := by
  rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff, le_bpoMinVal_iff]
  exact forall_congr' fun x ↦ by rw [evalCube_sub, evalCube_constPoly, sub_nonneg]

/-- **Zero-Gap Conic Duality for BPO**: `bpoMinVal f` is the greatest scalar $c \in \mathbb{R}$
satisfying $f - \mathrm{constPoly}(c) \in \mathrm{binaryNonnegCone}\,\iota$. -/
theorem isGreatest_bpoDual (f : (ι → Bool) → ℝ) :
    IsGreatest {c : ℝ | f - constPoly c ∈ binaryNonnegCone ι} (bpoMinVal f) :=
  ⟨le_bpoMinVal_iff_sub_constPoly_mem_binaryNonnegCone.mp le_rfl,
    fun _ hc ↦ le_bpoMinVal_iff_sub_constPoly_mem_binaryNonnegCone.mpr hc⟩

end PolyhedralityAndBPODuality

end PaperLib.Optimization.PseudoBoolean
