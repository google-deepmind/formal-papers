module

public import PaperLib.NumberTheory.AutomorphicForm.SatakeTrace
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Cubic Schur Polynomials: Core Combinatorics, Bialternant, and Pieri Rule

Core algebraic and combinatorial infrastructure for three-variable Schur polynomials
$s_{(k + l, k, 0)}(\alpha, \beta, \gamma)$ governing unramified and ramified local Hecke
eigenvalues on $\mathrm{GL}_3$:
* **Cubic Young diagrams and Schur polynomials**: the shape $(k + l, k, 0)$, the polynomial
  `AutomorphicForm.cubicSchurPoly` and evaluation `AutomorphicForm.cubicSchurEval`, homogeneity,
  symmetry, low-degree formulas, and the cubic inverse Euler factor;
* **Jacobi bialternant identity**: `AutomorphicForm.vandermonde3`, `AutomorphicForm.alternant3`,
  and the division-free bialternant identity over any commutative ring;
* **Full-column shift and ramified reduction**: factoring $(\alpha\beta\gamma)^{n_1}$ for
  three-row shapes $(n_3, n_2, n_1)$ and reducing $\gamma = 0$ to
  $(\alpha\beta)^k h_l(\alpha, \beta)$ via `AutomorphicForm.completeSatakePoly`;
* **Pieri multiplication and Hecke powers**: multiplying by $\alpha + \beta + \gamma$, the
  coefficients `AutomorphicForm.cubicHeckePowerCoeff`, their exact support, mod-$3$ congruence,
  total weight bound $\le 3^u$, and $(\alpha + \beta + \gamma)^u$ expansion for
  $\alpha\beta\gamma = 1$.

## Main declarations

- `AutomorphicForm.cubicYoungDiagram`, `AutomorphicForm.cubicSchurPoly`,
  `AutomorphicForm.cubicSchurEval`, `AutomorphicForm.vandermonde3`, `AutomorphicForm.alternant3`
- `AutomorphicForm.cubicSchurPoly_mul_alternant`,
  `AutomorphicForm.cubicSchurEval_mul_vandermonde3`,
  `AutomorphicForm.prod_one_sub_eq_cubicSchurEval`,
  `AutomorphicForm.cubicSchurEval_diff_eq_prod_sub`
- `AutomorphicForm.eval_diagramSchurPoly_ofRowLensFin_three`,
  `AutomorphicForm.cubicSchurEval_zero_right`, `AutomorphicForm.cubicSchurEval_mul_zero_right`
- `AutomorphicForm.cubicSchurPoly_zero_one_mul`, `AutomorphicForm.cubicSchurEval_zero_one_mul`,
  `AutomorphicForm.cubicHeckePowerCoeff`, `AutomorphicForm.cubicHeckePowerCoeff_ne_zero_iff`,
  `AutomorphicForm.cubicHeckePowerCoeff_ne_zero_iff_exists`,
  `AutomorphicForm.sum_cubicHeckePowerCoeff_le`, `AutomorphicForm.pow_add_eq_sum_cubicSchurEval`

## References

* Qingfeng Sun, Hui Wang, *A $\mathrm{GL}_3$ level analog of Selberg's result for $S(t)$*,
  arXiv:2610.23201 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AutomorphicForm

/-! ### 1. Cubic Young Diagrams, Schur Polynomials, and Bialternant Formula -/

section CubicDiagram

/-- Antitonicity of a weakly decreasing three-element row-length vector `![n₃, n₂, n₁]`. -/
lemma antitone_three_of_le {n₁ n₂ n₃ : ℕ} (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    Antitone (![n₃, n₂, n₁] : Fin 3 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all; omega

/-- The three-row Young diagram with row lengths `(k + l, k, 0)`, indexing the irreducible
polynomial $\mathrm{GL}_3$-representations of highest weight $(k + l, k, 0)$. -/
def cubicYoungDiagram (k l : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![k + l, k, 0]
    (antitone_three_of_le (Nat.zero_le k) (Nat.le_add_right k l))

/-- Unfolding formula for `AutomorphicForm.cubicYoungDiagram`. -/
lemma cubicYoungDiagram_def (k l : ℕ) :
    cubicYoungDiagram k l =
      YoungDiagram.ofRowLensFin ![k + l, k, 0]
        (antitone_three_of_le (Nat.zero_le k) (Nat.le_add_right k l)) := rfl

/-- The zeroth row of `AutomorphicForm.cubicYoungDiagram k l` has length $k + l$. -/
@[simp, grind =]
theorem cubicYoungDiagram_rowLen_zero (k l : ℕ) : (cubicYoungDiagram k l).rowLen 0 = k + l :=
  YoungDiagram.rowLen_ofRowLensFin ![k + l, k, 0]
    (antitone_three_of_le (Nat.zero_le k) (Nat.le_add_right k l)) 0

/-- The first row of `AutomorphicForm.cubicYoungDiagram k l` has length $k$. -/
@[simp, grind =]
theorem cubicYoungDiagram_rowLen_one (k l : ℕ) : (cubicYoungDiagram k l).rowLen 1 = k :=
  YoungDiagram.rowLen_ofRowLensFin ![k + l, k, 0]
    (antitone_three_of_le (Nat.zero_le k) (Nat.le_add_right k l)) 1

/-- The second row of `AutomorphicForm.cubicYoungDiagram k l` is empty. -/
@[simp, grind =]
theorem cubicYoungDiagram_rowLen_two (k l : ℕ) : (cubicYoungDiagram k l).rowLen 2 = 0 :=
  YoungDiagram.rowLen_ofRowLensFin ![k + l, k, 0]
    (antitone_three_of_le (Nat.zero_le k) (Nat.le_add_right k l)) 2

/-- Every row of `AutomorphicForm.cubicYoungDiagram k l` at index $i \ge 2$ is empty. -/
theorem cubicYoungDiagram_rowLen_of_ge_two (k l : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (cubicYoungDiagram k l).rowLen i = 0 := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · exact cubicYoungDiagram_rowLen_two k l
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hgt

/-- `AutomorphicForm.cubicYoungDiagram k l` has at most $3$ rows. -/
theorem colLen_zero_cubicYoungDiagram_le (k l : ℕ) : (cubicYoungDiagram k l).colLen 0 ≤ 3 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- The cell count of `AutomorphicForm.cubicYoungDiagram k l` is $2k + l$. -/
@[simp, grind =]
theorem card_cubicYoungDiagram (k l : ℕ) : (cubicYoungDiagram k l).card = 2 * k + l := by
  rw [cubicYoungDiagram, YoungDiagram.card_ofRowLensFin, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  omega

/-- At $(k, l) = (0, 0)$, `AutomorphicForm.cubicYoungDiagram 0 0` is the empty Young diagram. -/
@[simp, grind =]
theorem cubicYoungDiagram_zero_zero : cubicYoungDiagram 0 0 = ⊥ := by
  refine YoungDiagram.ext (Finset.card_eq_zero.mp ?_)
  change (cubicYoungDiagram 0 0).card = 0; simp

end CubicDiagram

section CubicSchurSemiring

/-- The three-variable cubic Schur polynomial $s_{(k+l, k, 0)} \in R[X_0, X_1, X_2]$ over a
commutative semiring $R$. -/
noncomputable def cubicSchurPoly (R : Type*) [CommSemiring R] (k l : ℕ) :
    MvPolynomial (Fin 3) R :=
  TauCeti.diagramSchurPoly 3 R (cubicYoungDiagram k l)

/-- Unfolding formula for `AutomorphicForm.cubicSchurPoly`. -/
lemma cubicSchurPoly_def (R : Type*) [CommSemiring R] (k l : ℕ) :
    cubicSchurPoly R k l = TauCeti.diagramSchurPoly 3 R (cubicYoungDiagram k l) := rfl

/-- Evaluation of the cubic Schur polynomial $s_{(k+l, k, 0)}(\alpha, \beta, \gamma)$ at three
elements $\alpha, \beta, \gamma$ of a commutative semiring $R$. -/
noncomputable def cubicSchurEval {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R) : R :=
  MvPolynomial.eval ![α, β, γ] (cubicSchurPoly R k l)

/-- Unfolding formula for `AutomorphicForm.cubicSchurEval`. -/
lemma cubicSchurEval_def {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R) :
    cubicSchurEval k l α β γ = MvPolynomial.eval ![α, β, γ] (cubicSchurPoly R k l) := rfl

/-- Compatibility of `AutomorphicForm.cubicSchurPoly` with semiring homomorphisms. -/
theorem map_cubicSchurPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (k l : ℕ) :
    MvPolynomial.map f (cubicSchurPoly R k l) = cubicSchurPoly S k l :=
  TauCeti.map_diagramSchurPoly f

/-- Compatibility of `AutomorphicForm.cubicSchurEval` with semiring homomorphisms. -/
theorem map_cubicSchurEval {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (k l : ℕ) (α β γ : R) :
    f (cubicSchurEval k l α β γ) = cubicSchurEval k l (f α) (f β) (f γ) := by
  rw [cubicSchurEval_def, cubicSchurEval_def, ← map_cubicSchurPoly f, MvPolynomial.eval_map,
    MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, RingHom.comp_id]
  congr 1; ext i; fin_cases i <;> rfl

/-- The cubic Schur polynomial $s_{(k+l, k, 0)}$ is homogeneous of degree $2k + l$. -/
theorem isHomogeneous_cubicSchurPoly (R : Type*) [CommSemiring R] (k l : ℕ) :
    (cubicSchurPoly R k l).IsHomogeneous (2 * k + l) := by
  simpa only [cubicSchurPoly_def, card_cubicYoungDiagram] using
    TauCeti.isHomogeneous_diagramSchurPoly (N := 3) (R := R) (μ := cubicYoungDiagram k l)

/-- The cubic Schur polynomial $s_{(k+l, k, 0)}$ is symmetric in its three variables. -/
theorem isSymmetric_cubicSchurPoly (R : Type*) [CommSemiring R] (k l : ℕ) :
    (cubicSchurPoly R k l).IsSymmetric :=
  TauCeti.isSymmetric_diagramSchurPoly 3 R (cubicYoungDiagram k l)

/-- Symmetry of `AutomorphicForm.cubicSchurEval` under arbitrary permutations of its three
arguments. -/
theorem cubicSchurEval_perm {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R)
    (σ : Equiv.Perm (Fin 3)) :
    MvPolynomial.eval (![α, β, γ] ∘ σ) (cubicSchurPoly R k l) = cubicSchurEval k l α β γ := by
  rw [← MvPolynomial.eval_rename, isSymmetric_cubicSchurPoly R k l σ, cubicSchurEval_def]

/-- Evaluation at $(0, 0)$ yields $s_{(0, 0, 0)}(\alpha, \beta, \gamma) = 1$. -/
@[simp, grind =]
theorem cubicSchurEval_zero_zero {R : Type*} [CommSemiring R] (α β γ : R) :
    cubicSchurEval 0 0 α β γ = 1 := by
  simp [cubicSchurEval_def, cubicSchurPoly_def]

/-- The cubic Schur polynomial at $(0, 0)$ is $1$. -/
@[simp, grind =]
theorem cubicSchurPoly_zero_zero (R : Type*) [CommSemiring R] : cubicSchurPoly R 0 0 = 1 := by
  simp [cubicSchurPoly_def]

end CubicSchurSemiring

section Bialternant

/-- The three-variable Vandermonde product $(\alpha - \beta)(\alpha - \gamma)(\beta - \gamma)$ in
a commutative ring $R$. -/
def vandermonde3 {R : Type*} [CommRing R] (α β γ : R) : R := (α - β) * (α - γ) * (β - γ)

/-- Unfolding formula for `AutomorphicForm.vandermonde3`. -/
lemma vandermonde3_def {R : Type*} [CommRing R] (α β γ : R) :
    vandermonde3 α β γ = (α - β) * (α - γ) * (β - γ) := rfl

/-- The $3 \times 3$ alternant determinant
$\det\bigl((\alpha, \beta, \gamma)_j^{(p, q, r)_i}\bigr)_{0 \le i, j < 3}$ in a commutative ring
$R$. -/
def alternant3 {R : Type*} [CommRing R] (p q r : ℕ) (α β γ : R) : R :=
  (Matrix.of fun i j : Fin 3 ↦ ![α, β, γ] j ^ ![p, q, r] i).det

/-- Unfolding formula for `AutomorphicForm.alternant3`. -/
lemma alternant3_def {R : Type*} [CommRing R] (p q r : ℕ) (α β γ : R) :
    alternant3 p q r α β γ = (Matrix.of fun i j : Fin 3 ↦ ![α, β, γ] j ^ ![p, q, r] i).det := rfl

/-- Explicit cofactor expansion of the $3 \times 3$ alternant `AutomorphicForm.alternant3`. -/
theorem alternant3_expand {R : Type*} [CommRing R] (p q r : ℕ) (α β γ : R) :
    alternant3 p q r α β γ =
      α ^ p * (β ^ q * γ ^ r - γ ^ q * β ^ r) -
        β ^ p * (α ^ q * γ ^ r - γ ^ q * α ^ r) +
        γ ^ p * (α ^ q * β ^ r - β ^ q * α ^ r) := by
  rw [alternant3_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The staircase alternant $(2, 1, 0)$ equals the Vandermonde product
`AutomorphicForm.vandermonde3`. -/
theorem alternant3_two_one_zero {R : Type*} [CommRing R] (α β γ : R) :
    alternant3 2 1 0 α β γ = vandermonde3 α β γ := by
  rw [alternant3_expand, vandermonde3_def]; ring

private lemma alternant_eq_alternant3_X {R : Type*} [CommRing R] (p q r : ℕ) :
    TauCeti.alternant (Fin 3) R ![p, q, r] =
      alternant3 p q r (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) := by
  rw [TauCeti.alternant_def, alternant3_def, ← Matrix.det_transpose]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma eval_alternant_eq_alternant3 {R : Type*} [CommRing R] (p q r : ℕ) (α β γ : R) :
    MvPolynomial.eval ![α, β, γ] (TauCeti.alternant (Fin 3) R ![p, q, r]) =
      alternant3 p q r α β γ := by
  rw [TauCeti.alternant_def, RingHom.map_det, alternant3_def, ← Matrix.det_transpose]
  congr 1; ext i j; simp

/-- Polynomial Jacobi bialternant identity for `AutomorphicForm.cubicSchurPoly` over any
commutative ring $R$: $s_{(k+l, k, 0)} \cdot a_{(2, 1, 0)} = a_{(k+l+2, k+1, 0)}$. -/
theorem cubicSchurPoly_mul_alternant (R : Type*) [CommRing R] (k l : ℕ) :
    cubicSchurPoly R k l * TauCeti.alternant (Fin 3) R ![2, 1, 0] =
      TauCeti.alternant (Fin 3) R ![k + l + 2, k + 1, 0] := by
  have h := TauCeti.diagramSchurPoly_mul_alternant (R := R) 3 (cubicYoungDiagram k l)
    (colLen_zero_cubicYoungDiagram_le k l)
  have h1 : (fun j : Fin 3 ↦ 3 - 1 - (j : ℕ)) = ![2, 1, 0] := by ext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 3 ↦ (cubicYoungDiagram k l).betaNumber 3 j) = ![k + l + 2, k + 1, 0] := by
    ext j; fin_cases j <;> simp [YoungDiagram.betaNumber_def]
  rw [h1, h2] at h; exact h

/-- Division-free Jacobi bialternant identity for `AutomorphicForm.cubicSchurEval` over any
commutative ring $R$:
$s_{(k+l, k, 0)}(\alpha, \beta, \gamma)\,(\alpha - \beta)(\alpha - \gamma)(\beta - \gamma) =
\mathrm{alt}_3(k + l + 2, k + 1, 0; \alpha, \beta, \gamma)$. -/
theorem cubicSchurEval_mul_vandermonde3 {R : Type*} [CommRing R] (k l : ℕ) (α β γ : R) :
    cubicSchurEval k l α β γ * vandermonde3 α β γ = alternant3 (k + l + 2) (k + 1) 0 α β γ := by
  have h := congrArg (MvPolynomial.eval ![α, β, γ]) (cubicSchurPoly_mul_alternant R k l)
  rw [map_mul, ← cubicSchurEval_def, eval_alternant_eq_alternant3, eval_alternant_eq_alternant3,
    alternant3_two_one_zero] at h
  exact h

private lemma vandermonde3_X_ne_zero :
    vandermonde3 (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1)
      (MvPolynomial.X 2) ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![(2 : ℤ), 1, 0]) h
  simp [vandermonde3_def] at h0

private lemma cubicSchurPoly_eq_of_mul_vandermonde3 {R : Type*} [CommSemiring R]
    (k l : ℕ) (p : MvPolynomial (Fin 3) ℕ)
    (hp : MvPolynomial.map (Nat.castRingHom ℤ) p *
        vandermonde3 (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) =
      alternant3 (k + l + 2) (k + 1) 0 (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ)
        (MvPolynomial.X 1) (MvPolynomial.X 2)) :
    cubicSchurPoly R k l = MvPolynomial.map (Nat.castRingHom R) p := by
  have hℤ : cubicSchurPoly ℤ k l = MvPolynomial.map (Nat.castRingHom ℤ) p := by
    refine mul_right_cancel₀ vandermonde3_X_ne_zero ?_
    have hbi := cubicSchurPoly_mul_alternant ℤ k l
    rw [alternant_eq_alternant3_X, alternant_eq_alternant3_X, alternant3_two_one_zero] at hbi
    exact hbi.trans hp.symm
  have hℕ : cubicSchurPoly ℕ k l = p :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
      (by rw [map_cubicSchurPoly, hℤ])
  rw [← map_cubicSchurPoly (Nat.castRingHom R), hℕ]

end Bialternant

section LowDegree

/-- Explicit polynomial form $s_{(1, 0, 0)} = X_0 + X_1 + X_2$. -/
theorem cubicSchurPoly_zero_one (R : Type*) [CommSemiring R] :
    cubicSchurPoly R 0 1 = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
  have h := cubicSchurPoly_eq_of_mul_vandermonde3 (R := R) 0 1
    (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) (by
      simp only [map_add, MvPolynomial.map_X, vandermonde3_def, alternant3_expand]; ring)
  simpa only [map_add, MvPolynomial.map_X] using h

/-- Explicit polynomial form $s_{(1, 1, 0)} = X_0 X_1 + X_0 X_2 + X_1 X_2$. -/
theorem cubicSchurPoly_one_zero (R : Type*) [CommSemiring R] :
    cubicSchurPoly R 1 0 =
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 := by
  have h := cubicSchurPoly_eq_of_mul_vandermonde3 (R := R) 1 0
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2) (by
      simp only [map_add, map_mul, MvPolynomial.map_X, vandermonde3_def, alternant3_expand]; ring)
  simpa only [map_add, map_mul, MvPolynomial.map_X] using h

variable {R : Type*} [CommSemiring R]

/-- Explicit evaluation $s_{(1, 0, 0)}(\alpha, \beta, \gamma) = \alpha + \beta + \gamma$. -/
@[simp, grind =]
theorem cubicSchurEval_zero_one (α β γ : R) : cubicSchurEval 0 1 α β γ = α + β + γ := by
  simp [cubicSchurEval_def, cubicSchurPoly_zero_one]

/-- Explicit evaluation
$s_{(1, 1, 0)}(\alpha, \beta, \gamma) = \alpha\beta + \alpha\gamma + \beta\gamma$. -/
@[simp, grind =]
theorem cubicSchurEval_one_zero (α β γ : R) :
    cubicSchurEval 1 0 α β γ = α * β + α * γ + β * γ := by
  simp [cubicSchurEval_def, cubicSchurPoly_one_zero]

/-- Explicit evaluation
$s_{(2, 0, 0)}(\alpha, \beta, \gamma) = \alpha^2 + \beta^2 + \gamma^2 + \alpha\beta + \alpha\gamma
+ \beta\gamma$. -/
theorem cubicSchurEval_zero_two (α β γ : R) :
    cubicSchurEval 0 2 α β γ = α ^ 2 + β ^ 2 + γ ^ 2 + α * β + α * γ + β * γ := by
  have h := cubicSchurPoly_eq_of_mul_vandermonde3 (R := R) 0 2
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.X 1 * MvPolynomial.X 2) (by
      simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, vandermonde3_def,
        alternant3_expand]; ring)
  rw [cubicSchurEval_def, h]; simp

/-- Explicit evaluation
$s_{(2, 2, 0)}(\alpha, \beta, \gamma) = \alpha^2\beta^2 + \alpha^2\gamma^2 + \beta^2\gamma^2 +
\alpha^2\beta\gamma + \alpha\beta^2\gamma + \alpha\beta\gamma^2$. -/
theorem cubicSchurEval_two_zero (α β γ : R) :
    cubicSchurEval 2 0 α β γ =
      α ^ 2 * β ^ 2 + α ^ 2 * γ ^ 2 + β ^ 2 * γ ^ 2 +
        α ^ 2 * β * γ + α * β ^ 2 * γ + α * β * γ ^ 2 := by
  have h := cubicSchurPoly_eq_of_mul_vandermonde3 (R := R) 2 0
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) (by
      simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, vandermonde3_def,
        alternant3_expand]; ring)
  rw [cubicSchurEval_def, h]; simp

/-- Explicit evaluation of the adjoint character $s_{(2, 1, 0)}(\alpha, \beta, \gamma)$. -/
theorem cubicSchurEval_one_one (α β γ : R) :
    cubicSchurEval 1 1 α β γ =
      α ^ 2 * β + α ^ 2 * γ + α * β ^ 2 + β ^ 2 * γ + α * γ ^ 2 + β * γ ^ 2 +
        2 * α * β * γ := by
  have h := cubicSchurPoly_eq_of_mul_vandermonde3 (R := R) 1 1
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) (by
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X, vandermonde3_def,
        alternant3_expand]; ring)
  rw [cubicSchurEval_def, h]; simp

end LowDegree

section CubicEulerFactor

variable {R : Type*} [CommRing R]

/-- Expansion of the unramified $\mathrm{GL}_3$ inverse Euler factor in terms of $s_{(1, 0, 0)}$
and $s_{(1, 1, 0)}$. -/
theorem prod_one_sub_eq_cubicSchurEval (α β γ X : R) :
    (1 - α * X) * (1 - β * X) * (1 - γ * X) =
      1 - cubicSchurEval 0 1 α β γ * X + cubicSchurEval 1 0 α β γ * X ^ 2 -
        α * β * γ * X ^ 3 := by
  rw [cubicSchurEval_zero_one, cubicSchurEval_one_zero]; ring

/-- On the unimodular locus $\alpha\beta\gamma = 1$,
$s_{(1, 1, 0)}(\alpha, \beta, \gamma) - s_{(1, 0, 0)}(\alpha, \beta, \gamma) =
(1 - \alpha)(1 - \beta)(1 - \gamma)$. -/
theorem cubicSchurEval_diff_eq_prod_sub {α β γ : R} (h : α * β * γ = 1) :
    cubicSchurEval 1 0 α β γ - cubicSchurEval 0 1 α β γ = (1 - α) * (1 - β) * (1 - γ) := by
  have h1 := prod_one_sub_eq_cubicSchurEval α β γ 1
  simp only [mul_one, one_pow, h] at h1
  linear_combination -h1

end CubicEulerFactor

/-! ### 2. Full-Column Shift and Ramified $\gamma = 0$ Reduction -/

section ShiftAndRamified

variable {R : Type*} [CommSemiring R]

/-- Prepending $n_1$ full columns to a three-row Young diagram $(n_3, n_2, n_1)$ multiplies the
three-variable Schur polynomial by $(\alpha\beta\gamma)^{n_1}$. -/
theorem eval_diagramSchurPoly_ofRowLensFin_three {n₁ n₂ n₃ : ℕ}
    (hf : Antitone (![n₃, n₂, n₁] : Fin 3 → ℕ)) (α β γ : R) :
    MvPolynomial.eval ![α, β, γ]
        (TauCeti.diagramSchurPoly 3 R (YoungDiagram.ofRowLensFin ![n₃, n₂, n₁] hf)) =
      (α * β * γ) ^ n₁ * cubicSchurEval (n₂ - n₁) (n₃ - n₂) α β γ := by
  have h₁₂ : n₁ ≤ n₂ := hf (by decide : (1 : Fin 3) ≤ 2)
  have h₂₃ : n₂ ≤ n₃ := hf (by decide : (0 : Fin 3) ≤ 1)
  have hrow : ∀ j < 3, (YoungDiagram.ofRowLensFin ![n₃, n₂, n₁] hf).rowLen j =
      (cubicYoungDiagram (n₂ - n₁) (n₃ - n₂)).rowLen j + n₁ := by
    intro j hj
    have hfin := YoungDiagram.rowLen_ofRowLensFin ![n₃, n₂, n₁] hf ⟨j, hj⟩
    interval_cases j
    · simpa only [cubicYoungDiagram_rowLen_zero, Matrix.cons_val_zero] using
        hfin.trans (by omega : n₃ = n₂ - n₁ + (n₃ - n₂) + n₁)
    · simpa only [cubicYoungDiagram_rowLen_one, Matrix.cons_val_one, Matrix.head_cons] using
        hfin.trans (by omega : n₂ = n₂ - n₁ + n₁)
    · simpa only [cubicYoungDiagram_rowLen_two, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] using hfin.trans (by omega : n₁ = 0 + n₁)
  have hpoly := TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
    (colLen_zero_cubicYoungDiagram_le (n₂ - n₁) (n₃ - n₂))
    (YoungDiagram.colLen_zero_ofRowLensFin_le ![n₃, n₂, n₁] hf) hrow
  rw [hpoly, map_mul, map_pow, map_prod, Fin.prod_univ_three]
  simp [cubicSchurEval_def, cubicSchurPoly_def]

private lemma map_completeSatakePoly {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (m : ℕ) (α β : A) :
    f (completeSatakePoly m α β) = completeSatakePoly m (f α) (f β) := by
  simp only [completeSatakePoly_def, map_sum, map_mul, map_pow]

/-- Ramified specialization $\gamma = 0$: over any commutative semiring $R$,
$s_{(k+l, k, 0)}(\alpha, \beta, 0) = (\alpha\beta)^k h_l(\alpha, \beta)$. -/
theorem cubicSchurEval_zero_right (k l : ℕ) (α β : R) :
    cubicSchurEval k l α β 0 = (α * β) ^ k * completeSatakePoly l α β := by
  have hne : vandermonde3 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) 0 ≠ 0 := by
    intro h; have h0 := congrArg (MvPolynomial.eval ![(2 : ℤ), 1]) h; simp [vandermonde3_def] at h0
  have hℤ : cubicSchurEval k l (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) 0 =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k *
        completeSatakePoly l (MvPolynomial.X 0) (MvPolynomial.X 1) := by
    refine mul_right_cancel₀ hne ?_
    rw [cubicSchurEval_mul_vandermonde3, alternant3_expand, vandermonde3_def]
    simp only [sub_zero, zero_pow (Nat.succ_ne_zero _), pow_zero, mul_one, zero_mul, add_zero]
    have hdiff := sub_mul_completeSatakePoly l
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
    have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ (k + l + 2) *
          MvPolynomial.X 1 ^ (k + 1) -
        MvPolynomial.X 1 ^ (k + l + 2) * MvPolynomial.X 0 ^ (k + 1) =
        (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k * (MvPolynomial.X 0 * MvPolynomial.X 1) *
          (MvPolynomial.X 0 ^ (l + 1) - MvPolynomial.X 1 ^ (l + 1)) := by
      have hx : k + l + 2 = k + 1 + (l + 1) := by omega
      rw [hx, pow_add, pow_add, mul_pow]; ring
    rw [h1, ← hdiff]; ring
  have hℕ : cubicSchurEval k l (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) (MvPolynomial.X 1) 0 =
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ k *
        completeSatakePoly l (MvPolynomial.X 0) (MvPolynomial.X 1) := by
    refine MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    simpa only [map_cubicSchurEval, map_mul, map_pow, map_completeSatakePoly, MvPolynomial.map_X,
      map_zero] using hℤ
  have hev := congrArg (MvPolynomial.eval₂Hom (Nat.castRingHom R) ![α, β]) hℕ
  simpa only [map_cubicSchurEval, map_mul, map_pow, map_completeSatakePoly,
    MvPolynomial.eval₂Hom_X', map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using hev

/-- At $l = 0$ and $\gamma = 0$, $s_{(k, k, 0)}(\alpha, \beta, 0) = (\alpha\beta)^k$. -/
@[simp, grind =]
theorem cubicSchurEval_zero_right_zero (k : ℕ) (α β : R) :
    cubicSchurEval k 0 α β 0 = (α * β) ^ k := by
  rw [cubicSchurEval_zero_right, completeSatakePoly_zero, mul_one]

/-- At $k = 0$ and $\gamma = 0$, $s_{(l, 0, 0)}(\alpha, \beta, 0) = h_l(\alpha, \beta)$. -/
theorem cubicSchurEval_zero_left_zero_right (l : ℕ) (α β : R) :
    cubicSchurEval 0 l α β 0 = completeSatakePoly l α β := by
  rw [cubicSchurEval_zero_right, pow_zero, one_mul]

/-- Multiplicative splitting on the ramified locus $\gamma = 0$:
$s_{(k+l, k, 0)}(\alpha, \beta, 0) =
s_{(k, k, 0)}(\alpha, \beta, 0)\,s_{(l, 0, 0)}(\alpha, \beta, 0)$. -/
theorem cubicSchurEval_mul_zero_right (k l : ℕ) (α β : R) :
    cubicSchurEval k l α β 0 = cubicSchurEval k 0 α β 0 * cubicSchurEval 0 l α β 0 := by
  rw [cubicSchurEval_zero_right, cubicSchurEval_zero_right_zero,
    cubicSchurEval_zero_left_zero_right]

end ShiftAndRamified

/-! ### 3. Pieri Rule and $\mathrm{GL}_3$ Hecke Power Expansion -/

section PieriAndHeckePower

private lemma psum_one_eq_cubicSchurPoly_zero_one :
    MvPolynomial.psum (Fin 3) ℤ 1 = cubicSchurPoly ℤ 0 1 := by
  rw [cubicSchurPoly_zero_one, MvPolynomial.psum, Fin.sum_univ_three]; simp [add_assoc]

/-- Pieri multiplication rule for cubic Schur polynomials over any commutative semiring $R$:
multiplying $s_{(k+l, k, 0)}$ by $s_{(1, 0, 0)} = X_0 + X_1 + X_2$. -/
theorem cubicSchurPoly_zero_one_mul (R : Type*) [CommSemiring R] (k l : ℕ) :
    cubicSchurPoly R 0 1 * cubicSchurPoly R k l =
      cubicSchurPoly R k (l + 1) +
        (if 0 < l then cubicSchurPoly R (k + 1) (l - 1) else 0) +
        (if 0 < k then (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
          cubicSchurPoly R (k - 1) l else 0) := by
  have hℤ : cubicSchurPoly ℤ 0 1 * cubicSchurPoly ℤ k l =
      cubicSchurPoly ℤ k (l + 1) +
        (if 0 < l then cubicSchurPoly ℤ (k + 1) (l - 1) else 0) +
        (if 0 < k then (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
          cubicSchurPoly ℤ (k - 1) l else 0) := by
    have hne : TauCeti.alternant (Fin 3) ℤ ![2, 1, 0] ≠ 0 :=
      TauCeti.alternant_ne_zero_of_injective fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
    refine mul_right_cancel₀ hne ?_
    rw [mul_assoc, cubicSchurPoly_mul_alternant, ← psum_one_eq_cubicSchurPoly_zero_one,
      TauCeti.psum_mul_alternant, Fin.sum_univ_three, add_mul, add_mul]
    congr 1
    · congr 1
      · rw [cubicSchurPoly_mul_alternant]; congr 1
        ext i; fin_cases i <;> simp [Function.update]; omega
      · split_ifs with hl
        · rw [cubicSchurPoly_mul_alternant]; congr 1
          ext i; fin_cases i <;> simp [Function.update]; omega
        · rw [zero_mul]
          refine TauCeti.alternant_eq_zero_of_not_injective fun hinj ↦ absurd
            (hinj (by simp [Function.update]; omega) : (0 : Fin 3) = 1) (by decide)
    · split_ifs with hk
      · have hprod : (∏ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℤ)) ^ 1 =
            MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
          rw [pow_one, Fin.prod_univ_three]
        rw [mul_assoc, cubicSchurPoly_mul_alternant, ← hprod, ← TauCeti.alternant_add_const]
        congr 1; ext i; fin_cases i <;> simp [Function.update] <;> omega
      · rw [zero_mul]
        refine TauCeti.alternant_eq_zero_of_not_injective fun hinj ↦ absurd
          (hinj (by simp [Function.update]; omega) : (1 : Fin 3) = 2) (by decide)
  have hℕ : cubicSchurPoly ℕ 0 1 * cubicSchurPoly ℕ k l =
      cubicSchurPoly ℕ k (l + 1) +
        (if 0 < l then cubicSchurPoly ℕ (k + 1) (l - 1) else 0) +
        (if 0 < k then (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
          cubicSchurPoly ℕ (k - 1) l else 0) :=
    MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective <| by
      simpa only [map_mul, map_add, map_cubicSchurPoly,
        apply_ite (MvPolynomial.map (Nat.castRingHom ℤ)), map_zero, MvPolynomial.map_X] using hℤ
  simpa only [map_mul, map_add, map_cubicSchurPoly,
    apply_ite (MvPolynomial.map (Nat.castRingHom R)), map_zero, MvPolynomial.map_X] using
      congrArg (MvPolynomial.map (Nat.castRingHom R)) hℕ

/-- Evaluated Pieri multiplication rule for `AutomorphicForm.cubicSchurEval` over any commutative
semiring $R$. -/
theorem cubicSchurEval_zero_one_mul {R : Type*} [CommSemiring R] (k l : ℕ) (α β γ : R) :
    (α + β + γ) * cubicSchurEval k l α β γ =
      cubicSchurEval k (l + 1) α β γ +
        (if 0 < l then cubicSchurEval (k + 1) (l - 1) α β γ else 0) +
        (if 0 < k then (α * β * γ) * cubicSchurEval (k - 1) l α β γ else 0) := by
  simpa only [map_mul, map_add, ← cubicSchurEval_def, cubicSchurEval_zero_one,
    apply_ite (MvPolynomial.eval ![α, β, γ]), map_zero, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] using congrArg (MvPolynomial.eval ![α, β, γ])
      (cubicSchurPoly_zero_one_mul R k l)

/-- Recursive multiplicity $c_{k, l}(u) \in \mathbb{N}$ of $s_{(k+l, k, 0)}(\alpha, \beta, \gamma)$
in the expansion of $(\alpha + \beta + \gamma)^u$ on $\alpha\beta\gamma = 1$. -/
def cubicHeckePowerCoeff : ℕ → ℕ → ℕ → ℕ
  | 0, k, l => if k = 0 ∧ l = 0 then 1 else 0
  | u + 1, k, l =>
    (if 0 < l then cubicHeckePowerCoeff u k (l - 1) else 0) +
      (if 0 < k then cubicHeckePowerCoeff u (k - 1) (l + 1) else 0) +
      cubicHeckePowerCoeff u (k + 1) l

/-- Base case of `AutomorphicForm.cubicHeckePowerCoeff` at $u = 0$. -/
lemma cubicHeckePowerCoeff_zero (k l : ℕ) :
    cubicHeckePowerCoeff 0 k l = if k = 0 ∧ l = 0 then 1 else 0 := rfl

/-- Normalization $c_{0, 0}(0) = 1$. -/
@[simp, grind =]
lemma cubicHeckePowerCoeff_zero_zero_zero : cubicHeckePowerCoeff 0 0 0 = 1 := rfl

/-- Step recurrence for `AutomorphicForm.cubicHeckePowerCoeff` at $u + 1$. -/
lemma cubicHeckePowerCoeff_succ (u k l : ℕ) :
    cubicHeckePowerCoeff (u + 1) k l =
      (if 0 < l then cubicHeckePowerCoeff u k (l - 1) else 0) +
        (if 0 < k then cubicHeckePowerCoeff u (k - 1) (l + 1) else 0) +
        cubicHeckePowerCoeff u (k + 1) l := rfl

/-- Degree vanishing: $c_{k, l}(u) = 0$ whenever $2k + l > u$. -/
theorem cubicHeckePowerCoeff_eq_zero_of_lt {u k l : ℕ} (h : u < 2 * k + l) :
    cubicHeckePowerCoeff u k l = 0 := by
  induction u generalizing k l with
  | zero => rw [cubicHeckePowerCoeff_zero]; exact ite_eq_right (by omega)
  | succ u ih =>
    rw [cubicHeckePowerCoeff_succ]
    have h1 : (if 0 < l then cubicHeckePowerCoeff u k (l - 1) else 0) = 0 := by
      split_ifs with hl
      · exact ih (by omega)
      · rfl
    have h2 : (if 0 < k then cubicHeckePowerCoeff u (k - 1) (l + 1) else 0) = 0 := by
      split_ifs with hk
      · exact ih (by omega)
      · rfl
    rw [h1, h2, ih (by omega)]

/-- Consequently, $c_{k, l}(u) = 0$ whenever $k + l > u$. -/
theorem cubicHeckePowerCoeff_eq_zero_of_add_gt {u k l : ℕ} (h : u < k + l) :
    cubicHeckePowerCoeff u k l = 0 :=
  cubicHeckePowerCoeff_eq_zero_of_lt (by omega)

/-- Mod-$3$ congruence on the support of `AutomorphicForm.cubicHeckePowerCoeff`:
$c_{k, l}(u) \neq 0 \implies 2k + l \equiv u \pmod 3$. -/
theorem cubicHeckePowerCoeff_mod_three {u k l : ℕ} (h : cubicHeckePowerCoeff u k l ≠ 0) :
    (2 * k + l) % 3 = u % 3 := by
  induction u generalizing k l with
  | zero =>
    rw [cubicHeckePowerCoeff_zero] at h
    split_ifs at h with hkl
    · rcases hkl with ⟨rfl, rfl⟩; rfl
    · exact absurd rfl h
  | succ u ih =>
    rw [cubicHeckePowerCoeff_succ] at h
    by_cases h1 : (if 0 < l then cubicHeckePowerCoeff u k (l - 1) else 0) ≠ 0
    · split_ifs at h1 with hl
      · have := ih h1; omega
      · exact absurd rfl h1
    · by_cases h2 : (if 0 < k then cubicHeckePowerCoeff u (k - 1) (l + 1) else 0) ≠ 0
      · split_ifs at h2 with hk
        · have := ih h2; omega
        · exact absurd rfl h2
      · push Not at h1 h2; rw [h1, h2, zero_add, zero_add] at h; have := ih h; omega

/-- Exact support characterization of `AutomorphicForm.cubicHeckePowerCoeff`:
$c_{k, l}(u) \neq 0 \iff 2k + l \le u \land (2k + l) \equiv u \pmod 3$. -/
theorem cubicHeckePowerCoeff_ne_zero_iff (u k l : ℕ) :
    cubicHeckePowerCoeff u k l ≠ 0 ↔ 2 * k + l ≤ u ∧ (2 * k + l) % 3 = u % 3 := by
  refine ⟨fun h ↦ ⟨not_lt.mp fun hlt ↦ h (cubicHeckePowerCoeff_eq_zero_of_lt hlt),
    cubicHeckePowerCoeff_mod_three h⟩, ?_⟩
  induction u generalizing k l with
  | zero =>
    rintro ⟨hle, _⟩; obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := by omega
    simp
  | succ u ih =>
    rintro ⟨hle, hmod⟩
    rw [cubicHeckePowerCoeff_succ]
    by_cases hl : 0 < l
    · have := ih k (l - 1) ⟨by omega, by omega⟩; rw [ite_eq_left hl]; omega
    · by_cases hk : 0 < k
      · have := ih (k - 1) (l + 1) ⟨by omega, by omega⟩; rw [ite_eq_left hk]; omega
      · have := ih (k + 1) l ⟨by omega, by omega⟩; omega

/-- Partition-difference characterization of the support of `AutomorphicForm.cubicHeckePowerCoeff`:
$c_{k, l}(u) \neq 0$ if and only if $(k, l) = (n_2 - n_1, n_3 - n_2)$ for some integers
$0 \le n_1 \le n_2 \le n_3$ with $n_1 + n_2 + n_3 = u$. -/
theorem cubicHeckePowerCoeff_ne_zero_iff_exists (u k l : ℕ) :
    cubicHeckePowerCoeff u k l ≠ 0 ↔
      ∃ n₁ n₂ n₃ : ℕ, n₁ ≤ n₂ ∧ n₂ ≤ n₃ ∧ n₁ + n₂ + n₃ = u ∧ k = n₂ - n₁ ∧ l = n₃ - n₂ := by
  rw [cubicHeckePowerCoeff_ne_zero_iff]
  refine ⟨fun ⟨hle, hmod⟩ ↦ ⟨(u - (2 * k + l)) / 3, (u - (2 * k + l)) / 3 + k,
    (u - (2 * k + l)) / 3 + k + l, by omega, by omega, by omega, by omega, by omega⟩,
    fun ⟨n₁, n₂, n₃, h₁₂, h₂₃, hsum, hk, hl⟩ ↦ ⟨by omega, by omega⟩⟩

private lemma sum_cubicHeckePowerCoeff_extend {M : Type*} [AddCommMonoid M]
    (u : ℕ) (f : ℕ → ℕ → M) (hf : ∀ k l, cubicHeckePowerCoeff u k l = 0 → f k l = 0)
    {A B : ℕ} (hA : u + 1 ≤ A) (hB : u + 1 ≤ B) :
    ∑ k ∈ Finset.range A, ∑ l ∈ Finset.range B, f k l =
      ∑ k ∈ Finset.range (u + 1), ∑ l ∈ Finset.range (u + 1), f k l := by
  have hinner : ∀ k, ∑ l ∈ Finset.range B, f k l = ∑ l ∈ Finset.range (u + 1), f k l := fun k ↦
    (Finset.sum_subset (Finset.range_mono hB) fun l _ hl ↦
      hf k l (cubicHeckePowerCoeff_eq_zero_of_lt (by rw [Finset.mem_range] at hl; omega))).symm
  simp_rw [hinner]
  exact (Finset.sum_subset (Finset.range_mono hA) fun k _ hk ↦
    Finset.sum_eq_zero fun l _ ↦
      hf k l (cubicHeckePowerCoeff_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega))).symm

/-- Total weight bound $\sum_{k=0}^u \sum_{l=0}^u c_{k, l}(u) \le 3^u$. -/
theorem sum_cubicHeckePowerCoeff_le (u : ℕ) :
    ∑ k ∈ Finset.range (u + 1), ∑ l ∈ Finset.range (u + 1), cubicHeckePowerCoeff u k l ≤ 3 ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    simp_rw [cubicHeckePowerCoeff_succ, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ Finset.range (u + 2), ∑ l ∈ Finset.range (u + 2),
        (if 0 < l then cubicHeckePowerCoeff u k (l - 1) else 0) ≤ 3 ^ u := by
      simp_rw [Finset.sum_range_succ' (n := u + 1) (f := fun l ↦
        if 0 < l then cubicHeckePowerCoeff u _ (l - 1) else 0)]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
      rw [sum_cubicHeckePowerCoeff_extend u (cubicHeckePowerCoeff u) (fun _ _ h ↦ h) (by omega)
        le_rfl]
      exact ih
    have h2 : ∑ k ∈ Finset.range (u + 2), ∑ l ∈ Finset.range (u + 2),
        (if 0 < k then cubicHeckePowerCoeff u (k - 1) (l + 1) else 0) ≤ 3 ^ u := by
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, Finset.sum_const_zero, add_zero, Nat.succ_pos,
        Nat.add_sub_cancel]
      refine le_trans (Finset.sum_le_sum (g := fun k ↦ ∑ l ∈ Finset.range (u + 3),
        cubicHeckePowerCoeff u k l) fun k _ ↦ by
          rw [Finset.sum_range_succ' (n := u + 2)]; exact Nat.le_add_right _ _) ?_
      rw [sum_cubicHeckePowerCoeff_extend u _ (fun _ _ h ↦ h) le_rfl (by omega)]; exact ih
    have h3 : ∑ k ∈ Finset.range (u + 2), ∑ l ∈ Finset.range (u + 2),
        cubicHeckePowerCoeff u (k + 1) l ≤ 3 ^ u := by
      refine le_trans (b := ∑ k ∈ Finset.range (u + 3), ∑ l ∈ Finset.range (u + 2),
          cubicHeckePowerCoeff u k l)
        (by rw [Finset.sum_range_succ' (n := u + 2)]; exact Nat.le_add_right _ _) ?_
      rw [sum_cubicHeckePowerCoeff_extend u _ (fun _ _ h ↦ h) (by omega) (by omega)]; exact ih
    have hpow : 3 ^ (u + 1) = 3 ^ u + 3 ^ u + 3 ^ u := by ring
    exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq hpow.symm

/-- Hecke power expansion on the unimodular locus $\alpha\beta\gamma = 1$: over any commutative
semiring $R$,
$(\alpha + \beta + \gamma)^u = \sum_{k=0}^u \sum_{l=0}^u c_{k, l}(u)\,
s_{(k+l, k, 0)}(\alpha, \beta, \gamma)$. -/
theorem pow_add_eq_sum_cubicSchurEval {R : Type*} [CommSemiring R] {α β γ : R}
    (h : α * β * γ = 1) (u : ℕ) :
    (α + β + γ) ^ u =
      ∑ k ∈ Finset.range (u + 1), ∑ l ∈ Finset.range (u + 1),
        (cubicHeckePowerCoeff u k l : R) * cubicSchurEval k l α β γ := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (u + 1),
        (α + β + γ) * ∑ l ∈ Finset.range (u + 1),
            (cubicHeckePowerCoeff u k l : R) * cubicSchurEval k l α β γ =
          (∑ l ∈ Finset.range (u + 1),
              (cubicHeckePowerCoeff u k l : R) * cubicSchurEval k (l + 1) α β γ) +
          (∑ l ∈ Finset.range (u + 1),
              (cubicHeckePowerCoeff u k l : R) *
                (if 0 < l then cubicSchurEval (k + 1) (l - 1) α β γ else 0)) +
          (∑ l ∈ Finset.range (u + 1),
              (cubicHeckePowerCoeff u k l : R) *
                (if 0 < k then cubicSchurEval (k - 1) l α β γ else 0)) := fun k _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_left_comm, cubicSchurEval_zero_one_mul, h, one_mul, mul_add, mul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA : ∑ k ∈ Finset.range (u + 1), ∑ l ∈ Finset.range (u + 1),
          (cubicHeckePowerCoeff u k l : R) * cubicSchurEval k (l + 1) α β γ =
        ∑ k ∈ Finset.range (u + 2), ∑ l ∈ Finset.range (u + 2),
          ((if 0 < l then cubicHeckePowerCoeff u k (l - 1) else 0 : ℕ) : R) *
            cubicSchurEval k l α β γ := by
      simp_rw [Finset.sum_range_succ' (n := u + 1) (f := fun l ↦
        ((if 0 < l then cubicHeckePowerCoeff u _ (l - 1) else 0 : ℕ) : R) *
          cubicSchurEval _ l α β γ)]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, Nat.succ_pos,
        Nat.add_sub_cancel]
      exact (sum_cubicHeckePowerCoeff_extend u
        (fun k l ↦ (cubicHeckePowerCoeff u k l : R) * cubicSchurEval k (l + 1) α β γ)
        (fun _ _ hc ↦ by simp [hc]) (by omega) le_rfl).symm
    have hB : ∑ k ∈ Finset.range (u + 1), ∑ l ∈ Finset.range (u + 1),
          (cubicHeckePowerCoeff u k l : R) *
            (if 0 < l then cubicSchurEval (k + 1) (l - 1) α β γ else 0) =
        ∑ k ∈ Finset.range (u + 2), ∑ l ∈ Finset.range (u + 2),
          ((if 0 < k then cubicHeckePowerCoeff u (k - 1) (l + 1) else 0 : ℕ) : R) *
            cubicSchurEval k l α β γ := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
        add_zero, Nat.succ_pos, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_range_succ' (f := fun l ↦ (cubicHeckePowerCoeff u k l : R) *
        (if 0 < l then cubicSchurEval (k + 1) (l - 1) α β γ else 0))]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, add_zero, Nat.succ_pos,
        Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (n := u + 1),
        cubicHeckePowerCoeff_eq_zero_of_lt (by omega : u < 2 * k + (u + 1 + 1)),
        Finset.sum_range_succ (n := u),
        cubicHeckePowerCoeff_eq_zero_of_lt (by omega : u < 2 * k + (u + 1))]
      simp
    have hC : ∑ k ∈ Finset.range (u + 1), ∑ l ∈ Finset.range (u + 1),
          (cubicHeckePowerCoeff u k l : R) *
            (if 0 < k then cubicSchurEval (k - 1) l α β γ else 0) =
        ∑ k ∈ Finset.range (u + 2), ∑ l ∈ Finset.range (u + 2),
          (cubicHeckePowerCoeff u (k + 1) l : R) * cubicSchurEval k l α β γ := by
      rw [Finset.sum_range_succ' (f := fun k ↦ ∑ l ∈ Finset.range (u + 1),
        (cubicHeckePowerCoeff u k l : R) *
          (if 0 < k then cubicSchurEval (k - 1) l α β γ else 0))]
      simp only [lt_self_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
        Nat.succ_pos, Nat.add_sub_cancel]
      have hinner : ∀ k, ∑ l ∈ Finset.range (u + 2),
            (cubicHeckePowerCoeff u (k + 1) l : R) * cubicSchurEval k l α β γ =
          ∑ l ∈ Finset.range (u + 1),
            (cubicHeckePowerCoeff u (k + 1) l : R) * cubicSchurEval k l α β γ := fun k ↦ by
        rw [Finset.sum_range_succ,
          cubicHeckePowerCoeff_eq_zero_of_lt (by omega : u < 2 * (k + 1) + (u + 1))]; simp
      simp_rw [hinner]
      rw [Finset.sum_range_succ (n := u + 1), Finset.sum_range_succ (n := u)]
      have hz : ∀ m, u < 2 * (m + 1) → ∑ l ∈ Finset.range (u + 1),
          (cubicHeckePowerCoeff u (m + 1) l : R) * cubicSchurEval m l α β γ = 0 := fun m hm ↦
        Finset.sum_eq_zero fun l _ ↦ by
          rw [cubicHeckePowerCoeff_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      rw [hz (u + 1) (by omega), hz u (by omega), add_zero, add_zero]
    rw [hA, hB, hC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [cubicHeckePowerCoeff_succ]; push_cast; ring

end PieriAndHeckePower

end AutomorphicForm
