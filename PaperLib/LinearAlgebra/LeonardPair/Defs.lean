module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Irreducible Tridiagonal Matrices, Leonard Pairs, and Askey–Wilson Relations

Core definitions and algebraic API for irreducible tridiagonal matrices, Leonard bases, Leonard
pairs, tridiagonal commutator relations, and Askey–Wilson operator relations over an arbitrary
field $K$:

- `Matrix.IsIrredTridiagonal`: tridiagonal square matrices over a type with zero whose subdiagonal
  and superdiagonal entries are all nonzero.
- `Module.End.IsLeonardBasis`, `Module.End.FormsLeonardPair`: ordered bases and Leonard pairs
  $(A, A^*)$ on finite-positive-dimensional vector spaces over an arbitrary field $K$.
- `Module.End.askeyWilsonPoly`, `Module.End.tridiagonalExpr`, `Module.End.IsTridiagonalRelation`,
  `Module.End.IsTridiagonalRelationPair`, `Module.End.IsAskeyWilsonRelation`,
  `Module.End.IsAskeyWilsonRelationPair`: the symmetric bivariate quadratic $P(x, y)$, the cubic
  tridiagonal commutator relations, and the Askey–Wilson operator relations.

## Main declarations

- `Matrix.IsIrredTridiagonal`, `Matrix.isIrredTridiagonal_transpose_iff`,
  `Matrix.isIrredTridiagonal_tridiagonalMatrix_iff`.
- `Module.End.IsLeonardBasis`, `Module.End.FormsLeonardPair`, `Module.End.formsLeonardPair_comm`,
  `Module.End.exists_formsLeonardPair_and_not_conjTranspose`.
- `Module.End.askeyWilsonPoly`, `Module.End.tridiagonalExpr`,
  `Module.End.IsTridiagonalRelation`, `Module.End.IsTridiagonalRelationPair`,
  `Module.End.IsAskeyWilsonRelation`, `Module.End.IsAskeyWilsonRelationPair`.
-/

@[expose] public section

namespace Matrix

section IsIrredTridiagonal

variable {R : Type*} [Zero R]

/-- A square `n × n` matrix `X` is *irreducible tridiagonal* when `X` is tridiagonal and every
superdiagonal entry `X i j` (`i + 1 = j`) and subdiagonal entry `X i j` (`j + 1 = i`) is
nonzero. -/
def IsIrredTridiagonal {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : Prop :=
  X.IsTridiagonal ∧
    (∀ i j : Fin n, (i : ℕ) + 1 = j → X i j ≠ 0) ∧
    (∀ i j : Fin n, (j : ℕ) + 1 = i → X i j ≠ 0)

/-- Definitional characterization of `Matrix.IsIrredTridiagonal`. -/
theorem isIrredTridiagonal_def {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    X.IsIrredTridiagonal ↔
      X.IsTridiagonal ∧
        (∀ i j : Fin n, (i : ℕ) + 1 = j → X i j ≠ 0) ∧
        (∀ i j : Fin n, (j : ℕ) + 1 = i → X i j ≠ 0) :=
  Iff.rfl

/-- Pointwise characterization of `Matrix.IsIrredTridiagonal`. -/
@[grind =]
theorem isIrredTridiagonal_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) R} :
    X.IsIrredTridiagonal ↔
      X.IsTridiagonal ∧
        (∀ i j : Fin n, (i : ℕ) + 1 = j → X i j ≠ 0) ∧
        (∀ i j : Fin n, (j : ℕ) + 1 = i → X i j ≠ 0) :=
  Iff.rfl

/-- Every irreducible tridiagonal matrix is tridiagonal. -/
theorem IsIrredTridiagonal.isTridiagonal {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : X.IsIrredTridiagonal) : X.IsTridiagonal :=
  hX.1

/-- Superdiagonal entries `(i, j)` with `i + 1 = j` of an irreducible tridiagonal matrix are
nonzero. -/
theorem IsIrredTridiagonal.superdiag_ne_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : X.IsIrredTridiagonal) {i j : Fin n} (hij : (i : ℕ) + 1 = j) :
    X i j ≠ 0 :=
  hX.2.1 i j hij

/-- Subdiagonal entries `(i, j)` with `j + 1 = i` of an irreducible tridiagonal matrix are
nonzero. -/
theorem IsIrredTridiagonal.subdiag_ne_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : X.IsIrredTridiagonal) {i j : Fin n} (hij : (j : ℕ) + 1 = i) :
    X i j ≠ 0 :=
  hX.2.2 i j hij

/-- Entries at index distance strictly greater than `1` vanish in an irreducible tridiagonal
matrix. -/
theorem IsIrredTridiagonal.eq_zero_of_dist_gt_one {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : X.IsIrredTridiagonal) {i j : Fin n}
    (hij : 1 < |(i : ℤ) - (j : ℤ)|) : X i j = 0 := by
  apply hX.1 i j
  rcases le_or_gt (j : ℤ) (i : ℤ) with hle | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hij
    omega
  · rw [abs_of_neg (sub_neg.mpr hgt)] at hij
    omega

/-- Entries at index distance equal to `1` are nonzero in an irreducible tridiagonal matrix. -/
theorem IsIrredTridiagonal.ne_zero_of_dist_eq_one {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : X.IsIrredTridiagonal) {i j : Fin n}
    (hij : |(i : ℤ) - (j : ℤ)| = 1) : X i j ≠ 0 := by
  have hcases : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by
    rcases le_or_gt (j : ℤ) (i : ℤ) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hij
      right; omega
    · rw [abs_of_neg (sub_neg.mpr hgt)] at hij
      left; omega
  rcases hcases with hsup | hsub
  · exact hX.superdiag_ne_zero hsup
  · exact hX.subdiag_ne_zero hsub

/-- Every `1 × 1` matrix is vacuously irreducible tridiagonal. -/
@[simp]
theorem isIrredTridiagonal_fin_one (X : Matrix (Fin 1) (Fin 1) R) :
    X.IsIrredTridiagonal := by
  refine ⟨isTridiagonal_iff.mpr fun i j h ↦ ?_, fun i j h ↦ ?_, fun i j h ↦ ?_⟩ <;>
    (fin_cases i; fin_cases j; simp at h)

/-- Transposition preserves `Matrix.IsIrredTridiagonal`. -/
theorem IsIrredTridiagonal.transpose {n : ℕ} {X : Matrix (Fin n) (Fin n) R}
    (hX : X.IsIrredTridiagonal) : Xᵀ.IsIrredTridiagonal :=
  ⟨hX.1.transpose, fun _ _ hij ↦ hX.subdiag_ne_zero hij, fun _ _ hij ↦ hX.superdiag_ne_zero hij⟩

/-- `Xᵀ` is irreducible tridiagonal if and only if `X` is irreducible tridiagonal. -/
@[simp, grind =]
theorem isIrredTridiagonal_transpose_iff {n : ℕ} {X : Matrix (Fin n) (Fin n) R} :
    Xᵀ.IsIrredTridiagonal ↔ X.IsIrredTridiagonal :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Reindexing along `finCongr` preserves `Matrix.IsIrredTridiagonal`. -/
@[simp]
theorem isIrredTridiagonal_submatrix_finCongr {m n : ℕ} (h : m = n)
    (X : Matrix (Fin n) (Fin n) R) :
    (X.submatrix (finCongr h) (finCongr h)).IsIrredTridiagonal ↔
      X.IsIrredTridiagonal := by
  subst h
  simp [finCongr]

/-- `Matrix.tridiagonalMatrix a b c n` is irreducible tridiagonal if and only if all active
subdiagonal entries `a k` and superdiagonal entries `c k` (`k + 1 < n`) are nonzero. -/
@[simp, grind =]
theorem isIrredTridiagonal_tridiagonalMatrix_iff (a b c : ℕ → R) (n : ℕ) :
    (tridiagonalMatrix a b c n).IsIrredTridiagonal ↔
      (∀ k : ℕ, k + 1 < n → c k ≠ 0) ∧ (∀ k : ℕ, k + 1 < n → a k ≠ 0) := by
  constructor
  · rintro ⟨_, hsup, hsub⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h1 := hsup ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      simpa [tridiagonalMatrix_apply] using h1
    · have h2 := hsub ⟨k + 1, hk⟩ ⟨k, by omega⟩ rfl
      have hne : k + 1 ≠ k := by omega
      have hne2 : k + 1 + 1 ≠ k := by omega
      simpa [tridiagonalMatrix_apply, hne, hne2] using h2
  · rintro ⟨hc, ha⟩
    refine ⟨isTridiagonal_tridiagonalMatrix a b c n, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hi : (i : ℕ) + 1 < n := by omega
      rw [tridiagonalMatrix_apply]
      split_ifs
      · omega
      · exact hc i hi
    · have hj : (j : ℕ) + 1 < n := by omega
      rw [tridiagonalMatrix_apply]
      split_ifs
      · omega
      · omega
      · exact ha j hj
      · omega

/-- Positive non-vacuity witness: every nontrivial type with `0` admits a `2 × 2`
irreducible tridiagonal matrix. -/
theorem exists_isIrredTridiagonal_fin_two [Nontrivial R] :
    ∃ X : Matrix (Fin 2) (Fin 2) R, X.IsIrredTridiagonal := by
  rcases exists_ne (0 : R) with ⟨a, ha⟩
  exact ⟨tridiagonalMatrix (fun _ ↦ a) (fun _ ↦ 0) (fun _ ↦ a) 2,
    (isIrredTridiagonal_tridiagonalMatrix_iff _ _ _ 2).mpr
      ⟨fun _ _ ↦ ha, fun _ _ ↦ ha⟩⟩

/-- Negative non-tautology witness: every nontrivial type with `0` admits a nonzero `2 × 2`
tridiagonal matrix that is not irreducible tridiagonal. -/
theorem exists_isTridiagonal_and_not_isIrredTridiagonal [Nontrivial R] :
    ∃ X : Matrix (Fin 2) (Fin 2) R, X ≠ 0 ∧ X.IsTridiagonal ∧ ¬ X.IsIrredTridiagonal := by
  rcases exists_ne (0 : R) with ⟨a, ha⟩
  refine ⟨tridiagonalMatrix (fun _ ↦ 0) (fun _ ↦ a) (fun _ ↦ 0) 2, ?_,
    isTridiagonal_tridiagonalMatrix _ _ _ 2, fun h ↦ ?_⟩
  · intro h0
    exact ha (by simpa [tridiagonalMatrix_apply] using congr_fun (congr_fun h0 0) 0)
  · have hs := h.superdiag_ne_zero (i := 0) (j := 1) rfl
    simp [tridiagonalMatrix_apply] at hs

end IsIrredTridiagonal

end Matrix

namespace Module.End

section LeonardPair

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An ordered basis `b` indexed by `Fin (d + 1)` is a *Leonard basis* for `(A, Astar)` when `A`
is represented by a diagonal matrix in `b` and `Astar` is represented by an irreducible
tridiagonal matrix in `b`. -/
def IsLeonardBasis {d : ℕ} (A Astar : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) : Prop :=
  (LinearMap.toMatrix b b A).IsDiag ∧
    (LinearMap.toMatrix b b Astar).IsIrredTridiagonal

/-- Definitional characterization of `Module.End.IsLeonardBasis`. -/
theorem isLeonardBasis_def {d : ℕ} (A Astar : Module.End K V)
    (b : Module.Basis (Fin (d + 1)) K V) :
    IsLeonardBasis A Astar b ↔
      (LinearMap.toMatrix b b A).IsDiag ∧
        (LinearMap.toMatrix b b Astar).IsIrredTridiagonal :=
  Iff.rfl

/-- Pointwise characterization of `Module.End.IsLeonardBasis`. -/
@[grind =]
theorem isLeonardBasis_iff {d : ℕ} {A Astar : Module.End K V}
    {b : Module.Basis (Fin (d + 1)) K V} :
    IsLeonardBasis A Astar b ↔
      (LinearMap.toMatrix b b A).IsDiag ∧
        (LinearMap.toMatrix b b Astar).IsIrredTridiagonal :=
  Iff.rfl

/-- An ordered pair `(A, Astar)` of linear endomorphisms of a `K`-vector space `V` is a
*Leonard pair* on `V` when `V` has finite positive dimension `d + 1` (`d ≥ 0`) and:
1. there exists an ordered basis of `V` in which `A` is irreducible tridiagonal and `Astar` is
   diagonal, and
2. there exists an ordered basis of `V` in which `Astar` is irreducible tridiagonal and `A` is
   diagonal. -/
def FormsLeonardPair (A Astar : Module.End K V) : Prop :=
  ∃ d : ℕ,
    (∃ bstar : Module.Basis (Fin (d + 1)) K V,
      (LinearMap.toMatrix bstar bstar A).IsIrredTridiagonal ∧
        (LinearMap.toMatrix bstar bstar Astar).IsDiag) ∧
    (∃ b : Module.Basis (Fin (d + 1)) K V,
      (LinearMap.toMatrix b b Astar).IsIrredTridiagonal ∧
        (LinearMap.toMatrix b b A).IsDiag)

/-- Definitional characterization of `Module.End.FormsLeonardPair`. -/
theorem formsLeonardPair_def (A Astar : Module.End K V) :
    FormsLeonardPair A Astar ↔
      ∃ d : ℕ,
        (∃ bstar : Module.Basis (Fin (d + 1)) K V,
          (LinearMap.toMatrix bstar bstar A).IsIrredTridiagonal ∧
            (LinearMap.toMatrix bstar bstar Astar).IsDiag) ∧
        (∃ b : Module.Basis (Fin (d + 1)) K V,
          (LinearMap.toMatrix b b Astar).IsIrredTridiagonal ∧
            (LinearMap.toMatrix b b A).IsDiag) :=
  Iff.rfl

/-- Characterization of `Module.End.FormsLeonardPair` in terms of `Module.End.IsLeonardBasis`. -/
@[grind =]
theorem formsLeonardPair_iff_exists_isLeonardBasis {A Astar : Module.End K V} :
    FormsLeonardPair A Astar ↔
      ∃ d : ℕ,
        (∃ bstar : Module.Basis (Fin (d + 1)) K V, IsLeonardBasis Astar A bstar) ∧
        (∃ b : Module.Basis (Fin (d + 1)) K V, IsLeonardBasis A Astar b) := by
  simp only [formsLeonardPair_def, isLeonardBasis_def, and_comm]

/-- Symmetry of Leonard pairs: if `(A, Astar)` is a Leonard pair on `V`, then `(Astar, A)` is
also a Leonard pair on `V`. -/
theorem FormsLeonardPair.symm {A Astar : Module.End K V} (h : FormsLeonardPair A Astar) :
    FormsLeonardPair Astar A := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨d, h2, h1⟩

/-- `(A, Astar)` is a Leonard pair if and only if `(Astar, A)` is a Leonard pair. -/
theorem formsLeonardPair_comm {A Astar : Module.End K V} :
    FormsLeonardPair Astar A ↔ FormsLeonardPair A Astar :=
  ⟨FormsLeonardPair.symm, FormsLeonardPair.symm⟩

/-- Any space carrying a Leonard pair is finite-dimensional. -/
theorem FormsLeonardPair.finiteDimensional {A Astar : Module.End K V}
    (h : FormsLeonardPair A Astar) : FiniteDimensional K V := by
  rcases h with ⟨d, ⟨b, _⟩, _⟩
  exact Module.Finite.of_basis b

/-- Any space carrying a Leonard pair is nontrivial (has positive dimension). -/
theorem FormsLeonardPair.nontrivial {A Astar : Module.End K V}
    (h : FormsLeonardPair A Astar) : Nontrivial V := by
  rcases h with ⟨d, ⟨b, _⟩, _⟩
  exact ⟨0, b 0, (b.ne_zero 0).symm⟩

/-- Any two positive-sized bases in which `(A, Astar)` and `(Astar, A)` are respectively
irreducible tridiagonal and diagonal have the same cardinality, yielding `FormsLeonardPair`. -/
theorem formsLeonardPair_of_exists_bases {A Astar : Module.End K V}
    {d₁ d₂ : ℕ}
    (bstar : Module.Basis (Fin (d₁ + 1)) K V)
    (hbstar : (LinearMap.toMatrix bstar bstar A).IsIrredTridiagonal ∧
      (LinearMap.toMatrix bstar bstar Astar).IsDiag)
    (b : Module.Basis (Fin (d₂ + 1)) K V)
    (hb : (LinearMap.toMatrix b b Astar).IsIrredTridiagonal ∧
      (LinearMap.toMatrix b b A).IsDiag) :
    FormsLeonardPair A Astar := by
  have hd : d₁ + 1 = d₂ + 1 := by
    have hcard := bstar.indexEquiv b
    exact Fintype.card_fin (d₁ + 1) ▸ Fintype.card_fin (d₂ + 1) ▸ Fintype.card_congr hcard
  have hd' : d₁ = d₂ := Nat.succ.inj hd
  subst hd'
  exact ⟨d₁, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩

end LeonardPair

section AskeyWilsonDefs

/-- The symmetric bivariate quadratic polynomial
$P(x, y) = x^2 - \beta x y + y^2 - \gamma (x + y) - \varrho$ associated with scalars
$\beta, \gamma, \varrho$ in a commutative ring $R$. -/
def askeyWilsonPoly {R : Type*} [CommRing R] (β γ ϱ x y : R) : R :=
  x ^ 2 - β * x * y + y ^ 2 - γ * (x + y) - ϱ

/-- Definitional expansion of `Module.End.askeyWilsonPoly`. -/
theorem askeyWilsonPoly_def {R : Type*} [CommRing R] (β γ ϱ x y : R) :
    askeyWilsonPoly β γ ϱ x y = x ^ 2 - β * x * y + y ^ 2 - γ * (x + y) - ϱ :=
  rfl

/-- `askeyWilsonPoly` is symmetric in `x` and `y`. -/
theorem askeyWilsonPoly_comm {R : Type*} [CommRing R] (β γ ϱ x y : R) :
    askeyWilsonPoly β γ ϱ x y = askeyWilsonPoly β γ ϱ y x := by
  rw [askeyWilsonPoly_def, askeyWilsonPoly_def]
  ring

/-- Diagonal evaluation $P(x, x) = (2 - \beta) x^2 - 2 \gamma x - \varrho$. -/
theorem askeyWilsonPoly_self {R : Type*} [CommRing R] (β γ ϱ x : R) :
    askeyWilsonPoly β γ ϱ x x = (2 - β) * x ^ 2 - 2 * γ * x - ϱ := by
  rw [askeyWilsonPoly_def]
  ring

/-- Fundamental difference identity
$P(x, y) - P(y, z) = (x - z)(x - \beta y + z - \gamma)$. -/
theorem askeyWilsonPoly_sub_askeyWilsonPoly {R : Type*} [CommRing R] (β γ ϱ x y z : R) :
    askeyWilsonPoly β γ ϱ x y - askeyWilsonPoly β γ ϱ y z =
      (x - z) * (x - β * y + z - γ) := by
  rw [askeyWilsonPoly_def, askeyWilsonPoly_def]
  ring

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The cubic operator combination
$A^2 A^* - \beta A A^* A + A^* A^2 - \gamma (A A^* + A^* A) - \varrho A^*$ appearing on the
left-hand side of the tridiagonal and Askey–Wilson relations. -/
def tridiagonalExpr (A Astar : Module.End K V) (β γ ϱ : K) : Module.End K V :=
  A ^ 2 * Astar - β • (A * Astar * A) + Astar * A ^ 2 -
    γ • (A * Astar + Astar * A) - ϱ • Astar

/-- Definitional expansion of `Module.End.tridiagonalExpr`. -/
theorem tridiagonalExpr_def (A Astar : Module.End K V) (β γ ϱ : K) :
    tridiagonalExpr A Astar β γ ϱ =
      A ^ 2 * Astar - β • (A * Astar * A) + Astar * A ^ 2 -
        γ • (A * Astar + Astar * A) - ϱ • Astar :=
  rfl

/-- Single tridiagonal commutator relation
$[A, A^2 A^* - \beta A A^* A + A^* A^2 - \gamma (A A^* + A^* A) - \varrho A^*] = 0$, where
$[r, s] = r s - s r$. -/
def IsTridiagonalRelation (A Astar : Module.End K V) (β γ ϱ : K) : Prop :=
  A * tridiagonalExpr A Astar β γ ϱ - tridiagonalExpr A Astar β γ ϱ * A = 0

/-- Definitional characterization of `Module.End.IsTridiagonalRelation`. -/
theorem isTridiagonalRelation_def (A Astar : Module.End K V) (β γ ϱ : K) :
    IsTridiagonalRelation A Astar β γ ϱ ↔
      A * tridiagonalExpr A Astar β γ ϱ - tridiagonalExpr A Astar β γ ϱ * A = 0 :=
  Iff.rfl

/-- Equivalence between `Module.End.IsTridiagonalRelation` and `Commute`. -/
@[grind =]
theorem isTridiagonalRelation_iff_commute {A Astar : Module.End K V} {β γ ϱ : K} :
    IsTridiagonalRelation A Astar β γ ϱ ↔ Commute A (tridiagonalExpr A Astar β γ ϱ) := by
  rw [isTridiagonalRelation_def, commute_iff_eq, sub_eq_zero]

/-- Paired tridiagonal relations for `(A, Astar)` with scalar sequence
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*)$. -/
def IsTridiagonalRelationPair (A Astar : Module.End K V) (β γ γstar ϱ ϱstar : K) : Prop :=
  IsTridiagonalRelation A Astar β γ ϱ ∧ IsTridiagonalRelation Astar A β γstar ϱstar

/-- Definitional characterization of `Module.End.IsTridiagonalRelationPair`. -/
theorem isTridiagonalRelationPair_def (A Astar : Module.End K V) (β γ γstar ϱ ϱstar : K) :
    IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar ↔
      IsTridiagonalRelation A Astar β γ ϱ ∧ IsTridiagonalRelation Astar A β γstar ϱstar :=
  Iff.rfl

/-- Swapping `(A, Astar)` swaps $(\gamma, \varrho)$ and $(\gamma^*, \varrho^*)$ in
`IsTridiagonalRelationPair`. -/
theorem IsTridiagonalRelationPair.symm {A Astar : Module.End K V} {β γ γstar ϱ ϱstar : K}
    (h : IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar) :
    IsTridiagonalRelationPair Astar A β γstar γ ϱstar ϱ :=
  ⟨h.2, h.1⟩

/-- Single Askey–Wilson operator relation
$A^2 A^* - \beta A A^* A + A^* A^2 - \gamma (A A^* + A^* A) - \varrho A^* =
  \gamma^* A^2 + \omega A + \eta I$. -/
def IsAskeyWilsonRelation (A Astar : Module.End K V) (β γ ϱ γstar ω η : K) : Prop :=
  tridiagonalExpr A Astar β γ ϱ =
    γstar • A ^ 2 + ω • A + algebraMap K (Module.End K V) η

/-- Definitional characterization of `Module.End.IsAskeyWilsonRelation`. -/
theorem isAskeyWilsonRelation_def (A Astar : Module.End K V) (β γ ϱ γstar ω η : K) :
    IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η ↔
      tridiagonalExpr A Astar β γ ϱ =
        γstar • A ^ 2 + ω • A + algebraMap K (Module.End K V) η :=
  Iff.rfl

/-- Paired Askey–Wilson relations for `(A, Astar)` with scalar sequence
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*, \omega, \eta, \eta^*)$. -/
def IsAskeyWilsonRelationPair (A Astar : Module.End K V)
    (β γ γstar ϱ ϱstar ω η ηstar : K) : Prop :=
  IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η ∧
    IsAskeyWilsonRelation Astar A β γstar ϱstar γ ω ηstar

/-- Definitional characterization of `Module.End.IsAskeyWilsonRelationPair`. -/
theorem isAskeyWilsonRelationPair_def (A Astar : Module.End K V)
    (β γ γstar ϱ ϱstar ω η ηstar : K) :
    IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar ↔
      IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η ∧
        IsAskeyWilsonRelation Astar A β γstar ϱstar γ ω ηstar :=
  Iff.rfl

/-- Swapping `(A, Astar)` swaps $(\gamma, \varrho, \eta)$ with $(\gamma^*, \varrho^*, \eta^*)$ in
`IsAskeyWilsonRelationPair`. -/
theorem IsAskeyWilsonRelationPair.symm {A Astar : Module.End K V}
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (h : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar) :
    IsAskeyWilsonRelationPair Astar A β γstar γ ϱstar ϱ ω ηstar η :=
  ⟨h.2, h.1⟩

/-- Every Askey–Wilson relation implies the corresponding tridiagonal commutator relation. -/
theorem IsAskeyWilsonRelation.isTridiagonalRelation {A Astar : Module.End K V}
    {β γ ϱ γstar ω η : K} (h : IsAskeyWilsonRelation A Astar β γ ϱ γstar ω η) :
    IsTridiagonalRelation A Astar β γ ϱ := by
  rw [isTridiagonalRelation_def, h, sub_eq_zero]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.commutes]
  have hpow : A * A ^ 2 = A ^ 2 * A := by rw [← pow_succ', ← pow_succ]
  rw [hpow]

/-- Every Askey–Wilson relation pair implies the corresponding tridiagonal relation pair. -/
theorem IsAskeyWilsonRelationPair.isTridiagonalRelationPair {A Astar : Module.End K V}
    {β γ γstar ϱ ϱstar ω η ηstar : K}
    (h : IsAskeyWilsonRelationPair A Astar β γ γstar ϱ ϱstar ω η ηstar) :
    IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar :=
  ⟨h.1.isTridiagonalRelation, h.2.isTridiagonalRelation⟩

end AskeyWilsonDefs

section Witnesses

/-- Concrete `2 × 2` Leonard pair over `ℂ` in which `Astar` is not the conjugate transpose of `A`
in the standard basis, confirming that `Astar` is an independent linear transformation rather than
a Hermitian adjoint. -/
theorem exists_formsLeonardPair_and_not_conjTranspose :
    ∃ A Astar : Module.End ℂ (Fin 2 → ℂ),
      FormsLeonardPair A Astar ∧
        LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) Astar ≠
          (LinearMap.toMatrix (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) A).conjTranspose := by
  let b₀ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) := Pi.basisFun ℂ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let Mstar : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.tridiagonalMatrix (fun _ ↦ (1 / 4 : ℂ)) (fun _ ↦ 0) (fun _ ↦ 4) 2
  refine ⟨M.mulVecLin, Mstar.mulVecLin, ?_, ?_⟩
  · let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if j = 0 then (if i = 0 then 4 else 1)
        else (if i = 0 then 4 else -1)
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 / 8 : ℂ) else (1 / 2 : ℂ))
        else (if j = 0 then (1 / 8 : ℂ) else -(1 / 2 : ℂ))
    have hPP : P * Pinv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hPinvP : Pinv * P = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    let eP : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
      LinearEquiv.ofLinearMap P.mulVecLin Pinv.mulVecLin
        (by rw [← Matrix.mulVecLin_mul, hPP, Matrix.mulVecLin_one])
        (by rw [← Matrix.mulVecLin_mul, hPinvP, Matrix.mulVecLin_one])
    let b₁ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) := b₀.map eP
    have htoMat : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        LinearMap.toMatrix b₁ b₁ X.mulVecLin = Pinv * X * P := by
      intro X
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [b₁, b₀, eP, LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
    refine ⟨1, ⟨b₁, ?_, ?_⟩, ⟨b₀, ?_, ?_⟩⟩
    · rw [htoMat M]
      have hval : Pinv * M * P =
          Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℂ)) (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [P, Pinv, M, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.tridiagonalMatrix_apply] <;> norm_num
      rw [hval, Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
      exact ⟨fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
    · rw [htoMat Mstar]
      have hval : Pinv * Mstar * P = Matrix.diagonal ![1, -1] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [P, Pinv, Mstar, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.tridiagonalMatrix_apply] <;> norm_num
      rw [hval]
      exact Matrix.isDiag_diagonal _
    · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
        Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
      exact ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
    · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
      exact Matrix.isDiag_diagonal _
  · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
      Matrix.toMatrix'_mulVecLin]
    intro hEq
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp [M, Mstar, Matrix.conjTranspose_apply, Matrix.tridiagonalMatrix_apply] at h01

/-- Negative non-tautology witness: on `Fin 2 → ℚ`, `(0, 0)` is not a Leonard pair. -/
theorem exists_not_formsLeonardPair :
    ∃ A Astar : Module.End ℚ (Fin 2 → ℚ), ¬ FormsLeonardPair A Astar := by
  refine ⟨0, 0, ?_⟩
  rintro ⟨d, ⟨b, hb, _⟩, _⟩
  have hd : d + 1 = 2 := by
    have hcard := b.indexEquiv (Pi.basisFun ℚ (Fin 2))
    exact Fintype.card_fin (d + 1) ▸ Fintype.card_fin 2 ▸ Fintype.card_congr hcard
  have hd1 : d = 1 := by omega
  subst hd1
  rw [map_zero] at hb
  exact hb.superdiag_ne_zero (i := 0) (j := 1) rfl rfl

end Witnesses

end Module.End
