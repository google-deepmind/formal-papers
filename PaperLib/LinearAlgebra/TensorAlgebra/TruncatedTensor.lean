module

public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Truncated Coordinate Tensor Algebras, Word Bases, and Antipode Invertibility

This module develops fixed-level coordinate tensors (`LevelTensor`) and the $k$-truncated coordinate
tensor algebra $T^{\le k}(R^{(\iota)}) = \bigoplus_{j=0}^k (R^\iota)^{\otimes j}$
(`TruncatedTensor R ι k`) over an arbitrary alphabet `ι` and scalar semiring or ring `R`:
word-splitting combinatorics (`Fin.subword`, `Fin.splitWordEquiv`), diamond-free module/ring/algebra
instances under deconcatenation multiplication, augmentation homomorphisms and level projections,
$n$-fold iterated products (`TruncatedTensor.iteratedMul`), standard word bases and `finrank`
formulas, functorial ring pushforward and homogeneous `MvPolynomial` preservation, the signed
word-reversal antipode (`TruncatedTensor.antipode`, `TruncatedTensor.antipodeOpAlgEquiv`), and
antipode-invertible elements (`TruncatedTensor.IsAntipodeInvertible`) with an explicit non-identity
integer witness in `TruncatedTensor ℤ (Fin 2) 2`.

## Main declarations

- `Fin.subword`, `Fin.splitWordEquiv`: contiguous subword extraction and prefix-suffix splitting
  equivalence on finite words.
- `LevelTensor`, `LevelTensor.zeroEquiv`, `LevelTensor.oneEquiv`, `LevelTensor.twoEquivMatrix`,
  `LevelTensor.antipode`: fixed-level coordinate tensors, low-level linear equivalences, and signed
  word-reversal involution.
- `TruncatedTensor`, `TruncatedTensor.levelZero`, `TruncatedTensor.levelZeroRingHom`,
  `TruncatedTensor.levelZeroAlgHom`, `TruncatedTensor.levelProjLinearMap`,
  `TruncatedTensor.iteratedMul`: $k$-truncated coordinate tensor algebra, augmentation maps,
  level projections, and iterated multiplication.
- `TruncatedTensor.WordIndex`, `TruncatedTensor.coeffLinearEquiv`, `TruncatedTensor.stdBasis`,
  `TruncatedTensor.finrank_eq`, `TruncatedTensor.mapRingHom`: standard word basis, ambient rank
  formula, and functorial ring pushforward.
- `TruncatedTensor.antipode`, `TruncatedTensor.antipodeAddEquiv`,
  `TruncatedTensor.antipodeLinearEquiv`, `TruncatedTensor.antipodeOpAlgEquiv`,
  `TruncatedTensor.IsAntipodeInvertible`, `TruncatedTensor.IsAntipodeInvertible.toUnits`,
  `TruncatedTensor.antipodeInvertibleWitness`: coordinate antipode, additive/linear/opposite-algebra
  equivalences, antipode invertibility, and integer witness.
-/

@[expose] public section

/-! ### 1. Subword and word-splitting combinatorics -/
namespace Fin
section Subword
variable {α : Type*}
/-- Contiguous subword of length `b` starting at offset `a` inside a word `w : Fin m → α` when
`a + b ≤ m`. -/
def subword (a b : ℕ) {m : ℕ} (hab : a + b ≤ m) (w : Fin m → α) : Fin b → α :=
  fun v ↦ w ⟨a + v.val, by omega⟩

/-- Definitional unfolding of `Fin.subword a b hab w` as `fun v ↦ w ⟨a + v.val, _⟩`. -/
lemma subword_def (a b : ℕ) {m : ℕ} (hab : a + b ≤ m) (w : Fin m → α) :
    subword a b hab w = fun v ↦ w ⟨a + v.val, by omega⟩ := rfl

/-- Evaluating `Fin.subword a b hab w` at `v : Fin b` yields `w ⟨a + v.val, _⟩`. -/
@[simp, grind =] lemma subword_apply (a b : ℕ) {m : ℕ} (hab : a + b ≤ m) (w : Fin m → α)
    (v : Fin b) : subword a b hab w v = w ⟨a + v.val, by omega⟩ := rfl

/-- Extracting the full subword of length `m` starting at offset `0` returns `w` unchanged. -/
@[simp] lemma subword_zero_left {m : ℕ} (hm : 0 + m ≤ m) (w : Fin m → α) :
    subword 0 m hm w = w := by ext v; simp

/-- Taking the length-`a` prefix of `Fin.subword b c hbc w` yields `Fin.subword b a _ w`. -/
@[simp, grind =] lemma take_subword (a : ℕ) {b c m : ℕ} (hac : a ≤ c) (hbc : b + c ≤ m)
    (w : Fin m → α) : take a hac (subword b c hbc w) = subword b a (by omega) w := by ext u; simp

/-- Extracting `Fin.subword a b` from `Fin.take c hcm w` yields `Fin.subword a b _ w`. -/
@[simp, grind =] lemma subword_take (a b : ℕ) {c m : ℕ} (habc : a + b ≤ c) (hcm : c ≤ m)
    (w : Fin m → α) : subword a b habc (take c hcm w) = subword a b (habc.trans hcm) w := by
  ext u; simp

/-- Extracting `Fin.subword a b` from `Fin.subword c d hcdm w` shifts the offset to `c + a`. -/
@[simp, grind =] lemma subword_subword (a b : ℕ) {c d m : ℕ} (habd : a + b ≤ d)
    (hcdm : c + d ≤ m) (w : Fin m → α) :
    subword a b habd (subword c d hcdm w) = subword (c + a) b (by omega) w := by
  ext u; simp [Nat.add_assoc]

/-- Taking a prefix of length `a` of a reversed word `w ∘ Fin.rev` reverses the terminal subword of
length `a` starting at `m - a`. -/
theorem take_comp_rev (a : ℕ) {m : ℕ} (ha : a ≤ m) (w : Fin m → α) :
    take a ha (w ∘ Fin.rev) = subword (m - a) a (by omega) w ∘ Fin.rev := by
  ext u; simp only [take_apply, Function.comp_apply, subword_apply, Fin.rev]
  exact congrArg w (Fin.ext (by dsimp; omega))

/-- Extracting a subword of length `b` at offset `a` from a reversed word `w ∘ Fin.rev` reverses
the subword of length `b` at offset `m - (a + b)`. -/
theorem subword_comp_rev (a b : ℕ) {m : ℕ} (hab : a + b ≤ m) (w : Fin m → α) :
    subword a b hab (w ∘ Fin.rev) = subword (m - (a + b)) b (by omega) w ∘ Fin.rev := by
  ext v; simp only [subword_apply, Function.comp_apply, Fin.rev]
  exact congrArg w (Fin.ext (by dsimp; omega))

/-- Canonical equivalence splitting a word `w : Fin m → α` of length `m = a + b` into its prefix of
length `a` (`Fin.take`) and suffix of length `b` (`Fin.subword`). -/
def splitWordEquiv (a b : ℕ) {m : ℕ} (hab : a + b = m) :
    (Fin m → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun w := (take a (by omega) w, subword a b (by omega) w)
  invFun p u := if h : u.val < a then p.1 ⟨u.val, h⟩ else p.2 ⟨u.val - a, by omega⟩
  left_inv w := funext fun u ↦ by
    dsimp only; split_ifs with h
    · rfl
    · exact congrArg w (Fin.ext (by dsimp; omega))
  right_inv := fun ⟨u₁, u₂⟩ ↦ Prod.ext (funext fun u ↦ by simp [take_apply, u.isLt])
    (funext fun v ↦ by
      simp only [subword_apply]; split_ifs with h
      · omega
      · exact congrArg u₂ (Fin.ext (by dsimp; omega)))

/-- Definitional unfolding of `Fin.splitWordEquiv a b hab` into its forward and inverse maps. -/
lemma splitWordEquiv_def (a b : ℕ) {m : ℕ} (hab : a + b = m) :
    (splitWordEquiv a b hab : (Fin m → α) ≃ (Fin a → α) × (Fin b → α)) =
      { toFun := fun w ↦ (take a (by omega) w, subword a b (by omega) w)
        invFun := fun p u ↦
          if h : u.val < a then p.1 ⟨u.val, h⟩ else p.2 ⟨u.val - a, by omega⟩
        left_inv := (splitWordEquiv a b hab).left_inv
        right_inv := (splitWordEquiv a b hab).right_inv } := rfl

/-- Applying `Fin.splitWordEquiv a b hab` to `w` yields `(Fin.take a _ w, Fin.subword a b _ w)`. -/
@[simp, grind =] lemma splitWordEquiv_apply (a b : ℕ) {m : ℕ} (hab : a + b = m) (w : Fin m → α) :
    splitWordEquiv a b hab w = (take a (by omega) w, subword a b (by omega) w) := rfl

/-- Evaluating `(Fin.splitWordEquiv a b hab).symm p` at `u : Fin m` selects `p.1` when `u.val < a`
and `p.2` at `u.val - a` otherwise. -/
@[simp, grind =] lemma splitWordEquiv_symm_apply (a b : ℕ) {m : ℕ} (hab : a + b = m)
    (p : (Fin a → α) × (Fin b → α)) (u : Fin m) :
    (splitWordEquiv a b hab).symm p u =
      if h : u.val < a then p.1 ⟨u.val, h⟩ else p.2 ⟨u.val - a, by omega⟩ := rfl
end Subword
end Fin

/-! ### 2. Fixed-level coordinate tensors -/

/-- A fixed-level coordinate `j`-tensor over scalar type `R` and alphabet `ι` assigns an entry in
`R` to each length-`j` word `Fin j → ι`. -/
abbrev LevelTensor (R : Type*) (ι : Type*) (j : ℕ) : Type _ := (Fin j → ι) → R

namespace LevelTensor
section LowLevelEquiv
/-- Canonical `R`-linear isomorphism identifying level-`0` coordinate tensors with scalars via
evaluation at the empty word `Fin.elim0`. -/
def zeroEquiv (R : Type*) [Semiring R] (ι : Type*) : LevelTensor R ι 0 ≃ₗ[R] R where
  toFun C := C Fin.elim0
  invFun r _ := r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv C := funext fun w ↦ congrArg C (Subsingleton.elim Fin.elim0 w)
  right_inv _ := rfl

/-- Definitional unfolding of `LevelTensor.zeroEquiv R ι`. -/
lemma zeroEquiv_def (R : Type*) [Semiring R] (ι : Type*) :
    zeroEquiv R ι =
      { toFun := fun C ↦ C Fin.elim0, invFun := fun r _ ↦ r, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, left_inv := (zeroEquiv R ι).left_inv,
        right_inv := fun _ ↦ rfl } := rfl

/-- Canonical `R`-linear isomorphism identifying level-`1` coordinate tensors with `ι → R`. -/
def oneEquiv (R : Type*) [Semiring R] (ι : Type*) : LevelTensor R ι 1 ≃ₗ[R] (ι → R) where
  toFun C i := C (fun _ ↦ i)
  invFun v w := v (w 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv C := funext fun w ↦ congrArg C (funext fun u ↦ congrArg w (Subsingleton.elim 0 u))
  right_inv _ := rfl

/-- Definitional unfolding of `LevelTensor.oneEquiv R ι`. -/
lemma oneEquiv_def (R : Type*) [Semiring R] (ι : Type*) :
    oneEquiv R ι =
      { toFun := fun C i ↦ C (fun _ ↦ i), invFun := fun v w ↦ v (w 0), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, left_inv := (oneEquiv R ι).left_inv,
        right_inv := fun _ ↦ rfl } := rfl

/-- Canonical `R`-linear isomorphism identifying level-`2` coordinate tensors with square matrices
`Matrix ι ι R`. -/
def twoEquivMatrix (R : Type*) [Semiring R] (ι : Type*) :
    LevelTensor R ι 2 ≃ₗ[R] Matrix ι ι R where
  toFun C := Matrix.of (fun i₁ i₂ ↦ C ![i₁, i₂])
  invFun M w := M (w 0) (w 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv C := funext fun w ↦ congrArg C (funext fun u ↦ by fin_cases u <;> rfl)
  right_inv _ := by ext; rfl

/-- Definitional unfolding of `LevelTensor.twoEquivMatrix R ι`. -/
lemma twoEquivMatrix_def (R : Type*) [Semiring R] (ι : Type*) :
    twoEquivMatrix R ι =
      { toFun := fun C ↦ Matrix.of (fun i₁ i₂ ↦ C ![i₁, i₂]), invFun := fun M w ↦ M (w 0) (w 1),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := (twoEquivMatrix R ι).left_inv,
        right_inv := (twoEquivMatrix R ι).right_inv } := rfl

variable {R : Type*} [Semiring R] {ι : Type*}

/-- Applying `LevelTensor.zeroEquiv R ι` to `C` evaluates `C` at `Fin.elim0`. -/
@[simp, grind =] lemma zeroEquiv_apply (C : LevelTensor R ι 0) :
    zeroEquiv R ι C = C Fin.elim0 := rfl

/-- Applying `(LevelTensor.zeroEquiv R ι).symm` to `r` yields the constant level-`0` tensor `r`. -/
@[simp, grind =] lemma zeroEquiv_symm_apply (r : R) (w : Fin 0 → ι) :
    (zeroEquiv R ι).symm r w = r := rfl

/-- Applying `LevelTensor.oneEquiv R ι` to `C` at `i` evaluates `C` at `fun _ ↦ i`. -/
@[simp, grind =] lemma oneEquiv_apply (C : LevelTensor R ι 1) (i : ι) :
    oneEquiv R ι C i = C (fun _ ↦ i) := rfl

/-- Applying `(LevelTensor.oneEquiv R ι).symm` to `v` at `w` evaluates `v (w 0)`. -/
@[simp, grind =] lemma oneEquiv_symm_apply (v : ι → R) (w : Fin 1 → ι) :
    (oneEquiv R ι).symm v w = v (w 0) := rfl

/-- The `(i₁, i₂)` entry of `LevelTensor.twoEquivMatrix R ι C` is `C ![i₁, i₂]`. -/
@[simp, grind =] lemma twoEquivMatrix_apply (C : LevelTensor R ι 2) (i₁ i₂ : ι) :
    twoEquivMatrix R ι C i₁ i₂ = C ![i₁, i₂] := rfl

/-- Applying `(LevelTensor.twoEquivMatrix R ι).symm` to `M` at `w` yields `M (w 0) (w 1)`. -/
@[simp, grind =] lemma twoEquivMatrix_symm_apply (M : Matrix ι ι R) (w : Fin 2 → ι) :
    (twoEquivMatrix R ι).symm M w = M (w 0) (w 1) := rfl
end LowLevelEquiv
section Antipode
/-- Signed word-reversal involution `w ↦ (-1)^j * C (w ∘ Fin.rev)` on level-`j` coordinate
tensors. -/
def antipode {R ι : Type*} [Ring R] (j : ℕ) (C : LevelTensor R ι j) : LevelTensor R ι j :=
  fun w ↦ (-1 : R) ^ j * C (w ∘ Fin.rev)

/-- Definitional unfolding of `LevelTensor.antipode j C`. -/
lemma antipode_def {R ι : Type*} [Ring R] (j : ℕ) (C : LevelTensor R ι j) :
    antipode j C = fun w ↦ (-1 : R) ^ j * C (w ∘ Fin.rev) := rfl

/-- Evaluating `LevelTensor.antipode j C` at `w` gives `(-1 : R) ^ j * C (w ∘ Fin.rev)`. -/
@[simp, grind =] lemma antipode_apply {R ι : Type*} [Ring R] (j : ℕ) (C : LevelTensor R ι j)
    (w : Fin j → ι) : antipode j C w = (-1 : R) ^ j * C (w ∘ Fin.rev) := rfl

/-- `LevelTensor.antipode j` sends the zero tensor to zero. -/
@[simp] theorem antipode_zero {R ι : Type*} [Ring R] (j : ℕ) :
    antipode j (0 : LevelTensor R ι j) = 0 := by ext w; simp

/-- `LevelTensor.antipode j` preserves addition. -/
@[simp] theorem antipode_add {R ι : Type*} [Ring R] (j : ℕ) (C₁ C₂ : LevelTensor R ι j) :
    antipode j (C₁ + C₂) = antipode j C₁ + antipode j C₂ := by ext w; simp [mul_add]

/-- `LevelTensor.antipode j` commutes with negation. -/
@[simp] theorem antipode_neg {R ι : Type*} [Ring R] (j : ℕ) (C : LevelTensor R ι j) :
    antipode j (-C) = -antipode j C := by ext w; simp

/-- `LevelTensor.antipode j` is an involution. -/
@[simp] theorem antipode_antipode {R ι : Type*} [Ring R] (j : ℕ) (C : LevelTensor R ι j) :
    antipode j (antipode j C) = C := by
  ext w
  have hrev : (w ∘ Fin.rev) ∘ Fin.rev = w := funext fun u ↦ by simp
  simp [antipode_apply, hrev, ← mul_assoc, ← pow_add, ← two_mul]

/-- Over a commutative ring, `LevelTensor.antipode j` commutes with scalar multiplication. -/
@[simp] theorem antipode_smul {R ι : Type*} [CommRing R] (j : ℕ) (c : R) (C : LevelTensor R ι j) :
    antipode j (c • C) = c • antipode j C := by
  ext w
  simp only [antipode_apply, Pi.smul_apply, smul_eq_mul]
  ring
end Antipode
end LevelTensor

/-! ### 3. The $k$-truncated coordinate tensor algebra -/

/-- Element of the $k$-truncated coordinate tensor algebra $\bigoplus_{j=0}^k (R^\iota)^{\otimes j}$
represented by its family `coeff j` of level-`j` coordinate tensors for `j : Fin (k + 1)`. -/
@[ext]
structure TruncatedTensor (R : Type*) (ι : Type*) (k : ℕ) where
  /-- Coordinate tensor at level `j ∈ {0, ..., k}`. -/
  coeff : (j : Fin (k + 1)) → LevelTensor R ι j.val

namespace TruncatedTensor
section Congruence
variable {R ι : Type*} {k : ℕ}
/-- Congruence rule for `TruncatedTensor.coeff` across equal level values and pointwise equal
words. -/
lemma coeff_congr (C : TruncatedTensor R ι k) {j₁ j₂ : Fin (k + 1)} (hj : j₁.val = j₂.val)
    {w₁ : Fin j₁.val → ι} {w₂ : Fin j₂.val → ι}
    (hw : ∀ (i : ℕ) (h₁ : i < j₁.val) (h₂ : i < j₂.val), w₁ ⟨i, h₁⟩ = w₂ ⟨i, h₂⟩) :
    C.coeff j₁ w₁ = C.coeff j₂ w₂ := by
  have hj' : j₁ = j₂ := Fin.ext hj
  subst hj'
  exact congrArg (C.coeff j₁) (funext fun ⟨i, hi⟩ ↦ hw i hi hi)
end Congruence
/-! #### Algebraic instances and coordinate simp API -/
section AdditiveAndModule
variable {R ι : Type*} {k : ℕ}
/-- Zero truncated tensor with all word coordinates equal to `0`. -/
instance [Zero R] : Zero (TruncatedTensor R ι k) := ⟨⟨fun _ _ ↦ 0⟩⟩

/-- Default `0` inhabitant on `TruncatedTensor R ι k`. -/
instance [Zero R] : Inhabited (TruncatedTensor R ι k) := ⟨0⟩

/-- Coordinatewise addition on `TruncatedTensor R ι k`. -/
instance [Add R] : Add (TruncatedTensor R ι k) := ⟨fun X Y ↦ ⟨fun j w ↦ X.coeff j w + Y.coeff j w⟩⟩

/-- Coordinatewise scalar action on `TruncatedTensor R ι k`. -/
instance {M : Type*} [SMul M R] : SMul M (TruncatedTensor R ι k) :=
  ⟨fun m X ↦ ⟨fun j w ↦ m • X.coeff j w⟩⟩

/-- Every coordinate of `0 : TruncatedTensor R ι k` equals `0`. -/
@[simp, grind =] lemma coeff_zero [Zero R] (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (0 : TruncatedTensor R ι k).coeff j w = 0 := rfl

/-- Coordinates of `X + Y` are the coordinatewise sums `X.coeff j w + Y.coeff j w`. -/
@[simp, grind =] lemma coeff_add [Add R] (X Y : TruncatedTensor R ι k) (j : Fin (k + 1))
    (w : Fin j.val → ι) : (X + Y).coeff j w = X.coeff j w + Y.coeff j w := rfl

/-- Coordinates of `m • X` are the coordinatewise scalar multiples `m • X.coeff j w`. -/
@[simp, grind =] lemma coeff_smul {M : Type*} [SMul M R] (m : M) (X : TruncatedTensor R ι k)
    (j : Fin (k + 1)) (w : Fin j.val → ι) : (m • X).coeff j w = m • X.coeff j w := rfl

/-- Coordinatewise additive commutative monoid structure on `TruncatedTensor R ι k`. -/
instance [AddCommMonoid R] : AddCommMonoid (TruncatedTensor R ι k) where
  add_assoc X Y Z := by ext j w; exact add_assoc _ _ _
  zero_add X := by ext j w; exact zero_add _
  add_zero X := by ext j w; exact add_zero _
  add_comm X Y := by ext j w; exact add_comm _ _
  nsmul n X := ⟨fun j w ↦ n • X.coeff j w⟩
  nsmul_zero X := by ext j w; exact zero_nsmul _
  nsmul_succ n X := by ext j w; exact succ_nsmul _ _

/-- Coordinatewise negation on `TruncatedTensor R ι k`. -/
instance [Neg R] : Neg (TruncatedTensor R ι k) := ⟨fun X ↦ ⟨fun j w ↦ -X.coeff j w⟩⟩

/-- Coordinatewise subtraction on `TruncatedTensor R ι k`. -/
instance [Sub R] : Sub (TruncatedTensor R ι k) := ⟨fun X Y ↦ ⟨fun j w ↦ X.coeff j w - Y.coeff j w⟩⟩

/-- Coordinates of `-X` are the negated coordinates `-X.coeff j w`. -/
@[simp, grind =] lemma coeff_neg [Neg R] (X : TruncatedTensor R ι k) (j : Fin (k + 1))
    (w : Fin j.val → ι) : (-X).coeff j w = -X.coeff j w := rfl

/-- Coordinates of `X - Y` are the coordinatewise differences `X.coeff j w - Y.coeff j w`. -/
@[simp, grind =] lemma coeff_sub [Sub R] (X Y : TruncatedTensor R ι k) (j : Fin (k + 1))
    (w : Fin j.val → ι) : (X - Y).coeff j w = X.coeff j w - Y.coeff j w := rfl

/-- Coordinatewise additive commutative group structure on `TruncatedTensor R ι k`. -/
instance [AddCommGroup R] : AddCommGroup (TruncatedTensor R ι k) where
  sub_eq_add_neg X Y := by ext j w; exact sub_eq_add_neg _ _
  zsmul z X := ⟨fun j w ↦ z • X.coeff j w⟩
  zsmul_zero' X := by ext j w; exact zero_zsmul _
  zsmul_succ' n X := by ext j w; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n X := by ext j w; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel X := by ext j w; exact neg_add_cancel _

/-- Coordinatewise distributive multiplicative action on `TruncatedTensor R ι k`. -/
instance {M : Type*} [Monoid M] [AddCommMonoid R] [DistribMulAction M R] :
    DistribMulAction M (TruncatedTensor R ι k) where
  one_smul X := by ext j w; exact one_smul M _
  mul_smul a b X := by ext j w; exact mul_smul a b _
  smul_zero a := by ext j w; exact smul_zero a
  smul_add a X Y := by ext j w; exact smul_add a _ _

/-- Coordinatewise `S`-module structure on `TruncatedTensor R ι k`. -/
instance {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (TruncatedTensor R ι k) where
  add_smul a b X := by ext j w; exact add_smul a b _
  zero_smul X := by ext j w; exact zero_smul S _

/-- Commuting scalar actions lift coordinatewise to `TruncatedTensor R ι k`. -/
instance {M N : Type*} [SMul M R] [SMul N R] [SMulCommClass M N R] :
    SMulCommClass M N (TruncatedTensor R ι k) where
  smul_comm m n X := by ext j w; exact smul_comm m n _

/-- Scalar towers lift coordinatewise to `TruncatedTensor R ι k`. -/
instance {M N : Type*} [SMul M N] [SMul M R] [SMul N R] [IsScalarTower M N R] :
    IsScalarTower M N (TruncatedTensor R ι k) where
  smul_assoc m n X := by ext j w; exact smul_assoc m n _
end AdditiveAndModule
section MultiplicativeAndAlgebra
variable {R ι : Type*} {k : ℕ}
/-- Multiplicative identity in `TruncatedTensor R ι k`, equal to `1` at level `0` and `0` at all
positive levels. -/
instance [Zero R] [One R] : One (TruncatedTensor R ι k) := ⟨⟨fun j _ ↦ if j.val = 0 then 1 else 0⟩⟩

/-- Natural-number cast into level `0` of `TruncatedTensor R ι k`. -/
instance [Zero R] [NatCast R] : NatCast (TruncatedTensor R ι k) :=
  ⟨fun n ↦ ⟨fun j _ ↦ if j.val = 0 then (n : R) else 0⟩⟩

/-- Integer cast into level `0` of `TruncatedTensor R ι k`. -/
instance [Zero R] [IntCast R] : IntCast (TruncatedTensor R ι k) :=
  ⟨fun z ↦ ⟨fun j _ ↦ if j.val = 0 then (z : R) else 0⟩⟩

/-- Word-deconcatenation multiplication on `TruncatedTensor R ι k`. -/
instance [Semiring R] : Mul (TruncatedTensor R ι k) :=
  ⟨fun X Y ↦
    ⟨fun j w ↦ ∑ a : Fin (j.val + 1),
      X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w) *
        Y.coeff ⟨j.val - a.val, by omega⟩ (Fin.subword a.val (j.val - a.val) (by omega) w)⟩⟩

/-- Level-`j` coordinate of `1 : TruncatedTensor R ι k`, equal to `1` at `j = 0` and `0`
otherwise. -/
@[simp, grind =] lemma coeff_one [Zero R] [One R] (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (1 : TruncatedTensor R ι k).coeff j w = if j.val = 0 then 1 else 0 := rfl

/-- Level-`j` coordinate of `(n : TruncatedTensor R ι k)`, equal to `(n : R)` at `j = 0` and `0`
otherwise. -/
@[simp, grind =] lemma coeff_natCast [Zero R] [NatCast R] (n : ℕ) (j : Fin (k + 1))
    (w : Fin j.val → ι) :
    (n : TruncatedTensor R ι k).coeff j w = if j.val = 0 then (n : R) else 0 := rfl

/-- Level-`j` coordinate of `(z : TruncatedTensor R ι k)`, equal to `(z : R)` at `j = 0` and `0`
otherwise. -/
@[simp, grind =] lemma coeff_intCast [Zero R] [IntCast R] (z : ℤ) (j : Fin (k + 1))
    (w : Fin j.val → ι) :
    (z : TruncatedTensor R ι k).coeff j w = if j.val = 0 then (z : R) else 0 := rfl

/-- Level-`j` coordinate of the deconcatenation product `X * Y` at word `w`. -/
@[simp, grind =] lemma coeff_mul [Semiring R] (X Y : TruncatedTensor R ι k) (j : Fin (k + 1))
    (w : Fin j.val → ι) :
    (X * Y).coeff j w = ∑ a : Fin (j.val + 1),
      X.coeff ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w) *
        Y.coeff ⟨j.val - a.val, by omega⟩ (Fin.subword a.val (j.val - a.val) (by omega) w) := rfl

/-- Associative unital semiring structure on `TruncatedTensor R ι k` under deconcatenation
multiplication. -/
instance [Semiring R] : Semiring (TruncatedTensor R ι k) where
  left_distrib X Y Z := by ext j w; simp [coeff_mul, mul_add, Finset.sum_add_distrib]
  right_distrib X Y Z := by ext j w; simp [coeff_mul, add_mul, Finset.sum_add_distrib]
  zero_mul X := by ext j w; simp [coeff_mul]
  mul_zero X := by ext j w; simp [coeff_mul]
  mul_assoc X Y Z := by
    ext j w
    simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ ⟨⟨p.2.val, by omega⟩, ⟨p.1.val - p.2.val, by dsimp; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun p₁ _ p₂ _ h ↦ ?_) (fun q _ ↦ ?_) (fun p _ ↦ ?_)
    · rcases p₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩; rcases p₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      have h1 : b₁ = b₂ := congrArg (fun s ↦ s.1.val) h
      have h2 : a₁ - b₁ = a₂ - b₂ := congrArg (fun s ↦ s.2.val) h
      have hab : a₁ = a₂ := by dsimp at hb₁ hb₂; omega
      subst hab h1; rfl
    · rcases q with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; dsimp at hb
      exact ⟨⟨⟨a + b, by omega⟩, ⟨a, by dsimp; omega⟩⟩, Finset.mem_univ _,
        Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by dsimp; omega)))⟩
    · rcases p with ⟨⟨ab, hab⟩, ⟨a, ha⟩⟩; dsimp at ha ⊢
      rw [mul_assoc, Fin.subword_take, Fin.take_subword]; congr 2
      exact coeff_congr Z (by dsimp; omega) fun _ _ _ ↦
        congrArg w (Fin.ext (by dsimp; omega))
  one_mul X := by
    ext j w; rw [coeff_mul, Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ j.val⟩
      (fun b hb ↦ by simp [show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)]), coeff_one]; simp
  mul_one X := by
    ext j w; rw [coeff_mul, Fintype.sum_eq_single (Fin.last j.val) fun b hb ↦ by
      simp [Nat.sub_ne_zero_of_lt
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (Fin.val_ne_of_ne hb))]]
    simp [Fin.take_eq_self]
  natCast_zero := by ext j w; by_cases hj : j = 0 <;> simp [hj]
  natCast_succ n := by ext j w; by_cases hj : j = 0 <;> simp [hj]

/-- Left scalar multiplication associates with truncated tensor multiplication over any semiring
`R`. -/
instance {M : Type*} [Semiring R] [DistribSMul M R] [IsScalarTower M R R] :
    IsScalarTower M (TruncatedTensor R ι k) (TruncatedTensor R ι k) where
  smul_assoc c X Y := by ext j w; simp [coeff_mul, Finset.smul_sum, smul_mul_assoc]

/-- Associative unital ring structure on `TruncatedTensor R ι k` over a ring `R`. -/
instance [Ring R] : Ring (TruncatedTensor R ι k) where
  intCast_ofNat n := by ext j w; by_cases hj : j = 0 <;> simp [hj]
  intCast_negSucc n := by ext j w; by_cases hj : j = 0 <;> simp [Int.negSucc_eq, hj]

/-- `R`-algebra structure on `TruncatedTensor R ι k` over a commutative semiring `R`, embedding
scalars into level `0`. -/
instance [CommSemiring R] : Algebra R (TruncatedTensor R ι k) where
  algebraMap :=
    { toFun r := ⟨fun j _ ↦ if j.val = 0 then r else 0⟩
      map_one' := rfl
      map_mul' a b := by
        ext j w; rw [coeff_mul]; dsimp only
        by_cases hj : j.val = 0
        · rw [Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ j.val⟩
            (fun c hc ↦ by have : c.val ≠ 0 := fun h ↦ hc (Fin.ext h); omega)]; simp [hj]
        · simp only [hj, ↓reduceIte]; symm
          exact Finset.sum_eq_zero fun c _ ↦ by by_cases hc : c.val = 0 <;> simp [hc, hj]
      map_zero' := by ext j w; simp
      map_add' a b := by
        ext j w; by_cases hj : j.val = 0 <;> simp only [coeff_add, hj, ↓reduceIte, add_zero] }
  commutes' r X := by
    ext j w
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mul]
    rw [Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ j.val⟩
        (fun b hb ↦ by simp [show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)]),
      Fintype.sum_eq_single (Fin.last j.val) fun b hb ↦ by
        simp [Nat.sub_ne_zero_of_lt
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) (Fin.val_ne_of_ne hb))]]
    simp [Fin.take_eq_self, mul_comm]
  smul_def' r X := by
    ext j w
    simp only [coeff_smul, smul_eq_mul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_mul]
    rw [Fintype.sum_eq_single ⟨0, Nat.zero_lt_succ j.val⟩
      (fun b hb ↦ by simp [show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)])]
    simp

/-- Level-`j` coordinate of `algebraMap R (TruncatedTensor R ι k) r`, equal to `r` at `j = 0` and
`0` otherwise. -/
@[simp, grind =] lemma coeff_algebraMap [CommSemiring R] (r : R) (j : Fin (k + 1))
    (w : Fin j.val → ι) :
    (algebraMap R (TruncatedTensor R ι k) r).coeff j w = if j.val = 0 then r else 0 := rfl

/-- Over any nontrivial scalar carrier `R`, `TruncatedTensor R ι k` is nontrivial via its level-`0`
empty-word coordinate. -/
instance [Nontrivial R] : Nontrivial (TruncatedTensor R ι k) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne R
  exact ⟨⟨fun _ _ ↦ x⟩, ⟨fun _ _ ↦ y⟩,
    fun h ↦ hxy (congrArg (fun C ↦ C.coeff ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0) h)⟩
end MultiplicativeAndAlgebra
/-! #### Scalar augmentation and level projections -/
section Projections
variable {R ι : Type*} {k : ℕ}
/-- Scalar augmentation extracting the level-`0` empty-word coordinate `C.coeff 0 Fin.elim0`. -/
def levelZero (C : TruncatedTensor R ι k) : R := C.coeff ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0

/-- Definitional unfolding of `TruncatedTensor.levelZero C`. -/
lemma levelZero_def (C : TruncatedTensor R ι k) :
    C.levelZero = C.coeff ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 := rfl

/-- `levelZero` of `TruncatedTensor.mk c` evaluates `c 0` at `Fin.elim0`. -/
@[simp, grind =] lemma levelZero_mk (c : (j : Fin (k + 1)) → LevelTensor R ι j.val) :
    (TruncatedTensor.mk c).levelZero = c ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0 := rfl

/-- The level-`0` scalar augmentation of `0 : TruncatedTensor R ι k` is `0`. -/
@[simp, grind =] lemma levelZero_zero [Zero R] : (0 : TruncatedTensor R ι k).levelZero = 0 := rfl

/-- The level-`0` scalar augmentation of `1 : TruncatedTensor R ι k` is `1`. -/
@[simp, grind =] lemma levelZero_one [Zero R] [One R] :
    (1 : TruncatedTensor R ι k).levelZero = 1 := rfl

/-- `TruncatedTensor.levelZero` preserves addition. -/
@[simp, grind =] lemma levelZero_add [Add R] (X Y : TruncatedTensor R ι k) :
    (X + Y).levelZero = X.levelZero + Y.levelZero := rfl

/-- `TruncatedTensor.levelZero` commutes with negation. -/
@[simp, grind =] lemma levelZero_neg [Neg R] (X : TruncatedTensor R ι k) :
    (-X).levelZero = -X.levelZero := rfl

/-- `TruncatedTensor.levelZero` preserves subtraction. -/
@[simp, grind =] lemma levelZero_sub [Sub R] (X Y : TruncatedTensor R ι k) :
    (X - Y).levelZero = X.levelZero - Y.levelZero := rfl

/-- `TruncatedTensor.levelZero` commutes with scalar multiplication. -/
@[simp, grind =] lemma levelZero_smul {M : Type*} [SMul M R] (m : M) (X : TruncatedTensor R ι k) :
    (m • X).levelZero = m • X.levelZero := rfl

/-- `TruncatedTensor.levelZero` is multiplicative on `TruncatedTensor R ι k`. -/
@[simp, grind =] lemma levelZero_mul [Semiring R] (X Y : TruncatedTensor R ι k) :
    (X * Y).levelZero = X.levelZero * Y.levelZero := by
  simp only [levelZero, coeff_mul]
  refine (Finset.sum_eq_single (0 : Fin 1) (fun b _ hb ↦ absurd (Subsingleton.elim b 0) hb)
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
  simp only [Fin.val_zero, Nat.sub_zero]
  exact congrArg₂ (· * ·)
    (congrArg _ (Subsingleton.elim _ _)) (congrArg _ (Subsingleton.elim _ _))

/-- `TruncatedTensor.levelZero` recovers `r` from `algebraMap R (TruncatedTensor R ι k) r`. -/
@[simp, grind =] lemma levelZero_algebraMap [CommSemiring R] (r : R) :
    (algebraMap R (TruncatedTensor R ι k) r).levelZero = r := rfl

/-- Level-`0` augmentation bundled as a ring homomorphism `TruncatedTensor R ι k →+* R`. -/
def levelZeroRingHom [Semiring R] : TruncatedTensor R ι k →+* R where
  toFun := levelZero
  map_one' := levelZero_one
  map_mul' := levelZero_mul
  map_zero' := levelZero_zero
  map_add' := levelZero_add

/-- Definitional unfolding of `TruncatedTensor.levelZeroRingHom`. -/
lemma levelZeroRingHom_def [Semiring R] :
    (levelZeroRingHom : TruncatedTensor R ι k →+* R) =
      { toFun := levelZero, map_one' := levelZero_one, map_mul' := levelZero_mul,
        map_zero' := levelZero_zero, map_add' := levelZero_add } := rfl

/-- Applying `TruncatedTensor.levelZeroRingHom` to `C` yields `C.levelZero`. -/
@[simp, grind =] lemma levelZeroRingHom_apply [Semiring R] (C : TruncatedTensor R ι k) :
    levelZeroRingHom C = C.levelZero := rfl

/-- Level-`0` augmentation bundled as an `R`-algebra homomorphism
`TruncatedTensor R ι k →ₐ[R] R`. -/
def levelZeroAlgHom [CommSemiring R] : TruncatedTensor R ι k →ₐ[R] R where
  __ := levelZeroRingHom
  commutes' r := levelZero_algebraMap (ι := ι) (k := k) r

/-- Definitional unfolding of `TruncatedTensor.levelZeroAlgHom`. -/
lemma levelZeroAlgHom_def [CommSemiring R] :
    (levelZeroAlgHom : TruncatedTensor R ι k →ₐ[R] R) =
      { levelZeroRingHom with commutes' := fun r ↦ levelZero_algebraMap (ι := ι) (k := k) r } := rfl

/-- Applying `TruncatedTensor.levelZeroAlgHom` to `C` yields `C.levelZero`. -/
@[simp, grind =] lemma levelZeroAlgHom_apply [CommSemiring R] (C : TruncatedTensor R ι k) :
    levelZeroAlgHom C = C.levelZero := rfl

/-- `R`-linear projection onto the level-`j` coordinate tensor component. -/
def levelProjLinearMap (R : Type*) [Semiring R] (ι : Type*) (k : ℕ) (j : Fin (k + 1)) :
    TruncatedTensor R ι k →ₗ[R] LevelTensor R ι j.val where
  toFun C := C.coeff j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `TruncatedTensor.levelProjLinearMap R ι k j`. -/
lemma levelProjLinearMap_def (R : Type*) [Semiring R] (ι : Type*) (k : ℕ) (j : Fin (k + 1)) :
    levelProjLinearMap R ι k j =
      { toFun := fun C ↦ C.coeff j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

/-- Applying `TruncatedTensor.levelProjLinearMap R ι k j` to `C` yields `C.coeff j`. -/
@[simp, grind =] lemma levelProjLinearMap_apply [Semiring R] (j : Fin (k + 1))
    (C : TruncatedTensor R ι k) : levelProjLinearMap R ι k j C = C.coeff j := rfl

private lemma coeff_zero_eq_levelZero (C : TruncatedTensor R ι k) (w : Fin 0 → ι) :
    C.coeff ⟨0, Nat.zero_lt_succ k⟩ w = C.levelZero :=
  congrArg (C.coeff ⟨0, Nat.zero_lt_succ k⟩) (Subsingleton.elim w Fin.elim0)

/-- Level-`1` coordinate of a product `X * Y` of level-`0`-normalized truncated tensors. -/
theorem coeff_mul_level_one [Semiring R] {X Y : TruncatedTensor R ι k}
    (hk : 1 ≤ k) (hX : X.levelZero = 1) (hY : Y.levelZero = 1) (w : Fin 1 → ι) :
    (X * Y).coeff ⟨1, Nat.lt_succ_of_le hk⟩ w =
      Y.coeff ⟨1, Nat.lt_succ_of_le hk⟩ w + X.coeff ⟨1, Nat.lt_succ_of_le hk⟩ w := by
  rw [coeff_mul, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.subword_zero_left, Fin.val_one, Nat.reduceSub,
    Fin.take_eq_self, coeff_zero_eq_levelZero, hX, hY, one_mul, mul_one]

/-- Level-`2` coordinate of a product `X * Y` of level-`0`-normalized truncated tensors. -/
theorem coeff_mul_level_two [Semiring R] {X Y : TruncatedTensor R ι k}
    (hk : 2 ≤ k) (hX : X.levelZero = 1) (hY : Y.levelZero = 1) (w : Fin 2 → ι) :
    (X * Y).coeff ⟨2, Nat.lt_succ_of_le hk⟩ w =
      Y.coeff ⟨2, Nat.lt_succ_of_le hk⟩ w +
        X.coeff ⟨1, by omega⟩ (Fin.take 1 (by omega) w) *
          Y.coeff ⟨1, by omega⟩ (Fin.subword 1 1 (by omega) w) +
        X.coeff ⟨2, Nat.lt_succ_of_le hk⟩ w := by
  rw [coeff_mul, Fin.sum_univ_three]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.subword_zero_left, Fin.val_one, Fin.val_two,
    Nat.reduceSub, Fin.take_eq_self, coeff_zero_eq_levelZero, hX, hY, one_mul, mul_one]

/-- Level-`3` coordinate of a product `X * Y` of level-`0`-normalized truncated tensors. -/
theorem coeff_mul_level_three [Semiring R] {X Y : TruncatedTensor R ι k}
    (hk : 3 ≤ k) (hX : X.levelZero = 1) (hY : Y.levelZero = 1) (w : Fin 3 → ι) :
    (X * Y).coeff ⟨3, Nat.lt_succ_of_le hk⟩ w =
      Y.coeff ⟨3, Nat.lt_succ_of_le hk⟩ w +
        X.coeff ⟨1, by omega⟩ (Fin.take 1 (by omega) w) *
          Y.coeff ⟨2, by omega⟩ (Fin.subword 1 2 (by omega) w) +
        X.coeff ⟨2, by omega⟩ (Fin.take 2 (by omega) w) *
          Y.coeff ⟨1, by omega⟩ (Fin.subword 2 1 (by omega) w) +
        X.coeff ⟨3, Nat.lt_succ_of_le hk⟩ w := by
  rw [coeff_mul, Fin.sum_univ_castSucc, Fin.sum_univ_three]
  simp only [Fin.val_castSucc, Fin.val_zero, Nat.sub_zero, Fin.subword_zero_left, Fin.val_one,
    Fin.val_two, Fin.val_last, Nat.reduceSub, Fin.take_eq_self, coeff_zero_eq_levelZero, hX, hY,
    one_mul, mul_one]
end Projections
/-! #### Iterated truncated multiplication -/
section IteratedMul
variable {R ι : Type*} [Semiring R] {k : ℕ}
/-- Left-associated `n`-fold product `S 0 * S 1 * ⋯ * S (n - 1)` in `TruncatedTensor R ι k`. -/
def iteratedMul : (n : ℕ) → (Fin n → TruncatedTensor R ι k) → TruncatedTensor R ι k
  | 0, _ => 1
  | 1, S => S 0
  | n + 2, S => iteratedMul (n + 1) (fun i ↦ S i.castSucc) * S (Fin.last (n + 1))

/-- The empty `0`-fold iterated product equals `1`. -/
@[simp, grind =] lemma iteratedMul_zero (S : Fin 0 → TruncatedTensor R ι k) :
    iteratedMul 0 S = 1 := rfl

/-- The `1`-fold iterated product equals its unique factor `S 0`. -/
@[simp, grind =] lemma iteratedMul_one (S : Fin 1 → TruncatedTensor R ι k) :
    iteratedMul 1 S = S 0 := rfl

/-- Recursive step of `TruncatedTensor.iteratedMul` for `n + 2` factors. -/
@[simp, grind =] lemma iteratedMul_succ_succ (n : ℕ) (S : Fin (n + 2) → TruncatedTensor R ι k) :
    iteratedMul (n + 2) S =
      iteratedMul (n + 1) (fun i ↦ S i.castSucc) * S (Fin.last (n + 1)) := rfl

/-- On two factors, `TruncatedTensor.iteratedMul` coincides with binary multiplication. -/
theorem iteratedMul_two (S : Fin 2 → TruncatedTensor R ι k) :
    iteratedMul 2 S = S 0 * S 1 := rfl

/-- `TruncatedTensor.iteratedMul n S` coincides with the list product `(List.ofFn S).prod`. -/
theorem iteratedMul_eq_list_prod (n : ℕ) (S : Fin n → TruncatedTensor R ι k) :
    iteratedMul n S = (List.ofFn S).prod := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [List.ofFn_succ' (f := S), List.concat_eq_append, List.prod_append, List.prod_singleton,
      iteratedMul_succ_succ, iteratedMul_eq_list_prod (n + 1)]
end IteratedMul
/-! #### Word basis and ambient rank -/
section WordBasis
/-- Sigma type of all words of length at most `k` over the alphabet `ι`, indexing the coordinates
of `TruncatedTensor R ι k`. -/
abbrev WordIndex (ι : Type*) (k : ℕ) : Type _ := Σ j : Fin (k + 1), (Fin j.val → ι)

/-- Total number of word coordinates of `TruncatedTensor R ι k` over a finite alphabet `ι`. -/
theorem card_wordIndex {ι : Type*} [Fintype ι] (k : ℕ) :
    Fintype.card (WordIndex ι k) = ∑ j ∈ Finset.range (k + 1), (Fintype.card ι) ^ j := by
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  simp

/-- `R`-linear isomorphism identifying `TruncatedTensor R ι k` with scalar functions on
`WordIndex ι k`. -/
def coeffLinearEquiv (R : Type*) [Semiring R] (ι : Type*) (k : ℕ) :
    TruncatedTensor R ι k ≃ₗ[R] (WordIndex ι k → R) where
  toFun C idx := C.coeff idx.1 idx.2
  invFun f := ⟨fun j w ↦ f ⟨j, w⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ ↦ rfl

/-- Definitional unfolding of `TruncatedTensor.coeffLinearEquiv R ι k`. -/
lemma coeffLinearEquiv_def (R : Type*) [Semiring R] (ι : Type*) (k : ℕ) :
    coeffLinearEquiv R ι k =
      { toFun := fun C idx ↦ C.coeff idx.1 idx.2, invFun := fun f ↦ ⟨fun j w ↦ f ⟨j, w⟩⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl,
        right_inv := (coeffLinearEquiv R ι k).right_inv } := rfl

/-- Applying `TruncatedTensor.coeffLinearEquiv R ι k` to `C` at `idx` extracts
`C.coeff idx.1 idx.2`. -/
@[simp, grind =] lemma coeffLinearEquiv_apply {R : Type*} [Semiring R] {ι : Type*} {k : ℕ}
    (C : TruncatedTensor R ι k) (idx : WordIndex ι k) :
    coeffLinearEquiv R ι k C idx = C.coeff idx.1 idx.2 := rfl

/-- Applying `(TruncatedTensor.coeffLinearEquiv R ι k).symm` to `f` builds
`⟨fun j w ↦ f ⟨j, w⟩⟩`. -/
@[simp, grind =] lemma coeffLinearEquiv_symm_apply {R : Type*} [Semiring R] {ι : Type*} {k : ℕ}
    (f : WordIndex ι k → R) :
    (coeffLinearEquiv R ι k).symm f = ⟨fun j w ↦ f ⟨j, w⟩⟩ := rfl

/-- Standard word basis of `TruncatedTensor R ι k` over a finite alphabet `ι`. -/
noncomputable def stdBasis (R : Type*) [Semiring R] (ι : Type*) [Fintype ι] (k : ℕ) :
    Module.Basis (WordIndex ι k) R (TruncatedTensor R ι k) :=
  Module.Basis.ofEquivFun (coeffLinearEquiv R ι k)

/-- Definitional unfolding of `TruncatedTensor.stdBasis R ι k`. -/
lemma stdBasis_def (R : Type*) [Semiring R] (ι : Type*) [Fintype ι] (k : ℕ) :
    stdBasis R ι k = Module.Basis.ofEquivFun (coeffLinearEquiv R ι k) := rfl

/-- The coordinate of `C` in the standard word basis `stdBasis R ι k` at `idx` is
`C.coeff idx.1 idx.2`. -/
@[simp, grind =] theorem repr_stdBasis_apply {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]
    {k : ℕ} (C : TruncatedTensor R ι k) (idx : WordIndex ι k) :
    (stdBasis R ι k).repr C idx = C.coeff idx.1 idx.2 := by simp [stdBasis]

/-- Over a finite alphabet `ι`, `TruncatedTensor R ι k` is a free `R`-module. -/
instance {R : Type*} [Semiring R] {ι : Type*} [Finite ι] {k : ℕ} :
    Module.Free R (TruncatedTensor R ι k) := by
  let _ := Fintype.ofFinite ι
  exact Module.Free.of_basis (stdBasis R ι k)

/-- Over a finite alphabet `ι`, `TruncatedTensor R ι k` is a finitely generated `R`-module. -/
instance {R : Type*} [Semiring R] {ι : Type*} [Finite ι] {k : ℕ} :
    Module.Finite R (TruncatedTensor R ι k) := by
  let _ := Fintype.ofFinite ι
  exact Module.Finite.of_basis (stdBasis R ι k)

/-- Ambient `R`-module `finrank` of `TruncatedTensor R ι k` over a finite alphabet `ι` when `R`
satisfies `StrongRankCondition`. -/
theorem finrank_eq (R : Type*) [Semiring R] [StrongRankCondition R] (ι : Type*) [Fintype ι]
    (k : ℕ) :
    Module.finrank R (TruncatedTensor R ι k) =
      ∑ j ∈ Finset.range (k + 1), (Fintype.card ι) ^ j := by
  rw [Module.finrank_eq_card_basis (stdBasis R ι k), card_wordIndex]
end WordBasis
/-! #### Functorial ring pushforward and homogeneous polynomial preservation -/
section MapAndHomogeneous
/-- Coordinatewise pushforward of `TruncatedTensor R ι k` along a ring homomorphism `φ : R →+* R'`,
bundled as a ring homomorphism. -/
def mapRingHom {R R' ι : Type*} {k : ℕ} [Semiring R] [Semiring R'] (φ : R →+* R') :
    TruncatedTensor R ι k →+* TruncatedTensor R' ι k where
  toFun S := ⟨fun j w ↦ φ (S.coeff j w)⟩
  map_one' := by ext j w; by_cases hj : j = 0 <;> simp [hj]
  map_mul' X Y := by ext j w; simp [coeff_mul, map_sum]
  map_zero' := by ext j w; simp
  map_add' X Y := by ext j w; simp

/-- Definitional unfolding of `TruncatedTensor.mapRingHom φ`. -/
lemma mapRingHom_def {R R' ι : Type*} {k : ℕ} [Semiring R] [Semiring R'] (φ : R →+* R') :
    (mapRingHom φ : TruncatedTensor R ι k →+* TruncatedTensor R' ι k) =
      { toFun := fun S ↦ ⟨fun j w ↦ φ (S.coeff j w)⟩, map_one' := (mapRingHom φ).map_one',
        map_mul' := (mapRingHom φ).map_mul', map_zero' := (mapRingHom φ).map_zero',
        map_add' := (mapRingHom φ).map_add' } := rfl

/-- Level-`j` coordinate of `TruncatedTensor.mapRingHom φ S` at `w` equals `φ (S.coeff j w)`. -/
@[simp, grind =] lemma coeff_mapRingHom {R R' ι : Type*} {k : ℕ} [Semiring R] [Semiring R']
    (φ : R →+* R') (S : TruncatedTensor R ι k) (j : Fin (k + 1)) (w : Fin j.val → ι) :
    (mapRingHom φ S).coeff j w = φ (S.coeff j w) := rfl

/-- `TruncatedTensor.mapRingHom φ` intertwines `levelZero` with `φ`. -/
@[simp, grind =] lemma levelZero_mapRingHom {R R' ι : Type*} {k : ℕ} [Semiring R] [Semiring R']
    (φ : R →+* R') (S : TruncatedTensor R ι k) :
    (mapRingHom φ S).levelZero = φ S.levelZero := rfl

/-- `TruncatedTensor.mapRingHom` sends `RingHom.id R` to `RingHom.id (TruncatedTensor R ι k)`. -/
@[simp] theorem mapRingHom_id {R ι : Type*} {k : ℕ} [Semiring R] :
    (mapRingHom (RingHom.id R) : TruncatedTensor R ι k →+* TruncatedTensor R ι k) =
      RingHom.id (TruncatedTensor R ι k) := by ext S j w; rfl

/-- Functoriality of `TruncatedTensor.mapRingHom` under composition of ring homomorphisms. -/
theorem mapRingHom_comp {R R' R'' ι : Type*} {k : ℕ} [Semiring R] [Semiring R'] [Semiring R'']
    (ψ : R' →+* R'') (φ : R →+* R') :
    (mapRingHom (ψ.comp φ) : TruncatedTensor R ι k →+* TruncatedTensor R'' ι k) =
      (mapRingHom ψ).comp (mapRingHom φ) := by ext S j w; rfl

/-- `TruncatedTensor.mapRingHom` commutes with `n`-fold iterated multiplication. -/
theorem mapRingHom_iteratedMul {R R' ι : Type*} {k : ℕ} [Semiring R] [Semiring R']
    (φ : R →+* R') (n : ℕ) (S : Fin n → TruncatedTensor R ι k) :
    mapRingHom φ (iteratedMul n S) = iteratedMul n (fun i ↦ mapRingHom φ (S i)) := by
  rw [iteratedMul_eq_list_prod, iteratedMul_eq_list_prod, map_list_prod, List.map_ofFn]
  rfl

/-- If every level-`m` coordinate of `S` and `T` in `TruncatedTensor (MvPolynomial σ R) ι k` is
homogeneous of total degree `m`, then every level-`m` coordinate of `S * T` is homogeneous of total
degree `m`. -/
theorem isHomogeneous_mul {σ R ι : Type*} [CommSemiring R] {k : ℕ}
    {S T : TruncatedTensor (MvPolynomial σ R) ι k}
    (hS : ∀ (m : Fin (k + 1)) (w : Fin m.val → ι), (S.coeff m w).IsHomogeneous m.val)
    (hT : ∀ (m : Fin (k + 1)) (w : Fin m.val → ι), (T.coeff m w).IsHomogeneous m.val)
    (m : Fin (k + 1)) (w : Fin m.val → ι) :
    ((S * T).coeff m w).IsHomogeneous m.val := by
  rw [coeff_mul]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ ↦ ?_
  have hSa := hS ⟨a.val, by omega⟩ (Fin.take a.val (by omega) w)
  have hTa := hT ⟨m.val - a.val, by omega⟩ (Fin.subword a.val (m.val - a.val) (by omega) w)
  convert hSa.mul hTa using 1
  dsimp; omega

/-- If every level-`m` coordinate of each factor `S i` in `TruncatedTensor (MvPolynomial σ R) ι k`
is homogeneous of total degree `m`, then every level-`m` coordinate of `iteratedMul n S` is
homogeneous of total degree `m`. -/
theorem isHomogeneous_iteratedMul {σ R ι : Type*} [CommSemiring R] {k : ℕ} (n : ℕ)
    {S : Fin n → TruncatedTensor (MvPolynomial σ R) ι k}
    (hS : ∀ (i : Fin n) (m : Fin (k + 1)) (w : Fin m.val → ι),
      ((S i).coeff m w).IsHomogeneous m.val)
    (m : Fin (k + 1)) (w : Fin m.val → ι) :
    ((iteratedMul n S).coeff m w).IsHomogeneous m.val := by
  match n with
  | 0 =>
    simp only [iteratedMul_zero, coeff_one]
    split_ifs with hm
    · rw [hm]
      exact MvPolynomial.isHomogeneous_one σ R
    · exact MvPolynomial.isHomogeneous_zero σ R m.val
  | 1 => exact hS 0 m w
  | n + 2 =>
    exact isHomogeneous_mul
      (isHomogeneous_iteratedMul (n + 1) (fun i ↦ hS i.castSucc))
      (hS (Fin.last (n + 1))) m w
end MapAndHomogeneous
/-! #### Coordinate word-reversal antipode -/
section RingAntipode
section Elementwise
variable {R ι : Type*} [Ring R] {k : ℕ}
/-- Signed word-reversal antipode acting at each level `j` by `LevelTensor.antipode j.val`. -/
def antipode (C : TruncatedTensor R ι k) : TruncatedTensor R ι k :=
  ⟨fun j ↦ LevelTensor.antipode j.val (C.coeff j)⟩

/-- Definitional unfolding of `TruncatedTensor.antipode C`. -/
lemma antipode_def (C : TruncatedTensor R ι k) :
    C.antipode = ⟨fun j ↦ LevelTensor.antipode j.val (C.coeff j)⟩ := rfl

/-- Level-`j` coordinate of `C.antipode` at word `w` equals
`(-1 : R) ^ j.val * C.coeff j (w ∘ Fin.rev)`. -/
@[simp, grind =] lemma coeff_antipode (C : TruncatedTensor R ι k) (j : Fin (k + 1))
    (w : Fin j.val → ι) : C.antipode.coeff j w = (-1 : R) ^ j.val * C.coeff j (w ∘ Fin.rev) := rfl

/-- `TruncatedTensor.antipode` maps `0` to `0`. -/
@[simp] theorem antipode_zero : (0 : TruncatedTensor R ι k).antipode = 0 := by ext j w; simp

/-- `TruncatedTensor.antipode` fixes the multiplicative identity `1`. -/
@[simp] theorem antipode_one : (1 : TruncatedTensor R ι k).antipode = 1 := by
  ext j w; by_cases hj : j = 0 <;> simp [hj]

/-- `TruncatedTensor.antipode` preserves addition. -/
@[simp] theorem antipode_add (X Y : TruncatedTensor R ι k) :
    (X + Y).antipode = X.antipode + Y.antipode := by ext j w; simp [mul_add]

/-- `TruncatedTensor.antipode` commutes with negation. -/
@[simp] theorem antipode_neg (X : TruncatedTensor R ι k) :
    (-X).antipode = -X.antipode := by ext j w; simp

/-- `TruncatedTensor.antipode` is an involution. -/
@[simp] theorem antipode_antipode (C : TruncatedTensor R ι k) :
    C.antipode.antipode = C := by
  ext j w; exact congrFun (LevelTensor.antipode_antipode j.val (C.coeff j)) w

/-- `TruncatedTensor.antipode` leaves the level-`0` scalar augmentation unchanged. -/
@[simp, grind =] theorem levelZero_antipode (C : TruncatedTensor R ι k) :
    C.antipode.levelZero = C.levelZero := by
  rw [levelZero, levelZero, coeff_antipode]
  have hrev : (Fin.elim0 : Fin 0 → ι) ∘ Fin.rev = Fin.elim0 := Subsingleton.elim _ _
  simp [hrev]

/-- `TruncatedTensor.mapRingHom` commutes with the signed word-reversal antipode. -/
theorem mapRingHom_antipode {R' : Type*} [Ring R'] (φ : R →+* R')
    (S : TruncatedTensor R ι k) :
    mapRingHom φ S.antipode = (mapRingHom φ S).antipode := by ext j w; simp
end Elementwise

/-- Signed word-reversal antipode bundled as an involutive additive equivalence on
`TruncatedTensor R ι k` over any ring `R`. -/
def antipodeAddEquiv (R : Type*) [Ring R] (ι : Type*) (k : ℕ) :
    TruncatedTensor R ι k ≃+ TruncatedTensor R ι k where
  toFun := antipode
  invFun := antipode
  left_inv := antipode_antipode
  right_inv := antipode_antipode
  map_add' := antipode_add

/-- Definitional unfolding of `TruncatedTensor.antipodeAddEquiv R ι k`. -/
lemma antipodeAddEquiv_def (R : Type*) [Ring R] (ι : Type*) (k : ℕ) :
    antipodeAddEquiv R ι k =
      { toFun := antipode, invFun := antipode, left_inv := antipode_antipode,
        right_inv := antipode_antipode, map_add' := antipode_add } := rfl

/-- Applying `TruncatedTensor.antipodeAddEquiv R ι k` to `C` yields `C.antipode`. -/
@[simp, grind =] lemma antipodeAddEquiv_apply {R : Type*} [Ring R] {ι : Type*} {k : ℕ}
    (C : TruncatedTensor R ι k) : antipodeAddEquiv R ι k C = C.antipode := rfl

/-- Applying `(TruncatedTensor.antipodeAddEquiv R ι k).symm` to `C` yields `C.antipode`. -/
@[simp, grind =] lemma antipodeAddEquiv_symm_apply {R : Type*} [Ring R] {ι : Type*} {k : ℕ}
    (C : TruncatedTensor R ι k) : (antipodeAddEquiv R ι k).symm C = C.antipode := rfl
end RingAntipode
section CommRingAntipode
/-- Over a commutative ring, `TruncatedTensor.antipode` commutes with scalar multiplication. -/
@[simp] theorem antipode_smul {R ι : Type*} [CommRing R] {k : ℕ} (c : R)
    (X : TruncatedTensor R ι k) : (c • X).antipode = c • X.antipode := by
  ext j w
  simp only [coeff_antipode, coeff_smul, smul_eq_mul]
  ring

/-- Over a commutative ring, the signed word-reversal antipode is an anti-homomorphism for
truncated tensor multiplication: `(X * Y).antipode = Y.antipode * X.antipode`. -/
theorem antipode_mul {R ι : Type*} [CommRing R] {k : ℕ} (X Y : TruncatedTensor R ι k) :
    (X * Y).antipode = Y.antipode * X.antipode := by
  ext j w
  simp only [coeff_antipode, coeff_mul, Finset.mul_sum]
  let revEquiv : Fin (j.val + 1) ≃ Fin (j.val + 1) :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  rw [← revEquiv.sum_comp]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [revEquiv, Equiv.coe_fn_mk]
  have hrev_val : b.rev.val = j.val - b.val := by rw [Fin.val_rev]; omega
  have hsub_rev : j.val - b.rev.val = b.val := by omega
  have hpow : (-1 : R) ^ j.val = (-1 : R) ^ b.val * (-1 : R) ^ (j.val - b.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ b.isLt)]
  have hX : X.coeff ⟨b.rev.val, by omega⟩ (Fin.take b.rev.val (by omega) (w ∘ Fin.rev)) =
      X.coeff ⟨j.val - b.val, by omega⟩
        (Fin.subword b.val (j.val - b.val) (by omega) w ∘ Fin.rev) :=
    coeff_congr X hrev_val fun _ h₁ h₂ ↦ by
      simp only [Fin.take_apply, Function.comp_apply, Fin.subword_apply, Fin.rev]
      exact congrArg w (Fin.ext (by dsimp at h₁ h₂ ⊢; omega))
  have hY : Y.coeff ⟨j.val - b.rev.val, by omega⟩
        (Fin.subword b.rev.val (j.val - b.rev.val) (by omega) (w ∘ Fin.rev)) =
      Y.coeff ⟨b.val, by omega⟩ (Fin.take b.val (by omega) w ∘ Fin.rev) :=
    coeff_congr Y hsub_rev fun _ h₁ h₂ ↦ by
      simp only [Fin.subword_apply, Function.comp_apply, Fin.take_apply, Fin.rev]
      exact congrArg w (Fin.ext (by dsimp at h₁ h₂ ⊢; omega))
  rw [hX, hY, hpow]
  ring

/-- Signed word-reversal antipode bundled as an involutive `R`-linear equivalence on
`TruncatedTensor R ι k`. -/
def antipodeLinearEquiv (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    TruncatedTensor R ι k ≃ₗ[R] TruncatedTensor R ι k where
  toFun := antipode
  invFun := antipode
  map_add' := antipode_add
  map_smul' := antipode_smul
  left_inv := antipode_antipode
  right_inv := antipode_antipode

/-- Definitional unfolding of `TruncatedTensor.antipodeLinearEquiv R ι k`. -/
lemma antipodeLinearEquiv_def (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    antipodeLinearEquiv R ι k =
      { toFun := antipode, invFun := antipode, map_add' := antipode_add,
        map_smul' := antipode_smul, left_inv := antipode_antipode,
        right_inv := antipode_antipode } := rfl

/-- Applying `TruncatedTensor.antipodeLinearEquiv R ι k` to `C` yields `C.antipode`. -/
@[simp, grind =] lemma antipodeLinearEquiv_apply {R : Type*} [CommRing R] {ι : Type*} {k : ℕ}
    (C : TruncatedTensor R ι k) : antipodeLinearEquiv R ι k C = C.antipode := rfl

/-- Applying `(TruncatedTensor.antipodeLinearEquiv R ι k).symm` to `C` yields `C.antipode`. -/
@[simp, grind =] lemma antipodeLinearEquiv_symm_apply {R : Type*} [CommRing R] {ι : Type*} {k : ℕ}
    (C : TruncatedTensor R ι k) : (antipodeLinearEquiv R ι k).symm C = C.antipode := rfl

/-- Signed word-reversal antipode bundled as an `R`-algebra isomorphism from
`TruncatedTensor R ι k` onto its multiplicative opposite `(TruncatedTensor R ι k)ᵐᵒᵖ`. -/
def antipodeOpAlgEquiv (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    TruncatedTensor R ι k ≃ₐ[R] (TruncatedTensor R ι k)ᵐᵒᵖ where
  toFun C := MulOpposite.op C.antipode
  invFun C := (MulOpposite.unop C).antipode
  left_inv C := by simp
  right_inv C := by simp
  map_mul' X Y := by simp [antipode_mul]
  map_add' X Y := by simp
  map_smul' r C := by simp

/-- Definitional unfolding of `TruncatedTensor.antipodeOpAlgEquiv R ι k`. -/
lemma antipodeOpAlgEquiv_def (R : Type*) [CommRing R] (ι : Type*) (k : ℕ) :
    antipodeOpAlgEquiv R ι k =
      { toFun := fun C ↦ MulOpposite.op C.antipode,
        invFun := fun C ↦ (MulOpposite.unop C).antipode,
        left_inv := (antipodeOpAlgEquiv R ι k).left_inv,
        right_inv := (antipodeOpAlgEquiv R ι k).right_inv,
        map_mul' := (antipodeOpAlgEquiv R ι k).map_mul',
        map_add' := (antipodeOpAlgEquiv R ι k).map_add',
        map_smul' := (antipodeOpAlgEquiv R ι k).map_smul' } := rfl

/-- Applying `TruncatedTensor.antipodeOpAlgEquiv R ι k` to `C` yields
`MulOpposite.op C.antipode`. -/
@[simp, grind =] lemma antipodeOpAlgEquiv_apply {R : Type*} [CommRing R] {ι : Type*} {k : ℕ}
    (C : TruncatedTensor R ι k) : antipodeOpAlgEquiv R ι k C = MulOpposite.op C.antipode := rfl

/-- Applying `(TruncatedTensor.antipodeOpAlgEquiv R ι k).symm` to `C` yields
`(MulOpposite.unop C).antipode`. -/
@[simp, grind =] lemma antipodeOpAlgEquiv_symm_apply {R : Type*} [CommRing R] {ι : Type*} {k : ℕ}
    (C : (TruncatedTensor R ι k)ᵐᵒᵖ) :
    (antipodeOpAlgEquiv R ι k).symm C = (MulOpposite.unop C).antipode := rfl
end CommRingAntipode
/-! #### Antipode invertibility and non-identity integer witness -/
section AntipodeInvertible
/-- A truncated tensor `S` is antipode-invertible if its level-`0` scalar augmentation is `1` and
its signed word-reversal antipode `S.antipode` is a two-sided multiplicative inverse of `S`. -/
def IsAntipodeInvertible {R ι : Type*} [Ring R] {k : ℕ} (S : TruncatedTensor R ι k) : Prop :=
  S.levelZero = 1 ∧ S * S.antipode = 1 ∧ S.antipode * S = 1

/-- Definitional characterization of `TruncatedTensor.IsAntipodeInvertible S`. -/
@[simp, grind =] lemma isAntipodeInvertible_iff {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} :
    S.IsAntipodeInvertible ↔ S.levelZero = 1 ∧ S * S.antipode = 1 ∧ S.antipode * S = 1 := Iff.rfl

/-- An antipode-invertible truncated tensor packaged as a unit of `TruncatedTensor R ι k` with
inverse `S.antipode`. -/
def IsAntipodeInvertible.toUnits {R ι : Type*} [Ring R] {k : ℕ} {S : TruncatedTensor R ι k}
    (hS : S.IsAntipodeInvertible) : (TruncatedTensor R ι k)ˣ := ⟨S, S.antipode, hS.2.1, hS.2.2⟩

/-- Definitional unfolding of `TruncatedTensor.IsAntipodeInvertible.toUnits hS`. -/
lemma IsAntipodeInvertible.toUnits_def {R ι : Type*} [Ring R] {k : ℕ} {S : TruncatedTensor R ι k}
    (hS : S.IsAntipodeInvertible) : hS.toUnits = ⟨S, S.antipode, hS.2.1, hS.2.2⟩ := rfl

/-- The underlying truncated tensor of `hS.toUnits` is `S`. -/
@[simp] lemma IsAntipodeInvertible.val_toUnits {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.IsAntipodeInvertible) :
    (hS.toUnits : TruncatedTensor R ι k) = S := rfl

/-- The underlying truncated tensor of `hS.toUnits⁻¹` is `S.antipode`. -/
@[simp] lemma IsAntipodeInvertible.val_inv_toUnits {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.IsAntipodeInvertible) :
    (↑hS.toUnits⁻¹ : TruncatedTensor R ι k) = S.antipode := rfl

/-- Every antipode-invertible truncated tensor is a multiplicative unit. -/
theorem IsAntipodeInvertible.isUnit {R ι : Type*} [Ring R] {k : ℕ} {S : TruncatedTensor R ι k}
    (hS : S.IsAntipodeInvertible) : IsUnit S := ⟨hS.toUnits, rfl⟩

/-- The multiplicative identity `1 : TruncatedTensor R ι k` is antipode-invertible. -/
theorem isAntipodeInvertible_one {R ι : Type*} [Ring R] {k : ℕ} :
    (1 : TruncatedTensor R ι k).IsAntipodeInvertible := by simp [IsAntipodeInvertible]

/-- Over a nontrivial ring, `0 : TruncatedTensor R ι k` is not antipode-invertible. -/
theorem not_isAntipodeInvertible_zero {R ι : Type*} [Ring R] [Nontrivial R] {k : ℕ} :
    ¬ (0 : TruncatedTensor R ι k).IsAntipodeInvertible :=
  fun ⟨h0, _, _⟩ ↦ zero_ne_one h0

/-- Over a commutative ring, antipode-invertible truncated tensors are closed under
multiplication. -/
theorem IsAntipodeInvertible.mul {R ι : Type*} [CommRing R] {k : ℕ}
    {S T : TruncatedTensor R ι k}
    (hS : S.IsAntipodeInvertible) (hT : T.IsAntipodeInvertible) :
    (S * T).IsAntipodeInvertible := by
  rcases hS with ⟨hS0, hSR, hSL⟩; rcases hT with ⟨hT0, hTR, hTL⟩
  refine ⟨by simp [hS0, hT0], ?_, ?_⟩
  · rw [antipode_mul, ← mul_assoc, mul_assoc S T T.antipode, hTR, mul_one, hSR]
  · rw [antipode_mul, ← mul_assoc, mul_assoc T.antipode S.antipode S, hSL, mul_one, hTL]

/-- Over any ring, antipode-invertible truncated tensors are closed under the antipode. -/
theorem IsAntipodeInvertible.antipode {R ι : Type*} [Ring R] {k : ℕ}
    {S : TruncatedTensor R ι k} (hS : S.IsAntipodeInvertible) :
    S.antipode.IsAntipodeInvertible := by
  rcases hS with ⟨hS0, hSR, hSL⟩
  exact ⟨by simp [hS0], by rw [antipode_antipode, hSL], by rw [antipode_antipode, hSR]⟩

/-- Any `n`-fold iterated product of antipode-invertible truncated tensors over a commutative ring
is antipode-invertible. -/
theorem isAntipodeInvertible_iteratedMul {R ι : Type*} [CommRing R] {k : ℕ} (n : ℕ)
    {S : Fin n → TruncatedTensor R ι k}
    (hS : ∀ i : Fin n, (S i).IsAntipodeInvertible) :
    (iteratedMul n S).IsAntipodeInvertible := by
  match n with
  | 0 => exact isAntipodeInvertible_one
  | 1 => exact hS 0
  | n + 2 =>
    exact (isAntipodeInvertible_iteratedMul (n + 1) (fun i ↦ hS i.castSucc)).mul
      (hS (Fin.last (n + 1)))

/-- Antipode invertibility is preserved under `TruncatedTensor.mapRingHom` along any ring
homomorphism `φ : R →+* R'`. -/
theorem IsAntipodeInvertible.mapRingHom {R R' ι : Type*} [Ring R] [Ring R'] {k : ℕ}
    (φ : R →+* R') {S : TruncatedTensor R ι k} (hS : S.IsAntipodeInvertible) :
    (TruncatedTensor.mapRingHom φ S).IsAntipodeInvertible := by
  rcases hS with ⟨hS0, hSR, hSL⟩
  exact ⟨by simp [hS0], by rw [← mapRingHom_antipode, ← map_mul, hSR, map_one],
    by rw [← mapRingHom_antipode, ← map_mul, hSL, map_one]⟩

/-- Explicit non-identity truncated tensor in `TruncatedTensor ℤ (Fin 2) 2` with level-`0` scalar
`1`, level-`1` vector `(2, 0)`, and level-`2` matrix `[[2, 1], [-1, 0]]`. -/
def antipodeInvertibleWitness : TruncatedTensor ℤ (Fin 2) 2 where
  coeff
    | ⟨0, _⟩, _ => 1
    | ⟨1, _⟩, w => if w 0 = 0 then 2 else 0
    | ⟨2, _⟩, w =>
        if w 0 = 0 then (if w 1 = 0 then 2 else 1)
        else (if w 1 = 0 then -1 else 0)

/-- Level-`0` coordinate of `TruncatedTensor.antipodeInvertibleWitness` equals `1`. -/
@[simp, grind =] lemma coeff_antipodeInvertibleWitness_zero (w : Fin 0 → Fin 2) :
    antipodeInvertibleWitness.coeff 0 w = 1 := rfl

/-- Level-`1` coordinate of `TruncatedTensor.antipodeInvertibleWitness` is `2` at `w 0 = 0` and
`0` otherwise. -/
@[simp, grind =] lemma coeff_antipodeInvertibleWitness_one (w : Fin 1 → Fin 2) :
    antipodeInvertibleWitness.coeff 1 w = if w 0 = 0 then 2 else 0 := rfl

/-- Level-`2` coordinate of `TruncatedTensor.antipodeInvertibleWitness` equals the matrix
`[[2, 1], [-1, 0]]`. -/
@[simp, grind =] lemma coeff_antipodeInvertibleWitness_two (w : Fin 2 → Fin 2) :
    antipodeInvertibleWitness.coeff 2 w =
      if w 0 = 0 then (if w 1 = 0 then 2 else 1)
      else (if w 1 = 0 then -1 else 0) := rfl

/-- `TruncatedTensor.antipodeInvertibleWitness` is distinct from `1`. -/
theorem antipodeInvertibleWitness_ne_one : antipodeInvertibleWitness ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun C ↦ C.coeff 1 (fun _ ↦ 0)) h; simp at h1

/-- `TruncatedTensor.antipodeInvertibleWitness` satisfies `IsAntipodeInvertible`. -/
theorem isAntipodeInvertible_antipodeInvertibleWitness :
    antipodeInvertibleWitness.IsAntipodeInvertible := by
  rw [isAntipodeInvertible_iff]
  refine ⟨rfl, ?_, ?_⟩
  · ext j w; fin_cases j <;> fin_cases w <;> decide
  · ext j w; fin_cases j <;> fin_cases w <;> decide
end AntipodeInvertible
end TruncatedTensor
