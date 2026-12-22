module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gonosomal Algebras, Varro's Constructions, and Gonosomal Evolution Operators

Foundational theory of gonosomal algebras and their associated discrete-time evolution operators
in mathematical genetics:

1. **Gonosomal bases and algebras**: `NonAssocAlgebra.IsGonosomalBasis K b γ γt` and
   `NonAssocAlgebra.IsGonosomalAlgebra K A n m` formalize gonosomal algebras of type `(n, m)`
   over a field `K` of characteristic different from `2`, together with the real stochastic
   specialization `NonAssocAlgebra.IsStochasticGonosomalBasis` and
   `NonAssocAlgebra.IsStochasticGonosomalAlgebra`.
2. **Coordinate realization and Varro's constructions**:
   `NonAssocAlgebra.GonosomalAlgebra K n m γ γt` constructs the canonical gonosomal algebra on
   `(Fin n ⊕ Fin m) →₀ K` from any unit-sum structure constants
   (`NonAssocAlgebra.isGonosomalAlgebra_gonosomalAlgebra`,
   `NonAssocAlgebra.isStochasticGonosomalAlgebra_gonosomalAlgebra`). We also prove Varro's
   basis-reduction construction (`NonAssocAlgebra.basisReduction_sum_eq_one`,
   `NonAssocAlgebra.isGonosomalAlgebra_basisReduction`, Varro 2016, Proposition 10) and Varro's
   commutative-duplicate restriction construction (`NonAssocAlgebra.duplicateSubset_sum_eq_one`,
   `NonAssocAlgebra.isGonosomalAlgebra_duplicateSubset`, Varro 2016, Proposition 12).
3. **Single-male gonosomal evolution operators**: `NonAssocAlgebra.singleMaleGonosomalOp`,
   `NonAssocAlgebra.singleMaleGonosomalSimplex` (`S^{n,1}`), and
   `NonAssocAlgebra.normSingleMaleGonosomalOp`, together with Rozikov's simplex-invariance
   characterization (`NonAssocAlgebra.mapsTo_singleMaleGonosomalSimplex_iff`, Rozikov 2019,
   Proposition 10.3) and fixed-point correspondence
   (`NonAssocAlgebra.isFixedPt_normSingleMaleGonosomalOp_of_isFixedPt`,
   `NonAssocAlgebra.isFixedPt_normSingleMaleGonosomalOp_iff`, Rozikov 2019, Proposition 10.4).

## Main declarations

- `NonAssocAlgebra.IsGonosomalBasis`, `NonAssocAlgebra.IsGonosomalAlgebra`,
  `NonAssocAlgebra.IsStochasticGonosomalBasis`, `NonAssocAlgebra.IsStochasticGonosomalAlgebra`
- `NonAssocAlgebra.GonosomalAlgebra`, `NonAssocAlgebra.isGonosomalAlgebra_gonosomalAlgebra`,
  `NonAssocAlgebra.isStochasticGonosomalAlgebra_gonosomalAlgebra`
- `NonAssocAlgebra.basisReduction_sum_eq_one`, `NonAssocAlgebra.isGonosomalAlgebra_basisReduction`
- `NonAssocAlgebra.duplicateSubset_sum_eq_one`, `NonAssocAlgebra.isGonosomalAlgebra_duplicateSubset`
- `NonAssocAlgebra.singleMaleGonosomalOp`, `NonAssocAlgebra.singleMaleGonosomalSimplex`,
  `NonAssocAlgebra.normSingleMaleGonosomalOp`,
  `NonAssocAlgebra.mapsTo_singleMaleGonosomalSimplex_iff`,
  `NonAssocAlgebra.isFixedPt_normSingleMaleGonosomalOp_of_isFixedPt`,
  `NonAssocAlgebra.isFixedPt_normSingleMaleGonosomalOp_iff`

## Source correspondence

- R. Varro, *Gonosomal algebra*, J. Algebra 447 (2016), 1–30, Propositions 10 & 12
  (`def:gonosomal-algebra`, `thm:gonosomal-model`, `thm:gonosomal-basis-reduction`,
  `thm:gonosomal-duplicate-construction`).
- U. A. Rozikov, *Population Dynamics: Algebraic and Probabilistic Approach*, World Scientific,
  2019, Section 10.1 & Propositions 10.3–10.4 (`def:gonosomal-operators`,
  `thm:gonosomal-simplex-and-fixed-points`).

## References

* Yolanda Cabrera Casado, Manuel Ladra, Andrés Pérez-Rodríguez, *Gonosomal algebras and
  operators associated to genetic systems with a single male genotype*, arXiv:2502.06299 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace NonAssocAlgebra

open Module

section GonosomalDefs

/-- A `K`-basis `b` indexed by `Fin n ⊕ Fin m` of a non-associative `K`-algebra `A` is a
*gonosomal basis* of type `(n, m)` with structure constants `γ` and `γt` if same-sex basis
products vanish, opposite-sex products commute and expand with coefficients `γ` and `γt`, and
each opposite-sex product has unit coefficient sum. -/
def IsGonosomalBasis (K : Type u) [Field K] {A : Type v} [NonUnitalNonAssocRing A] [Module K A]
    {n m : ℕ} (b : Basis (Fin n ⊕ Fin m) K A)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) : Prop :=
  (∀ i j : Fin n, b (Sum.inl i) * b (Sum.inl j) = 0) ∧
  (∀ p q : Fin m, b (Sum.inr p) * b (Sum.inr q) = 0) ∧
  (∀ (i : Fin n) (p : Fin m),
    b (Sum.inl i) * b (Sum.inr p) =
      ∑ k : Fin n, γ i p k • b (Sum.inl k) + ∑ r : Fin m, γt i p r • b (Sum.inr r)) ∧
  (∀ (i : Fin n) (p : Fin m),
    b (Sum.inr p) * b (Sum.inl i) = b (Sum.inl i) * b (Sum.inr p)) ∧
  (∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1)

/-- A non-associative `K`-algebra `A` is a *gonosomal `K`-algebra of type `(n, m)`* if
`ringChar K ≠ 2` and `A` admits a gonosomal basis of type `(n, m)`. -/
def IsGonosomalAlgebra (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] (n m : ℕ) : Prop :=
  ringChar K ≠ 2 ∧
    ∃ (b : Basis (Fin n ⊕ Fin m) K A) (γ : Fin n → Fin m → Fin n → K)
      (γt : Fin n → Fin m → Fin m → K), IsGonosomalBasis K b γ γt

/-- Over `ℝ`, a gonosomal basis is *stochastic* if all structure constants `γ` and `γt` are
non-negative. -/
def IsStochasticGonosomalBasis {A : Type v} [NonUnitalNonAssocRing A] [Module ℝ A]
    {n m : ℕ} (b : Basis (Fin n ⊕ Fin m) ℝ A)
    (γ : Fin n → Fin m → Fin n → ℝ) (γt : Fin n → Fin m → Fin m → ℝ) : Prop :=
  IsGonosomalBasis ℝ b γ γt ∧
    (∀ i p k, 0 ≤ γ i p k) ∧
    (∀ i p r, 0 ≤ γt i p r)

/-- Over `ℝ`, a non-associative `ℝ`-algebra `A` is a *stochastic gonosomal algebra of type `(n, m)`*
if it admits a stochastic gonosomal basis of type `(n, m)`. -/
def IsStochasticGonosomalAlgebra (A : Type v) [NonUnitalNonAssocRing A] [Module ℝ A]
    (n m : ℕ) : Prop :=
  ∃ (b : Basis (Fin n ⊕ Fin m) ℝ A) (γ : Fin n → Fin m → Fin n → ℝ)
    (γt : Fin n → Fin m → Fin m → ℝ), IsStochasticGonosomalBasis b γ γt

theorem IsStochasticGonosomalAlgebra.isGonosomalAlgebra {A : Type v} [NonUnitalNonAssocRing A]
    [Module ℝ A] {n m : ℕ} (h : IsStochasticGonosomalAlgebra A n m) :
    IsGonosomalAlgebra ℝ A n m := by
  obtain ⟨b, γ, γt, hb, _, _⟩ := h
  exact ⟨by norm_num, b, γ, γt, hb⟩

theorem isGonosomalBasis_iff (K : Type u) [Field K] {A : Type v} [NonUnitalNonAssocRing A]
    [Module K A] {n m : ℕ} (b : Basis (Fin n ⊕ Fin m) K A)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    IsGonosomalBasis K b γ γt ↔
      (∀ i j : Fin n, b (Sum.inl i) * b (Sum.inl j) = 0) ∧
      (∀ p q : Fin m, b (Sum.inr p) * b (Sum.inr q) = 0) ∧
      (∀ (i : Fin n) (p : Fin m),
        b (Sum.inl i) * b (Sum.inr p) =
          ∑ k : Fin n, γ i p k • b (Sum.inl k) + ∑ r : Fin m, γt i p r • b (Sum.inr r)) ∧
      (∀ (i : Fin n) (p : Fin m),
        b (Sum.inr p) * b (Sum.inl i) = b (Sum.inl i) * b (Sum.inr p)) ∧
      (∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1) :=
  Iff.rfl

theorem isGonosomalAlgebra_iff (K : Type u) [Field K] (A : Type v) [NonUnitalNonAssocRing A]
    [Module K A] (n m : ℕ) :
    IsGonosomalAlgebra K A n m ↔
      ringChar K ≠ 2 ∧
        ∃ (b : Basis (Fin n ⊕ Fin m) K A) (γ : Fin n → Fin m → Fin n → K)
          (γt : Fin n → Fin m → Fin m → K), IsGonosomalBasis K b γ γt :=
  Iff.rfl

theorem isStochasticGonosomalBasis_iff {A : Type v} [NonUnitalNonAssocRing A] [Module ℝ A]
    {n m : ℕ} (b : Basis (Fin n ⊕ Fin m) ℝ A)
    (γ : Fin n → Fin m → Fin n → ℝ) (γt : Fin n → Fin m → Fin m → ℝ) :
    IsStochasticGonosomalBasis b γ γt ↔
      IsGonosomalBasis ℝ b γ γt ∧
        (∀ i p k, 0 ≤ γ i p k) ∧
        (∀ i p r, 0 ≤ γt i p r) :=
  Iff.rfl

theorem isStochasticGonosomalAlgebra_iff (A : Type v) [NonUnitalNonAssocRing A] [Module ℝ A]
    (n m : ℕ) :
    IsStochasticGonosomalAlgebra A n m ↔
      ∃ (b : Basis (Fin n ⊕ Fin m) ℝ A) (γ : Fin n → Fin m → Fin n → ℝ)
        (γt : Fin n → Fin m → Fin m → ℝ), IsStochasticGonosomalBasis b γ γt :=
  Iff.rfl

end GonosomalDefs

section CoordinateModel

/-- Canonical coordinate realization on `(Fin n ⊕ Fin m) →₀ K` for a gonosomal `K`-algebra of
type `(n, m)` with structure constants `γ` and `γt`. -/
structure GonosomalAlgebra (K : Type u) [Field K] (n m : ℕ)
    (_γ : Fin n → Fin m → Fin n → K) (_γt : Fin n → Fin m → Fin m → K) : Type u where
  /-- Underlying coordinate vector indexed by `Fin n ⊕ Fin m`. -/
  toFinsupp : (Fin n ⊕ Fin m) →₀ K

namespace GonosomalAlgebra

@[ext]
theorem ext {K : Type u} [Field K] {n m : ℕ}
    {γ : Fin n → Fin m → Fin n → K} {γt : Fin n → Fin m → Fin m → K}
    {u v : GonosomalAlgebra K n m γ γt} (h : u.toFinsupp = v.toFinsupp) : u = v := by
  cases u; cases v; congr

noncomputable instance instAddCommGroup (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    AddCommGroup (GonosomalAlgebra K n m γ γt) where
  add u v := ⟨u.toFinsupp + v.toFinsupp⟩
  add_assoc _ _ _ := GonosomalAlgebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := GonosomalAlgebra.ext (zero_add _)
  add_zero _ := GonosomalAlgebra.ext (add_zero _)
  nsmul k a := ⟨k • a.toFinsupp⟩
  nsmul_zero _ := GonosomalAlgebra.ext (zero_nsmul _)
  nsmul_succ _ _ := GonosomalAlgebra.ext (succ_nsmul _ _)
  neg u := ⟨-u.toFinsupp⟩
  sub u v := ⟨u.toFinsupp - v.toFinsupp⟩
  zsmul z a := ⟨z • a.toFinsupp⟩
  zsmul_zero' _ := GonosomalAlgebra.ext (zero_zsmul _)
  zsmul_succ' k a := GonosomalAlgebra.ext (SubNegMonoid.zsmul_succ' k a.toFinsupp)
  zsmul_neg' k a := GonosomalAlgebra.ext (SubNegMonoid.zsmul_neg' k a.toFinsupp)
  neg_add_cancel _ := GonosomalAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := GonosomalAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := GonosomalAlgebra.ext (sub_eq_add_neg _ _)

noncomputable instance instModule (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    Module K (GonosomalAlgebra K n m γ γt) where
  smul c u := ⟨c • u.toFinsupp⟩
  one_smul _ := GonosomalAlgebra.ext (one_smul _ _)
  mul_smul _ _ _ := GonosomalAlgebra.ext (mul_smul _ _ _)
  smul_zero _ := GonosomalAlgebra.ext (smul_zero _)
  smul_add _ _ _ := GonosomalAlgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := GonosomalAlgebra.ext (add_smul _ _ _)
  zero_smul _ := GonosomalAlgebra.ext (zero_smul K _)

@[simp]
theorem toFinsupp_zero (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    (0 : GonosomalAlgebra K n m γ γt).toFinsupp = 0 :=
  rfl

@[simp]
theorem toFinsupp_add (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (u v : GonosomalAlgebra K n m γ γt) :
    (u + v).toFinsupp = u.toFinsupp + v.toFinsupp :=
  rfl

@[simp]
theorem toFinsupp_neg (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (u : GonosomalAlgebra K n m γ γt) :
    (-u).toFinsupp = -u.toFinsupp :=
  rfl

@[simp]
theorem toFinsupp_sub (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (u v : GonosomalAlgebra K n m γ γt) :
    (u - v).toFinsupp = u.toFinsupp - v.toFinsupp :=
  rfl

@[simp]
theorem toFinsupp_smul (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (c : K) (u : GonosomalAlgebra K n m γ γt) :
    (c • u).toFinsupp = c • u.toFinsupp :=
  rfl

/-- Canonical `K`-linear equivalence between `GonosomalAlgebra K n m γ γt` and
`(Fin n ⊕ Fin m) →₀ K`. -/
@[expose] noncomputable def equivFinsupp (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    GonosomalAlgebra K n m γ γt ≃ₗ[K] ((Fin n ⊕ Fin m) →₀ K) where
  toFun := toFinsupp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem equivFinsupp_apply (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (u : GonosomalAlgebra K n m γ γt) :
    equivFinsupp K n m γ γt u = u.toFinsupp :=
  rfl

@[simp]
theorem equivFinsupp_symm_toFinsupp (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (f : (Fin n ⊕ Fin m) →₀ K) :
    ((equivFinsupp K n m γ γt).symm f).toFinsupp = f :=
  rfl

/-- Basis multiplication table for `GonosomalAlgebra`. -/
@[expose] noncomputable def basisMul {K : Type u} [Field K] {n m : ℕ}
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → ((Fin n ⊕ Fin m) →₀ K)
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0
  | Sum.inl i, Sum.inr p =>
      ∑ k : Fin n, Finsupp.single (Sum.inl k) (γ i p k) +
        ∑ r : Fin m, Finsupp.single (Sum.inr r) (γt i p r)
  | Sum.inr p, Sum.inl i =>
      ∑ k : Fin n, Finsupp.single (Sum.inl k) (γ i p k) +
        ∑ r : Fin m, Finsupp.single (Sum.inr r) (γt i p r)

/-- Bilinear multiplication on `GonosomalAlgebra` extending `basisMul`. -/
@[expose] noncomputable def mulAux {K : Type u} [Field K] {n m : ℕ}
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (u v : (Fin n ⊕ Fin m) →₀ K) : (Fin n ⊕ Fin m) →₀ K :=
  u.sum fun a ca ↦ v.sum fun b cb ↦ (ca * cb) • basisMul γ γt a b

noncomputable instance instMul (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    Mul (GonosomalAlgebra K n m γ γt) where
  mul u v := ⟨mulAux γ γt u.toFinsupp v.toFinsupp⟩

noncomputable instance instNonUnitalNonAssocRing (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    NonUnitalNonAssocRing (GonosomalAlgebra K n m γ γt) where
  left_distrib u v w := by
    classical
    refine ext ?_
    change mulAux γ γt u.toFinsupp (v.toFinsupp + w.toFinsupp) =
      mulAux γ γt u.toFinsupp v.toFinsupp + mulAux γ γt u.toFinsupp w.toFinsupp
    unfold mulAux
    have hinner : ∀ (a : Fin n ⊕ Fin m) (ca : K),
        (v.toFinsupp + w.toFinsupp).sum (fun b cb ↦ (ca * cb) • basisMul γ γt a b) =
          v.toFinsupp.sum (fun b cb ↦ (ca * cb) • basisMul γ γt a b) +
            w.toFinsupp.sum (fun b cb ↦ (ca * cb) • basisMul γ γt a b) := fun a ca ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun b c₁ c₂ ↦ by rw [mul_add, add_smul])
    simp_rw [hinner]
    simp only [Finsupp.sum, Finset.sum_add_distrib]
  right_distrib u v w := by
    classical
    refine ext ?_
    change mulAux γ γt (u.toFinsupp + v.toFinsupp) w.toFinsupp =
      mulAux γ γt u.toFinsupp w.toFinsupp + mulAux γ γt v.toFinsupp w.toFinsupp
    unfold mulAux
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun a c₁ c₂ ↦ by
      simp only [add_mul, add_smul, Finsupp.sum]
      rw [Finset.sum_add_distrib])]
  zero_mul v := ext (by change mulAux γ γt 0 v.toFinsupp = 0; simp [mulAux])
  mul_zero u := ext (by change mulAux γ γt u.toFinsupp 0 = 0; simp [mulAux])

instance instIsScalarTower (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    IsScalarTower K (GonosomalAlgebra K n m γ γt) (GonosomalAlgebra K n m γ γt) where
  smul_assoc c u v := by
    classical
    refine ext ?_
    change mulAux γ γt (c • u.toFinsupp) v.toFinsupp = c • mulAux γ γt u.toFinsupp v.toFinsupp
    unfold mulAux
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    rw [Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    simp only [smul_smul, smul_eq_mul, mul_assoc]

instance instSMulCommClass (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    SMulCommClass K (GonosomalAlgebra K n m γ γt) (GonosomalAlgebra K n m γ γt) where
  smul_comm c u v := by
    classical
    refine ext ?_
    change c • mulAux γ γt u.toFinsupp v.toFinsupp = mulAux γ γt u.toFinsupp (c • v.toFinsupp)
    unfold mulAux
    rw [Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    simp only [smul_smul, smul_eq_mul, mul_left_comm]

/-- Standard coordinate basis of `GonosomalAlgebra K n m γ γt` indexed by `Fin n ⊕ Fin m`. -/
@[expose] noncomputable def basis (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) :
    Basis (Fin n ⊕ Fin m) K (GonosomalAlgebra K n m γ γt) :=
  Finsupp.basisSingleOne.map (equivFinsupp K n m γ γt).symm

theorem basis_apply (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) (x : Fin n ⊕ Fin m) :
    basis K n m γ γt x = ⟨Finsupp.single x 1⟩ :=
  rfl

@[simp]
theorem basis_toFinsupp (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) (x : Fin n ⊕ Fin m) :
    (basis K n m γ γt x).toFinsupp = Finsupp.single x 1 :=
  rfl

private theorem basis_mul_eq (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K) (x y : Fin n ⊕ Fin m) :
    (basis K n m γ γt x * basis K n m γ γt y).toFinsupp = basisMul γ γt x y := by
  change mulAux γ γt (Finsupp.single x 1) (Finsupp.single y 1) = basisMul γ γt x y
  unfold mulAux
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_smul]

/-- The standard basis of `GonosomalAlgebra K n m γ γt` is a gonosomal basis whenever the
structure constants satisfy `∑ k, γ i p k + ∑ r, γt i p r = 1`. -/
theorem isGonosomalBasis (K : Type u) [Field K] (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (hsum : ∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1) :
    IsGonosomalBasis K (basis K n m γ γt) γ γt := by
  refine ⟨?_, ?_, ?_, ?_, hsum⟩
  · intro i j
    exact ext (by rw [basis_mul_eq, basisMul, toFinsupp_zero])
  · intro p q
    exact ext (by rw [basis_mul_eq, basisMul, toFinsupp_zero])
  · intro i p
    refine ext ?_
    rw [basis_mul_eq, basisMul, ← equivFinsupp_apply, map_add, map_sum, map_sum]
    simp only [map_smul, equivFinsupp_apply, basis_toFinsupp, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  · intro i p
    exact ext (by rw [basis_mul_eq, basis_mul_eq, basisMul, basisMul])

/-- Over `ℝ`, the standard basis of `GonosomalAlgebra ℝ n m γ γt` is a stochastic gonosomal basis
whenever `γ` and `γt` are non-negative with unit sums. -/
theorem isStochasticGonosomalBasis (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → ℝ) (γt : Fin n → Fin m → Fin m → ℝ)
    (hγ : ∀ i p k, 0 ≤ γ i p k) (hγt : ∀ i p r, 0 ≤ γt i p r)
    (hsum : ∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1) :
    IsStochasticGonosomalBasis (basis ℝ n m γ γt) γ γt :=
  ⟨isGonosomalBasis ℝ n m γ γt hsum, hγ, hγt⟩

end GonosomalAlgebra

/-- Any family of structure constants `γ`, `γt` over a field `K` of characteristic `≠ 2` whose
column sums equal `1` realizes a gonosomal `K`-algebra of type `(n, m)` via
`GonosomalAlgebra`. -/
theorem isGonosomalAlgebra_gonosomalAlgebra {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (n m : ℕ) (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (hsum : ∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1) :
    IsGonosomalAlgebra K (GonosomalAlgebra K n m γ γt) n m :=
  ⟨hchar, GonosomalAlgebra.basis K n m γ γt, γ, γt,
    GonosomalAlgebra.isGonosomalBasis K n m γ γt hsum⟩

/-- Over `ℝ`, any non-negative family of structure constants `γ`, `γt` with unit sums realizes a
stochastic gonosomal algebra of type `(n, m)` via `GonosomalAlgebra`. -/
theorem isStochasticGonosomalAlgebra_gonosomalAlgebra (n m : ℕ)
    (γ : Fin n → Fin m → Fin n → ℝ) (γt : Fin n → Fin m → Fin m → ℝ)
    (hγ : ∀ i p k, 0 ≤ γ i p k) (hγt : ∀ i p r, 0 ≤ γt i p r)
    (hsum : ∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1) :
    IsStochasticGonosomalAlgebra (GonosomalAlgebra ℝ n m γ γt) n m :=
  ⟨GonosomalAlgebra.basis ℝ n m γ γt, γ, γt,
    GonosomalAlgebra.isStochasticGonosomalBasis n m γ γt hγ hγt hsum⟩

end CoordinateModel

section VarroConstructions

/-- Varro's basis-reduction identity: removing a subset `S` of female indices with non-vanishing
survival factor `σ i p = 1 - ∑ k ∈ S, γ i p k ≠ 0` preserves unit column sums after rescaling by
`σ i p⁻¹` (Varro 2016, Proposition 10). -/
theorem basisReduction_sum_eq_one {K : Type u} [Field K] {n m : ℕ}
    (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (hsum : ∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1)
    (S : Finset (Fin n))
    (hσ : ∀ i ∉ S, ∀ p : Fin m, 1 - ∑ k ∈ S, γ i p k ≠ 0)
    (i : {x : Fin n // x ∉ S}) (p : Fin m) :
    ∑ k : {x : Fin n // x ∉ S}, (1 - ∑ s ∈ S, γ i.val p s)⁻¹ * γ i.val p k.val +
      ∑ r : Fin m, (1 - ∑ s ∈ S, γ i.val p s)⁻¹ * γt i.val p r = 1 := by
  have hpart : ∑ k : {x : Fin n // x ∉ S}, γ i.val p k.val + ∑ s ∈ S, γ i.val p s =
      ∑ k : Fin n, γ i.val p k := by
    rw [← Finset.sum_subtype (Finset.univ \ S) (fun _ ↦ by simp) (fun k ↦ γ i.val p k),
      Finset.sum_sdiff (Finset.subset_univ S)]
  have h1 := hsum i.val p
  rw [← hpart] at h1
  have hrem : ∑ k : {x : Fin n // x ∉ S}, γ i.val p k.val + ∑ r : Fin m, γt i.val p r =
      1 - ∑ s ∈ S, γ i.val p s := by
    rw [← h1]
    ring
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hrem, inv_mul_cancel₀ (hσ i.val i.property p)]

/-- Varro's basis-reduction construction produces a gonosomal `K`-algebra of type
`(Fintype.card {x : Fin n // x ∉ S}, m)` (Varro 2016, Proposition 10). -/
theorem isGonosomalAlgebra_basisReduction {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    {n m : ℕ} (γ : Fin n → Fin m → Fin n → K) (γt : Fin n → Fin m → Fin m → K)
    (hsum : ∀ (i : Fin n) (p : Fin m), ∑ k : Fin n, γ i p k + ∑ r : Fin m, γt i p r = 1)
    (S : Finset (Fin n))
    (hσ : ∀ i ∉ S, ∀ p : Fin m, 1 - ∑ k ∈ S, γ i p k ≠ 0) :
    let e := Fintype.equivFin {x : Fin n // x ∉ S}
    let n' := Fintype.card {x : Fin n // x ∉ S}
    let γ' : Fin n' → Fin m → Fin n' → K := fun a p b ↦
      (1 - ∑ s ∈ S, γ (e.symm a).val p s)⁻¹ * γ (e.symm a).val p (e.symm b).val
    let γt' : Fin n' → Fin m → Fin m → K := fun a p r ↦
      (1 - ∑ s ∈ S, γ (e.symm a).val p s)⁻¹ * γt (e.symm a).val p r
    IsGonosomalAlgebra K (GonosomalAlgebra K n' m γ' γt') n' m := by
  intro e n' γ' γt'
  refine isGonosomalAlgebra_gonosomalAlgebra hchar n' m γ' γt' fun a p ↦ ?_
  dsimp only [γ', γt']
  rw [Equiv.sum_comp e.symm (fun k : {x : Fin n // x ∉ S} ↦
    (1 - ∑ s ∈ S, γ (e.symm a).val p s)⁻¹ * γ (e.symm a).val p k.val)]
  exact basisReduction_sum_eq_one γ γt hsum S hσ (e.symm a) p

/-- Varro's commutative-duplicate restriction identity: when `n` female pairs `(r_a, s_a)` and one
male pair `(k₀, l₀)` determine pairwise distinct unordered pairs in `Fin d` containing the support
of every product `(e_{r_a} e_{s_a}) ⊗ (e_{k₀} e_{l₀})`, the induced structure constants sum to `1`
(Varro 2016, Proposition 12). -/
theorem duplicateSubset_sum_eq_one {K : Type u} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → Fin d → K)
    (hcsum : ∀ i j : Fin d, ∑ k : Fin d, c i j k = 1)
    (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (hinj : Function.Injective (fun a ↦ Sym2.mk (ιF a)))
    (hdisj : ∀ a : Fin n, Sym2.mk (ιF a) ≠ Sym2.mk m₀)
    (hclosed : ∀ (a : Fin n) (p q : Fin d), c (ιF a).1 (ιF a).2 p * c m₀.1 m₀.2 q ≠ 0 →
      (∃ b : Fin n, Sym2.mk (p, q) = Sym2.mk (ιF b)) ∨ Sym2.mk (p, q) = Sym2.mk m₀)
    (a : Fin n) :
    let γ : Fin n → Fin n → K := fun a b ↦
      ∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk (ιF b),
        c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2
    let γt : Fin n → K := fun a ↦
      ∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk m₀,
        c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2
    ∑ b : Fin n, γ a b + γt a = 1 := by
  classical
  dsimp only
  let f : Fin d × Fin d → K := fun pq ↦ c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2
  have hfib_b : ∀ b : Fin n,
      (∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk (ιF b), f pq) =
        ∑ pq : Fin d × Fin d, if Sym2.mk pq = Sym2.mk (ιF b) then f pq else 0 := by
    intro b
    rw [Finset.sum_filter]
  have hfib_m :
      (∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk m₀, f pq) =
        ∑ pq : Fin d × Fin d, if Sym2.mk pq = Sym2.mk m₀ then f pq else 0 := by
    rw [Finset.sum_filter]
  change (∑ b : Fin n, ∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk (ιF b), f pq) +
    (∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk m₀, f pq) = 1
  simp_rw [hfib_b, hfib_m]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have hpoint : ∀ pq : Fin d × Fin d,
      ((∑ b : Fin n, if Sym2.mk pq = Sym2.mk (ιF b) then f pq else 0) +
        if Sym2.mk pq = Sym2.mk m₀ then f pq else 0) = f pq := by
    intro pq
    by_cases h0 : f pq = 0
    · simp [h0]
    · rcases hclosed a pq.1 pq.2 h0 with ⟨b₀, hb₀⟩ | hm₀
      · have huniq : ∀ b : Fin n, Sym2.mk pq = Sym2.mk (ιF b) ↔ b = b₀ := fun b ↦
          ⟨fun hb ↦ hinj (hb.symm.trans hb₀), fun hb ↦ hb ▸ hb₀⟩
        have hnotm : Sym2.mk pq ≠ Sym2.mk m₀ := hb₀ ▸ hdisj b₀
        simp [huniq, hnotm]
      · have hnotb : ∀ b : Fin n, Sym2.mk m₀ ≠ Sym2.mk (ιF b) := fun b hb ↦
          hdisj b hb.symm
        simp [hnotb, hm₀]
  simp_rw [hpoint]
  have hprod : ∑ pq : Fin d × Fin d, f pq =
      (∑ p : Fin d, c (ιF a).1 (ιF a).2 p) * (∑ q : Fin d, c m₀.1 m₀.2 q) := by
    rw [Fintype.sum_prod_type]
    simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod, hcsum, hcsum, mul_one]

/-- Varro's commutative-duplicate restriction construction defines a gonosomal `K`-algebra of type
`(n, 1)` (Varro 2016, Proposition 12). -/
theorem isGonosomalAlgebra_duplicateSubset {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    {d n : ℕ} (c : Fin d → Fin d → Fin d → K)
    (hcsum : ∀ i j : Fin d, ∑ k : Fin d, c i j k = 1)
    (ιF : Fin n → Fin d × Fin d) (m₀ : Fin d × Fin d)
    (hinj : Function.Injective (fun a ↦ Sym2.mk (ιF a)))
    (hdisj : ∀ a : Fin n, Sym2.mk (ιF a) ≠ Sym2.mk m₀)
    (hclosed : ∀ (a : Fin n) (p q : Fin d), c (ιF a).1 (ιF a).2 p * c m₀.1 m₀.2 q ≠ 0 →
      (∃ b : Fin n, Sym2.mk (p, q) = Sym2.mk (ιF b)) ∨ Sym2.mk (p, q) = Sym2.mk m₀) :
    let γ : Fin n → Fin 1 → Fin n → K := fun a _ b ↦
      ∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk (ιF b),
        c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2
    let γt : Fin n → Fin 1 → Fin 1 → K := fun a _ _ ↦
      ∑ pq : Fin d × Fin d with Sym2.mk pq = Sym2.mk m₀,
        c (ιF a).1 (ιF a).2 pq.1 * c m₀.1 m₀.2 pq.2
    IsGonosomalAlgebra K (GonosomalAlgebra K n 1 γ γt) n 1 := by
  classical
  intro γ γt
  refine isGonosomalAlgebra_gonosomalAlgebra hchar n 1 γ γt fun a _ ↦ ?_
  simpa [γ, γt] using duplicateSubset_sum_eq_one c hcsum ιF m₀ hinj hdisj hclosed a

end VarroConstructions

section EvolutionOperators

/-- The quadratic gonosomal evolution operator `V : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ` associated
to a single-male gonosomal algebra with structure constants `γ` and `γt`
(Rozikov 2019, Section 10.1). -/
@[expose] def singleMaleGonosomalOp {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (z : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun j ↦ z.2 * ∑ i : Fin n, γ i j * z.1 i, z.2 * ∑ i : Fin n, γt i * z.1 i)

@[simp]
theorem singleMaleGonosomalOp_fst {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) (j : Fin n) :
    (singleMaleGonosomalOp γ γt (x, u)).1 j = u * ∑ i : Fin n, γ i j * x i :=
  rfl

@[simp]
theorem singleMaleGonosomalOp_snd {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) :
    (singleMaleGonosomalOp γ γt (x, u)).2 = u * ∑ i : Fin n, γt i * x i :=
  rfl

/-- The female-positive frequency simplex `S^{n,1}` of genotype probability distributions
`(x₁, ..., xₙ, u)` with `xᵢ ≥ 0`, `∑ᵢ xᵢ > 0`, `u > 0`, and `∑ᵢ xᵢ + u = 1`. -/
def singleMaleGonosomalSimplex (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {z | (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 < z.2 ∧ 0 < ∑ i : Fin n, z.1 i ∧
    ∑ i : Fin n, z.1 i + z.2 = 1}

theorem mem_singleMaleGonosomalSimplex_iff {n : ℕ} {z : (Fin n → ℝ) × ℝ} :
    z ∈ singleMaleGonosomalSimplex n ↔
      (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 < z.2 ∧ 0 < ∑ i : Fin n, z.1 i ∧
        ∑ i : Fin n, z.1 i + z.2 = 1 :=
  Iff.rfl

/-- The normalized single-male gonosomal evolution operator
`Ṽ : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ` (Rozikov 2019, Section 10.3). -/
@[expose] noncomputable def normSingleMaleGonosomalOp {n : ℕ} (γ : Fin n → Fin n → ℝ)
    (γt : Fin n → ℝ) (z : (Fin n → ℝ) × ℝ) : (Fin n → ℝ) × ℝ :=
  (fun j ↦ (z.2 * ∑ i : Fin n, γ i j * z.1 i) / (z.2 * ∑ i : Fin n, z.1 i),
    (z.2 * ∑ i : Fin n, γt i * z.1 i) / (z.2 * ∑ i : Fin n, z.1 i))

@[simp]
theorem normSingleMaleGonosomalOp_fst {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) (j : Fin n) :
    (normSingleMaleGonosomalOp γ γt (x, u)).1 j =
      (u * ∑ i : Fin n, γ i j * x i) / (u * ∑ i : Fin n, x i) :=
  rfl

@[simp]
theorem normSingleMaleGonosomalOp_snd {n : ℕ} (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) :
    (normSingleMaleGonosomalOp γ γt (x, u)).2 =
      (u * ∑ i : Fin n, γt i * x i) / (u * ∑ i : Fin n, x i) :=
  rfl

/-- On `singleMaleGonosomalSimplex n` (where `u > 0`), `normSingleMaleGonosomalOp` cancels the
common male frequency factor `u`. -/
theorem normSingleMaleGonosomalOp_eq_of_mem_simplex {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ) {z : (Fin n → ℝ) × ℝ}
    (hz : z ∈ singleMaleGonosomalSimplex n) :
    normSingleMaleGonosomalOp γ γt z =
      (fun j ↦ (∑ i : Fin n, γ i j * z.1 i) / ∑ i : Fin n, z.1 i,
        (∑ i : Fin n, γt i * z.1 i) / ∑ i : Fin n, z.1 i) := by
  have hu : z.2 ≠ 0 := ne_of_gt hz.2.1
  ext j
  · simp [normSingleMaleGonosomalOp, mul_div_mul_left _ _ hu]
  · simp [normSingleMaleGonosomalOp, mul_div_mul_left _ _ hu]

/-- Rozikov's simplex invariance criterion: for stochastic single-male structure constants,
`normSingleMaleGonosomalOp γ γt` maps `singleMaleGonosomalSimplex n` into itself if and only if
every row `(γ i, γt i)` belongs to `singleMaleGonosomalSimplex n`
(Rozikov 2019, Proposition 10.3). -/
theorem mapsTo_singleMaleGonosomalSimplex_iff {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (hγ : ∀ i j, 0 ≤ γ i j) (hγt : ∀ i, 0 ≤ γt i)
    (hsum : ∀ i, ∑ j : Fin n, γ i j + γt i = 1) :
    Set.MapsTo (normSingleMaleGonosomalOp γ γt)
      (singleMaleGonosomalSimplex n) (singleMaleGonosomalSimplex n) ↔
      ∀ i : Fin n, (γ i, γt i) ∈ singleMaleGonosomalSimplex n := by
  classical
  constructor
  · intro hmaps i₀
    refine ⟨fun j ↦ hγ i₀ j, ?_, ?_, hsum i₀⟩
    · by_contra! hγt0
      have hγt_eq : γt i₀ = 0 := le_antisymm hγt0 (hγt i₀)
      let x : Fin n → ℝ := fun i ↦ if i = i₀ then 1 / 2 else 0
      have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by dsimp [x]; split_ifs <;> norm_num
      have hx_sum : ∑ i : Fin n, x i = 1 / 2 := by simp [x]
      have hz : (x, (1 / 2 : ℝ)) ∈ singleMaleGonosomalSimplex n :=
        ⟨hx_nonneg, by norm_num, by linarith, by linarith⟩
      have hpos := (hmaps hz).2.1
      rw [normSingleMaleGonosomalOp_snd] at hpos
      have hnum0 : ∑ i : Fin n, γt i * x i = 0 := by
        rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ by simp [x, hi])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
        simp [x, hγt_eq]
      rw [hnum0] at hpos
      simp at hpos
    · by_contra! hγ0
      have hγ_sum0 : ∑ j : Fin n, γ i₀ j = 0 :=
        le_antisymm hγ0 (Finset.sum_nonneg fun j _ ↦ hγ i₀ j)
      let x : Fin n → ℝ := fun i ↦ if i = i₀ then 1 / 2 else 0
      have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by dsimp [x]; split_ifs <;> norm_num
      have hx_sum : ∑ i : Fin n, x i = 1 / 2 := by simp [x]
      have hz : (x, (1 / 2 : ℝ)) ∈ singleMaleGonosomalSimplex n :=
        ⟨hx_nonneg, by norm_num, by linarith, by linarith⟩
      have hpos := (hmaps hz).2.2.1
      simp only [normSingleMaleGonosomalOp_fst] at hpos
      have hrow0 : ∀ j : Fin n, ∑ i : Fin n, γ i j * x i = 0 := fun j ↦ by
        rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ by simp [x, hi])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
        have hj0 : γ i₀ j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hγ i₀ k).mp hγ_sum0 j (Finset.mem_univ j)
        simp [hj0]
      simp [hrow0] at hpos
  · intro hrow z hz
    obtain ⟨hx_nonneg, hu_pos, hx_pos, _⟩ := hz
    have hden_pos : 0 < z.2 * ∑ i : Fin n, z.1 i := mul_pos hu_pos hx_pos
    have hex_i₀ : ∃ i₀ : Fin n, 0 < z.1 i₀ := by
      by_contra! hall
      have h0 : ∑ i : Fin n, z.1 i = 0 :=
        le_antisymm (Finset.sum_nonpos fun i _ ↦ hall i) (le_of_lt hx_pos)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      exact div_nonneg (mul_nonneg (le_of_lt hu_pos)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ i j) (hx_nonneg i))) (le_of_lt hden_pos)
    · rw [normSingleMaleGonosomalOp_snd]
      refine div_pos (mul_pos hu_pos ?_) hden_pos
      have hle : γt i₀ * z.1 i₀ ≤ ∑ i : Fin n, γt i * z.1 i :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (hγt i) (hx_nonneg i)) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le (mul_pos (hrow i₀).2.1 hi₀) hle
    · simp only [normSingleMaleGonosomalOp, ← Finset.sum_div, ← Finset.mul_sum]
      refine div_pos (mul_pos hu_pos ?_) hden_pos
      rw [Finset.sum_comm]
      have hle : (∑ j : Fin n, γ i₀ j) * z.1 i₀ ≤
          ∑ i : Fin n, (∑ j : Fin n, γ i j) * z.1 i :=
        Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (Finset.sum_nonneg fun j _ ↦ hγ i j) (hx_nonneg i))
          (Finset.mem_univ i₀)
      have hterm : ∑ i : Fin n, ∑ j : Fin n, γ i j * z.1 i =
          ∑ i : Fin n, (∑ j : Fin n, γ i j) * z.1 i := by
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hterm]
      exact lt_of_lt_of_le (mul_pos (hrow i₀).2.2.1 hi₀) hle
    · simp only [normSingleMaleGonosomalOp, ← Finset.sum_div,
        ← Finset.mul_sum, ← add_div, ← mul_add]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      have hcomb : ∑ i : Fin n, ((∑ j : Fin n, γ i j * z.1 i) + γt i * z.1 i) =
          ∑ i : Fin n, z.1 i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul, ← add_mul, hsum i, one_mul]
      rw [hcomb]
      exact div_self (ne_of_gt hden_pos)

/-- Forward direction of Rozikov's fixed-point correspondence: every non-zero non-negative
fixed point `z` of `singleMaleGonosomalOp γ γt` has positive total mass `S = ∑ i, z.1 i + z.2 > 0`,
and its normalization `S⁻¹ • z` lies in `singleMaleGonosomalSimplex n` and is a fixed point of
`normSingleMaleGonosomalOp γ γt` (Rozikov 2019, Proposition 10.4). -/
theorem isFixedPt_normSingleMaleGonosomalOp_of_isFixedPt {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (hsum : ∀ i, ∑ j : Fin n, γ i j + γt i = 1)
    {z : (Fin n → ℝ) × ℝ} (hx : ∀ i : Fin n, 0 ≤ z.1 i) (hu : 0 ≤ z.2) (hz : z ≠ 0)
    (hfix : Function.IsFixedPt (singleMaleGonosomalOp γ γt) z) :
    ∃ _hS : 0 < ∑ i : Fin n, z.1 i + z.2,
      let w : (Fin n → ℝ) × ℝ :=
        (fun i ↦ (∑ k : Fin n, z.1 k + z.2)⁻¹ * z.1 i,
          (∑ k : Fin n, z.1 k + z.2)⁻¹ * z.2)
      w ∈ singleMaleGonosomalSimplex n ∧
        Function.IsFixedPt (normSingleMaleGonosomalOp γ γt) w := by
  have hV1 : ∀ j, z.2 * ∑ i : Fin n, γ i j * z.1 i = z.1 j :=
    fun j ↦ congr_fun (congr_arg Prod.fst hfix) j
  have hV2 : z.2 * ∑ i : Fin n, γt i * z.1 i = z.2 := congr_arg Prod.snd hfix
  have hu_pos : 0 < z.2 := by
    refine lt_of_le_of_ne hu fun hu0 ↦ hz ?_
    ext j
    · rw [← hV1 j, ← hu0, zero_mul]; rfl
    · exact hu0.symm
  have hx_pos : 0 < ∑ i : Fin n, z.1 i := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hx i) fun hx0 ↦ ?_
    have hx_all0 : ∀ i : Fin n, z.1 i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp hx0.symm i (Finset.mem_univ i)
    have hu0 : z.2 = 0 := by
      rw [← hV2]
      simp [hx_all0]
    linarith
  have hS : 0 < ∑ i : Fin n, z.1 i + z.2 := add_pos hx_pos hu_pos
  have hS_ne : ∑ i : Fin n, z.1 i + z.2 ≠ 0 := ne_of_gt hS
  have hden_eq : z.2 * ∑ i : Fin n, z.1 i = ∑ i : Fin n, z.1 i + z.2 := by
    calc z.2 * ∑ i : Fin n, z.1 i
        = z.2 * ∑ i : Fin n, ((∑ j : Fin n, γ i j) + γt i) * z.1 i := by
            simp_rw [hsum, one_mul]
      _ = (∑ j : Fin n, z.2 * ∑ i : Fin n, γ i j * z.1 i) + z.2 * ∑ i : Fin n, γt i * z.1 i := by
            simp_rw [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
            rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j : Fin n, z.1 j + z.2 := by simp_rw [hV1, hV2]
  refine ⟨hS, ?_, ?_⟩
  · refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt hS)) (hx i),
      mul_pos (inv_pos.mpr hS) hu_pos, ?_, ?_⟩
    · rw [← Finset.mul_sum]
      exact mul_pos (inv_pos.mpr hS) hx_pos
    · rw [← Finset.mul_sum, ← mul_add, inv_mul_cancel₀ hS_ne]
  · ext j
    · simp only [normSingleMaleGonosomalOp_fst, ← Finset.mul_sum]
      have hnum : (∑ k, z.1 k + z.2)⁻¹ * z.2 *
          ∑ i, γ i j * ((∑ k, z.1 k + z.2)⁻¹ * z.1 i) =
          ((∑ k, z.1 k + z.2)⁻¹) ^ 2 * (z.2 * ∑ i, γ i j * z.1 i) := by
        simp_rw [← mul_left_comm (∑ k, z.1 k + z.2)⁻¹]
        rw [← Finset.mul_sum]
        ring
      have hden : (∑ k, z.1 k + z.2)⁻¹ * z.2 * ((∑ k, z.1 k + z.2)⁻¹ * ∑ i, z.1 i) =
          ((∑ k, z.1 k + z.2)⁻¹) ^ 2 * (z.2 * ∑ i, z.1 i) := by ring
      rw [hnum, hden, hV1 j, hden_eq]
      field_simp [hS_ne]
    · simp only [normSingleMaleGonosomalOp_snd, ← Finset.mul_sum]
      have hnum : (∑ k, z.1 k + z.2)⁻¹ * z.2 *
          ∑ i, γt i * ((∑ k, z.1 k + z.2)⁻¹ * z.1 i) =
          ((∑ k, z.1 k + z.2)⁻¹) ^ 2 * (z.2 * ∑ i, γt i * z.1 i) := by
        simp_rw [← mul_left_comm (∑ k, z.1 k + z.2)⁻¹]
        rw [← Finset.mul_sum]
        ring
      have hden : (∑ k, z.1 k + z.2)⁻¹ * z.2 * ((∑ k, z.1 k + z.2)⁻¹ * ∑ i, z.1 i) =
          ((∑ k, z.1 k + z.2)⁻¹) ^ 2 * (z.2 * ∑ i, z.1 i) := by ring
      rw [hnum, hden, hV2, hden_eq]
      field_simp [hS_ne]

/-- Rozikov's fixed-point bijection: a simplex state `w ∈ singleMaleGonosomalSimplex n` is a
fixed point of `normSingleMaleGonosomalOp γ γt` if and only if `w` is the normalization of a
non-zero non-negative fixed point `z` of `singleMaleGonosomalOp γ γt`
(Rozikov 2019, Proposition 10.4). -/
theorem isFixedPt_normSingleMaleGonosomalOp_iff {n : ℕ}
    (γ : Fin n → Fin n → ℝ) (γt : Fin n → ℝ)
    (hsum : ∀ i, ∑ j : Fin n, γ i j + γt i = 1)
    {w : (Fin n → ℝ) × ℝ} (hw : w ∈ singleMaleGonosomalSimplex n) :
    Function.IsFixedPt (normSingleMaleGonosomalOp γ γt) w ↔
      ∃ z : (Fin n → ℝ) × ℝ,
        (∀ i : Fin n, 0 ≤ z.1 i) ∧ 0 ≤ z.2 ∧ z ≠ 0 ∧
          Function.IsFixedPt (singleMaleGonosomalOp γ γt) z ∧
          (fun i ↦ (∑ k : Fin n, z.1 k + z.2)⁻¹ * z.1 i,
            (∑ k : Fin n, z.1 k + z.2)⁻¹ * z.2) = w := by
  constructor
  · intro hw_fix
    have hden_pos : 0 < w.2 * ∑ i : Fin n, w.1 i := mul_pos hw.2.1 hw.2.2.1
    have hden_ne : w.2 * ∑ i : Fin n, w.1 i ≠ 0 := ne_of_gt hden_pos
    let c : ℝ := (w.2 * ∑ i : Fin n, w.1 i)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hden_pos
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    let z : (Fin n → ℝ) × ℝ := (fun i ↦ c * w.1 i, c * w.2)
    have hV1_w : ∀ j, (w.2 * ∑ i, γ i j * w.1 i) / (w.2 * ∑ i, w.1 i) = w.1 j :=
      fun j ↦ congr_fun (congr_arg Prod.fst hw_fix) j
    have hV2_w : (w.2 * ∑ i, γt i * w.1 i) / (w.2 * ∑ i, w.1 i) = w.2 :=
      congr_arg Prod.snd hw_fix
    have hz_nonneg : ∀ i, 0 ≤ z.1 i := fun i ↦ mul_nonneg (le_of_lt hc_pos) (hw.1 i)
    have hz2_nonneg : 0 ≤ z.2 := mul_nonneg (le_of_lt hc_pos) (le_of_lt hw.2.1)
    have hz_ne : z ≠ 0 := by
      intro hz0
      have h2 : c * w.2 = 0 := congr_arg Prod.snd hz0
      exact mul_ne_zero hc_ne (ne_of_gt hw.2.1) h2
    have hz_fix : Function.IsFixedPt (singleMaleGonosomalOp γ γt) z := by
      ext j
      · simp only [singleMaleGonosomalOp_fst, z]
        simp_rw [← mul_left_comm c]
        rw [← Finset.mul_sum]
        have hstep : w.2 * ∑ i, γ i j * w.1 i = w.1 j * (w.2 * ∑ i, w.1 i) :=
          (div_eq_iff hden_ne).mp (hV1_w j)
        calc c * w.2 * (c * ∑ i, γ i j * w.1 i)
            = c ^ 2 * (w.2 * ∑ i, γ i j * w.1 i) := by ring
          _ = c ^ 2 * (w.1 j * (w.2 * ∑ i, w.1 i)) := by rw [hstep]
          _ = c * w.1 j * (c * (w.2 * ∑ i, w.1 i)) := by ring
          _ = c * w.1 j := by
              have hcancel : c * (w.2 * ∑ i, w.1 i) = 1 := inv_mul_cancel₀ hden_ne
              rw [hcancel, mul_one]
      · simp only [singleMaleGonosomalOp_snd, z]
        simp_rw [← mul_left_comm c]
        rw [← Finset.mul_sum]
        have hstep : w.2 * ∑ i, γt i * w.1 i = w.2 * (w.2 * ∑ i, w.1 i) :=
          (div_eq_iff hden_ne).mp hV2_w
        calc c * w.2 * (c * ∑ i, γt i * w.1 i)
            = c ^ 2 * (w.2 * ∑ i, γt i * w.1 i) := by ring
          _ = c ^ 2 * (w.2 * (w.2 * ∑ i, w.1 i)) := by rw [hstep]
          _ = c * w.2 * (c * (w.2 * ∑ i, w.1 i)) := by ring
          _ = c * w.2 := by
              have hcancel : c * (w.2 * ∑ i, w.1 i) = 1 := inv_mul_cancel₀ hden_ne
              rw [hcancel, mul_one]
    have hz_sum : ∑ k : Fin n, z.1 k + z.2 = c := by
      simp only [z, ← Finset.mul_sum, ← mul_add, hw.2.2.2, mul_one]
    refine ⟨z, hz_nonneg, hz2_nonneg, hz_ne, hz_fix, ?_⟩
    ext j
    · simp only [hz_sum, z, inv_mul_cancel_left₀ hc_ne]
    · simp only [hz_sum, z, inv_mul_cancel_left₀ hc_ne]
  · rintro ⟨z, hx, hu, hz, hz_fix, rfl⟩
    obtain ⟨_, _, hw_fix⟩ :=
      isFixedPt_normSingleMaleGonosomalOp_of_isFixedPt γ γt hsum hx hu hz hz_fix
    exact hw_fix

end EvolutionOperators

end NonAssocAlgebra
