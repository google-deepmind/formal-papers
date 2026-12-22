module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Row Bases, Row-Exchange Identities, Mixed Farkas Alternatives, and Basic Solutions

This module develops the finite-dimensional linear algebra, algebraic duality alternatives, and
basic-solution theory for mixed equality–inequality linear programs
$\min \{c \cdot x \mid A_i \cdot x = b_i\ (i \in E),\; A_i \cdot x \ge b_i\ (i \in I)\}$:

1. **Row-basis and row-exchange linear algebra over any field `K`**:
   row bases (`IsRowBasis`), induced bases (`IsRowBasis.rowBasis`), unique row-coordinate maps
   (`IsRowBasis.rowCoords`), the row-evaluation isomorphism (`IsRowBasis.mulVecEquiv`), unique basic
   solutions (`IsRowBasis.basicSol`), the row-exchange basis theorem (`IsRowBasis.exchange`), exact
   pivoted coordinate updates (`IsRowBasis.rowCoords_exchange_enter`,
   `IsRowBasis.rowCoords_exchange_old`, `IsRowBasis.rowCoords_exchange_leaving_enter`,
   `IsRowBasis.rowCoords_exchange_leaving_old`), and basic-solution linear-functional pivot formulas
   (`IsRowBasis.dotProduct_basicSol_exchange_sub`,
   `IsRowBasis.row_leaving_dotProduct_basicSol_exchange`).
2. **Farkas alternatives for general and mixed systems over any linearly ordered field `K`**:
   homogeneous nonnegativity alternative (`xor_exists_mulVec_nonneg_dotProduct_neg`), mixed
   equality–inequality Farkas alternatives in matrix form (`xor_mixed_farkas_le`,
   `xor_mixed_farkas_ge`) and finset-indexed row form (`xor_finset_farkas_le`,
   `xor_finset_farkas_ge`).
3. **Mixed equality–inequality linear programs and the Fundamental Theorem of LP**:
   mixed feasibility (`IsMixedFeasible`), mixed basic feasibility (`IsMixedBasicFeasible`), mixed
   optimality (`IsMixedOptimal`), mixed basic optimality (`IsMixedBasicOptimal`), dual-cone
   optimality sufficiency (`isMixedOptimal_of_dual_cone`), and attainment of basic feasible and
   basic optimal solutions on line-free mixed polyhedra
   (`exists_isMixedBasicFeasible_of_isMixedFeasible`,
   `exists_isMixedBasicOptimal_of_isMixedOptimal`).
4. **Nontrivial `Fin 2 → ℝ` witnesses**: positive and sharp negative separation witnesses for every
   predicate and row-exchange witness on `Fin 2 → ℝ`.

## Main declarations

- `LinearProgramming.IsRowBasis`, `LinearProgramming.IsRowBasis.rowBasis`,
  `LinearProgramming.IsRowBasis.rowCoords`, `LinearProgramming.IsRowBasis.mulVecEquiv`,
  `LinearProgramming.IsRowBasis.basicSol`, `LinearProgramming.IsRowBasis.basicSol_spec`,
  `LinearProgramming.IsRowBasis.dotProduct_basicSol`.
- `LinearProgramming.IsRowBasis.exchange`, `LinearProgramming.IsRowBasis.rowCoords_exchange_enter`,
  `LinearProgramming.IsRowBasis.rowCoords_exchange_old`,
  `LinearProgramming.IsRowBasis.rowCoords_exchange_leaving_enter`,
  `LinearProgramming.IsRowBasis.rowCoords_exchange_leaving_old`,
  `LinearProgramming.IsRowBasis.dotProduct_basicSol_exchange_sub`,
  `LinearProgramming.IsRowBasis.row_leaving_dotProduct_basicSol_exchange`.
- `LinearProgramming.xor_exists_mulVec_nonneg_dotProduct_neg`,
  `LinearProgramming.xor_mixed_farkas_le`, `LinearProgramming.xor_mixed_farkas_ge`,
  `LinearProgramming.xor_finset_farkas_le`, `LinearProgramming.xor_finset_farkas_ge`.
- `LinearProgramming.IsMixedFeasible`, `LinearProgramming.IsMixedBasicFeasible`,
  `LinearProgramming.IsMixedOptimal`, `LinearProgramming.IsMixedBasicOptimal`,
  `LinearProgramming.isMixedOptimal_of_dual_cone`,
  `LinearProgramming.exists_isMixedBasicFeasible_of_isMixedFeasible`,
  `LinearProgramming.exists_isMixedBasicOptimal_of_isMixedOptimal`.

## References

* Yaguang Yang, *On the facet pivot simplex method for linear programming*, arXiv:2107.08468
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Row bases, coordinates, and basic solutions over a field -/

section RowBasis

variable {ι d K : Type*} [Fintype d] [Field K]

/-- A finite subset `B` of row indices of `A : Matrix ι d K` is a *row basis* if `B.card` equals
the column dimension `Fintype.card d` and the indexed rows `fun i : B ↦ A i` are linearly
independent over `K`. -/
def IsRowBasis (A : Matrix ι d K) (B : Finset ι) : Prop :=
  B.card = Fintype.card d ∧ LinearIndependent K (fun i : B ↦ A i)

lemma isRowBasis_def (A : Matrix ι d K) (B : Finset ι) :
    IsRowBasis A B = (B.card = Fintype.card d ∧ LinearIndependent K (fun i : B ↦ A i)) := rfl

variable {A : Matrix ι d K} {B : Finset ι}

@[simp, grind =] lemma isRowBasis_iff :
    IsRowBasis A B ↔ B.card = Fintype.card d ∧ LinearIndependent K (fun i : B ↦ A i) := .rfl

/-- The cardinality of a row basis equals `Fintype.card d`. -/
theorem IsRowBasis.card_eq (hB : IsRowBasis A B) : B.card = Fintype.card d := hB.1

/-- The rows indexed by a row basis are linearly independent over `K`. -/
theorem IsRowBasis.linearIndependent (hB : IsRowBasis A B) :
    LinearIndependent K (fun i : B ↦ A i) := hB.2

/-- The rows indexed by a row basis span `d → K`. -/
theorem IsRowBasis.span_eq_top (hB : IsRowBasis A B) :
    Submodule.span K (Set.range fun i : B ↦ A i) = ⊤ :=
  hB.linearIndependent.span_eq_top_of_card_eq_finrank'
    ((Fintype.card_coe B).trans (hB.card_eq.trans (Module.finrank_pi K).symm))

/-- The `Module.Basis` of `d → K` formed by the rows of `A` indexed by a row basis `B`. -/
noncomputable def IsRowBasis.rowBasis (hB : IsRowBasis A B) : Module.Basis B K (d → K) :=
  Module.Basis.mk hB.linearIndependent hB.span_eq_top.ge

@[simp, grind =] lemma IsRowBasis.rowBasis_apply (hB : IsRowBasis A B) (i : B) :
    hB.rowBasis i = A i :=
  congrFun (Module.Basis.coe_mk hB.linearIndependent hB.span_eq_top.ge) i

/-- The coordinate vector of `v : d → K` with respect to the row basis `B` of `A`. -/
noncomputable def IsRowBasis.rowCoords (hB : IsRowBasis A B) (v : d → K) : B → K :=
  fun i ↦ hB.rowBasis.repr v i

lemma IsRowBasis.rowCoords_def (hB : IsRowBasis A B) (v : d → K) :
    hB.rowCoords v = fun i ↦ hB.rowBasis.repr v i := rfl

/-- Any vector `v : d → K` equals the linear combination of rows in `B` weighted by
`hB.rowCoords v`. -/
theorem IsRowBasis.sum_rowCoords_smul (hB : IsRowBasis A B) (v : d → K) :
    ∑ i : B, hB.rowCoords v i • A i = v := by
  simpa only [rowCoords, rowBasis_apply] using hB.rowBasis.sum_repr v

/-- Row coordinates with respect to a row basis are uniquely determined by linear combination. -/
theorem IsRowBasis.rowCoords_unique (hB : IsRowBasis A B) {v : d → K} {y : B → K}
    (hy : ∑ i : B, y i • A i = v) : y = hB.rowCoords v := by
  have hzero : ∑ i : B, (y i - hB.rowCoords v i) • A i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hy, hB.sum_rowCoords_smul, sub_self]
  ext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hB.linearIndependent _ hzero i)

/-- The row coordinate of a basis row `A i` (`i : B`) at its own index `i` is `1`. -/
@[simp] theorem IsRowBasis.rowCoords_row_self (hB : IsRowBasis A B) (i : B) :
    hB.rowCoords (A i) i = 1 := by
  simpa [rowCoords, rowBasis_apply] using congrArg (fun f ↦ f i) (hB.rowBasis.repr_self i)

/-- The row coordinate of a basis row `A i` (`i : B`) at any distinct basis index `j ≠ i` is
`0`. -/
theorem IsRowBasis.rowCoords_row_of_ne (hB : IsRowBasis A B) {i j : B} (h : j ≠ i) :
    hB.rowCoords (A i) j = 0 := by
  simpa [rowCoords, rowBasis_apply, Finsupp.single_apply, h.symm] using
    congrArg (fun f ↦ f j) (hB.rowBasis.repr_self i)

/-- The row coordinate vector of a basis row `A i` (`i ∈ B`) is the Kronecker delta at
`⟨i, hi⟩`. -/
theorem IsRowBasis.rowCoords_row_eq_single [DecidableEq ι] (hB : IsRowBasis A B) {i : ι}
    (hi : i ∈ B) (j : B) :
    hB.rowCoords (A i) j = if j = ⟨i, hi⟩ then 1 else 0 := by
  by_cases hji : j = ⟨i, hi⟩
  · subst hji; simpa using hB.rowCoords_row_self ⟨i, hi⟩
  · simpa [hji] using hB.rowCoords_row_of_ne hji

/-- Row coordinates are additive in the vector argument. -/
theorem IsRowBasis.rowCoords_add (hB : IsRowBasis A B) (u v : d → K) :
    hB.rowCoords (u + v) = hB.rowCoords u + hB.rowCoords v := by
  ext i; simp [rowCoords]

/-- Row coordinates are homogeneous in the vector argument. -/
theorem IsRowBasis.rowCoords_smul (hB : IsRowBasis A B) (c : K) (v : d → K) :
    hB.rowCoords (c • v) = c • hB.rowCoords v := by
  ext i; simp [rowCoords]

/-- Row coordinates of the zero vector vanish identically. -/
@[simp] theorem IsRowBasis.rowCoords_zero (hB : IsRowBasis A B) :
    hB.rowCoords 0 = 0 := by
  ext i; simp [rowCoords]

/-- Row coordinates preserve negation. -/
theorem IsRowBasis.rowCoords_neg (hB : IsRowBasis A B) (v : d → K) :
    hB.rowCoords (-v) = -hB.rowCoords v := by
  ext i; simp [rowCoords]

/-- Row coordinates preserve subtraction. -/
theorem IsRowBasis.rowCoords_sub (hB : IsRowBasis A B) (u v : d → K) :
    hB.rowCoords (u - v) = hB.rowCoords u - hB.rowCoords v := by
  ext i; simp [rowCoords]

/-- Evaluating the rows of a row basis `B` defines a bijection `(d → K) → (B → K)`. -/
theorem IsRowBasis.bijective_mulVec (hB : IsRowBasis A B) :
    Function.Bijective (fun (x : d → K) (i : B) ↦ A i ⬝ᵥ x) := by
  let L : (d → K) →ₗ[K] (B → K) :=
    { toFun := fun x i ↦ A i ⬝ᵥ x
      map_add' := fun x y ↦ funext fun i ↦ dotProduct_add (A i) x y
      map_smul' := fun c x ↦ funext fun i ↦ dotProduct_smul c (A i) x }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdot : ∀ v : d → K, v ⬝ᵥ x = 0 := fun v ↦ by
      rw [← hB.sum_rowCoords_smul v, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : A i ⬝ᵥ x = 0 := congrFun hx i
      rw [smul_dotProduct, smul_eq_mul, hi, mul_zero]
    classical
    ext j
    simpa [dotProduct, Pi.single_apply] using hdot (Pi.single j 1)
  have hdim : Module.finrank K (d → K) = Module.finrank K (B → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, hB.card_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The linear isomorphism `(d → K) ≃ₗ[K] (B → K)` evaluating each basis row of `A` against a
vector `x`. -/
noncomputable def IsRowBasis.mulVecEquiv (hB : IsRowBasis A B) : (d → K) ≃ₗ[K] (B → K) :=
  LinearEquiv.ofBijective
    ({ toFun := fun (x : d → K) (i : B) ↦ A i ⬝ᵥ x
       map_add' := fun x y ↦ funext fun i ↦ dotProduct_add (A i) x y
       map_smul' := fun c x ↦ funext fun i ↦ dotProduct_smul c (A i) x } : (d → K) →ₗ[K] (B → K))
    hB.bijective_mulVec

@[simp, grind =] lemma IsRowBasis.mulVecEquiv_apply (hB : IsRowBasis A B) (x : d → K) (i : B) :
    hB.mulVecEquiv x i = A i ⬝ᵥ x :=
  rfl

/-- The unique basic solution `x : d → K` satisfying `A i ⬝ᵥ x = b i` for all `i ∈ B`. -/
noncomputable def IsRowBasis.basicSol (hB : IsRowBasis A B) (b : ι → K) : d → K :=
  hB.mulVecEquiv.symm (fun i : B ↦ b i)

lemma IsRowBasis.basicSol_def (hB : IsRowBasis A B) (b : ι → K) :
    hB.basicSol b = hB.mulVecEquiv.symm (fun i : B ↦ b i) := rfl

/-- The basic solution `hB.basicSol b` satisfies `A i ⬝ᵥ hB.basicSol b = b i` for every
`i ∈ B`. -/
theorem IsRowBasis.basicSol_spec (hB : IsRowBasis A B) (b : ι → K) {i : ι} (hi : i ∈ B) :
    A i ⬝ᵥ hB.basicSol b = b i := by
  simpa [basicSol] using congrFun (hB.mulVecEquiv.apply_symm_apply fun j : B ↦ b j) ⟨i, hi⟩

/-- Any vector matching `b` on all rows of a row basis `B` equals `hB.basicSol b`. -/
theorem IsRowBasis.basicSol_eq_of_forall_eq (hB : IsRowBasis A B) {b : ι → K} {x : d → K}
    (hx : ∀ i ∈ B, A i ⬝ᵥ x = b i) : x = hB.basicSol b :=
  hB.mulVecEquiv.injective <| funext fun ⟨i, hi⟩ ↦ by
    rw [mulVecEquiv_apply, mulVecEquiv_apply, hx i hi, hB.basicSol_spec b hi]

/-- A row basis `B` determines a unique solution `x : d → K` to the active linear system
`∀ i ∈ B, A i ⬝ᵥ x = b i`. -/
theorem IsRowBasis.existsUnique_basicSol (hB : IsRowBasis A B) (b : ι → K) :
    ∃! x : d → K, ∀ i ∈ B, A i ⬝ᵥ x = b i :=
  ⟨hB.basicSol b, fun _ hi ↦ hB.basicSol_spec b hi, fun _ hx ↦ hB.basicSol_eq_of_forall_eq hx⟩

/-- Pairing any vector `v : d → K` with the basic solution `hB.basicSol b` equals the weighted sum
of right-hand side entries `∑ i : B, hB.rowCoords v i * b i`. -/
theorem IsRowBasis.dotProduct_basicSol (hB : IsRowBasis A B) (b : ι → K) (v : d → K) :
    v ⬝ᵥ hB.basicSol b = ∑ i : B, hB.rowCoords v i * b i := by
  conv_lhs => rw [← hB.sum_rowCoords_smul v]
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct, smul_eq_mul, hB.basicSol_spec b
      i.property]

/-! ### Row-exchange basis theorem and pivot update identities -/

section Exchange

variable [DecidableEq ι]

private lemma sum_coe_eq_add_sum_erase {M : Type*} [AddCommMonoid M] {S : Finset ι} {q : ι}
    (hq : q ∈ S) (f : S → M) (g : ι → M) (hfg : ∀ i : S, f i = g i) :
    ∑ i : S, f i = g q + ∑ i ∈ S.erase q, g i := by
  calc ∑ i : S, f i
      = ∑ i ∈ S.attach, g i := Finset.sum_congr rfl fun i _ ↦ hfg i
    _ = ∑ i ∈ S, g i := Finset.sum_attach S g
    _ = g q + ∑ i ∈ S.erase q, g i := (Finset.add_sum_erase S g hq).symm

/-- **Row-exchange basis theorem.** Replacing a basis row `q ∈ B` by a non-basis row `p ∉ B`
whose `q`-coordinate `hB.rowCoords (A p) ⟨q, hq⟩` is nonzero yields a new row basis
`insert p (B.erase q)`. -/
theorem IsRowBasis.exchange (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B) (hq : q ∈ B)
    (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) :
    IsRowBasis A (insert p (B.erase q)) := by
  let B' : Finset ι := insert p (B.erase q)
  have hp_not_erase : p ∉ B.erase q := fun h ↦ hp (Finset.mem_of_mem_erase h)
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hp_not_erase, Finset.card_erase_add_one hq, hB.card_eq]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    let gExt : ι → K := fun i ↦ if h : i ∈ B' then g ⟨i, h⟩ else 0
    let yExt : ι → K := fun i ↦ if h : i ∈ B then hB.rowCoords (A p) ⟨i, h⟩ else 0
    have hAp : A p = yExt q • A q + ∑ i ∈ B.erase q, yExt i • A i := by
      rw [← hB.sum_rowCoords_smul (A p)]
      exact sum_coe_eq_add_sum_erase hq _ (fun i ↦ yExt i • A i) fun i ↦ by simp [yExt, i.property]
    have hg_split :
        (∑ i : B', g i • A i) = gExt p • A p + ∑ i ∈ B.erase q, gExt i • A i := by
      have heq : (∑ i : B', g i • A i) = ∑ i ∈ B', gExt i • A i := by
        rw [← Finset.sum_attach B' (fun i ↦ gExt i • A i)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [gExt, i.property]
      rw [heq, Finset.sum_insert hp_not_erase]
    let cExt : ι → K := fun i ↦
      if i = q then gExt p * yExt q else gExt p * yExt i + gExt i
    have hcomb : ∑ i : B, cExt i • A i = 0 := by
      rw [sum_coe_eq_add_sum_erase hq _ (fun i ↦ cExt i • A i) fun _ ↦ rfl]
      have hqterm : cExt q • A q = (gExt p * yExt q) • A q := by simp [cExt]
      have hrest :
          ∑ i ∈ B.erase q, cExt i • A i =
            ∑ i ∈ B.erase q, (gExt p * yExt i) • A i + ∑ i ∈ B.erase q, gExt i • A i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [cExt, (Finset.mem_erase.mp hi).1, add_smul]
      have hAp' :
          gExt p • A p =
            (gExt p * yExt q) • A q + ∑ i ∈ B.erase q, (gExt p * yExt i) • A i := by
        rw [hAp, smul_add, smul_smul, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
      rw [hqterm, hrest, ← add_assoc, ← hAp', ← hg_split, hg]
    have hc0 := Fintype.linearIndependent_iff.mp hB.linearIndependent (fun i : B ↦ cExt i) hcomb
    have hgp : gExt p = 0 := by
      have hcq := hc0 ⟨q, hq⟩
      simp only [cExt, ↓reduceIte, yExt, hq, ↓reduceDIte] at hcq
      exact (mul_eq_zero.mp hcq).resolve_right hy
    intro ⟨j, hj⟩
    have hgj : gExt j = g ⟨j, hj⟩ := by
      dsimp only [gExt]; split_ifs with h
      · rfl
      · exact absurd hj h
    by_cases hjp : j = p
    · subst hjp; rwa [← hgj]
    · have hj_erase : j ∈ B.erase q := (Finset.mem_insert.mp hj).resolve_left hjp
      have hcj := hc0 ⟨j, Finset.mem_of_mem_erase hj_erase⟩
      have hjq : j ≠ q := (Finset.mem_erase.mp hj_erase).1
      rw [← hgj]
      simpa [cExt, hjq, hgp] using hcj

private theorem IsRowBasis.rowCoords_exchange_eq (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B)
    (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) (v : d → K) :
    (hB.exchange hp hq hy).rowCoords v = fun (k : (insert p (B.erase q) : Finset ι)) ↦
      if hkp : (k : ι) = p then
        hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩
      else
        have hkB : (k : ι) ∈ B :=
          Finset.mem_of_mem_erase ((Finset.mem_insert.mp k.property).resolve_left hkp)
        hB.rowCoords v ⟨k, hkB⟩ -
          hB.rowCoords (A p) ⟨k, hkB⟩ *
            (hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩) := by
  let B' : Finset ι := insert p (B.erase q)
  have hp_not_erase : p ∉ B.erase q := fun h ↦ hp (Finset.mem_of_mem_erase h)
  let α : K := hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩
  let cv : ι → K := fun i ↦ if h : i ∈ B then hB.rowCoords v ⟨i, h⟩ else 0
  let cp : ι → K := fun i ↦ if h : i ∈ B then hB.rowCoords (A p) ⟨i, h⟩ else 0
  let yExt : ι → K := fun i ↦ if i = p then α else cv i - cp i * α
  symm
  refine (hB.exchange hp hq hy).rowCoords_unique ?_
  have hsum_y :
      (∑ k : B', (if hkp : (k : ι) = p then α
        else
          have hkB : (k : ι) ∈ B :=
            Finset.mem_of_mem_erase ((Finset.mem_insert.mp k.property).resolve_left hkp)
          hB.rowCoords v ⟨k, hkB⟩ - hB.rowCoords (A p) ⟨k, hkB⟩ * α) • A k) =
        ∑ i ∈ B', yExt i • A i := by
    rw [← Finset.sum_attach B' (fun i ↦ yExt i • A i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkp : (k : ι) = p
    · simp [yExt, hkp]
    · have hkB : (k : ι) ∈ B :=
        Finset.mem_of_mem_erase ((Finset.mem_insert.mp k.property).resolve_left hkp)
      simp [yExt, cv, cp, hkp, hkB]
  have hAp : A p = cp q • A q + ∑ i ∈ B.erase q, cp i • A i := by
    rw [← hB.sum_rowCoords_smul (A p)]
    exact sum_coe_eq_add_sum_erase hq _ (fun i ↦ cp i • A i) fun i ↦ by simp [cp, i.property]
  have hv : v = cv q • A q + ∑ i ∈ B.erase q, cv i • A i := by
    rw [← hB.sum_rowCoords_smul v]
    exact sum_coe_eq_add_sum_erase hq _ (fun i ↦ cv i • A i) fun i ↦ by simp [cv, i.property]
  have hrest :
      ∑ i ∈ B.erase q, yExt i • A i =
        ∑ i ∈ B.erase q, cv i • A i - ∑ i ∈ B.erase q, (α * cp i) • A i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hip : i ≠ p := fun h ↦ hp (h ▸ Finset.mem_of_mem_erase hi)
    simp [yExt, hip, sub_smul, mul_comm]
  have hαcp : α * cp q = cv q := by
    simp only [α, cp, cv, hq, ↓reduceDIte]
    exact div_mul_cancel₀ _ hy
  rw [hsum_y, Finset.sum_insert hp_not_erase]
  simp only [yExt, ↓reduceIte]
  rw [hAp, smul_add, smul_smul, hαcp, Finset.smul_sum]
  have hsmul : ∑ i ∈ B.erase q, α • (cp i • A i) = ∑ i ∈ B.erase q, (α * cp i) • A i :=
    Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  rw [hsmul, hrest, add_assoc, add_sub_cancel, ← hv]

/-- Coordinate on the entering row `p` after replacing `q ∈ B` by `p ∉ B`. -/
theorem IsRowBasis.rowCoords_exchange_enter (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B)
    (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) (v : d → K) :
    (hB.exchange hp hq hy).rowCoords v ⟨p, Finset.mem_insert_self p _⟩ =
      hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩ := by
  have h := congrFun (hB.rowCoords_exchange_eq hp hq hy v)
    (⟨p, Finset.mem_insert_self p (B.erase q)⟩ : (insert p (B.erase q) : Finset ι))
  simpa using h

/-- Coordinate on a retained row `j ∈ B` (`j ≠ q`) after replacing `q ∈ B` by `p ∉ B`. -/
theorem IsRowBasis.rowCoords_exchange_old (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B)
    (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) (v : d → K) {j : ι} (hj : j ∈ B)
    (hjq : j ≠ q) :
    (hB.exchange hp hq hy).rowCoords v
        ⟨j, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjq, hj⟩)⟩ =
      hB.rowCoords v ⟨j, hj⟩ -
        hB.rowCoords (A p) ⟨j, hj⟩ *
          (hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩) := by
  have hjp : j ≠ p := fun h ↦ hp (h ▸ hj)
  have h := congrFun (hB.rowCoords_exchange_eq hp hq hy v)
    (⟨j, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjq, hj⟩)⟩ :
      (insert p (B.erase q) : Finset ι))
  simpa [hjp] using h

/-- Coordinate of the leaving row `A q` on the entering row `p` after exchanging `q` for `p`. -/
theorem IsRowBasis.rowCoords_exchange_leaving_enter (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B)
    (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) :
    (hB.exchange hp hq hy).rowCoords (A q) ⟨p, Finset.mem_insert_self p _⟩ =
      1 / hB.rowCoords (A p) ⟨q, hq⟩ := by
  rw [hB.rowCoords_exchange_enter hp hq hy (A q), hB.rowCoords_row_self ⟨q, hq⟩]

/-- Coordinate of the leaving row `A q` on a retained row `j ∈ B` (`j ≠ q`) after exchanging `q`
for `p`. -/
theorem IsRowBasis.rowCoords_exchange_leaving_old (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B)
    (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) {j : ι} (hj : j ∈ B) (hjq : j ≠ q) :
    (hB.exchange hp hq hy).rowCoords (A q)
        ⟨j, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hjq, hj⟩)⟩ =
      -(hB.rowCoords (A p) ⟨j, hj⟩ / hB.rowCoords (A p) ⟨q, hq⟩) := by
  have hne : (⟨j, hj⟩ : B) ≠ ⟨q, hq⟩ := fun h ↦ hjq (congrArg Subtype.val h)
  rw [hB.rowCoords_exchange_old hp hq hy (A q) hj hjq, hB.rowCoords_row_self ⟨q, hq⟩,
    hB.rowCoords_row_of_ne hne]
  ring

/-- **Pivot identity for linear functionals on basic solutions.** Exchanging row `q ∈ B` for `p ∉ B`
changes `v ⬝ᵥ basicSol b` by
`(rowCoords v q / rowCoords (A p) q) * (b p - A p ⬝ᵥ basicSol b)`. -/
theorem IsRowBasis.dotProduct_basicSol_exchange_sub (hB : IsRowBasis A B) {p q : ι} (hp : p ∉ B)
    (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) (b : ι → K) (v : d → K) :
    v ⬝ᵥ (hB.exchange hp hq hy).basicSol b - v ⬝ᵥ hB.basicSol b =
      (hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩) *
        (b p - A p ⬝ᵥ hB.basicSol b) := by
  let B' : Finset ι := insert p (B.erase q)
  have hp_not_erase : p ∉ B.erase q := fun h ↦ hp (Finset.mem_of_mem_erase h)
  let α : K := hB.rowCoords v ⟨q, hq⟩ / hB.rowCoords (A p) ⟨q, hq⟩
  let cv : ι → K := fun i ↦ if h : i ∈ B then hB.rowCoords v ⟨i, h⟩ else 0
  let cp : ι → K := fun i ↦ if h : i ∈ B then hB.rowCoords (A p) ⟨i, h⟩ else 0
  let yExt : ι → K := fun i ↦ if i = p then α else cv i - cp i * α
  have hnew :
      v ⬝ᵥ (hB.exchange hp hq hy).basicSol b =
        α * b p + ∑ i ∈ B.erase q, (cv i - cp i * α) * b i := by
    rw [(hB.exchange hp hq hy).dotProduct_basicSol b v]
    have hsum :
        (∑ k : B', (hB.exchange hp hq hy).rowCoords v k * b k) = ∑ i ∈ B', yExt i * b i := by
      rw [← Finset.sum_attach B' (fun i ↦ yExt i * b i)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [congrFun (hB.rowCoords_exchange_eq hp hq hy v) k]
      by_cases hkp : (k : ι) = p
      · simp [yExt, α, hkp]
      · have hkB : (k : ι) ∈ B :=
          Finset.mem_of_mem_erase ((Finset.mem_insert.mp k.property).resolve_left hkp)
        simp [yExt, cv, cp, α, hkp, hkB]
    rw [hsum, Finset.sum_insert hp_not_erase]
    simp only [yExt, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hip : i ≠ p := fun h ↦ hp (h ▸ Finset.mem_of_mem_erase hi)
    simp [hip]
  have hold_v : v ⬝ᵥ hB.basicSol b = cv q * b q + ∑ i ∈ B.erase q, cv i * b i := by
    rw [hB.dotProduct_basicSol b v]
    exact sum_coe_eq_add_sum_erase hq _ (fun i ↦ cv i * b i) fun i ↦ by simp [cv, i.property]
  have hold_p : A p ⬝ᵥ hB.basicSol b = cp q * b q + ∑ i ∈ B.erase q, cp i * b i := by
    rw [hB.dotProduct_basicSol b (A p)]
    exact sum_coe_eq_add_sum_erase hq _ (fun i ↦ cp i * b i) fun i ↦ by simp [cp, i.property]
  have hsplit :
      ∑ i ∈ B.erase q, (cv i - cp i * α) * b i =
        ∑ i ∈ B.erase q, cv i * b i - α * ∑ i ∈ B.erase q, cp i * b i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hαcp : α * cp q = cv q := by
    simp only [α, cp, cv, hq, ↓reduceDIte]
    exact div_mul_cancel₀ _ hy
  rw [hnew, hsplit, hold_v, hold_p]
  calc
    α * b p + (∑ i ∈ B.erase q, cv i * b i - α * ∑ i ∈ B.erase q, cp i * b i) -
        (cv q * b q + ∑ i ∈ B.erase q, cv i * b i)
      = α * (b p - (cp q * b q + ∑ i ∈ B.erase q, cp i * b i)) +
          (α * cp q - cv q) * b q := by ring
    _ = α * (b p - (cp q * b q + ∑ i ∈ B.erase q, cp i * b i)) := by rw [hαcp]; ring

/-- Value of the leaving row functional `A q` at the exchanged basic solution. -/
theorem IsRowBasis.row_leaving_dotProduct_basicSol_exchange (hB : IsRowBasis A B) {p q : ι}
    (hp : p ∉ B) (hq : q ∈ B) (hy : hB.rowCoords (A p) ⟨q, hq⟩ ≠ 0) (b : ι → K) :
    A q ⬝ᵥ (hB.exchange hp hq hy).basicSol b =
      (1 / hB.rowCoords (A p) ⟨q, hq⟩) * (b p - A p ⬝ᵥ hB.basicSol b) + b q := by
  have h := hB.dotProduct_basicSol_exchange_sub hp hq hy b (A q)
  rw [hB.basicSol_spec b hq, hB.rowCoords_row_self ⟨q, hq⟩] at h
  exact eq_add_of_sub_eq h

end Exchange

end RowBasis

/-! ### Farkas alternatives for general and mixed linear systems -/

section Farkas

private lemma submatrix_transpose_mulVec_eq_sum {ι d K : Type*} [CommSemiring K]
    (A : Matrix ι d K) (S : Finset ι) (y : S → K) :
    (A.submatrix (Subtype.val : S → ι) id)ᵀ *ᵥ y = ∑ i : S, y i • A i := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

variable {m n d ι K : Type*} [Fintype d] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Homogeneous Farkas alternative (nonnegative-cone form).** Over any linearly ordered field
`K`, either there exists `x : d → K` with `0 ≤ A *ᵥ x` and `c ⬝ᵥ x < 0`, or there exists
`y : n → K` with `Aᵀ *ᵥ y = c` and `0 ≤ y`, and never both. -/
theorem xor_exists_mulVec_nonneg_dotProduct_neg [Fintype n] (A : Matrix n d K) (c : d → K) :
    Xor (∃ x : d → K, 0 ≤ A *ᵥ x ∧ c ⬝ᵥ x < 0) (∃ y : n → K, Aᵀ *ᵥ y = c ∧ 0 ≤ y) := by
  rw [xor_iff_iff_not, iff_not_comm]
  have hhom := (-A).farkas_homogeneous (-c)
  have hlhs :
      (∃ u : n → K, 0 ≤ u ∧ (-A)ᵀ *ᵥ u = -c) ↔ ∃ y : n → K, Aᵀ *ᵥ y = c ∧ 0 ≤ y := by
    refine exists_congr fun y ↦ ?_
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_inj, and_comm]
  have hrhs :
      (∀ x : d → K, (-A) *ᵥ x ≤ 0 → (-c) ⬝ᵥ x ≤ 0) ↔ ¬ ∃ x : d → K, 0 ≤ A *ᵥ x ∧ c ⬝ᵥ x < 0 := by
    push Not
    refine forall_congr' fun x ↦ ?_
    rw [Matrix.neg_mulVec, neg_dotProduct, neg_nonpos, neg_nonpos]
  exact hlhs.symm.trans (hhom.trans hrhs)

/-- **Mixed equality–inequality Farkas alternative (`≤` form).** Over any linearly ordered field
`K`, either there exists `w` with `AE *ᵥ w = 0`, `AI *ᵥ w ≤ 0`, and `a ⬝ᵥ w < 0`, or there exist
`yE` and `yI ≥ 0` with `AEᵀ *ᵥ yE - AIᵀ *ᵥ yI = a`, and never both. -/
theorem xor_mixed_farkas_le [Fintype m] [Fintype n]
    (AE : Matrix m d K) (AI : Matrix n d K) (a : d → K) :
    Xor (∃ w : d → K, AE *ᵥ w = 0 ∧ AI *ᵥ w ≤ 0 ∧ a ⬝ᵥ w < 0)
      (∃ (yE : m → K) (yI : n → K), AEᵀ *ᵥ yE - AIᵀ *ᵥ yI = a ∧ 0 ≤ yI) := by
  let M : Matrix ((m ⊕ m) ⊕ n) d K := Matrix.of fun r j ↦
    match r with
    | .inl (.inl i) => AE i j
    | .inl (.inr i) => -AE i j
    | .inr i => -AI i j
  have hP : (∃ w : d → K, 0 ≤ M *ᵥ w ∧ a ⬝ᵥ w < 0) ↔
      ∃ w : d → K, AE *ᵥ w = 0 ∧ AI *ᵥ w ≤ 0 ∧ a ⬝ᵥ w < 0 := by
    refine exists_congr fun w ↦ ?_
    rw [← and_assoc]
    refine and_congr_left fun _ ↦ ⟨fun hMw ↦ ?_, fun ⟨hAE, hAI⟩ r ↦ ?_⟩
    · refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun i ↦ ?_⟩
      · simpa [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using hMw (.inl (.inr i))
      · simpa [M, Matrix.mulVec, dotProduct] using hMw (.inl (.inl i))
      · simpa [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using hMw (.inr i)
    · rcases r with (i | i) | i
      · simpa [M, Matrix.mulVec, dotProduct] using (congrFun hAE i).ge
      · simpa [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using (congrFun hAE i).le
      · simpa [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using hAI i
  have hQ : (∃ y : (m ⊕ m) ⊕ n → K, Mᵀ *ᵥ y = a ∧ 0 ≤ y) ↔
      ∃ (yE : m → K) (yI : n → K), AEᵀ *ᵥ yE - AIᵀ *ᵥ yI = a ∧ 0 ≤ yI := by
    constructor
    · rintro ⟨y, hMy, hy0⟩
      let yE : m → K := fun i ↦ y (.inl (.inl i)) - y (.inl (.inr i))
      refine ⟨yE, fun i ↦ y (.inr i), funext fun j ↦ ?_, fun i ↦ hy0 (.inr i)⟩
      have hj := congrFun hMy j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib] at hj
      have hAE : (AEᵀ *ᵥ yE) j =
          (∑ i : m, AE i j * y (.inl (.inl i))) - ∑ i : m, AE i j * y (.inl (.inr i)) := by
        simp [yE, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      change (AEᵀ *ᵥ yE) j - (∑ i : n, AI i j * y (.inr i)) = a j
      linarith
    · rintro ⟨yE, yI, hEq, hyI⟩
      let y : (m ⊕ m) ⊕ n → K := fun r ↦
        match r with
        | .inl (.inl i) => max (yE i) 0
        | .inl (.inr i) => max (-yE i) 0
        | .inr i => yI i
      refine ⟨y, funext fun j ↦ ?_, fun r ↦ ?_⟩
      · have hj := congrFun hEq j
        simp only [M, y, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
          Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib]
        have hsplit : ∀ i : m, max (yE i) 0 - max (-yE i) 0 = yE i := fun i ↦ by
          rcases le_total 0 (yE i) with hi | hi
          · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
          · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
        have hAE :
            (∑ i : m, AE i j * max (yE i) 0) + -(∑ i : m, AE i j * max (-yE i) 0) =
              (AEᵀ *ᵥ yE) j := by
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, hsplit i]; rfl
        have hAI : (∑ i : n, AI i j * yI i) = (AIᵀ *ᵥ yI) j := rfl
        rw [Pi.sub_apply] at hj
        linarith
      · rcases r with (i | i) | i
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact hyI i
  have hxor := xor_exists_mulVec_nonneg_dotProduct_neg M a
  rwa [xor_iff_iff_not, hP, hQ, ← xor_iff_iff_not] at hxor

/-- **Mixed equality–inequality Farkas alternative (`≥` form).** Over any linearly ordered field
`K`, either there exists `w` with `AE *ᵥ w = 0`, `0 ≤ AI *ᵥ w`, and `a ⬝ᵥ w < 0`, or there exist
`yE` and `yI ≥ 0` with `AEᵀ *ᵥ yE + AIᵀ *ᵥ yI = a`, and never both. -/
theorem xor_mixed_farkas_ge [Fintype m] [Fintype n]
    (AE : Matrix m d K) (AI : Matrix n d K) (a : d → K) :
    Xor (∃ w : d → K, AE *ᵥ w = 0 ∧ 0 ≤ AI *ᵥ w ∧ a ⬝ᵥ w < 0)
      (∃ (yE : m → K) (yI : n → K), AEᵀ *ᵥ yE + AIᵀ *ᵥ yI = a ∧ 0 ≤ yI) := by
  have h := xor_mixed_farkas_le AE (-AI) a
  have hP : (∃ w : d → K, AE *ᵥ w = 0 ∧ (-AI) *ᵥ w ≤ 0 ∧ a ⬝ᵥ w < 0) ↔
      ∃ w : d → K, AE *ᵥ w = 0 ∧ 0 ≤ AI *ᵥ w ∧ a ⬝ᵥ w < 0 := by
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
    rw [Matrix.neg_mulVec, neg_nonpos]
  have hQ : (∃ (yE : m → K) (yI : n → K), AEᵀ *ᵥ yE - (-AI)ᵀ *ᵥ yI = a ∧ 0 ≤ yI) ↔
      ∃ (yE : m → K) (yI : n → K), AEᵀ *ᵥ yE + AIᵀ *ᵥ yI = a ∧ 0 ≤ yI := by
    refine exists_congr fun yE ↦ exists_congr fun yI ↦ and_congr_left fun _ ↦ ?_
    rw [Matrix.transpose_neg, Matrix.neg_mulVec, sub_neg_eq_add]
  rwa [xor_iff_iff_not, hP, hQ, ← xor_iff_iff_not] at h

/-- Finset-indexed mixed Farkas alternative (`≤` form) for subsets `E₀ I₀ : Finset ι` of rows of
`A : Matrix ι d K`. -/
theorem xor_finset_farkas_le (A : Matrix ι d K) (E₀ I₀ : Finset ι) (a : d → K) :
    Xor (∃ w : d → K, (∀ i ∈ E₀, A i ⬝ᵥ w = 0) ∧ (∀ i ∈ I₀, A i ⬝ᵥ w ≤ 0) ∧ a ⬝ᵥ w < 0)
      (∃ (yE : E₀ → K) (yI : I₀ → K),
        (∑ i : E₀, yE i • A i) - (∑ i : I₀, yI i • A i) = a ∧ ∀ i : I₀, 0 ≤ yI i) := by
  let AE : Matrix E₀ d K := A.submatrix Subtype.val id
  let AI : Matrix I₀ d K := A.submatrix Subtype.val id
  have h := xor_mixed_farkas_le AE AI a
  have hP : (∃ w : d → K, AE *ᵥ w = 0 ∧ AI *ᵥ w ≤ 0 ∧ a ⬝ᵥ w < 0) ↔
      ∃ w : d → K, (∀ i ∈ E₀, A i ⬝ᵥ w = 0) ∧ (∀ i ∈ I₀, A i ⬝ᵥ w ≤ 0) ∧ a ⬝ᵥ w < 0 := by
    refine exists_congr fun w ↦ ?_
    simp [funext_iff, Pi.le_def, AE, AI, Matrix.mulVec]
  have hQ : (∃ (yE : E₀ → K) (yI : I₀ → K), AEᵀ *ᵥ yE - AIᵀ *ᵥ yI = a ∧ 0 ≤ yI) ↔
      ∃ (yE : E₀ → K) (yI : I₀ → K),
        (∑ i : E₀, yE i • A i) - (∑ i : I₀, yI i • A i) = a ∧ ∀ i : I₀, 0 ≤ yI i := by
    refine exists_congr fun yE ↦ exists_congr fun yI ↦ ?_
    rw [submatrix_transpose_mulVec_eq_sum A E₀ yE, submatrix_transpose_mulVec_eq_sum A I₀ yI,
      Pi.le_def]
    rfl
  rwa [xor_iff_iff_not, hP, hQ, ← xor_iff_iff_not] at h

/-- Finset-indexed mixed Farkas alternative (`≥` form) for subsets `E₀ I₀ : Finset ι` of rows of
`A : Matrix ι d K`. -/
theorem xor_finset_farkas_ge (A : Matrix ι d K) (E₀ I₀ : Finset ι) (a : d → K) :
    Xor (∃ w : d → K, (∀ i ∈ E₀, A i ⬝ᵥ w = 0) ∧ (∀ i ∈ I₀, 0 ≤ A i ⬝ᵥ w) ∧ a ⬝ᵥ w < 0)
      (∃ (yE : E₀ → K) (yI : I₀ → K),
        (∑ i : E₀, yE i • A i) + (∑ i : I₀, yI i • A i) = a ∧ ∀ i : I₀, 0 ≤ yI i) := by
  let AE : Matrix E₀ d K := A.submatrix Subtype.val id
  let AI : Matrix I₀ d K := A.submatrix Subtype.val id
  have h := xor_mixed_farkas_ge AE AI a
  have hP : (∃ w : d → K, AE *ᵥ w = 0 ∧ 0 ≤ AI *ᵥ w ∧ a ⬝ᵥ w < 0) ↔
      ∃ w : d → K, (∀ i ∈ E₀, A i ⬝ᵥ w = 0) ∧ (∀ i ∈ I₀, 0 ≤ A i ⬝ᵥ w) ∧ a ⬝ᵥ w < 0 := by
    refine exists_congr fun w ↦ ?_
    simp [funext_iff, Pi.le_def, AE, AI, Matrix.mulVec]
  have hQ : (∃ (yE : E₀ → K) (yI : I₀ → K), AEᵀ *ᵥ yE + AIᵀ *ᵥ yI = a ∧ 0 ≤ yI) ↔
      ∃ (yE : E₀ → K) (yI : I₀ → K),
        (∑ i : E₀, yE i • A i) + (∑ i : I₀, yI i • A i) = a ∧ ∀ i : I₀, 0 ≤ yI i := by
    refine exists_congr fun yE ↦ exists_congr fun yI ↦ ?_
    rw [submatrix_transpose_mulVec_eq_sum A E₀ yE, submatrix_transpose_mulVec_eq_sum A I₀ yI,
      Pi.le_def]
    rfl
  rwa [xor_iff_iff_not, hP, hQ, ← xor_iff_iff_not] at h

end Farkas

/-! ### Mixed equality–inequality linear programs and Fundamental Theorem of LP -/

section MixedLPDefs

variable {ι d R : Type*} [Fintype d] [CommSemiring R] [PartialOrder R]

/-- Feasibility for a mixed equality–inequality LP: `A i ⬝ᵥ x = b i` for `i ∈ E` and
`b i ≤ A i ⬝ᵥ x` for `i ∈ I`. -/
def IsMixedFeasible (A : Matrix ι d R) (b : ι → R) (E I : Finset ι) (x : d → R) : Prop :=
  (∀ i ∈ E, A i ⬝ᵥ x = b i) ∧ (∀ i ∈ I, b i ≤ A i ⬝ᵥ x)

lemma isMixedFeasible_def (A : Matrix ι d R) (b : ι → R) (E I : Finset ι) (x : d → R) :
    IsMixedFeasible A b E I x =
      ((∀ i ∈ E, A i ⬝ᵥ x = b i) ∧ (∀ i ∈ I, b i ≤ A i ⬝ᵥ x)) := rfl

variable {A : Matrix ι d R} {b : ι → R} {E I : Finset ι} {c x x' : d → R}

@[simp, grind =] lemma isMixedFeasible_iff :
    IsMixedFeasible A b E I x ↔
      (∀ i ∈ E, A i ⬝ᵥ x = b i) ∧ (∀ i ∈ I, b i ≤ A i ⬝ᵥ x) := .rfl

/-- A mixed feasible point satisfies all equality constraints in `E`. -/
theorem IsMixedFeasible.eq_of_mem (hx : IsMixedFeasible A b E I x) {i : ι} (hi : i ∈ E) :
    A i ⬝ᵥ x = b i := hx.1 i hi

/-- A mixed feasible point satisfies all inequality constraints in `I`. -/
theorem IsMixedFeasible.le_of_mem (hx : IsMixedFeasible A b E I x) {i : ι} (hi : i ∈ I) :
    b i ≤ A i ⬝ᵥ x := hx.2 i hi

/-- Optimality for a mixed equality–inequality LP: `x` is mixed feasible and minimizes `c ⬝ᵥ x`
over all mixed feasible points. -/
def IsMixedOptimal (A : Matrix ι d R) (b : ι → R) (E I : Finset ι) (c : d → R) (x : d → R) :
    Prop :=
  IsMixedFeasible A b E I x ∧ ∀ x', IsMixedFeasible A b E I x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isMixedOptimal_def (A : Matrix ι d R) (b : ι → R) (E I : Finset ι) (c : d → R)
    (x : d → R) :
    IsMixedOptimal A b E I c x =
      (IsMixedFeasible A b E I x ∧ ∀ x', IsMixedFeasible A b E I x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isMixedOptimal_iff :
    IsMixedOptimal A b E I c x ↔
      IsMixedFeasible A b E I x ∧ ∀ x', IsMixedFeasible A b E I x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- A mixed optimal point is mixed feasible. -/
theorem IsMixedOptimal.isMixedFeasible (hx : IsMixedOptimal A b E I c x) :
    IsMixedFeasible A b E I x := hx.1

/-- A mixed optimal point minimizes `c ⬝ᵥ x` over all mixed feasible points. -/
theorem IsMixedOptimal.le_dotProduct (hx : IsMixedOptimal A b E I c x)
    (hx' : IsMixedFeasible A b E I x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

/-- **Dual-cone optimality sufficiency.** If `x` is mixed feasible, every constraint in `I₀ ⊆ I`
is active at `x`, and `c` lies in the linear span of rows in `E₀ ⊆ E` plus the nonnegative cone of
rows in `I₀`, then `x` is mixed optimal for `c`. -/
theorem isMixedOptimal_of_dual_cone [IsOrderedRing R] {E₀ I₀ : Finset ι}
    (hx : IsMixedFeasible A b E I x) (hE₀ : E₀ ⊆ E) (hI₀ : I₀ ⊆ I)
    (hact : ∀ i ∈ I₀, A i ⬝ᵥ x = b i)
    (hcone : ∃ (yE : E₀ → R) (yI : I₀ → R),
      (∀ i : I₀, 0 ≤ yI i) ∧ c = (∑ i : E₀, yE i • A i) + ∑ i : I₀, yI i • A i) :
    IsMixedOptimal A b E I c x := by
  refine ⟨hx, fun x' hx' ↦ ?_⟩
  rcases hcone with ⟨yE, yI, hyI, rfl⟩
  simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hEeq : (∑ i : E₀, yE i * (A i ⬝ᵥ x)) = ∑ i : E₀, yE i * (A i ⬝ᵥ x') :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hx.eq_of_mem (hE₀ i.property), hx'.eq_of_mem (hE₀ i.property)]
  have hIle : (∑ i : I₀, yI i * (A i ⬝ᵥ x)) ≤ ∑ i : I₀, yI i * (A i ⬝ᵥ x') :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [hact i.val i.property]
      exact mul_le_mul_of_nonneg_left (hx'.le_of_mem (hI₀ i.property)) (hyI i)
  rw [hEeq]
  exact add_le_add_right hIle _

end MixedLPDefs

section MixedBasicDefs

variable {ι d K : Type*} [DecidableEq ι] [Fintype d] [Field K] [PartialOrder K]

/-- Basic feasibility for a mixed equality–inequality LP: `x` is mixed feasible and active on a
row basis `B ⊆ E ∪ I` of `A`. -/
def IsMixedBasicFeasible (A : Matrix ι d K) (b : ι → K) (E I : Finset ι) (x : d → K) : Prop :=
  IsMixedFeasible A b E I x ∧
    ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i

lemma isMixedBasicFeasible_def (A : Matrix ι d K) (b : ι → K) (E I : Finset ι) (x : d → K) :
    IsMixedBasicFeasible A b E I x =
      (IsMixedFeasible A b E I x ∧
        ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i) := rfl

variable {A : Matrix ι d K} {b : ι → K} {E I : Finset ι} {c x : d → K}

@[simp, grind =] lemma isMixedBasicFeasible_iff :
    IsMixedBasicFeasible A b E I x ↔
      IsMixedFeasible A b E I x ∧
        ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i := .rfl

/-- A mixed basic feasible point is mixed feasible. -/
theorem IsMixedBasicFeasible.isMixedFeasible (hx : IsMixedBasicFeasible A b E I x) :
    IsMixedFeasible A b E I x := hx.1

/-- A mixed basic feasible point is active on some row basis `B ⊆ E ∪ I`. -/
theorem IsMixedBasicFeasible.exists_rowBasis (hx : IsMixedBasicFeasible A b E I x) :
    ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i := hx.2

/-- Basic optimality for a mixed equality–inequality LP: `x` is mixed optimal and active on a row
basis `B ⊆ E ∪ I` of `A`. -/
def IsMixedBasicOptimal (A : Matrix ι d K) (b : ι → K) (E I : Finset ι) (c : d → K)
    (x : d → K) : Prop :=
  IsMixedOptimal A b E I c x ∧
    ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i

lemma isMixedBasicOptimal_def (A : Matrix ι d K) (b : ι → K) (E I : Finset ι) (c : d → K)
    (x : d → K) :
    IsMixedBasicOptimal A b E I c x =
      (IsMixedOptimal A b E I c x ∧
        ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i) := rfl

@[simp, grind =] lemma isMixedBasicOptimal_iff :
    IsMixedBasicOptimal A b E I c x ↔
      IsMixedOptimal A b E I c x ∧
        ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i := .rfl

/-- A mixed basic optimal point is mixed optimal. -/
theorem IsMixedBasicOptimal.isMixedOptimal (hx : IsMixedBasicOptimal A b E I c x) :
    IsMixedOptimal A b E I c x := hx.1

/-- A mixed basic optimal point is mixed basic feasible. -/
theorem IsMixedBasicOptimal.isMixedBasicFeasible (hx : IsMixedBasicOptimal A b E I c x) :
    IsMixedBasicFeasible A b E I x := ⟨hx.1.1, hx.2⟩

/-- A mixed basic optimal point is active on some row basis `B ⊆ E ∪ I`. -/
theorem IsMixedBasicOptimal.exists_rowBasis (hx : IsMixedBasicOptimal A b E I c x) :
    ∃ B : Finset ι, B ⊆ E ∪ I ∧ IsRowBasis A B ∧ ∀ i ∈ B, A i ⬝ᵥ x = b i := hx.2

end MixedBasicDefs

section FundamentalTheorem

private lemma exists_rowBasis_subset_of_span_eq_top {ι d K : Type*} [Fintype d] [Field K]
    {A : Matrix ι d K} {S : Finset ι}
    (hspan : Submodule.span K (A '' (S : Set ι)) = ⊤) :
    ∃ B : Finset ι, B ⊆ S ∧ IsRowBasis A B := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent K (A '' (S : Set ι))
  have ht_fin : t.Finite := (S.finite_toSet.image A).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  choose f hf_mem hf_eq using fun v : t ↦ ht_sub v.property
  have hf_inj : Function.Injective f := fun v₁ v₂ h ↦ Subtype.ext <| by
    rw [← hf_eq v₁, ← hf_eq v₂, h]
  let B : Finset ι := Finset.univ.image f
  have hBS : B ⊆ S := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩; exact hf_mem v
  let e : t ≃ B :=
    Equiv.ofBijective (fun v ↦ ⟨f v, Finset.mem_image_of_mem f (Finset.mem_univ v)⟩)
      ⟨fun v₁ v₂ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
        rcases Finset.mem_image.mp hi with ⟨v, _, rfl⟩; exact ⟨v, rfl⟩⟩
  have hcomp : (fun i : B ↦ A i) ∘ e = fun v : t ↦ (v : d → K) := by
    ext v j; exact congrFun (hf_eq v) j
  have hB_li : LinearIndependent K (fun i : B ↦ A i) := by
    have h := ht_li.comp e.symm e.symm.injective
    have hfun : (fun v : t ↦ (v : d → K)) ∘ e.symm = fun i : B ↦ A i := by
      rw [← hcomp, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rwa [hfun] at h
  have hB_card : B.card = Fintype.card d := by
    calc B.card
        = Fintype.card B := (Fintype.card_coe B).symm
      _ = Fintype.card t := Fintype.card_congr e.symm
      _ = Module.finrank K (Submodule.span K (Set.range fun v : t ↦ (v : d → K))) :=
          (finrank_span_eq_card ht_li).symm
      _ = Module.finrank K (Submodule.span K t) := by rw [Subtype.range_coe]
      _ = Module.finrank K (Submodule.span K (A '' (S : Set ι))) := by rw [ht_span]
      _ = Module.finrank K (⊤ : Submodule K (d → K)) := by rw [hspan]
      _ = Fintype.card d := by rw [finrank_top, Module.finrank_pi]
  exact ⟨B, hBS, hB_card, hB_li⟩

private lemma exists_ne_zero_ortho_of_ne_top {d K : Type*} [Fintype d] [Field K]
    {U : Submodule K (d → K)} (hU : U ≠ ⊤) :
    ∃ w : d → K, w ≠ 0 ∧ ∀ v ∈ U, v ⬝ᵥ w = 0 := by
  classical
  obtain ⟨f, hf0, hUf⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hU)
  let w : d → K := fun j ↦ f (Pi.single j 1)
  have hdot : ∀ v : d → K, v ⬝ᵥ w = f v := fun v ↦ by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
  refine ⟨w, fun hw0 ↦ hf0 (LinearMap.ext fun v ↦ ?_), fun v hv ↦ by
    rw [hdot v]; exact hUf hv⟩
  rw [← hdot v, hw0, dotProduct_zero, LinearMap.zero_apply]

variable {ι d K : Type*} [DecidableEq ι] [Fintype d] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

private lemma dotProduct_eq_zero_of_isMixedOptimal_ortho {A : Matrix ι d K} {b : ι → K}
    {E I : Finset ι} {c x w : d → K} (hx : IsMixedOptimal A b E I c x)
    (hw : ∀ i ∈ E ∪ I, A i ⬝ᵥ x = b i → A i ⬝ᵥ w = 0) :
    c ⬝ᵥ w = 0 := by
  classical
  let Kpos : Finset ι := I.filter fun i ↦ A i ⬝ᵥ w ≠ 0
  have hε_exists : ∃ ε : K, 0 < ε ∧ ∀ i ∈ Kpos, ε * |A i ⬝ᵥ w| ≤ A i ⬝ᵥ x - b i := by
    by_cases hne : Kpos.Nonempty
    · refine ⟨Kpos.inf' hne fun i ↦ (A i ⬝ᵥ x - b i) / |A i ⬝ᵥ w|, ?_, fun i hi ↦ ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro i hi
        have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
        have hiw : A i ⬝ᵥ w ≠ 0 := (Finset.mem_filter.mp hi).2
        have hne_b : A i ⬝ᵥ x ≠ b i := fun heq ↦ hiw (hw i (Finset.mem_union_right E hiI) heq)
        have hlt : b i < A i ⬝ᵥ x := lt_of_le_of_ne (hx.isMixedFeasible.le_of_mem hiI) hne_b.symm
        exact div_pos (sub_pos.mpr hlt) (abs_pos.mpr hiw)
      · have hiw : A i ⬝ᵥ w ≠ 0 := (Finset.mem_filter.mp hi).2
        have hle := Finset.inf'_le (f := fun j ↦ (A j ⬝ᵥ x - b j) / |A j ⬝ᵥ w|) hi
        exact (le_div_iff₀ (abs_pos.mpr hiw)).mp hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hne] at hi⟩
  obtain ⟨ε, hε_pos, hε_le⟩ := hε_exists
  have hfeas_dir : ∀ s : K, |s| = ε → IsMixedFeasible A b E I (x + s • w) := fun s hs ↦ by
    refine ⟨fun i hiE ↦ ?_, fun i hiI ↦ ?_⟩
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
        hw i (Finset.mem_union_left I hiE) (hx.isMixedFeasible.eq_of_mem hiE), mul_zero, add_zero,
        hx.isMixedFeasible.eq_of_mem hiE]
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      by_cases hiw : A i ⬝ᵥ w = 0
      · rw [hiw, mul_zero, add_zero]; exact hx.isMixedFeasible.le_of_mem hiI
      · have hbound : |s * (A i ⬝ᵥ w)| ≤ A i ⬝ᵥ x - b i := by
          rw [abs_mul, hs]; exact hε_le i (Finset.mem_filter.mpr ⟨hiI, hiw⟩)
        linarith [neg_le_of_abs_le hbound]
  have hplus := hx.le_dotProduct (hfeas_dir ε (abs_of_pos hε_pos))
  have hminus := hx.le_dotProduct (hfeas_dir (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hplus hminus
  have hge : 0 ≤ c ⬝ᵥ w := nonneg_of_mul_nonneg_right (by linarith) hε_pos
  have hle : c ⬝ᵥ w ≤ 0 :=
    neg_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ε * -(c ⬝ᵥ w)) hε_pos)
  exact le_antisymm hle hge

/-- **Fundamental Theorem of Linear Programming (optimal attainment at a basic solution).** Over
any linearly ordered field `K`, if the constraint rows in `E ∪ I` span `d → K` (equivalently, the
mixed polyhedron is line-free) and a mixed equality–inequality LP admits an optimal solution, then
it admits a basic optimal solution. -/
theorem exists_isMixedBasicOptimal_of_isMixedOptimal {A : Matrix ι d K} {b : ι → K}
    {E I : Finset ι} {c : d → K}
    (hspan : ∀ w : d → K, (∀ i ∈ E ∪ I, A i ⬝ᵥ w = 0) → w = 0)
    (hx : ∃ x, IsMixedOptimal A b E I c x) :
    ∃ x, IsMixedBasicOptimal A b E I c x := by
  classical
  let active (x : d → K) : Finset ι := (E ∪ I).filter fun i ↦ A i ⬝ᵥ x = b i
  let activeSpan (x : d → K) : Submodule K (d → K) :=
    Submodule.span K (A '' (active x : Set ι))
  have hstep : ∀ k : ℕ, ∀ x : d → K, IsMixedOptimal A b E I c x →
      Fintype.card d - Module.finrank K (activeSpan x) ≤ k →
      ∃ x', IsMixedBasicOptimal A b E I c x' := by
    intro k
    induction k with
    | zero =>
      intro x hx_opt hk
      have hfin_le : Module.finrank K (activeSpan x) ≤ Fintype.card d := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (activeSpan x)
      have htop : activeSpan x = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega)
      obtain ⟨B, hBS, hB⟩ := exists_rowBasis_subset_of_span_eq_top htop
      exact ⟨x, hx_opt, B, hBS.trans (Finset.filter_subset _ _), hB,
        fun i hi ↦ (Finset.mem_filter.mp (hBS hi)).2⟩
    | succ k ih =>
      intro x hx_opt hk
      by_cases htop : activeSpan x = ⊤
      · obtain ⟨B, hBS, hB⟩ := exists_rowBasis_subset_of_span_eq_top htop
        exact ⟨x, hx_opt, B, hBS.trans (Finset.filter_subset _ _), hB,
          fun i hi ↦ (Finset.mem_filter.mp (hBS hi)).2⟩
      · obtain ⟨w, hw0, hw_ortho⟩ := exists_ne_zero_ortho_of_ne_top htop
        have hw_act : ∀ i ∈ E ∪ I, A i ⬝ᵥ x = b i → A i ⬝ᵥ w = 0 := fun i hi heq ↦
          hw_ortho (A i) (Submodule.subset_span ⟨i, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨hi, heq⟩), rfl⟩)
        have hcw : c ⬝ᵥ w = 0 := dotProduct_eq_zero_of_isMixedOptimal_ortho hx_opt hw_act
        have hex : ∃ i₀ ∈ E ∪ I, A i₀ ⬝ᵥ w ≠ 0 := by
          by_contra hall; push Not at hall; exact hw0 (hspan w hall)
        obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex
        let u : d → K := if A i₀ ⬝ᵥ w < 0 then w else -w
        have hu_ortho : ∀ v ∈ activeSpan x, v ⬝ᵥ u = 0 := fun v hv ↦ by
          dsimp only [u]; split_ifs
          · exact hw_ortho v hv
          · rw [dotProduct_neg, hw_ortho v hv, neg_zero]
        have hu_act : ∀ i ∈ active x, A i ⬝ᵥ u = 0 := fun i hi ↦
          hu_ortho (A i) (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
        have hcu : c ⬝ᵥ u = 0 := by
          dsimp only [u]; split_ifs
          · exact hcw
          · rw [dotProduct_neg, hcw, neg_zero]
        have hi₀_neg : A i₀ ⬝ᵥ u < 0 := by
          dsimp only [u]; split_ifs with hlt
          · exact hlt
          · rw [dotProduct_neg, neg_lt_zero]
            exact lt_of_le_of_ne (not_lt.mp hlt) hi₀_ne.symm
        have hi₀_I : i₀ ∈ I := by
          rcases Finset.mem_union.mp hi₀_mem with hi₀E | hi₀I
          · exact False.elim <| hi₀_neg.ne (hu_act i₀ (Finset.mem_filter.mpr
              ⟨hi₀_mem, hx_opt.isMixedFeasible.eq_of_mem hi₀E⟩))
          · exact hi₀I
        let D : Finset ι := I.filter fun i ↦ A i ⬝ᵥ u < 0
        have hD_ne : D.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀_I, hi₀_neg⟩⟩
        let φ : ι → K := fun i ↦ (A i ⬝ᵥ x - b i) / -(A i ⬝ᵥ u)
        obtain ⟨iStar, hiStar_D, hiStar_min⟩ := Finset.exists_min_image D φ hD_ne
        let t : K := φ iStar
        have hiStar_I : iStar ∈ I := (Finset.mem_filter.mp hiStar_D).1
        have hiStar_neg : A iStar ⬝ᵥ u < 0 := (Finset.mem_filter.mp hiStar_D).2
        have ht_nonneg : 0 ≤ t :=
          div_nonneg (sub_nonneg.mpr (hx_opt.isMixedFeasible.le_of_mem hiStar_I))
            (neg_pos.mpr hiStar_neg).le
        let x' : d → K := x + t • u
        have hx'_feas : IsMixedFeasible A b E I x' := by
          refine ⟨fun i hiE ↦ ?_, fun i hiI ↦ ?_⟩
          · have hi_act : i ∈ active x := Finset.mem_filter.mpr
              ⟨Finset.mem_union_left I hiE, hx_opt.isMixedFeasible.eq_of_mem hiE⟩
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_act i hi_act, mul_zero, add_zero,
              hx_opt.isMixedFeasible.eq_of_mem hiE]
          · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            by_cases hneg : A i ⬝ᵥ u < 0
            · have hle : t ≤ (A i ⬝ᵥ x - b i) / -(A i ⬝ᵥ u) :=
                hiStar_min i (Finset.mem_filter.mpr ⟨hiI, hneg⟩)
              have hmul := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
              linarith
            · linarith [hx_opt.isMixedFeasible.le_of_mem hiI, mul_nonneg ht_nonneg (not_lt.mp hneg)]
        have hx'_opt : IsMixedOptimal A b E I c x' :=
          ⟨hx'_feas, fun y hy ↦ by
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hcu, mul_zero, add_zero]
            exact hx_opt.le_dotProduct hy⟩
        have hsub : active x ⊆ active x' := fun i hi ↦ by
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, ?_⟩
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_act i hi, mul_zero, add_zero,
            (Finset.mem_filter.mp hi).2]
        have hiStar_act' : iStar ∈ active x' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right E hiStar_I, ?_⟩
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          have hcalc : t * (A iStar ⬝ᵥ u) = -(A iStar ⬝ᵥ x - b iStar) := by
            dsimp only [t, φ]
            rw [div_neg, neg_mul, div_mul_cancel₀ _ hiStar_neg.ne]
          linarith
        have hlt_span : activeSpan x < activeSpan x' :=
          lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)))
            fun heq ↦ hiStar_neg.ne <| hu_ortho (A iStar) <|
              heq ▸ Submodule.subset_span ⟨iStar, Finset.mem_coe.mpr hiStar_act', rfl⟩
        have hfin_lt : Module.finrank K (activeSpan x) < Module.finrank K (activeSpan x') :=
          Submodule.finrank_lt_finrank_of_lt hlt_span
        have hfin'_le : Module.finrank K (activeSpan x') ≤ Fintype.card d := by
          simpa [Module.finrank_pi] using Submodule.finrank_le (activeSpan x')
        exact ih x' hx'_opt (by omega)
  obtain ⟨x, hx_opt⟩ := hx
  exact hstep (Fintype.card d - Module.finrank K (activeSpan x)) x hx_opt le_rfl

/-- **Fundamental Theorem of Linear Programming (existence of basic feasible solutions).** Over
any linearly ordered field `K`, if the constraint rows in `E ∪ I` span `d → K` (equivalently, the
mixed polyhedron is line-free) and a mixed equality–inequality system is feasible, then it admits a
basic feasible solution. -/
theorem exists_isMixedBasicFeasible_of_isMixedFeasible {A : Matrix ι d K} {b : ι → K}
    {E I : Finset ι}
    (hspan : ∀ w : d → K, (∀ i ∈ E ∪ I, A i ⬝ᵥ w = 0) → w = 0)
    (hx : ∃ x, IsMixedFeasible A b E I x) :
    ∃ x, IsMixedBasicFeasible A b E I x := by
  obtain ⟨x₀, hx₀⟩ := hx
  obtain ⟨x, hx_opt⟩ := exists_isMixedBasicOptimal_of_isMixedOptimal (c := 0) hspan
    ⟨x₀, hx₀, fun _ _ ↦ by simp⟩
  exact ⟨x, hx_opt.isMixedBasicFeasible⟩

end FundamentalTheorem

/-! ### Nontrivial `Fin 2 → ℝ` witnesses -/

section Witnesses

private def witnessMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
    | 2, 0 => 0
    | 2, 1 => 1

private def witnessRhs : Fin 3 → ℝ := fun i ↦ if i = 0 then 2 else 0

private def witnessCost : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 3

private lemma isMixedFeasible_witness_of_sum_two {x : Fin 2 → ℝ} (hs : x 0 + x 1 = 2)
    (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    IsMixedFeasible witnessMatrix witnessRhs {0} {1, 2} x := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    simpa [witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two] using hs
  · rcases Finset.mem_insert.mp hi with rfl | hi2
    · simpa [witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two] using h0
    · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
      simpa [witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two] using h1

private lemma isRowBasis_witness_one_two : IsRowBasis witnessMatrix ({1, 2} : Finset (Fin 3)) := by
  refine ⟨by decide, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset ({1, 2} : Finset (Fin 3))) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
  rw [huniv, Finset.sum_pair (by decide)] at h0 h1
  simp only [witnessMatrix, Matrix.of_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  intro ⟨i, hi⟩
  fin_cases i
  · exact absurd hi (by decide)
  · exact h0
  · exact h1

private lemma isRowBasis_witness_zero_two : IsRowBasis witnessMatrix ({0, 2} : Finset (Fin 3)) := by
  have hB := isRowBasis_witness_one_two
  have hcoord : hB.rowCoords (witnessMatrix 0) ⟨1, by decide⟩ = 1 := by
    have hsum :
        (∑ i : ({1, 2} : Finset (Fin 3)),
          (fun _ : ({1, 2} : Finset (Fin 3)) ↦ (1 : ℝ)) i • witnessMatrix i) =
          witnessMatrix 0 := by
      ext j
      have huniv : (Finset.univ : Finset ({1, 2} : Finset (Fin 3))) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [huniv, Finset.sum_pair (by decide)]
      fin_cases j <;> norm_num [witnessMatrix]
    exact (congrFun (hB.rowCoords_unique hsum) ⟨1, by decide⟩).symm
  have hex := hB.exchange (p := 0) (q := 1) (by decide) (by decide)
    (by rw [hcoord]; exact one_ne_zero)
  have hset : insert (0 : Fin 3) (({1, 2} : Finset (Fin 3)).erase 1) = {0, 2} := by decide
  rwa [hset] at hex

/-- Positive `Fin 2 → ℝ` witness for `IsRowBasis` (together with a nontrivial row exchange). -/
theorem exists_isRowBasis_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (B : Finset (Fin 3)), IsRowBasis A B :=
  ⟨witnessMatrix, {1, 2}, isRowBasis_witness_one_two⟩

/-- Negative `Fin 2 → ℝ` witness for `IsRowBasis`: a cardinality-`2` row set whose rows are
linearly dependent. -/
theorem exists_not_isRowBasis_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Finset (Fin 2)),
      B.card = Fintype.card (Fin 2) ∧ ¬ IsRowBasis A B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Finset (Fin 2) := Finset.univ
  refine ⟨A, B, by simp [B], fun hB ↦ ?_⟩
  let g : B → ℝ := fun i ↦ if i.val = 0 then 1 else -1
  have hsum : ∑ i : B, g i • A i = 0 := by
    ext j
    have huniv : (Finset.univ : Finset B) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A, g, Matrix.of_apply]
    rw [huniv, Finset.sum_pair (by decide)]
    norm_num
  have h0 := Fintype.linearIndependent_iff.mp hB.linearIndependent g hsum ⟨0, Finset.mem_univ 0⟩
  norm_num [g] at h0

/-- Positive `Fin 2 → ℝ` witness for `IsMixedFeasible` with nonempty equality and inequality sets.
-/
theorem exists_isMixedFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (x : Fin 2 → ℝ),
      E.Nonempty ∧ I.Nonempty ∧ IsMixedFeasible A b E I x :=
  ⟨witnessMatrix, witnessRhs, {0}, {1, 2}, fun _ ↦ 1, ⟨0, by decide⟩, ⟨1, by decide⟩,
    isMixedFeasible_witness_of_sum_two (by norm_num) zero_le_one zero_le_one⟩

/-- Negative `Fin 2 → ℝ` witness for `IsMixedFeasible`: satisfies the equality constraint yet
violates an inequality constraint. -/
theorem exists_not_isMixedFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (x : Fin 2 → ℝ),
      (∀ i ∈ E, A i ⬝ᵥ x = b i) ∧ ¬ IsMixedFeasible A b E I x := by
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 3
  refine ⟨witnessMatrix, witnessRhs, {0}, {1, 2}, x, fun i hi ↦ ?_, fun hx ↦ ?_⟩
  · obtain rfl : i = 0 := Finset.mem_singleton.mp hi
    norm_num [x, witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two]
  · have h1 := hx.le_of_mem (i := 1) (by decide)
    norm_num [x, witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two] at h1

/-- Positive `Fin 2 → ℝ` witness for `IsMixedBasicOptimal` (and hence `IsMixedOptimal` and
`IsMixedBasicFeasible`). -/
theorem exists_isMixedBasicOptimal_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (c x : Fin 2 → ℝ),
      E.Nonempty ∧ I.Nonempty ∧ IsMixedBasicOptimal A b E I c x := by
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
  have hx_feas := isMixedFeasible_witness_of_sum_two (x := x) (by norm_num [x])
    (by norm_num [x]) (by norm_num [x])
  have hx_opt : IsMixedOptimal witnessMatrix witnessRhs {0} {1, 2} witnessCost x := by
    refine isMixedOptimal_of_dual_cone (E₀ := {0}) (I₀ := {2}) hx_feas
      (by decide) (by decide) (fun i hi ↦ ?_) ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num, ?_⟩
    · obtain rfl : i = 2 := Finset.mem_singleton.mp hi
      norm_num [x, witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two]
    · ext j
      have h0 : (Finset.univ : Finset ({0} : Finset (Fin 3))) = {⟨0, by decide⟩} := by decide
      have h2 : (Finset.univ : Finset ({2} : Finset (Fin 3))) = {⟨2, by decide⟩} := by decide
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [h0, h2, Finset.sum_singleton, Finset.sum_singleton]
      fin_cases j <;> norm_num [witnessCost, witnessMatrix]
  refine ⟨witnessMatrix, witnessRhs, {0}, {1, 2}, witnessCost, x, ⟨0, by decide⟩, ⟨1, by decide⟩,
    hx_opt, {0, 2}, by decide, isRowBasis_witness_zero_two, fun i hi ↦ ?_⟩
  rcases Finset.mem_insert.mp hi with rfl | hi2
  · norm_num [x, witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two]
  · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
    norm_num [x, witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two]

/-- Positive `Fin 2 → ℝ` witness for `IsMixedBasicFeasible`. -/
theorem exists_isMixedBasicFeasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (x : Fin 2 → ℝ),
      E.Nonempty ∧ I.Nonempty ∧ IsMixedBasicFeasible A b E I x := by
  obtain ⟨A, b, E, I, _, x, hE, hI, hx⟩ := exists_isMixedBasicOptimal_fin2
  exact ⟨A, b, E, I, x, hE, hI, hx.isMixedBasicFeasible⟩

/-- Positive `Fin 2 → ℝ` witness for `IsMixedOptimal`. -/
theorem exists_isMixedOptimal_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (c x : Fin 2 → ℝ),
      E.Nonempty ∧ I.Nonempty ∧ IsMixedOptimal A b E I c x := by
  obtain ⟨A, b, E, I, c, x, hE, hI, hx⟩ := exists_isMixedBasicOptimal_fin2
  exact ⟨A, b, E, I, c, x, hE, hI, hx.isMixedOptimal⟩

private lemma not_isMixedBasicFeasible_witness_ones :
    ¬ IsMixedBasicFeasible witnessMatrix witnessRhs {0} {1, 2} (fun _ ↦ 1) := by
  intro hbf
  obtain ⟨B, _, hB, hact⟩ := hbf.exists_rowBasis
  have hB0 : B ⊆ ({0} : Finset (Fin 3)) := fun i hi ↦ by
    have h := hact i hi
    fin_cases i
    · exact Finset.mem_singleton_self 0
    · norm_num [witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two] at h
    · norm_num [witnessMatrix, witnessRhs, dotProduct, Fin.sum_univ_two] at h
  have hle : B.card ≤ 1 := Finset.card_le_card hB0
  have hcard : B.card = 2 := hB.card_eq
  omega

/-- Sharp negative `Fin 2 → ℝ` witness: `(1, 1)` is mixed feasible yet not mixed basic feasible
(only one constraint is active). -/
theorem exists_not_isMixedBasicFeasible_of_feasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (x : Fin 2 → ℝ),
      IsMixedFeasible A b E I x ∧ ¬ IsMixedBasicFeasible A b E I x :=
  ⟨witnessMatrix, witnessRhs, {0}, {1, 2}, fun _ ↦ 1,
    isMixedFeasible_witness_of_sum_two (by norm_num) zero_le_one zero_le_one,
    not_isMixedBasicFeasible_witness_ones⟩

/-- Sharp negative `Fin 2 → ℝ` witness: `(1, 1)` is mixed feasible yet strictly suboptimal. -/
theorem exists_not_isMixedOptimal_of_feasible_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (c x : Fin 2 → ℝ),
      IsMixedFeasible A b E I x ∧ ¬ IsMixedOptimal A b E I c x := by
  refine ⟨witnessMatrix, witnessRhs, {0}, {1, 2}, witnessCost, fun _ ↦ 1,
    isMixedFeasible_witness_of_sum_two (by norm_num) zero_le_one zero_le_one, fun hopt ↦ ?_⟩
  have hle := hopt.le_dotProduct (x' := fun j ↦ if j = 0 then 2 else 0)
    (isMixedFeasible_witness_of_sum_two (by norm_num) (by norm_num) (by norm_num))
  norm_num [witnessCost, dotProduct, Fin.sum_univ_two] at hle

/-- Sharp negative `Fin 2 → ℝ` witness: `(1, 1)` is mixed optimal for `c = (1, 1)` yet not mixed
basic optimal. -/
theorem exists_not_isMixedBasicOptimal_of_optimal_fin2 :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (E I : Finset (Fin 3)) (c x : Fin 2 → ℝ),
      IsMixedOptimal A b E I c x ∧ ¬ IsMixedBasicOptimal A b E I c x := by
  have hfeas := isMixedFeasible_witness_of_sum_two (x := fun _ ↦ 1) (by norm_num)
    zero_le_one zero_le_one
  refine ⟨witnessMatrix, witnessRhs, {0}, {1, 2}, fun _ ↦ 1, fun _ ↦ 1,
    ⟨hfeas, fun x' hx' ↦ ?_⟩, fun hbo ↦
      not_isMixedBasicFeasible_witness_ones hbo.isMixedBasicFeasible⟩
  have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ (fun _ ↦ 1) = witnessMatrix 0 ⬝ᵥ (fun _ ↦ 1) := by
    norm_num [witnessMatrix, dotProduct, Fin.sum_univ_two]
  have h2 : (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ x' = witnessMatrix 0 ⬝ᵥ x' := by
    simp [witnessMatrix, dotProduct, Fin.sum_univ_two]
  rw [h1, h2, hfeas.eq_of_mem (Finset.mem_singleton_self 0),
    hx'.eq_of_mem (Finset.mem_singleton_self 0)]

end Witnesses

end LinearProgramming
