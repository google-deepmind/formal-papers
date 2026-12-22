module

public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

import Mathlib.Data.Finsupp.BigOperators

/-!
# Finitely Supported Matrices and Column-Bounded Left-Ideal Stabilization

This module develops the non-unital ring `Matrix.FinSuppMatrix Λ S` of finitely supported
$\Lambda \times \Lambda$-indexed matrices over $S$ and the external direct sum
`Matrix.DirectSumFinSupp Γ Λ S` of families of such rings, together with Noetherian
ascending-chain stabilization theorems for column-bounded left ideals:

1. **Carrier, supports, and matrix units**: `Matrix.FinSuppMatrix` wraps `(Λ × Λ) →₀ S` in a
   structure to carry matrix multiplication without clashing with pointwise `Finsupp`
   multiplication, with `entry`, `rowSupport`, `colSupport`, `single`, and diagonal projections
   `diagProj`.
2. **Non-unital ring, module, and finite-index equivalence**: `AddCommGroup`, `NonUnitalRing`,
   `Module R`, `IsScalarTower R`, `SMulCommClass R`, and for `[Fintype Λ]` the isomorphisms
   `toMatrixRingEquiv` and `toMatrixNonUnitalAlgEquiv`.
3. **Column-bounded chain stabilization**: over `[Ring S] [IsNoetherianRing S]`, ascending chains
   of left ideals with uniform finite column-support bound (equivalently fixed on the right by
   `diagProj F`) stabilize (`exists_stabilize_of_colSupport_subset`,
   `exists_stabilize_of_mul_diagProj`).
4. **Direct sums and principal-ideal stabilization**: `Matrix.DirectSumFinSupp Γ Λ S` wraps
   `Π₀ γ : Γ, FinSuppMatrix (Λ γ) (S γ)` with coordinatewise non-unital ring and `R`-module
   structures, embeddings `of` and `ofAlgHom`, projections `diagProj`, principal left ideals
   `principalLeftIdeal`, and stabilization (`exists_stabilize_of_support_and_colSupport_subset`,
   `exists_stabilize_of_mul_right_eq`, `exists_stabilize_of_le_principalLeftIdeal`).
5. **Non-vacuity and sharpness witnesses**: finite `2 × 2` integer equivalence with `Nontrivial`,
   non-existence of a multiplicative identity over infinite index sets (in particular `ℕ`, `ℤ`),
   and a non-stabilizing ascending chain of left ideals in `FinSuppMatrix ℕ ℤ`.

## Main declarations

* `Matrix.FinSuppMatrix`, `Matrix.FinSuppMatrix.entry`, `Matrix.FinSuppMatrix.rowSupport`,
  `Matrix.FinSuppMatrix.colSupport`, `Matrix.FinSuppMatrix.single`,
  `Matrix.FinSuppMatrix.diagProj`, `Matrix.FinSuppMatrix.toMatrixRingEquiv`,
  `Matrix.FinSuppMatrix.toMatrixNonUnitalAlgEquiv`.
* `Matrix.FinSuppMatrix.rowSubmodule`, `Matrix.FinSuppMatrix.le_iff_rowSubmodule_le`,
  `Matrix.FinSuppMatrix.exists_stabilize_of_colSupport_subset`,
  `Matrix.FinSuppMatrix.exists_stabilize_of_mul_diagProj`.
* `Matrix.DirectSumFinSupp`, `Matrix.DirectSumFinSupp.component`,
  `Matrix.DirectSumFinSupp.support`, `Matrix.DirectSumFinSupp.of`,
  `Matrix.DirectSumFinSupp.ofAlgHom`, `Matrix.DirectSumFinSupp.diagProj`,
  `Matrix.DirectSumFinSupp.principalLeftIdeal`.
* `Matrix.DirectSumFinSupp.exists_stabilize_of_support_and_colSupport_subset`,
  `Matrix.DirectSumFinSupp.exists_stabilize_of_mul_right_eq`,
  `Matrix.DirectSumFinSupp.exists_stabilize_of_le_principalLeftIdeal`.
* `Matrix.FinSuppMatrix.exists_mul_ne_of_infinite`,
  `Matrix.FinSuppMatrix.exists_mul_ne_nat_int`,
  `Matrix.FinSuppMatrix.exists_ringEquiv_fin2_int`,
  `Matrix.FinSuppMatrix.exists_nonstabilizing_leftIdeal_chain_nat_int`.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Matrix

universe u v w

/-! ### Finitely supported matrix carrier, entries, units, and supports -/

/-- The type of finitely supported $\Lambda \times \Lambda$-indexed matrices over $S$, wrapping
`(Λ × Λ) →₀ S` so that matrix multiplication does not conflict with pointwise `Finsupp`
multiplication. -/
structure FinSuppMatrix (Λ : Type u) (S : Type v) [Zero S] where
  /-- The underlying finitely supported function on index pairs. -/
  toFinsupp : (Λ × Λ) →₀ S

namespace FinSuppMatrix

section Zero
variable {Λ : Type u} {S : Type v} [Zero S]

/-- The `(i, j)` entry of a finitely supported matrix. -/
def entry (A : FinSuppMatrix Λ S) (i j : Λ) : S := A.toFinsupp (i, j)

theorem entry_def (A : FinSuppMatrix Λ S) (i j : Λ) : A.entry i j = A.toFinsupp (i, j) := rfl

@[simp, grind =] theorem entry_mk (f : (Λ × Λ) →₀ S) (i j : Λ) : (mk f).entry i j = f (i, j) := rfl

/-- Two finitely supported matrices are equal if all their entries coincide. -/
@[ext] theorem ext {A B : FinSuppMatrix Λ S} (h : ∀ i j, A.entry i j = B.entry i j) : A = B := by
  cases A; cases B; congr 1; ext p; exact h p.1 p.2

/-- Extracting the underlying `Finsupp` of a `FinSuppMatrix` is injective. -/
theorem toFinsupp_injective : Function.Injective (toFinsupp (Λ := Λ) (S := S)) :=
  fun _ _ h ↦ ext fun i j ↦ by rw [entry_def, entry_def, h]

/-- The zero finitely supported matrix. -/
instance instZero : Zero (FinSuppMatrix Λ S) := ⟨⟨0⟩⟩

/-- Default inhabitant of `FinSuppMatrix Λ S`, given by `0`. -/
instance instInhabited : Inhabited (FinSuppMatrix Λ S) := ⟨0⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : FinSuppMatrix Λ S).toFinsupp = 0 := rfl

@[simp, grind =] theorem entry_zero (i j : Λ) : (0 : FinSuppMatrix Λ S).entry i j = 0 := rfl

/-- The matrix unit with entry `s` at position `(i, j)` and `0` elsewhere. -/
noncomputable def single (i j : Λ) (s : S) : FinSuppMatrix Λ S := ⟨Finsupp.single (i, j) s⟩

theorem single_def (i j : Λ) (s : S) : single i j s = ⟨Finsupp.single (i, j) s⟩ := rfl

@[simp, grind =] theorem toFinsupp_single (i j : Λ) (s : S) :
    (single i j s).toFinsupp = Finsupp.single (i, j) s := rfl

@[simp, grind =] theorem entry_single_same (i j : Λ) (s : S) : (single i j s).entry i j = s := by
  simp [entry_def, single_def]

/-- Evaluating `single i j s` at a distinct index pair `(k, l)` yields `0`. -/
theorem entry_single_of_ne {i j k l : Λ} (h : (i, j) ≠ (k, l)) (s : S) :
    (single i j s).entry k l = 0 :=
  Finsupp.single_eq_of_ne h.symm

/-- Entry evaluation formula for the matrix unit `single i j s`. -/
theorem entry_single [DecidableEq Λ] (i j k l : Λ) (s : S) :
    (single i j s).entry k l = if i = k ∧ j = l then s else 0 := by
  by_cases h : i = k ∧ j = l
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
    exact entry_single_of_ne (fun hp ↦ h (Prod.mk.inj hp)) s

@[simp] theorem single_zero (i j : Λ) : single i j (0 : S) = 0 :=
  toFinsupp_injective (Finsupp.single_zero (i, j))

/-- For fixed coordinates `(i, j)`, `single i j` is injective in the entry value. -/
theorem single_injective (i j : Λ) : Function.Injective (single i j : S → FinSuppMatrix Λ S) :=
  fun _ _ h ↦ by simpa only [entry_single_same] using congr_arg (fun M ↦ M.entry i j) h

/-- `FinSuppMatrix Λ S` is nontrivial whenever `Λ` is nonempty and `S` is nontrivial. -/
instance instNontrivial [Nonempty Λ] [Nontrivial S] : Nontrivial (FinSuppMatrix Λ S) := by
  obtain ⟨i⟩ := ‹Nonempty Λ›; obtain ⟨s, t, hst⟩ := exists_pair_ne S
  exact ⟨⟨single i i s, single i i t, fun h ↦ hst (single_injective i i h)⟩⟩

/-- The finite set of row indices carrying at least one nonzero entry of `A`. -/
noncomputable def rowSupport (A : FinSuppMatrix Λ S) : Finset Λ :=
  @Finset.image _ _ (Classical.decEq Λ) Prod.fst A.toFinsupp.support

/-- The finite set of column indices carrying at least one nonzero entry of `A`. -/
noncomputable def colSupport (A : FinSuppMatrix Λ S) : Finset Λ :=
  @Finset.image _ _ (Classical.decEq Λ) Prod.snd A.toFinsupp.support

theorem rowSupport_def [DecidableEq Λ] (A : FinSuppMatrix Λ S) :
    A.rowSupport = A.toFinsupp.support.image Prod.fst := by ext i; simp [rowSupport]

theorem colSupport_def [DecidableEq Λ] (A : FinSuppMatrix Λ S) :
    A.colSupport = A.toFinsupp.support.image Prod.snd := by ext j; simp [colSupport]

@[simp, grind =] theorem mem_rowSupport_iff {A : FinSuppMatrix Λ S} {i : Λ} :
    i ∈ A.rowSupport ↔ ∃ j, A.entry i j ≠ 0 := by
  classical
  rw [rowSupport_def, Finset.mem_image]
  exact ⟨fun ⟨⟨_, j⟩, hp, h⟩ ↦ ⟨j, h ▸ Finsupp.mem_support_iff.mp hp⟩,
    fun ⟨j, hj⟩ ↦ ⟨(i, j), Finsupp.mem_support_iff.mpr hj, rfl⟩⟩

@[simp, grind =] theorem mem_colSupport_iff {A : FinSuppMatrix Λ S} {j : Λ} :
    j ∈ A.colSupport ↔ ∃ i, A.entry i j ≠ 0 := by
  classical
  rw [colSupport_def, Finset.mem_image]
  exact ⟨fun ⟨⟨i, _⟩, hp, h⟩ ↦ ⟨i, h ▸ Finsupp.mem_support_iff.mp hp⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i, j), Finsupp.mem_support_iff.mpr hi, rfl⟩⟩

/-- Entries in a row outside `A.rowSupport` vanish. -/
theorem entry_eq_zero_of_notMem_rowSupport {A : FinSuppMatrix Λ S} {i : Λ}
    (hi : i ∉ A.rowSupport) (j : Λ) : A.entry i j = 0 := by
  by_contra h; exact hi (mem_rowSupport_iff.mpr ⟨j, h⟩)

/-- Entries in a column outside `A.colSupport` vanish. -/
theorem entry_eq_zero_of_notMem_colSupport {A : FinSuppMatrix Λ S} {j : Λ}
    (hj : j ∉ A.colSupport) (i : Λ) : A.entry i j = 0 := by
  by_contra h; exact hj (mem_colSupport_iff.mpr ⟨i, h⟩)

@[simp] theorem rowSupport_zero : (0 : FinSuppMatrix Λ S).rowSupport = ∅ := by ext i; simp

@[simp] theorem colSupport_zero : (0 : FinSuppMatrix Λ S).colSupport = ∅ := by ext j; simp

/-- The row support of `single i j s` is contained in `{i}`. -/
theorem rowSupport_single_subset (i j : Λ) (s : S) : (single i j s).rowSupport ⊆ {i} := by
  intro k hk; obtain ⟨l, hl⟩ := mem_rowSupport_iff.mp hk; rw [Finset.mem_singleton]
  by_contra hki; exact hl (entry_single_of_ne (fun hp ↦ hki (Prod.mk.inj hp).1.symm) s)

/-- The column support of `single i j s` is contained in `{j}`. -/
theorem colSupport_single_subset (i j : Λ) (s : S) : (single i j s).colSupport ⊆ {j} := by
  intro l hl; obtain ⟨k, hk⟩ := mem_colSupport_iff.mp hl; rw [Finset.mem_singleton]
  by_contra hlj; exact hk (entry_single_of_ne (fun hp ↦ hlj (Prod.mk.inj hp).2.symm) s)
end Zero

/-! ### Additive monoid, additive group, and module structures -/

section SMul
variable {R : Type*} {Λ : Type u} {S : Type v} [Zero S] [SMulZeroClass R S]

/-- Entrywise zero-preserving scalar multiplication on `FinSuppMatrix Λ S`. -/
noncomputable instance instSMulZeroClass : SMulZeroClass R (FinSuppMatrix Λ S) where
  smul r A := ⟨r • A.toFinsupp⟩
  smul_zero r := ext fun _ _ ↦ smul_zero r

@[simp, grind =] theorem toFinsupp_smul (r : R) (A : FinSuppMatrix Λ S) :
    (r • A).toFinsupp = r • A.toFinsupp := rfl

@[simp, grind =] theorem entry_smul (r : R) (A : FinSuppMatrix Λ S) (i j : Λ) :
    (r • A).entry i j = r • A.entry i j := rfl

@[simp] theorem single_smul (r : R) (i j : Λ) (s : S) : single i j (r • s) = r • single i j s :=
  toFinsupp_injective (by simp [single_def, Finsupp.smul_single])

/-- Scalar multiplication does not enlarge row support. -/
theorem rowSupport_smul_subset (r : R) (A : FinSuppMatrix Λ S) :
    (r • A).rowSupport ⊆ A.rowSupport := fun _ hi ↦ by
  obtain ⟨j, hj⟩ := mem_rowSupport_iff.mp hi
  exact mem_rowSupport_iff.mpr ⟨j, fun h0 ↦ hj (by rw [entry_smul, h0, smul_zero])⟩

/-- Scalar multiplication does not enlarge column support. -/
theorem colSupport_smul_subset (r : R) (A : FinSuppMatrix Λ S) :
    (r • A).colSupport ⊆ A.colSupport := fun _ hj ↦ by
  obtain ⟨i, hi⟩ := mem_colSupport_iff.mp hj
  exact mem_colSupport_iff.mpr ⟨i, fun h0 ↦ hi (by rw [entry_smul, h0, smul_zero])⟩
end SMul

section AddCommMonoid
variable {Λ : Type u} {S : Type v} [AddCommMonoid S]

/-- Entrywise addition on `FinSuppMatrix Λ S`. -/
noncomputable instance instAdd : Add (FinSuppMatrix Λ S) := ⟨fun A B ↦ ⟨A.toFinsupp + B.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_add (A B : FinSuppMatrix Λ S) :
    (A + B).toFinsupp = A.toFinsupp + B.toFinsupp := rfl

@[simp, grind =] theorem entry_add (A B : FinSuppMatrix Λ S) (i j : Λ) :
    (A + B).entry i j = A.entry i j + B.entry i j := rfl

/-- Additive commutative monoid structure on `FinSuppMatrix Λ S`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (FinSuppMatrix Λ S) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := ext fun _ _ ↦ zero_nsmul _
  nsmul_succ n _ := ext fun _ _ ↦ succ_nsmul _ n
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _

@[simp] theorem toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → FinSuppMatrix Λ S) :
    (∑ x ∈ s, f x).toFinsupp = ∑ x ∈ s, (f x).toFinsupp := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem entry_sum {ι : Type*} (s : Finset ι) (f : ι → FinSuppMatrix Λ S)
    (i j : Λ) : (∑ x ∈ s, f x).entry i j = ∑ x ∈ s, (f x).entry i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Matrix unit formation is additive in the entry value. -/
theorem single_add (i j : Λ) (s t : S) : single i j (s + t) = single i j s + single i j t :=
  toFinsupp_injective (by simp [single_def, Finsupp.single_add])

/-- Every finitely supported matrix equals the sum of its matrix units over its support. -/
theorem sum_single_eq (A : FinSuppMatrix Λ S) :
    (∑ p ∈ A.toFinsupp.support, single p.1 p.2 (A.entry p.1 p.2)) = A :=
  toFinsupp_injective (by rw [toFinsupp_sum]; exact Finsupp.sum_single A.toFinsupp)

/-- Every finitely supported matrix decomposes as the double sum of matrix units over any
finite supersets of its row and column supports. -/
theorem sum_single_eq_of_subset {A : FinSuppMatrix Λ S} {R_idx C_idx : Finset Λ}
    (hR : A.rowSupport ⊆ R_idx) (hC : A.colSupport ⊆ C_idx) :
    (∑ i ∈ R_idx, ∑ j ∈ C_idx, single i j (A.entry i j)) = A := by
  classical
  ext a b; rw [entry_sum]; simp_rw [entry_sum, entry_single]
  by_cases ha : a ∈ R_idx
  · by_cases hb : b ∈ C_idx
    · rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hia])
        (fun h ↦ (h ha).elim),
        Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (fun h ↦ (h hb).elim)]
      simp
    · rw [entry_eq_zero_of_notMem_colSupport (fun h ↦ hb (hC h)) a]
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      simp [show j ≠ b from fun h ↦ hb (h ▸ hj)]
  · rw [entry_eq_zero_of_notMem_rowSupport (fun h ↦ ha (hR h)) b]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    simp [show i ≠ a from fun h ↦ ha (h ▸ hi)]

/-- The row support of a sum is contained in the union of the row supports. -/
theorem rowSupport_add_subset [DecidableEq Λ] (A B : FinSuppMatrix Λ S) :
    (A + B).rowSupport ⊆ A.rowSupport ∪ B.rowSupport := fun _ hi ↦ by
  obtain ⟨j, hj⟩ := mem_rowSupport_iff.mp hi
  rw [Finset.mem_union, mem_rowSupport_iff, mem_rowSupport_iff]
  by_contra h; push Not at h
  exact hj (by rw [entry_add, h.1 j, h.2 j, add_zero])

/-- The column support of a sum is contained in the union of the column supports. -/
theorem colSupport_add_subset [DecidableEq Λ] (A B : FinSuppMatrix Λ S) :
    (A + B).colSupport ⊆ A.colSupport ∪ B.colSupport := fun _ hj ↦ by
  obtain ⟨i, hi⟩ := mem_colSupport_iff.mp hj
  rw [Finset.mem_union, mem_colSupport_iff, mem_colSupport_iff]
  by_contra h; push Not at h
  exact hi (by rw [entry_add, h.1 i, h.2 i, add_zero])

/-- Left `R`-module structure on `FinSuppMatrix Λ S`. -/
noncomputable instance instModule {R : Type*} [Semiring R] [Module R S] :
    Module R (FinSuppMatrix Λ S) where
  one_smul _ := ext fun _ _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_smul R _
end AddCommMonoid

section AddCommGroup
variable {Λ : Type u} {S : Type v} [AddCommGroup S]

/-- Entrywise negation on `FinSuppMatrix Λ S`. -/
noncomputable instance instNeg : Neg (FinSuppMatrix Λ S) := ⟨fun A ↦ ⟨-A.toFinsupp⟩⟩

/-- Entrywise subtraction on `FinSuppMatrix Λ S`. -/
noncomputable instance instSub : Sub (FinSuppMatrix Λ S) :=
  ⟨fun A B ↦ ⟨A.toFinsupp - B.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_neg (A : FinSuppMatrix Λ S) : (-A).toFinsupp = -A.toFinsupp :=
  rfl

@[simp, grind =] theorem toFinsupp_sub (A B : FinSuppMatrix Λ S) :
    (A - B).toFinsupp = A.toFinsupp - B.toFinsupp := rfl

@[simp, grind =] theorem entry_neg (A : FinSuppMatrix Λ S) (i j : Λ) :
    (-A).entry i j = -A.entry i j := rfl

@[simp, grind =] theorem entry_sub (A B : FinSuppMatrix Λ S) (i j : Λ) :
    (A - B).entry i j = A.entry i j - B.entry i j := rfl

/-- Additive commutative group structure on `FinSuppMatrix Λ S`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FinSuppMatrix Λ S) where
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := ext fun _ _ ↦ zero_zsmul _
  zsmul_succ' n _ := ext fun _ _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := ext fun _ _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _

@[simp] theorem single_neg (i j : Λ) (s : S) : single i j (-s) = -single i j s :=
  toFinsupp_injective (by simp [single_def, Finsupp.single_neg])

/-- Matrix unit formation preserves subtraction in the entry value. -/
theorem single_sub (i j : Λ) (s t : S) : single i j (s - t) = single i j s - single i j t :=
  toFinsupp_injective (by simp [single_def, Finsupp.single_sub])

@[simp] theorem rowSupport_neg (A : FinSuppMatrix Λ S) : (-A).rowSupport = A.rowSupport := by
  ext i; simp

@[simp] theorem colSupport_neg (A : FinSuppMatrix Λ S) : (-A).colSupport = A.colSupport := by
  ext j; simp
end AddCommGroup

/-! ### Matrix multiplication, non-unital ring structure, and diagonal projections -/

section NonUnitalSemiring
variable {Λ : Type u} {S : Type v} [NonUnitalSemiring S]

/-- Matrix multiplication on `FinSuppMatrix Λ S`, defined via `Finsupp.sum`. -/
noncomputable instance instMul : Mul (FinSuppMatrix Λ S) where
  mul A B :=
    A.toFinsupp.sum fun p s ↦
      B.toFinsupp.sum fun q t ↦
        @ite _ (p.2 = q.1) (Classical.propDecidable _) (single p.1 q.2 (s * t)) 0

theorem mul_def [DecidableEq Λ] (A B : FinSuppMatrix Λ S) :
    A * B = A.toFinsupp.sum fun p s ↦
      B.toFinsupp.sum fun q t ↦ if p.2 = q.1 then single p.1 q.2 (s * t) else 0 := by
  change (A.toFinsupp.sum fun p s ↦ B.toFinsupp.sum fun q t ↦ _) = _
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases h : p.2 = q.1 <;> simp [h]

/-- Entry formula for `A * B` summed over any finite set `F` containing `A.colSupport`. -/
theorem entry_mul_eq_sum_of_colSupport_subset {A B : FinSuppMatrix Λ S} {F : Finset Λ}
    (hF : A.colSupport ⊆ F) (i j : Λ) :
    (A * B).entry i j = ∑ k ∈ F, A.entry i k * B.entry k j := by
  classical
  rw [mul_def, Finsupp.sum, entry_sum]
  have hterm : ∀ p ∈ A.toFinsupp.support,
      (B.toFinsupp.sum fun q t ↦ if p.2 = q.1 then single p.1 q.2 (A.toFinsupp p * t) else 0).entry
        i j = if p.1 = i then A.entry p.1 p.2 * B.entry p.2 j else 0 := by
    intro p _; rw [Finsupp.sum, entry_sum]
    by_cases hpi : p.1 = i
    · simp only [hpi, ↓reduceIte]
      by_cases hq : (p.2, j) ∈ B.toFinsupp.support
      · rw [Finset.sum_eq_single (p.2, j)]
        · rcases p with ⟨p1, p2⟩; subst hpi; simp [entry_def]
        · intro q _ hqne
          by_cases hpq : p.2 = q.1
          · simp only [hpq, ↓reduceIte]
            exact entry_single_of_ne (fun heq ↦ hqne (Prod.ext hpq.symm (Prod.mk.inj heq).2)) _
          · simp [hpq]
        · intro h'; exact (h' hq).elim
      · rw [show B.entry p.2 j = 0 from Finsupp.notMem_support_iff.mp hq, mul_zero]
        refine Finset.sum_eq_zero fun q hqmem ↦ ?_
        by_cases hpq : p.2 = q.1
        · simp only [hpq, ↓reduceIte]
          refine entry_single_of_ne (fun heq ↦ ?_) _
          have hqeq : q = (p.2, j) := Prod.ext hpq.symm (Prod.mk.inj heq).2
          exact hq (hqeq ▸ hqmem)
        · simp [hpq]
    · simp only [hpi, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hpq : p.2 = q.1
      · simp only [hpq, ↓reduceIte]
        exact entry_single_of_ne (fun heq ↦ hpi (Prod.mk.inj heq).1) _
      · simp [hpq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hsub : (∑ k ∈ F.filter (fun k ↦ A.entry i k ≠ 0), A.entry i k * B.entry k j) =
      ∑ k ∈ F, A.entry i k * B.entry k j := by
    refine Finset.sum_subset (Finset.filter_subset _ F) fun k hk hkn ↦ ?_
    simp only [Finset.mem_filter, not_and, not_not] at hkn; rw [hkn hk, zero_mul]
  rw [← hsub]
  refine Finset.sum_nbij' Prod.snd (fun k ↦ (i, k))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpS, rfl⟩
      have hne : A.entry p.1 p.2 ≠ 0 := Finsupp.mem_support_iff.mp hpS
      exact Finset.mem_filter.mpr ⟨hF (mem_colSupport_iff.mpr ⟨p.1, hne⟩), hne⟩)
    (fun k hk ↦
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hk).2, rfl⟩)
    (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩; rfl) (fun _ _ ↦ rfl)
    (fun p hp ↦ by rcases Finset.mem_filter.mp hp with ⟨_, rfl⟩; rfl)

/-- Entry formula for `A * B` summed over `A.colSupport`. -/
theorem entry_mul (A B : FinSuppMatrix Λ S) (i j : Λ) :
    (A * B).entry i j = ∑ k ∈ A.colSupport, A.entry i k * B.entry k j :=
  entry_mul_eq_sum_of_colSupport_subset Finset.Subset.rfl i j

/-- Entry formula for `A * B` summed over any finite set `F` containing `B.rowSupport`. -/
theorem entry_mul_eq_sum_of_rowSupport_subset {A B : FinSuppMatrix Λ S} {F : Finset Λ}
    (hF : B.rowSupport ⊆ F) (i j : Λ) :
    (A * B).entry i j = ∑ k ∈ F, A.entry i k * B.entry k j := by
  classical
  rw [entry_mul_eq_sum_of_colSupport_subset (F := A.colSupport ∪ F) Finset.subset_union_left]
  symm
  refine Finset.sum_subset Finset.subset_union_right fun k _ hkF ↦ ?_
  rw [entry_eq_zero_of_notMem_rowSupport (fun h ↦ hkF (hF h)) j, mul_zero]

/-- Row support of a matrix product is contained in the row support of the left factor. -/
theorem rowSupport_mul_subset (A B : FinSuppMatrix Λ S) : (A * B).rowSupport ⊆ A.rowSupport := by
  intro i hi; obtain ⟨j, hj⟩ := mem_rowSupport_iff.mp hi; by_contra hiA
  refine hj ?_; rw [entry_mul]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [entry_eq_zero_of_notMem_rowSupport hiA k, zero_mul]

/-- Column support of a matrix product is contained in the column support of the right factor. -/
theorem colSupport_mul_subset (A B : FinSuppMatrix Λ S) : (A * B).colSupport ⊆ B.colSupport := by
  intro j hj; obtain ⟨i, hi⟩ := mem_colSupport_iff.mp hj; by_contra hjB
  refine hi ?_; rw [entry_mul]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [entry_eq_zero_of_notMem_colSupport hjB k, mul_zero]

/-- Non-unital semiring structure on `FinSuppMatrix Λ S`. -/
noncomputable instance instNonUnitalSemiring : NonUnitalSemiring (FinSuppMatrix Λ S) where
  left_distrib _ _ _ := ext fun _ _ ↦ by simp only [entry_add, entry_mul, mul_add,
    Finset.sum_add_distrib]
  right_distrib A B C := ext fun i j ↦ by
    rw [entry_add, entry_mul_eq_sum_of_rowSupport_subset Finset.Subset.rfl,
      entry_mul_eq_sum_of_rowSupport_subset Finset.Subset.rfl,
      entry_mul_eq_sum_of_rowSupport_subset Finset.Subset.rfl, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [entry_add, add_mul]
  zero_mul _ := ext fun _ _ ↦ by simp [entry_mul]
  mul_zero _ := ext fun _ _ ↦ by simp [entry_mul]
  mul_assoc A B C := ext fun i j ↦ by
    rw [entry_mul_eq_sum_of_rowSupport_subset (B := C) Finset.Subset.rfl,
      entry_mul_eq_sum_of_colSupport_subset (A := A) Finset.Subset.rfl]
    simp_rw [entry_mul_eq_sum_of_colSupport_subset (A := A) Finset.Subset.rfl,
      entry_mul_eq_sum_of_rowSupport_subset (B := C) Finset.Subset.rfl,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

@[simp] theorem single_mul_single_same (i k j : Λ) (s t : S) :
    single i k s * single k j t = single i j (s * t) := by
  classical
  ext a b
  rw [entry_mul_eq_sum_of_colSupport_subset (colSupport_single_subset i k s), Finset.sum_singleton,
    entry_single, entry_single, entry_single]
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb]

/-- The product of two matrix units with mismatched inner indices vanishes. -/
theorem single_mul_single_of_ne {i k k' j : Λ} (h : k ≠ k') (s t : S) :
    single i k s * single k' j t = 0 := by
  ext a b
  rw [entry_mul_eq_sum_of_colSupport_subset (colSupport_single_subset i k s), Finset.sum_singleton,
    entry_zero, entry_single_of_ne (fun hp ↦ h (Prod.mk.inj hp).1.symm), mul_zero]

/-- Multiplication rule for matrix units `single i k s * single k' j t`. -/
theorem single_mul_single [DecidableEq Λ] (i k k' j : Λ) (s t : S) :
    single i k s * single k' j t = if k = k' then single i j (s * t) else 0 := by
  by_cases h : k = k'
  · subst h; simp
  · simp [h, single_mul_single_of_ne h]

/-- Scalar associativity `(r • A) * B = r • (A * B)` on `FinSuppMatrix Λ S`. -/
instance instIsScalarTower {R : Type*} [Semiring R] [Module R S] [IsScalarTower R S S] :
    IsScalarTower R (FinSuppMatrix Λ S) (FinSuppMatrix Λ S) where
  smul_assoc r A B := ext fun i j ↦ by
    simp only [smul_eq_mul, entry_smul]
    rw [entry_mul_eq_sum_of_rowSupport_subset Finset.Subset.rfl,
      entry_mul_eq_sum_of_rowSupport_subset Finset.Subset.rfl, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [entry_smul, smul_mul_assoc]

/-- Right scalar commutativity `A * (r • B) = r • (A * B)` on `FinSuppMatrix Λ S`. -/
instance instSMulCommClass {R : Type*} [Semiring R] [Module R S] [SMulCommClass R S S] :
    SMulCommClass R (FinSuppMatrix Λ S) (FinSuppMatrix Λ S) where
  smul_comm r A B := ext fun i j ↦ by
    simp only [smul_eq_mul, entry_smul]
    rw [entry_mul, entry_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [entry_smul, mul_smul_comm]

/-- For a finite index type `Λ`, `FinSuppMatrix Λ S` is ring-isomorphic to `Matrix Λ Λ S`. -/
noncomputable def toMatrixRingEquiv [Fintype Λ] : FinSuppMatrix Λ S ≃+* Matrix Λ Λ S where
  toFun A := Matrix.of A.entry
  invFun M := ⟨Finsupp.equivFunOnFinite.symm (Function.uncurry M)⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext i j; rfl
  map_add' _ _ := by ext i j; rfl
  map_mul' A B := by
    ext i j; exact entry_mul_eq_sum_of_colSupport_subset (Finset.subset_univ _) i j

@[simp, grind =] theorem toMatrixRingEquiv_apply [Fintype Λ] (A : FinSuppMatrix Λ S) (i j : Λ) :
    toMatrixRingEquiv A i j = A.entry i j := rfl

@[simp, grind =] theorem toMatrixRingEquiv_symm_apply [Fintype Λ] (M : Matrix Λ Λ S) (i j : Λ) :
    (toMatrixRingEquiv.symm M).entry i j = M i j := rfl

/-- For a finite index type `Λ`, `FinSuppMatrix Λ S` is isomorphic to `Matrix Λ Λ S` as a
non-unital `R`-algebra. -/
noncomputable def toMatrixNonUnitalAlgEquiv (R : Type*) [Semiring R] [Module R S] [Fintype Λ] :
    FinSuppMatrix Λ S ≃ₙₐ[R] Matrix Λ Λ S where
  toRingEquiv := toMatrixRingEquiv
  map_smul' _ _ := by ext i j; rfl

@[simp, grind =] theorem toMatrixNonUnitalAlgEquiv_apply {R : Type*} [Semiring R] [Module R S]
    [Fintype Λ] (A : FinSuppMatrix Λ S) (i j : Λ) :
    toMatrixNonUnitalAlgEquiv R A i j = A.entry i j := rfl

@[simp, grind =] theorem toMatrixNonUnitalAlgEquiv_symm_apply {R : Type*} [Semiring R] [Module R S]
    [Fintype Λ] (M : Matrix Λ Λ S) (i j : Λ) :
    ((toMatrixNonUnitalAlgEquiv R).symm M).entry i j = M i j := rfl
end NonUnitalSemiring

section NonUnitalRing
variable {Λ : Type u} {S : Type v} [NonUnitalRing S]
/-- Non-unital ring structure on `FinSuppMatrix Λ S`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (FinSuppMatrix Λ S) :=
  { instNonUnitalSemiring, instAddCommGroup with }
end NonUnitalRing

section DiagProj
variable {Λ : Type u} {S : Type v} [Semiring S]

/-- The diagonal idempotent projection `∑ i ∈ F, single i i 1` supported on `F : Finset Λ`. -/
noncomputable def diagProj (F : Finset Λ) : FinSuppMatrix Λ S := ∑ i ∈ F, single i i (1 : S)

theorem diagProj_def (F : Finset Λ) : diagProj (S := S) F = ∑ i ∈ F, single i i (1 : S) := rfl

/-- Entry evaluation of `diagProj F` at `(i, j)`. -/
theorem entry_diagProj [DecidableEq Λ] (F : Finset Λ) (i j : Λ) :
    (diagProj (S := S) F).entry i j = if i = j ∧ i ∈ F then 1 else 0 := by
  rw [diagProj_def, entry_sum]; simp_rw [entry_single]
  by_cases h : i = j ∧ i ∈ F
  · rcases h with ⟨rfl, hi⟩
    simp only [and_self, hi, ↓reduceIte]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun h' ↦ (h' hi).elim)]; simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [show ¬(k = i ∧ k = j) from fun ⟨h1, h2⟩ ↦ h ⟨h1.symm.trans h2, h1 ▸ hk⟩]

/-- The row support of `diagProj F` is contained in `F`. -/
theorem rowSupport_diagProj_subset (F : Finset Λ) : (diagProj (S := S) F).rowSupport ⊆ F := by
  classical
  intro i hi; by_contra hiF; obtain ⟨j, hj⟩ := mem_rowSupport_iff.mp hi
  exact hj (by simp [entry_diagProj, hiF])

/-- The column support of `diagProj F` is contained in `F`. -/
theorem colSupport_diagProj_subset (F : Finset Λ) : (diagProj (S := S) F).colSupport ⊆ F := by
  classical
  intro j hj; by_contra hjF; obtain ⟨i, hi⟩ := mem_colSupport_iff.mp hj
  refine hi ?_; rw [entry_diagProj]
  by_cases hij : i = j
  · subst hij; simp [hjF]
  · simp [hij]

/-- Left multiplication by `diagProj F` fixes every matrix with row support inside `F`. -/
theorem diagProj_mul_eq_self {A : FinSuppMatrix Λ S} {F : Finset Λ} (hF : A.rowSupport ⊆ F) :
    diagProj F * A = A := by
  classical
  have hcol := colSupport_diagProj_subset (S := S) F
  generalize hP : diagProj (S := S) F = P at hcol ⊢
  ext i j
  rw [entry_mul_eq_sum_of_colSupport_subset hcol, ← hP]
  by_cases hi : i ∈ F
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [entry_diagProj, Ne.symm hki])
      (fun h ↦ (h hi).elim)]
    simp [entry_diagProj, hi]
  · rw [entry_eq_zero_of_notMem_rowSupport (fun h ↦ hi (hF h)) j]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [entry_diagProj, hi]

/-- Right multiplication by `diagProj F` fixes every matrix with column support inside `F`. -/
theorem mul_diagProj_eq_self {A : FinSuppMatrix Λ S} {F : Finset Λ} (hF : A.colSupport ⊆ F) :
    A * diagProj F = A := by
  classical
  have hrow := rowSupport_diagProj_subset (S := S) F
  generalize hP : diagProj (S := S) F = P at hrow ⊢
  ext i j
  rw [entry_mul_eq_sum_of_rowSupport_subset hrow, ← hP]
  by_cases hj : j ∈ F
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [entry_diagProj, hkj])
      (fun h ↦ (h hj).elim)]
    simp [entry_diagProj, hj]
  · rw [entry_eq_zero_of_notMem_colSupport (fun h ↦ hj (hF h)) i]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [entry_diagProj, hj]
    · simp [entry_diagProj, hkj]

/-- If `diagProj F * A = A`, then `A.rowSupport ⊆ F`. -/
theorem rowSupport_subset_of_diagProj_mul_eq {A : FinSuppMatrix Λ S} {F : Finset Λ}
    (h : diagProj F * A = A) : A.rowSupport ⊆ F := by
  have hrow := rowSupport_diagProj_subset (S := S) F
  generalize diagProj (S := S) F = P at h hrow
  rw [← h]
  exact (rowSupport_mul_subset P A).trans hrow

/-- If `A * diagProj F = A`, then `A.colSupport ⊆ F`. -/
theorem colSupport_subset_of_mul_diagProj_eq {A : FinSuppMatrix Λ S} {F : Finset Λ}
    (h : A * diagProj F = A) : A.colSupport ⊆ F := by
  have hcol := colSupport_diagProj_subset (S := S) F
  generalize diagProj (S := S) F = P at h hcol
  rw [← h]
  exact (colSupport_mul_subset A P).trans hcol

/-- `diagProj F * A = A` holds if and only if `A.rowSupport ⊆ F`. -/
@[simp] theorem diagProj_mul_eq_self_iff {A : FinSuppMatrix Λ S} {F : Finset Λ} :
    diagProj F * A = A ↔ A.rowSupport ⊆ F :=
  ⟨rowSupport_subset_of_diagProj_mul_eq, diagProj_mul_eq_self⟩

/-- `A * diagProj F = A` holds if and only if `A.colSupport ⊆ F`. -/
@[simp] theorem mul_diagProj_eq_self_iff {A : FinSuppMatrix Λ S} {F : Finset Λ} :
    A * diagProj F = A ↔ A.colSupport ⊆ F :=
  ⟨colSupport_subset_of_mul_diagProj_eq, mul_diagProj_eq_self⟩

/-- Every diagonal projection `diagProj F` is idempotent. -/
theorem isIdempotentElem_diagProj (F : Finset Λ) : IsIdempotentElem (diagProj (S := S) F) :=
  diagProj_mul_eq_self (rowSupport_diagProj_subset F)

/-- Every finitely supported matrix admits a diagonal projection acting as a two-sided local
identity on it. -/
theorem exists_diagProj_mul_eq (A : FinSuppMatrix Λ S) :
    ∃ F : Finset Λ, diagProj F * A = A ∧ A * diagProj F = A := by
  classical
  exact ⟨A.rowSupport ∪ A.colSupport, diagProj_mul_eq_self Finset.subset_union_left,
    mul_diagProj_eq_self Finset.subset_union_right⟩
end DiagProj

/-! ### Column-bounded ascending chain stabilization -/

section ChainStabilization
variable {Λ : Type u} {S : Type v} [Ring S]

/-- For a fixed row index `i₀ : Λ`, a finite column set `F : Finset Λ`, and a left ideal `L` of
`FinSuppMatrix Λ S`, the left `S`-submodule of row vectors `v : F → S` whose `i₀`-th row
placement `∑ j : F, single i₀ j.1 (v j)` belongs to `L`. -/
noncomputable def rowSubmodule (i₀ : Λ) (F : Finset Λ)
    (L : NonUnitalSubring (FinSuppMatrix Λ S)) (hL : L.IsLeftIdeal) : Submodule S (F → S) where
  carrier := {v : F → S | (∑ j : F, single i₀ j.val (v j)) ∈ L}
  zero_mem' := by change (∑ j : F, single i₀ j.val (0 : S)) ∈ L; simp [L.zero_mem]
  add_mem' {u v} hu hv := by
    change (∑ j : F, single i₀ j.val (u j + v j)) ∈ L
    simp_rw [single_add, Finset.sum_add_distrib]; exact L.add_mem hu hv
  smul_mem' s {v} hv := by
    change (∑ j : F, single i₀ j.val (s * v j)) ∈ L
    have hmul : single i₀ i₀ s * (∑ j : F, single i₀ j.val (v j)) =
        ∑ j : F, single i₀ j.val (s * v j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ single_mul_single_same _ _ _ _ _
    rw [← hmul]; exact hL.mul_mem_left (single i₀ i₀ s) hv

theorem rowSubmodule_def (i₀ : Λ) (F : Finset Λ)
    (L : NonUnitalSubring (FinSuppMatrix Λ S)) (hL : L.IsLeftIdeal) :
    (rowSubmodule i₀ F L hL : Set (F → S)) =
      {v : F → S | (∑ j : F, single i₀ j.val (v j)) ∈ L} := rfl

@[simp, grind =] theorem mem_rowSubmodule_iff {i₀ : Λ} {F : Finset Λ}
    {L : NonUnitalSubring (FinSuppMatrix Λ S)} {hL : L.IsLeftIdeal} {v : F → S} :
    v ∈ rowSubmodule i₀ F L hL ↔ (∑ j : F, single i₀ j.val (v j)) ∈ L := Iff.rfl

private lemma single_one_mul_eq_row_sum {A : FinSuppMatrix Λ S} {F : Finset Λ}
    (hcol : A.colSupport ⊆ F) (i₀ i : Λ) :
    single i₀ i (1 : S) * A = ∑ j : F, single i₀ j.val (A.entry i j.val) := by
  classical
  ext a b
  rw [entry_mul_eq_sum_of_colSupport_subset (colSupport_single_subset i₀ i (1 : S)),
    Finset.sum_singleton, entry_sum, entry_single]
  simp_rw [entry_single]
  by_cases ha : i₀ = a
  · subst ha; simp only [and_true, ↓reduceIte, one_mul, true_and]
    by_cases hb : b ∈ F
    · rw [Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hjb ↦ by simp [show j.val ≠ b from fun h ↦
        hjb (Subtype.ext h)]) (fun h' ↦ (h' (Finset.mem_univ _)).elim)]; simp
    · rw [entry_eq_zero_of_notMem_colSupport (fun h ↦ hb (hcol h)) i]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp [show j.val ≠ b from fun h ↦ hb
          (h ▸ j.property)]).symm
  · simp [ha]

/-- Inclusion of left ideals whose elements have column support inside `F` is completely
determined by inclusion of their `i₀`-row submodules in `F → S`. -/
theorem le_iff_rowSubmodule_le {i₀ : Λ} {F : Finset Λ}
    {L₁ L₂ : NonUnitalSubring (FinSuppMatrix Λ S)}
    (hL₁ : L₁.IsLeftIdeal) (hL₂ : L₂.IsLeftIdeal)
    (hcol₁ : ∀ A ∈ L₁, A.colSupport ⊆ F) :
    L₁ ≤ L₂ ↔ rowSubmodule i₀ F L₁ hL₁ ≤ rowSubmodule i₀ F L₂ hL₂ := by
  refine ⟨fun hle _ hv ↦ hle hv, fun hsub A hA ↦ ?_⟩
  have hcolA : A.colSupport ⊆ F := hcol₁ A hA
  have hrow : ∀ i : Λ, (∑ j : F, single i j.val (A.entry i j.val)) ∈ L₂ := by
    intro i
    have hv₁ : (fun j : F ↦ A.entry i j.val) ∈ rowSubmodule i₀ F L₁ hL₁ := by
      rw [mem_rowSubmodule_iff, ← single_one_mul_eq_row_sum hcolA i₀ i]
      exact hL₁.mul_mem_left (single i₀ i (1 : S)) hA
    have hshift : single i i₀ (1 : S) * (∑ j : F, single i₀ j.val (A.entry i j.val)) =
        ∑ j : F, single i j.val (A.entry i j.val) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [single_mul_single_same, one_mul]
    rw [← hshift]; exact hL₂.mul_mem_left (single i i₀ (1 : S)) (hsub hv₁)
  have hdecomp : A = ∑ i ∈ A.rowSupport, ∑ j : F, single i j.val (A.entry i j.val) := by
    calc A = ∑ i ∈ A.rowSupport, ∑ j ∈ F, single i j (A.entry i j) :=
          (sum_single_eq_of_subset Finset.Subset.rfl hcolA).symm
      _ = ∑ i ∈ A.rowSupport, ∑ j : F, single i j.val (A.entry i j.val) :=
          Finset.sum_congr rfl fun i _ ↦
            (Finset.sum_attach F (fun j ↦ single i j (A.entry i j))).symm
  rw [hdecomp]; exact sum_mem fun i _ ↦ hrow i

/-- Over a left Noetherian ring `S`, every ascending chain of left ideals in `FinSuppMatrix Λ S`
whose elements have column support inside a fixed finite set `F : Finset Λ` stabilizes. -/
theorem exists_stabilize_of_colSupport_subset [IsNoetherianRing S] (F : Finset Λ)
    {J : ℕ → NonUnitalSubring (FinSuppMatrix Λ S)}
    (hJ : Monotone J) (hL : ∀ n, (J n).IsLeftIdeal)
    (hcol : ∀ n, ∀ A ∈ J n, A.colSupport ⊆ F) :
    ∃ N, ∀ m ≥ N, J m = J N := by
  by_cases hΛ : Nonempty Λ
  · obtain ⟨i₀⟩ := hΛ
    let chain : ℕ →o Submodule S (F → S) :=
      ⟨fun n ↦ rowSubmodule i₀ F (J n) (hL n), fun _ _ hmn _ hv ↦ hJ hmn hv⟩
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
      (inferInstance : IsNoetherian S (F → S)) chain
    refine ⟨N, fun m hm ↦ le_antisymm ?_ (hJ hm)⟩
    rw [le_iff_rowSubmodule_le (i₀ := i₀) (hL m) (hL N) (hcol m)]
    exact (hN m hm).symm.le
  · refine ⟨0, fun m _ ↦ le_antisymm (fun A _ ↦ ?_) (hJ (Nat.zero_le m))⟩
    have hA0 : A = 0 := by ext i _; exact (hΛ ⟨i⟩).elim
    exact hA0 ▸ (J 0).zero_mem

/-- Over a left Noetherian ring `S`, every ascending chain of left ideals in `FinSuppMatrix Λ S`
whose elements are fixed on the right by `diagProj F` stabilizes. -/
theorem exists_stabilize_of_mul_diagProj [IsNoetherianRing S] (F : Finset Λ)
    {J : ℕ → NonUnitalSubring (FinSuppMatrix Λ S)}
    (hJ : Monotone J) (hL : ∀ n, (J n).IsLeftIdeal)
    (hproj : ∀ n, ∀ A ∈ J n, A * diagProj F = A) :
    ∃ N, ∀ m ≥ N, J m = J N :=
  exists_stabilize_of_colSupport_subset F hJ hL fun n A hA ↦
    colSupport_subset_of_mul_diagProj_eq (hproj n A hA)
end ChainStabilization

end FinSuppMatrix

/-! ### Direct sums of finitely supported matrix rings -/

/-- The external direct sum $\bigoplus_{\gamma \in \Gamma} \mathrm{FinSuppMatrix}(\Lambda_\gamma,
S_\gamma)$ of a family of finitely supported matrix rings, wrapping
`Π₀ γ : Γ, FinSuppMatrix (Λ γ) (S γ)` to carry coordinatewise non-unital ring multiplication. -/
structure DirectSumFinSupp (Γ : Type w) (Λ : Γ → Type u) (S : Γ → Type v)
    [∀ γ, Zero (S γ)] where
  /-- The underlying finitely supported dependent function of matrices. -/
  toDFinsupp : Π₀ γ : Γ, FinSuppMatrix (Λ γ) (S γ)

namespace DirectSumFinSupp

section Zero
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, Zero (S γ)]

/-- The `γ`-th matrix component of an element of `DirectSumFinSupp Γ Λ S`. -/
def component (x : DirectSumFinSupp Γ Λ S) (γ : Γ) : FinSuppMatrix (Λ γ) (S γ) := x.toDFinsupp γ

theorem component_def (x : DirectSumFinSupp Γ Λ S) (γ : Γ) : x.component γ = x.toDFinsupp γ := rfl

@[simp, grind =] theorem component_mk (f : Π₀ γ : Γ, FinSuppMatrix (Λ γ) (S γ)) (γ : Γ) :
    (mk f).component γ = f γ := rfl

/-- Two elements of `DirectSumFinSupp Γ Λ S` are equal if all their components coincide. -/
@[ext] theorem ext {x y : DirectSumFinSupp Γ Λ S} (h : ∀ γ, x.component γ = y.component γ) :
    x = y := by cases x; cases y; congr 1; exact DFinsupp.ext h

/-- Extracting the underlying `DFinsupp` is injective. -/
theorem toDFinsupp_injective : Function.Injective (toDFinsupp (Γ := Γ) (Λ := Λ) (S := S)) :=
  fun _ _ h ↦ ext fun γ ↦ by rw [component_def, component_def, h]

/-- The zero element of `DirectSumFinSupp Γ Λ S`. -/
instance instZero : Zero (DirectSumFinSupp Γ Λ S) := ⟨⟨0⟩⟩

/-- Default inhabitant of `DirectSumFinSupp Γ Λ S`, given by `0`. -/
instance instInhabited : Inhabited (DirectSumFinSupp Γ Λ S) := ⟨0⟩

@[simp, grind =] theorem toDFinsupp_zero : (0 : DirectSumFinSupp Γ Λ S).toDFinsupp = 0 := rfl

@[simp, grind =] theorem component_zero (γ : Γ) : (0 : DirectSumFinSupp Γ Λ S).component γ = 0 :=
  rfl

/-- The finite set of summand indices `γ : Γ` at which `x.component γ ≠ 0`. -/
noncomputable def support (x : DirectSumFinSupp Γ Λ S) : Finset Γ :=
  @DFinsupp.support _ _ (Classical.decEq Γ) _ (fun _ _ ↦ Classical.propDecidable _) x.toDFinsupp

theorem support_def [DecidableEq Γ] [∀ γ, DecidableEq (FinSuppMatrix (Λ γ) (S γ))]
    (x : DirectSumFinSupp Γ Λ S) : x.support = x.toDFinsupp.support := by ext γ; simp [support]

@[simp, grind =] theorem mem_support_iff {x : DirectSumFinSupp Γ Λ S} {γ : Γ} :
    γ ∈ x.support ↔ x.component γ ≠ 0 := by simp [support, component_def]

/-- Components outside `x.support` vanish. -/
theorem component_eq_zero_of_notMem_support {x : DirectSumFinSupp Γ Λ S} {γ : Γ}
    (hγ : γ ∉ x.support) : x.component γ = 0 := by
  by_contra h; exact hγ (mem_support_iff.mpr h)

@[simp] theorem support_zero : (0 : DirectSumFinSupp Γ Λ S).support = ∅ := by ext γ; simp
end Zero

section SMul
variable {R : Type*} {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v}
  [∀ γ, Zero (S γ)] [∀ γ, SMulZeroClass R (S γ)]

/-- Coordinatewise zero-preserving scalar multiplication on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instSMulZeroClass : SMulZeroClass R (DirectSumFinSupp Γ Λ S) where
  smul r x := ⟨r • x.toDFinsupp⟩
  smul_zero r := DirectSumFinSupp.ext fun _ ↦ smul_zero r

@[simp, grind =] theorem toDFinsupp_smul (r : R) (x : DirectSumFinSupp Γ Λ S) :
    (r • x).toDFinsupp = r • x.toDFinsupp := rfl

@[simp, grind =] theorem component_smul (r : R) (x : DirectSumFinSupp Γ Λ S) (γ : Γ) :
    (r • x).component γ = r • x.component γ := rfl
end SMul

section AddCommMonoid
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, AddCommMonoid (S γ)]

/-- Coordinatewise addition on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instAdd : Add (DirectSumFinSupp Γ Λ S) :=
  ⟨fun x y ↦ ⟨x.toDFinsupp + y.toDFinsupp⟩⟩

@[simp, grind =] theorem toDFinsupp_add (x y : DirectSumFinSupp Γ Λ S) :
    (x + y).toDFinsupp = x.toDFinsupp + y.toDFinsupp := rfl

@[simp, grind =] theorem component_add (x y : DirectSumFinSupp Γ Λ S) (γ : Γ) :
    (x + y).component γ = x.component γ + y.component γ := rfl

/-- Additive commutative monoid structure on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (DirectSumFinSupp Γ Λ S) where
  add_assoc _ _ _ := DirectSumFinSupp.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := DirectSumFinSupp.ext fun _ ↦ zero_add _
  add_zero _ := DirectSumFinSupp.ext fun _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := DirectSumFinSupp.ext fun _ ↦ zero_nsmul _
  nsmul_succ n _ := DirectSumFinSupp.ext fun _ ↦ succ_nsmul _ n
  add_comm _ _ := DirectSumFinSupp.ext fun _ ↦ add_comm _ _

@[simp, grind =] theorem component_sum {ι : Type*} (s : Finset ι)
    (f : ι → DirectSumFinSupp Γ Λ S) (γ : Γ) :
    (∑ i ∈ s, f i).component γ = ∑ i ∈ s, (f i).component γ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinatewise left `R`-module structure on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instModule {R : Type*} [Semiring R] [∀ γ, Module R (S γ)] :
    Module R (DirectSumFinSupp Γ Λ S) where
  one_smul _ := DirectSumFinSupp.ext fun _ ↦ one_smul R _
  mul_smul _ _ _ := DirectSumFinSupp.ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := DirectSumFinSupp.ext fun _ ↦ smul_zero _
  smul_add _ _ _ := DirectSumFinSupp.ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := DirectSumFinSupp.ext fun _ ↦ add_smul _ _ _
  zero_smul _ := DirectSumFinSupp.ext fun _ ↦ zero_smul R _
end AddCommMonoid

section AddCommGroup
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, AddCommGroup (S γ)]

/-- Coordinatewise negation on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instNeg : Neg (DirectSumFinSupp Γ Λ S) := ⟨fun x ↦ ⟨-x.toDFinsupp⟩⟩

/-- Coordinatewise subtraction on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instSub : Sub (DirectSumFinSupp Γ Λ S) :=
  ⟨fun x y ↦ ⟨x.toDFinsupp - y.toDFinsupp⟩⟩

@[simp, grind =] theorem component_neg (x : DirectSumFinSupp Γ Λ S) (γ : Γ) :
    (-x).component γ = -x.component γ := rfl

@[simp, grind =] theorem component_sub (x y : DirectSumFinSupp Γ Λ S) (γ : Γ) :
    (x - y).component γ = x.component γ - y.component γ := rfl

/-- Additive commutative group structure on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instAddCommGroup : AddCommGroup (DirectSumFinSupp Γ Λ S) where
  sub_eq_add_neg _ _ := DirectSumFinSupp.ext fun _ ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := DirectSumFinSupp.ext fun _ ↦ zero_zsmul _
  zsmul_succ' n _ := DirectSumFinSupp.ext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := DirectSumFinSupp.ext fun _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := DirectSumFinSupp.ext fun _ ↦ neg_add_cancel _
end AddCommGroup

section NonUnitalSemiring
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, NonUnitalSemiring (S γ)]

/-- Coordinatewise matrix multiplication on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instMul : Mul (DirectSumFinSupp Γ Λ S) where
  mul x y :=
    ⟨DFinsupp.zipWith (fun _ A B ↦ A * B) (fun _ ↦ zero_mul 0) x.toDFinsupp y.toDFinsupp⟩

@[simp, grind =] theorem component_mul (x y : DirectSumFinSupp Γ Λ S) (γ : Γ) :
    (x * y).component γ = x.component γ * y.component γ := rfl

/-- Support of a product is contained in the support of the left factor. -/
theorem support_mul_subset_left (x y : DirectSumFinSupp Γ Λ S) :
    (x * y).support ⊆ x.support := fun _ hγ ↦ by
  rw [mem_support_iff] at hγ ⊢; exact fun hx ↦ hγ (by rw [component_mul, hx, zero_mul])

/-- Support of a product is contained in the support of the right factor. -/
theorem support_mul_subset_right (x y : DirectSumFinSupp Γ Λ S) :
    (x * y).support ⊆ y.support := fun _ hγ ↦ by
  rw [mem_support_iff] at hγ ⊢; exact fun hy ↦ hγ (by rw [component_mul, hy, mul_zero])

/-- Coordinatewise non-unital semiring structure on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instNonUnitalSemiring : NonUnitalSemiring (DirectSumFinSupp Γ Λ S) where
  left_distrib _ _ _ := DirectSumFinSupp.ext fun _ ↦ mul_add _ _ _
  right_distrib _ _ _ := DirectSumFinSupp.ext fun _ ↦ add_mul _ _ _
  zero_mul _ := DirectSumFinSupp.ext fun _ ↦ zero_mul _
  mul_zero _ := DirectSumFinSupp.ext fun _ ↦ mul_zero _
  mul_assoc _ _ _ := DirectSumFinSupp.ext fun _ ↦ mul_assoc _ _ _

/-- Left scalar associativity on `DirectSumFinSupp Γ Λ S`. -/
instance instIsScalarTower {R : Type*} [Semiring R] [∀ γ, Module R (S γ)]
    [∀ γ, IsScalarTower R (S γ) (S γ)] :
    IsScalarTower R (DirectSumFinSupp Γ Λ S) (DirectSumFinSupp Γ Λ S) where
  smul_assoc r x y := DirectSumFinSupp.ext fun γ ↦ smul_mul_assoc r (x.component γ) (y.component γ)

/-- Right scalar commutativity on `DirectSumFinSupp Γ Λ S`. -/
instance instSMulCommClass {R : Type*} [Semiring R] [∀ γ, Module R (S γ)]
    [∀ γ, SMulCommClass R (S γ) (S γ)] :
    SMulCommClass R (DirectSumFinSupp Γ Λ S) (DirectSumFinSupp Γ Λ S) where
  smul_comm r x y := DirectSumFinSupp.ext fun γ ↦
    (mul_smul_comm r (x.component γ) (y.component γ)).symm

/-- Canonical non-unital ring embedding of the `γ`-th matrix summand into
`DirectSumFinSupp Γ Λ S`. -/
noncomputable def of (γ : Γ) :
    FinSuppMatrix (Λ γ) (S γ) →ₙ+* DirectSumFinSupp Γ Λ S where
  toFun A := ⟨@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ A⟩
  map_zero' := DirectSumFinSupp.ext fun γ' ↦ by
    change (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ 0) γ' =
      0
    simp
  map_add' A B := DirectSumFinSupp.ext fun γ' ↦ by
    change (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ
      (A + B)) γ' =
      (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ A) γ' +
      (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ B) γ'
    by_cases h : γ' = γ
    · subst h
      rw [@DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ),
        @DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ),
        @DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ)]
    · rw [@DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) _ _
          _ h,
        @DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) _ _
          _ h,
        @DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) _ _
          _ h,
        add_zero]
  map_mul' A B := DirectSumFinSupp.ext fun γ' ↦ by
    change (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ
      (A * B)) γ' =
      (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ A) γ' *
      (@DFinsupp.single Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ B) γ'
    by_cases h : γ' = γ
    · subst h
      rw [@DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ),
        @DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ),
        @DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ)]
    · rw [@DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) _ _
          _ h,
        @DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) _ _
          _ h,
        @DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) _ _
          _ h,
        zero_mul]

@[simp, grind =] theorem component_of_same (γ : Γ) (A : FinSuppMatrix (Λ γ) (S γ)) :
    (of γ A).component γ = A :=
  @DFinsupp.single_eq_same Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ A

/-- Evaluating `of γ A` at a distinct summand `γ' ≠ γ` yields `0`. -/
theorem component_of_ne {γ γ' : Γ} (h : γ' ≠ γ) (A : FinSuppMatrix (Λ γ) (S γ)) :
    (of γ A).component γ' = 0 :=
  @DFinsupp.single_eq_of_ne Γ (fun γ ↦ FinSuppMatrix (Λ γ) (S γ)) _ (Classical.decEq Γ) γ γ' A h

theorem of_def [DecidableEq Γ] (γ : Γ) (A : FinSuppMatrix (Λ γ) (S γ)) :
    of γ A = ⟨DFinsupp.single γ A⟩ := DirectSumFinSupp.ext fun γ' ↦ by
  by_cases h : γ' = γ
  · subst h; rw [component_of_same, component_mk, DFinsupp.single_eq_same]
  · rw [component_of_ne h, component_mk, DFinsupp.single_eq_of_ne h]

/-- Component evaluation of `of γ A`. -/
theorem component_of [DecidableEq Γ] (γ γ' : Γ) (A : FinSuppMatrix (Λ γ) (S γ)) :
    (of γ A).component γ' = if h : γ = γ' then Eq.recOn h A else 0 := by
  rw [of_def, component_mk, DFinsupp.single_apply]

/-- The summand embedding `of γ` is injective. -/
theorem of_injective (γ : Γ) : Function.Injective (of (Γ := Γ) (Λ := Λ) (S := S) γ) :=
  fun _ _ h ↦ by simpa only [component_of_same] using congr_arg (fun x ↦ x.component γ) h

/-- Elements embedded into distinct summands multiply to `0`. -/
theorem of_mul_of_ne {γ₁ γ₂ : Γ} (h : γ₁ ≠ γ₂)
    (A : FinSuppMatrix (Λ γ₁) (S γ₁)) (B : FinSuppMatrix (Λ γ₂) (S γ₂)) :
    of γ₁ A * of γ₂ B = 0 := DirectSumFinSupp.ext fun γ ↦ by
  rw [component_mul, component_zero]
  by_cases h₁ : γ = γ₁
  · subst h₁; rw [component_of_ne h, mul_zero]
  · rw [component_of_ne h₁, zero_mul]

/-- The support of `of γ A` is contained in `{γ}`. -/
theorem support_of_subset (γ : Γ) (A : FinSuppMatrix (Λ γ) (S γ)) :
    (of γ A).support ⊆ {γ} := fun _ hγ' ↦ by
  rw [Finset.mem_singleton]; by_contra hne
  exact (mem_support_iff.mp hγ') (component_of_ne hne A)

/-- Every element of `DirectSumFinSupp Γ Λ S` decomposes as the sum of its embedded components
over any finite set `G` containing its support. -/
theorem sum_of_component_eq_of_subset {x : DirectSumFinSupp Γ Λ S} {G : Finset Γ}
    (hG : x.support ⊆ G) : (∑ γ ∈ G, of γ (x.component γ)) = x := by
  classical
  refine DirectSumFinSupp.ext fun γ' ↦ ?_
  rw [component_sum]
  by_cases h : γ' ∈ G
  · rw [Finset.sum_eq_single γ' (fun _ _ hγ ↦ component_of_ne (Ne.symm hγ) _)
      (fun h' ↦ (h' h).elim)]
    exact component_of_same γ' (x.component γ')
  · rw [component_eq_zero_of_notMem_support (fun hs ↦ h (hG hs))]
    exact Finset.sum_eq_zero fun γ hγ ↦ component_of_ne (fun heq : γ' = γ ↦ h (heq ▸ hγ)) _

/-- Every element of `DirectSumFinSupp Γ Λ S` equals the sum of its embedded components over its
support. -/
theorem sum_of_component_eq (x : DirectSumFinSupp Γ Λ S) :
    (∑ γ ∈ x.support, of γ (x.component γ)) = x :=
  sum_of_component_eq_of_subset Finset.Subset.rfl

/-- Canonical non-unital `R`-algebra embedding of the `γ`-th matrix summand into
`DirectSumFinSupp Γ Λ S`. -/
noncomputable def ofAlgHom (R : Type*) [Semiring R] [∀ γ, Module R (S γ)] (γ : Γ) :
    FinSuppMatrix (Λ γ) (S γ) →ₙₐ[R] DirectSumFinSupp Γ Λ S where
  toFun := of γ
  map_zero' := map_zero (of γ)
  map_add' := map_add (of γ)
  map_mul' := map_mul (of γ)
  map_smul' r A := DirectSumFinSupp.ext fun γ' ↦ by
    by_cases h : γ' = γ
    · subst h; simp
    · simp [component_of_ne h]

theorem ofAlgHom_def (R : Type*) [Semiring R] [∀ γ, Module R (S γ)] (γ : Γ)
    (A : FinSuppMatrix (Λ γ) (S γ)) : ofAlgHom R γ A = of γ A := rfl

@[simp, grind =] theorem coe_ofAlgHom (R : Type*) [Semiring R] [∀ γ, Module R (S γ)] (γ : Γ) :
    ⇑(ofAlgHom (Γ := Γ) (Λ := Λ) (S := S) R γ) = of γ := rfl
end NonUnitalSemiring

section NonUnitalRing
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, NonUnitalRing (S γ)]
/-- Coordinatewise non-unital ring structure on `DirectSumFinSupp Γ Λ S`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (DirectSumFinSupp Γ Λ S) :=
  { instNonUnitalSemiring, instAddCommGroup with }
end NonUnitalRing

section DiagProj
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, Semiring (S γ)]

/-- Direct-sum diagonal projection `∑ γ ∈ G, of γ (FinSuppMatrix.diagProj (F γ))`. -/
noncomputable def diagProj (G : Finset Γ) (F : ∀ γ, Finset (Λ γ)) : DirectSumFinSupp Γ Λ S :=
  ∑ γ ∈ G, of γ (FinSuppMatrix.diagProj (F γ))

theorem diagProj_def (G : Finset Γ) (F : ∀ γ, Finset (Λ γ)) :
    diagProj (S := S) G F = ∑ γ ∈ G, of γ (FinSuppMatrix.diagProj (F γ)) := rfl

/-- The `γ`-th component of `diagProj G F` is `FinSuppMatrix.diagProj (F γ)` when `γ ∈ G`. -/
theorem component_diagProj_of_mem {G : Finset Γ} {F : ∀ γ, Finset (Λ γ)} {γ : Γ} (hγ : γ ∈ G) :
    (diagProj (S := S) G F).component γ = FinSuppMatrix.diagProj (F γ) := by
  classical
  rw [diagProj_def, component_sum,
    Finset.sum_eq_single γ (fun _ _ hne ↦ component_of_ne (Ne.symm hne) _) (fun h' ↦ (h' hγ).elim)]
  exact component_of_same γ _

/-- The `γ`-th component of `diagProj G F` vanishes when `γ ∉ G`. -/
theorem component_diagProj_of_notMem {G : Finset Γ} {F : ∀ γ, Finset (Λ γ)} {γ : Γ}
    (hγ : γ ∉ G) : (diagProj (S := S) G F).component γ = 0 := by
  rw [diagProj_def, component_sum]
  exact Finset.sum_eq_zero fun γ' hγ' ↦ component_of_ne (fun heq : γ = γ' ↦ hγ (heq ▸ hγ')) _

/-- Every direct-sum diagonal projection is idempotent. -/
theorem isIdempotentElem_diagProj (G : Finset Γ) (F : ∀ γ, Finset (Λ γ)) :
    IsIdempotentElem (diagProj (S := S) G F) := DirectSumFinSupp.ext fun γ ↦ by
  rw [component_mul]
  by_cases hγ : γ ∈ G
  · rw [component_diagProj_of_mem hγ]; exact FinSuppMatrix.isIdempotentElem_diagProj (F γ)
  · rw [component_diagProj_of_notMem hγ, mul_zero]

/-- `x * diagProj G F = x` holds if and only if `x.support ⊆ G` and every component `γ ∈ G` has
column support inside `F γ`. -/
@[simp] theorem mul_diagProj_eq_self_iff {x : DirectSumFinSupp Γ Λ S} {G : Finset Γ}
    {F : ∀ γ, Finset (Λ γ)} :
    x * diagProj G F = x ↔ x.support ⊆ G ∧ ∀ γ ∈ G, (x.component γ).colSupport ⊆ F γ := by
  refine ⟨fun h ↦ ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩, fun ⟨hG, hF⟩ ↦ DirectSumFinSupp.ext fun γ ↦ ?_⟩
  · by_contra hγG
    have hc := congr_arg (fun y : DirectSumFinSupp Γ Λ S ↦ y.component γ) h
    rw [component_mul, component_diagProj_of_notMem hγG, mul_zero] at hc
    exact (mem_support_iff.mp hγ) hc.symm
  · have hc := congr_arg (fun y : DirectSumFinSupp Γ Λ S ↦ y.component γ) h
    rw [component_mul, component_diagProj_of_mem hγ] at hc
    exact FinSuppMatrix.colSupport_subset_of_mul_diagProj_eq hc
  · rw [component_mul]
    by_cases hγ : γ ∈ G
    · rw [component_diagProj_of_mem hγ]; exact FinSuppMatrix.mul_diagProj_eq_self (hF γ hγ)
    · rw [component_diagProj_of_notMem hγ, mul_zero,
        component_eq_zero_of_notMem_support (fun hs ↦ hγ (hG hs))]

/-- `diagProj G F * x = x` holds if and only if `x.support ⊆ G` and every component `γ ∈ G` has
row support inside `F γ`. -/
@[simp] theorem diagProj_mul_eq_self_iff {x : DirectSumFinSupp Γ Λ S} {G : Finset Γ}
    {F : ∀ γ, Finset (Λ γ)} :
    diagProj G F * x = x ↔ x.support ⊆ G ∧ ∀ γ ∈ G, (x.component γ).rowSupport ⊆ F γ := by
  refine ⟨fun h ↦ ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩, fun ⟨hG, hF⟩ ↦ DirectSumFinSupp.ext fun γ ↦ ?_⟩
  · by_contra hγG
    have hc := congr_arg (fun y : DirectSumFinSupp Γ Λ S ↦ y.component γ) h
    rw [component_mul, component_diagProj_of_notMem hγG, zero_mul] at hc
    exact (mem_support_iff.mp hγ) hc.symm
  · have hc := congr_arg (fun y : DirectSumFinSupp Γ Λ S ↦ y.component γ) h
    rw [component_mul, component_diagProj_of_mem hγ] at hc
    exact FinSuppMatrix.rowSupport_subset_of_diagProj_mul_eq hc
  · rw [component_mul]
    by_cases hγ : γ ∈ G
    · rw [component_diagProj_of_mem hγ]; exact FinSuppMatrix.diagProj_mul_eq_self (hF γ hγ)
    · rw [component_diagProj_of_notMem hγ, zero_mul,
        component_eq_zero_of_notMem_support (fun hs ↦ hγ (hG hs))]

/-- Every element of `DirectSumFinSupp Γ Λ S` admits a direct-sum diagonal projection fixing it
on both sides. -/
theorem exists_diagProj_mul_eq (x : DirectSumFinSupp Γ Λ S) :
    ∃ (G : Finset Γ) (F : ∀ γ, Finset (Λ γ)), diagProj G F * x = x ∧ x * diagProj G F = x := by
  classical
  exact ⟨x.support, fun γ ↦ (x.component γ).rowSupport ∪ (x.component γ).colSupport,
    diagProj_mul_eq_self_iff.mpr ⟨Finset.Subset.rfl, fun _ _ ↦ Finset.subset_union_left⟩,
    mul_diagProj_eq_self_iff.mpr ⟨Finset.Subset.rfl, fun _ _ ↦ Finset.subset_union_right⟩⟩
end DiagProj

/-! ### Principal left ideals and direct-sum chain stabilization -/

section ChainStabilization
variable {Γ : Type w} {Λ : Γ → Type u} {S : Γ → Type v} [∀ γ, Ring (S γ)]

/-- The principal left ideal generated by `a : DirectSumFinSupp Γ Λ S`, consisting of all left
multiples `r * a` (equivalently `r * a + m • a`, since `a` admits a local left unit). -/
noncomputable def principalLeftIdeal (a : DirectSumFinSupp Γ Λ S) :
    NonUnitalSubring (DirectSumFinSupp Γ Λ S) where
  carrier := {x | ∃ r, r * a = x}
  zero_mem' := ⟨0, zero_mul a⟩
  add_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, add_mul r₁ r₂ a⟩
  neg_mem' := by rintro _ ⟨r, rfl⟩; exact ⟨-r, neg_mul r a⟩
  mul_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨(r₁ * a) * r₂, mul_assoc (r₁ * a) r₂ a⟩

theorem principalLeftIdeal_def (a : DirectSumFinSupp Γ Λ S) :
    (principalLeftIdeal a : Set (DirectSumFinSupp Γ Λ S)) = {x | ∃ r, r * a = x} := rfl

@[simp, grind =] theorem mem_principalLeftIdeal_iff {a x : DirectSumFinSupp Γ Λ S} :
    x ∈ principalLeftIdeal a ↔ ∃ r, r * a = x := Iff.rfl

/-- `principalLeftIdeal a` is a left ideal of `DirectSumFinSupp Γ Λ S`. -/
theorem isLeftIdeal_principalLeftIdeal (a : DirectSumFinSupp Γ Λ S) :
    (principalLeftIdeal a).IsLeftIdeal := by
  rintro s _ ⟨r, rfl⟩; exact ⟨s * r, mul_assoc s r a⟩

/-- Every element `a` belongs to `principalLeftIdeal a` via its local left diagonal projection. -/
theorem self_mem_principalLeftIdeal (a : DirectSumFinSupp Γ Λ S) : a ∈ principalLeftIdeal a :=
  ⟨diagProj a.support (fun γ ↦ (a.component γ).rowSupport),
    diagProj_mul_eq_self_iff.mpr ⟨Finset.Subset.rfl, fun _ _ ↦ Finset.Subset.rfl⟩⟩

/-- Membership in `principalLeftIdeal a` is equivalent to the standard non-unital principal
left-ideal description `∃ r m, r * a + m • a = x`. -/
theorem mem_principalLeftIdeal_iff_exists_zsmul {a x : DirectSumFinSupp Γ Λ S} :
    x ∈ principalLeftIdeal a ↔ ∃ (r : DirectSumFinSupp Γ Λ S) (m : ℤ), r * a + m • a = x := by
  refine ⟨fun ⟨r, h⟩ ↦ ⟨r, 0, by simpa using h⟩, fun ⟨r, m, h⟩ ↦ ?_⟩
  obtain ⟨e, he⟩ := self_mem_principalLeftIdeal a
  exact ⟨r + m • e, by rw [add_mul, smul_mul_assoc, he, h]⟩

/-- `principalLeftIdeal a` is the least left ideal of `DirectSumFinSupp Γ Λ S` containing `a`. -/
theorem principalLeftIdeal_le_iff {a : DirectSumFinSupp Γ Λ S}
    {L : NonUnitalSubring (DirectSumFinSupp Γ Λ S)} (hL : L.IsLeftIdeal) :
    principalLeftIdeal a ≤ L ↔ a ∈ L :=
  ⟨fun hle ↦ hle (self_mem_principalLeftIdeal a), fun ha _ ⟨r, hr⟩ ↦ hr ▸ hL.mul_mem_left r ha⟩

private lemma of_component_mem_of_isLeftIdeal {L : NonUnitalSubring (DirectSumFinSupp Γ Λ S)}
    (hL : L.IsLeftIdeal) {x : DirectSumFinSupp Γ Λ S} (hx : x ∈ L) (γ : Γ) :
    of γ (x.component γ) ∈ L := by
  have heq : of γ (FinSuppMatrix.diagProj (x.component γ).rowSupport) * x =
      of γ (x.component γ) := DirectSumFinSupp.ext fun γ' ↦ by
    rw [component_mul]
    by_cases h : γ' = γ
    · subst h; rw [component_of_same, component_of_same]
      exact FinSuppMatrix.diagProj_mul_eq_self Finset.Subset.rfl
    · rw [component_of_ne h, component_of_ne h, zero_mul]
  rw [← heq]; exact hL.mul_mem_left _ hx

/-- Over a family of left Noetherian rings `S γ`, any ascending chain of left ideals in
`DirectSumFinSupp Γ Λ S` whose elements are supported inside a fixed finite set `G : Finset Γ`
with each `γ`-component having column support inside `F γ` stabilizes. -/
theorem exists_stabilize_of_support_and_colSupport_subset [∀ γ, IsNoetherianRing (S γ)]
    (G : Finset Γ) (F : ∀ γ, Finset (Λ γ))
    {J : ℕ → NonUnitalSubring (DirectSumFinSupp Γ Λ S)}
    (hJ : Monotone J) (hL : ∀ n, (J n).IsLeftIdeal)
    (hG : ∀ n, ∀ x ∈ J n, x.support ⊆ G)
    (hF : ∀ n, ∀ x ∈ J n, ∀ γ ∈ G, (x.component γ).colSupport ⊆ F γ) :
    ∃ N, ∀ m ≥ N, J m = J N := by
  have hcomp : ∀ γ ∈ G, ∃ Nγ, ∀ m ≥ Nγ, (J m).comap (of γ) = (J Nγ).comap (of γ) := by
    intro γ hγ
    refine FinSuppMatrix.exists_stabilize_of_colSupport_subset (F γ)
      (fun _ _ hmn _ hA ↦ hJ hmn hA) (fun n ↦ (hL n).comap (of γ)) fun n A hA ↦ ?_
    simpa only [component_of_same] using hF n (of γ A) hA γ hγ
  classical
  let N : ℕ := G.sup fun γ ↦ if hγ : γ ∈ G then (hcomp γ hγ).choose else 0
  refine ⟨N, fun m hm ↦ le_antisymm (fun x hx ↦ ?_) (hJ hm)⟩
  rw [← sum_of_component_eq_of_subset (hG m x hx)]
  refine sum_mem fun γ hγ ↦ ?_
  have hNγ_le : (hcomp γ hγ).choose ≤ N := by
    have hle := Finset.le_sup (f := fun γ ↦ if hγ : γ ∈ G then (hcomp γ hγ).choose else 0) hγ
    simpa only [hγ, ↓reduceDIte] using hle
  have hmem_m : x.component γ ∈ (J m).comap (of γ) := of_component_mem_of_isLeftIdeal (hL m) hx γ
  rw [(hcomp γ hγ).choose_spec m (hNγ_le.trans hm), ← (hcomp γ hγ).choose_spec N hNγ_le] at hmem_m
  exact hmem_m

/-- Over a family of left Noetherian rings `S γ`, any ascending chain of left ideals in
`DirectSumFinSupp Γ Λ S` whose elements are fixed on the right by a fixed element `e`
stabilizes. -/
theorem exists_stabilize_of_mul_right_eq [∀ γ, IsNoetherianRing (S γ)]
    (e : DirectSumFinSupp Γ Λ S)
    {J : ℕ → NonUnitalSubring (DirectSumFinSupp Γ Λ S)}
    (hJ : Monotone J) (hL : ∀ n, (J n).IsLeftIdeal)
    (he : ∀ n, ∀ x ∈ J n, x * e = x) :
    ∃ N, ∀ m ≥ N, J m = J N := by
  refine exists_stabilize_of_support_and_colSupport_subset e.support
    (fun γ ↦ (e.component γ).colSupport) hJ hL
    (fun n x hx ↦ he n x hx ▸ support_mul_subset_right x e) fun n x hx γ _ ↦ ?_
  have hc : x.component γ * e.component γ = x.component γ := by
    simpa only [component_mul] using
      congr_arg (fun y : DirectSumFinSupp Γ Λ S ↦ y.component γ) (he n x hx)
  rw [← hc]; exact FinSuppMatrix.colSupport_mul_subset (x.component γ) (e.component γ)

/-- Over a family of left Noetherian rings `S γ`, any ascending chain of left ideals contained in
the principal left ideal generated by a fixed element `a : DirectSumFinSupp Γ Λ S` stabilizes. -/
theorem exists_stabilize_of_le_principalLeftIdeal [∀ γ, IsNoetherianRing (S γ)]
    (a : DirectSumFinSupp Γ Λ S)
    {J : ℕ → NonUnitalSubring (DirectSumFinSupp Γ Λ S)}
    (hJ : Monotone J) (hL : ∀ n, (J n).IsLeftIdeal)
    (ha : ∀ n, J n ≤ principalLeftIdeal a) :
    ∃ N, ∀ m ≥ N, J m = J N := by
  let e : DirectSumFinSupp Γ Λ S := diagProj a.support (fun γ ↦ (a.component γ).colSupport)
  have hae : a * e = a :=
    mul_diagProj_eq_self_iff.mpr ⟨Finset.Subset.rfl, fun _ _ ↦ Finset.Subset.rfl⟩
  refine exists_stabilize_of_mul_right_eq e hJ hL fun n x hx ↦ ?_
  obtain ⟨r, rfl⟩ := ha n hx; rw [mul_assoc, hae]
end ChainStabilization

end DirectSumFinSupp

/-! ### Concrete non-vacuity and sharpness witnesses -/

namespace FinSuppMatrix

/-- Over any infinite index type `Λ` and nontrivial ring `S`, `FinSuppMatrix Λ S` has no left
multiplicative identity. -/
theorem exists_mul_ne_of_infinite {Λ : Type u} {S : Type v}
    [Infinite Λ] [Ring S] [Nontrivial S] (u : FinSuppMatrix Λ S) :
    ∃ x : FinSuppMatrix Λ S, u * x ≠ x := by
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset u.rowSupport
  refine ⟨single i i (1 : S), fun h ↦ ?_⟩
  have hEntry := congr_arg (fun M : FinSuppMatrix Λ S ↦ M.entry i i) h
  rw [entry_single_same, entry_mul] at hEntry
  have hzero : (∑ k ∈ u.colSupport, u.entry i k * (single i i (1 : S)).entry k i) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [entry_eq_zero_of_notMem_rowSupport hi k, zero_mul]
  rw [hzero] at hEntry; exact zero_ne_one hEntry

/-- `FinSuppMatrix ℕ ℤ` has no multiplicative identity. -/
theorem exists_mul_ne_nat_int (u : FinSuppMatrix ℕ ℤ) :
    ∃ x : FinSuppMatrix ℕ ℤ, u * x ≠ x := exists_mul_ne_of_infinite u

/-- Concrete nontriviality and finite-index ring-isomorphism witness for
`FinSuppMatrix (Fin 2) ℤ ≃+* Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_ringEquiv_fin2_int :
    Nonempty (FinSuppMatrix (Fin 2) ℤ ≃+* Matrix (Fin 2) (Fin 2) ℤ) ∧
      Nontrivial (FinSuppMatrix (Fin 2) ℤ) := ⟨⟨toMatrixRingEquiv⟩, inferInstance⟩

/-- Sharpness witness: dropping the uniform finite column-support bound allows a strictly
ascending chain of left ideals in `FinSuppMatrix ℕ ℤ` that never stabilizes. -/
theorem exists_nonstabilizing_leftIdeal_chain_nat_int :
    ∃ J : ℕ → NonUnitalSubring (FinSuppMatrix ℕ ℤ),
      Monotone J ∧ (∀ n, (J n).IsLeftIdeal) ∧ ¬ ∃ N, ∀ m ≥ N, J m = J N := by
  let J : ℕ → NonUnitalSubring (FinSuppMatrix ℕ ℤ) := fun n ↦
    { carrier := {A : FinSuppMatrix ℕ ℤ | A.colSupport ⊆ Finset.range n}
      zero_mem' := by simp
      add_mem' := fun {A B} hA hB ↦ (colSupport_add_subset A B).trans (Finset.union_subset hA hB)
      neg_mem' := fun {A} hA ↦ by
        change (-A).colSupport ⊆ Finset.range n; rw [colSupport_neg]; exact hA
      mul_mem' := fun {A B} _ hB ↦ (colSupport_mul_subset A B).trans hB }
  refine ⟨J, fun _ _ hmn _ hA ↦ hA.trans (Finset.range_mono hmn),
    fun _ r A hA ↦ (colSupport_mul_subset r A).trans hA, ?_⟩
  rintro ⟨N, hN⟩
  have hmem : single 0 N (1 : ℤ) ∈ J (N + 1) :=
    (colSupport_single_subset 0 N (1 : ℤ)).trans
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  rw [hN (N + 1) (Nat.le_succ N)] at hmem
  exact (Finset.mem_range.mp (hmem (mem_colSupport_iff.mpr ⟨0, by simp⟩))).false

end FinSuppMatrix

end Matrix
