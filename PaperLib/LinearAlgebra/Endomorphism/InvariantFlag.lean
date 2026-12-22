module

public import PaperLib.LinearAlgebra.Endomorphism.Subquotient
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ParabolicSubgroup
public import Mathlib.LinearAlgebra.Trace

import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Finite Invariant Filtrations, Unipotent Subgroups, and Graded Spectral Factorization

Iterating subquotient passage (`PaperLib.LinearAlgebra.Endomorphism.Subquotient`) along an
exhaustive monotone `n`-step filtration `F : Fin (n + 1) → Submodule R M` yields nilpotency,
unipotent group structure, polynomial annihilation, and spectral multiplicativity theorems:

1. **Semiring nilpotency of strictly filtration-lowering operators**: over any semiring `R`, every
   strictly `F`-lowering endomorphism (`f(F_{i+1}) ⊆ F_i`) along an exhaustive monotone `n`-step
   filtration preserves `F` and satisfies `f ^ n = 0` (`IsStrictlyFiltrationLowering.pow_eq_zero`).
2. **Filtration-step endomorphisms and the filtration-unipotent subgroup**: over any ring `R`,
   `Module.End.filtrationStepEnd` packages the `n` step subquotient endomorphisms of an
   `F`-preserving operator, while `F`-unipotent operators (`f x - x ∈ F_i` on `F_{i+1}`) satisfy
   `(f - 1) ^ n = 0`, invert via the explicit geometric sum `∑ k ∈ Finset.range n, (1 - f) ^ k`
   (`IsFiltrationUnipotent.toUnits`), and form `LinearMap.GeneralLinearGroup.flagUnipotentSubgroup`.
3. **Graded polynomial annihilation and spectral factorization**: over any commutative ring `R`, if
   polynomials `p_i ∈ R[X]` annihilate the step endomorphisms `f.filtrationStepEnd F hf i`, then
   `∏ i, p_i` annihilates `f` (`Module.End.aeval_prod_eq_zero_of_filtrationStepEnd`); over fields on
   finite-dimensional vector spaces, `charpoly`, `trace`, and `det` factor across the `n` step
   subquotients.
4. **Concrete integral filtration witnesses**: on `ℤ × ℤ` with `Module.End.intProdStdFiltration`,
   the upper-triangular shear `Module.End.intProdFlagShear` is `F`-unipotent with `(u - 1) ^ 2 = 0`
   and `u - 1 ≠ 0`, whereas `Module.End.intProdSwapEndo` fails to preserve `F`.

## Main declarations

- `Module.End.IsExhaustiveFiltration`, `Module.End.PreservesFiltration`,
  `Module.End.IsStrictlyFiltrationLowering`, `Module.End.IsFiltrationUnipotent`,
  `Module.End.filtrationStepEnd`: finite filtration predicates and step subquotient endomorphisms.
- `Module.End.IsStrictlyFiltrationLowering.preservesFiltration`,
  `Module.End.IsStrictlyFiltrationLowering.pow_eq_zero`,
  `Module.End.IsFiltrationUnipotent.toUnits`,
  `Module.End.mem_flagUnipotentSubgroup_iff_isFiltrationUnipotent`: semiring
  nilpotency bound, explicit geometric-series unit, and `F`-unipotent subgroup of `(End R M)ˣ`.
- `Module.End.aeval_prod_eq_zero_of_filtrationStepEnd`,
  `Module.End.aeval_prod_X_sub_C_eq_zero_of_sub_smul_mem`,
  `Module.End.charpoly_eq_prod_filtrationStepEnd`, `Module.End.trace_eq_sum_filtrationStepEnd`,
  `Module.End.det_eq_prod_filtrationStepEnd`: graded polynomial annihilator product and flag
  factorization of `charpoly`, `trace`, and `det`.
- `Module.End.intProdStdFiltration`, `Module.End.intProdFlagShear`, `Module.End.intProdSwapEndo`,
  `Module.End.not_isExhaustiveFiltration_bot_intProd`,
  `Module.End.not_isStrictlyFiltrationLowering_id_intProd`: concrete `2`-step filtration witnesses
  on `ℤ × ℤ`.
-/

@[expose] public section

open Polynomial

namespace Module.End

/-! ### Semiring filtrations and nilpotency of strictly filtration-lowering endomorphisms -/

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An `n`-step submodule family `F : Fin (n + 1) → Submodule R M` is an *exhaustive monotone
`n`-step filtration* of `M` if `F` is monotone, `F 0 = ⊥`, and `F (Fin.last n) = ⊤`. -/
def IsExhaustiveFiltration {n : ℕ} (F : Fin (n + 1) → Submodule R M) : Prop :=
  Monotone F ∧ F 0 = ⊥ ∧ F (Fin.last n) = ⊤

/-- Definitional unfolding of `Module.End.IsExhaustiveFiltration`. -/
theorem isExhaustiveFiltration_def {n : ℕ} (F : Fin (n + 1) → Submodule R M) :
    IsExhaustiveFiltration F = (Monotone F ∧ F 0 = ⊥ ∧ F (Fin.last n) = ⊤) := rfl

/-- Equivalence characterizing `IsExhaustiveFiltration F` by monotonicity and endpoints `⊥` and
`⊤`. -/
@[grind =]
theorem isExhaustiveFiltration_iff {n : ℕ} {F : Fin (n + 1) → Submodule R M} :
    IsExhaustiveFiltration F ↔ Monotone F ∧ F 0 = ⊥ ∧ F (Fin.last n) = ⊤ := Iff.rfl

/-- Monotonicity component of `IsExhaustiveFiltration`. -/
theorem IsExhaustiveFiltration.monotone {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hF : IsExhaustiveFiltration F) : Monotone F := hF.1

/-- Initial `F 0 = ⊥` condition of `IsExhaustiveFiltration`. -/
theorem IsExhaustiveFiltration.bot {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hF : IsExhaustiveFiltration F) : F 0 = ⊥ := hF.2.1

/-- Terminal `F (Fin.last n) = ⊤` condition of `IsExhaustiveFiltration`. -/
theorem IsExhaustiveFiltration.top {n : ℕ} {F : Fin (n + 1) → Submodule R M}
    (hF : IsExhaustiveFiltration F) : F (Fin.last n) = ⊤ := hF.2.2

/-- An endomorphism `f ∈ End_R(M)` *preserves* a finite filtration `F` if `f(F_i) ⊆ F_i` for
every `i : Fin (n + 1)`. -/
def PreservesFiltration (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M) : Prop :=
  ∀ i : Fin (n + 1), ∀ x ∈ F i, f x ∈ F i

/-- Definitional unfolding of `Module.End.PreservesFiltration`. -/
theorem preservesFiltration_def (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M) :
    f.PreservesFiltration F = ∀ i : Fin (n + 1), ∀ x ∈ F i, f x ∈ F i := rfl

/-- Equivalence characterizing `f.PreservesFiltration F` elementwise on each filtration step. -/
@[grind =]
theorem preservesFiltration_iff {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} :
    f.PreservesFiltration F ↔ ∀ i : Fin (n + 1), ∀ x ∈ F i, f x ∈ F i := Iff.rfl

/-- An endomorphism `f ∈ End_R(M)` is *strictly `F`-lowering* if `f(F_{i+1}) ⊆ F_i` for every `0
≤ i < n`. -/
def IsStrictlyFiltrationLowering (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M) : Prop :=
  ∀ i : Fin n, ∀ x ∈ F i.succ, f x ∈ F i.castSucc

/-- Definitional unfolding of `Module.End.IsStrictlyFiltrationLowering`. -/
theorem isStrictlyFiltrationLowering_def (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M) :
    f.IsStrictlyFiltrationLowering F = ∀ i : Fin n, ∀ x ∈ F i.succ, f x ∈ F i.castSucc := rfl

/-- Equivalence characterizing `f.IsStrictlyFiltrationLowering F` elementwise on each step. -/
@[grind =]
theorem isStrictlyFiltrationLowering_iff {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} :
    f.IsStrictlyFiltrationLowering F ↔ ∀ i : Fin n, ∀ x ∈ F i.succ, f x ∈ F i.castSucc := Iff.rfl

/-- Any strictly `F`-lowering endomorphism along an exhaustive monotone filtration `F` preserves
every step of `F`. -/
theorem IsStrictlyFiltrationLowering.preservesFiltration {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsStrictlyFiltrationLowering F) :
    f.PreservesFiltration F := by
  refine Fin.cases ?_ ?_
  · intro x hx
    rw [hF.bot, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · intro i x hx
    exact hF.monotone (Fin.castSucc_le_succ i) (hf i x hx)

private lemma pow_apply_mem_filtration_of_isStrictlyFiltrationLowering {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hf : f.IsStrictlyFiltrationLowering F) :
    ∀ k : ℕ, ∀ hk : k ≤ n, ∀ x ∈ F (Fin.last n),
      (f ^ k) x ∈ F ⟨n - k, by omega⟩
  | 0, _, x, hx => by
    have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    rw [pow_zero, _root_.one_apply_eq_self, hlast]
    exact hx
  | k + 1, hk, x, hx => by
    have hih := pow_apply_mem_filtration_of_isStrictlyFiltrationLowering hf k (by omega) x hx
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    have hi_succ : i.succ = ⟨n - k, by omega⟩ := by
      ext
      change (n - (k + 1)) + 1 = n - k
      omega
    rw [pow_succ', _root_.mul_apply_eq_comp]
    rw [← hi_succ] at hih
    exact hf i _ hih

/-- Over any semiring `R`, if `F` is an exhaustive monotone `n`-step filtration of `M` and `f` is
strictly `F`-lowering, then `f ^ n = 0`. -/
theorem IsStrictlyFiltrationLowering.pow_eq_zero {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsStrictlyFiltrationLowering F) :
    f ^ n = 0 := by
  ext x
  have hmem := pow_apply_mem_filtration_of_isStrictlyFiltrationLowering hf n le_rfl x
    (hF.top ▸ Submodule.mem_top)
  have hzero_idx : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
  rwa [hzero_idx, hF.bot, Submodule.mem_bot] at hmem

/-- Over any semiring `R`, a strictly `F`-lowering endomorphism along an exhaustive monotone
`n`-step filtration `F` is nilpotent. -/
theorem IsStrictlyFiltrationLowering.isNilpotent {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsStrictlyFiltrationLowering F) :
    IsNilpotent f := ⟨n, hf.pow_eq_zero hF⟩

end Semiring


/-! ### Filtration-step endomorphisms and the filtration-unipotent subgroup -/

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An endomorphism `f ∈ End_R(M)` is *`F`-unipotent* along `F : Fin (n + 1) → Submodule R M` if
`f x - x ∈ F i.castSucc` for every `i : Fin n` and `x ∈ F i.succ`. -/
def IsFiltrationUnipotent (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M) : Prop :=
  ∀ i : Fin n, ∀ x ∈ F i.succ, f x - x ∈ F i.castSucc

/-- Definitional unfolding of `Module.End.IsFiltrationUnipotent`. -/
theorem isFiltrationUnipotent_def (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M) :
    f.IsFiltrationUnipotent F = ∀ i : Fin n, ∀ x ∈ F i.succ, f x - x ∈ F i.castSucc := rfl

/-- Equivalence characterizing `f.IsFiltrationUnipotent F` elementwise on each step. -/
@[grind =]
theorem isFiltrationUnipotent_iff {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} :
    f.IsFiltrationUnipotent F ↔ ∀ i : Fin n, ∀ x ∈ F i.succ, f x - x ∈ F i.castSucc := Iff.rfl

/-- The `i`-th successive subquotient endomorphism `f_{F_{i+1} / F_i} ∈ End_R(F i.succ ⧸ (F
i.castSucc).comap (F i.succ).subtype)` induced by an `F`-preserving endomorphism `f`. -/
def filtrationStepEnd (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (i : Fin n) :
    End R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) :=
  f.subquotientEnd (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)

/-- Definitional unfolding of `Module.End.filtrationStepEnd`. -/
theorem filtrationStepEnd_def (f : End R M) {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (i : Fin n) :
    f.filtrationStepEnd F hf i =
      f.subquotientEnd (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ) := rfl

/-- Evaluating `f.filtrationStepEnd F hf i` on the coset of `y : F i.succ` gives the coset of
`f.restrict (hf i.succ) y`. -/
@[simp, grind =]
theorem filtrationStepEnd_mk (f : End R M) {n : ℕ}
    (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (i : Fin n) (y : F i.succ) :
    f.filtrationStepEnd F hf i (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (f.restrict (hf i.succ) y) := rfl

/-- The `i`-th filtration-step endomorphism of `0` is `0`. -/
@[simp]
theorem filtrationStepEnd_zero {n : ℕ} (F : Fin (n + 1) → Submodule R M) (i : Fin n)
    (hf : (0 : End R M).PreservesFiltration F := fun j _ _ ↦ (F j).zero_mem) :
    filtrationStepEnd (0 : End R M) F hf i = 0 :=
  subquotientEnd_zero (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)

/-- The `i`-th filtration-step endomorphism of `1` is `1`. -/
@[simp]
theorem filtrationStepEnd_one {n : ℕ} (F : Fin (n + 1) → Submodule R M) (i : Fin n)
    (hf : (1 : End R M).PreservesFiltration F := fun _ _ hx ↦ hx) :
    filtrationStepEnd (1 : End R M) F hf i = 1 :=
  subquotientEnd_one (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)

/-- `filtrationStepEnd` commutes with addition of `F`-preserving endomorphisms. -/
theorem filtrationStepEnd_add {f g : End R M} {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (hg : g.PreservesFiltration F) (i : Fin n)
    (hfg : (f + g).PreservesFiltration F := fun j x hx ↦ (F j).add_mem (hf j x hx) (hg j x hx)) :
    filtrationStepEnd (f + g) F hfg i =
      f.filtrationStepEnd F hf i + g.filtrationStepEnd F hg i :=
  subquotientEnd_add (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)
    (hg i.castSucc) (hg i.succ) (hfg i.castSucc) (hfg i.succ)

/-- `filtrationStepEnd` commutes with multiplication of `F`-preserving endomorphisms. -/
theorem filtrationStepEnd_mul {f g : End R M} {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (hg : g.PreservesFiltration F) (i : Fin n)
    (hfg : (f * g).PreservesFiltration F := fun j x hx ↦ hf j (g x) (hg j x hx)) :
    filtrationStepEnd (f * g) F hfg i =
      f.filtrationStepEnd F hf i * g.filtrationStepEnd F hg i :=
  subquotientEnd_mul (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)
    (hg i.castSucc) (hg i.succ) (hfg i.castSucc) (hfg i.succ)

/-- `filtrationStepEnd` commutes with natural powers of an `F`-preserving endomorphism. -/
theorem filtrationStepEnd_pow {f : End R M} {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (k : ℕ) (i : Fin n)
    (hfk : (f ^ k).PreservesFiltration F := fun j ↦ (F j).le_comap_pow_of_le_comap (hf j) k) :
    filtrationStepEnd (f ^ k) F hfk i = f.filtrationStepEnd F hf i ^ k :=
  subquotientEnd_pow (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ) k
    (hfk i.castSucc) (hfk i.succ)

/-- `filtrationStepEnd` commutes with negation of an `F`-preserving endomorphism. -/
theorem filtrationStepEnd_neg {f : End R M} {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (i : Fin n)
    (hnf : (-f).PreservesFiltration F := fun j x hx ↦ (F j).neg_mem (hf j x hx)) :
    filtrationStepEnd (-f) F hnf i = -f.filtrationStepEnd F hf i :=
  subquotientEnd_neg (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)
    (hnf i.castSucc) (hnf i.succ)

/-- `filtrationStepEnd` commutes with subtraction of `F`-preserving endomorphisms. -/
theorem filtrationStepEnd_sub {f g : End R M} {n : ℕ} (F : Fin (n + 1) → Submodule R M)
    (hf : f.PreservesFiltration F) (hg : g.PreservesFiltration F) (i : Fin n)
    (hfg : (f - g).PreservesFiltration F := fun j x hx ↦ (F j).sub_mem (hf j x hx) (hg j x hx)) :
    filtrationStepEnd (f - g) F hfg i =
      f.filtrationStepEnd F hf i - g.filtrationStepEnd F hg i :=
  subquotientEnd_sub (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)
    (hg i.castSucc) (hg i.succ) (hfg i.castSucc) (hfg i.succ)

/-- An endomorphism `f` is `F`-unipotent if and only if `f - 1` is strictly `F`-lowering. -/
theorem isFiltrationUnipotent_iff_sub_one_isStrictlyFiltrationLowering {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M} :
    f.IsFiltrationUnipotent F ↔ (f - 1).IsStrictlyFiltrationLowering F := Iff.rfl

/-- An endomorphism `f` is `F`-unipotent if and only if `1 - f` is strictly `F`-lowering. -/
theorem isFiltrationUnipotent_iff_one_sub_isStrictlyFiltrationLowering {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M} :
    f.IsFiltrationUnipotent F ↔ (1 - f).IsStrictlyFiltrationLowering F := by
  refine ⟨fun hf i x hx ↦ ?_, fun hf i x hx ↦ ?_⟩
  · simpa only [LinearMap.sub_apply, _root_.one_apply_eq_self, neg_sub] using
      (F i.castSucc).neg_mem (hf i x hx)
  · simpa only [LinearMap.sub_apply, _root_.one_apply_eq_self, neg_sub] using
      (F i.castSucc).neg_mem (hf i x hx)

/-- Every `F`-unipotent endomorphism along an exhaustive monotone filtration `F` preserves `F`. -/
theorem IsFiltrationUnipotent.preservesFiltration {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    f.PreservesFiltration F := by
  refine Fin.cases ?_ ?_
  · intro x hx
    rw [hF.bot, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · intro i x hx
    simpa only [sub_add_cancel] using
      (F i.succ).add_mem (hF.monotone (Fin.castSucc_le_succ i) (hf i x hx)) hx

/-- Every `F`-unipotent endomorphism along an exhaustive monotone `n`-step filtration `F`
satisfies `(f - 1) ^ n = 0`. -/
theorem IsFiltrationUnipotent.sub_one_pow_eq_zero {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    (f - 1) ^ n = 0 :=
  (isFiltrationUnipotent_iff_sub_one_isStrictlyFiltrationLowering.mp hf).pow_eq_zero hF

/-- Every `F`-unipotent endomorphism along an exhaustive monotone `n`-step filtration `F`
satisfies `(1 - f) ^ n = 0`. -/
theorem IsFiltrationUnipotent.one_sub_pow_eq_zero {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    (1 - f) ^ n = 0 :=
  (isFiltrationUnipotent_iff_one_sub_isStrictlyFiltrationLowering.mp hf).pow_eq_zero hF

/-- Explicit unit in `(End R M)ˣ` constructed from an `F`-unipotent endomorphism `f`, with
explicit geometric-series inverse `∑ k ∈ Finset.range n, (1 - f) ^ k`. -/
def IsFiltrationUnipotent.toUnits {n : ℕ} {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    (End R M)ˣ where
  val := f
  inv := ∑ k ∈ Finset.range n, (1 - f) ^ k
  val_inv := by
    have hf_eq : f = 1 - (1 - f) := (sub_sub_cancel 1 f).symm
    have hmul := mul_neg_geom_sum (1 - f) n
    rw [← hf_eq, hf.one_sub_pow_eq_zero hF, sub_zero] at hmul
    exact hmul
  inv_val := by
    have hf_eq : f = 1 - (1 - f) := (sub_sub_cancel 1 f).symm
    have hmul := geom_sum_mul_neg (1 - f) n
    rw [← hf_eq, hf.one_sub_pow_eq_zero hF, sub_zero] at hmul
    exact hmul

/-- Coercion of `hf.toUnits hF` back to `End R M` is `f`. -/
@[simp, grind =]
theorem IsFiltrationUnipotent.val_toUnits {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    (hf.toUnits hF : End R M) = f := rfl

/-- Coercion of `(hf.toUnits hF)⁻¹` to `End R M` is `∑ k ∈ Finset.range n, (1 - f) ^ k`. -/
@[simp, grind =]
theorem IsFiltrationUnipotent.val_inv_toUnits {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    (↑(hf.toUnits hF)⁻¹ : End R M) = ∑ k ∈ Finset.range n, (1 - f) ^ k := rfl

/-- Every `F`-unipotent endomorphism along an exhaustive monotone `n`-step filtration `F` is a
unit in `End R M`. -/
theorem IsFiltrationUnipotent.isUnit {n : ℕ} {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    IsUnit f := (hf.toUnits hF).isUnit

/-- The identity endomorphism `1` is `F`-unipotent for every finite submodule family `F`. -/
theorem isFiltrationUnipotent_one {n : ℕ} (F : Fin (n + 1) → Submodule R M) :
    (1 : End R M).IsFiltrationUnipotent F :=
  fun i _ _ ↦ by simpa only [_root_.one_apply_eq_self, sub_self] using (F i.castSucc).zero_mem

/-- The product of two `F`-unipotent endomorphisms along an exhaustive monotone filtration `F` is
`F`-unipotent. -/
theorem IsFiltrationUnipotent.mul {n : ℕ} {F : Fin (n + 1) → Submodule R M} {f g : End R M}
    (hF : IsExhaustiveFiltration F)
    (hf : f.IsFiltrationUnipotent F) (hg : g.IsFiltrationUnipotent F) :
    (f * g).IsFiltrationUnipotent F := by
  intro i x hx
  have hgx : g x ∈ F i.succ := (hg.preservesFiltration hF) i.succ x hx
  simpa only [_root_.mul_apply_eq_comp, sub_add_sub_cancel] using
    (F i.castSucc).add_mem (hf i (g x) hgx) (hg i x hx)

/-- The inverse `(hf.toUnits hF)⁻¹` of an `F`-unipotent endomorphism along an exhaustive monotone
filtration `F` is `F`-unipotent. -/
theorem IsFiltrationUnipotent.inv_toUnits {n : ℕ} {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    (↑(hf.toUnits hF)⁻¹ : End R M).IsFiltrationUnipotent F := by
  intro i x hx
  rcases n with _ | m
  · exact Fin.elim0 i
  · have hv : (1 - f).IsStrictlyFiltrationLowering F :=
      isFiltrationUnipotent_iff_one_sub_isStrictlyFiltrationLowering.mp hf
    have hv_pres : (1 - f).PreservesFiltration F := hv.preservesFiltration hF
    have hpow : ∀ k : ℕ, (((1 - f) ^ (k + 1)) x) ∈ F i.castSucc := by
      intro k
      induction k with
      | zero =>
        rw [zero_add, pow_one]
        exact hv i x hx
      | succ k ih =>
        rw [pow_succ', _root_.mul_apply_eq_comp]
        exact hv_pres i.castSucc _ ih
    have hsum : (↑(hf.toUnits hF)⁻¹ : End R M) =
        1 + ∑ k ∈ Finset.range m, (1 - f) ^ (k + 1) := by
      rw [val_inv_toUnits, Finset.sum_range_succ', pow_zero, add_comm]
    rw [hsum, LinearMap.add_apply, _root_.one_apply_eq_self, add_sub_cancel_left,
      LinearMap.sum_apply]
    exact Submodule.sum_mem (F i.castSucc) fun k _ ↦ hpow k

/-- Bridge identifying membership in `LinearMap.GeneralLinearGroup.flagUnipotentSubgroup` with
`Module.End.IsFiltrationUnipotent` along an exhaustive monotone `n`-step filtration `F`. -/
theorem mem_flagUnipotentSubgroup_iff_isFiltrationUnipotent {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hF : IsExhaustiveFiltration F)
    {u : LinearMap.GeneralLinearGroup R M} :
    u ∈ LinearMap.GeneralLinearGroup.flagUnipotentSubgroup F hF.monotone hF.bot hF.top ↔
      IsFiltrationUnipotent (u : End R M) F := Iff.rfl

/-- Every `F`-unipotent endomorphism `f` lifts via `IsFiltrationUnipotent.toUnits` to an element of
`LinearMap.GeneralLinearGroup.flagUnipotentSubgroup`. -/
theorem IsFiltrationUnipotent.toUnits_mem_flagUnipotentSubgroup {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F) :
    hf.toUnits hF ∈
      LinearMap.GeneralLinearGroup.flagUnipotentSubgroup F hF.monotone hF.bot hF.top := hf

end Ring


/-! ### Graded polynomial annihilation over commutative rings -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, any filtration preserved by `f` is preserved by `aeval f p`. -/
theorem PreservesFiltration.aeval {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hf : f.PreservesFiltration F) (p : R[X]) :
    (aeval f p).PreservesFiltration F := fun j ↦ mapsTo_aeval (hf j) p

/-- Over a commutative ring `R`, `filtrationStepEnd` commutes with scalar multiplication. -/
theorem filtrationStepEnd_smul (c : R) {f : End R M} {n : ℕ}
    (F : Fin (n + 1) → Submodule R M) (hf : f.PreservesFiltration F) (i : Fin n)
    (hcf : (c • f).PreservesFiltration F := fun j x hx ↦ (F j).smul_mem c (hf j x hx)) :
    filtrationStepEnd (c • f) F hcf i = c • f.filtrationStepEnd F hf i :=
  subquotientEnd_smul c (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ)
    (hcf i.castSucc) (hcf i.succ)

/-- Over a commutative ring `R`, `filtrationStepEnd` commutes with `Polynomial.aeval`. -/
theorem filtrationStepEnd_aeval {f : End R M} {n : ℕ}
    (F : Fin (n + 1) → Submodule R M) (hf : f.PreservesFiltration F) (p : R[X]) (i : Fin n)
    (hpf : (aeval f p).PreservesFiltration F := hf.aeval p) :
    filtrationStepEnd (aeval f p) F hpf i = aeval (f.filtrationStepEnd F hf i) p :=
  subquotientEnd_aeval (F i.castSucc) (F i.succ) (hf i.castSucc) (hf i.succ) p
    (hpf i.castSucc) (hpf i.succ)

private lemma aeval_apply_mem_of_filtrationStepEnd_eq_zero {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hf : f.PreservesFiltration F)
    {i : Fin n} {p : R[X]} (hp : aeval (f.filtrationStepEnd F hf i) p = 0)
    {x : M} (hx : x ∈ F i.succ) :
    aeval f p x ∈ F i.castSucc := by
  have hsub : filtrationStepEnd (aeval f p) F (hf.aeval p) i = 0 := by
    rw [filtrationStepEnd_aeval F hf p i (hf.aeval p), hp]
  have happ := LinearMap.congr_fun hsub (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [filtrationStepEnd_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at happ
  exact happ

private lemma aeval_prod_range_apply_mem_filtration {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hf : f.PreservesFiltration F)
    (p : Fin n → R[X])
    (hp : ∀ i : Fin n, aeval (f.filtrationStepEnd F hf i) (p i) = 0) :
    ∀ k : ℕ, ∀ hk : k ≤ n, ∀ x ∈ F ⟨k, by omega⟩,
      aeval f (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), p j) x ∈ F 0
  | 0, _, x, hx => by
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < 0) = ∅ := by
      ext j
      simp
    have hzero : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
    rw [hfilt, Finset.prod_empty, map_one, _root_.one_apply_eq_self]
    rwa [hzero] at hx
  | k + 1, hk, x, hx => by
    let i : Fin n := ⟨k, hk⟩
    have hset : (Finset.univ.filter fun j : Fin n ↦ j.val < k + 1) =
        insert i (Finset.univ.filter fun j : Fin n ↦ j.val < k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
      omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
      simp [i]
    rw [hset, Finset.prod_insert hnotmem, mul_comm, map_mul, _root_.mul_apply_eq_comp]
    have hi_succ : i.succ = ⟨k + 1, by omega⟩ := by ext; rfl
    have hx_succ : x ∈ F i.succ := hi_succ ▸ hx
    have hstep : aeval f (p i) x ∈ F i.castSucc :=
      aeval_apply_mem_of_filtrationStepEnd_eq_zero hf (hp i) hx_succ
    have hi_cast : i.castSucc = ⟨k, by omega⟩ := by ext; rfl
    exact aeval_prod_range_apply_mem_filtration hf p hp k (by omega) _ (hi_cast ▸ hstep)

/-- Graded polynomial annihilator theorem over commutative rings: if `F` is an exhaustive
monotone `n`-step filtration of `M` preserved by `f ∈ End_R(M)` and each polynomial `p i ∈ R[X]`
annihilates the `i`-th step subquotient endomorphism `f.filtrationStepEnd F hf i`, then `∏ i :
Fin n, p i` annihilates `f`. -/
theorem aeval_prod_eq_zero_of_filtrationStepEnd {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hF : IsExhaustiveFiltration F)
    (hf : f.PreservesFiltration F) (p : Fin n → R[X])
    (hp : ∀ i : Fin n, aeval (f.filtrationStepEnd F hf i) (p i) = 0) :
    aeval f (∏ i : Fin n, p i) = 0 := by
  ext x
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j
    simp
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
  have hx : x ∈ F ⟨n, Nat.lt_succ_self n⟩ := by
    rw [hlast, hF.top]
    exact Submodule.mem_top
  have hmem := aeval_prod_range_apply_mem_filtration hf p hp n le_rfl x hx
  rwa [hfilt, hF.bot, Submodule.mem_bot] at hmem

/-- If `f x - μ i • x ∈ F i.castSucc` for every `i : Fin n` and `x ∈ F i.succ` along an
exhaustive monotone filtration `F`, then `f` preserves `F`. -/
theorem preservesFiltration_of_sub_smul_mem {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hF : IsExhaustiveFiltration F) (μ : Fin n → R)
    (hμ : ∀ i : Fin n, ∀ x ∈ F i.succ, f x - μ i • x ∈ F i.castSucc) :
    f.PreservesFiltration F := by
  refine Fin.cases ?_ ?_
  · intro x hx
    rw [hF.bot, Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]
  · intro i x hx
    simpa only [sub_add_cancel] using
      (F i.succ).add_mem (hF.monotone (Fin.castSucc_le_succ i) (hμ i x hx))
        ((F i.succ).smul_mem (μ i) hx)

/-- If scalars `μ : Fin n → R` satisfy `f x - μ i • x ∈ F i.castSucc` for all `i : Fin n` and `x
∈ F i.succ` along an exhaustive monotone `n`-step filtration `F`, then `∏ i : Fin n, (X - C (μ
i))` annihilates `f`. -/
theorem aeval_prod_X_sub_C_eq_zero_of_sub_smul_mem {f : End R M} {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hF : IsExhaustiveFiltration F) (μ : Fin n → R)
    (hμ : ∀ i : Fin n, ∀ x ∈ F i.succ, f x - μ i • x ∈ F i.castSucc) :
    aeval f (∏ i : Fin n, (X - C (μ i))) = 0 := by
  have hf : f.PreservesFiltration F := preservesFiltration_of_sub_smul_mem hF μ hμ
  refine aeval_prod_eq_zero_of_filtrationStepEnd hF hf (fun i ↦ X - C (μ i)) fun i ↦ ?_
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, _root_.one_apply_eq_self, filtrationStepEnd_mk,
    ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
  exact hμ i y.val y.property

end CommRing

/-! ### Pullback filtrations and flag factorization of spectral invariants over fields -/

section PullbackFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private lemma isExhaustiveFiltration_comap_init {n : ℕ}
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F) :
    IsExhaustiveFiltration
      (fun j : Fin (n + 1) ↦ (F j.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype) := by
  refine ⟨fun j₁ j₂ hj ↦ Submodule.comap_mono (hF.monotone (Fin.castSucc_le_castSucc_iff.mpr hj)),
    ?_, ?_⟩
  · ext y
    simp [hF.bot]
  · ext y
    simp

private lemma preservesFiltration_restrict_init {n : ℕ}
    {F : Fin (n + 2) → Submodule R M} {f : End R M} (hf : f.PreservesFiltration F) :
    PreservesFiltration (f.restrict (hf (Fin.castSucc (Fin.last n))))
      (fun j : Fin (n + 1) ↦ (F j.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype) :=
  fun j _ hy ↦ hf j.castSucc _ hy

private noncomputable def restrictInitSubmoduleEquiv {n : ℕ}
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F) (i : Fin n) :
    ((F i.succ.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype) ≃ₗ[R]
      F i.succ.castSucc :=
  have hle : F i.succ.castSucc ≤ F (Fin.castSucc (Fin.last n)) :=
    hF.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
  { toFun := fun z ↦ ⟨z.val.val, z.property⟩
    invFun := fun y ↦ ⟨⟨y.val, hle y.property⟩, y.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private noncomputable def restrictInitStepEquiv {n : ℕ}
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F) (i : Fin n) :
    let W := F (Fin.castSucc (Fin.last n))
    let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
    (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) ≃ₗ[R]
      (F i.succ.castSucc ⧸ (F i.castSucc.castSucc).comap (F i.succ.castSucc).subtype) :=
  let W := F (Fin.castSucc (Fin.last n))
  let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
  have hle : F i.succ.castSucc ≤ W :=
    hF.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
  Submodule.Quotient.equiv ((G i.castSucc).comap (G i.succ).subtype)
    ((F i.castSucc.castSucc).comap (F i.succ.castSucc).subtype)
    (restrictInitSubmoduleEquiv hF i) <| by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨⟨y.val, hle y.property⟩, y.property⟩, hy, rfl⟩

private lemma conjRingEquiv_restrictInitStepEquiv {n : ℕ}
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F)
    {f : End R M} (hf : f.PreservesFiltration F) (i : Fin n) :
    (restrictInitStepEquiv hF i).conjRingEquiv
        (filtrationStepEnd (f.restrict (hf (Fin.castSucc (Fin.last n))))
          (fun j : Fin (n + 1) ↦ (F j.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype)
          (preservesFiltration_restrict_init hf) i) =
      f.filtrationStepEnd F hf i.castSucc := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  have hle : F i.succ.castSucc ≤ F (Fin.castSucc (Fin.last n)) :=
    hF.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
  have hsymm : (restrictInitStepEquiv hF i).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨⟨y.val, hle y.property⟩, y.property⟩ := by
    apply (restrictInitStepEquiv hF i).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  change (restrictInitStepEquiv hF i)
    (filtrationStepEnd (f.restrict (hf (Fin.castSucc (Fin.last n)))) _
      (preservesFiltration_restrict_init hf) i
      ((restrictInitStepEquiv hF i).symm (Submodule.Quotient.mk y))) =
    f.filtrationStepEnd F hf i.castSucc (Submodule.Quotient.mk y)
  rw [hsymm, filtrationStepEnd_mk]
  rfl

private lemma conj_subquotientTopEquiv_last_filtrationStepEnd {n : ℕ}
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F)
    {f : End R M} (hf : f.PreservesFiltration F) :
    (subquotientTopEquiv (F (Fin.castSucc (Fin.last n)))
      ((Fin.succ_last n).symm ▸ hF.top)).conjRingEquiv (f.filtrationStepEnd F hf (Fin.last n)) =
      f.quotientEnd (F (Fin.castSucc (Fin.last n))) (hf (Fin.castSucc (Fin.last n))) :=
  conjRingEquiv_subquotientTopEquiv_subquotientEnd f (F (Fin.castSucc (Fin.last n)))
    ((Fin.succ_last n).symm ▸ hF.top) (hf (Fin.castSucc (Fin.last n))) (hf (Fin.last n).succ)

end PullbackFiltration

section SpectralField

variable {K : Type*} [Field K]

private lemma subsingleton_of_isExhaustiveFiltration_zero {V : Type*} [AddCommGroup V] [Module K V]
    {F : Fin 1 → Submodule K V} (hF : IsExhaustiveFiltration F) :
    Subsingleton V := by
  have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
  have htop_eq_bot : (⊤ : Submodule K V) = ⊥ := by rw [← hF.top, hlast, hF.bot]
  refine Subsingleton.intro fun x y ↦ ?_
  have hx : x = 0 := (Submodule.mem_bot K).mp (htop_eq_bot ▸ Submodule.mem_top)
  have hy : y = 0 := (Submodule.mem_bot K).mp (htop_eq_bot ▸ Submodule.mem_top)
  rw [hx, hy]

/-- Over a field `K`, for any finite-dimensional `K`-vector space `V` and exhaustive monotone
`n`-step filtration `F` preserved by `f ∈ End_K(V)`, the characteristic polynomial of `f` factors
as `∏ i : Fin n, (f.filtrationStepEnd F hf i).charpoly`. -/
theorem charpoly_eq_prod_filtrationStepEnd {n : ℕ} :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {F : Fin (n + 1) → Submodule K V} {f : End K V},
      IsExhaustiveFiltration F → ∀ (hf : f.PreservesFiltration F),
      f.charpoly = ∏ i : Fin n, (f.filtrationStepEnd F hf i).charpoly := by
  induction n with
  | zero =>
    intro V _ _ _ F f hF _
    have : Subsingleton V := subsingleton_of_isExhaustiveFiltration_zero hF
    let b : Module.Basis (Fin 0) K V := Module.Basis.empty V
    rw [Fintype.prod_empty, ← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_isEmpty]
  | succ n ih =>
    intro V _ _ _ F f hF hf
    have hstep := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ
      (F (Fin.castSucc (Fin.last n))) f (hf (Fin.castSucc (Fin.last n)))
    have hih := ih (isExhaustiveFiltration_comap_init hF) (preservesFiltration_restrict_init hf)
    have hlast : ((F (Fin.castSucc (Fin.last n))).mapQ (F (Fin.castSucc (Fin.last n))) f
        (hf (Fin.castSucc (Fin.last n)))).charpoly =
          (f.filtrationStepEnd F hf (Fin.last n)).charpoly := by
      have hconj : (subquotientTopEquiv _ ((Fin.succ_last n).symm ▸ hF.top)).conj
        (f.filtrationStepEnd F hf (Fin.last n)) =
          (F (Fin.castSucc (Fin.last n))).mapQ (F (Fin.castSucc (Fin.last n))) f
            (hf (Fin.castSucc (Fin.last n))) :=
        conj_subquotientTopEquiv_last_filtrationStepEnd hF hf
      rw [← hconj, LinearEquiv.charpoly_conj]
    rw [hstep, hih, hlast, Fin.prod_univ_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconj : (restrictInitStepEquiv hF i).conj _ = f.filtrationStepEnd F hf i.castSucc :=
      conjRingEquiv_restrictInitStepEquiv hF hf i
    rw [← hconj, LinearEquiv.charpoly_conj]

/-- Over a field `K`, for any finite-dimensional `K`-vector space `V` and exhaustive monotone
`n`-step filtration `F` preserved by `f ∈ End_K(V)`, the trace of `f` equals `∑ i : Fin n,
LinearMap.trace K _ (f.filtrationStepEnd F hf i)`. -/
theorem trace_eq_sum_filtrationStepEnd {n : ℕ} :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {F : Fin (n + 1) → Submodule K V} {f : End K V},
      IsExhaustiveFiltration F → ∀ (hf : f.PreservesFiltration F),
      LinearMap.trace K V f = ∑ i : Fin n, LinearMap.trace K _ (f.filtrationStepEnd F hf i) := by
  induction n with
  | zero =>
    intro V _ _ _ F f hF _
    have : Subsingleton V := subsingleton_of_isExhaustiveFiltration_zero hF
    let b : Module.Basis (Fin 0) K V := Module.Basis.empty V
    rw [Fintype.sum_empty, LinearMap.trace_eq_matrix_trace K b f]
    simp
  | succ n ih =>
    intro V _ _ _ F f hF hf
    let W := F (Fin.castSucc (Fin.last n))
    have hexact : Function.Exact W.subtype W.mkQ := fun x ↦ by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
    have hstep : LinearMap.trace K V f =
        LinearMap.trace K W (f.restrict (hf (Fin.castSucc (Fin.last n)))) +
          LinearMap.trace K (V ⧸ W) (W.mapQ W f (hf (Fin.castSucc (Fin.last n)))) :=
      LinearMap.trace_eq_add_of_exact (Submodule.injective_subtype W) (Submodule.mkQ_surjective W)
        hexact (LinearMap.ext fun _ ↦ rfl) (W.mapQ_mkQ W f).symm
    have hih := ih (isExhaustiveFiltration_comap_init hF) (preservesFiltration_restrict_init hf)
    have hlast : LinearMap.trace K (V ⧸ W) (W.mapQ W f (hf (Fin.castSucc (Fin.last n)))) =
        LinearMap.trace K _ (f.filtrationStepEnd F hf (Fin.last n)) := by
      have hconj : (subquotientTopEquiv _ ((Fin.succ_last n).symm ▸ hF.top)).conj
        (f.filtrationStepEnd F hf (Fin.last n)) =
          W.mapQ W f (hf (Fin.castSucc (Fin.last n))) :=
        conj_subquotientTopEquiv_last_filtrationStepEnd hF hf
      rw [← hconj, LinearMap.trace_conj']
    rw [hstep, hih, hlast, Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : (restrictInitStepEquiv hF i).conj _ = f.filtrationStepEnd F hf i.castSucc :=
      conjRingEquiv_restrictInitStepEquiv hF hf i
    rw [← hconj, LinearMap.trace_conj']

/-- Over a field `K`, for any finite-dimensional `K`-vector space `V` and exhaustive monotone
`n`-step filtration `F` preserved by `f ∈ End_K(V)`, the determinant of `f` factors as `∏ i : Fin
n, LinearMap.det (f.filtrationStepEnd F hf i)`. -/
theorem det_eq_prod_filtrationStepEnd {n : ℕ} :
    ∀ {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {F : Fin (n + 1) → Submodule K V} {f : End K V},
      IsExhaustiveFiltration F → ∀ (hf : f.PreservesFiltration F),
      LinearMap.det f = ∏ i : Fin n, LinearMap.det (f.filtrationStepEnd F hf i) := by
  induction n with
  | zero =>
    intro V _ _ _ F f hF _
    have : Subsingleton V := subsingleton_of_isExhaustiveFiltration_zero hF
    rw [Fintype.prod_empty, LinearMap.det_eq_one_of_subsingleton]
  | succ n ih =>
    intro V _ _ _ F f hF hf
    have hstep := f.det_eq_det_mul_det (F (Fin.castSucc (Fin.last n)))
      (hf (Fin.castSucc (Fin.last n)))
    have hih := ih (isExhaustiveFiltration_comap_init hF) (preservesFiltration_restrict_init hf)
    have hlast : LinearMap.det ((F (Fin.castSucc (Fin.last n))).mapQ
        (F (Fin.castSucc (Fin.last n))) f (hf (Fin.castSucc (Fin.last n)))) =
          LinearMap.det (f.filtrationStepEnd F hf (Fin.last n)) := by
      have hconj : (subquotientTopEquiv _ ((Fin.succ_last n).symm ▸ hF.top)).conj
        (f.filtrationStepEnd F hf (Fin.last n)) =
          (F (Fin.castSucc (Fin.last n))).mapQ (F (Fin.castSucc (Fin.last n))) f
            (hf (Fin.castSucc (Fin.last n))) :=
        conj_subquotientTopEquiv_last_filtrationStepEnd hF hf
      rw [← hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]
    rw [hstep, hih, hlast, Fin.prod_univ_castSucc]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconj : (restrictInitStepEquiv hF i).conj _ = f.filtrationStepEnd F hf i.castSucc :=
      conjRingEquiv_restrictInitStepEquiv hF hf i
    rw [← hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

end SpectralField

/-! ### Concrete 2-step filtration witnesses on `ℤ × ℤ` -/

section IntProdWitnesses

/-- The standard `2`-step coordinate filtration `F_0 = ⊥ ≤ F_1 = ℤ × {0} ≤ F_2 = ⊤` on `ℤ × ℤ`. -/
def intProdStdFiltration : Fin 3 → Submodule ℤ (ℤ × ℤ)
  | 0 => ⊥
  | 1 => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  | 2 => ⊤

/-- Definitional unfolding of `Module.End.intProdStdFiltration`. -/
theorem intProdStdFiltration_def (i : Fin 3) :
    intProdStdFiltration i =
      match i with
      | 0 => ⊥
      | 1 => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
      | 2 => ⊤ := rfl

/-- The `0`-th step of `intProdStdFiltration` is `⊥`. -/
@[simp, grind =]
theorem intProdStdFiltration_zero : intProdStdFiltration 0 = ⊥ := rfl

/-- The `1`-st step of `intProdStdFiltration` is `ℤ × {0}`. -/
@[simp, grind =]
theorem intProdStdFiltration_one :
    intProdStdFiltration 1 = LinearMap.range (LinearMap.inl ℤ ℤ ℤ) := rfl

/-- The `2`-nd step of `intProdStdFiltration` is `⊤`. -/
@[simp, grind =]
theorem intProdStdFiltration_two : intProdStdFiltration 2 = ⊤ := rfl

/-- `intProdStdFiltration` is an exhaustive monotone `2`-step filtration of `ℤ × ℤ`. -/
theorem isExhaustiveFiltration_intProdStdFiltration :
    IsExhaustiveFiltration intProdStdFiltration := by
  refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact le_rfl | exact bot_le | exact le_top | exact absurd hij (by decide)

/-- Negative witness on `ℤ × ℤ`: the constant `⊥` filtration fails `IsExhaustiveFiltration`. -/
theorem not_isExhaustiveFiltration_bot_intProd :
    ¬ IsExhaustiveFiltration (fun _ : Fin 2 ↦ (⊥ : Submodule ℤ (ℤ × ℤ))) := by
  intro hF
  have htop : (⊤ : Submodule ℤ (ℤ × ℤ)) = ⊥ := hF.top.symm
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) :=
    htop ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h10
  exact one_ne_zero (congrArg Prod.fst h10)

/-- The upper-triangular unipotent shear `(x, y) ↦ (x + y, y)` on `ℤ × ℤ`. -/
def intProdFlagShear : End ℤ (ℤ × ℤ) :=
  LinearMap.prod (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)

/-- Definitional unfolding of `Module.End.intProdFlagShear`. -/
theorem intProdFlagShear_def : intProdFlagShear =
      LinearMap.prod (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) := rfl

/-- Pointwise evaluation of `intProdFlagShear` sends `(x, y)` to `(x + y, y)`. -/
@[simp, grind =]
theorem intProdFlagShear_apply (p : ℤ × ℤ) :
    intProdFlagShear p = (p.1 + p.2, p.2) := rfl

/-- `intProdFlagShear` is `intProdStdFiltration`-unipotent on `ℤ × ℤ`. -/
theorem isFiltrationUnipotent_intProdFlagShear :
    intProdFlagShear.IsFiltrationUnipotent intProdStdFiltration := by
  intro i p hp
  fin_cases i
  · change intProdFlagShear p - p ∈ intProdStdFiltration 0
    rcases LinearMap.mem_range.mp hp with ⟨x, rfl⟩
    simp
  · change intProdFlagShear p - p ∈ intProdStdFiltration 1
    rw [intProdStdFiltration_one, LinearMap.mem_range]
    refine ⟨p.2, ?_⟩
    ext <;> simp

/-- `intProdFlagShear` preserves `intProdStdFiltration`. -/
theorem preservesFiltration_intProdFlagShear :
    intProdFlagShear.PreservesFiltration intProdStdFiltration :=
  isFiltrationUnipotent_intProdFlagShear.preservesFiltration
    isExhaustiveFiltration_intProdStdFiltration

/-- `intProdFlagShear - 1` is nonzero on `ℤ × ℤ`. -/
theorem intProdFlagShear_sub_one_ne_zero : intProdFlagShear - 1 ≠ 0 := by
  intro h
  have h01 := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
  simp at h01

/-- `(intProdFlagShear - 1) ^ 2 = 0` in `End ℤ (ℤ × ℤ)`. -/
theorem intProdFlagShear_sub_one_sq_eq_zero : (intProdFlagShear - 1) ^ 2 = 0 :=
  isFiltrationUnipotent_intProdFlagShear.sub_one_pow_eq_zero
    isExhaustiveFiltration_intProdStdFiltration

/-- Negative witness on `ℤ × ℤ`: the identity endomorphism preserves `intProdStdFiltration` yet is
not strictly `intProdStdFiltration`-lowering. -/
theorem not_isStrictlyFiltrationLowering_id_intProd :
    ¬ (1 : End ℤ (ℤ × ℤ)).IsStrictlyFiltrationLowering intProdStdFiltration := by
  intro h
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ intProdStdFiltration 1 := ⟨1, rfl⟩
  have hbot : (1 : End ℤ (ℤ × ℤ)) ((1 : ℤ), (0 : ℤ)) ∈ intProdStdFiltration 0 :=
    h 0 ((1 : ℤ), (0 : ℤ)) hmem
  rw [intProdStdFiltration_zero, Submodule.mem_bot, _root_.one_apply_eq_self] at hbot
  exact one_ne_zero (congrArg Prod.fst hbot)

/-- The coordinate-swap endomorphism `(x, y) ↦ (y, x)` on `ℤ × ℤ`. -/
def intProdSwapEndo : End ℤ (ℤ × ℤ) := LinearMap.prod (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)

/-- Definitional unfolding of `Module.End.intProdSwapEndo`. -/
theorem intProdSwapEndo_def :
    intProdSwapEndo = LinearMap.prod (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ) := rfl

/-- Pointwise evaluation of `intProdSwapEndo` sends `(x, y)` to `(y, x)`. -/
@[simp, grind =]
theorem intProdSwapEndo_apply (p : ℤ × ℤ) : intProdSwapEndo p = (p.2, p.1) := rfl

/-- `intProdSwapEndo` does not preserve `intProdStdFiltration`. -/
theorem not_preservesFiltration_intProdSwapEndo :
    ¬ intProdSwapEndo.PreservesFiltration intProdStdFiltration := by
  intro h
  have hmem : (1, 0) ∈ intProdStdFiltration 1 := ⟨1, rfl⟩
  have himg := h 1 (1, 0) hmem
  rcases LinearMap.mem_range.mp himg with ⟨x, hx⟩
  have hsnd := congrArg Prod.snd hx
  simp at hsnd

/-- `intProdSwapEndo` is not `intProdStdFiltration`-unipotent. -/
theorem not_isFiltrationUnipotent_intProdSwapEndo :
    ¬ intProdSwapEndo.IsFiltrationUnipotent intProdStdFiltration :=
  fun h ↦ not_preservesFiltration_intProdSwapEndo
    (h.preservesFiltration isExhaustiveFiltration_intProdStdFiltration)

end IntProdWitnesses

end Module.End
