module

public import PaperLib.Algebra.Homology.CocyclicComplex
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.RingTheory.CyclicCohomology.ConnesOperator
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Data.Fin.Basic

/-!
# Algebra Triples and Secondary Hochschild / Cyclic Cochains

Theory of algebra triples `(R, A, B, ε)`, matrix tensor products
`A^{⊗(n+1)} ⊗_R B^{⊗ n(n+1)/2}` (`SecondaryTensor`), secondary cochains (`SecondaryCochain`),
simplicial cofaces, cyclic rotation, extra degeneracy, `Homology.CocyclicCochainComplex`
instantiation, low-degree (`n = 0, 1, 2`) formulas, and the `B = R` reduction to ordinary
Hochschild and cyclic cochains.

## References

* Kylie Bennett, Elizabeth Heil, Jacob Laubacher, *Secondary Hochschild cohomology and
  derivations*, arXiv:2302.11620 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open TensorProduct
namespace RingTheory

/-! ### 1. Algebra Triples -/

/-- An algebra triple `(R, A, B, ε)` consisting of an `R`-algebra homomorphism `ε : B →ₐ[R] A`
from a commutative `R`-algebra `B` into a semiring `A` whose image is central in `A`. -/
structure AlgebraTriple (R A B : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] where
  /-- The underlying `R`-algebra homomorphism `B →ₐ[R] A`. -/
  toAlgHom : B →ₐ[R] A
  /-- Centrality of the image: `toAlgHom b` commutes with every `a : A`. -/
  mul_comm' : ∀ b : B, ∀ a : A, toAlgHom b * a = a * toAlgHom b

namespace AlgebraTriple
section Basic
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
instance instFunLike : FunLike (AlgebraTriple R A B) B A where
  coe ε := ε.toAlgHom
  coe_injective ε₁ ε₂ h := by cases ε₁; cases ε₂; congr 1; exact AlgHom.coe_fn_injective h

instance instAlgHomClass : AlgHomClass (AlgebraTriple R A B) R B A where
  map_mul ε x y := ε.toAlgHom.map_mul x y
  map_one ε := ε.toAlgHom.map_one
  map_add ε x y := ε.toAlgHom.map_add x y
  map_zero ε := ε.toAlgHom.map_zero
  commutes ε r := ε.toAlgHom.commutes r

/-- Two algebra triples are equal if they agree pointwise as functions `B → A`. -/
@[ext] theorem ext {ε₁ ε₂ : AlgebraTriple R A B} (h : ∀ b, ε₁ b = ε₂ b) : ε₁ = ε₂ :=
  DFunLike.ext ε₁ ε₂ h
section WithTriple
variable (ε : AlgebraTriple R A B)
@[simp] theorem toAlgHom_apply (b : B) : ε.toAlgHom b = ε b := rfl

theorem coe_mul (x y : B) : ε (x * y) = ε x * ε y := map_mul ε x y

theorem coe_one : ε 1 = 1 := map_one ε

theorem coe_zero : ε 0 = 0 := map_zero ε

theorem coe_add (x y : B) : ε (x + y) = ε x + ε y := map_add ε x y

theorem coe_smul (r : R) (b : B) : ε (r • b) = r • ε b := map_smul ε r b

theorem coe_algebraMap (r : R) :
    ε (algebraMap R B r) = algebraMap R A r := AlgHomClass.commutes ε r

/-- Elements in the image of `ε` commute on the left with every element of `A`. -/
theorem mul_comm (b : B) (a : A) : ε b * a = a * ε b := ε.mul_comm' b a

/-- Elements in the image of `ε` commute on the right with every element of `A`. -/
theorem comm_mul (a : A) (b : B) : a * ε b = ε b * a := (ε.mul_comm' b a).symm

/-- Every element in the image of `ε` belongs to the center of `A`. -/
theorem mem_center (b : B) : ε b ∈ Subsemiring.center A :=
  Subsemiring.mem_center_iff.mpr fun a ↦ ε.comm_mul a b
end WithTriple
end Basic
section OfComm
variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
/-- Construct an algebra triple from any `R`-algebra homomorphism into a commutative semiring. -/
def ofComm (ε : B →ₐ[R] A) : AlgebraTriple R A B := ⟨ε, fun b a ↦ _root_.mul_comm (ε b) a⟩

@[simp] theorem ofComm_apply (ε : B →ₐ[R] A) (b : B) : ofComm ε b = ε b := by rfl
end OfComm
/-- The canonical algebra triple `(R, A, R, Algebra.ofId R A)` associated to the base ring `R`. -/
def ofBase (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : AlgebraTriple R A R :=
  ⟨Algebra.ofId R A, Algebra.commutes⟩

@[simp] theorem ofBase_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (r : R) :
    ofBase R A r = algebraMap R A r := by rfl
end AlgebraTriple

/-! ### 2. Upper-Triangular Indices and Matrix Tensor Carriers -/

/-- Strictly upper-triangular pairs `(i, j)` in `Fin (n + 1) × Fin (n + 1)` with `i < j`. -/
@[expose, reducible]
def UpperTriIdx (n : ℕ) : Type := { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 }

instance instDecidableEqUpperTriIdx (n : ℕ) : DecidableEq (UpperTriIdx n) :=
  inferInstanceAs (DecidableEq { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 })

instance instFintypeUpperTriIdx (n : ℕ) : Fintype (UpperTriIdx n) :=
  inferInstanceAs (Fintype { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 })

/-- Extensionality for strictly upper-triangular index pairs. -/
@[ext] theorem UpperTriIdx.ext {n : ℕ} {p q : UpperTriIdx n}
    (h1 : p.val.1 = q.val.1) (h2 : p.val.2 = q.val.2) : p = q := Subtype.ext (Prod.ext h1 h2)

/-- There are no strictly upper-triangular pairs in degree `0`. -/
theorem isEmpty_upperTriIdx_zero : IsEmpty (UpperTriIdx 0) :=
  ⟨fun p ↦ by have h : (p.val.1 : ℕ) < p.val.2 := p.property; have := p.val.2.isLt; omega⟩

instance instIsEmptyUpperTriIdxZero : IsEmpty (UpperTriIdx 0) := isEmpty_upperTriIdx_zero

/-- The unique strictly upper-triangular pair in degree `1` is `(0, 1)`. -/
@[implicit_reducible]
def upperTriIdxOneUnique : Unique (UpperTriIdx 1) :=
  ⟨⟨⟨(0, 1), by decide⟩⟩, fun ⟨⟨i, j⟩, h⟩ ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)⟩

instance instUniqueUpperTriIdxOne : Unique (UpperTriIdx 1) := upperTriIdxOneUnique

/-- The number of strictly upper-triangular index pairs in degree `n` is `n * (n + 1) / 2`. -/
theorem card_upperTriIdx (n : ℕ) : Fintype.card (UpperTriIdx n) = n * (n + 1) / 2 := by
  let e (m : ℕ) : UpperTriIdx m ≃ Σ j : Fin (m + 1), Fin j :=
    ⟨fun p ↦ ⟨p.val.2, ⟨p.val.1, p.property⟩⟩, fun q ↦ ⟨(⟨q.2, q.2.isLt.trans q.1.isLt⟩, q.1),
        q.2.isLt⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (e n), Fintype.card_sigma]; simp_rw [Fintype.card_fin]
  induction n with | zero => simp | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; congr 1; ring

private def upperTriLexFinset (n : ℕ) : Finset (Lex (Fin (n + 1) × Fin (n + 1))) :=
  Finset.univ.filter fun p ↦ (ofLex p).1 < (ofLex p).2

private def upperTriEquivFinset (n : ℕ) : UpperTriIdx n ≃ upperTriLexFinset n :=
  ⟨fun p ↦ ⟨toLex p.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, p.property⟩⟩,
   fun p ↦ ⟨ofLex p.val, (Finset.mem_filter.1 p.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_upperTriLexFinset (n : ℕ) : (upperTriLexFinset n).card = n * (n + 1) / 2 :=
  (Fintype.card_coe _).symm.trans <|
    (Fintype.card_congr (upperTriEquivFinset n)).symm.trans (card_upperTriIdx n)

/-- Canonical lexicographically order-preserving equivalence `UpperTriIdx n ≃ Fin (n*(n+1)/2)`. -/
def upperTriEquiv (n : ℕ) : UpperTriIdx n ≃ Fin (n * (n + 1) / 2) := (upperTriEquivFinset n).trans
  (Finset.orderIsoOfFin (upperTriLexFinset n) (card_upperTriLexFinset n)).toEquiv.symm

/-- `upperTriEquiv n` preserves the strict lexicographic order on index pairs. -/
theorem upperTriEquiv_lt_iff {n : ℕ} (p q : UpperTriIdx n) :
    upperTriEquiv n p < upperTriEquiv n q ↔ toLex p.val < toLex q.val :=
  (Finset.orderIsoOfFin (upperTriLexFinset n) (card_upperTriLexFinset n)).symm.lt_iff_lt

/-- The degree-`n` matrix tensor space `A^{⊗(n+1)} ⊗_R B^{⊗ n(n+1)/2}` of an algebra triple. -/
abbrev SecondaryTensor (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (n : ℕ) : Type _ :=
  (⨂[R] (_ : Fin (n + 1)), A) ⊗[R] (⨂[R] (_ : UpperTriIdx n), B)

/-- The degree-`n` `M`-valued secondary cochain module `SecondaryTensor R A B n →ₗ[R] M`. -/
abbrev SecondaryCochain (R A B M : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommGroup M] [Module R M] (n : ℕ) : Type _ :=
  SecondaryTensor R A B n →ₗ[R] M

/-- Canonical `R`-linear equivalence identifying `SecondaryTensor R A B n` with the linearly
indexed matrix tensor product `(⨂[R] (_ : Fin (n + 1)), A) ⊗[R] (⨂[R] (_ : Fin _), B)`. -/
def secondaryTensorEquivFin (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (n : ℕ) : SecondaryTensor R A B n ≃ₗ[R]
      (⨂[R] (_ : Fin (n + 1)), A) ⊗[R] (⨂[R] (_ : Fin (n * (n + 1) / 2)), B) :=
  TensorProduct.congr (LinearEquiv.refl R _) (PiTensorProduct.reindex R _ (upperTriEquiv n))

@[simp] theorem secondaryTensorEquivFin_tmul {R A B : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] (n : ℕ) (a : Fin (n + 1) → A)
    (b : UpperTriIdx n → B) : secondaryTensorEquivFin R A B n ((⨂ₜ[R] i, a i) ⊗ₜ[R]
      (⨂ₜ[R] p, b p)) = (⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] k, b ((upperTriEquiv n).symm k)) := by
  simp [secondaryTensorEquivFin]
section TensorExt
variable {R A B N : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] [AddCommMonoid N] [Module R N] {n : ℕ}
/-- Two `R`-linear maps out of `SecondaryTensor R A B n` are equal if they agree on pure
tensors `(⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)`. -/
theorem secondaryTensor_ext {f g : SecondaryTensor R A B n →ₗ[R] N}
    (h : ∀ (a : Fin (n + 1) → A) (b : UpperTriIdx n → B), f ((⨂ₜ[R] i, a i) ⊗ₜ[R]
      (⨂ₜ[R] p, b p)) = g ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p))) : f = g :=
  (TensorProduct.lift.equiv (RingHom.id R) _ _ N).symm.injective <| PiTensorProduct.ext <|
    MultilinearMap.ext fun a ↦ PiTensorProduct.ext <| MultilinearMap.ext fun b ↦ h a b

/-- Equivalence between equality of `R`-linear maps out of `SecondaryTensor R A B n` and
pointwise agreement on pure tensors. -/
theorem secondaryTensor_ext_iff (f g : SecondaryTensor R A B n →ₗ[R] N) :
    f = g ↔ ∀ (a : Fin (n + 1) → A) (b : UpperTriIdx n → B),
      f ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) = g ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) :=
  ⟨fun h _ _ ↦ h ▸ rfl, secondaryTensor_ext⟩
end TensorExt

/-! ### 3. Simplicial Faces, Cyclic Rotation, and Extra Degeneracy -/

section Indices
variable {n : ℕ}
/-- Collapse adjacent indices `i` and `i + 1` in `Fin (n + 2)` down to `Fin (n + 1)`. -/
def collapseIdx (i : Fin (n + 1)) (x : Fin (n + 2)) : Fin (n + 1) := i.predAbove x

theorem collapseIdx_eq_predAbove (i : Fin (n + 1)) (x : Fin (n + 2)) :
    collapseIdx i x = i.predAbove x := by rfl

theorem collapseIdx_val (i : Fin (n + 1)) (x : Fin (n + 2)) :
    (collapseIdx i x : ℕ) = if (x : ℕ) ≤ i then (x : ℕ) else (x : ℕ) - 1 := by
  rw [collapseIdx_eq_predAbove, Fin.val_predAbove]; split_ifs <;> omega

@[simp] theorem collapseIdx_castSucc_self (i : Fin (n + 1)) : collapseIdx i i.castSucc = i := by
  ext; simp [collapseIdx_val]

@[simp] theorem collapseIdx_succ_self (i : Fin (n + 1)) : collapseIdx i i.succ = i := by
  ext; simp [collapseIdx_val]

@[simp] theorem collapseIdx_zero_succ (x : Fin (n + 1)) : collapseIdx 0 x.succ = x := by
  ext; simp [collapseIdx_val]

@[simp] theorem collapseIdx_succ_zero (i : Fin (n + 1)) : collapseIdx i.succ 0 = 0 := by
  ext; simp [collapseIdx_val]

theorem collapseIdx_succ_succ (i : Fin (n + 1)) (x : Fin (n + 2)) :
    collapseIdx i.succ x.succ = (collapseIdx i x).succ := by
  ext; simp only [collapseIdx_val, Fin.val_succ]; split_ifs <;> omega

theorem collapseIdx_monotone (i : Fin (n + 1)) : Monotone (collapseIdx i) := fun x y h ↦ by
  rw [Fin.le_def, collapseIdx_val, collapseIdx_val]; have : (x : ℕ) ≤ y := h; split_ifs <;> omega

theorem collapseIdx_lt_of_ne {i : Fin (n + 1)} {x y : Fin (n + 2)}
    (hxy : x < y) (hne : (x, y) ≠ (i.castSucc, i.succ)) :
    collapseIdx i x < collapseIdx i y := by
  rw [Fin.lt_def, collapseIdx_val, collapseIdx_val]; have : (x : ℕ) < y := hxy
  have : ¬ ((x : ℕ) = i ∧ (y : ℕ) = i + 1) := fun ⟨hx, hy⟩ ↦
    hne (Prod.ext (Fin.ext (by simp [hx])) (Fin.ext (by simp [hy])))
  split_ifs <;> omega

theorem collapseIdx_comp_collapseIdx {i j : Fin (n + 1)} (hij : i ≤ j) (x : Fin (n + 3)) :
    collapseIdx j (collapseIdx i.castSucc x) = collapseIdx i (collapseIdx j.succ x) := by
  ext; simp only [collapseIdx_val, Fin.val_castSucc, Fin.val_succ]
  have : (i : ℕ) ≤ j := hij; split_ifs <;> omega

/-- The fiber of `UpperTriIdx (n + 1)` pairs collapsing onto `p : UpperTriIdx n` under
`collapseIdx i`. -/
def upperTriFiber (i : Fin (n + 1)) (p : UpperTriIdx n) : Finset (UpperTriIdx (n + 1)) :=
  Finset.univ.filter fun q ↦ collapseIdx i q.val.1 = p.val.1 ∧ collapseIdx i q.val.2 = p.val.2

@[simp] theorem mem_upperTriFiber_iff {i : Fin (n + 1)} {p : UpperTriIdx n}
    {q : UpperTriIdx (n + 1)} :
    q ∈ upperTriFiber i p ↔ collapseIdx i q.val.1 = p.val.1 ∧ collapseIdx i q.val.2 = p.val.2 := by
  simp [upperTriFiber]

private abbrev diagIdx (i : Fin (n + 1)) : UpperTriIdx (n + 1) :=
  ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩
end Indices

section InnerFace
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
private lemma contractNth_update_eq {n : ℕ} (i : Fin (n + 1)) (z : A) (a : Fin (n + 2) → A)
    (m : Fin (n + 2)) (x : A) : Fin.contractNth i.castSucc (fun u v ↦ u * z * v)
      (Function.update a m x) = Function.update (Fin.contractNth i.castSucc
        (fun u v ↦ u * z * v) a) (collapseIdx i m) (if m = i.castSucc then x * z * a i.succ
          else if m = i.succ then a i.castSucc * z * x else x) := by
  funext k; simp only [Fin.contractNth, Function.update_apply, collapseIdx_val, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | rfl | simp [show k = i from Fin.ext (by omega)]

private lemma innerContractA_update {n : ℕ} (i : Fin (n + 1)) (z : A) (a : Fin (n + 2) → A) :
    Fin.contractNth i.castSucc (fun x y ↦ x * z * y) a = Function.update
      (Fin.contractNth i.castSucc (fun x y ↦ x * 0 * y) a) i (a i.castSucc * z * a i.succ) := by
  funext k; simp only [Fin.contractNth, Function.update_apply, Fin.ext_iff,
    Fin.val_castSucc]; split_ifs <;> first | omega | rfl | (congr <;> ext <;> omega)

private def innerContractMultilinear {n : ℕ} (i : Fin (n + 1)) (z : A) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ A) (⨂[R] (_ : Fin (n + 1)), A) where
  toFun a := ⨂ₜ[R] k, Fin.contractNth i.castSucc (fun x y ↦ x * z * y) a k
  map_update_add' a m x y := by
    obtain rfl := Subsingleton.elim ‹_› (instDecidableEqFin (n + 2))
    simp_rw [contractNth_update_eq]; split_ifs <;>
      simp only [add_mul, mul_add, (PiTensorProduct.tprod R).map_update_add]
  map_update_smul' a m c x := by
    obtain rfl := Subsingleton.elim ‹_› (instDecidableEqFin (n + 2))
    simp_rw [contractNth_update_eq]; split_ifs <;>
      simp only [smul_mul_assoc, mul_smul_comm, (PiTensorProduct.tprod R).map_update_smul]

private def collapsePair {n : ℕ} (i : Fin (n + 1)) (q : UpperTriIdx (n + 1))
    (hq : q ≠ diagIdx i) : UpperTriIdx n :=
  ⟨(collapseIdx i q.val.1, collapseIdx i q.val.2), collapseIdx_lt_of_ne q.property
    fun h ↦ hq (UpperTriIdx.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩

private lemma prod_fiber_update_diag {n : ℕ} (i : Fin (n + 1)) (b : UpperTriIdx (n + 1) → B)
    (z : B) (p : UpperTriIdx n) : ∏ q ∈ upperTriFiber i p, Function.update b (diagIdx i) z q =
      ∏ q ∈ upperTriFiber i p, b q := Finset.prod_congr rfl fun _ hq ↦
  Function.update_of_ne (fun h ↦ p.property.ne <| by
    subst h; have hq' := mem_upperTriFiber_iff.1 hq
    simp only [collapseIdx_castSucc_self, collapseIdx_succ_self] at hq'
    exact hq'.1.symm.trans hq'.2) _ _

private lemma prod_fiber_update_of_ne {n : ℕ} (i : Fin (n + 1)) (b : UpperTriIdx (n + 1) → B)
    (q₀ : UpperTriIdx (n + 1)) (hne : q₀ ≠ diagIdx i) (x : B) :
    (fun p : UpperTriIdx n ↦ ∏ q ∈ upperTriFiber i p, Function.update b q₀ x q) =
      Function.update (fun p ↦ ∏ q ∈ upperTriFiber i p, b q) (collapsePair i q₀ hne)
        (x * ∏ q ∈ (upperTriFiber i (collapsePair i q₀ hne)).erase q₀, b q) := by
  funext p; by_cases hp : p = collapsePair i q₀ hne
  · subst hp; rw [Function.update_self, ← Finset.mul_prod_erase _ _
      (mem_upperTriFiber_iff.2 ⟨rfl, rfl⟩), Function.update_self]
    exact congrArg (x * ·) (Finset.prod_congr rfl fun _ h ↦
      Function.update_of_ne (Finset.ne_of_mem_erase h) _ _)
  · rw [Function.update_of_ne hp]; exact Finset.prod_congr rfl fun q hq ↦
      Function.update_of_ne (fun h ↦ hp <| UpperTriIdx.ext
        (mem_upperTriFiber_iff.1 (h ▸ hq)).1.symm (mem_upperTriFiber_iff.1 (h ▸ hq)).2.symm) _ _

private def innerFaceBilinear (ε : AlgebraTriple R A B) (n : ℕ) (i : Fin (n + 1)) :
    (⨂[R] (_ : UpperTriIdx (n + 1)), B) →ₗ[R]
      (⨂[R] (_ : Fin (n + 2)), A) →ₗ[R] SecondaryTensor R A B n :=
  PiTensorProduct.lift
    { toFun b := ((TensorProduct.mk R _ _).flip (⨂ₜ[R] p, ∏ q ∈ upperTriFiber i p, b q)).comp
        (PiTensorProduct.lift (innerContractMultilinear i (ε (b (diagIdx i)))))
      map_update_add' b q₀ x y := by
        obtain rfl := Subsingleton.elim ‹_› (instDecidableEqUpperTriIdx (n + 1))
        refine PiTensorProduct.ext (MultilinearMap.ext fun a ↦ ?_)
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply, PiTensorProduct.lift.tprod,
          LinearMap.add_apply]
        by_cases hq : q₀ = diagIdx i
        · subst hq; simp_rw [Function.update_self, prod_fiber_update_diag, ← add_tmul]; congr 1
          simp only [innerContractMultilinear, MultilinearMap.coe_mk, ε.coe_add]
          rw [innerContractA_update i (ε x + ε y), innerContractA_update i (ε x),
            innerContractA_update i (ε y), mul_add, add_mul]
          exact (PiTensorProduct.tprod R).map_update_add _ _ _ _
        · simp_rw [Function.update_of_ne (Ne.symm hq), prod_fiber_update_of_ne i b q₀ hq,
            ← tmul_add, add_mul]
          exact congrArg (_ ⊗ₜ[R] ·) ((PiTensorProduct.tprod R).map_update_add _ _ _ _)
      map_update_smul' b q₀ c x := by
        obtain rfl := Subsingleton.elim ‹_› (instDecidableEqUpperTriIdx (n + 1))
        refine PiTensorProduct.ext (MultilinearMap.ext fun a ↦ ?_)
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply, PiTensorProduct.lift.tprod,
          LinearMap.smul_apply]
        by_cases hq : q₀ = diagIdx i
        · subst hq; simp_rw [Function.update_self, prod_fiber_update_diag, smul_tmul']; congr 1
          simp only [innerContractMultilinear, MultilinearMap.coe_mk, ε.coe_smul]
          rw [innerContractA_update i (c • ε x), innerContractA_update i (ε x), mul_smul_comm,
            smul_mul_assoc]; exact (PiTensorProduct.tprod R).map_update_smul _ _ _ _
        · simp_rw [Function.update_of_ne (Ne.symm hq), prod_fiber_update_of_ne i b q₀ hq,
            ← tmul_smul, smul_mul_assoc]
          exact congrArg (_ ⊗ₜ[R] ·) ((PiTensorProduct.tprod R).map_update_smul _ _ _ _) }

/-- The `i`-th inner face operator `dᵢ : SecondaryTensor (n + 1) → SecondaryTensor n` for
`i : Fin (n + 1)`. -/
def secondaryInnerFace (ε : AlgebraTriple R A B) (n : ℕ) (i : Fin (n + 1)) :
    SecondaryTensor R A B (n + 1) →ₗ[R] SecondaryTensor R A B n :=
  TensorProduct.lift (innerFaceBilinear ε n i).flip

@[simp] theorem secondaryInnerFace_tmul (ε : AlgebraTriple R A B) (n : ℕ) (i : Fin (n + 1))
    (a : Fin (n + 2) → A) (b : UpperTriIdx (n + 1) → B) : secondaryInnerFace ε n i
      ((⨂ₜ[R] j, a j) ⊗ₜ[R] (⨂ₜ[R] q, b q)) = (⨂ₜ[R] k, Fin.contractNth i.castSucc
        (fun x y ↦ x * ε (b ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩) * y) a k) ⊗ₜ[R]
        (⨂ₜ[R] p, ∏ q ∈ upperTriFiber i p, b q) := by
  simp [secondaryInnerFace, innerFaceBilinear, innerContractMultilinear]
end InnerFace

section UpperTriPerm
variable {n : ℕ}
/-- Order-normalized strictly upper-triangular pair from two distinct indices in `Fin (n + 1)`. -/
@[expose] def UpperTriIdx.sortedPair {x y : Fin (n + 1)} (h : x ≠ y) : UpperTriIdx n :=
  ⟨(min x y, max x y), min_lt_max.2 h⟩

theorem UpperTriIdx.sortedPair_symm {x y : Fin (n + 1)} (h : x ≠ y) :
    UpperTriIdx.sortedPair h.symm = UpperTriIdx.sortedPair h :=
  UpperTriIdx.ext (min_comm _ _) (max_comm _ _)

theorem UpperTriIdx.sortedPair_of_lt {x y : Fin (n + 1)} (h : x < y) :
    UpperTriIdx.sortedPair h.ne = ⟨(x, y), h⟩ :=
  UpperTriIdx.ext (min_eq_left h.le) (max_eq_right h.le)

private def upperTriPermFun (σ : Equiv.Perm (Fin (n + 1))) (p : UpperTriIdx n) : UpperTriIdx n :=
  UpperTriIdx.sortedPair (σ.injective.ne p.property.ne)

private lemma upperTriPermFun_one (p : UpperTriIdx n) : upperTriPermFun 1 p = p :=
  UpperTriIdx.ext (min_eq_left p.property.le) (max_eq_right p.property.le)

private lemma upperTriPermFun_mul (σ τ : Equiv.Perm (Fin (n + 1))) (p : UpperTriIdx n) :
    upperTriPermFun (σ * τ) p = upperTriPermFun σ (upperTriPermFun τ p) := by
  rcases lt_or_gt_of_ne (τ.injective.ne p.property.ne) with h | h <;> apply UpperTriIdx.ext <;>
    simp [upperTriPermFun, UpperTriIdx.sortedPair, h.le, min_comm, max_comm]

/-- Action of a permutation of `Fin (n + 1)` on `UpperTriIdx n` by sorting unordered pairs. -/
def UpperTriIdx.permEquiv (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (UpperTriIdx n) where
  toFun := upperTriPermFun σ; invFun := upperTriPermFun σ⁻¹
  left_inv p := by rw [← upperTriPermFun_mul, inv_mul_cancel, upperTriPermFun_one]
  right_inv p := by rw [← upperTriPermFun_mul, mul_inv_cancel, upperTriPermFun_one]

theorem UpperTriIdx.permEquiv_apply (σ : Equiv.Perm (Fin (n + 1))) (p : UpperTriIdx n) :
    UpperTriIdx.permEquiv σ p = UpperTriIdx.sortedPair (σ.injective.ne p.property.ne) := by rfl

@[simp] theorem UpperTriIdx.permEquiv_one :
    UpperTriIdx.permEquiv (1 : Equiv.Perm (Fin (n + 1))) = 1 := Equiv.ext upperTriPermFun_one

@[simp] theorem UpperTriIdx.permEquiv_mul (σ τ : Equiv.Perm (Fin (n + 1))) :
    UpperTriIdx.permEquiv (σ * τ) = UpperTriIdx.permEquiv σ * UpperTriIdx.permEquiv τ :=
  Equiv.ext (upperTriPermFun_mul σ τ)

@[simp] theorem UpperTriIdx.permEquiv_symm (σ : Equiv.Perm (Fin (n + 1))) :
    (UpperTriIdx.permEquiv σ).symm = UpperTriIdx.permEquiv σ⁻¹ := Equiv.ext fun _ ↦ rfl

@[simp] theorem UpperTriIdx.permEquiv_pow (σ : Equiv.Perm (Fin (n + 1))) (k : ℕ) :
    UpperTriIdx.permEquiv (σ ^ k) = UpperTriIdx.permEquiv σ ^ k := by
  induction k with | zero => simp | succ k ih => simp [pow_succ, ih]
end UpperTriPerm
/-- Cyclic rotation `t` on `SecondaryTensor R A B n`, shifting `Fin (n + 1)` by `(finRotate _)⁻¹`
and sorting pairs in `UpperTriIdx n`. -/
def secondaryRotate (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (n : ℕ) :
    SecondaryTensor R A B n →ₗ[R] SecondaryTensor R A B n :=
  (TensorProduct.congr (PiTensorProduct.reindex R (fun _ ↦ A) (finRotate (n + 1)))
    (PiTensorProduct.reindex R (fun _ ↦ B)
      (UpperTriIdx.permEquiv (finRotate (n + 1))))).toLinearMap

@[simp] theorem secondaryRotate_tmul {R A B : Type*} [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] (n : ℕ) (a : Fin (n + 1) → A)
    (b : UpperTriIdx n → B) : secondaryRotate R A B n ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) =
      (⨂ₜ[R] i, a ((finRotate (n + 1)).symm i)) ⊗ₜ[R]
        (⨂ₜ[R] p, b (UpperTriIdx.permEquiv (finRotate (n + 1)).symm p)) := by
  simp only [secondaryRotate, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
    PiTensorProduct.reindex_tprod, UpperTriIdx.permEquiv_symm]; rfl

theorem secondaryRotate_pow_tmul {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (n k : ℕ) (a : Fin (n + 1) → A) (b : UpperTriIdx n → B) :
    (secondaryRotate R A B n ^ k) ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) =
      (⨂ₜ[R] i, a (((finRotate (n + 1)).symm ^ k) i)) ⊗ₜ[R]
        (⨂ₜ[R] p, b (UpperTriIdx.permEquiv ((finRotate (n + 1)).symm ^ k) p)) := by
  induction k generalizing a b with | zero => simp | succ k ih =>
    rw [pow_succ, _root_.mul_apply_eq_comp, secondaryRotate_tmul, ih]
    simp [pow_succ', Equiv.Perm.mul_apply]

theorem secondaryRotate_pow (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (n : ℕ) : secondaryRotate R A B n ^ (n + 1) = 1 := by
  have hrot : (finRotate (n + 1)).symm ^ (n + 1) = 1 := by
    rw [← Equiv.Perm.inv_def, inv_pow, inv_eq_one]; ext c
    rw [Fin.coe_finRotate_pow, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt, Equiv.Perm.one_apply]
  refine secondaryTensor_ext fun a b ↦ ?_; rw [secondaryRotate_pow_tmul, hrot]; simp

section FaceDef
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
/-- The `i`-th simplicial face operator `dᵢ : SecondaryTensor (n + 1) → SecondaryTensor n`
for `i : Fin (n + 2)`. -/
def secondaryFace (ε : AlgebraTriple R A B) (n : ℕ) (i : Fin (n + 2)) :
    SecondaryTensor R A B (n + 1) →ₗ[R] SecondaryTensor R A B n :=
  Fin.lastCases (secondaryInnerFace ε n 0 ∘ₗ secondaryRotate R A B (n + 1))
    (secondaryInnerFace ε n) i

@[simp] theorem secondaryFace_castSucc (ε : AlgebraTriple R A B) (n : ℕ) (j : Fin (n + 1)) :
    secondaryFace ε n j.castSucc = secondaryInnerFace ε n j := by simp [secondaryFace]

@[simp] theorem secondaryFace_last (ε : AlgebraTriple R A B) (n : ℕ) :
    secondaryFace ε n (Fin.last (n + 1)) =
      secondaryInnerFace ε n 0 ∘ₗ secondaryRotate R A B (n + 1) := by simp [secondaryFace]

private def degenA (n : ℕ) : (⨂[R] (_ : Fin (n + 1)), A) →ₗ[R] (⨂[R] (_ : Fin (n + 2)), A) :=
  PiTensorProduct.lift
    { toFun a := ⨂ₜ[R] j, Fin.cons (α := fun _ ↦ A) 1 a j
      map_update_add' a k x y := by
        obtain rfl := Subsingleton.elim ‹_› (instDecidableEqFin (n + 1))
        simp only [Fin.cons_update, (PiTensorProduct.tprod R).map_update_add]
      map_update_smul' a k c x := by
        obtain rfl := Subsingleton.elim ‹_› (instDecidableEqFin (n + 1))
        simp only [Fin.cons_update, (PiTensorProduct.tprod R).map_update_smul] }
end FaceDef
private abbrev degenIdxPred {n : ℕ} (q : UpperTriIdx (n + 1)) (h : q.val.1 ≠ 0) : UpperTriIdx n :=
  ⟨(q.val.1.pred h, q.val.2.pred ((Fin.zero_le q.val.1).trans_lt q.property).ne'),
    Nat.sub_lt_sub_right (Fin.pos_iff_ne_zero.2 h) q.property⟩

private def degenB {B : Type*} [One B] {n : ℕ} (b : UpperTriIdx n → B)
    (q : UpperTriIdx (n + 1)) : B := if h : q.val.1 = 0 then 1 else b (degenIdxPred q h)

private def liftUpperTriIdx {n : ℕ} (p : UpperTriIdx n) : UpperTriIdx (n + 1) :=
  ⟨(p.val.1.succ, p.val.2.succ), Fin.succ_lt_succ_iff.2 p.property⟩

private lemma eq_liftUpperTriIdx {n : ℕ} {q : UpperTriIdx (n + 1)} (h : q.val.1 ≠ 0) :
    q = liftUpperTriIdx (degenIdxPred q h) := UpperTriIdx.ext (Fin.succ_pred q.val.1 h).symm
  (Fin.succ_pred q.val.2 ((Fin.zero_le _).trans_lt q.property).ne').symm

private lemma degenB_lift {B : Type*} [One B] {n : ℕ} (b : UpperTriIdx n → B)
    (p : UpperTriIdx n) : degenB b (liftUpperTriIdx p) = b p := by
  simp [degenB, liftUpperTriIdx, degenIdxPred]

private lemma degenB_update {B : Type*} [One B] {n : ℕ} (b : UpperTriIdx n → B)
    (p₀ : UpperTriIdx n) (x : B) :
    degenB (Function.update b p₀ x) = Function.update (degenB b) (liftUpperTriIdx p₀) x := by
  funext q; by_cases hq : q = liftUpperTriIdx p₀
  · subst hq; simp [degenB_lift]
  · rw [Function.update_of_ne hq]; by_cases h0 : q.val.1 = 0 <;> simp only [degenB, h0, ↓reduceDIte]
    exact Function.update_of_ne (fun h ↦ hq ((eq_liftUpperTriIdx h0).trans (congrArg _ h))) _ _

private def degenBMap {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] (n : ℕ) :
    (⨂[R] (_ : UpperTriIdx n), B) →ₗ[R] (⨂[R] (_ : UpperTriIdx (n + 1)), B) :=
  PiTensorProduct.lift
    { toFun b := ⨂ₜ[R] q, degenB b q
      map_update_add' b p₀ x y := by
        obtain rfl := Subsingleton.elim ‹_› (instDecidableEqUpperTriIdx n)
        simp only [degenB_update, (PiTensorProduct.tprod R).map_update_add]
      map_update_smul' b p₀ c x := by
        obtain rfl := Subsingleton.elim ‹_› (instDecidableEqUpperTriIdx n)
        simp only [degenB_update, (PiTensorProduct.tprod R).map_update_smul] }

/-- The extra degeneracy `s : SecondaryTensor n → SecondaryTensor (n + 1)`, inserting `1` in
slot `0` and in the `0`-th row/column of the upper-triangular `B`-tensor. -/
def secondaryDegeneracy (R A B : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [CommSemiring B] [Algebra R B] (n : ℕ) :
    SecondaryTensor R A B n →ₗ[R] SecondaryTensor R A B (n + 1) :=
  TensorProduct.map (degenA n) (degenBMap n)

@[simp] theorem secondaryDegeneracy_tmul {R A B : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [CommSemiring B] [Algebra R B] (n : ℕ) (a : Fin (n + 1) → A)
    (b : UpperTriIdx n → B) : secondaryDegeneracy R A B n ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) =
      (⨂ₜ[R] j, Fin.cons (α := fun _ ↦ A) 1 a j) ⊗ₜ[R]
        (⨂ₜ[R] (q : UpperTriIdx (n + 1)), if h : q.val.1 = 0 then (1 : B) else
          b ⟨(q.val.1.pred h, q.val.2.pred ((Fin.zero_le q.val.1).trans_lt q.property).ne'),
            Nat.sub_lt_sub_right (Fin.pos_iff_ne_zero.2 h) q.property⟩) := by
  simp [secondaryDegeneracy, degenA, degenBMap, degenB, degenIdxPred]

section Identities
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B]
private lemma mem_upperTriFiber_permEquiv {n : ℕ} {i j : Fin (n + 1)}
    {σ : Equiv.Perm (Fin (n + 2))} {τ : Equiv.Perm (Fin (n + 1))}
    (hc : ∀ x, collapseIdx i (σ x) = τ (collapseIdx j x)) {p q} (hq : q ∈ upperTriFiber j p) :
    UpperTriIdx.permEquiv σ q ∈ upperTriFiber i (UpperTriIdx.permEquiv τ p) := by
  rcases mem_upperTriFiber_iff.1 hq with ⟨h1, h2⟩; have hm := collapseIdx_monotone i
  simp [UpperTriIdx.permEquiv_apply, UpperTriIdx.sortedPair, hm.map_min, hm.map_max, hc, h1, h2]

private lemma prod_upperTriFiber_permEquiv {n : ℕ} {i j : Fin (n + 1)}
    (σ : Equiv.Perm (Fin (n + 2))) (τ : Equiv.Perm (Fin (n + 1)))
    (hc : ∀ x, collapseIdx i (σ x) = τ (collapseIdx j x)) (b : UpperTriIdx (n + 1) → B)
    (p : UpperTriIdx n) : ∏ q ∈ upperTriFiber j p, b (UpperTriIdx.permEquiv σ q) =
      ∏ q ∈ upperTriFiber i (UpperTriIdx.permEquiv τ p), b q :=
  Finset.prod_equiv (UpperTriIdx.permEquiv σ)
    (fun _ ↦ ⟨mem_upperTriFiber_permEquiv hc, fun hq ↦ by
      have hc' : ∀ y, collapseIdx j (σ⁻¹ y) = τ⁻¹ (collapseIdx i y) := fun y ↦ by
        simpa [Equiv.Perm.inv_def] using (τ.symm_apply_eq.2 (hc (σ.symm y))).symm
      simpa [← Equiv.Perm.mul_apply, ← UpperTriIdx.permEquiv_mul] using
        mem_upperTriFiber_permEquiv hc' hq⟩) fun _ _ ↦ rfl

/-- `d₀ ∘ t = dₙ₊₁` on `SecondaryTensor (n + 1)`. -/
theorem secondaryFace_zero_comp_secondaryRotate (ε : AlgebraTriple R A B) (n : ℕ) :
    secondaryFace ε n 0 ∘ₗ secondaryRotate R A B (n + 1) =
      secondaryFace ε n (Fin.last (n + 1)) := by
  rw [← Fin.castSucc_zero, secondaryFace_castSucc, secondaryFace_last]

private def natMid {A : Type*} [Mul A] (i : ℕ) (z : A) (a : ℕ → A) (k : ℕ) : A :=
  if k < i then a k else if k = i then a k * z * a (k + 1) else a (k + 1)

private lemma contractNth_comp_val {A : Type*} [Mul A] {n : ℕ} (i : Fin (n + 1)) (z : A)
    (a : ℕ → A) : Fin.contractNth i.castSucc (fun x y ↦ x * z * y) (fun k : Fin (n + 2) ↦ a k) =
      fun k : Fin (n + 1) ↦ natMid i z a k := by funext k; simp [Fin.contractNth, natMid]

private def natRot {A : Type*} (m : ℕ) (a : ℕ → A) (k : ℕ) : A := if k = 0 then a m else a (k - 1)

private lemma val_finRotate_symm {m : ℕ} (x : Fin (m + 1)) :
    (((finRotate (m + 1)).symm x : Fin _) : ℕ) = if (x : ℕ) = 0 then m else (x : ℕ) - 1 := by
  cases x using Fin.cases <;> [rw [Fin.finRotate_symm_zero]; rw [Fin.finRotate_symm_succ]] <;>
    simp

private lemma finRotate_symm_comp_val {A : Type*} {m : ℕ} (a : ℕ → A) (k : Fin (m + 1)) :
    a ((finRotate (m + 1)).symm k : Fin (m + 1)) = natRot m a k := by
  cases k using Fin.cases <;> [rw [Fin.finRotate_symm_zero]; rw [Fin.finRotate_symm_succ]] <;>
    simp [natRot]

private lemma collapseIdx_castSucc_finRotate_symm {n : ℕ} (j : Fin n) (x : Fin (n + 2)) :
    collapseIdx j.castSucc ((finRotate (n + 2)).symm x) =
      (finRotate (n + 1)).symm (collapseIdx j.succ x) := by
  ext; simp only [collapseIdx_val, val_finRotate_symm, Fin.val_castSucc, Fin.val_succ]
  have hj := j.isLt; have hx := x.isLt; split_ifs <;> omega

private lemma collapseIdx_last_finRotate_symm_sq {n : ℕ} (x : Fin (n + 2)) :
    collapseIdx (Fin.last n) (((finRotate (n + 2)).symm ^ 2) x) =
      (finRotate (n + 1)).symm (collapseIdx 0 x) := by
  ext; simp only [sq, Equiv.Perm.mul_apply, collapseIdx_val, val_finRotate_symm, Fin.val_last,
    Fin.val_zero]; rcases x with ⟨_ | _ | x, hx⟩ <;> [simp; simp; simp [show x ≤ n by omega]]

private lemma innerFace_comp_perm (ε : AlgebraTriple R A B) {n : ℕ} (i₁ i₂ : Fin (n + 1))
    (σ : Equiv.Perm (Fin (n + 2)))
    (hc : ∀ x, collapseIdx i₂ (σ x) = (finRotate (n + 1)).symm (collapseIdx i₁ x))
    (hdiag0 : σ i₁.castSucc = i₂.castSucc) (hdiag1 : σ i₁.succ = i₂.succ)
    (a : Fin (n + 2) → A) (b : UpperTriIdx (n + 1) → B)
    (hA : Fin.contractNth i₁.castSucc (fun x y ↦ x * ε (b (diagIdx i₂)) * y) (fun m ↦ a (σ m)) =
      fun k ↦ Fin.contractNth i₂.castSucc (fun x y ↦ x * ε (b (diagIdx i₂)) * y) a
        ((finRotate (n + 1)).symm k)) :
    secondaryInnerFace ε n i₁ ((⨂ₜ[R] j, a (σ j)) ⊗ₜ[R]
        (⨂ₜ[R] q, b (UpperTriIdx.permEquiv σ q))) = secondaryRotate R A B n
      (secondaryInnerFace ε n i₂ ((⨂ₜ[R] j, a j) ⊗ₜ[R] (⨂ₜ[R] q, b q))) := by
  have hdiag : UpperTriIdx.permEquiv σ (diagIdx i₁) = diagIdx i₂ := by
    simp [UpperTriIdx.permEquiv_apply, diagIdx, hdiag0, hdiag1, UpperTriIdx.sortedPair_of_lt]
  rw [secondaryInnerFace_tmul, secondaryInnerFace_tmul, secondaryRotate_tmul, hdiag]
  exact congrArg₂ (· ⊗ₜ[R] ·) (congrArg _ hA) (congrArg _ <| funext fun p ↦
    prod_upperTriFiber_permEquiv σ (finRotate (n + 1)).symm hc b p)

/-- `d_{i+1} ∘ t = t ∘ dᵢ` for `i : Fin (n + 1)` on `SecondaryTensor (n + 1)`. -/
theorem secondaryFace_succ_comp_secondaryRotate (ε : AlgebraTriple R A B) (n : ℕ)
    (i : Fin (n + 1)) :
    secondaryFace ε n i.succ ∘ₗ secondaryRotate R A B (n + 1) =
      secondaryRotate R A B n ∘ₗ secondaryFace ε n i.castSucc := by
  refine secondaryTensor_ext fun a b ↦ ?_
  obtain ⟨c, hc⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ c k := hc.symm
  cases i using Fin.lastCases with
  | last =>
    simp only [Fin.succ_last, LinearMap.comp_apply, secondaryFace_last, secondaryFace_castSucc]
    rw [← _root_.mul_apply_eq_comp, ← sq, secondaryRotate_pow_tmul]
    refine innerFace_comp_perm ε 0 (Fin.last n) ((finRotate (n + 2)).symm ^ 2)
      collapseIdx_last_finRotate_symm_sq
      (Fin.ext <| by rw [sq, Equiv.Perm.mul_apply, val_finRotate_symm, val_finRotate_symm]; simp)
      (Fin.ext <| by rw [sq, Equiv.Perm.mul_apply, val_finRotate_symm, val_finRotate_symm]; simp)
      (fun m ↦ c m) b ?_
    simp only [sq, Equiv.Perm.mul_apply, finRotate_symm_comp_val]
    funext k; simp only [contractNth_comp_val, finRotate_symm_comp_val
      (fun m ↦ natMid (Fin.last n) (ε (b (diagIdx (Fin.last n)))) c m)]
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
    simp only [natMid, natRot, Fin.val_zero, Fin.val_last]; split_ifs <;> first | omega | simp_all
  | cast j =>
    simp only [Fin.succ_castSucc, LinearMap.comp_apply, secondaryFace_castSucc,
      secondaryRotate_tmul]
    refine innerFace_comp_perm ε j.succ j.castSucc (finRotate (n + 2)).symm
      (collapseIdx_castSucc_finRotate_symm j)
      (by rw [← Fin.succ_castSucc, Fin.finRotate_symm_succ]) (Fin.finRotate_symm_succ _)
      (fun m ↦ c m) b ?_
    simp only [finRotate_symm_comp_val]
    funext k; simp only [contractNth_comp_val, Fin.val_castSucc,
      finRotate_symm_comp_val (fun m ↦ natMid j (ε (b (diagIdx j.castSucc))) c m)]
    have hj : (j : ℕ) < n := j.isLt; have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
    simp only [natMid, natRot, Fin.val_succ]
    split_ifs <;> first | omega | simp_all [Nat.sub_one_add_one]

private lemma biUnion_upperTriFiber_eq_filter {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (r : UpperTriIdx n) : (upperTriFiber j r).biUnion (upperTriFiber i) = Finset.univ.filter
      fun q : UpperTriIdx (n + 2) ↦ collapseIdx j (collapseIdx i q.val.1) = r.val.1 ∧
        collapseIdx j (collapseIdx i q.val.2) = r.val.2 := by
  ext q; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_upperTriFiber_iff]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, hq1, hq2⟩ ↦ ⟨hq1 ▸ h1, hq2 ▸ h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨(collapseIdx i q.val.1, collapseIdx i q.val.2), lt_of_le_of_ne
      (collapseIdx_monotone i q.property.le)
      fun heq ↦ r.property.ne (h1.symm.trans (congrArg _ heq |>.trans h2))⟩, ⟨h1, h2⟩, rfl, rfl⟩⟩

private lemma secondaryInnerFace_comp_secondaryInnerFace (ε : AlgebraTriple R A B) {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    secondaryInnerFace ε n i ∘ₗ secondaryInnerFace ε (n + 1) j.succ =
      secondaryInnerFace ε n j ∘ₗ secondaryInnerFace ε (n + 1) i.castSucc := by
  refine secondaryTensor_ext fun a b ↦ ?_
  obtain ⟨c, hc⟩ := Fin.val_injective.surjective_comp_right' (fun _ : ℕ ↦ a 0) a
  obtain rfl : a = fun k : Fin _ ↦ c k := hc.symm
  simp only [LinearMap.comp_apply, secondaryInnerFace_tmul]; congr 2
  · rcases hij.lt_or_eq with hlt | rfl
    · have hij' : (i : ℕ) < j := hlt
      have hf : upperTriFiber j.succ (diagIdx i) = {diagIdx i.castSucc} ∧
          upperTriFiber i.castSucc (diagIdx j) = {diagIdx j.succ} := by
        refine ⟨?_, ?_⟩ <;> ext q <;> simp only [mem_upperTriFiber_iff, Finset.mem_singleton,
          UpperTriIdx.ext_iff, Fin.ext_iff, collapseIdx_val, Fin.val_castSucc, Fin.val_succ] <;>
          exact ⟨fun ⟨h1, h2⟩ ↦ by split_ifs at h1 h2 <;> omega,
            fun ⟨h1, h2⟩ ↦ by simp only [h1, h2]; split_ifs <;> omega⟩
      simp_rw [hf.1, hf.2, Finset.prod_singleton, contractNth_comp_val]
      funext k; simp only [natMid, Fin.val_succ, Fin.val_castSucc]
      rcases Nat.lt_trichotomy (k : ℕ) i with hki | hki | hki
      · simp [hki, show (k : ℕ) < j + 1 by omega, show (k : ℕ) < j by omega]
      · simp [hki, hij', show (i : ℕ) < j + 1 by omega, show (i : ℕ) + 1 < j + 1 by omega]
      · rcases Nat.lt_trichotomy (k : ℕ) j with hkj | hkj | hkj
        · simp [hki.not_gt, hki.ne', hkj, show (k : ℕ) + 1 < j + 1 by omega]
        · simp [hkj, hij'.not_gt, hij'.ne', show ¬(j : ℕ) + 1 < i by omega,
            show (j : ℕ) + 1 ≠ i by omega, diagIdx]
        · simp [hki.not_gt, hki.ne', hkj.not_gt, hkj.ne', show ¬(k : ℕ) + 1 < i by omega,
            show (k : ℕ) + 1 ≠ i by omega, show ¬(k : ℕ) + 1 < j + 1 by omega]
    · let p₁ : UpperTriIdx (n + 2) := ⟨(i.castSucc.castSucc, i.succ.succ), Fin.lt_def.2 (by simp)⟩
      have hf : upperTriFiber i.succ (diagIdx i) = {diagIdx i.castSucc, p₁} ∧
          upperTriFiber i.castSucc (diagIdx i) = {p₁, diagIdx i.succ} := by
        refine ⟨?_, ?_⟩ <;> ext q <;> have hq : (q.val.1 : ℕ) < q.val.2 := q.property <;>
          simp only [mem_upperTriFiber_iff, Finset.mem_insert, Finset.mem_singleton, p₁,
          UpperTriIdx.ext_iff, Fin.ext_iff, collapseIdx_val, Fin.val_castSucc, Fin.val_succ] <;>
          exact ⟨fun ⟨h1, h2⟩ ↦ by split_ifs at h1 h2 <;> omega,
            by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp only [h1, h2] <;> split_ifs <;> omega⟩
      have hne : diagIdx i.castSucc ≠ p₁ ∧ p₁ ≠ diagIdx i.succ := by simp [p₁, Fin.ext_iff]
      simp_rw [hf.1, hf.2, Finset.prod_pair hne.1, Finset.prod_pair hne.2, ε.coe_mul,
        contractNth_comp_val]
      funext k; simp only [natMid, Fin.val_castSucc, Fin.val_succ]
      rcases Nat.lt_trichotomy (k : ℕ) i with hki | hki | hki
      · simp [hki, show (k : ℕ) < i + 1 by omega]
      · simp [hki, show (i : ℕ) < i + 1 by omega, mul_assoc, ← mul_assoc (ε (b p₁)),
          ε.mul_comm (b p₁), diagIdx]
      · simp [hki.not_gt, hki.ne', show ¬(k : ℕ) + 1 < i + 1 by omega,
          show ¬(k : ℕ) + 1 < i by omega, show (k : ℕ) + 1 ≠ i by omega]
  · funext r; simp only [← Finset.prod_biUnion fun _ _ _ _ hp ↦ Finset.disjoint_left.2
      fun _ h1 h2 ↦ hp <| UpperTriIdx.ext ((mem_upperTriFiber_iff.1 h1).1.symm.trans
        (mem_upperTriFiber_iff.1 h2).1) ((mem_upperTriFiber_iff.1 h1).2.symm.trans
          (mem_upperTriFiber_iff.1 h2).2), biUnion_upperTriFiber_eq_filter]
    congr 1; ext q; simp [collapseIdx_comp_collapseIdx hij]

/-- The cosimplicial face identity `dᵢ ∘ d_{j+1} = d_j ∘ dᵢ` for `i ≤ j` on
`SecondaryTensor (n + 2)`. -/
theorem secondaryFace_comp_secondaryFace (ε : AlgebraTriple R A B) (n : ℕ) {i j : Fin (n + 2)}
    (hij : i ≤ j) : secondaryFace ε n i ∘ₗ secondaryFace ε (n + 1) j.succ =
      secondaryFace ε n j ∘ₗ secondaryFace ε (n + 1) i.castSucc := by
  cases j using Fin.lastCases with
  | cast j' => cases i using Fin.lastCases with
    | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j'))
    | cast i' => simpa only [Fin.succ_castSucc, secondaryFace_castSucc] using
        secondaryInnerFace_comp_secondaryInnerFace ε (Fin.castSucc_le_castSucc_iff.1 hij)
  | last =>
    rw [Fin.succ_last, secondaryFace_last, secondaryFace_last]; cases i using Fin.lastCases with
    | last =>
      have h1 := (secondaryFace_succ_comp_secondaryRotate ε (n + 1) 0).symm
      have h2 := secondaryFace_succ_comp_secondaryRotate ε (n + 1) (Fin.last (n + 1))
      have h0 := secondaryInnerFace_comp_secondaryInnerFace ε (le_refl (0 : Fin (n + 1)))
      simp only [secondaryFace_castSucc, Fin.succ_last, secondaryFace_last,
        show (0 : Fin (n + 2)).succ = (0 : Fin (n + 1)).succ.castSucc from rfl] at h1 h2
      simp only [Fin.castSucc_zero] at h0; rw [secondaryFace_last, LinearMap.comp_assoc]
      conv_lhs => rhs; rw [← LinearMap.comp_assoc, h1]
      simp only [← LinearMap.comp_assoc, h0]; simp only [LinearMap.comp_assoc, h2,
        secondaryFace_castSucc]
    | cast i' =>
      have h := secondaryFace_succ_comp_secondaryRotate ε (n + 1) i'.castSucc
      simp only [secondaryFace_castSucc, Fin.succ_castSucc] at h
      rw [secondaryFace_castSucc, secondaryFace_castSucc, LinearMap.comp_assoc, ← h,
        ← LinearMap.comp_assoc, ← Fin.castSucc_zero (n := n + 1),
        ← secondaryInnerFace_comp_secondaryInnerFace ε (Fin.zero_le i'), LinearMap.comp_assoc]

private lemma secondaryDegeneracy_tmul_degenB (n : ℕ) (a : Fin (n + 1) → A)
    (b : UpperTriIdx n → B) : secondaryDegeneracy R A B n ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) =
      (⨂ₜ[R] j, Fin.cons (α := fun _ ↦ A) 1 a j) ⊗ₜ[R] (⨂ₜ[R] q, degenB b q) := by
  simp [secondaryDegeneracy, degenA, degenBMap]

/-- `d₀ ∘ s = id` on `SecondaryTensor n`. -/
theorem secondaryFace_zero_comp_secondaryDegeneracy (ε : AlgebraTriple R A B) (n : ℕ) :
    secondaryFace ε n 0 ∘ₗ secondaryDegeneracy R A B n = LinearMap.id := by
  refine secondaryTensor_ext fun a b ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← Fin.castSucc_zero, secondaryFace_castSucc,
    secondaryDegeneracy_tmul_degenB, secondaryInnerFace_tmul]; congr 2
  · rw [show degenB b (diagIdx 0) = 1 by simp [degenB], ε.coe_one]
    funext k; cases k using Fin.cases <;> simp [Fin.contractNth]
  · funext p; refine (Finset.prod_eq_single (liftUpperTriIdx p) (fun q hq hne ↦ ?_) fun h ↦
      (h (mem_upperTriFiber_iff.2 ⟨collapseIdx_zero_succ _, collapseIdx_zero_succ _⟩)).elim).trans
      (degenB_lift b p)
    by_cases h0 : q.val.1 = 0; · simp [degenB, h0]
    have hqp := eq_liftUpperTriIdx h0; rcases mem_upperTriFiber_iff.1 hq with ⟨h1, h2⟩
    rw [hqp] at h1 h2; simp only [liftUpperTriIdx, collapseIdx_zero_succ] at h1 h2
    exact absurd (hqp.trans (congrArg liftUpperTriIdx (UpperTriIdx.ext h1 h2))) hne

/-- `d_{i+1} ∘ s = s ∘ dᵢ` for `i : Fin (n + 1)` on `SecondaryTensor n`. -/
theorem secondaryFace_succ_comp_secondaryDegeneracy (ε : AlgebraTriple R A B) (n : ℕ)
    (i : Fin (n + 1)) :
    secondaryFace ε (n + 1) i.succ.castSucc ∘ₗ secondaryDegeneracy R A B (n + 1) =
      secondaryDegeneracy R A B n ∘ₗ secondaryFace ε n i.castSucc := by
  refine secondaryTensor_ext fun a b ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, secondaryFace_castSucc, secondaryFace_castSucc,
    secondaryDegeneracy_tmul_degenB, secondaryInnerFace_tmul, secondaryInnerFace_tmul,
    secondaryDegeneracy_tmul_degenB]; congr 2
  · rw [show degenB b (diagIdx i.succ) = b (diagIdx i) by simp [degenB, degenIdxPred]]
    funext k; cases k using Fin.cases with | zero => simp [Fin.contractNth] | succ k' =>
      simp only [Fin.cons_succ, Fin.contractNth, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | rfl
  · funext q; by_cases h0 : q.val.1 = 0
    · simp only [degenB, h0, ↓reduceDIte]; refine Finset.prod_eq_one fun r hr ↦ ?_
      have hc := (mem_upperTriFiber_iff.1 hr).1
      rw [h0, Fin.ext_iff, collapseIdx_val, Fin.val_zero, Fin.val_succ] at hc
      simp [show r.val.1 = 0 from Fin.ext (by simp only [Fin.val_zero]; split_ifs at hc <;> omega)]
    · rw [eq_liftUpperTriIdx h0, degenB_lift]; symm
      refine Finset.prod_bij (fun r _ ↦ liftUpperTriIdx r) (fun r hr ↦ ?_)
        (fun _ _ _ _ h ↦ ?_) (fun s hs ↦ ?_) fun r _ ↦ (degenB_lift b r).symm
      · simp [liftUpperTriIdx, collapseIdx_succ_succ, mem_upperTriFiber_iff.1 hr]
      · simp only [liftUpperTriIdx, UpperTriIdx.ext_iff, Fin.succ_inj] at h
        exact UpperTriIdx.ext h.1 h.2
      · have hs0 : s.val.1 ≠ 0 := fun h ↦ h0 <| by simpa [h, collapseIdx_succ_zero,
          liftUpperTriIdx] using (mem_upperTriFiber_iff.1 hs).1.symm
        rcases mem_upperTriFiber_iff.1 hs with ⟨hc1, hc2⟩
        rw [eq_liftUpperTriIdx hs0] at hc1 hc2
        simp only [liftUpperTriIdx, collapseIdx_succ_succ, Fin.succ_inj] at hc1 hc2
        exact ⟨_, mem_upperTriFiber_iff.2 ⟨hc1, hc2⟩, (eq_liftUpperTriIdx hs0).symm⟩
end Identities

/-! ### 4. Cocyclic Cochain Complex Instantiation and Low-Degree Formulas -/

private lemma lcomp_pow_apply {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (t : M →ₗ[R] M) (k : ℕ) (f : M →ₗ[R] N) :
    (LinearMap.lcomp R N t ^ k) f = f ∘ₗ (t ^ k) := by
  induction k generalizing f with
  | zero => ext; simp | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]; rfl

section ComplexDef
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] (ε : AlgebraTriple R A B) (M : Type*) [AddCommGroup M]
  [Module R M]
/-- The secondary cocyclic cochain complex `C^*(A, B; M)` associated to an algebra triple
`ε : AlgebraTriple R A B` and an `R`-module `M`. -/
@[expose, reducible]
def secondaryCocyclicComplex : Homology.CocyclicCochainComplex R where
  cochain n := SecondaryCochain R A B M n
  addCommGroup _ := inferInstance; module _ := inferInstance
  coface n i := LinearMap.lcomp R M (secondaryFace ε n i)
  cyclicOp n := (-1 : ℤ) ^ n • LinearMap.lcomp R M (secondaryRotate R A B n)
  coface_comp_coface hij := by
    ext f x; exact congrArg f (DFunLike.congr_fun (secondaryFace_comp_secondaryFace ε _ hij) x)
  cyclicOp_pow n := by
    ext f x; rw [smul_pow, LinearMap.smul_apply, lcomp_pow_apply, secondaryRotate_pow,
      ← pow_mul, (Nat.even_mul_succ_self n).neg_one_pow, one_smul]; rfl
  cyclicOp_coface_zero n := by
    ext f x; exact congrArg ((-1 : ℤ) ^ (n + 1) • f ·)
      (DFunLike.congr_fun (secondaryFace_zero_comp_secondaryRotate ε n) x)
  cyclicOp_coface_succ n i := by
    ext f x; change (-1 : ℤ) ^ (n + 1) • f ((secondaryFace ε n i.succ ∘ₗ
      secondaryRotate R A B (n + 1)) x) = -((-1 : ℤ) ^ n • f ((secondaryRotate R A B n ∘ₗ
        secondaryFace ε n i.castSucc) x))
    rw [secondaryFace_succ_comp_secondaryRotate, pow_succ, mul_neg_one, neg_smul]

theorem secondaryCocyclicComplex_coface_apply (n : ℕ) (i : Fin (n + 2))
    (f : SecondaryCochain R A B M n) :
    (secondaryCocyclicComplex ε M).coface n i f = f ∘ₗ secondaryFace ε n i := by rfl

theorem secondaryCocyclicComplex_cyclicOp_apply (n : ℕ) (f : SecondaryCochain R A B M n) :
    (secondaryCocyclicComplex ε M).cyclicOp n f =
      (-1 : ℤ) ^ n • (f ∘ₗ secondaryRotate R A B n) := by rfl

/-- The canonical extra degeneracy on `secondaryCocyclicComplex ε M` induced by
`secondaryDegeneracy`. -/
def secondaryExtraDegeneracy : (secondaryCocyclicComplex ε M).ExtraDegeneracy where
  barContraction n := LinearMap.lcomp R M (secondaryDegeneracy R A B n)
  barContraction_comp_coface_zero n := by
    ext f x; exact congrArg f
      (DFunLike.congr_fun (secondaryFace_zero_comp_secondaryDegeneracy ε n) x)
  barContraction_comp_coface_succ n i := by
    ext f x; exact congrArg f
      (DFunLike.congr_fun (secondaryFace_succ_comp_secondaryDegeneracy ε n i) x)

@[simp] theorem secondaryExtraDegeneracy_barContraction_apply (n : ℕ)
    (f : SecondaryCochain R A B M (n + 1)) :
    (secondaryExtraDegeneracy ε M).barContraction n f = f ∘ₗ secondaryDegeneracy R A B n := by rfl
end ComplexDef

/-- Canonical identification `SecondaryTensor R A B 0 ≃ₗ[R] A`. -/
def secondaryTensorZeroEquiv (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] : SecondaryTensor R A B 0 ≃ₗ[R] A :=
  (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
    (PiTensorProduct.isEmptyEquiv (UpperTriIdx 0))).trans (TensorProduct.rid R A)

/-- Canonical identification `SecondaryCochain R A B M 0 ≃ₗ[R] (A →ₗ[R] M)`. -/
def secondaryCochainZeroEquiv (R A B M : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommGroup M] [Module R M] :
    SecondaryCochain R A B M 0 ≃ₗ[R] (A →ₗ[R] M) :=
  (secondaryTensorZeroEquiv R A B).congrLeft M R

private def piFinTwoEquiv (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A] :
    (⨂[R] (_ : Fin 2), A) ≃ₗ[R] (A ⊗[R] A) :=
  ((PiTensorProduct.reindex R _ ⟨fun i ↦ if i = 0 then .inl () else .inr (),
    fun x ↦ x.elim (fun _ ↦ 0) (fun _ ↦ 1), fun i ↦ by fin_cases i <;> rfl,
    fun x ↦ by cases x <;> rfl⟩).trans (PiTensorProduct.tmulEquiv R A).symm).trans
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv ())
      (PiTensorProduct.subsingletonEquiv ()))

/-- Canonical identification `SecondaryTensor R A B 1 ≃ₗ[R] ((B ⊗[R] A) ⊗[R] A)`. -/
def secondaryTensorOneEquiv (R A B : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] : SecondaryTensor R A B 1 ≃ₗ[R] ((B ⊗[R] A) ⊗[R] A) :=
  ((TensorProduct.congr (piFinTwoEquiv R A) (PiTensorProduct.subsingletonEquiv default)).trans
    (TensorProduct.assoc R A A B)).trans ((TensorProduct.congr (LinearEquiv.refl R A)
      (TensorProduct.comm R A B)).trans (TensorProduct.comm R A (B ⊗[R] A)))

/-- Canonical curried equivalence `SecondaryCochain R A B M 1 ≃ₗ[R] ((B ⊗[R] A) →ₗ[R] A →ₗ[R] M)`,
matching `D (α ⊗ₜ b) a = f ((⨂ₜ ![a, b]) ⊗ₜ (⨂ₜ fun _ ↦ α))`. -/
def secondaryCochainOneCurriedEquiv (R A B M : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] [AddCommGroup M] [Module R M] :
    SecondaryCochain R A B M 1 ≃ₗ[R] ((B ⊗[R] A) →ₗ[R] (A →ₗ[R] M)) :=
  ((secondaryTensorOneEquiv R A B).congrLeft M R).trans
    (TensorProduct.lift.equiv (RingHom.id R) (B ⊗[R] A) A M).symm

section LowDegreeEquivLemmas
variable {R A B M : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B] [AddCommGroup M] [Module R M]
@[simp] theorem secondaryTensorZeroEquiv_tmul (a : Fin 1 → A) (b : UpperTriIdx 0 → B) :
    secondaryTensorZeroEquiv R A B ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) = a 0 := by
  simp [secondaryTensorZeroEquiv]

@[simp] theorem secondaryTensorZeroEquiv_symm_apply (x : A) :
    (secondaryTensorZeroEquiv R A B).symm x = (⨂ₜ[R] (_ : Fin 1), x) ⊗ₜ[R]
      (⨂ₜ[R] p, isEmptyElim p) := by rw [LinearEquiv.symm_apply_eq]; simp

@[simp] theorem secondaryCochainZeroEquiv_apply (f : SecondaryCochain R A B M 0) (x : A) :
    secondaryCochainZeroEquiv R A B M f x = f ((⨂ₜ[R] (_ : Fin 1), x) ⊗ₜ[R]
      (⨂ₜ[R] p, isEmptyElim p)) := by simp [secondaryCochainZeroEquiv]

@[simp] theorem secondaryCochainZeroEquiv_symm_apply (g : A →ₗ[R] M) (a : Fin 1 → A)
    (b : UpperTriIdx 0 → B) : (secondaryCochainZeroEquiv R A B M).symm g
      ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) = g (a 0) := by simp [secondaryCochainZeroEquiv]

@[simp] theorem secondaryTensorOneEquiv_tmul (a : Fin 2 → A) (b : UpperTriIdx 1 → B) :
    secondaryTensorOneEquiv R A B ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) =
      (b default ⊗ₜ[R] a 1) ⊗ₜ[R] a 0 := by simp [secondaryTensorOneEquiv, piFinTwoEquiv]

@[simp] theorem secondaryTensorOneEquiv_symm_tmul (α : B) (a b : A) :
    (secondaryTensorOneEquiv R A B).symm ((α ⊗ₜ[R] b) ⊗ₜ[R] a) = (⨂ₜ[R] i, ![a, b] i) ⊗ₜ[R]
      (⨂ₜ[R] _, α) := by rw [LinearEquiv.symm_apply_eq, secondaryTensorOneEquiv_tmul]; rfl

@[simp] theorem secondaryCochainOneCurriedEquiv_apply (f : SecondaryCochain R A B M 1) (α : B)
    (a b : A) : secondaryCochainOneCurriedEquiv R A B M f (α ⊗ₜ[R] b) a =
      f ((⨂ₜ[R] i, ![a, b] i) ⊗ₜ[R] (⨂ₜ[R] _, α)) := by simp [secondaryCochainOneCurriedEquiv]

@[simp] theorem secondaryCochainOneCurriedEquiv_symm_apply (D : (B ⊗[R] A) →ₗ[R] (A →ₗ[R] M))
    (a : Fin 2 → A) (b : UpperTriIdx 1 → B) : (secondaryCochainOneCurriedEquiv R A B M).symm D
      ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, b p)) = D (b default ⊗ₜ[R] a 1) (a 0) := by
  simp [secondaryCochainOneCurriedEquiv]
end LowDegreeEquivLemmas

section LowDegreeFormulas
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] (ε : AlgebraTriple R A B) (M : Type*) [AddCommGroup M] [Module R M]
/-- Explicit formula for the degree-`0` secondary coboundary. -/
theorem secondaryCoboundary_zero_apply (f : SecondaryCochain R A B M 0) (a b : A) (α : B) :
    ((secondaryCocyclicComplex ε M).coboundary 0 f)
        ((⨂ₜ[R] i, ![a, b] i) ⊗ₜ[R] (⨂ₜ[R] _, α)) =
      f ((⨂ₜ[R] _, a * ε α * b) ⊗ₜ[R] (⨂ₜ[R] _, (1 : B))) -
        f ((⨂ₜ[R] _, b * ε α * a) ⊗ₜ[R] (⨂ₜ[R] _, (1 : B))) := by
  rw [Homology.CocyclicCochainComplex.coboundary_apply, LinearMap.sum_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    LinearMap.lcomp_apply, LinearMap.neg_apply]
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, show (1 : Fin 2) = Fin.last 1 from rfl,
    secondaryFace_castSucc, secondaryFace_last, LinearMap.comp_apply, secondaryRotate_tmul,
    secondaryInnerFace_tmul, secondaryInnerFace_tmul, ← sub_eq_add_neg]
  congr 2 <;> congr 1 <;> (congr 1; funext x; first | exact isEmptyElim x |
    (rw [Fin.eq_zero x]; simp [Fin.contractNth]))

private lemma upperTriFiber_one (i : Fin 2) : upperTriFiber i (default : UpperTriIdx 1) =
    if i = 0 then {⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩}
    else {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩} := by
  ext ⟨⟨r, s⟩, hrs⟩; erw [Subsingleton.elim (default : UpperTriIdx 1) ⟨(0, 1), by decide⟩,
    mem_upperTriFiber_iff]; revert hrs; fin_cases i <;> fin_cases r <;> fin_cases s <;> decide

/-- Explicit formula for the degree-`1` secondary coboundary. -/
theorem secondaryCoboundary_one_apply (f : SecondaryCochain R A B M 1) (a b c : A)
    (b₃ : UpperTriIdx 2 → B) :
    ((secondaryCocyclicComplex ε M).coboundary 1 f)
        ((⨂ₜ[R] i, ![a, b, c] i) ⊗ₜ[R] (⨂ₜ[R] q, b₃ q)) =
      f ((⨂ₜ[R] i, ![a * ε (b₃ ⟨(0, 1), by decide⟩) * b, c] i) ⊗ₜ[R]
          (⨂ₜ[R] _, b₃ ⟨(0, 2), by decide⟩ * b₃ ⟨(1, 2), by decide⟩)) -
        f ((⨂ₜ[R] i, ![a, b * ε (b₃ ⟨(1, 2), by decide⟩) * c] i) ⊗ₜ[R]
            (⨂ₜ[R] _, b₃ ⟨(0, 1), by decide⟩ * b₃ ⟨(0, 2), by decide⟩)) +
        f ((⨂ₜ[R] i, ![c * ε (b₃ ⟨(0, 2), by decide⟩) * a, b] i) ⊗ₜ[R]
            (⨂ₜ[R] _, b₃ ⟨(0, 1), by decide⟩ * b₃ ⟨(1, 2), by decide⟩)) := by
  have hne : (⟨(0, 2), by decide⟩ : UpperTriIdx 2) ≠ ⟨(1, 2), by decide⟩ ∧
      (⟨(0, 1), by decide⟩ : UpperTriIdx 2) ≠ ⟨(0, 2), by decide⟩ ∧
      UpperTriIdx.permEquiv (finRotate 3).symm ⟨(0, 1), by decide⟩ = ⟨(0, 2), by decide⟩ ∧
      UpperTriIdx.permEquiv (finRotate 3).symm ⟨(0, 2), by decide⟩ = ⟨(1, 2), by decide⟩ ∧
      UpperTriIdx.permEquiv (finRotate 3).symm ⟨(1, 2), by decide⟩ = ⟨(0, 1), by decide⟩ := by
    decide
  rw [Homology.CocyclicCochainComplex.coboundary_apply, LinearMap.sum_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, Fin.val_two,
    LinearMap.lcomp_apply, LinearMap.neg_apply, show (-1 : ℤ) ^ 2 = 1 by decide]
  conv_lhs =>
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, show (2 : Fin 3) = Fin.last 2 from rfl,
      secondaryFace_castSucc, secondaryFace_castSucc, secondaryFace_last,
      LinearMap.comp_apply, secondaryRotate_tmul]
    erw [secondaryInnerFace_tmul, secondaryInnerFace_tmul, secondaryInnerFace_tmul]
    rw [← sub_eq_add_neg]
  congr 1 <;> [congr 1 <;> congr 2; congr 2] <;> congr 1 <;> funext x <;>
    solve | (fin_cases x <;> (try erw [hne.2.2.1]) <;> simp [Fin.contractNth]) |
      simp [Subsingleton.elim x default, upperTriFiber_one 0, Finset.prod_pair hne.1] |
      simp [Subsingleton.elim x default, upperTriFiber_one 1, Finset.prod_pair hne.2.1] |
      (simp only [Subsingleton.elim x default, upperTriFiber_one 0, ite_true,
        Finset.prod_pair hne.1]; erw [hne.2.2.2.1, hne.2.2.2.2]; exact mul_comm _ _)

/-- Explicit formula for the degree-`1` secondary cyclic operator. -/
theorem secondaryCyclicOp_one_apply (f : SecondaryCochain R A B M 1) (a b : A) (α : B) :
    ((secondaryCocyclicComplex ε M).cyclicOp 1 f) ((⨂ₜ[R] i, ![a, b] i) ⊗ₜ[R] (⨂ₜ[R] _, α)) =
      -f ((⨂ₜ[R] i, ![b, a] i) ⊗ₜ[R] (⨂ₜ[R] _, α)) := by
  erw [secondaryCocyclicComplex_cyclicOp_apply]
  rw [LinearMap.smul_apply, pow_one, neg_one_smul, LinearMap.comp_apply, secondaryRotate_tmul]
  congr 4; funext i; fin_cases i
  · exact congrArg ![a, b] (by decide : (finRotate 2).symm 0 = 1)
  · exact congrArg ![a, b] (by decide : (finRotate 2).symm 1 = 0)
end LowDegreeFormulas

/-! ### 5. Base-Ring Reduction (`B = R`) -/

private def piTensorUnitEquiv (R ι : Type*) [CommSemiring R] [Fintype ι] :
    (⨂[R] (_ : ι), R) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (PiTensorProduct.lift (MultilinearMap.mkPiRing R ι (1 : R)))
    (LinearMap.toSpanSingleton R _ (⨂ₜ[R] (_ : ι), (1 : R))) (by ext; simp) <|
    PiTensorProduct.ext <| MultilinearMap.ext fun r ↦ by
      simpa [LinearMap.compMultilinearMap_apply] using
        ((PiTensorProduct.tprod R).map_smul_univ r (fun _ ↦ (1 : R))).symm

private def secondaryTensorBaseEquiv (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    (n : ℕ) : SecondaryTensor R A R n ≃ₗ[R] (⨂[R] (_ : Fin (n + 1)), A) :=
  (TensorProduct.congr (LinearEquiv.refl R _) (piTensorUnitEquiv R (UpperTriIdx n))).trans
    (TensorProduct.rid R _)

/-- Canonical `R`-linear equivalence identifying `B = R` secondary `n`-cochains with ordinary
`(n + 1)`-multilinear cochains `MultilinearMap R (fun _ : Fin (n + 1) ↦ A) M`. -/
def secondaryCochainBaseEquiv (R A M : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup M] [Module R M] (n : ℕ) :
    SecondaryCochain R A R M n ≃ₗ[R] MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  ((secondaryTensorBaseEquiv R A n).congrLeft M R).trans PiTensorProduct.lift.symm

section BaseEquivLemmas
variable {R A M : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommGroup M]
  [Module R M]
@[simp] theorem secondaryCochainBaseEquiv_apply (n : ℕ) (f : SecondaryCochain R A R M n)
    (a : Fin (n + 1) → A) : secondaryCochainBaseEquiv R A M n f a =
      f ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] (_ : UpperTriIdx n), (1 : R))) := by
  simp [secondaryCochainBaseEquiv, secondaryTensorBaseEquiv, piTensorUnitEquiv]

@[simp] theorem secondaryCochainBaseEquiv_symm_apply (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) (a : Fin (n + 1) → A)
    (r : UpperTriIdx n → R) : (secondaryCochainBaseEquiv R A M n).symm φ
      ((⨂ₜ[R] i, a i) ⊗ₜ[R] (⨂ₜ[R] p, r p)) = (∏ p, r p) • φ a := by
  simp [secondaryCochainBaseEquiv, secondaryTensorBaseEquiv, piTensorUnitEquiv]
end BaseEquivLemmas

section BaseIntertwining
variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
/-- `secondaryCochainBaseEquiv` intertwines the secondary cofaces at `AlgebraTriple.ofBase R A`
with `TauCeti.hochschildCoface`. -/
theorem secondaryCochainBaseEquiv_coface (n : ℕ) (i : Fin (n + 2))
    (f : SecondaryCochain R A R M n) : secondaryCochainBaseEquiv R A M (n + 1)
      ((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).coface n i f) =
      TauCeti.hochschildCoface R A M i (secondaryCochainBaseEquiv R A M n f) := by
  refine MultilinearMap.ext fun a ↦ ?_; rw [secondaryCochainBaseEquiv_apply,
    TauCeti.hochschildCoface_apply]; erw [secondaryCocyclicComplex_coface_apply,
    LinearMap.comp_apply]; cases i using Fin.lastCases with
  | last =>
    rw [secondaryFace_last, LinearMap.comp_apply, secondaryRotate_tmul, secondaryInnerFace_tmul,
      TauCeti.hochschildFace_last_eq_contractNth]; simp [Function.comp_def]
  | cast j =>
    rw [secondaryFace_castSucc, secondaryInnerFace_tmul, TauCeti.hochschildFace_castSucc]; simp

/-- `secondaryCochainBaseEquiv` intertwines the secondary cyclic operator at
`AlgebraTriple.ofBase R A` with `TauCeti.cyclicOperator`. -/
theorem secondaryCochainBaseEquiv_cyclicOp (n : ℕ) (f : SecondaryCochain R A R M n) :
    secondaryCochainBaseEquiv R A M n
        ((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).cyclicOp n f) =
      TauCeti.cyclicOperator R A M n (secondaryCochainBaseEquiv R A M n f) := by
  refine MultilinearMap.ext fun a ↦ ?_; rw [secondaryCochainBaseEquiv_apply,
    TauCeti.cyclicOperator_apply]; erw [secondaryCocyclicComplex_cyclicOp_apply]
  simp [secondaryRotate_tmul, Function.comp_def]

/-- `secondaryCochainBaseEquiv` intertwines the secondary coboundary at `AlgebraTriple.ofBase R A`
with `TauCeti.hochschildCoboundary`. -/
theorem secondaryCochainBaseEquiv_coboundary (n : ℕ) (f : SecondaryCochain R A R M n) :
    secondaryCochainBaseEquiv R A M (n + 1)
        ((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).coboundary n f) =
      TauCeti.hochschildCoboundary R A M n (secondaryCochainBaseEquiv R A M n f) := by
  refine MultilinearMap.ext fun a ↦ ?_; rw [secondaryCochainBaseEquiv_apply,
    TauCeti.hochschildCoboundary_apply, Homology.CocyclicCochainComplex.coboundary_apply]
  erw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.smul_apply, ← TauCeti.hochschildCoface_apply, ← secondaryCochainBaseEquiv_coface,
    secondaryCochainBaseEquiv_apply]

/-- `secondaryCochainBaseEquiv` intertwines the secondary extra degeneracy at
`AlgebraTriple.ofBase R A` with `TauCeti.barContraction`. -/
theorem secondaryCochainBaseEquiv_barContraction (n : ℕ) (f : SecondaryCochain R A R M (n + 1)) :
    secondaryCochainBaseEquiv R A M n
        ((secondaryExtraDegeneracy (AlgebraTriple.ofBase R A) M).barContraction n f) =
      TauCeti.barContraction R A M n (secondaryCochainBaseEquiv R A M (n + 1) f) := by
  refine MultilinearMap.ext fun a ↦ ?_; rw [secondaryCochainBaseEquiv_apply,
    TauCeti.barContraction_apply, secondaryExtraDegeneracy_barContraction_apply,
    LinearMap.comp_apply, secondaryDegeneracy_tmul]; simp

private lemma secondaryCochainBaseEquiv_cyclicNorm (n : ℕ) (f : SecondaryCochain R A R M n) :
    secondaryCochainBaseEquiv R A M n
        ((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).cyclicNorm n f) =
      TauCeti.cyclicNorm R A M n (secondaryCochainBaseEquiv R A M n f) := by
  have hpow (k : ℕ) : secondaryCochainBaseEquiv R A M n
        (((secondaryCocyclicComplex (AlgebraTriple.ofBase R A) M).cyclicOp n ^ k) f) =
      (TauCeti.cyclicOperator R A M n ^ k) (secondaryCochainBaseEquiv R A M n f) := by
    induction k with | zero => rfl | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      erw [secondaryCochainBaseEquiv_cyclicOp]; rw [ih]
  refine MultilinearMap.ext fun a ↦ ?_; rw [secondaryCochainBaseEquiv_apply,
    TauCeti.cyclicNorm_def, LinearMap.sum_apply, sum_apply,
    Homology.CocyclicCochainComplex.cyclicNorm_apply]; erw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← hpow k, secondaryCochainBaseEquiv_apply]

/-- `secondaryCochainBaseEquiv` intertwines secondary Connes' operator `B` at
`AlgebraTriple.ofBase R A` with `TauCeti.connesB`. -/
theorem secondaryCochainBaseEquiv_connesB (n : ℕ) (f : SecondaryCochain R A R M (n + 1)) :
    secondaryCochainBaseEquiv R A M n
        ((secondaryExtraDegeneracy (AlgebraTriple.ofBase R A) M).connesB n f) =
      TauCeti.connesB R A M n (secondaryCochainBaseEquiv R A M (n + 1) f) := by
  rw [Homology.CocyclicCochainComplex.ExtraDegeneracy.connesB_apply, TauCeti.connesB_apply]
  erw [secondaryCochainBaseEquiv_cyclicNorm, secondaryCochainBaseEquiv_barContraction]
  rw [map_sub, secondaryCochainBaseEquiv_cyclicOp]
end BaseIntertwining
end RingTheory
