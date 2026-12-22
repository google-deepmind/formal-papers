module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# The `(2n + 1)`-Dimensional Matrix Heisenberg Lie Algebra

This module constructs the `(2n + 1)`-dimensional Heisenberg Lie algebra `LieAlgebra.Heisenberg n R`
over an arbitrary commutative ring `R`, realized as a Lie subalgebra of
`(1 + n + 1) × (1 + n + 1)` matrices indexed by `Unit ⊕ Fin n ⊕ Unit`, together with its
coordinate parametrization, canonical generators, standard basis, rank formula, complete bracket
table, and explicit Lie algebra isomorphism with `TauCeti.heisenberg R` at `n = 1`.

## Main declarations

* `LieAlgebra.heisenbergSubmodule`: the underlying `R`-submodule of matrices indexed by
  `Unit ⊕ Fin n ⊕ Unit` supported on the upper row, right column, and upper-right corner.
* `LieAlgebra.Heisenberg`: the `(2n + 1)`-dimensional Heisenberg Lie algebra over `R` as a
  `LieSubalgebra R (Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R)`.
* `LieAlgebra.Heisenberg.of`, `LieAlgebra.Heisenberg.ext`, `LieAlgebra.Heisenberg.eq_of`:
  coordinate constructor assembling an element of `Heisenberg n R` from `u, v : Fin n → R` and
  central scalar `c : R`, with coordinate extensionality and expansion.
* `LieAlgebra.Heisenberg.equiv` and `LieAlgebra.Heisenberg.equivFun`: coordinate linear equivalences
  with `(Fin n → R) × (Fin n → R) × R` and `Fin n ⊕ Fin n ⊕ Unit → R`.
* `LieAlgebra.Heisenberg.xGen`, `LieAlgebra.Heisenberg.yGen`, `LieAlgebra.Heisenberg.zGen`:
  canonical generators `x_i`, `y_i`, and `z`, with `@[simp]` bracket relations `lie_xGen_yGen`,
  `lie_yGen_xGen`, `lie_xGen_xGen`, `lie_yGen_yGen`, `zGen_lie`, `lie_zGen`, and two-step nilpotency
  `lie_lie_eq_zero` / `lie_lie_eq_zero'`.
* `LieAlgebra.Heisenberg.basis`, `LieAlgebra.Heisenberg.instModuleFree`,
  `LieAlgebra.Heisenberg.instModuleFinite`, `LieAlgebra.Heisenberg.finrank_eq`: standard `R`-basis,
  freeness, finiteness, and rank `2 * n + 1`.
* `LieAlgebra.Heisenberg.oneIdxEquiv`, `LieAlgebra.Heisenberg.oneEquivTauCeti`: canonical index
  equivalence and Lie algebra isomorphism `Heisenberg 1 R ≃ₗ⁅R⁆ TauCeti.heisenberg R`.

## References

* Yang Yang, Xiaomin Tang, Abror Khudoyberdiyev, *Transposed Poisson structures on Schrodinger
  algebra in (n+1)-dimensional space-time*, arXiv:2303.08180 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace LieAlgebra

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Subalgebra

/-- The `R`-submodule of `(1 + n + 1) × (1 + n + 1)` matrices indexed by `Unit ⊕ Fin n ⊕ Unit`
defining the `(2n + 1)`-dimensional Heisenberg Lie algebra over `R`. -/
def heisenbergSubmodule {n : ℕ} {R : Type*} [CommRing R] :
    Submodule R (Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R) where
  carrier := {M | M (Sum.inl ()) (Sum.inl ()) = 0 ∧
    (∀ i, M (Sum.inr (Sum.inl i)) (Sum.inl ()) = 0) ∧
    (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0) ∧
    (∀ b, M (Sum.inr (Sum.inr ())) b = 0)}
  add_mem' {M N} hM hN := by
    refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_, fun b ↦ ?_⟩ <;>
      simp [hM.1, hN.1, hM.2.1, hN.2.1, hM.2.2.1, hN.2.2.1, hM.2.2.2, hN.2.2.2]
  zero_mem' := ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' r {M} hM := by
    refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_, fun b ↦ ?_⟩ <;>
      simp [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]

/-- Membership characterization for `LieAlgebra.heisenbergSubmodule`. -/
theorem mem_heisenbergSubmodule_iff {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R} :
    M ∈ (heisenbergSubmodule : Submodule R _) ↔
      M (Sum.inl ()) (Sum.inl ()) = 0 ∧
      (∀ i, M (Sum.inr (Sum.inl i)) (Sum.inl ()) = 0) ∧
      (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0) ∧
      (∀ b, M (Sum.inr (Sum.inr ())) b = 0) :=
  Iff.rfl

private lemma mul_apply_inl_inr_inr_of_mem {n : ℕ} {R : Type*} [CommRing R]
    {M N : Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R}
    (hM : M ∈ (heisenbergSubmodule : Submodule R _))
    (hN : N ∈ (heisenbergSubmodule : Submodule R _)) :
    (M * N) (Sum.inl ()) (Sum.inr (Sum.inr ())) =
      ∑ i : Fin n,
        M (Sum.inl ()) (Sum.inr (Sum.inl i)) * N (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) := by
  rw [mem_heisenbergSubmodule_iff] at hM hN
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, hM.1, zero_mul, zero_add, hN.2.2.2, mul_zero, add_zero]

private lemma mul_mem_heisenbergSubmodule {n : ℕ} {R : Type*} [CommRing R]
    {M N : Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R}
    (hM : M ∈ (heisenbergSubmodule : Submodule R _))
    (hN : N ∈ (heisenbergSubmodule : Submodule R _)) :
    M * N ∈ (heisenbergSubmodule : Submodule R _) := by
  rw [mem_heisenbergSubmodule_iff] at hM hN ⊢
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_, fun b ↦ ?_⟩
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, hN.1, hN.2.1, hN.2.2.2]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, hM.2.1, hM.2.2.1, hN.2.2.2]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, hM.2.1, hM.2.2.1, hN.2.2.2]
  · simp [Matrix.mul_apply, hM.2.2.2]

/-- The `(2n + 1)`-dimensional Heisenberg Lie algebra over `R`, realized as a Lie subalgebra of
`(1 + n + 1) × (1 + n + 1)` matrices indexed by `Unit ⊕ Fin n ⊕ Unit`. -/
def Heisenberg (n : ℕ) (R : Type*) [CommRing R] :
    LieSubalgebra R (Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R) :=
  { (heisenbergSubmodule : Submodule R _) with
    lie_mem' := fun {M N} hM hN ↦ by
      rw [LieRing.of_associative_ring_bracket]
      exact (heisenbergSubmodule : Submodule R _).sub_mem
        (mul_mem_heisenbergSubmodule hM hN)
        (mul_mem_heisenbergSubmodule hN hM) }

/-- The underlying submodule of `LieAlgebra.Heisenberg n R` is `LieAlgebra.heisenbergSubmodule`. -/
@[simp]
theorem heisenberg_toSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    (Heisenberg n R).toSubmodule = heisenbergSubmodule := by
  unfold Heisenberg
  rfl

/-- Membership characterization for `LieAlgebra.Heisenberg n R`. -/
theorem mem_heisenberg_iff {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Unit ⊕ Fin n ⊕ Unit) (Unit ⊕ Fin n ⊕ Unit) R} :
    M ∈ Heisenberg n R ↔
      M (Sum.inl ()) (Sum.inl ()) = 0 ∧
      (∀ i, M (Sum.inr (Sum.inl i)) (Sum.inl ()) = 0) ∧
      (∀ i j, M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0) ∧
      (∀ b, M (Sum.inr (Sum.inr ())) b = 0) :=
  Iff.rfl

end Subalgebra

namespace Heisenberg

section Entries

variable {n : ℕ} {R : Type*} [CommRing R]

@[simp]
theorem val_inl_inl (X : Heisenberg n R) : X.val (Sum.inl ()) (Sum.inl ()) = 0 :=
  (mem_heisenberg_iff.mp X.property).1

@[simp]
theorem val_inr_inl_inl (X : Heisenberg n R) (i : Fin n) :
    X.val (Sum.inr (Sum.inl i)) (Sum.inl ()) = 0 :=
  (mem_heisenberg_iff.mp X.property).2.1 i

@[simp]
theorem val_inr_inl_inr_inl (X : Heisenberg n R) (i j : Fin n) :
    X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 :=
  (mem_heisenberg_iff.mp X.property).2.2.1 i j

@[simp]
theorem val_inr_inr (X : Heisenberg n R) (b : Unit ⊕ Fin n ⊕ Unit) :
    X.val (Sum.inr (Sum.inr ())) b = 0 :=
  (mem_heisenberg_iff.mp X.property).2.2.2 b

end Entries

section Coordinates

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Constructs an element of `Heisenberg n R` from its upper row `u : Fin n → R`, right column
`v : Fin n → R`, and upper-right corner `c : R`. -/
def of (u v : Fin n → R) (c : R) : Heisenberg n R :=
  ⟨Matrix.of fun a b ↦
    match a, b with
    | Sum.inl (), Sum.inr (Sum.inl j) => u j
    | Sum.inl (), Sum.inr (Sum.inr ()) => c
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => v i
    | _, _ => 0,
   by simp [mem_heisenberg_iff]⟩

/-- Definitional entry characterization of `LieAlgebra.Heisenberg.of`. -/
theorem of_def (u v : Fin n → R) (c : R) :
    (of u v c).val = Matrix.of fun a b ↦
      match a, b with
      | Sum.inl (), Sum.inr (Sum.inl j) => u j
      | Sum.inl (), Sum.inr (Sum.inr ()) => c
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => v i
      | _, _ => 0 := by
  unfold of
  rfl

@[simp]
theorem val_of_inl_inr_inl (u v : Fin n → R) (c : R) (j : Fin n) :
    (of u v c).val (Sum.inl ()) (Sum.inr (Sum.inl j)) = u j := by
  simp [of_def]

@[simp]
theorem val_of_inl_inr_inr (u v : Fin n → R) (c : R) :
    (of u v c).val (Sum.inl ()) (Sum.inr (Sum.inr ())) = c := by
  simp [of_def]

@[simp]
theorem val_of_inr_inl_inr_inr (u v : Fin n → R) (c : R) (i : Fin n) :
    (of u v c).val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) = v i := by
  simp [of_def]

/-- Extensionality for `Heisenberg n R` on the three coordinate blocks. -/
theorem ext {X Y : Heisenberg n R}
    (hu : ∀ j, X.val (Sum.inl ()) (Sum.inr (Sum.inl j)) =
      Y.val (Sum.inl ()) (Sum.inr (Sum.inl j)))
    (hv : ∀ i, X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) =
      Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
    (hc : X.val (Sum.inl ()) (Sum.inr (Sum.inr ())) =
      Y.val (Sum.inl ()) (Sum.inr (Sum.inr ()))) :
    X = Y := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rcases a with ⟨⟩ | i | ⟨⟩ <;> rcases b with ⟨⟩ | j | ⟨⟩
  · exact (val_inl_inl X).trans (val_inl_inl Y).symm
  · exact hu j
  · exact hc
  · exact (val_inr_inl_inl X i).trans (val_inr_inl_inl Y i).symm
  · exact (val_inr_inl_inr_inl X i j).trans (val_inr_inl_inr_inl Y i j).symm
  · exact hv i
  · exact (val_inr_inr X _).trans (val_inr_inr Y _).symm
  · exact (val_inr_inr X _).trans (val_inr_inr Y _).symm
  · exact (val_inr_inr X _).trans (val_inr_inr Y _).symm

/-- Any element of `Heisenberg n R` expands as `of` of its coordinate entries. -/
theorem eq_of (X : Heisenberg n R) :
    X = of
      (fun j ↦ X.val (Sum.inl ()) (Sum.inr (Sum.inl j)))
      (fun i ↦ X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
      (X.val (Sum.inl ()) (Sum.inr (Sum.inr ()))) :=
  ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

@[simp]
theorem of_zero : of (0 : Fin n → R) 0 0 = 0 :=
  ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

@[simp]
theorem of_add (u₁ u₂ v₁ v₂ : Fin n → R) (c₁ c₂ : R) :
    of u₁ v₁ c₁ + of u₂ v₂ c₂ = of (u₁ + u₂) (v₁ + v₂) (c₁ + c₂) :=
  ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

@[simp]
theorem of_neg (u v : Fin n → R) (c : R) :
    -of u v c = of (-u) (-v) (-c) :=
  ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

@[simp]
theorem of_sub (u₁ u₂ v₁ v₂ : Fin n → R) (c₁ c₂ : R) :
    of u₁ v₁ c₁ - of u₂ v₂ c₂ = of (u₁ - u₂) (v₁ - v₂) (c₁ - c₂) :=
  ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

@[simp]
theorem of_smul (r : R) (u v : Fin n → R) (c : R) :
    r • of u v c = of (r • u) (r • v) (r * c) :=
  ext (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

@[simp]
theorem sum_of {ι : Type*} (s : Finset ι) (u v : ι → Fin n → R) (c : ι → R) :
    ∑ i ∈ s, of (u i) (v i) (c i) = of (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem of_inj {u₁ u₂ v₁ v₂ : Fin n → R} {c₁ c₂ : R} :
    of u₁ v₁ c₁ = of u₂ v₂ c₂ ↔ u₁ = u₂ ∧ v₁ = v₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun i ↦ ?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun X : Heisenberg n R ↦ X.val (Sum.inl ()) (Sum.inr (Sum.inl j))) h
  · simpa using congrArg
      (fun X : Heisenberg n R ↦ X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ()))) h
  · simpa using congrArg (fun X : Heisenberg n R ↦ X.val (Sum.inl ()) (Sum.inr (Sum.inr ()))) h
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[simp]
theorem of_eq_zero_iff {u v : Fin n → R} {c : R} :
    of u v c = 0 ↔ u = 0 ∧ v = 0 ∧ c = 0 := by
  rw [← of_zero, of_inj]

@[simp]
theorem lie_of (u₁ u₂ v₁ v₂ : Fin n → R) (c₁ c₂ : R) :
    ⁅of u₁ v₁ c₁, of u₂ v₂ c₂⁆ =
      of 0 0 (∑ i : Fin n, (u₁ i * v₂ i - u₂ i * v₁ i)) := by
  refine ext (fun j ↦ ?_) (fun i ↦ ?_) ?_
  · have hmul : ∀ M N : Heisenberg n R,
        (M.val * N.val) (Sum.inl ()) (Sum.inr (Sum.inl j)) = 0 := fun M N ↦ by
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [LieRing.of_associative_ring_bracket, hmul]
  · have hmul : ∀ M N : Heisenberg n R,
        (M.val * N.val) (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) = 0 := fun M N ↦ by
      simp [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [LieRing.of_associative_ring_bracket, hmul]
  · have h₁ : (of u₁ v₁ c₁).val ∈ (heisenbergSubmodule : Submodule R _) := (of u₁ v₁ c₁).property
    have h₂ : (of u₂ v₂ c₂).val ∈ (heisenbergSubmodule : Submodule R _) := (of u₂ v₂ c₂).property
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
      val_of_inl_inr_inr]
    rw [mul_apply_inl_inr_inr_of_mem h₁ h₂, mul_apply_inl_inr_inr_of_mem h₂ h₁,
      ← Finset.sum_sub_distrib]
    simp

variable (n R)

/-- Coordinate linear equivalence identifying `Heisenberg n R` with
`(Fin n → R) × (Fin n → R) × R`. -/
def equiv : Heisenberg n R ≃ₗ[R] (Fin n → R) × (Fin n → R) × R where
  toFun X :=
    (fun j ↦ X.val (Sum.inl ()) (Sum.inr (Sum.inl j)),
     fun i ↦ X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())),
     X.val (Sum.inl ()) (Sum.inr (Sum.inr ())))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := of p.1 p.2.1 p.2.2
  left_inv X := (eq_of X).symm
  right_inv p := by ext <;> simp

@[simp]
theorem equiv_apply (X : Heisenberg n R) :
    equiv n R X =
      (fun j ↦ X.val (Sum.inl ()) (Sum.inr (Sum.inl j)),
       fun i ↦ X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())),
       X.val (Sum.inl ()) (Sum.inr (Sum.inr ()))) := by
  rfl

@[simp]
theorem equiv_symm_apply (p : (Fin n → R) × (Fin n → R) × R) :
    (equiv n R).symm p = of p.1 p.2.1 p.2.2 := by
  rfl

/-- Applying `equiv` to `of u v c` recovers `(u, v, c)`. -/
theorem equiv_of (u v : Fin n → R) (c : R) :
    equiv n R (of u v c) = (u, v, c) := by
  ext <;> simp

/-- Coordinate linear equivalence identifying `Heisenberg n R` with `Fin n ⊕ Fin n ⊕ Unit → R`. -/
def equivFun : Heisenberg n R ≃ₗ[R] (Fin n ⊕ Fin n ⊕ Unit → R) where
  toFun X idx :=
    match idx with
    | Sum.inl j => X.val (Sum.inl ()) (Sum.inr (Sum.inl j))
    | Sum.inr (Sum.inl i) => X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ()))
    | Sum.inr (Sum.inr ()) => X.val (Sum.inl ()) (Sum.inr (Sum.inr ()))
  map_add' X Y := by ext idx; rcases idx with j | i | ⟨⟩ <;> rfl
  map_smul' r X := by ext idx; rcases idx with j | i | ⟨⟩ <;> rfl
  invFun f := of
    (fun j ↦ f (Sum.inl j))
    (fun i ↦ f (Sum.inr (Sum.inl i)))
    (f (Sum.inr (Sum.inr ())))
  left_inv X := (eq_of X).symm
  right_inv f := by ext idx; rcases idx with j | i | ⟨⟩ <;> simp

@[simp]
theorem equivFun_apply_inl (X : Heisenberg n R) (j : Fin n) :
    equivFun n R X (Sum.inl j) = X.val (Sum.inl ()) (Sum.inr (Sum.inl j)) := by
  rfl

@[simp]
theorem equivFun_apply_inr_inl (X : Heisenberg n R) (i : Fin n) :
    equivFun n R X (Sum.inr (Sum.inl i)) =
      X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) := by
  rfl

@[simp]
theorem equivFun_apply_inr_inr (X : Heisenberg n R) :
    equivFun n R X (Sum.inr (Sum.inr ())) =
      X.val (Sum.inl ()) (Sum.inr (Sum.inr ())) := by
  rfl

@[simp]
theorem equivFun_symm_apply (f : Fin n ⊕ Fin n ⊕ Unit → R) :
    (equivFun n R).symm f =
      of (fun j ↦ f (Sum.inl j)) (fun i ↦ f (Sum.inr (Sum.inl i))) (f (Sum.inr (Sum.inr ()))) := by
  rfl

end Coordinates

section Generators

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The canonical generator `x_i` of `Heisenberg n R`. -/
def xGen (i : Fin n) : Heisenberg n R :=
  of (Pi.single i 1) 0 0

/-- The canonical generator `y_i` of `Heisenberg n R`. -/
def yGen (i : Fin n) : Heisenberg n R :=
  of 0 (Pi.single i 1) 0

/-- The canonical central generator `z` of `Heisenberg n R`. -/
def zGen : Heisenberg n R :=
  of 0 0 1

/-- Definitional expansion of `LieAlgebra.Heisenberg.xGen i`. -/
theorem xGen_def (i : Fin n) : (xGen i : Heisenberg n R) = of (Pi.single i 1) 0 0 := by
  rfl

/-- Definitional expansion of `LieAlgebra.Heisenberg.yGen i`. -/
theorem yGen_def (i : Fin n) : (yGen i : Heisenberg n R) = of 0 (Pi.single i 1) 0 := by
  rfl

/-- Definitional expansion of `LieAlgebra.Heisenberg.zGen`. -/
theorem zGen_def : (zGen : Heisenberg n R) = of 0 0 1 := by
  rfl

@[simp]
theorem val_xGen_inl_inr_inl (i j : Fin n) :
    (xGen i : Heisenberg n R).val (Sum.inl ()) (Sum.inr (Sum.inl j)) =
      if j = i then 1 else 0 := by
  simp [xGen_def, Pi.single_apply]

@[simp]
theorem val_xGen_inl_inr_inr (i : Fin n) :
    (xGen i : Heisenberg n R).val (Sum.inl ()) (Sum.inr (Sum.inr ())) = 0 := by
  simp [xGen_def]

@[simp]
theorem val_xGen_inr_inl_inr_inr (i j : Fin n) :
    (xGen i : Heisenberg n R).val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ())) = 0 := by
  simp [xGen_def]

@[simp]
theorem val_yGen_inl_inr_inl (i j : Fin n) :
    (yGen i : Heisenberg n R).val (Sum.inl ()) (Sum.inr (Sum.inl j)) = 0 := by
  simp [yGen_def]

@[simp]
theorem val_yGen_inl_inr_inr (i : Fin n) :
    (yGen i : Heisenberg n R).val (Sum.inl ()) (Sum.inr (Sum.inr ())) = 0 := by
  simp [yGen_def]

@[simp]
theorem val_yGen_inr_inl_inr_inr (i j : Fin n) :
    (yGen i : Heisenberg n R).val (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ())) =
      if j = i then 1 else 0 := by
  simp [yGen_def, Pi.single_apply]

@[simp]
theorem val_zGen_inl_inr_inl (j : Fin n) :
    (zGen : Heisenberg n R).val (Sum.inl ()) (Sum.inr (Sum.inl j)) = 0 := by
  simp [zGen_def]

@[simp]
theorem val_zGen_inl_inr_inr :
    (zGen : Heisenberg n R).val (Sum.inl ()) (Sum.inr (Sum.inr ())) = 1 := by
  simp [zGen_def]

@[simp]
theorem val_zGen_inr_inl_inr_inr (i : Fin n) :
    (zGen : Heisenberg n R).val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) = 0 := by
  simp [zGen_def]

/-- Expansion of `of u v c` in the canonical generators `xGen`, `yGen`, `zGen`. -/
theorem of_eq_sum (u v : Fin n → R) (c : R) :
    of u v c = (∑ i : Fin n, u i • xGen i) + (∑ i : Fin n, v i • yGen i) + c • zGen := by
  simp only [xGen_def, yGen_def, zGen_def, of_smul, smul_zero, mul_zero, mul_one,
    sum_of, Finset.sum_const_zero, of_add, add_zero, zero_add, of_inj, and_true]
  constructor <;> · ext j; simp [Pi.single_apply]

@[simp]
theorem smul_zGen_eq_zero_iff {c : R} : c • (zGen : Heisenberg n R) = 0 ↔ c = 0 := by
  simp [zGen_def]

/-- The central generator `zGen` is nonzero over any nontrivial commutative ring. -/
theorem zGen_ne_zero [Nontrivial R] : (zGen : Heisenberg n R) ≠ 0 := by
  intro h
  have := (smul_zGen_eq_zero_iff (n := n) (R := R) (c := 1)).mp (by simpa using h)
  exact one_ne_zero this

end Generators

section BasisAndRank

/-- The standard `R`-basis of `Heisenberg n R`, indexed by `Fin n ⊕ Fin n ⊕ Unit`, consisting of
`xGen i`, `yGen i`, and `zGen`. -/
noncomputable def basis (n : ℕ) (R : Type*) [CommRing R] :
    Module.Basis (Fin n ⊕ Fin n ⊕ Unit) R (Heisenberg n R) :=
  Module.Basis.ofEquivFun (equivFun n R)

@[simp]
theorem basis_inl {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    basis n R (Sum.inl i) = xGen i := by
  rw [basis, Basis.coe_ofEquivFun]
  refine ext (fun j ↦ ?_) (fun j ↦ ?_) ?_ <;>
    simp [xGen_def, Pi.single_apply]

@[simp]
theorem basis_inr_inl {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    basis n R (Sum.inr (Sum.inl i)) = yGen i := by
  rw [basis, Basis.coe_ofEquivFun]
  refine ext (fun j ↦ ?_) (fun j ↦ ?_) ?_ <;>
    simp [yGen_def, Pi.single_apply]

@[simp]
theorem basis_inr_inr (n : ℕ) (R : Type*) [CommRing R] :
    basis n R (Sum.inr (Sum.inr ())) = zGen := by
  rw [basis, Basis.coe_ofEquivFun]
  refine ext (fun j ↦ ?_) (fun j ↦ ?_) ?_ <;>
    simp [zGen_def]

@[simp]
theorem basis_equivFun (n : ℕ) (R : Type*) [CommRing R] :
    (basis n R).equivFun = equivFun n R :=
  Basis.equivFun_ofEquivFun _

/-- `Heisenberg n R` is a free `R`-module. -/
instance instModuleFree (n : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (Heisenberg n R) :=
  Module.Free.of_equiv (equivFun n R).symm

/-- `Heisenberg n R` is a finitely generated `R`-module. -/
instance instModuleFinite (n : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (Heisenberg n R) :=
  Module.Finite.equiv (equivFun n R).symm

/-- The rank of the `(2n + 1)`-dimensional Heisenberg Lie algebra over a commutative ring
satisfying the strong rank condition is `2 * n + 1`. -/
@[simp]
theorem finrank_eq (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    Module.finrank R (Heisenberg n R) = 2 * n + 1 := by
  rw [Module.finrank_eq_card_basis (basis n R)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
  omega

end BasisAndRank

section BracketLaws

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The defining bracket relation `⁅x_i, y_j⁆ = δ_{ij} z`. -/
@[simp]
theorem lie_xGen_yGen (i j : Fin n) :
    ⁅(xGen i : Heisenberg n R), (yGen j : Heisenberg n R)⁆ =
      if i = j then (zGen : Heisenberg n R) else 0 := by
  rw [xGen_def, yGen_def, lie_of]
  by_cases hij : i = j
  · subst hij
    simp [zGen_def, Pi.single_apply]
  · simp only [hij, ↓reduceIte]
    rw [← of_zero]
    congr 1
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [Pi.single_apply]
    split_ifs with h₁ h₂
    · exact absurd (h₁.symm.trans h₂) hij
    · simp
    · simp
    · simp

/-- Skew-symmetric companion `⁅y_i, x_j⁆ = -δ_{ij} z`. -/
@[simp]
theorem lie_yGen_xGen (i j : Fin n) :
    ⁅(yGen i : Heisenberg n R), (xGen j : Heisenberg n R)⁆ =
      if i = j then -(zGen : Heisenberg n R) else 0 := by
  rw [← lie_skew, lie_xGen_yGen]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- All `x_i` generators commute pairwise: `⁅x_i, x_j⁆ = 0`. -/
@[simp]
theorem lie_xGen_xGen (i j : Fin n) :
    ⁅(xGen i : Heisenberg n R), (xGen j : Heisenberg n R)⁆ = 0 := by
  simp [xGen_def]

/-- All `y_i` generators commute pairwise: `⁅y_i, y_j⁆ = 0`. -/
@[simp]
theorem lie_yGen_yGen (i j : Fin n) :
    ⁅(yGen i : Heisenberg n R), (yGen j : Heisenberg n R)⁆ = 0 := by
  simp [yGen_def]

/-- The central generator `z` commutes on the left with every element of `Heisenberg n R`. -/
@[simp]
theorem zGen_lie (X : Heisenberg n R) :
    ⁅(zGen : Heisenberg n R), X⁆ = 0 := by
  rw [eq_of X, zGen_def, lie_of]
  simp

/-- The central generator `z` commutes on the right with every element of `Heisenberg n R`. -/
@[simp]
theorem lie_zGen (X : Heisenberg n R) :
    ⁅X, (zGen : Heisenberg n R)⁆ = 0 := by
  rw [← lie_skew, zGen_lie, neg_zero]

/-- An iterated bracket of length three vanishes in `Heisenberg n R`. -/
theorem lie_lie_eq_zero (X Y Z : Heisenberg n R) : ⁅⁅X, Y⁆, Z⁆ = 0 := by
  rw [eq_of X, eq_of Y, lie_of]
  set s : R := ∑ i : Fin n,
    (X.val (Sum.inl ()) (Sum.inr (Sum.inl i)) *
      Y.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())) -
     Y.val (Sum.inl ()) (Sum.inr (Sum.inl i)) *
      X.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr ())))
  have hmem : of 0 0 s = s • (zGen : Heisenberg n R) := by
    simp [zGen_def]
  rw [hmem, smul_lie, zGen_lie, smul_zero]

/-- Right-nested simp-normal form of `lie_lie_eq_zero`. -/
@[simp]
theorem lie_lie_eq_zero' (X Y Z : Heisenberg n R) : ⁅X, ⁅Y, Z⁆⁆ = 0 := by
  rw [← lie_skew, lie_lie_eq_zero, neg_zero]

end BracketLaws

section OneDimEquiv

/-- Canonical index equivalence `Unit ⊕ Fin 1 ⊕ Unit ≃ Fin 3` identifying the `(1 + 1 + 1)`
block indices of `Heisenberg 1 R` with `Fin 3`. -/
def oneIdxEquiv : Unit ⊕ Fin 1 ⊕ Unit ≃ Fin 3 where
  toFun
    | Sum.inl () => 0
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr ()) => 2
  invFun
    | 0 => Sum.inl ()
    | 1 => Sum.inr (Sum.inl 0)
    | 2 => Sum.inr (Sum.inr ())
  left_inv x := by
    rcases x with ⟨⟩ | i | ⟨⟩
    · rfl
    · simp [Fin.eq_zero i]
    · rfl
  right_inv k := by fin_cases k <;> rfl

private lemma reindex_mem_tauCeti_heisenberg {R : Type*} [CommRing R]
    {M : Matrix (Unit ⊕ Fin 1 ⊕ Unit) (Unit ⊕ Fin 1 ⊕ Unit) R}
    (hM : M ∈ Heisenberg 1 R) :
    Matrix.reindexLieEquiv oneIdxEquiv M ∈ TauCeti.heisenberg R := by
  rw [TauCeti.mem_strictUpperTriangular_iff]
  intro a b hba
  rw [Matrix.reindexLieEquiv_apply, Matrix.reindex_apply]
  fin_cases a <;> fin_cases b <;>
    simp_all [oneIdxEquiv, mem_heisenberg_iff]

private lemma reindex_symm_mem_heisenberg {R : Type*} [CommRing R]
    {A : Matrix (Fin 3) (Fin 3) R} (hA : A ∈ TauCeti.heisenberg R) :
    (Matrix.reindexLieEquiv oneIdxEquiv).symm A ∈ Heisenberg 1 R := by
  have hA' := TauCeti.mem_strictUpperTriangular_iff.mp hA
  rw [mem_heisenberg_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [oneIdxEquiv] using hA' 0 0 le_rfl
  · intro i
    rw [Fin.eq_zero i]
    simpa [oneIdxEquiv] using hA' 1 0 (by decide)
  · intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa [oneIdxEquiv] using hA' 1 1 le_rfl
  · intro b
    rcases b with ⟨⟩ | j | ⟨⟩
    · simpa [oneIdxEquiv] using hA' 2 0 (by decide)
    · rw [Fin.eq_zero j]
      simpa [oneIdxEquiv] using hA' 2 1 (by decide)
    · simpa [oneIdxEquiv] using hA' 2 2 le_rfl

/-- Explicit Lie algebra isomorphism `Heisenberg 1 R ≃ₗ⁅R⁆ TauCeti.heisenberg R` identifying the
`n = 1` Heisenberg Lie algebra with the `3 × 3` strictly upper triangular matrices of `TauCeti`. -/
def oneEquivTauCeti {R : Type*} [CommRing R] :
    Heisenberg 1 R ≃ₗ⁅R⁆ TauCeti.heisenberg R where
  toFun X :=
    ⟨Matrix.reindexLieEquiv oneIdxEquiv X.val,
      reindex_mem_tauCeti_heisenberg X.property⟩
  map_add' X Y := Subtype.ext (map_add (Matrix.reindexLieEquiv oneIdxEquiv) X.val Y.val)
  map_smul' r X := Subtype.ext (map_smul (Matrix.reindexLieEquiv oneIdxEquiv) r X.val)
  map_lie' {X Y} := Subtype.ext
    (LieEquiv.map_lie (Matrix.reindexLieEquiv oneIdxEquiv) X.val Y.val)
  invFun A :=
    ⟨(Matrix.reindexLieEquiv oneIdxEquiv).symm A.val,
      reindex_symm_mem_heisenberg A.property⟩
  left_inv X := Subtype.ext ((Matrix.reindexLieEquiv oneIdxEquiv).symm_apply_apply X.val)
  right_inv A := Subtype.ext ((Matrix.reindexLieEquiv oneIdxEquiv).apply_symm_apply A.val)

@[simp]
theorem oneEquivTauCeti_apply {R : Type*} [CommRing R] (X : Heisenberg 1 R) :
    (oneEquivTauCeti X : Matrix (Fin 3) (Fin 3) R) =
      Matrix.reindexLieEquiv oneIdxEquiv X.val := by
  rfl

@[simp]
theorem oneEquivTauCeti_symm_apply {R : Type*} [CommRing R] (A : TauCeti.heisenberg R) :
    ((oneEquivTauCeti.symm A : Heisenberg 1 R) :
      Matrix (Unit ⊕ Fin 1 ⊕ Unit) (Unit ⊕ Fin 1 ⊕ Unit) R) =
      (Matrix.reindexLieEquiv oneIdxEquiv).symm A.val := by
  rfl

@[simp]
theorem oneEquivTauCeti_xGen {R : Type*} [CommRing R] :
    (oneEquivTauCeti (xGen 0 : Heisenberg 1 R) : TauCeti.heisenberg R) =
      TauCeti.heisenbergX R := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [oneEquivTauCeti_apply, TauCeti.coe_heisenbergX, Matrix.reindexLieEquiv_apply,
    Matrix.reindex_apply]
  fin_cases a <;> fin_cases b <;>
    simp [oneIdxEquiv]

@[simp]
theorem oneEquivTauCeti_yGen {R : Type*} [CommRing R] :
    (oneEquivTauCeti (yGen 0 : Heisenberg 1 R) : TauCeti.heisenberg R) =
      TauCeti.heisenbergY R := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [oneEquivTauCeti_apply, TauCeti.coe_heisenbergY, Matrix.reindexLieEquiv_apply,
    Matrix.reindex_apply]
  fin_cases a <;> fin_cases b <;>
    simp [oneIdxEquiv]

@[simp]
theorem oneEquivTauCeti_zGen {R : Type*} [CommRing R] :
    (oneEquivTauCeti (zGen : Heisenberg 1 R) : TauCeti.heisenberg R) =
      TauCeti.heisenbergZ R := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [oneEquivTauCeti_apply, TauCeti.coe_heisenbergZ, Matrix.reindexLieEquiv_apply,
    Matrix.reindex_apply]
  fin_cases a <;> fin_cases b <;>
    simp [oneIdxEquiv]

@[simp]
theorem oneEquivTauCeti_symm_heisenbergX {R : Type*} [CommRing R] :
    (oneEquivTauCeti.symm (TauCeti.heisenbergX R) : Heisenberg 1 R) = xGen 0 := by
  rw [LieEquiv.symm_apply_eq, oneEquivTauCeti_xGen]

@[simp]
theorem oneEquivTauCeti_symm_heisenbergY {R : Type*} [CommRing R] :
    (oneEquivTauCeti.symm (TauCeti.heisenbergY R) : Heisenberg 1 R) = yGen 0 := by
  rw [LieEquiv.symm_apply_eq, oneEquivTauCeti_yGen]

@[simp]
theorem oneEquivTauCeti_symm_heisenbergZ {R : Type*} [CommRing R] :
    (oneEquivTauCeti.symm (TauCeti.heisenbergZ R) : Heisenberg 1 R) = zGen := by
  rw [LieEquiv.symm_apply_eq, oneEquivTauCeti_zGen]

end OneDimEquiv

end Heisenberg

end LieAlgebra
