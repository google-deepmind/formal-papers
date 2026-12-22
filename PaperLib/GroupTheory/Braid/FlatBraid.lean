module

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Flat Braid Groups and the Type-$A_{n-1}$ Symmetric-Group Isomorphism

This module defines the $n$-strand flat braid group $FB_n$ by its presentation in terms of
involutive crossing generators $\sigma_i$ satisfying $\sigma_i^2 = 1$, distant commutation, and
the adjacent braid relations. It establishes the universal property and generator induction
principle of $FB_n$, constructs the canonical flattening quotient `ofBraid` from
`TauCeti.BraidGroup n` and the strand-permutation homomorphism `permHom`, proves the canonical
type-$A_{n-1}$ Coxeter isomorphism `Braid.FlatBraidGroup n ≃* Equiv.Perm (Fin n)` (`permEquiv`),
and establishes generator non-degeneracy, exact order $2$, injectivity, and non-commutativity of
adjacent generators.

## Main declarations

`Braid.FlatBraidGroup.relSet`, `Braid.FlatBraidGroup.relNormal`, `Braid.FlatBraidGroup`,
`Braid.FlatBraidGroup.mk`, `Braid.FlatBraidGroup.sigma`, `Braid.FlatBraidGroup.gen_induction_on`,
`Braid.FlatBraidGroup.lift`, `Braid.FlatBraidGroup.hom_ext`,
`Braid.FlatBraidGroup.sigma_mul_self`, `Braid.FlatBraidGroup.sigma_inv`,
`Braid.FlatBraidGroup.sigma_mul_sigma_comm`, `Braid.FlatBraidGroup.sigma_braid`,
`Braid.FlatBraidGroup.subsingleton_zero`, `Braid.FlatBraidGroup.subsingleton_one`,
`Braid.FlatBraidGroup.ofBraid`, `Braid.FlatBraidGroup.ofBraid_surjective`,
`Braid.FlatBraidGroup.permHom`, `Braid.FlatBraidGroup.permHom_surjective`,
`Braid.FlatBraidGroup.ofPerm`, `Braid.FlatBraidGroup.permEquiv`,
`Braid.FlatBraidGroup.sigma_ne_one`, `Braid.FlatBraidGroup.orderOf_sigma`,
`Braid.FlatBraidGroup.sigma_injective`, `Braid.FlatBraidGroup.not_commute_sigma`.

## References

* Andrey Egorov, *Virtual Braids and Cluster Algebras*, arXiv:2408.12684 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Braid

open TauCeti.BraidGroup

namespace FlatBraidGroup

/-! ### 1. Flat Braid Group Presentation and Universal Property -/

section Presentation

/-- Defining relator set of the flat braid group $FB_n$: flat involution relations
$\sigma_i^2 = 1$, distant commutation $\sigma_i \sigma_j = \sigma_j \sigma_i$ ($|i - j| \ge 2$),
and adjacent braid relations
$\sigma_i \sigma_{i+1} \sigma_i = \sigma_{i+1} \sigma_i \sigma_{i+1}$. -/
def relSet (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  { x | (∃ (i : Fin (n - 1)), x = FreeGroup.of i * FreeGroup.of i) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧
          x = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧
          x = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
            (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (Fin (n - 1))`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (Fin (n - 1))) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (Fin (n - 1))`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation
end FlatBraidGroup

/-- The $n$-strand flat braid group $FB_n$, defined as the quotient of `FreeGroup (Fin (n - 1))`
by `FlatBraidGroup.relNormal n`. -/
abbrev FlatBraidGroup (n : ℕ) : Type :=
  FreeGroup (Fin (n - 1)) ⧸ FlatBraidGroup.relNormal n

namespace FlatBraidGroup

section Basic

/-- Canonical quotient homomorphism `FreeGroup (Fin (n - 1)) →* FlatBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (Fin (n - 1)) →* FlatBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (Fin (n - 1))` vanishes in `FlatBraidGroup n` iff it lies in
`relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (Fin (n - 1))} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `FlatBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : FlatBraidGroup n → Prop} (w : FlatBraidGroup n)
    (h : ∀ x : FreeGroup (Fin (n - 1)), P (mk n x)) : P w := Quotient.inductionOn w h

/-- The `i`-th flat braid generator $\sigma_i \in FB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : FlatBraidGroup n := mk n (FreeGroup.of i)

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of i) := (rfl)

/-- Generator induction principle for `FlatBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : FlatBraidGroup n → Prop} (w : FlatBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (FlatBraidGroup.sigma i))
    (mul : ∀ a b : FlatBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : FlatBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of i => exact sigma i
  | inv_of i => rw [map_inv]; exact inv _ (sigma i)
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `FlatBraidGroup n`: a family `f : Fin (n - 1) → G` satisfying the flat
involution, distant commutation, and adjacent braid relations induces a unique group homomorphism
`FlatBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (h_self : ∀ i : Fin (n - 1), f i * f i = 1)
    (h_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → f i * f j = f j * f i)
    (h_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    FlatBraidGroup n →* G :=
  let φ : FreeGroup (Fin (n - 1)) →* G := FreeGroup.lift f
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    have hle : relNormal n ≤ φ.ker := by
      rw [relNormal_def]; refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, FreeGroup.lift_apply_of]
      · exact h_self i
      · exact mul_inv_eq_one.mpr (h_comm hij)
      · exact mul_inv_eq_one.mpr (h_braid hij)
    exact hle hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (h1 h2 h3) (x : FreeGroup (Fin (n - 1))) :
    lift f h1 h2 h3 (mk n x) = FreeGroup.lift f x := (rfl)

/-- Evaluating `lift` on a flat generator `sigma i` gives `f i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (h1 h2 h3) (i : Fin (n - 1)) :
    lift f h1 h2 h3 (sigma i) = f i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `FlatBraidGroup n` agree if they agree on all `sigma i`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : FlatBraidGroup n →* G}
    (h : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i)) : φ = ψ := by
  apply MonoidHom.ext; intro w; induction w using gen_induction_on with
  | one => rw [map_one, map_one]
  | sigma i => exact h i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (Fin (n - 1))}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-- Every flat braid generator `sigma i` is an involution (`sigma i * sigma i = 1`). -/
@[simp, grind =] theorem sigma_mul_self {n : ℕ} (i : Fin (n - 1)) :
    sigma i * sigma i = 1 := by
  rw [sigma_def, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure (Or.inl ⟨i, rfl⟩)

/-- The inverse of a flat braid generator `sigma i` is `sigma i`. -/
@[simp, grind =] theorem sigma_inv {n : ℕ} (i : Fin (n - 1)) : (sigma i)⁻¹ = sigma i :=
  inv_eq_of_mul_eq_one_right (sigma_mul_self i)

/-- Distant flat crossings commute in `FlatBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩))).symm)

/-- Adjacent flat crossings satisfy the braid relation in `FlatBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inr ⟨i, j, hij, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inr ⟨j, i, hji, rfl⟩))).symm)

private lemma subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (FlatBraidGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ w : FlatBraidGroup n, w = 1 := fun w ↦ by
    induction w using gen_induction_on with
    | one => rfl
    | sigma i => exact absurd i.isLt (by omega)
    | mul x y hx hy => rw [hx, hy, mul_one]
    | inv x hx => rw [hx, inv_one]
  rw [h1 a, h1 b]

/-- On zero strands, `FlatBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (FlatBraidGroup 0) := subsingleton_of_le_one (by omega)

/-- On one strand, `FlatBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (FlatBraidGroup 1) := subsingleton_of_le_one (by omega)

end Basic

/-! ### 2. Canonical Homomorphisms and Symmetric-Group Isomorphism -/

section Homomorphisms

/-- Canonical quotient homomorphism `TauCeti.BraidGroup n →* FlatBraidGroup n` sending
`TauCeti.BraidGroup.sigma i ↦ FlatBraidGroup.sigma i`. -/
def ofBraid (n : ℕ) : TauCeti.BraidGroup n →* FlatBraidGroup n :=
  TauCeti.BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- Evaluating `ofBraid n` on `TauCeti.BraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofBraid, TauCeti.BraidGroup.lift_sigma]

/-- The flattening quotient `ofBraid n : TauCeti.BraidGroup n →* FlatBraidGroup n` is
surjective. -/
theorem ofBraid_surjective (n : ℕ) : Function.Surjective (ofBraid n) := by
  intro w
  induction w using gen_induction_on with
  | one => exact ⟨1, map_one (ofBraid n)⟩
  | sigma i => exact ⟨TauCeti.BraidGroup.sigma i, ofBraid_sigma i⟩
  | mul a b ha hb =>
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, rfl⟩
    exact ⟨x * y, map_mul (ofBraid n) x y⟩
  | inv a ha =>
    rcases ha with ⟨x, rfl⟩
    exact ⟨x⁻¹, map_inv (ofBraid n) x⟩

/-- Strand-permutation homomorphism `FlatBraidGroup n →* Equiv.Perm (Fin n)` sending
`sigma i` to `transposition i`. -/
def permHom (n : ℕ) : FlatBraidGroup n →* Equiv.Perm (Fin n) :=
  lift transposition transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))

/-- Evaluating `permHom n` on `sigma i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = transposition i := by
  rw [permHom, lift_sigma]

/-- `permHom n` restricts along `ofBraid n` to `TauCeti.BraidGroup.permHom n`. -/
@[simp] theorem permHom_comp_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = TauCeti.BraidGroup.permHom n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, permHom_sigma, TauCeti.BraidGroup.permHom_sigma]

private lemma isLiftable_sigma (n : ℕ) : (CoxeterMatrix.A (n - 1)).IsLiftable (sigma (n := n)) := by
  intro i j; rcases eq_or_ne i j with rfl | hij; · simp
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [TauCeti.coxeterMatrixA_eq_three hadj]
    calc (sigma i * sigma j) ^ 3
        = (sigma i * sigma j * sigma i) * (sigma j * sigma i * sigma j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (sigma i * sigma j * sigma i) * (sigma i * sigma j * sigma i) := by
          rw [sigma_braid hadj]
      _ = 1 := by
          simp only [mul_assoc, ← mul_assoc (sigma i) (sigma i), sigma_mul_self, one_mul,
            ← mul_assoc (sigma j) (sigma j)]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [TauCeti.coxeterMatrixA_eq_two h2, pow_two, mul_assoc, ← mul_assoc (sigma j),
      ← sigma_mul_sigma_comm h2, mul_assoc, sigma_mul_self, mul_one, sigma_mul_self]

/-- Inverse Coxeter homomorphism `Equiv.Perm (Fin n) →* FlatBraidGroup n` sending
`transposition i ↦ sigma i`, constructed via the type-$A_{n-1}$ Coxeter presentation of
`Equiv.Perm (Fin n)`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* FlatBraidGroup n :=
  (TauCeti.permCoxeterSystem n).lift ⟨sigma, isLiftable_sigma n⟩

/-- Evaluating `ofPerm n` on `transposition i` gives `sigma i`. -/
@[simp, grind =] theorem ofPerm_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPerm n (transposition i) = sigma i := by
  rw [ofPerm, ← TauCeti.permCoxeterSystem_simple i]
  exact CoxeterSystem.lift_apply_simple (TauCeti.permCoxeterSystem n) (isLiftable_sigma n) i

/-- `ofPerm n` is a right inverse to `permHom n` as a group homomorphism. -/
@[simp] theorem permHom_comp_ofPerm (n : ℕ) :
    (permHom n).comp (ofPerm n) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      ofPerm_transposition, permHom_sigma]

/-- Evaluating `permHom n (ofPerm n π)` returns `π`. -/
@[simp, grind =] theorem permHom_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHom n (ofPerm n π) = π := DFunLike.congr_fun (permHom_comp_ofPerm n) π

/-- `ofPerm n` is a left inverse to `permHom n` as a group homomorphism. -/
@[simp] theorem ofPerm_comp_permHom (n : ℕ) :
    (ofPerm n).comp (permHom n) = MonoidHom.id (FlatBraidGroup n) :=
  hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, permHom_sigma, ofPerm_transposition]

/-- Evaluating `ofPerm n (permHom n w)` returns `w`. -/
@[simp, grind =] theorem ofPerm_permHom {n : ℕ} (w : FlatBraidGroup n) :
    ofPerm n (permHom n w) = w := DFunLike.congr_fun (ofPerm_comp_permHom n) w

/-- The strand-permutation homomorphism `permHom n : FlatBraidGroup n →* Equiv.Perm (Fin n)` is
surjective. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom n) :=
  Function.RightInverse.surjective (permHom_ofPerm (n := n))

/-- Canonical group isomorphism `FlatBraidGroup n ≃* Equiv.Perm (Fin n)` sending
`sigma i ↦ transposition i`, with inverse `ofPerm n`. -/
noncomputable def permEquiv (n : ℕ) : FlatBraidGroup n ≃* Equiv.Perm (Fin n) where
  toFun := permHom n
  invFun := ofPerm n
  left_inv := ofPerm_permHom
  right_inv := permHom_ofPerm
  map_mul' := map_mul (permHom n)

/-- Applying `permEquiv n` agrees with `permHom n`. -/
@[simp, grind =] theorem permEquiv_apply {n : ℕ} (w : FlatBraidGroup n) :
    permEquiv n w = permHom n w := (rfl)

/-- Applying `(permEquiv n).symm` agrees with `ofPerm n`. -/
@[simp, grind =] theorem permEquiv_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permEquiv n).symm π = ofPerm n π := (rfl)

end Homomorphisms

/-! ### 3. Non-Degeneracy Witnesses -/

section NonDegeneracy

/-- Every flat generator `sigma i` is nontrivial in `FlatBraidGroup n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have h1 := congrArg (fun b ↦ permHom n b (strand i)) h
  rw [permHom_sigma, map_one, Equiv.Perm.one_apply, transposition_apply_strand] at h1
  exact strand_ne_strandSucc i h1.symm

/-- Every flat generator `sigma i` has exact order `2` in `FlatBraidGroup n`. -/
theorem orderOf_sigma {n : ℕ} (i : Fin (n - 1)) : orderOf (sigma i) = 2 :=
  orderOf_eq_prime (by rw [pow_two, sigma_mul_self]) (sigma_ne_one i)

/-- Distinct generator indices give distinct flat crossings `sigma i` in `FlatBraidGroup n`. -/
theorem sigma_injective {n : ℕ} : Function.Injective (sigma (n := n)) := by
  intro i j hij
  exact transposition_injective (by simpa only [permHom_sigma] using congrArg (permHom n) hij)

/-- Adjacent flat generators `sigma i` and `sigma j` (`i.1 + 1 = j.1`) do not commute in
`FlatBraidGroup n`. -/
theorem not_commute_sigma {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    ¬ Commute (sigma i) (sigma j) := by
  intro hcomm
  have hij : i ≠ j := fun hij ↦ by
    have := congrArg Fin.val hij
    omega
  have hji := strand_eq_strandSucc_of_succ h
  have h1 := congrArg (permHom n) hcomm.eq
  simp only [map_mul, permHom_sigma, transposition_eq_swap, hji] at h1
  have h2 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (strand i)) h1
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc i)
    (strand_ne_strandSucc_of_succ h), Equiv.swap_apply_left] at h2
  exact strandSucc_ne_strandSucc hij h2

end NonDegeneracy

end FlatBraidGroup

end Braid
