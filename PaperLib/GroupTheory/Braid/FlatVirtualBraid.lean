module

public import PaperLib.GroupTheory.Braid.VirtualBraid.Basic
public import PaperLib.GroupTheory.Braid.FlatBraid

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Flat Virtual Braid Groups: Presentation, Homomorphisms, and Non-Degeneracy

This module defines the $n$-strand flat virtual braid group $FVB_n$ by its presentation in terms
of involutive flat crossings $\sigma_i$ and involutive virtual crossings $\rho_i$ subject to the
flat braid relations, the virtual symmetric relations, and the mixed detour relations. It
establishes the universal property and generator induction principle of $FVB_n$, constructs the
canonical comparison homomorphisms connecting $VB_n$, $FB_n$, $FVB_n$, and $\mathfrak{S}_n$
(including the flattening quotient `ofVirtualBraid`, the flat inclusion `ofFlatBraid`, the
strand-permutation homomorphism `permHom`, the virtual projection `virtPermHom` sending
$\sigma_i \mapsto 1$ and $\rho_i \mapsto s_i$, and the virtual symmetric section `ofPerm`),
defines the pure flat virtual braid subgroup `pureSubgroup n` and virtual pure kernel
`virtPureSubgroup n` together with the semidirect product decompositions `semidirectEquiv n`
and `virtSemidirectEquiv n`, and proves injectivity of `ofFlatBraid` and `ofPerm` as well as
nontriviality, exact order $2$, and mutual distinctness of all flat and virtual generators.

## Main declarations

`PaperLib.Braid.FlatVirtualBraidGen`, `PaperLib.Braid.FlatVirtualBraidGroup.relSet`,
`PaperLib.Braid.FlatVirtualBraidGroup.relNormal`, `PaperLib.Braid.FlatVirtualBraidGroup`,
`PaperLib.Braid.FlatVirtualBraidGroup.mk`, `PaperLib.Braid.FlatVirtualBraidGroup.sigma`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho`,
`PaperLib.Braid.FlatVirtualBraidGroup.gen_induction_on`,
`PaperLib.Braid.FlatVirtualBraidGroup.lift`, `PaperLib.Braid.FlatVirtualBraidGroup.hom_ext`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_mul_self`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_inv`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_mul_sigma_comm`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_braid`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho_mul_self`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho_inv`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho_mul_rho_comm`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho_braid`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_mul_rho_comm`,
`PaperLib.Braid.FlatVirtualBraidGroup.mixed_rel`,
`PaperLib.Braid.FlatVirtualBraidGroup.mixed_rel_rev`,
`PaperLib.Braid.FlatVirtualBraidGroup.mixed_rel_symm`,
`PaperLib.Braid.FlatVirtualBraidGroup.subsingleton_zero`,
`PaperLib.Braid.FlatVirtualBraidGroup.subsingleton_one`,
`PaperLib.Braid.FlatVirtualBraidGroup.ofVirtualBraid`,
`PaperLib.Braid.FlatVirtualBraidGroup.ofVirtualBraid_surjective`,
`PaperLib.Braid.FlatVirtualBraidGroup.ofFlatBraid`,
`PaperLib.Braid.FlatVirtualBraidGroup.ofFlatBraid_injective`,
`PaperLib.Braid.FlatVirtualBraidGroup.permHom`,
`PaperLib.Braid.FlatVirtualBraidGroup.permHom_surjective`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtPermHom`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtPermHom_surjective`,
`PaperLib.Braid.FlatVirtualBraidGroup.ofPerm`,
`PaperLib.Braid.FlatVirtualBraidGroup.ofPerm_injective`,
`PaperLib.Braid.FlatVirtualBraidGroup.pureSubgroup`,
`PaperLib.Braid.FlatVirtualBraidGroup.instNormalPureSubgroup`,
`PaperLib.Braid.FlatVirtualBraidGroup.permConjAct`,
`PaperLib.Braid.FlatVirtualBraidGroup.coe_permConjAct_apply`,
`PaperLib.Braid.FlatVirtualBraidGroup.semidirectEquiv`,
`PaperLib.Braid.FlatVirtualBraidGroup.semidirectEquiv_apply`,
`PaperLib.Braid.FlatVirtualBraidGroup.semidirectEquiv_symm_apply`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtPureSubgroup`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtPureSubgroup_def`,
`PaperLib.Braid.FlatVirtualBraidGroup.instNormalVirtPureSubgroup`,
`PaperLib.Braid.FlatVirtualBraidGroup.mem_virtPureSubgroup_iff`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtPermConjAct`,
`PaperLib.Braid.FlatVirtualBraidGroup.coe_virtPermConjAct_apply`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtSemidirectEquiv`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtSemidirectEquiv_apply`,
`PaperLib.Braid.FlatVirtualBraidGroup.virtSemidirectEquiv_symm_apply`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_ne_one`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho_ne_one`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_ne_rho`,
`PaperLib.Braid.FlatVirtualBraidGroup.sigma_injective`,
`PaperLib.Braid.FlatVirtualBraidGroup.rho_injective`,
`PaperLib.Braid.FlatVirtualBraidGroup.orderOf_sigma`,
`PaperLib.Braid.FlatVirtualBraidGroup.orderOf_rho`.

## References

- L. H. Kauffman, *Virtual Knot Theory*, European J. Combin. 20 (1999), 663–691,
  doi:10.1006/eujc.1999.0314.
- V. G. Bardakov, P. Bellingeri, and C. Damiani, *Unrestricted virtual braids, fused links and
  other quotients of virtual braid groups*, J. Knot Theory Ramifications 24 (2015), 1550063,
  doi:10.1142/s0218216515500637.
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer (2008),
  doi:10.1007/978-0-387-68548-9.
* Andrey Egorov, *Virtual Braids and Cluster Algebras*, arXiv:2408.12684 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib

open Braid (FlatBraidGroup)

namespace Braid

open TauCeti.BraidGroup
open PaperLib.Group (VirtualBraidGroup)

/-! ### 1. Flat Virtual Braid Group Presentation and Universal Property -/

/-- Generators of the $n$-strand flat virtual braid group: flat crossings `sigma i` and virtual
(permutation) crossings `rho i` for `i : Fin (n - 1)`. -/
inductive FlatVirtualBraidGen (n : ℕ) : Type
  | /-- Flat crossing generator $\sigma_i$. -/
    sigma (i : Fin (n - 1))
  | /-- Virtual (permutation) crossing generator $\rho_i$. -/
    rho (i : Fin (n - 1))
  deriving DecidableEq

namespace FlatVirtualBraidGroup

section Presentation

/-- Defining relator set of the flat virtual braid group $FVB_n$: flat braid relations
($\sigma_i^2 = 1$, distant commutation, adjacent braid relation), virtual symmetric relations, and
mixed relations $\sigma_i \rho_j = \rho_j \sigma_i$ ($|i - j| \ge 2$) and
$\rho_i \rho_{i+1} \sigma_i = \sigma_{i+1} \rho_i \rho_{i+1}$. -/
def relSet (n : ℕ) : Set (FreeGroup (FlatVirtualBraidGen n)) :=
  let s : Fin (n - 1) → FreeGroup (FlatVirtualBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let r : Fin (n - 1) → FreeGroup (FlatVirtualBraidGen n) := fun i ↦ FreeGroup.of (.rho i)
  { x | (∃ (i : Fin (n - 1)), x = s i * s i) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧ x = s i * s j * (s j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
        (∃ (i : Fin (n - 1)), x = r i * r i) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧ x = r i * r j * (r j * r i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * r j * r i * (r j * r i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          x = s i * r j * (r j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * r j * s i * (s j * r i * r j)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (FlatVirtualBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (FlatVirtualBraidGen n)) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (FlatVirtualBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation
end FlatVirtualBraidGroup

/-- The $n$-strand flat virtual braid group $FVB_n$, defined as the quotient of
`FreeGroup (FlatVirtualBraidGen n)` by `FlatVirtualBraidGroup.relNormal n`. -/
abbrev FlatVirtualBraidGroup (n : ℕ) : Type :=
  FreeGroup (FlatVirtualBraidGen n) ⧸ FlatVirtualBraidGroup.relNormal n

namespace FlatVirtualBraidGroup

section Basic

/-- Canonical quotient homomorphism
`FreeGroup (FlatVirtualBraidGen n) →* FlatVirtualBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (FlatVirtualBraidGen n) →* FlatVirtualBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (FlatVirtualBraidGen n)` vanishes in `FlatVirtualBraidGroup n` iff it
lies in `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (FlatVirtualBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `FlatVirtualBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : FlatVirtualBraidGroup n → Prop} (w : FlatVirtualBraidGroup n)
    (h : ∀ x : FreeGroup (FlatVirtualBraidGen n), P (mk n x)) : P w := Quotient.inductionOn w h

/-- The `i`-th flat crossing generator $\sigma_i \in FVB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : FlatVirtualBraidGroup n :=
  mk n (FreeGroup.of (.sigma i))

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The `i`-th virtual (permutation) crossing generator $\rho_i \in FVB_n$. -/
def rho {n : ℕ} (i : Fin (n - 1)) : FlatVirtualBraidGroup n := mk n (FreeGroup.of (.rho i))

/-- Definitional formula for `rho i`. -/
lemma rho_def {n : ℕ} (i : Fin (n - 1)) : rho i = mk n (FreeGroup.of (.rho i)) := (rfl)

/-- Generator induction principle for `FlatVirtualBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : FlatVirtualBraidGroup n → Prop} (w : FlatVirtualBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (FlatVirtualBraidGroup.sigma i))
    (rho : ∀ i : Fin (n - 1), P (FlatVirtualBraidGroup.rho i))
    (mul : ∀ a b : FlatVirtualBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : FlatVirtualBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | rho i => exact rho i
  | inv_of g =>
    rw [map_inv]
    cases g with | sigma i => exact inv _ (sigma i) | rho i => exact inv _ (rho i)
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `FlatVirtualBraidGroup n`: families `fs fr : Fin (n - 1) → G`
satisfying the flat braid, virtual symmetric, and mixed relations induce a unique group
homomorphism `FlatVirtualBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (hss_self : ∀ i : Fin (n - 1), fs i * fs i = 1)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fs i * fs j * fs i = fs j * fs i * fs j)
    (hrr_self : ∀ i : Fin (n - 1), fr i * fr i = 1)
    (hrr_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fr i * fr j = fr j * fr i)
    (hrr_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fr i * fr j * fr i = fr j * fr i * fr j)
    (hsr_comm : ∀ {i j : Fin (n - 1)},
      i.val + 1 < j.val ∨ j.val + 1 < i.val → fs i * fr j = fr j * fs i)
    (hmixed : ∀ {i j : Fin (n - 1)},
      i.val + 1 = j.val → fr i * fr j * fs i = fs j * fr i * fr j) :
    FlatVirtualBraidGroup n →* G :=
  let φ : FreeGroup (FlatVirtualBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .rho i => fr i
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    have hle : relNormal n ≤ φ.ker := by
      rw [relNormal_def]; refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ |
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, FreeGroup.lift_apply_of]
      · exact hss_self i
      · exact mul_inv_eq_one.mpr (hss_comm hij)
      · exact mul_inv_eq_one.mpr (hss_braid hij)
      · exact hrr_self i
      · exact mul_inv_eq_one.mpr (hrr_comm hij)
      · exact mul_inv_eq_one.mpr (hrr_braid hij)
      · exact mul_inv_eq_one.mpr (hsr_comm hij)
      · exact mul_inv_eq_one.mpr (hmixed hij)
    exact hle hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8) (x : FreeGroup (FlatVirtualBraidGen n)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 (mk n x) =
      FreeGroup.lift (fun g ↦ match g with | .sigma i => fs i | .rho i => fr i) x := (rfl)

/-- Evaluating `lift` on a flat generator `sigma i` gives `fs i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Evaluating `lift` on a virtual generator `rho i` gives `fr i`. -/
@[simp, grind =] theorem lift_rho {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 (rho i) = fr i := by
  rw [rho_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `FlatVirtualBraidGroup n` agree if they agree on all `sigma i`
and all `rho i`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : FlatVirtualBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hr : ∀ i : Fin (n - 1), φ (rho i) = ψ (rho i)) : φ = ψ := by
  apply MonoidHom.ext; intro w; induction w using gen_induction_on with
  | one => rw [map_one, map_one] | sigma i => exact hs i | rho i => exact hr i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb] | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (FlatVirtualBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-- Every flat generator `sigma i` is an involution (`sigma i * sigma i = 1`). -/
@[simp, grind =] theorem sigma_mul_self {n : ℕ} (i : Fin (n - 1)) :
    sigma i * sigma i = 1 := by
  rw [sigma_def, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure (Or.inl ⟨i, rfl⟩)

/-- The inverse of a flat generator `sigma i` is `sigma i`. -/
@[simp, grind =] theorem sigma_inv {n : ℕ} (i : Fin (n - 1)) : (sigma i)⁻¹ = sigma i :=
  inv_eq_of_mul_eq_one_right (sigma_mul_self i)

/-- Distant flat crossings commute in `FlatVirtualBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩))).symm)

/-- Adjacent flat crossings satisfy the braid relation in `FlatVirtualBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inr (Or.inl ⟨j, i, hji, rfl⟩)))).symm)

/-- Every virtual generator `rho i` is an involution (`rho i * rho i = 1`). -/
@[simp, grind =] theorem rho_mul_self {n : ℕ} (i : Fin (n - 1)) : rho i * rho i = 1 := by
  rw [rho_def, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))

/-- The inverse of a virtual generator `rho i` is `rho i`. -/
@[simp, grind =] theorem rho_inv {n : ℕ} (i : Fin (n - 1)) : (rho i)⁻¹ = rho i :=
  inv_eq_of_mul_eq_one_right (rho_mul_self i)

/-- Distant virtual crossings commute in `FlatVirtualBraidGroup n`. -/
theorem rho_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : rho i * rho j = rho j * rho i :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩)))))).symm)

/-- Adjacent virtual crossings satisfy the braid relation in `FlatVirtualBraidGroup n`. -/
theorem rho_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * rho i = rho j * rho i * rho j :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hji, rfl⟩))))))).symm)

/-- Distant flat and virtual crossings commute in `FlatVirtualBraidGroup n`. -/
theorem sigma_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * rho j = rho j * sigma i :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))))))

/-- Mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ for `i.1 + 1 = j.1`. -/
theorem mixed_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, h, rfl⟩)))))))

/-- Reversed mixed relation $\rho_j \rho_i \sigma_j = \sigma_i \rho_j \rho_i$ for
`i.1 + 1 = j.1`. -/
theorem mixed_rel_rev {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho j * rho i * sigma j = sigma i * rho j * rho i := by
  calc rho j * rho i * sigma j
      = rho j * rho i * (sigma j * rho i * rho j) * rho j * rho i := by
        simp only [mul_assoc, rho_mul_self, mul_one]
    _ = rho j * rho i * (rho i * rho j * sigma i) * rho j * rho i := by rw [mixed_rel h]
    _ = sigma i * rho j * rho i := by
        calc rho j * rho i * (rho i * rho j * sigma i) * rho j * rho i
            = rho j * (rho i * rho i) * rho j * sigma i * rho j * rho i := by group
          _ = (rho j * rho j) * sigma i * rho j * rho i := by rw [rho_mul_self, mul_one]
          _ = sigma i * rho j * rho i := by rw [rho_mul_self, one_mul]

/-- Symmetric mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ whenever `i` and
`j` are adjacent (`i.1 + 1 = j.1 ∨ j.1 + 1 = i.1`). -/
theorem mixed_rel_symm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  h.elim mixed_rel mixed_rel_rev

private lemma subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (FlatVirtualBraidGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ w : FlatVirtualBraidGroup n, w = 1 := fun w ↦ by
    induction w using gen_induction_on with
    | one => rfl | sigma i => exact absurd i.isLt (by omega)
    | rho i => exact absurd i.isLt (by omega)
    | mul x y hx hy => rw [hx, hy, mul_one] | inv x hx => rw [hx, inv_one]
  rw [h1 a, h1 b]

/-- On zero strands, `FlatVirtualBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (FlatVirtualBraidGroup 0) :=
  subsingleton_of_le_one (by omega)

/-- On one strand, `FlatVirtualBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (FlatVirtualBraidGroup 1) :=
  subsingleton_of_le_one (by omega)

end Basic

/-! ### 2. Canonical Homomorphisms and Pure Flat Virtual Subgroup -/

section Homomorphisms

/-- Flattening quotient homomorphism `VirtualBraidGroup n →* FlatVirtualBraidGroup n` sending
`VirtualBraidGroup.sigma i ↦ sigma i` and `VirtualBraidGroup.rho i ↦ rho i`. -/
def ofVirtualBraid (n : ℕ) : VirtualBraidGroup n →* FlatVirtualBraidGroup n :=
  VirtualBraidGroup.lift sigma rho
    (fun h ↦ sigma_mul_sigma_comm (Or.inl (by omega)))
    (fun h ↦ sigma_braid (Or.inl h))
    rho_mul_self
    (fun h ↦ rho_mul_rho_comm (Or.inl (by omega)))
    (fun h ↦ rho_braid (Or.inl h))
    (fun h ↦ sigma_mul_rho_comm (by omega))
    (fun h ↦ mixed_rel h)

/-- Evaluating `ofVirtualBraid n` on `VirtualBraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofVirtualBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofVirtualBraid n (VirtualBraidGroup.sigma i) = sigma i := by
  rw [ofVirtualBraid, VirtualBraidGroup.lift_sigma]

/-- Evaluating `ofVirtualBraid n` on `VirtualBraidGroup.rho i` gives `rho i`. -/
@[simp, grind =] theorem ofVirtualBraid_rho {n : ℕ} (i : Fin (n - 1)) :
    ofVirtualBraid n (VirtualBraidGroup.rho i) = rho i := by
  rw [ofVirtualBraid, VirtualBraidGroup.lift_rho]

/-- The flattening projection `ofVirtualBraid n : VirtualBraidGroup n →* FlatVirtualBraidGroup n`
is surjective. -/
theorem ofVirtualBraid_surjective (n : ℕ) : Function.Surjective (ofVirtualBraid n) := by
  intro w
  induction w using gen_induction_on with
  | one => exact ⟨1, map_one (ofVirtualBraid n)⟩
  | sigma i => exact ⟨VirtualBraidGroup.sigma i, ofVirtualBraid_sigma i⟩
  | rho i => exact ⟨VirtualBraidGroup.rho i, ofVirtualBraid_rho i⟩
  | mul a b ha hb =>
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, rfl⟩
    exact ⟨x * y, map_mul (ofVirtualBraid n) x y⟩
  | inv a ha =>
    rcases ha with ⟨x, rfl⟩
    exact ⟨x⁻¹, map_inv (ofVirtualBraid n) x⟩

/-- Canonical flat braid inclusion `FlatBraidGroup n →* FlatVirtualBraidGroup n` sending
`FlatBraidGroup.sigma i ↦ sigma i`. -/
def ofFlatBraid (n : ℕ) : FlatBraidGroup n →* FlatVirtualBraidGroup n :=
  FlatBraidGroup.lift sigma sigma_mul_self
    (fun h ↦ sigma_mul_sigma_comm (Or.inl (by omega)))
    (fun h ↦ sigma_braid (Or.inl h))

/-- Evaluating `ofFlatBraid n` on `FlatBraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofFlatBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofFlatBraid n (FlatBraidGroup.sigma i) = sigma i := by
  rw [ofFlatBraid, FlatBraidGroup.lift_sigma]

/-- The flattening maps commute: `ofFlatBraid n ∘ FlatBraidGroup.ofBraid n` equals
`ofVirtualBraid n ∘ VirtualBraidGroup.ofBraid n`. -/
theorem ofFlatBraid_comp_ofBraid (n : ℕ) :
    (ofFlatBraid n).comp (FlatBraidGroup.ofBraid n) =
      (ofVirtualBraid n).comp (VirtualBraidGroup.ofBraid n) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FlatBraidGroup.ofBraid_sigma,
      ofFlatBraid_sigma, VirtualBraidGroup.ofBraid_sigma, ofVirtualBraid_sigma]

/-- Strand-permutation homomorphism `FlatVirtualBraidGroup n →* Equiv.Perm (Fin n)` sending both
`sigma i` and `rho i` to `transposition i`. -/
def permHom (n : ℕ) : FlatVirtualBraidGroup n →* Equiv.Perm (Fin n) :=
  lift transposition transposition
    transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))
    transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))
    (fun h ↦ transposition_mul_transposition_comm (by omega))
    (fun h ↦ transposition_braid (Or.inl h))

/-- Evaluating `permHom n` on `sigma i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = transposition i := by
  rw [permHom, lift_sigma]

/-- Evaluating `permHom n` on `rho i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_rho {n : ℕ} (i : Fin (n - 1)) :
    permHom n (rho i) = transposition i := by
  rw [permHom, lift_rho]

/-- `permHom n` restricts along `ofFlatBraid n` to `FlatBraidGroup.permHom n`. -/
@[simp] theorem permHom_comp_ofFlatBraid (n : ℕ) :
    (permHom n).comp (ofFlatBraid n) = FlatBraidGroup.permHom n :=
  FlatBraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofFlatBraid_sigma, permHom_sigma, FlatBraidGroup.permHom_sigma]

/-- `permHom n` factors through `ofVirtualBraid n` and `VirtualBraidGroup.permHom n`. -/
@[simp] theorem permHom_comp_ofVirtualBraid (n : ℕ) :
    (permHom n).comp (ofVirtualBraid n) = VirtualBraidGroup.permHom n :=
  VirtualBraidGroup.hom_ext (fun i ↦ by simp) (fun i ↦ by simp)

/-- Virtual projection homomorphism `FlatVirtualBraidGroup n →* Equiv.Perm (Fin n)` sending
`sigma i ↦ 1` and `rho i ↦ transposition i`. -/
def virtPermHom (n : ℕ) : FlatVirtualBraidGroup n →* Equiv.Perm (Fin n) :=
  lift (fun _ ↦ 1) transposition
    (fun _ ↦ one_mul 1)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))
    (fun _ ↦ by rw [one_mul, mul_one])
    (fun _ ↦ by simp only [mul_one, one_mul])

/-- Evaluating `virtPermHom n` on `sigma i` gives `1`. -/
@[simp, grind =] theorem virtPermHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    virtPermHom n (sigma i) = 1 := by
  rw [virtPermHom, lift_sigma]

/-- Evaluating `virtPermHom n` on `rho i` gives `transposition i`. -/
@[simp, grind =] theorem virtPermHom_rho {n : ℕ} (i : Fin (n - 1)) :
    virtPermHom n (rho i) = transposition i := by
  rw [virtPermHom, lift_rho]

/-- `virtPermHom n` annihilates the flat braid image `ofFlatBraid n`. -/
@[simp] theorem virtPermHom_comp_ofFlatBraid (n : ℕ) :
    (virtPermHom n).comp (ofFlatBraid n) = 1 :=
  FlatBraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofFlatBraid_sigma, virtPermHom_sigma, MonoidHom.one_apply]

private lemma isLiftable_rho (n : ℕ) : (CoxeterMatrix.A (n - 1)).IsLiftable (rho (n := n)) := by
  intro i j; rcases eq_or_ne i j with rfl | hij; · simp
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [TauCeti.coxeterMatrixA_eq_three hadj]
    calc (rho i * rho j) ^ 3
        = (rho i * rho j * rho i) * (rho j * rho i * rho j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (rho i * rho j * rho i) * (rho i * rho j * rho i) := by rw [rho_braid hadj]
      _ = 1 := by simp only [mul_assoc, ← mul_assoc (rho i) (rho i), rho_mul_self, one_mul,
          ← mul_assoc (rho j) (rho j)]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [TauCeti.coxeterMatrixA_eq_two h2, pow_two, mul_assoc, ← mul_assoc (rho j),
      ← rho_mul_rho_comm h2, mul_assoc, rho_mul_self, mul_one, rho_mul_self]

/-- Canonical virtual symmetric section `Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n` sending
`transposition i ↦ rho i`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* FlatVirtualBraidGroup n :=
  (TauCeti.permCoxeterSystem n).lift ⟨rho, isLiftable_rho n⟩

/-- Evaluating `ofPerm n` on `transposition i` gives `rho i`. -/
@[simp, grind =] theorem ofPerm_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPerm n (transposition i) = rho i := by
  rw [ofPerm, ← TauCeti.permCoxeterSystem_simple i]
  exact CoxeterSystem.lift_apply_simple (TauCeti.permCoxeterSystem n) (isLiftable_rho n) i

/-- `ofPerm n` is a right inverse to `permHom n` as a group homomorphism. -/
@[simp] theorem permHom_comp_ofPerm (n : ℕ) :
    (permHom n).comp (ofPerm n) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      ofPerm_transposition, permHom_rho]

/-- Evaluating `permHom n (ofPerm n π)` returns `π`. -/
@[simp, grind =] theorem permHom_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHom n (ofPerm n π) = π := DFunLike.congr_fun (permHom_comp_ofPerm n) π

/-- `ofPerm n` is a right inverse to `virtPermHom n` as a group homomorphism. -/
@[simp] theorem virtPermHom_comp_ofPerm (n : ℕ) :
    (virtPermHom n).comp (ofPerm n) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      ofPerm_transposition, virtPermHom_rho]

/-- Evaluating `virtPermHom n (ofPerm n π)` returns `π`. -/
@[simp, grind =] theorem virtPermHom_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    virtPermHom n (ofPerm n π) = π := DFunLike.congr_fun (virtPermHom_comp_ofPerm n) π

/-- `ofVirtualBraid n` intertwines `VirtualBraidGroup.ofPerm n` with `ofPerm n`. -/
@[simp] theorem ofVirtualBraid_comp_ofPerm (n : ℕ) :
    (ofVirtualBraid n).comp (VirtualBraidGroup.ofPerm n) = ofPerm n :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple,
      VirtualBraidGroup.ofPerm_transposition, ofVirtualBraid_rho, ofPerm_transposition]

/-- The virtual symmetric embedding `ofPerm n` is injective. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (ofPerm n) :=
  Function.LeftInverse.injective (permHom_ofPerm (n := n))

/-- The strand-permutation homomorphism `permHom n` is surjective. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom n) :=
  Function.RightInverse.surjective (permHom_ofPerm (n := n))

/-- The virtual projection homomorphism `virtPermHom n` is surjective. -/
theorem virtPermHom_surjective (n : ℕ) : Function.Surjective (virtPermHom n) :=
  Function.RightInverse.surjective (virtPermHom_ofPerm (n := n))

/-- The pure flat virtual braid subgroup $FVPB_n = \ker(\pi_n^{FV}) \trianglelefteq FVB_n$. -/
def pureSubgroup (n : ℕ) : Subgroup (FlatVirtualBraidGroup n) := (permHom n).ker

/-- Definitional formula for `pureSubgroup n`. -/
lemma pureSubgroup_def (n : ℕ) : pureSubgroup n = (permHom n).ker := (rfl)

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : FlatVirtualBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

/-- `pureSubgroup n` is normal in `FlatVirtualBraidGroup n`. -/
instance instNormalPureSubgroup (n : ℕ) : (pureSubgroup n).Normal :=
  (permHom n).normal_ker

/-- Conjugation action of `Equiv.Perm (Fin n)` on `pureSubgroup n` via `ofPerm n`. -/
noncomputable def permConjAct (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (pureSubgroup n) where
  toFun π :=
    { toFun := fun p ↦ ⟨ofPerm n π * p.val * (ofPerm n π)⁻¹,
        (instNormalPureSubgroup n).conj_mem p.val p.property (ofPerm n π)⟩
      invFun := fun p ↦ ⟨(ofPerm n π)⁻¹ * p.val * ofPerm n π, by
        simpa only [inv_inv] using
          (instNormalPureSubgroup n).conj_mem p.val p.property (ofPerm n π)⁻¹⟩
      left_inv := fun p ↦ Subtype.ext (by group)
      right_inv := fun p ↦ Subtype.ext (by group)
      map_mul' := fun p q ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦ Subtype.ext (by simp)
  map_mul' := fun π₁ π₂ ↦ MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦
    Subtype.ext <| by
      change ofPerm n (π₁ * π₂) * p.val * (ofPerm n (π₁ * π₂))⁻¹ =
        ofPerm n π₁ * (ofPerm n π₂ * p.val * (ofPerm n π₂)⁻¹) * (ofPerm n π₁)⁻¹
      simp only [map_mul, mul_inv_rev]; group

/-- Evaluation of `permConjAct n` coerced to `FlatVirtualBraidGroup n`. -/
@[simp, grind =] theorem coe_permConjAct_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : pureSubgroup n) :
    (permConjAct n π p : FlatVirtualBraidGroup n) = ofPerm n π * p.val * (ofPerm n π)⁻¹ := (rfl)

/-- Canonical semidirect product isomorphism
`FlatVirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)`. -/
noncomputable def semidirectEquiv (n : ℕ) :
    FlatVirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n) where
  toFun w := ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩
  invFun x := x.left.val * ofPerm n x.right
  left_inv w := by simp
  right_inv x := by
    ext
    · have hp : permHom n (x.left.val * ofPerm n x.right) = x.right := by
        simp [mem_pureSubgroup_iff.mp x.left.property]
      simp [hp]
    · simp [mem_pureSubgroup_iff.mp x.left.property]
  map_mul' a b := by
    ext
    · simp only [map_mul, mul_inv_rev, SemidirectProduct.mul_left, Subgroup.coe_mul,
        coe_permConjAct_apply]
      group
    · simp

/-- Forward evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_apply {n : ℕ} (w : FlatVirtualBraidGroup n) :
    semidirectEquiv n w = ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩ :=
  SemidirectProduct.ext (Subtype.ext (rfl)) (rfl)

/-- Inverse evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_symm_apply {n : ℕ}
    (x : pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)) :
    (semidirectEquiv n).symm x = x.left.val * ofPerm n x.right := (rfl)

/-- The virtual pure kernel subgroup $\ker(\pi_n^{\mathrm{virt}}) \trianglelefteq FVB_n$. -/
def virtPureSubgroup (n : ℕ) : Subgroup (FlatVirtualBraidGroup n) := (virtPermHom n).ker

/-- Definitional formula for `virtPureSubgroup n`. -/
lemma virtPureSubgroup_def (n : ℕ) : virtPureSubgroup n = (virtPermHom n).ker := (rfl)

/-- `virtPureSubgroup n` is normal in `FlatVirtualBraidGroup n`. -/
instance instNormalVirtPureSubgroup (n : ℕ) : (virtPureSubgroup n).Normal :=
  (virtPermHom n).normal_ker

/-- Membership in `virtPureSubgroup n` is triviality of `virtPermHom n`. -/
@[simp, grind =] theorem mem_virtPureSubgroup_iff {n : ℕ} {w : FlatVirtualBraidGroup n} :
    w ∈ virtPureSubgroup n ↔ virtPermHom n w = 1 := MonoidHom.mem_ker

/-- Conjugation action of `Equiv.Perm (Fin n)` on `virtPureSubgroup n` via `ofPerm n`. -/
noncomputable def virtPermConjAct (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (virtPureSubgroup n) where
  toFun π :=
    { toFun := fun p ↦ ⟨ofPerm n π * p.val * (ofPerm n π)⁻¹,
        (instNormalVirtPureSubgroup n).conj_mem p.val p.property (ofPerm n π)⟩
      invFun := fun p ↦ ⟨(ofPerm n π)⁻¹ * p.val * ofPerm n π, by
        simpa only [inv_inv] using
          (instNormalVirtPureSubgroup n).conj_mem p.val p.property (ofPerm n π)⁻¹⟩
      left_inv := fun p ↦ Subtype.ext (by group)
      right_inv := fun p ↦ Subtype.ext (by group)
      map_mul' := fun p q ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦ Subtype.ext (by simp)
  map_mul' := fun π₁ π₂ ↦ MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦
    Subtype.ext <| by
      change ofPerm n (π₁ * π₂) * p.val * (ofPerm n (π₁ * π₂))⁻¹ =
        ofPerm n π₁ * (ofPerm n π₂ * p.val * (ofPerm n π₂)⁻¹) * (ofPerm n π₁)⁻¹
      simp only [map_mul, mul_inv_rev]; group

/-- Evaluation of `virtPermConjAct n` coerced to `FlatVirtualBraidGroup n`. -/
@[simp, grind =] theorem coe_virtPermConjAct_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : virtPureSubgroup n) :
    (virtPermConjAct n π p : FlatVirtualBraidGroup n) =
      ofPerm n π * p.val * (ofPerm n π)⁻¹ := (rfl)

/-- Canonical semidirect product isomorphism
`FlatVirtualBraidGroup n ≃* virtPureSubgroup n ⋊[virtPermConjAct n] Equiv.Perm (Fin n)`. -/
noncomputable def virtSemidirectEquiv (n : ℕ) :
    FlatVirtualBraidGroup n ≃* virtPureSubgroup n ⋊[virtPermConjAct n] Equiv.Perm (Fin n) where
  toFun w := ⟨⟨w * (ofPerm n (virtPermHom n w))⁻¹, by simp⟩, virtPermHom n w⟩
  invFun x := x.left.val * ofPerm n x.right
  left_inv w := by simp
  right_inv x := by
    ext
    · have hp : virtPermHom n (x.left.val * ofPerm n x.right) = x.right := by
        simp [mem_virtPureSubgroup_iff.mp x.left.property]
      simp [hp]
    · simp [mem_virtPureSubgroup_iff.mp x.left.property]
  map_mul' a b := by
    ext
    · simp only [map_mul, mul_inv_rev, SemidirectProduct.mul_left, Subgroup.coe_mul,
        coe_virtPermConjAct_apply]
      group
    · simp

/-- Forward evaluation of `virtSemidirectEquiv n`. -/
@[simp, grind =] theorem virtSemidirectEquiv_apply {n : ℕ} (w : FlatVirtualBraidGroup n) :
    virtSemidirectEquiv n w =
      ⟨⟨w * (ofPerm n (virtPermHom n w))⁻¹, by simp⟩, virtPermHom n w⟩ :=
  SemidirectProduct.ext (Subtype.ext (rfl)) (rfl)

/-- Inverse evaluation of `virtSemidirectEquiv n`. -/
@[simp, grind =] theorem virtSemidirectEquiv_symm_apply {n : ℕ}
    (x : virtPureSubgroup n ⋊[virtPermConjAct n] Equiv.Perm (Fin n)) :
    (virtSemidirectEquiv n).symm x = x.left.val * ofPerm n x.right := (rfl)

end Homomorphisms

/-! ### 3. Non-Degeneracy Witnesses and Flat Inclusion Injectivity -/

section NonDegeneracy

/-- Every flat crossing generator `sigma i` is nontrivial in `FlatVirtualBraidGroup n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := by
  intro h
  have h1 := congrArg (fun b ↦ permHom n b (strand i)) h
  rw [permHom_sigma, map_one, Equiv.Perm.one_apply, transposition_apply_strand] at h1
  exact strand_ne_strandSucc i h1.symm

/-- Every virtual crossing generator `rho i` is nontrivial in `FlatVirtualBraidGroup n`. -/
theorem rho_ne_one {n : ℕ} (i : Fin (n - 1)) : rho i ≠ 1 := by
  intro h
  have h1 := congrArg (fun b ↦ permHom n b (strand i)) h
  rw [permHom_rho, map_one, Equiv.Perm.one_apply, transposition_apply_strand] at h1
  exact strand_ne_strandSucc i h1.symm

/-- Every flat crossing generator `sigma i` has exact order `2` in `FlatVirtualBraidGroup n`. -/
theorem orderOf_sigma {n : ℕ} (i : Fin (n - 1)) : orderOf (sigma i) = 2 :=
  orderOf_eq_prime (by rw [pow_two, sigma_mul_self]) (sigma_ne_one i)

/-- Every virtual crossing generator `rho i` has exact order `2` in `FlatVirtualBraidGroup n`. -/
theorem orderOf_rho {n : ℕ} (i : Fin (n - 1)) : orderOf (rho i) = 2 :=
  orderOf_eq_prime (by rw [pow_two, rho_mul_self]) (rho_ne_one i)

/-- Every flat generator `sigma i` differs from every virtual generator `rho j` in
`FlatVirtualBraidGroup n`, witnessed by `virtPermHom n`. -/
theorem sigma_ne_rho {n : ℕ} (i j : Fin (n - 1)) : sigma i ≠ rho j := by
  intro h
  have h1 := congrArg (fun b ↦ virtPermHom n b (strand j)) h
  rw [virtPermHom_sigma, virtPermHom_rho, Equiv.Perm.one_apply, transposition_apply_strand] at h1
  exact strand_ne_strandSucc j h1

/-- Distinct generator indices give distinct flat crossings `sigma i` in
`FlatVirtualBraidGroup n`. -/
theorem sigma_injective {n : ℕ} : Function.Injective (sigma (n := n)) := by
  intro i j hij
  exact transposition_injective (by simpa only [permHom_sigma] using congrArg (permHom n) hij)

/-- Distinct generator indices give distinct virtual crossings `rho i` in
`FlatVirtualBraidGroup n`. -/
theorem rho_injective {n : ℕ} : Function.Injective (rho (n := n)) := by
  intro i j hij
  exact transposition_injective (by simpa only [permHom_rho] using congrArg (permHom n) hij)

/-- The canonical flat braid inclusion `ofFlatBraid n : FlatBraidGroup n →* FlatVirtualBraidGroup n`
is injective. -/
theorem ofFlatBraid_injective (n : ℕ) : Function.Injective (ofFlatBraid n) := by
  intro x y hxy
  have hperm : FlatBraidGroup.permEquiv n x = FlatBraidGroup.permEquiv n y := by
    simpa only [FlatBraidGroup.permEquiv_apply, ← permHom_comp_ofFlatBraid n,
      MonoidHom.comp_apply] using congrArg (permHom n) hxy
  exact (FlatBraidGroup.permEquiv n).injective hperm

end NonDegeneracy

end FlatVirtualBraidGroup

end Braid

end PaperLib
