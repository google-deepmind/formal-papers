module

public import PaperLib.GroupTheory.HomotopyBraid.ReducedMagnus
public import PaperLib.GroupTheory.HomotopyBraid.StrandDeletion
public import Mathlib.Algebra.Ring.Aut

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Welded Braid Groups, Pure Welded Generators, and the Welded Artin Representation

This module defines the $n$-strand welded braid group $WB_n$ by its presentation in Graff's
generator convention (classical crossings $\sigma_i$ and virtual crossings $\rho_i$ subject to the
classical braid, virtual symmetric, mixed, and over-commute relations), establishes its split
semidirect structure $WB_n \cong WPB_n \rtimes \mathfrak{S}_n$, develops the pure welded (McCool)
generators $\chi_{i,j}$ with their permutation conjugation law and McCool relations, constructs the
welded Artin representation $WB_n \to \mathrm{Aut}(\mathcal{R}F_n)$ and its intertwined Magnus
algebra representation $WB_n \to \mathrm{Aut}_{\mathrm{Ring}}(\mathcal{A}_n)$ preserving
`topDegSum` and `HasLetter`, and studies the cyclic virtual braid $\lambda_n = \rho_0 \cdots
\rho_{n-2}$ of exact order $n$.

## Main declarations

`WeldedBraidGen`, `WeldedBraidGroup.relSet`, `WeldedBraidGroup.relNormal`, `WeldedBraidGroup`,
`WeldedBraidGroup.mk`, `WeldedBraidGroup.sigma`, `WeldedBraidGroup.rho`, `WeldedBraidGroup.lift`,
`WeldedBraidGroup.hom_ext`, `WeldedBraidGroup.gen_induction_on`,
`WeldedBraidGroup.sigma_mul_sigma_comm`, `WeldedBraidGroup.sigma_braid`,
`WeldedBraidGroup.rho_mul_self`, `WeldedBraidGroup.rho_inv`, `WeldedBraidGroup.rho_mul_rho_comm`,
`WeldedBraidGroup.rho_braid`, `WeldedBraidGroup.sigma_mul_rho_comm`, `WeldedBraidGroup.mixed_rel`,
`WeldedBraidGroup.oc_rel`, `WeldedBraidGroup.subsingleton_zero`,
`WeldedBraidGroup.subsingleton_one`, `WeldedBraidGroup.ofBraid`, `WeldedBraidGroup.permHom`,
`WeldedBraidGroup.ofPerm`, `WeldedBraidGroup.pureSubgroup`, `WeldedBraidGroup.chi`,
`WeldedBraidGroup.chi_mem_pureSubgroup`, `WeldedBraidGroup.chi_adjacent_lt`,
`WeldedBraidGroup.chi_adjacent_gt`, `WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv`,
`WeldedBraidGroup.rho_mul_chi_mul_rho`, `WeldedBraidGroup.commute_chi_of_disjoint`,
`WeldedBraidGroup.commute_chi_same_tail`, `WeldedBraidGroup.commute_chi_mul_chi`,
`WeldedBraidGroup.pureSubgroup_eq_closure_chi`, `WeldedBraidGroup.artinRep`,
`WeldedBraidGroup.artinRep_chi`, `WeldedBraidGroup.exists_conj_artinRep_of`,
`WeldedBraidGroup.artinRep_ofBraid_mk`, `WeldedBraidGroup.artinRep_ofBraid_orderedGenProd`,
`WeldedBraidGroup.magnusAut`, `WeldedBraidGroup.magnusAut_magnusHom`,
`WeldedBraidGroup.topDegSum_magnusAut`, `WeldedBraidGroup.topDegSum_magnusHom_artinRep`,
`WeldedBraidGroup.hasLetter_magnusAut`, `WeldedBraidGroup.hasLetter_magnusAut_of_mem_pureSubgroup`,
`WeldedBraidGroup.lambda`, `WeldedBraidGroup.permHom_lambda`, `WeldedBraidGroup.lambda_pow_self`,
`WeldedBraidGroup.orderOf_lambda`, `WeldedBraidGroup.sigma_ne_rho_three`,
`WeldedBraidGroup.chi_ne_one_three`.
* References: Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024)
  (CC BY 4.0). -/

public section

open TauCeti.BraidGroup

/-- Generators of the $n$-strand welded braid group: classical Artin crossings `sigma i` and
virtual (permutation) crossings `rho i` for `i : Fin (n - 1)`. -/
inductive WeldedBraidGen (n : ℕ) : Type
  | /-- Classical braid crossing generator $\sigma_i$. -/
    sigma (i : Fin (n - 1))
  | /-- Virtual (permutation) crossing generator $\rho_i$. -/
    rho (i : Fin (n - 1))
  deriving DecidableEq

namespace WeldedBraidGroup

/-! ### 1. Presentation, Generators, and Universal Property -/

section Presentation

/-- Defining relator set of the welded braid group $WB_n$ in Graff's convention: classical braid
relations, virtual symmetric relations, mixed relations, and the over-commute (OC) relation
$\rho_i \sigma_{i+1} \sigma_i = \sigma_{i+1} \sigma_i \rho_{i+1}$. -/
def relSet (n : ℕ) : Set (FreeGroup (WeldedBraidGen n)) :=
  let s : Fin (n - 1) → FreeGroup (WeldedBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let r : Fin (n - 1) → FreeGroup (WeldedBraidGen n) := fun i ↦ FreeGroup.of (.rho i)
  { x | (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧ x = s i * s j * (s j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
        (∃ (i : Fin (n - 1)), x = r i * r i) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧ x = r i * r j * (r j * r i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * r j * r i * (r j * r i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          x = s i * r j * (r j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * r j * s i * (s j * r i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * s j * s i * (s j * s i * r j)⁻¹) }

/-- Normal closure of `relSet n` in `FreeGroup (WeldedBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (WeldedBraidGen n)) := Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (WeldedBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation
end WeldedBraidGroup

/-- The $n$-strand welded braid group $WB_n$, defined as the quotient of
`FreeGroup (WeldedBraidGen n)` by `WeldedBraidGroup.relNormal n`. -/
abbrev WeldedBraidGroup (n : ℕ) : Type :=
  FreeGroup (WeldedBraidGen n) ⧸ WeldedBraidGroup.relNormal n

namespace WeldedBraidGroup

section Basic

/-- Canonical quotient homomorphism `FreeGroup (WeldedBraidGen n) →* WeldedBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (WeldedBraidGen n) →* WeldedBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (WeldedBraidGen n)` vanishes in `WeldedBraidGroup n` iff it lies
in `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (WeldedBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `WeldedBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : WeldedBraidGroup n → Prop} (w : WeldedBraidGroup n)
    (h : ∀ x : FreeGroup (WeldedBraidGen n), P (mk n x)) : P w := Quotient.inductionOn w h

/-- The `i`-th classical braid generator $\sigma_i \in WB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : WeldedBraidGroup n := mk n (FreeGroup.of (.sigma i))

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The `i`-th virtual (permutation) crossing generator $\rho_i \in WB_n$. -/
def rho {n : ℕ} (i : Fin (n - 1)) : WeldedBraidGroup n := mk n (FreeGroup.of (.rho i))

/-- Definitional formula for `rho i`. -/
lemma rho_def {n : ℕ} (i : Fin (n - 1)) : rho i = mk n (FreeGroup.of (.rho i)) := (rfl)

/-- Generator induction principle for `WeldedBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : WeldedBraidGroup n → Prop} (w : WeldedBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (WeldedBraidGroup.sigma i))
    (rho : ∀ i : Fin (n - 1), P (WeldedBraidGroup.rho i))
    (mul : ∀ a b : WeldedBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : WeldedBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | rho i => exact rho i
  | inv_of g =>
    rw [map_inv]; cases g with | sigma i => exact inv _ (sigma i) | rho i => exact inv _ (rho i)
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `WeldedBraidGroup n`: families `fs fr : Fin (n - 1) → G` satisfying the
classical braid, virtual symmetric, mixed, and over-commute relations induce a unique group
homomorphism `WeldedBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fs i * fs j * fs i = fs j * fs i * fs j)
    (hrr_self : ∀ i : Fin (n - 1), fr i * fr i = 1)
    (hrr_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fr i * fr j = fr j * fr i)
    (hrr_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fr i * fr j * fr i = fr j * fr i * fr j)
    (hsr_comm : ∀ {i j : Fin (n - 1)},
      i.val + 1 < j.val ∨ j.val + 1 < i.val → fs i * fr j = fr j * fs i)
    (hmixed : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fr i * fr j * fs i = fs j * fr i * fr j)
    (hoc : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fr i * fs j * fs i = fs j * fs i * fr j) :
    WeldedBraidGroup n →* G :=
  let φ : FreeGroup (WeldedBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .rho i => fr i
  QuotientGroup.lift (relNormal n) φ fun x hx ↦
    (Subgroup.normalClosure_le_normal fun y hy ↦ by
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ |
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, FreeGroup.lift_apply_of]
      · exact mul_inv_eq_one.mpr (hss_comm hij)
      · exact mul_inv_eq_one.mpr (hss_braid hij)
      · exact hrr_self i
      · exact mul_inv_eq_one.mpr (hrr_comm hij)
      · exact mul_inv_eq_one.mpr (hrr_braid hij)
      · exact mul_inv_eq_one.mpr (hsr_comm hij)
      · exact mul_inv_eq_one.mpr (hmixed hij)
      · exact mul_inv_eq_one.mpr (hoc hij)) hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8) (x : FreeGroup (WeldedBraidGen n)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 (mk n x) =
      FreeGroup.lift (fun g ↦ match g with | .sigma i => fs i | .rho i => fr i) x := (rfl)

/-- Evaluating `lift` on a classical generator `sigma i` gives `fs i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Evaluating `lift` on a virtual generator `rho i` gives `fr i`. -/
@[simp, grind =] theorem lift_rho {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7 h8) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 h8 (rho i) = fr i := by
  rw [rho_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `WeldedBraidGroup n` agree if they agree on all `sigma i` and
all `rho i`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : WeldedBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hr : ∀ i : Fin (n - 1), φ (rho i) = ψ (rho i)) : φ = ψ := by
  apply MonoidHom.ext; intro w; induction w using gen_induction_on with
  | one => rw [map_one, map_one] | sigma i => exact hs i | rho i => exact hr i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb] | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (WeldedBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-- Distant classical crossings commute in `WeldedBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inl ⟨i, j, by omega, rfl⟩))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inl ⟨j, i, by omega, rfl⟩)).symm)

/-- Adjacent classical crossings satisfy the braid relation in `WeldedBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨j, i, hji, rfl⟩))).symm)

/-- Every virtual generator `rho i` is an involution (`rho i * rho i = 1`). -/
@[simp, grind =] theorem rho_mul_self {n : ℕ} (i : Fin (n - 1)) : rho i * rho i = 1 := by
  rw [rho_def, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))

/-- The inverse of a virtual generator `rho i` is `rho i`. -/
@[simp, grind =] theorem rho_inv {n : ℕ} (i : Fin (n - 1)) : (rho i)⁻¹ = rho i :=
  inv_eq_of_mul_eq_one_right (rho_mul_self i)

/-- Distant virtual crossings commute in `WeldedBraidGroup n`. -/
theorem rho_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : rho i * rho j = rho j * rho i :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩))))).symm)

/-- Adjacent virtual crossings satisfy the braid relation in `WeldedBraidGroup n`. -/
theorem rho_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * rho i = rho j * rho i * rho j :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hji, rfl⟩)))))).symm)

/-- Distant classical and virtual crossings commute in `WeldedBraidGroup n`. -/
theorem sigma_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * rho j = rho j * sigma i :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩))))))

/-- Mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ for `i.val + 1 = j.val`. -/
theorem mixed_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, h, rfl⟩)))))))

/-- Over-commute (OC) relation $\rho_i \sigma_j \sigma_i = \sigma_j \sigma_i \rho_j$ in Graff's
convention for `i.val + 1 = j.val`. -/
theorem oc_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * sigma j * sigma i = sigma j * sigma i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, h, rfl⟩)))))))

private lemma subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (WeldedBraidGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ w : WeldedBraidGroup n, w = 1 := fun w ↦ by
    induction w using gen_induction_on with
    | one => rfl | sigma i => cases i; omega | rho i => cases i; omega
    | mul x y hx hy => rw [hx, hy, mul_one] | inv x hx => rw [hx, inv_one]
  rw [h1 a, h1 b]

/-- On zero strands, `WeldedBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (WeldedBraidGroup 0) := subsingleton_of_le_one (by omega)

/-- On one strand, `WeldedBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (WeldedBraidGroup 1) := subsingleton_of_le_one (by omega)

end Basic

/-! ### 2. Canonical Homomorphisms and the Pure Welded Subgroup -/

section Homomorphisms

/-- Canonical homomorphism `TauCeti.BraidGroup n →* WeldedBraidGroup n` sending
`TauCeti.BraidGroup.sigma i ↦ WeldedBraidGroup.sigma i`. -/
def ofBraid (n : ℕ) : TauCeti.BraidGroup n →* WeldedBraidGroup n :=
  TauCeti.BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- Evaluating `ofBraid n` on `TauCeti.BraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofBraid, TauCeti.BraidGroup.lift_sigma]

/-- Strand-permutation homomorphism `WeldedBraidGroup n →* Equiv.Perm (Fin n)` sending both
`sigma i` and `rho i` to `transposition i`. -/
def permHom (n : ℕ) : WeldedBraidGroup n →* Equiv.Perm (Fin n) :=
  lift transposition transposition
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h)) transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))
    (fun h ↦ transposition_mul_transposition_comm (by omega))
    (fun h ↦ transposition_braid (Or.inl h)) (fun h ↦ transposition_braid (Or.inl h))

/-- Evaluating `permHom n` on `sigma i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = transposition i := by rw [permHom, lift_sigma]

/-- Evaluating `permHom n` on `rho i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_rho {n : ℕ} (i : Fin (n - 1)) :
    permHom n (rho i) = transposition i := by rw [permHom, lift_rho]

/-- `permHom n` restricts along `ofBraid n` to the classical braid permutation homomorphism. -/
@[simp] theorem permHom_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = TauCeti.BraidGroup.permHom n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, permHom_sigma, TauCeti.BraidGroup.permHom_sigma]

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

/-- Canonical section `Equiv.Perm (Fin n) →* WeldedBraidGroup n` sending
`transposition i ↦ rho i`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* WeldedBraidGroup n :=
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

/-- The virtual symmetric embedding `ofPerm n` is injective. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (ofPerm n) :=
  Function.LeftInverse.injective (permHom_ofPerm (n := n))

/-- The strand-permutation homomorphism `permHom n` is surjective. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom n) :=
  Function.RightInverse.surjective (permHom_ofPerm (n := n))

/-- The pure welded braid subgroup $WPB_n = \ker(\pi_n^W) \trianglelefteq WB_n$. -/
def pureSubgroup (n : ℕ) : Subgroup (WeldedBraidGroup n) := (permHom n).ker

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : WeldedBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

end Homomorphisms

/-! ### 3. Pure Welded Generators `chi` and McCool Relations -/

section PureGenerators

private def rhoAsc (n a k : ℕ) (hk : a + k ≤ n - 1) : WeldedBraidGroup n :=
  ((List.finRange k).map fun t ↦ rho ⟨a + t.val, by omega⟩).prod

private def rhoDesc (n a k : ℕ) (hk : a + k ≤ n - 1) : WeldedBraidGroup n :=
  ((List.finRange k).reverse.map fun t ↦ rho ⟨a + t.val, by omega⟩).prod

private lemma rhoAsc_zero {n a : ℕ} (ha : a + 0 ≤ n - 1) : rhoAsc n a 0 ha = 1 := rfl

private lemma rhoAsc_eq_of_eq {n a k₁ k₂ : ℕ} (hk₁ : a + k₁ ≤ n - 1) (hk₂ : a + k₂ ≤ n - 1)
    (h : k₁ = k₂) : rhoAsc n a k₁ hk₁ = rhoAsc n a k₂ hk₂ := by subst h; rfl

private lemma rhoAsc_succ_right {n a k : ℕ} (hk : a + (k + 1) ≤ n - 1) :
    rhoAsc n a (k + 1) hk = rhoAsc n a k (by omega) * rho ⟨a + k, by omega⟩ := by
  simp [rhoAsc, List.finRange_succ_last, List.map_map, Function.comp_def]

private lemma rhoAsc_succ_left {n a k : ℕ} (hk : a + (k + 1) ≤ n - 1) :
    rhoAsc n a (k + 1) hk = rho ⟨a, by omega⟩ * rhoAsc n (a + 1) k (by omega) := by
  simp [rhoAsc, List.finRange_succ, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private lemma rhoDesc_eq_inv_rhoAsc {n a k : ℕ} (hk : a + k ≤ n - 1) :
    rhoDesc n a k hk = (rhoAsc n a k hk)⁻¹ := by
  unfold rhoDesc rhoAsc
  have hgen : ∀ l : List (Fin k),
      (l.reverse.map fun t ↦ rho (n := n) ⟨a + t.val, by omega⟩).prod =
        ((l.map fun t ↦ rho (n := n) ⟨a + t.val, by omega⟩).prod)⁻¹ := fun l ↦ by
    induction l with | nil => simp | cons x t ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, List.map_cons, List.prod_cons, mul_inv_rev, ih, rho_inv]
  exact hgen _

/-- Elementary pure welded braid generator $\chi_{i,j} \in WPB_n$ in Graff's convention:
for $i < j$, $\chi_{i,j} = (\rho_i \cdots \rho_{j-2})\,\sigma_{j-1}\,(\rho_{j-1} \cdots \rho_i)$;
for $j < i$, $\chi_{i,j} = (\rho_{i-1} \cdots \rho_j)\,\sigma_j\,(\rho_{j+1} \cdots \rho_{i-1})$. -/
def chi {n : ℕ} (i j : Fin n) (hij : i ≠ j) : WeldedBraidGroup n :=
  if h : i < j then
    rhoAsc n i.val (j.val - 1 - i.val) (by omega) * sigma ⟨j.val - 1, by omega⟩ *
      rhoDesc n i.val (j.val - i.val) (by omega)
  else
    have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    rhoDesc n j.val (i.val - j.val) (by omega) * sigma ⟨j.val, by omega⟩ *
      rhoAsc n (j.val + 1) (i.val - 1 - j.val) (by omega)

/-- Adjacent forward pure welded generator $\chi_{i, i+1} = \sigma_i \rho_i$. -/
theorem chi_adjacent_lt {n : ℕ} (i : Fin (n - 1))
    (h : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩) :
    chi ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ h = sigma i * rho i := by
  have hlt : (⟨i.val, by omega⟩ : Fin n) < ⟨i.val + 1, by omega⟩ := Fin.lt_def.mpr (by simp)
  rw [chi]; simp only [hlt, ↓reduceDIte]
  rw [rhoAsc_eq_of_eq _ (by omega) (show i.val + 1 - 1 - i.val = 0 by omega), rhoAsc_zero, one_mul,
    rhoDesc_eq_inv_rhoAsc, rhoAsc_eq_of_eq _ (by omega) (show i.val + 1 - i.val = 1 by omega),
    rhoAsc_succ_right, rhoAsc_zero, one_mul, rho_inv]; congr 1

/-- Adjacent backward pure welded generator $\chi_{i+1, i} = \rho_i \sigma_i$. -/
theorem chi_adjacent_gt {n : ℕ} (i : Fin (n - 1))
    (h : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩) :
    chi ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ h = rho i * sigma i := by
  have hnot : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) < ⟨i.val, by omega⟩) := by rw [Fin.lt_def]; simp
  rw [chi]; simp only [hnot, ↓reduceDIte]
  rw [rhoAsc_eq_of_eq _ (by omega) (show i.val + 1 - 1 - i.val = 0 by omega), rhoAsc_zero, mul_one,
    rhoDesc_eq_inv_rhoAsc, rhoAsc_eq_of_eq _ (by omega) (show i.val + 1 - i.val = 1 by omega),
    rhoAsc_succ_right, rhoAsc_zero, one_mul, rho_inv]; congr 1

private lemma rhoAsc_eq_ofPerm {n a k : ℕ} (hk : a + k ≤ n - 1) :
    rhoAsc n a k hk = ofPerm n (permHom n (rhoAsc n a k hk)) := by
  unfold rhoAsc; rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1; exact List.map_congr_left fun t _ ↦ by simp [Function.comp_def]

private lemma permHom_rhoAsc_apply_right {n a k : ℕ} (hn : 1 ≤ n) (hk : a + k ≤ n - 1) :
    permHom n (rhoAsc n a k hk) ⟨a + k, by omega⟩ = ⟨a, by omega⟩ := by
  induction k with
  | zero => rw [rhoAsc_zero, map_one, Equiv.Perm.one_apply]; rfl
  | succ k ih =>
    rw [rhoAsc_succ_right hk, map_mul, Equiv.Perm.mul_apply, permHom_rho]
    have ht : transposition (n := n) ⟨a + k, by omega⟩ ⟨a + (k + 1), by omega⟩ =
        ⟨a + k, by omega⟩ := by ext; rw [val_transposition_apply]; simp [Nat.add_assoc]
    rw [ht]; exact ih (by omega)

private lemma permHom_rhoAsc_apply_outside {n a k : ℕ} (hk : a + k ≤ n - 1) {x : Fin n}
    (hx : x.val < a ∨ a + k < x.val) : permHom n (rhoAsc n a k hk) x = x := by
  unfold rhoAsc; rw [map_list_prod, List.map_map]
  have hgen : ∀ l : List (Fin k),
      (l.map fun t ↦ permHom n (rho ⟨a + t.val, by omega⟩)).prod x = x := fun l ↦ by
    induction l with | nil => simp | cons t ts ih =>
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, permHom_rho]
      have ht := t.isLt; ext; rw [val_transposition_apply]; simp only; split_ifs <;> omega
  exact hgen _

private def shiftPermFun {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin (m + 2)) : Fin (m + 2) :=
  if hx : x.val < 2 then x else ⟨(σ ⟨x.val - 2, by omega⟩).val + 2, by omega⟩

private lemma ofPerm_commute_zero_one {n : ℕ} (hn : 2 ≤ n) {τ : Equiv.Perm (Fin n)}
    (h0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩) (h1 : τ ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    Commute (ofPerm n τ) (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsh_inv : ∀ (σ : Equiv.Perm (Fin m)) (x : Fin (m + 2)),
      shiftPermFun σ.symm (shiftPermFun σ x) = x := fun σ x ↦ by
    by_cases hx : x.val < 2
    · simp only [shiftPermFun, hx, ↓reduceDIte]
    · simp only [shiftPermFun, hx, ↓reduceDIte,
        show ¬ ((σ ⟨x.val - 2, by omega⟩).val + 2 < 2) by omega]
      ext; simp only [Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]; omega
  let shift : Equiv.Perm (Fin m) →* Equiv.Perm (Fin (m + 2)) :=
    { toFun := fun σ ↦
        { toFun := shiftPermFun σ, invFun := shiftPermFun σ.symm
          left_inv := hsh_inv σ, right_inv := fun x ↦ by simpa using hsh_inv σ.symm x }
      map_one' := by
        ext x; change (shiftPermFun 1 x).val = x.val; by_cases hx : x.val < 2
        · simp only [shiftPermFun, hx, ↓reduceDIte]
        · simp only [shiftPermFun, hx, ↓reduceDIte, Equiv.Perm.one_apply]; omega
      map_mul' := fun σ₁ σ₂ ↦ by
        ext x; change (shiftPermFun (σ₁ * σ₂) x).val = (shiftPermFun σ₁ (shiftPermFun σ₂ x)).val
        by_cases hx : x.val < 2
        · simp only [shiftPermFun, hx, ↓reduceDIte]
        · simp only [shiftPermFun, hx, ↓reduceDIte,
            show ¬ ((σ₂ ⟨x.val - 2, by omega⟩).val + 2 < 2) by omega, Nat.add_sub_cancel, Fin.eta,
            Equiv.Perm.mul_apply] }
  have hshift_trans : ∀ k : Fin (m - 1),
      shift (transposition k) = transposition (n := m + 2) ⟨k.val + 2, by omega⟩ := fun k ↦ by
    ext x; change (shiftPermFun (transposition k) x).val = _
    rw [val_transposition_apply]; by_cases hx : x.val < 2
    · simp only [shiftPermFun, hx, ↓reduceDIte]; split_ifs <;> omega
    · simp only [shiftPermFun, hx, ↓reduceDIte, val_transposition_apply]; split_ifs <;> omega
  have hge2_of : ∀ (ρ : Equiv.Perm (Fin (m + 2))),
      ρ ⟨0, by omega⟩ = ⟨0, by omega⟩ → ρ ⟨1, by omega⟩ = ⟨1, by omega⟩ →
      ∀ y : Fin m, 2 ≤ (ρ ⟨y.val + 2, by omega⟩).val := fun ρ hρ0 hρ1 y ↦ by
    by_contra hlt; set v := (ρ ⟨y.val + 2, by omega⟩).val
    rcases (by omega : v = 0 ∨ v = 1) with hv | hv
    · have := congrArg Fin.val (ρ.injective ((Fin.ext hv).trans hρ0.symm)); simp at this
    · have := congrArg Fin.val (ρ.injective ((Fin.ext hv).trans hρ1.symm)); simp at this
  have hge2 := hge2_of τ h0 h1
  have hge2s := hge2_of τ.symm ((Equiv.symm_apply_eq τ).mpr h0.symm)
    ((Equiv.symm_apply_eq τ).mpr h1.symm)
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun y ↦ ⟨(τ ⟨y.val + 2, by omega⟩).val - 2,
        by have := y.isLt; have := (τ ⟨y.val + 2, by omega⟩).isLt; omega⟩
      invFun := fun y ↦ ⟨(τ.symm ⟨y.val + 2, by omega⟩).val - 2,
        by have := y.isLt; have := (τ.symm ⟨y.val + 2, by omega⟩).isLt; omega⟩
      left_inv := fun y ↦ by
        ext; simp only [Nat.sub_add_cancel (hge2 y), Fin.eta, Equiv.symm_apply_apply]; omega
      right_inv := fun y ↦ by
        ext; simp only [Nat.sub_add_cancel (hge2s y), Fin.eta, Equiv.apply_symm_apply]; omega }
  have hστ : shift σ = τ := by
    ext x; change (shiftPermFun σ x).val = (τ x).val
    by_cases hx : x.val < 2
    · simp only [shiftPermFun, hx, ↓reduceDIte]
      rcases (by omega : x.val = 0 ∨ x.val = 1) with hv | hv
      · rw [show x = ⟨0, by omega⟩ from Fin.ext hv, h0]
      · rw [show x = ⟨1, by omega⟩ from Fin.ext hv, h1]
    · simp only [shiftPermFun, hx, ↓reduceDIte, σ, Equiv.coe_fn_mk,
        Nat.sub_add_cancel (hge2 ⟨x.val - 2, by omega⟩)]
      exact congrArg (fun z : Fin (m + 2) ↦ (τ z).val) (Fin.ext (by simp; omega))
  obtain ⟨ω, hω⟩ := (TauCeti.permCoxeterSystem m).wordProd_surjective σ
  rw [← hστ, ← hω, TauCeti.permCoxeterSystem_wordProd, map_list_prod, map_list_prod, List.map_map,
    List.map_map]
  clear hω; induction ω with
  | nil => exact Commute.one_left _
  | cons k ks ih =>
    rw [List.map_cons, List.prod_cons]; refine Commute.mul_left ?_ ih
    simp only [Function.comp_apply, hshift_trans, ofPerm_transposition]
    exact (Commute.symm (sigma_mul_rho_comm (Or.inl (by simp)))).mul_right
      (Commute.symm (rho_mul_rho_comm (Or.inl (by simp))))

private lemma adjacent_conj_zero_one {n : ℕ} (a : Fin (n - 1)) :
    ∃ π : Equiv.Perm (Fin n),
      π ⟨0, by have := a.isLt; omega⟩ = ⟨a.val, by have := a.isLt; omega⟩ ∧
      π ⟨1, by have := a.isLt; omega⟩ = ⟨a.val + 1, by have := a.isLt; omega⟩ ∧
      sigma a * rho a =
        ofPerm n π * (sigma ⟨0, by have := a.isLt; omega⟩ * rho ⟨0, by have := a.isLt; omega⟩) *
          (ofPerm n π)⁻¹ := by
  rcases a with ⟨k, hk⟩; induction k with
  | zero => exact ⟨1, rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨π, hπ0, hπ1, hconj⟩ := ih (by omega)
    let rk : Fin (n - 1) := ⟨k, by omega⟩; let rk1 : Fin (n - 1) := ⟨k + 1, hk⟩
    have hadj : (rk : ℕ) + 1 = rk1 := rfl
    refine ⟨transposition rk * transposition rk1 * π, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ0]
      ext; rw [val_transposition_apply, val_transposition_apply]; simp only [rk, rk1]
      split_ifs <;> omega
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ1]
      ext; rw [val_transposition_apply, val_transposition_apply]; simp only [rk, rk1]
      split_ifs <;> omega
    · rw [map_mul, map_mul, ofPerm_transposition, ofPerm_transposition, mul_inv_rev, mul_inv_rev,
        rho_inv, rho_inv]
      have hstep : rho rk * rho rk1 * (sigma rk * rho rk) * (rho rk1 * rho rk) =
          sigma rk1 * rho rk1 := by
        calc rho rk * rho rk1 * (sigma rk * rho rk) * (rho rk1 * rho rk)
            = (rho rk * rho rk1 * sigma rk) * (rho rk * rho rk1 * rho rk) := by group
          _ = (sigma rk1 * rho rk * rho rk1) * (rho rk1 * rho rk * rho rk1) := by
              rw [mixed_rel hadj, rho_braid (Or.inl hadj)]
          _ = sigma rk1 * rho rk * (rho rk1 * rho rk1) * rho rk * rho rk1 := by group
          _ = sigma rk1 * (rho rk * rho rk) * rho rk1 := by rw [rho_mul_self, mul_one]; group
          _ = sigma rk1 * rho rk1 := by rw [rho_mul_self, mul_one]
      rw [← hstep, hconj]; group

private lemma chi_eq_conj_zero_one {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {π : Equiv.Perm (Fin n)} (h0 : π ⟨0, by omega⟩ = i) (h1 : π ⟨1, by omega⟩ = j) :
    chi i j hij =
      ofPerm n π * (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) * (ofPerm n π)⁻¹ := by
  have hn2 : 2 ≤ n := by have := i.isLt; have := j.isLt; have := Fin.val_ne_of_ne hij; omega
  have hex : ∃ τ : Equiv.Perm (Fin n), τ ⟨0, by omega⟩ = i ∧ τ ⟨1, by omega⟩ = j ∧
      chi i j hij =
        ofPerm n τ * (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) * (ofPerm n τ)⁻¹ := by
    by_cases hlt : i < j
    · have hilt : i.val < j.val := Fin.lt_def.mp hlt
      obtain ⟨π', hπ'0, hπ'1, hconj'⟩ := adjacent_conj_zero_one (n := n) ⟨j.val - 1, by omega⟩
      let u := rhoAsc n i.val (j.val - 1 - i.val) (by omega); let σu := permHom n u
      have hu : u = ofPerm n σu := rhoAsc_eq_ofPerm (by omega)
      refine ⟨σu * π', ?_, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, hπ'0, show (⟨j.val - 1, by omega⟩ : Fin n) =
          ⟨i.val + (j.val - 1 - i.val), by omega⟩ from Fin.ext (by simp; omega)]
        exact (permHom_rhoAsc_apply_right (by omega) (by omega)).trans (Fin.ext rfl)
      · rw [Equiv.Perm.mul_apply, hπ'1, show (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j from
          Fin.ext (by simp; omega)]
        exact permHom_rhoAsc_apply_outside (by omega) (Or.inr (by omega))
      · rw [chi]; simp only [hlt, ↓reduceDIte]
        have hd : rhoDesc n i.val (j.val - i.val) (by omega) = rho ⟨j.val - 1, by omega⟩ * u⁻¹ := by
          rw [rhoDesc_eq_inv_rhoAsc, rhoAsc_eq_of_eq (k₂ := (j.val - 1 - i.val) + 1) _ (by omega)
              (by omega), rhoAsc_succ_right (by omega), mul_inv_rev, rho_inv]
          congr 1; congr 1; ext; simp; omega
        rw [hd, show u * sigma ⟨j.val - 1, by omega⟩ * (rho ⟨j.val - 1, by omega⟩ * u⁻¹) =
            u * (sigma ⟨j.val - 1, by omega⟩ * rho ⟨j.val - 1, by omega⟩) * u⁻¹ by group,
          hconj', hu, map_mul, mul_inv_rev]; group
    · have hjlt : j.val < i.val := Fin.lt_def.mp (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
      obtain ⟨π', hπ'0, hπ'1, hconj'⟩ := adjacent_conj_zero_one (n := n) ⟨j.val, by omega⟩
      let v := rhoAsc n (j.val + 1) (i.val - 1 - j.val) (by omega); let σv := permHom n v
      have hv : v = ofPerm n σv := rhoAsc_eq_ofPerm (by omega)
      let sj := transposition (n := n) ⟨j.val, by omega⟩
      refine ⟨σv⁻¹ * sj * π', ?_, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ'0,
          show sj j = ⟨j.val + 1, by omega⟩ by ext; rw [val_transposition_apply]; simp,
          Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        have hieq : i = ⟨j.val + 1 + (i.val - 1 - j.val), by have := i.isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        exact ((congrArg σv hieq).trans (permHom_rhoAsc_apply_right (by omega) (by omega))).symm
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπ'1,
          show sj ⟨j.val + 1, by omega⟩ = j by ext; rw [val_transposition_apply]; simp,
          Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact (permHom_rhoAsc_apply_outside (by omega) (x := j) (Or.inl (by omega))).symm
      · rw [chi]; simp only [hlt, ↓reduceDIte]
        let j' : Fin (n - 1) := ⟨j.val, by omega⟩
        have hd : rhoDesc n j.val (i.val - j.val) (by omega) = v⁻¹ * rho j' := by
          rw [rhoDesc_eq_inv_rhoAsc, rhoAsc_eq_of_eq (k₂ := (i.val - 1 - j.val) + 1) _
              (by have := i.isLt; omega) (by omega), rhoAsc_succ_left _, mul_inv_rev, rho_inv]
        have hrev : rho j' * sigma j' = rho j' * (sigma j' * rho j') * (rho j')⁻¹ := by
          rw [rho_inv]; simp only [mul_assoc, rho_mul_self, mul_one]
        rw [hd, show v⁻¹ * rho j' * sigma j' * v = v⁻¹ * (rho j' * sigma j') * v by group,
          hrev, hconj', hv, map_mul, map_mul, map_inv, ofPerm_transposition, mul_inv_rev,
          mul_inv_rev, inv_inv]; group; rfl
  obtain ⟨τ, hτ0, hτ1, hchi⟩ := hex
  have hcomm : Commute (ofPerm n (τ⁻¹ * π)) (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) :=
    ofPerm_commute_zero_one hn2
      (by rw [Equiv.Perm.mul_apply, h0, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hτ0.symm)
      (by rw [Equiv.Perm.mul_apply, h1, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hτ1.symm)
  have hfac : ofPerm n π = ofPerm n τ * ofPerm n (τ⁻¹ * π) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hchi, hfac, mul_inv_rev]
  calc ofPerm n τ * (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) * (ofPerm n τ)⁻¹
      = ofPerm n τ * (ofPerm n (τ⁻¹ * π) * (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) *
          (ofPerm n (τ⁻¹ * π))⁻¹) * (ofPerm n τ)⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
    _ = ofPerm n τ * ofPerm n (τ⁻¹ * π) * (sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩) *
          ((ofPerm n (τ⁻¹ * π))⁻¹ * (ofPerm n τ)⁻¹) := by group

private lemma perm_swap_extend {n : ℕ} (π : Equiv.Perm (Fin n)) {i j x : Fin n} (hij : i ≠ j)
    (hx : π i ≠ x) : (π * Equiv.swap j (π.symm x)) i = π i := by
  have hne : π.symm x ≠ i := fun h ↦ hx ((Equiv.symm_apply_eq π).mp h).symm
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hne.symm]

private lemma exists_perm_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin n), π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ a
  have h0 : π₁ ⟨0, by omega⟩ = a := Equiv.swap_apply_left _ _
  refine ⟨π₁ * Equiv.swap ⟨1, by omega⟩ (π₁.symm b), ?_, by simp⟩
  rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h0.symm ▸ hab), h0]

private lemma exists_perm_triple {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c := by
  have hn : 3 ≤ n := by
    simpa [hab, hac, hbc] using Finset.card_le_univ ({a, b, c} : Finset (Fin n))
  obtain ⟨π₁, h0, h1⟩ := exists_perm_pair hab
  refine ⟨hn, π₁ * Equiv.swap ⟨2, by omega⟩ (π₁.symm c), ?_, ?_, by simp⟩
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h0.symm ▸ hac), h0]
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h1.symm ▸ hbc), h1]

private lemma exists_perm_quad {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ (hn : 4 ≤ n) (π : Equiv.Perm (Fin n)),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b ∧ π ⟨2, by omega⟩ = c ∧ π ⟨3, by omega⟩ = d := by
  have hn : 4 ≤ n := by
    simpa [hab, hac, had, hbc, hbd, hcd] using Finset.card_le_univ ({a, b, c, d} : Finset (Fin n))
  obtain ⟨_, π₁, h0, h1, h2⟩ := exists_perm_triple hab hac hbc
  refine ⟨hn, π₁ * Equiv.swap ⟨3, by omega⟩ (π₁.symm d), ?_, ?_, ?_, by simp⟩
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h0.symm ▸ had), h0]
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h1.symm ▸ hbd), h1]
  · rw [perm_swap_extend π₁ (Fin.ne_of_val_ne (by simp)) (h2.symm ▸ hcd), h2]

/-- Every pure welded generator `chi i j hij` lies in `pureSubgroup n`. -/
theorem chi_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    chi i j hij ∈ pureSubgroup n := by
  obtain ⟨π, h0, h1⟩ := exists_perm_pair hij
  rw [chi_eq_conj_zero_one hij h0 h1, mem_pureSubgroup_iff, map_mul, map_mul, map_inv, map_mul,
    permHom_sigma, permHom_rho, transposition_mul_self, mul_one, mul_inv_cancel]

/-- Conjugating `chi i j hij` by a virtual permutation `ofPerm n π` yields `chi (π i) (π j)`. -/
theorem ofPerm_mul_chi_mul_ofPerm_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i ≠ j) :
    ofPerm n π * chi i j hij * (ofPerm n π)⁻¹ = chi (π i) (π j) (π.injective.ne hij) := by
  obtain ⟨τ, h0, h1⟩ := exists_perm_pair hij
  rw [chi_eq_conj_zero_one hij h0 h1,
    chi_eq_conj_zero_one (π.injective.ne hij) (π := π * τ) (by simp [h0]) (by simp [h1]),
    map_mul, mul_inv_rev]; group

/-- Conjugating `chi i j hij` by a virtual generator `rho r` transposes its indices. -/
theorem rho_mul_chi_mul_rho {n : ℕ} (r : Fin (n - 1)) (i j : Fin n) (hij : i ≠ j) :
    rho r * chi i j hij * rho r =
      chi (transposition r i) (transposition r j) ((transposition r).injective.ne hij) := by
  simpa only [ofPerm_transposition, rho_inv] using
    ofPerm_mul_chi_mul_ofPerm_inv (transposition r) i j hij

/-- First McCool relation: pure welded generators on disjoint index pairs commute. -/
theorem commute_chi_of_disjoint {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (chi i j hij) (chi k l hkl) := by
  obtain ⟨hn, π, h0, h1, h2, h3⟩ := exists_perm_quad hij hik hil hjk hjl hkl
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have h23 : (⟨2, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hbase : Commute (chi ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
      (chi ⟨2, by omega⟩ ⟨3, by omega⟩ h23) := by
    rw [chi_adjacent_lt (⟨0, by omega⟩ : Fin (n - 1)) h01,
      chi_adjacent_lt (⟨2, by omega⟩ : Fin (n - 1)) h23]
    exact (Commute.mul_right (sigma_mul_sigma_comm (Or.inl (by simp)))
      (sigma_mul_rho_comm (Or.inl (by simp)))).mul_left
      (Commute.mul_right (Commute.symm (sigma_mul_rho_comm (Or.inr (by simp))))
        (rho_mul_rho_comm (Or.inl (by simp))))
  have hconj := congrArg (MulAut.conj (ofPerm n π)) hbase.eq
  simp only [map_mul, MulAut.conj_apply, ofPerm_mul_chi_mul_ofPerm_inv, h0, h1, h2, h3] at hconj
  exact hconj

private lemma mixed_rel_rev {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho j * rho i * sigma j = sigma i * rho j * rho i := by
  calc rho j * rho i * sigma j
      = rho j * rho i * (sigma j * rho i * rho j) * (rho j * rho i) := by
        simp only [mul_assoc, ← mul_assoc (rho j) (rho j), rho_mul_self, one_mul, mul_one]
    _ = rho j * rho i * (rho i * rho j * sigma i) * (rho j * rho i) := by rw [← mixed_rel h]
    _ = rho j * (rho i * rho i) * rho j * sigma i * rho j * rho i := by group
    _ = (rho j * rho j) * sigma i * rho j * rho i := by rw [rho_mul_self, mul_one]
    _ = sigma i * rho j * rho i := by rw [rho_mul_self, one_mul]

private lemma chi_zero_two_eq {n : ℕ} (hn : 3 ≤ n) :
    chi (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp)) =
      rho ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * rho ⟨1, by omega⟩ * rho ⟨0, by omega⟩ := by
  have hlt : (⟨0, by omega⟩ : Fin n) < ⟨2, by omega⟩ := Fin.lt_def.mpr (by simp)
  rw [chi]; simp only [hlt, ↓reduceDIte]
  rw [rhoAsc_eq_of_eq _ (by omega) (show 2 - 1 - 0 = 1 by rfl), rhoAsc_succ_right, rhoAsc_zero,
    one_mul, rhoDesc_eq_inv_rhoAsc, rhoAsc_eq_of_eq _ (by omega) (show 2 - 0 = 2 by rfl),
    rhoAsc_succ_right, rhoAsc_succ_right, rhoAsc_zero, one_mul, mul_inv_rev, rho_inv, rho_inv]
  group

private lemma chi_zero_two_mul_chi_one_two {n : ℕ} (hn : 3 ≤ n) :
    chi (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp)) *
        chi ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.ne_of_val_ne (by simp)) =
      sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ * rho ⟨0, by omega⟩ * rho ⟨1, by omega⟩ := by
  have hadj : ((⟨0, by omega⟩ : Fin (n - 1)) : ℕ) + 1 = (⟨1, by omega⟩ : Fin (n - 1)) := rfl
  rw [chi_zero_two_eq hn, chi_adjacent_lt (⟨1, by omega⟩ : Fin (n - 1))]
  set s₀ := sigma (⟨0, by omega⟩ : Fin (n - 1)); set s₁ := sigma (⟨1, by omega⟩ : Fin (n - 1))
  set r₀ := rho (⟨0, by omega⟩ : Fin (n - 1)); set r₁ := rho (⟨1, by omega⟩ : Fin (n - 1))
  calc r₀ * s₁ * r₁ * r₀ * (s₁ * r₁)
      = r₀ * s₁ * (r₁ * r₀ * s₁) * r₁ := by group
    _ = r₀ * s₁ * (s₀ * r₁ * r₀) * r₁ := by rw [mixed_rel_rev hadj]
    _ = (r₀ * s₁ * s₀) * r₁ * r₀ * r₁ := by group
    _ = (s₁ * s₀ * r₁) * r₁ * r₀ * r₁ := by rw [oc_rel hadj]
    _ = s₁ * s₀ * (r₁ * r₁) * r₀ * r₁ := by group
    _ = s₁ * s₀ * r₀ * r₁ := by rw [rho_mul_self, mul_one]

/-- Second McCool relation: pure welded generators sharing their conjugating strand commute. -/
theorem commute_chi_same_tail {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    Commute (chi i j hij) (chi k j hkj) := by
  obtain ⟨hn, π, h0, h1, h2⟩ := exists_perm_triple hik hij hkj
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hadj : ((⟨0, by omega⟩ : Fin (n - 1)) : ℕ) + 1 = (⟨1, by omega⟩ : Fin (n - 1)) := rfl
  have hbase : Commute (chi ⟨0, by omega⟩ ⟨2, by omega⟩ h02)
      (chi ⟨1, by omega⟩ ⟨2, by omega⟩ h12) := by
    change chi ⟨0, by omega⟩ ⟨2, by omega⟩ h02 * chi ⟨1, by omega⟩ ⟨2, by omega⟩ h12 =
      chi ⟨1, by omega⟩ ⟨2, by omega⟩ h12 * chi ⟨0, by omega⟩ ⟨2, by omega⟩ h02
    rw [chi_zero_two_mul_chi_one_two hn, chi_zero_two_eq hn,
      chi_adjacent_lt (⟨1, by omega⟩ : Fin (n - 1))]
    set s₀ := sigma (⟨0, by omega⟩ : Fin (n - 1)); set s₁ := sigma (⟨1, by omega⟩ : Fin (n - 1))
    set r₀ := rho (⟨0, by omega⟩ : Fin (n - 1)); set r₁ := rho (⟨1, by omega⟩ : Fin (n - 1))
    symm; calc s₁ * r₁ * (r₀ * s₁ * r₁ * r₀)
        = s₁ * (r₁ * r₀ * s₁) * r₁ * r₀ := by group
      _ = s₁ * (s₀ * r₁ * r₀) * r₁ * r₀ := by rw [mixed_rel_rev hadj]
      _ = s₁ * s₀ * (r₁ * r₀ * r₁) * r₀ := by group
      _ = s₁ * s₀ * (r₀ * r₁ * r₀) * r₀ := by rw [rho_braid (Or.inr hadj)]
      _ = s₁ * s₀ * r₀ * r₁ * (r₀ * r₀) := by group
      _ = s₁ * s₀ * r₀ * r₁ := by rw [rho_mul_self, mul_one]
  have hconj := congrArg (MulAut.conj (ofPerm n π)) hbase.eq
  simp only [map_mul, MulAut.conj_apply, ofPerm_mul_chi_mul_ofPerm_inv, h0, h1, h2] at hconj
  exact hconj

/-- Third McCool relation: $\chi_{i,k} \chi_{j,k}$ commutes with $\chi_{i,j}$ for distinct
indices $i, j, k$. -/
theorem commute_chi_mul_chi {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Commute (chi i k hik * chi j k hjk) (chi i j hij) := by
  obtain ⟨hn, π, h0, h1, h2⟩ := exists_perm_triple hij hik hjk
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by simp)
  have hadj : ((⟨0, by omega⟩ : Fin (n - 1)) : ℕ) + 1 = (⟨1, by omega⟩ : Fin (n - 1)) := rfl
  have hbase : Commute (chi ⟨0, by omega⟩ ⟨2, by omega⟩ h02 * chi ⟨1, by omega⟩ ⟨2, by omega⟩ h12)
      (chi ⟨0, by omega⟩ ⟨1, by omega⟩ h01) := by
    change (chi ⟨0, by omega⟩ ⟨2, by omega⟩ h02 * chi ⟨1, by omega⟩ ⟨2, by omega⟩ h12) *
        chi ⟨0, by omega⟩ ⟨1, by omega⟩ h01 =
      chi ⟨0, by omega⟩ ⟨1, by omega⟩ h01 *
        (chi ⟨0, by omega⟩ ⟨2, by omega⟩ h02 * chi ⟨1, by omega⟩ ⟨2, by omega⟩ h12)
    rw [chi_zero_two_mul_chi_one_two hn, chi_adjacent_lt (⟨0, by omega⟩ : Fin (n - 1))]
    set s₀ := sigma (⟨0, by omega⟩ : Fin (n - 1)); set s₁ := sigma (⟨1, by omega⟩ : Fin (n - 1))
    set r₀ := rho (⟨0, by omega⟩ : Fin (n - 1)); set r₁ := rho (⟨1, by omega⟩ : Fin (n - 1))
    calc s₁ * s₀ * r₀ * r₁ * (s₀ * r₀)
        = s₁ * s₀ * (r₀ * r₁ * s₀) * r₀ := by group
      _ = s₁ * s₀ * (s₁ * r₀ * r₁) * r₀ := by rw [mixed_rel hadj]
      _ = (s₁ * s₀ * s₁) * (r₀ * r₁ * r₀) := by group
      _ = (s₀ * s₁ * s₀) * (r₁ * r₀ * r₁) := by
          rw [sigma_braid (Or.inr hadj), rho_braid (Or.inl hadj)]
      _ = s₀ * (s₁ * s₀ * r₁) * r₀ * r₁ := by group
      _ = s₀ * (r₀ * s₁ * s₀) * r₀ * r₁ := by rw [← oc_rel hadj]
      _ = s₀ * r₀ * (s₁ * s₀ * r₀ * r₁) := by group
  have hconj := congrArg (MulAut.conj (ofPerm n π)) hbase.eq
  simp only [map_mul, MulAut.conj_apply, ofPerm_mul_chi_mul_ofPerm_inv, h0, h1, h2] at hconj
  exact hconj

/-- The pure welded braid subgroup `pureSubgroup n` is generated by the elementary pure welded
generators `chi i j hij`. -/
theorem pureSubgroup_eq_closure_chi (n : ℕ) :
    pureSubgroup n =
      Subgroup.closure { x | ∃ (i j : Fin n) (hij : i ≠ j), x = chi i j hij } := by
  set C : Subgroup (WeldedBraidGroup n) :=
    Subgroup.closure { x | ∃ (i j : Fin n) (hij : i ≠ j), x = chi i j hij }
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · have hconj : ∀ (π : Equiv.Perm (Fin n)) {c : WeldedBraidGroup n}, c ∈ C →
        ofPerm n π * c * (ofPerm n π)⁻¹ ∈ C := fun π c hc ↦ by
      refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
        (fun x y _ _ ihx ihy ↦ by
          rw [show ofPerm n π * (x * y) * (ofPerm n π)⁻¹ =
            (ofPerm n π * x * (ofPerm n π)⁻¹) * (ofPerm n π * y * (ofPerm n π)⁻¹) by group]
          exact C.mul_mem ihx ihy)
        (fun x _ ihx ↦ by
          rw [show ofPerm n π * x⁻¹ * (ofPerm n π)⁻¹ =
            (ofPerm n π * x * (ofPerm n π)⁻¹)⁻¹ by group]
          exact C.inv_mem ihx) hc
      rcases hx with ⟨i, j, hij, rfl⟩; rw [ofPerm_mul_chi_mul_ofPerm_inv]
      exact Subgroup.subset_closure ⟨π i, π j, π.injective.ne hij, rfl⟩
    have hfactor : ∀ w : WeldedBraidGroup n, w * (ofPerm n (permHom n w))⁻¹ ∈ C := fun w ↦ by
      induction w using gen_induction_on with
      | one => simp
      | sigma i =>
        rw [permHom_sigma, ofPerm_transposition, rho_inv]
        have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := Fin.ne_of_val_ne (by simp)
        rw [← chi_adjacent_lt i hne]; exact Subgroup.subset_closure ⟨_, _, hne, rfl⟩
      | rho i => rw [permHom_rho, ofPerm_transposition, mul_inv_cancel]; exact C.one_mem
      | mul a b ha hb =>
        rw [map_mul, map_mul, mul_inv_rev,
          show a * b * ((ofPerm n (permHom n b))⁻¹ * (ofPerm n (permHom n a))⁻¹) =
            (a * (ofPerm n (permHom n a))⁻¹) * (ofPerm n (permHom n a) *
              (b * (ofPerm n (permHom n b))⁻¹) * (ofPerm n (permHom n a))⁻¹) by group]
        exact C.mul_mem ha (hconj (permHom n a) hb)
      | inv a ha =>
        have hstep := hconj (permHom n a)⁻¹ (by simpa [mul_inv_rev] using C.inv_mem ha)
        rw [map_inv, map_inv, inv_inv]
        simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel_left] using hstep
    intro w hw; have hf := hfactor w
    rwa [mem_pureSubgroup_iff.mp hw, map_one, inv_one, mul_one] at hf
  · rintro _ ⟨i, j, hij, rfl⟩; exact chi_mem_pureSubgroup i j hij

end PureGenerators

/-! ### 4. Welded Artin Representation, Magnus Action, and Top-Degree Invariance -/

section ArtinAndMagnus

open ReducedFreeGroup ReducedMagnusAlg

private abbrev idx {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩

private abbrev idxS {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩

private lemma graffArtinAut_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (h : k.val ≠ i.val ∧ k.val ≠ i.val + 1) :
    graffArtinAut i (ReducedFreeGroup.of k) = ReducedFreeGroup.of k := by
  have hk1 : k ≠ idx i := Fin.ne_of_val_ne h.1
  have hk2 : k ≠ idxS i := Fin.ne_of_val_ne h.2
  rw [graffArtinAut_of]; simp [hk1, hk2]

private lemma graffArtinAut_of_idx {n : ℕ} (i : Fin (n - 1)) :
    graffArtinAut i (ReducedFreeGroup.of (idx i)) = ReducedFreeGroup.of (idxS i) := by
  rw [graffArtinAut_of]; simp

private lemma graffArtinAut_of_idxS {n : ℕ} (i : Fin (n - 1)) :
    graffArtinAut i (ReducedFreeGroup.of (idxS i)) =
      (ReducedFreeGroup.of (idxS i))⁻¹ * ReducedFreeGroup.of (idx i) *
        ReducedFreeGroup.of (idxS i) := by
  rw [graffArtinAut_of]; simp [show idxS i ≠ idx i from Fin.ne_of_val_ne (by simp)]

private lemma trans_idx {n : ℕ} (i : Fin (n - 1)) : transposition i (idx i) = idxS i := by
  ext; rw [val_transposition_apply]; simp

private lemma trans_idxS {n : ℕ} (i : Fin (n - 1)) : transposition i (idxS i) = idx i := by
  ext; rw [val_transposition_apply]; simp

private lemma trans_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n} (h1 : k.val ≠ i.val)
    (h2 : k.val ≠ i.val + 1) : transposition i k = k := by
  ext; rw [val_transposition_apply]; simp [h1, h2]

private lemma permAut_trans_idx {n : ℕ} (i : Fin (n - 1)) :
    permAut (transposition i) (ReducedFreeGroup.of (idx i)) = ReducedFreeGroup.of (idxS i) := by
  rw [permAut_of, trans_idx]

private lemma permAut_trans_idxS {n : ℕ} (i : Fin (n - 1)) :
    permAut (transposition i) (ReducedFreeGroup.of (idxS i)) = ReducedFreeGroup.of (idx i) := by
  rw [permAut_of, trans_idxS]

private lemma permAut_trans_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (h : k.val ≠ i.val ∧ k.val ≠ i.val + 1) :
    permAut (transposition i) (ReducedFreeGroup.of k) = ReducedFreeGroup.of k := by
  rw [permAut_of, trans_ne i h.1 h.2]

/-- The welded Artin representation `WeldedBraidGroup n →* MulAut (ReducedFreeGroup n)` in Graff's
convention, sending `sigma i ↦ graffArtinAut i` and `rho i ↦ permAut (transposition i)`. -/
def artinRep (n : ℕ) : WeldedBraidGroup n →* MulAut (ReducedFreeGroup n) :=
  lift graffArtinAut (fun i ↦ permAut (transposition i))
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply ReducedFreeGroup.hom_ext; intro k
      change graffArtinAut i (graffArtinAut j (of k)) = graffArtinAut j (graffArtinAut i (of k))
      by_cases hk1 : k.val = i.val
      · rw [(Fin.ext hk1 : k = idx i), graffArtinAut_of_ne j (by simp; omega),
          graffArtinAut_of_idx i, graffArtinAut_of_ne j (by simp; omega)]
      · by_cases hk2 : k.val = i.val + 1
        · rw [(Fin.ext hk2 : k = idxS i), graffArtinAut_of_ne j (by simp; omega),
            graffArtinAut_of_idxS i]; simp only [map_mul, map_inv]
          rw [graffArtinAut_of_ne j (by simp; omega), graffArtinAut_of_ne j (by simp; omega)]
        · by_cases hk3 : k.val = j.val
          · rw [(Fin.ext hk3 : k = idx j), graffArtinAut_of_idx j,
              graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_ne i (by simp; omega),
              graffArtinAut_of_idx j]
          · by_cases hk4 : k.val = j.val + 1
            · rw [(Fin.ext hk4 : k = idxS j), graffArtinAut_of_idxS j,
                graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_idxS j]
              simp only [map_mul, map_inv]
              rw [graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_ne i (by simp; omega)]
            · rw [graffArtinAut_of_ne j ⟨hk3, hk4⟩, graffArtinAut_of_ne i ⟨hk1, hk2⟩,
                graffArtinAut_of_ne j ⟨hk3, hk4⟩])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply ReducedFreeGroup.hom_ext; intro k
      change graffArtinAut i (graffArtinAut j (graffArtinAut i (of k))) =
        graffArtinAut j (graffArtinAut i (graffArtinAut j (of k)))
      have hj1 : idxS i = idx j := Fin.ext hij
      by_cases hk0 : k.val = i.val
      · rw [(Fin.ext hk0 : k = idx i), graffArtinAut_of_idx i, hj1, graffArtinAut_of_idx j,
          graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_ne j (by simp; omega),
          graffArtinAut_of_idx i, hj1, graffArtinAut_of_idx j]
      · by_cases hk1 : k.val = i.val + 1
        · rw [(Fin.ext hk1 : k = idxS i), graffArtinAut_of_idxS i]; simp only [map_mul, map_inv]
          rw [hj1, graffArtinAut_of_idx j, graffArtinAut_of_ne j (by simp; omega),
            graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_idx i, hj1,
            graffArtinAut_of_idxS j]
        · by_cases hk2 : k.val = j.val + 1
          · rw [(Fin.ext hk2 : k = idxS j), graffArtinAut_of_ne i (by simp; omega),
              graffArtinAut_of_idxS j]; simp only [map_mul, map_inv]
            rw [graffArtinAut_of_ne i (by simp; omega), ← hj1, graffArtinAut_of_idxS i]
            simp only [map_mul, map_inv]
            rw [graffArtinAut_of_ne j (k := idx i) (by simp; omega),
              graffArtinAut_of_idxS j, hj1, graffArtinAut_of_idx j]; group
          · rw [graffArtinAut_of_ne i ⟨hk0, hk1⟩, graffArtinAut_of_ne j ⟨by omega, hk2⟩,
              graffArtinAut_of_ne i ⟨hk0, hk1⟩, graffArtinAut_of_ne j ⟨by omega, hk2⟩])
    (fun i ↦ by rw [← permAutHom_apply, ← map_mul, transposition_mul_self, map_one])
    (fun hij ↦ by
      rw [← permAutHom_apply, ← permAutHom_apply, ← map_mul, ← map_mul,
        transposition_mul_transposition_comm (Or.inl (by omega))])
    (fun hij ↦ by simp only [← permAutHom_apply, ← map_mul]; rw [transposition_braid (Or.inl hij)])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply ReducedFreeGroup.hom_ext; intro k
      change graffArtinAut i (permAut (transposition j) (of k)) =
        permAut (transposition j) (graffArtinAut i (of k))
      by_cases hk1 : k.val = i.val
      · rw [(Fin.ext hk1 : k = idx i), permAut_trans_ne j (by simp; omega),
          graffArtinAut_of_idx i, permAut_trans_ne j (by simp; omega)]
      · by_cases hk2 : k.val = i.val + 1
        · rw [(Fin.ext hk2 : k = idxS i), permAut_trans_ne j (by simp; omega),
            graffArtinAut_of_idxS i]; simp only [map_mul, map_inv]
          rw [permAut_trans_ne j (by simp; omega), permAut_trans_ne j (by simp; omega)]
        · by_cases hk3 : k.val = j.val
          · rw [(Fin.ext hk3 : k = idx j), permAut_trans_idx j,
              graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_ne i (by simp; omega),
              permAut_trans_idx j]
          · by_cases hk4 : k.val = j.val + 1
            · rw [(Fin.ext hk4 : k = idxS j), permAut_trans_idxS j,
                graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_ne i (by simp; omega),
                permAut_trans_idxS j]
            · rw [permAut_trans_ne j ⟨hk3, hk4⟩, graffArtinAut_of_ne i ⟨hk1, hk2⟩,
                permAut_trans_ne j ⟨hk3, hk4⟩])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply ReducedFreeGroup.hom_ext; intro k
      change permAut (transposition i) (permAut (transposition j) (graffArtinAut i (of k))) =
        graffArtinAut j (permAut (transposition i) (permAut (transposition j) (of k)))
      have hj1 : idxS i = idx j := Fin.ext hij
      by_cases hk0 : k.val = i.val
      · rw [(Fin.ext hk0 : k = idx i), graffArtinAut_of_idx i, hj1, permAut_trans_idx j,
          permAut_trans_ne i (by simp; omega), permAut_trans_ne j (by simp; omega),
          permAut_trans_idx i, hj1, graffArtinAut_of_idx j]
      · by_cases hk1 : k.val = i.val + 1
        · rw [(Fin.ext hk1 : k = idxS i), graffArtinAut_of_idxS i]; simp only [map_mul, map_inv]
          rw [hj1, permAut_trans_idx j, permAut_trans_ne j (by simp; omega),
            permAut_trans_ne i (by simp; omega), permAut_trans_idx i, graffArtinAut_of_idxS j, hj1]
        · by_cases hk2 : k.val = j.val + 1
          · rw [(Fin.ext hk2 : k = idxS j), graffArtinAut_of_ne i (by simp; omega),
              permAut_trans_idxS j, ← hj1, permAut_trans_idxS i,
              graffArtinAut_of_ne j (by simp; omega)]
          · rw [graffArtinAut_of_ne i ⟨hk0, hk1⟩, permAut_trans_ne j ⟨by omega, hk2⟩,
              permAut_trans_ne i ⟨hk0, hk1⟩, graffArtinAut_of_ne j ⟨by omega, hk2⟩])
    (fun {i j} hij ↦ by
      apply MulEquiv.toMonoidHom_injective; apply ReducedFreeGroup.hom_ext; intro k
      change permAut (transposition i) (graffArtinAut j (graffArtinAut i (of k))) =
        graffArtinAut j (graffArtinAut i (permAut (transposition j) (of k)))
      have hj1 : idxS i = idx j := Fin.ext hij
      by_cases hk0 : k.val = i.val
      · rw [(Fin.ext hk0 : k = idx i), graffArtinAut_of_idx i, hj1, graffArtinAut_of_idx j,
          permAut_trans_ne i (by simp; omega), permAut_trans_ne j (by simp; omega),
          graffArtinAut_of_idx i, hj1, graffArtinAut_of_idx j]
      · by_cases hk1 : k.val = i.val + 1
        · rw [(Fin.ext hk1 : k = idxS i), graffArtinAut_of_idxS i]; simp only [map_mul, map_inv]
          rw [hj1, graffArtinAut_of_idx j, graffArtinAut_of_ne j (by simp; omega),
            permAut_trans_ne i (by simp; omega), permAut_trans_idx i, permAut_trans_idx j,
            graffArtinAut_of_ne i (by simp; omega), graffArtinAut_of_idxS j, hj1]
        · by_cases hk2 : k.val = j.val + 1
          · rw [(Fin.ext hk2 : k = idxS j), graffArtinAut_of_ne i (by simp; omega),
              graffArtinAut_of_idxS j]; simp only [map_mul, map_inv]
            rw [permAut_trans_ne i (by simp; omega), ← hj1, permAut_trans_idxS i,
              permAut_trans_idxS j, ← hj1, graffArtinAut_of_idxS i]; simp only [map_mul, map_inv]
            rw [hj1, graffArtinAut_of_idx j, graffArtinAut_of_ne j (by simp; omega)]
          · rw [graffArtinAut_of_ne i ⟨hk0, hk1⟩, graffArtinAut_of_ne j ⟨by omega, hk2⟩,
              permAut_trans_ne i ⟨hk0, hk1⟩, permAut_trans_ne j ⟨by omega, hk2⟩,
              graffArtinAut_of_ne i ⟨hk0, hk1⟩, graffArtinAut_of_ne j ⟨by omega, hk2⟩])

/-- Under `artinRep n`, `sigma i` acts by `ReducedFreeGroup.graffArtinAut i`. -/
@[simp, grind =] theorem artinRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i) = graffArtinAut i := by rw [artinRep, lift_sigma]

/-- Under `artinRep n`, `rho i` acts by `ReducedFreeGroup.permAut (transposition i)`. -/
@[simp, grind =] theorem artinRep_rho {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (rho i) = permAut (transposition i) := by rw [artinRep, lift_rho]

/-- Under `artinRep n`, `ofPerm n π` acts by `ReducedFreeGroup.permAut π`. -/
@[simp, grind =] theorem artinRep_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    artinRep n (ofPerm n π) = permAut π := by
  have h : (artinRep n).comp (ofPerm n) = permAutHom n :=
    (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPerm_transposition,
        artinRep_rho, permAutHom_apply]
  exact DFunLike.congr_fun h π

/-- Action of the pure welded generator `chi i j hij` under `artinRep n`: it conjugates `of i`
by `of j` and fixes all other generators `of k` ($k \neq i$). -/
theorem artinRep_chi {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    artinRep n (chi i j hij) (ReducedFreeGroup.of k) =
      if k = i then (ReducedFreeGroup.of j)⁻¹ * ReducedFreeGroup.of i * ReducedFreeGroup.of j
      else ReducedFreeGroup.of k := by
  obtain ⟨π, h0, h1⟩ := exists_perm_pair hij
  rw [chi_eq_conj_zero_one hij h0 h1, map_mul, map_mul, map_inv, map_mul, artinRep_ofPerm,
    artinRep_sigma, artinRep_rho]
  change permAut π (graffArtinAut ⟨0, by omega⟩
    (permAut (transposition ⟨0, by omega⟩) (permAut π⁻¹ (of k)))) = _
  rw [permAut_of]; by_cases hki : k = i
  · rw [hki]; simp only [↓reduceIte]
    have hinv : π⁻¹ i = idx ⟨0, by omega⟩ := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h0.symm
    rw [hinv, permAut_trans_idx, graffArtinAut_of_idxS, map_mul, map_mul, map_inv, permAut_of,
      permAut_of, h0, h1]
  · simp only [hki, ↓reduceIte]; by_cases hkj : k = j
    · rw [hkj]
      have hinv : π⁻¹ j = idxS ⟨0, by omega⟩ := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h1.symm
      rw [hinv, permAut_trans_idxS, graffArtinAut_of_idx, permAut_of, h1]
    · have hne0 : (π⁻¹ k).val ≠ 0 := fun h ↦ hki (((Equiv.symm_apply_eq π).mp (Fin.ext h)).trans h0)
      have hne1 : (π⁻¹ k).val ≠ 1 := fun h ↦ hkj (((Equiv.symm_apply_eq π).mp (Fin.ext h)).trans h1)
      rw [permAut_trans_ne ⟨0, by omega⟩ ⟨hne0, hne1⟩,
        graffArtinAut_of_ne ⟨0, by omega⟩ ⟨hne0, hne1⟩,
        permAut_of, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Every welded braid `b` sends each generator `of i` to a conjugate of `of (permHom n b i)`
under `artinRep n`. -/
theorem exists_conj_artinRep_of {n : ℕ} (b : WeldedBraidGroup n) (i : Fin n) :
    ∃ w : ReducedFreeGroup n,
      artinRep n b (ReducedFreeGroup.of i) = w * ReducedFreeGroup.of (permHom n b i) * w⁻¹ := by
  induction b using gen_induction_on generalizing i with
  | one => exact ⟨1, by simp⟩
  | sigma r =>
    rw [artinRep_sigma, permHom_sigma, graffArtinAut_of]; by_cases h1 : i = idx r
    · subst h1; exact ⟨1, by simp [trans_idx]⟩
    · by_cases h2 : i = idxS r
      · subst h2; exact ⟨(of (idxS r))⁻¹, by simp [h1, trans_idxS]⟩
      · exact ⟨1, by simp [h1, h2, trans_ne r (fun h ↦ h1 (Fin.ext h)) (fun h ↦ h2 (Fin.ext h))]⟩
  | rho r => exact ⟨1, by simp⟩
  | mul a c ha hc =>
    obtain ⟨wc, hwc⟩ := hc i; obtain ⟨wa, hwa⟩ := ha (permHom n c i)
    refine ⟨artinRep n a wc * wa, ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, MulAut.mul_apply, hwc, map_mul, map_mul, map_inv,
      hwa]; group
  | inv a ha =>
    obtain ⟨w, hw⟩ := ha ((permHom n a)⁻¹ i)
    rw [show permHom n a ((permHom n a)⁻¹ i) = i from Equiv.apply_symm_apply _ i] at hw
    let φ : MulAut (ReducedFreeGroup n) := (artinRep n a)⁻¹
    have himg : of ((permHom n a)⁻¹ i) = φ w * φ (of i) * (φ w)⁻¹ := by
      have h := congrArg φ hw
      simpa only [φ, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply, map_mul, map_inv] using h
    refine ⟨(φ w)⁻¹, ?_⟩
    rw [map_inv (artinRep n) a, map_inv (permHom n) a]
    change φ (of i) = _
    calc φ (of i) = (φ w)⁻¹ * (φ w * φ (of i) * (φ w)⁻¹) * ((φ w)⁻¹)⁻¹ := by group
      _ = (φ w)⁻¹ * of ((permHom n a)⁻¹ i) * ((φ w)⁻¹)⁻¹ := by rw [← himg]

/-- Intertwining between `artinRep n` on classical braids `ofBraid n b` and the free-group
Graff–Artin representation `TauCeti.BraidGroup.graffArtinRep n b`. -/
theorem artinRep_ofBraid_mk {n : ℕ} (b : TauCeti.BraidGroup n) (x : FreeGroup (Fin n)) :
    artinRep n (ofBraid n b) (ReducedFreeGroup.mk n x) =
      ReducedFreeGroup.mk n (TauCeti.BraidGroup.graffArtinRep n b x) := by
  induction b using TauCeti.BraidGroup.sigma_induction_on generalizing x with
  | one => simp
  | sigma i =>
    have hgen : ∀ k : Fin n,
        artinRep n (ofBraid n (TauCeti.BraidGroup.sigma i)) (of k) =
          ReducedFreeGroup.mk n (graffArtinRep n (TauCeti.BraidGroup.sigma i) (FreeGroup.of k)) :=
      fun k ↦ by
        rw [ofBraid_sigma, artinRep_sigma, graffArtinAut_of]
        have hs : strand i = idx i := Fin.ext (val_strand i)
        have hss : strandSucc i = idxS i := Fin.ext (val_strandSucc i)
        by_cases h1 : k = idx i
        · subst h1; simp only [↓reduceIte]; rw [← hs, graffArtinRep_sigma_strand, hss]; rfl
        · by_cases h2 : k = idxS i
          · subst h2; simp only [h1, ↓reduceIte]
            rw [← hss, graffArtinRep_sigma_strandSucc, hs, hss]; simp [ReducedFreeGroup.of_def]
          · simp only [h1, h2, ↓reduceIte]
            rw [graffArtinRep_sigma_of_ne i (hs ▸ h1) (hss ▸ h2)]; rfl
    induction x using FreeGroup.induction_on with
    | one => simp | of k => exact hgen k
    | inv_of k => rw [map_inv, map_inv, map_inv, map_inv]; exact congrArg Inv.inv (hgen k)
    | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, map_mul, ihu, ihv]
  | mul a c iha ihc =>
    rw [map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ihc, iha]
  | inv a iha =>
    apply (artinRep n (ofBraid n a)).injective
    rw [← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      MulAut.one_apply, iha, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      MulAut.one_apply]

/-- Every classical braid fixes `ReducedFreeGroup.orderedGenProd n` under `artinRep n`. -/
theorem artinRep_ofBraid_orderedGenProd (n : ℕ) (b : TauCeti.BraidGroup n) :
    artinRep n (ofBraid n b) (ReducedFreeGroup.orderedGenProd n) =
      ReducedFreeGroup.orderedGenProd n := by
  have hmk : ReducedFreeGroup.orderedGenProd n =
      ReducedFreeGroup.mk n (TauCeti.BraidGroup.orderedGenProd n) := by
    rw [ReducedFreeGroup.orderedGenProd_def, TauCeti.BraidGroup.orderedGenProd_def, map_list_prod,
      List.map_map]; rfl
  rw [hmk, artinRep_ofBraid_mk, TauCeti.BraidGroup.graffArtinRep_orderedGenProd]

private lemma ringHom_ext_magnus {n : ℕ} {f g : ReducedMagnusAlg n →+* ReducedMagnusAlg n}
    (h : ∀ k : Fin n, f (var k) = g (var k)) : f = g := by
  have hbasis : ∀ w : NodupeWord n, f (basis w) = g (basis w) := by
    rintro ⟨l, hl⟩; induction l with | nil => rw [basis_nil, map_one, map_one] | cons i t ih =>
      rw [basis_cons i ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1, map_mul, map_mul,
        h i, ih]
  apply RingHom.ext; intro a; rw [eq_sum_coeff_smul_basis a, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_zsmul, map_zsmul, hbasis w]

private noncomputable def evalWordM {n : ℕ} (f : Fin n → ReducedMagnusAlg n) :
    List (Fin n) → ReducedMagnusAlg n
  | [] => 1 | a :: t => f a * evalWordM f t

private lemma evalWordM_append {n : ℕ} (f : Fin n → ReducedMagnusAlg n) (l₁ l₂ : List (Fin n)) :
    evalWordM f (l₁ ++ l₂) = evalWordM f l₁ * evalWordM f l₂ := by
  induction l₁ with | nil => simp [evalWordM] | cons a t ih => simp [evalWordM, ih, mul_assoc]

private lemma hasLetter_evalWordM {n : ℕ} {ι : Fin n → Fin n} {f : Fin n → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) {l : List (Fin n)} {k : Fin n} (hk : k ∈ l) :
    HasLetter (ι k) (evalWordM f l) := by
  induction l with | nil => simp at hk | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | hkt
    exacts [hasLetter_mul_left (hf k), hasLetter_mul_right (ih hkt)]

private noncomputable def mkAlgHom {n : ℕ} (ι : Fin n → Fin n) (f : Fin n → ReducedMagnusAlg n)
    (hf : ∀ k, HasLetter (ι k) (f k)) : ReducedMagnusAlg n →+* ReducedMagnusAlg n :=
  let F : ReducedMagnusAlg n →+ ReducedMagnusAlg n :=
    { toFun := fun a ↦ ∑ w : NodupeWord n, a.coeff w • evalWordM f w.val
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [coeff_add, add_smul, Finset.sum_add_distrib] }
  have hF : ∀ w : NodupeWord n, F (basis w) = evalWordM f w.val := fun w ↦ by
    change (∑ u : NodupeWord n, (basis w).coeff u • evalWordM f u.val) = _
    rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (by simp)]; simp
  { toFun := F, map_zero' := F.map_zero', map_add' := F.map_add'
    map_one' := by rw [← basis_nil n, hF]; simp [evalWordM]
    map_mul' := fun a b ↦ by
      have hmul : ∀ u v : NodupeWord n,
          F (basis u * basis v) = evalWordM f u.val * evalWordM f v.val := fun u v ↦ by
        by_cases h : u.val.Disjoint v.val
        · rw [basis_mul_basis_of_disjoint h, hF, evalWordM_append]
        · rw [basis_mul_basis_of_not_disjoint h, map_zero]; rw [List.disjoint_left] at h
          push Not at h; obtain ⟨k, hk₁, hk₂⟩ := h
          exact (mul_eq_zero_of_hasLetter (hasLetter_evalWordM hf hk₁)
            (hasLetter_evalWordM hf hk₂)).symm
      conv_lhs => rw [eq_sum_coeff_smul_basis a, eq_sum_coeff_smul_basis b]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_zsmul, hmul]
      conv_rhs => rw [eq_sum_coeff_smul_basis a, eq_sum_coeff_smul_basis b]
      simp_rw [map_sum, map_zsmul, hF, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm] }

private lemma mkAlgHom_var {n : ℕ} {ι : Fin n → Fin n} {f : Fin n → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) (k : Fin n) : mkAlgHom ι f hf (var k) = f k := by
  change (∑ u : NodupeWord n, (basis ⟨[k], List.nodup_singleton k⟩).coeff u • evalWordM f u.val) = _
  rw [Finset.sum_eq_single ⟨[k], List.nodup_singleton k⟩ (fun u _ hu ↦ by simp [hu]) (by simp)]
  simp [evalWordM]

private noncomputable def artinAlgAut {n : ℕ} (i : Fin (n - 1)) :
    RingAut (ReducedMagnusAlg n) := by
  have hi01 : idx i ≠ idxS i := Fin.ne_of_val_ne (by simp)
  let invVal : Fin n → ReducedMagnusAlg n := fun k ↦
    if k = idx i then var (idxS i) + var (idx i) * var (idxS i) - var (idxS i) * var (idx i)
    else if k = idxS i then var (idx i) else var k
  let invHom : ReducedMagnusAlg n →+* ReducedMagnusAlg n :=
    mkAlgHom (transposition i) invVal fun k ↦ by
      dsimp only [invVal]; by_cases h1 : k = idx i
      · subst h1; simp only [↓reduceIte, trans_idx]
        exact hasLetter_sub
          (hasLetter_add (hasLetter_var _) (hasLetter_mul_right (hasLetter_var _)))
          (hasLetter_mul_left (hasLetter_var _))
      · by_cases h2 : k = idxS i
        · subst h2; simp only [h1, ↓reduceIte, trans_idxS]; exact hasLetter_var _
        · simp only [h1, h2, ↓reduceIte,
            trans_ne i (fun h ↦ h1 (Fin.ext h)) (fun h ↦ h2 (Fin.ext h))]
          exact hasLetter_var k
  have h010 : var (idx i) * var (idxS i) * var (idx i) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var _)) (hasLetter_var _)
  have h101 : var (idxS i) * var (idx i) * var (idxS i) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var _)) (hasLetter_var _)
  have hleft : invHom.comp (artinAlgEnd i) = RingHom.id _ := by
    apply ringHom_ext_magnus; intro k; rw [RingHom.comp_apply, RingHom.id_apply, artinAlgEnd_var]
    by_cases h1 : k = idx i
    · subst h1; simp [invHom, mkAlgHom_var, invVal, hi01.symm]
    · by_cases h2 : k = idxS i
      · subst h2
        simp only [h1, ↓reduceIte, map_sub, map_add, map_mul, invHom, mkAlgHom_var, invVal]
        simp only [sub_mul, add_mul, mul_sub, mul_add, h010,
          show var (idx i) * (var (idx i) * var (idxS i)) = 0 by
            rw [← mul_assoc, var_mul_var_self, zero_mul],
          show var (idx i) * (var (idxS i) * var (idx i)) = 0 by rw [← mul_assoc, h010],
          show var (idxS i) * var (idx i) * var (idx i) = 0 by
            rw [mul_assoc, var_mul_var_self, mul_zero]]; abel
      · simp [invHom, mkAlgHom_var, invVal, h1, h2]
  have hright : (artinAlgEnd i).comp invHom = RingHom.id _ := by
    apply ringHom_ext_magnus; intro k; rw [RingHom.comp_apply, RingHom.id_apply, mkAlgHom_var]
    dsimp only [invVal]; by_cases h1 : k = idx i
    · subst h1
      simp only [↓reduceIte, map_sub, map_add, map_mul, artinAlgEnd_var,
        show (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ from hi01.symm]
      simp only [sub_mul, add_mul, mul_sub, mul_add, h101,
        show var (idxS i) * (var (idxS i) * var (idx i)) = 0 by
          rw [← mul_assoc, var_mul_var_self, zero_mul],
        show var (idxS i) * (var (idx i) * var (idxS i)) = 0 by rw [← mul_assoc, h101],
        show var (idx i) * var (idxS i) * var (idxS i) = 0 by
          rw [mul_assoc, var_mul_var_self, mul_zero]]; abel
    · by_cases h2 : k = idxS i
      · subst h2; simp [artinAlgEnd_var]
      · simp [artinAlgEnd_var, h1, h2]
  exact { toFun := artinAlgEnd i, invFun := invHom
          left_inv := DFunLike.congr_fun hleft, right_inv := DFunLike.congr_fun hright
          map_mul' := (artinAlgEnd i).map_mul, map_add' := (artinAlgEnd i).map_add }

private noncomputable def magnusFreeLift (n : ℕ) :
    FreeGroup (WeldedBraidGen n) →* RingAut (ReducedMagnusAlg n) :=
  FreeGroup.lift fun g ↦
    match g with | .sigma i => artinAlgAut i | .rho i => permAlgAut (transposition i)

private lemma relNormal_le_ker_magnusFreeLift (n : ℕ) :
    relNormal n ≤ (magnusFreeLift n).ker := by
  have hgen : ∀ (gen : WeldedBraidGen n) (g : ReducedFreeGroup n),
      magnusFreeLift n (FreeGroup.of gen) (magnusHom n g).val =
        (magnusHom n (artinRep n (mk n (FreeGroup.of gen)) g)).val := fun gen g ↦ by
    cases gen with
    | sigma i =>
      rw [show magnusFreeLift n (FreeGroup.of (.sigma i)) = artinAlgAut i from
        FreeGroup.lift_apply_of]
      change artinAlgEnd i (magnusHom n g).val = (magnusHom n (artinRep n (sigma i) g)).val
      rw [artinRep_sigma, artinAlgEnd_magnusHom]
    | rho i =>
      rw [show magnusFreeLift n (FreeGroup.of (.rho i)) = permAlgAut (transposition i) from
        FreeGroup.lift_apply_of]
      change permAlgAut (transposition i) (magnusHom n g).val =
        (magnusHom n (artinRep n (rho i) g)).val
      rw [artinRep_rho, magnusHom_permAut]
  have hinter : ∀ (x : FreeGroup (WeldedBraidGen n)) (g : ReducedFreeGroup n),
      magnusFreeLift n x (magnusHom n g).val = (magnusHom n (artinRep n (mk n x) g)).val := by
    intro x; induction x using FreeGroup.induction_on with
    | one => intro g; simp
    | of gen => exact hgen gen
    | inv_of gen =>
      intro g; apply (magnusFreeLift n (FreeGroup.of gen)).injective
      change (magnusFreeLift n (FreeGroup.of gen) * magnusFreeLift n (FreeGroup.of gen)⁻¹)
        (magnusHom n g).val = _
      rw [← map_mul, mul_inv_cancel, map_one, hgen, ← MulAut.mul_apply, ← map_mul, ← map_mul,
        mul_inv_cancel, map_one, map_one, MulAut.one_apply]; rfl
    | mul a b iha ihb =>
      intro g; rw [map_mul, map_mul, map_mul, MulAut.mul_apply]
      change magnusFreeLift n a (magnusFreeLift n b (magnusHom n g).val) = _; rw [ihb, iha]
  intro x hx; rw [MonoidHom.mem_ker]
  apply RingEquiv.toRingHom_injective; apply ringHom_ext_magnus; intro k
  have h1 := hinter x (of k)
  rw [mk_eq_one_iff.mpr hx, map_one, MulAut.one_apply, magnusHom_of, val_genUnit, map_add,
    map_one] at h1
  exact add_left_cancel h1

/-- Ring-automorphism representation `WeldedBraidGroup n →* RingAut (ReducedMagnusAlg n)`
intertwining `ReducedFreeGroup.magnusHom n` with `artinRep n`. -/
noncomputable def magnusAut (n : ℕ) : WeldedBraidGroup n →* RingAut (ReducedMagnusAlg n) :=
  QuotientGroup.lift (relNormal n) (magnusFreeLift n) (relNormal_le_ker_magnusFreeLift n)

private lemma magnusAut_mk {n : ℕ} (x : FreeGroup (WeldedBraidGen n)) :
    magnusAut n (mk n x) = magnusFreeLift n x := rfl

/-- Evaluating `magnusAut n (sigma i)` yields `ReducedMagnusAlg.artinAlgEnd i`. -/
theorem magnusAut_sigma {n : ℕ} (i : Fin (n - 1)) (a : ReducedMagnusAlg n) :
    magnusAut n (sigma i) a = artinAlgEnd i a := by
  rw [sigma_def, magnusAut_mk, magnusFreeLift, FreeGroup.lift_apply_of]; rfl

/-- Evaluating `magnusAut n (rho i)` yields `ReducedMagnusAlg.permAlgAut (transposition i)`. -/
@[simp, grind =] theorem magnusAut_rho {n : ℕ} (i : Fin (n - 1)) :
    magnusAut n (rho i) = permAlgAut (transposition i) := by
  rw [rho_def, magnusAut_mk, magnusFreeLift, FreeGroup.lift_apply_of]

/-- Evaluating `magnusAut n (ofPerm n π)` yields `ReducedMagnusAlg.permAlgAut π`. -/
@[simp, grind =] theorem magnusAut_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    magnusAut n (ofPerm n π) = permAlgAut π := by
  let ψ : Equiv.Perm (Fin n) →* RingAut (ReducedMagnusAlg n) :=
    { toFun := permAlgAut
      map_one' := RingEquiv.toRingHom_injective (ringHom_ext_magnus fun k ↦ by
        change permAlgAut 1 (var k) = var k; simp)
      map_mul' := fun σ τ ↦ RingEquiv.toRingHom_injective (ringHom_ext_magnus fun k ↦ by
        change permAlgAut (σ * τ) (var k) = permAlgAut σ (permAlgAut τ (var k)); simp) }
  exact DFunLike.congr_fun ((TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPerm_transposition,
      magnusAut_rho]; rfl : (magnusAut n).comp (ofPerm n) = ψ) π

/-- `magnusAut n` intertwines `ReducedFreeGroup.magnusHom n` with `artinRep n`. -/
theorem magnusAut_magnusHom {n : ℕ} (b : WeldedBraidGroup n) (g : ReducedFreeGroup n) :
    magnusAut n b (magnusHom n g).val = (magnusHom n (artinRep n b g)).val := by
  induction b using gen_induction_on generalizing g with
  | one => simp
  | sigma i => rw [magnusAut_sigma, artinRep_sigma, artinAlgEnd_magnusHom]
  | rho i => rw [magnusAut_rho, artinRep_rho, magnusHom_permAut]
  | mul a c iha ihc =>
    rw [map_mul, map_mul, MulAut.mul_apply]
    change magnusAut n a (magnusAut n c (magnusHom n g).val) = _; rw [ihc, iha]
  | inv a iha =>
    apply (magnusAut n a).injective
    change (magnusAut n a * magnusAut n a⁻¹) (magnusHom n g).val = _
    rw [← map_mul, mul_inv_cancel, map_one, iha, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, MulAut.one_apply]; rfl

/-- Every welded braid automorphism `magnusAut n b` preserves `ReducedMagnusAlg.topDegSum n`. -/
theorem topDegSum_magnusAut {n : ℕ} (b : WeldedBraidGroup n) (a : ReducedMagnusAlg n) :
    topDegSum n (magnusAut n b a) = topDegSum n a := by
  induction b using gen_induction_on generalizing a with
  | one => rfl
  | sigma i => rw [magnusAut_sigma, topDegSum_artinAlgEnd]
  | rho i => rw [magnusAut_rho, topDegSum_permAlgAut]
  | mul x y ihx ihy => rw [map_mul]; exact (ihx _).trans (ihy a)
  | inv x ihx =>
    have h := ihx (magnusAut n x⁻¹ a)
    have hid : magnusAut n x (magnusAut n x⁻¹ a) = a := by
      change (magnusAut n x * magnusAut n x⁻¹) a = a
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hid] at h; exact h.symm

/-- Every welded braid preserves the top-degree Magnus coefficient sum of any element of
`ReducedFreeGroup n`. -/
theorem topDegSum_magnusHom_artinRep {n : ℕ} (b : WeldedBraidGroup n) (g : ReducedFreeGroup n) :
    topDegSum n (magnusHom n (artinRep n b g)).val = topDegSum n (magnusHom n g).val := by
  rw [← magnusAut_magnusHom, topDegSum_magnusAut]

/-- `magnusAut n b` transports letter support `HasLetter r` to `HasLetter (permHom n b r)`. -/
theorem hasLetter_magnusAut {n : ℕ} (b : WeldedBraidGroup n) {r : Fin n}
    {a : ReducedMagnusAlg n} (ha : HasLetter r a) :
    HasLetter (permHom n b r) (magnusAut n b a) := by
  have hvar : ∀ k : Fin n, HasLetter (permHom n b k) (magnusAut n b (var k)) := fun k ↦ by
    obtain ⟨u, hu⟩ := exists_conj_artinRep_of b k; have hm := magnusAut_magnusHom b (of k)
    rw [magnusHom_of, val_genUnit, map_add, map_one, hu, map_mul, map_mul, map_inv, magnusHom_of,
      Units.val_mul, Units.val_mul, val_genUnit] at hm
    have hu_inv : (magnusHom n u).val * ((magnusHom n u)⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have heq : magnusAut n b (var k) =
        (magnusHom n u).val * var (permHom n b k) * ((magnusHom n u)⁻¹).val :=
      add_left_cancel (a := (1 : ReducedMagnusAlg n))
        (by rw [hm, mul_add, add_mul, mul_one, hu_inv])
    rw [heq]; exact hasLetter_mul_left (hasLetter_mul_right (hasLetter_var _))
  have hbasis : ∀ (w : NodupeWord n), r ∈ w.val →
      HasLetter (permHom n b r) (magnusAut n b (basis w)) := by
    rintro ⟨l, hl⟩ hr; induction l with | nil => simp at hr | cons k t ih =>
      rw [basis_cons k ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1, map_mul]
      rcases List.mem_cons.mp hr with rfl | hrt
      exacts [hasLetter_mul_left (hvar r), hasLetter_mul_right (ih _ hrt)]
  have hsum : ∀ (s : Finset (NodupeWord n)) (f : NodupeWord n → ReducedMagnusAlg n),
      (∀ w ∈ s, HasLetter (permHom n b r) (f w)) →
      HasLetter (permHom n b r) (∑ w ∈ s, f w) := by
    classical
    intro s f hf; induction s using Finset.induction_on with
    | empty => simpa using hasLetter_zero (permHom n b r)
    | insert w s hw ih =>
      rw [Finset.sum_insert hw]
      exact hasLetter_add (hf w (Finset.mem_insert_self w s))
        (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))
  rw [eq_sum_coeff_smul_basis a, map_sum]; refine hsum Finset.univ _ fun w _ ↦ ?_; rw [map_zsmul]
  by_cases hc : a.coeff w = 0
  · rw [hc, zero_smul]; exact hasLetter_zero _
  · exact fun u hu ↦ hbasis w (ha w hc) u (right_ne_zero_of_mul (by rwa [coeff_zsmul] at hu))

/-- Every pure welded braid preserves letter support `HasLetter r` under `magnusAut n`. -/
theorem hasLetter_magnusAut_of_mem_pureSubgroup {n : ℕ} {w : WeldedBraidGroup n}
    (hw : w ∈ pureSubgroup n) {r : Fin n} {a : ReducedMagnusAlg n} (ha : HasLetter r a) :
    HasLetter r (magnusAut n w a) := by
  have h := hasLetter_magnusAut w ha; rwa [mem_pureSubgroup_iff.mp hw, Equiv.Perm.one_apply] at h

end ArtinAndMagnus

/-! ### 5. Cyclic Virtual Braid `lambda` and Non-Vacuity Witnesses -/

section CyclicVirtualAndWitnesses

/-- The cyclic virtual braid $\lambda_n = \rho_0 \rho_1 \cdots \rho_{n-2} \in WB_n$. -/
def lambda (n : ℕ) : WeldedBraidGroup n := ((List.finRange (n - 1)).map rho).prod

/-- Definitional formula for `lambda n`. -/
lemma lambda_def (n : ℕ) : lambda n = ((List.finRange (n - 1)).map rho).prod := (rfl)

private lemma finRotate_eq_cyclicShiftPerm (n : ℕ) :
    finRotate n = TauCeti.BraidGroup.cyclicShiftPerm n := by
  ext x; cases n with | zero => exact x.elim0 | succ m =>
    rw [coe_finRotate, TauCeti.BraidGroup.val_cyclicShiftPerm_apply]
    by_cases hx : x = Fin.last m
    · subst hx; simp [Fin.val_last]
    · have hlt : x.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt)
        (fun h ↦ hx (Fin.ext (h.trans (Fin.val_last m).symm)))
      simp [hx, Nat.mod_eq_of_lt (show x.val + 1 < m + 1 by omega)]

/-- The virtual symmetric embedding sends `cyclicShiftPerm n` to `lambda n`. -/
theorem ofPerm_cyclicShiftPerm (n : ℕ) :
    ofPerm n (TauCeti.BraidGroup.cyclicShiftPerm n) = lambda n := by
  rw [← finRotate_eq_cyclicShiftPerm, ← TauCeti.permCoxeterSystem_wordProd_finRange,
    TauCeti.permCoxeterSystem_wordProd, map_list_prod, List.map_map, lambda_def]
  congr 1; exact List.map_congr_left fun i _ ↦ ofPerm_transposition i

/-- The underlying strand permutation of `lambda n` is `TauCeti.BraidGroup.cyclicShiftPerm n`. -/
@[simp, grind =] theorem permHom_lambda (n : ℕ) :
    permHom n (lambda n) = TauCeti.BraidGroup.cyclicShiftPerm n := by
  rw [← ofPerm_cyclicShiftPerm, permHom_ofPerm]

/-- The $n$-th power of `lambda n` is `1` in `WeldedBraidGroup n`. -/
@[simp, grind =] theorem lambda_pow_self (n : ℕ) : lambda n ^ n = 1 := by
  rw [← ofPerm_cyclicShiftPerm, ← map_pow, TauCeti.BraidGroup.cyclicShiftPerm_pow_self, map_one]

/-- For every `1 ≤ n`, the cyclic virtual braid `lambda n` has exact order `n`. -/
theorem orderOf_lambda {n : ℕ} (hn : 1 ≤ n) : orderOf (lambda n) = n := by
  rw [← ofPerm_cyclicShiftPerm, orderOf_injective (ofPerm n) (ofPerm_injective n),
    ← finRotate_eq_cyclicShiftPerm, ← TauCeti.permCoxeterSystem_wordProd_finRange]
  exact TauCeti.orderOf_wordProd_permCoxeterSystem (List.Perm.refl _) (by omega)

open ReducedFreeGroup ReducedMagnusAlg in
/-- Non-vacuity witness: in `WeldedBraidGroup 3`, `sigma 0` differs from `rho 0`. -/
theorem sigma_ne_rho_three : sigma (0 : Fin (3 - 1)) ≠ rho (0 : Fin (3 - 1)) := by
  intro h
  have h1 := congrArg (fun b : WeldedBraidGroup 3 ↦
    (magnusHom 3 (artinRep 3 b (of (1 : Fin 3)))).val.coeff ⟨[0, 1], by decide⟩) h
  have hsig : artinRep 3 (sigma (0 : Fin (3 - 1))) (of (1 : Fin 3)) =
      (of (1 : Fin 3))⁻¹ * of (0 : Fin 3) * of (1 : Fin 3) := by
    rw [artinRep_sigma]; exact graffArtinAut_of_idxS (0 : Fin (3 - 1))
  have hrho : artinRep 3 (rho (0 : Fin (3 - 1))) (of (1 : Fin 3)) = of (0 : Fin 3) := by
    rw [artinRep_rho]; exact permAut_trans_idxS (0 : Fin (3 - 1))
  rw [hsig, hrho] at h1
  simp only [map_mul, map_inv, magnusHom_of, Units.val_mul, val_genUnit, inv_genUnit] at h1
  have h101 : var (1 : Fin 3) * var (0 : Fin 3) * var (1 : Fin 3) = 0 :=
    mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var (1 : Fin 3))) (hasLetter_var _)
  have hexp : (1 - var (1 : Fin 3)) * (1 + var (0 : Fin 3)) * (1 + var (1 : Fin 3)) =
      1 + var (0 : Fin 3) + var (0 : Fin 3) * var (1 : Fin 3) -
        var (1 : Fin 3) * var (0 : Fin 3) := by
    simp only [sub_mul, add_mul, mul_add, one_mul, mul_one, var_mul_var_self, h101]; abel
  have h01 : var (0 : Fin 3) * var (1 : Fin 3) = basis ⟨[0, 1], by decide⟩ :=
    (basis_cons (0 : Fin 3) ⟨[1], List.nodup_singleton 1⟩ (by decide)).symm
  have h10 : var (1 : Fin 3) * var (0 : Fin 3) = basis ⟨[1, 0], by decide⟩ :=
    (basis_cons (1 : Fin 3) ⟨[0], List.nodup_singleton 0⟩ (by decide)).symm
  rw [hexp, h01, h10] at h1; simp [Subtype.ext_iff] at h1

/-- Non-vacuity witness: in `WeldedBraidGroup 3`, `chi 0 1` is nontrivial. -/
theorem chi_ne_one_three : chi (0 : Fin 3) (1 : Fin 3) (by decide) ≠ 1 := by
  intro h
  have h' : chi (⟨(0 : Fin (3 - 1)).val, by decide⟩ : Fin 3) ⟨(0 : Fin (3 - 1)).val + 1, by decide⟩
      (by decide) = 1 := h
  rw [chi_adjacent_lt (0 : Fin (3 - 1))] at h'
  exact sigma_ne_rho_three (by simpa only [rho_inv] using eq_inv_of_mul_eq_one_left h')

end CyclicVirtualAndWitnesses

end WeldedBraidGroup
