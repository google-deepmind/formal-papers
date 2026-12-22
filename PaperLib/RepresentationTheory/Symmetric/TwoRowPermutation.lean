/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Young.DominanceKostka
public import PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Charpoly.Permutation
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.OfMulAction.Charpoly
import TauCeti.RepresentationTheory.Rep.OfMulAction
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule

/-!
# Two-Row Young Permutation Modules, Subset Actions, and Young's Rule

This module transports the canonical two-row tabloid-to-subset bijection and permutation module
equivalence from `PaperLib.RepresentationTheory.Symmetric.TwoRowSpecht.Basic` onto Mathlib's
`Set.powersetCard (Fin n) r` and bundled `Rep` / `FDRep` objects, and derives character,
characteristic-polynomial, and Young's-rule splitting theorems under standard Lean axioms:

1. **Tabloid bijection with `Set.powersetCard (Fin n) r`**: Transporting
   `SymmetricGroup.lastFinset`, `SymmetricGroup.youngSubgroup_twoRow_eq_stabilizer`,
   `SymmetricGroup.twoRowTabloidEquivFinset`, and `SymmetricGroup.twoRowPermutationModuleEquiv`
   along `{S : Finset (Fin n) // S.card = r} ≃ Set.powersetCard (Fin n) r` yields
   `Nat.Partition.twoRowSubset`, `Nat.Partition.twoRowTabloidEquiv`, and the bundled isomorphism
   `Rep.permutationModuleTwoRowIso` identifying $M^{(n - r, r)}$ with
   $R\bigl[\binom{\mathrm{Fin}\,n}{r}\bigr]$ over every commutative ring $R$.
2. **Characteristic polynomials and characters**: Over any commutative ring $R$, the
   characteristic polynomial of $\sigma \in S_n$ on $M^{(n - r, r)}$ equals that of $\sigma$ acting
   on `Set.powersetCard (Fin n) r`. When $r = 1$ ($n \ge 2$),
   $M^{(n - 1, 1)} \cong R[\mathrm{Fin}\,n]$, so its characteristic polynomial equals
   $\prod_{d \in \mathrm{cyc}(\sigma)} (X^d - 1)$.
3. **Two-row Young's rule and splittings**: Using the closed formula
   $K_{\lambda, (n - r, r)} = \mathbf{1}_{\lambda = (n - j, j),\, j \le r}$, over any field $k$
   the character of $M^{(n - r, r)}$ equals $\sum_{j = 0}^r \chi^{(n - j, j)}$. Over $\mathbb{Q}$
   and $\mathbb{C}$ this upgrades to $M^{(n - r, r)} \cong \bigoplus_{j = 0}^r S^{(n - j, j)}$.
   In addition, over $\mathbb{C}$ for $n \ge 2$ we obtain
   $M_{\mathbb{C}}^{(n - 1, 1)} \cong S_{\mathbb{C}}^{(n - 1, 1)} \oplus S_{\mathbb{C}}^{(n)}$,
   and over both $\mathbb{Q}$ and $\mathbb{C}$ for $n \ge 4$ we obtain
   $$M^{(n - 2, 2)} \cong S^{(n - 2, 2)} \oplus M^{(n - 1, 1)}$$
   with the corresponding characteristic polynomial factorization
   $\chi_{M^{(n - 2, 2)}}(\sigma; X) =
   \chi_{S^{(n - 2, 2)}}(\sigma; X) \cdot \chi_{M^{(n - 1, 1)}}(\sigma; X)$.
4. **Concrete checks**: Explicit dimension and decomposition examples for $S_5$.

## Main declarations

* `Nat.Partition.twoRowSubset`, `Nat.Partition.val_twoRowSubset_eq_lastFinset`,
  `Nat.Partition.mem_twoRowSubset_iff`, `Nat.Partition.val_twoRowSubset`: canonical $r$-element
  subset in `Set.powersetCard (Fin n) r`, transported from `SymmetricGroup.lastFinset`.
* `Nat.Partition.youngSubgroup_twoRow_eq_stabilizer`, `Nat.Partition.twoRowTabloidEquiv`,
  `Nat.Partition.val_twoRowTabloidEquiv_eq_twoRowTabloidEquivFinset`,
  `Nat.Partition.twoRowTabloidEquiv_mk`, `Nat.Partition.twoRowTabloidEquiv_smul`,
  `Nat.Partition.twoRowTabloidEquiv_symm_smul`, `Nat.Partition.youngSubgroup_twoRow_index`:
  $S_n$-equivariant bijection between two-row tabloids and `Set.powersetCard (Fin n) r`, factored
  through `SymmetricGroup.twoRowTabloidEquivFinset`.
* `Rep.permutationModuleTwoRowIso`, `Rep.permutationModuleTwoRowIso_hom_hom_single`,
  `Rep.permutationModuleTwoRowIso_inv_hom_single`,
  `Rep.permutationModuleTwoRowIso_hom_hom_coeff`, `Rep.finrank_permutationModule_twoRow`,
  `Rep.permutationModuleTwoRowOneIso`, `Rep.permutationModuleTwoRowOneIso_hom_hom_single`,
  `Rep.permutationModuleTwoRowOneIso_inv_hom_single`: ring-general permutation module isomorphisms
  onto subset and point actions, factored through `SymmetricGroup.twoRowPermutationModuleEquiv`.
* `Representation.char_permutationModule_twoRow`,
  `Representation.char_permutationModule_twoRow_eq_sum_spechtChar`,
  `Representation.charpoly_permutationModule_twoRow`,
  `Representation.charpoly_permutationModule_twoRow_one`: two-row characters and characteristic
  polynomials.
* `FDRep.charpoly_biprod`, `FDRep.finBiprod`, `FDRep.finBiprod_zero`, `FDRep.finBiprod_succ`,
  `FDRep.char_finBiprod`, `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_two`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_sum`,
  `FDRep.nonempty_iso_permutationModuleFDRep_twoRow_sum_ℂ`,
  `FDRep.charpoly_permutationModuleFDRep_twoRow_two`,
  `FDRep.charpoly_permutationModuleFDRep_twoRow_two_ℂ`: bundled two-row Young decompositions and
  characteristic polynomial factorizations over $\mathbb{Q}$ and $\mathbb{C}$.
* `Rep.finrank_permutationModule_twoRow_five_two`,
  `FDRep.nonempty_iso_permutationModuleFDRep_five_two_ℂ`: non-vacuity and sharpness witnesses.

## References

* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer-Verlag, 1978, DOI: `10.1007/bfb0067708`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics 203, Springer-Verlag, 2001,
  DOI: `10.1007/978-1-4757-6804-6`.
* P. Diaconis, *Group Representations in Probability and Statistics*, IMS Lecture Notes–Monograph
  Series 11, Institute of Mathematical Statistics, 1988, DOI: `10.1214/lnms/1215467407`.
* John Cullinan, *Unisingular Specht Modules*, arXiv:2406.16558 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open CategoryTheory

/-! ### Canonical Subset Stabilizer and Two-Row Tabloid Bijection -/

namespace Nat.Partition

open scoped Pointwise SymmetricGroup

private def cardFinsetEquivPowersetCard (α : Type*) (k : ℕ) :
    {S : Finset α // S.card = k} ≃ Set.powersetCard α k where
  toFun S := ⟨S.val, Set.powersetCard.mem_iff.mpr S.property⟩
  invFun s := ⟨s.val, Set.powersetCard.mem_iff.mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem cardFinsetEquivPowersetCard_smul {α : Type*} [DecidableEq α] {k : ℕ}
    (σ : Equiv.Perm α) (S : {S : Finset α // S.card = k}) :
    cardFinsetEquivPowersetCard α k (σ • S) = σ • cardFinsetEquivPowersetCard α k S := by
  apply Subtype.ext
  rw [Set.powersetCard.coe_smul]
  ext x
  change x ∈ S.val.map σ.toEmbedding ↔ x ∈ σ • S.val
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_smul_finset, Equiv.Perm.smul_def]

/-- Canonical $r$-element subset $\{x \in \mathrm{Fin}\,n \mid n - r \le x\}$ stabilized by the
Young subgroup of $(n - r, r)$, transported from `SymmetricGroup.lastFinset`. -/
def twoRowSubset (n r : ℕ) (hr : r ≤ n) : Set.powersetCard (Fin n) r :=
  cardFinsetEquivPowersetCard (Fin n) r (SymmetricGroup.lastFinset n r hr)

/-- The underlying `Finset` of `Nat.Partition.twoRowSubset` coincides with
`SymmetricGroup.lastFinset`. -/
theorem val_twoRowSubset_eq_lastFinset {n r : ℕ} (hr : r ≤ n) :
    (twoRowSubset n r hr).val = (SymmetricGroup.lastFinset n r hr).val :=
  (rfl)

/-- Underlying `Finset` of `Nat.Partition.twoRowSubset`. -/
theorem val_twoRowSubset {n r : ℕ} (hr : r ≤ n) :
    (twoRowSubset n r hr).val = Finset.univ.filter fun x : Fin n ↦ n - r ≤ (x : ℕ) :=
  SymmetricGroup.lastFinset_val n r hr

/-- Membership criterion in `Nat.Partition.twoRowSubset`. -/
@[simp]
theorem mem_twoRowSubset_iff {n r : ℕ} (hr : r ≤ n) (x : Fin n) :
    x ∈ twoRowSubset n r hr ↔ n - r ≤ (x : ℕ) := by
  change x ∈ (twoRowSubset n r hr).val ↔ _
  rw [val_twoRowSubset]
  simp

/-- **The Young subgroup of `(n - r, r)` is the stabilizer of `twoRowSubset n r`.** -/
theorem youngSubgroup_twoRow_eq_stabilizer (n r : ℕ) (hr : 2 * r ≤ n) :
    TauCeti.youngSubgroup (twoRow n r hr) =
      MulAction.stabilizer (Equiv.Perm (Fin n)) (twoRowSubset n r (by omega)) := by
  rw [SymmetricGroup.youngSubgroup_twoRow_eq_stabilizer n r hr]
  ext σ
  simp only [MulAction.mem_stabilizer_iff, twoRowSubset]
  rw [← cardFinsetEquivPowersetCard_smul, (cardFinsetEquivPowersetCard (Fin n) r).injective.eq_iff]

/-- **The two-row tabloids are the $r$-element subsets**: for $2r \le n$, left cosets of the
Young subgroup of $(n - r, r)$ in $S_n$ biject equivariantly with `Set.powersetCard (Fin n) r`,
obtained by transporting `SymmetricGroup.twoRowTabloidEquivFinset`. -/
noncomputable def twoRowTabloidEquiv (n r : ℕ) (hr : 2 * r ≤ n) :
    (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) ≃
      Set.powersetCard (Fin n) r :=
  (SymmetricGroup.twoRowTabloidEquivFinset n r hr).trans
    (cardFinsetEquivPowersetCard (Fin n) r)

/-- `twoRowTabloidEquiv` agrees with `SymmetricGroup.twoRowTabloidEquivFinset` on underlying
`Finset`s. -/
theorem val_twoRowTabloidEquiv_eq_twoRowTabloidEquivFinset (n r : ℕ) (hr : 2 * r ≤ n)
    (q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) :
    (twoRowTabloidEquiv n r hr q).val =
      (SymmetricGroup.twoRowTabloidEquivFinset n r hr q).val :=
  (rfl)

/-- Evaluating `twoRowTabloidEquiv` on the coset of `g` returns `g • twoRowSubset n r`. -/
@[simp]
theorem twoRowTabloidEquiv_mk (n r : ℕ) (hr : 2 * r ≤ n) (g : Equiv.Perm (Fin n)) :
    twoRowTabloidEquiv n r hr
        (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) =
      g • twoRowSubset n r (by omega) := by
  rw [twoRowTabloidEquiv, Equiv.trans_apply, SymmetricGroup.twoRowTabloidEquivFinset_mk,
    cardFinsetEquivPowersetCard_smul]
  rfl

/-- `twoRowTabloidEquiv` is $S_n$-equivariant. -/
@[simp]
theorem twoRowTabloidEquiv_smul (n r : ℕ) (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) (q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (twoRow n r hr)) :
    twoRowTabloidEquiv n r hr (σ • q) = σ • twoRowTabloidEquiv n r hr q := by
  rw [twoRowTabloidEquiv, Equiv.trans_apply, SymmetricGroup.twoRowTabloidEquivFinset_smul,
    cardFinsetEquivPowersetCard_smul, Equiv.trans_apply]

/-- The inverse of `twoRowTabloidEquiv` is $S_n$-equivariant. -/
@[simp]
theorem twoRowTabloidEquiv_symm_smul (n r : ℕ) (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) (s : Set.powersetCard (Fin n) r) :
    (twoRowTabloidEquiv n r hr).symm (σ • s) = σ • (twoRowTabloidEquiv n r hr).symm s := by
  apply (twoRowTabloidEquiv n r hr).injective
  rw [twoRowTabloidEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The index of the Young subgroup of `(n - r, r)` equals `Nat.choose n r`. -/
theorem youngSubgroup_twoRow_index (n r : ℕ) (hr : 2 * r ≤ n) :
    (TauCeti.youngSubgroup (twoRow n r hr)).index = n.choose r := by
  rw [Subgroup.index_eq_card, Nat.card_congr (twoRowTabloidEquiv n r hr), Set.powersetCard.card,
    Nat.card_fin]

end Nat.Partition

/-! ### Two-Row Permutation Modules and Subset Actions -/

namespace Rep

open scoped SymmetricGroup

/-- **Two-row permutation module isomorphism**: over any commutative ring $R$, for $2r \le n$,
the Young permutation module $M^{(n - r, r)}$ is isomorphic to the permutation representation on
`Set.powersetCard (Fin n) r`, factored through `SymmetricGroup.twoRowPermutationModuleEquiv`. -/
noncomputable def permutationModuleTwoRowIso (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n) :
    TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr) ≅
      Rep.ofMulAction R (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r) :=
  Rep.mkIso
    ((SymmetricGroup.twoRowPermutationModuleEquiv R n r hr).trans
      (TauCeti.ofMulActionEquivCongr R (Nat.Partition.cardFinsetEquivPowersetCard (Fin n) r)
        fun σ S ↦ Nat.Partition.cardFinsetEquivPowersetCard_smul σ S))

/-- Forward action of `Rep.permutationModuleTwoRowIso` on a tabloid basis vector. -/
@[simp]
theorem permutationModuleTwoRowIso_hom_hom_single (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n) (g : Equiv.Perm (Fin n)) (c : R) :
    (permutationModuleTwoRowIso R n r hr).hom.hom
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n r hr)) c) =
      MonoidAlgebra.single (g • Nat.Partition.twoRowSubset n r (by omega)) c := by
  rw [permutationModuleTwoRowIso, Rep.mkIso_hom_hom_apply, Representation.Equiv.toLinearMap_trans,
    LinearMap.comp_apply]
  change TauCeti.ofMulActionEquivCongr R (Nat.Partition.cardFinsetEquivPowersetCard (Fin n) r)
      (fun σ S ↦ Nat.Partition.cardFinsetEquivPowersetCard_smul σ S)
      (SymmetricGroup.twoRowPermutationModuleEquiv R n r hr
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n r hr)) c)) = _
  rw [SymmetricGroup.twoRowPermutationModuleEquiv_single,
    TauCeti.ofMulActionEquivCongr_apply_single]
  exact congrArg (fun s ↦ MonoidAlgebra.single s c) (Nat.Partition.twoRowTabloidEquiv_mk n r hr g)

/-- Inverse action of `Rep.permutationModuleTwoRowIso` on a subset basis vector. -/
@[simp]
theorem permutationModuleTwoRowIso_inv_hom_single (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n) (s : Set.powersetCard (Fin n) r) (c : R) :
    (permutationModuleTwoRowIso R n r hr).inv.hom (MonoidAlgebra.single s c) =
      MonoidAlgebra.single ((Nat.Partition.twoRowTabloidEquiv n r hr).symm s) c := by
  rw [permutationModuleTwoRowIso, Rep.mkIso_inv_hom_apply]
  change (SymmetricGroup.twoRowPermutationModuleEquiv R n r hr).symm
      ((TauCeti.ofMulActionEquivCongr R (Nat.Partition.cardFinsetEquivPowersetCard (Fin n) r)
        fun σ S ↦ Nat.Partition.cardFinsetEquivPowersetCard_smul σ S).symm
        (MonoidAlgebra.single s c)) = _
  rw [TauCeti.ofMulActionEquivCongr_symm_apply_single,
    SymmetricGroup.twoRowPermutationModuleEquiv_symm_single]
  rfl

/-- Coefficient-level agreement between `Rep.permutationModuleTwoRowIso` and
`SymmetricGroup.twoRowPermutationModuleEquiv`. -/
theorem permutationModuleTwoRowIso_hom_hom_coeff (R : Type*) [CommRing R] (n r : ℕ)
    (hr : 2 * r ≤ n)
    (v : (TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).V)
    (s : Set.powersetCard (Fin n) r) :
    ((permutationModuleTwoRowIso R n r hr).hom.hom v).coeff s =
      (SymmetricGroup.twoRowPermutationModuleEquiv R n r hr v).coeff
        ⟨s.val, Set.powersetCard.mem_iff.mp s.property⟩ := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single q c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [permutationModuleTwoRowIso_hom_hom_single,
      SymmetricGroup.twoRowPermutationModuleEquiv_single,
      SymmetricGroup.twoRowTabloidEquivFinset_mk]
    classical
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hiff : g • Nat.Partition.twoRowSubset n r (by omega) = s ↔
        g • SymmetricGroup.lastFinset n r (by omega) =
          ⟨s.val, Set.powersetCard.mem_iff.mp s.property⟩ := by
      have h1 : g • Nat.Partition.twoRowSubset n r (by omega) =
          Nat.Partition.cardFinsetEquivPowersetCard (Fin n) r
            (g • SymmetricGroup.lastFinset n r (by omega)) :=
        (Nat.Partition.cardFinsetEquivPowersetCard_smul g _).symm
      rw [h1]
      exact (Equiv.eq_symm_apply (Nat.Partition.cardFinsetEquivPowersetCard (Fin n) r)).symm
    by_cases h : g • Nat.Partition.twoRowSubset n r (by omega) = s
    · rw [ite_eq_left h.symm, ite_eq_left (hiff.mp h).symm]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm (mt hiff.mpr h))]

/-- Dimension of the two-row permutation module: $\dim_R M^{(n - r, r)} = \binom{n}{r}$. -/
theorem finrank_permutationModule_twoRow (R : Type*) [CommRing R] [Nontrivial R] (n r : ℕ)
    (hr : 2 * r ≤ n) :
    Module.finrank R
        (TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).V = n.choose r :=
  SymmetricGroup.finrank_permutationModule_twoRow R n r hr

private noncomputable def powersetCardOneEquiv (n : ℕ) :
    Set.powersetCard (Fin n) 1 ≃ Fin n :=
  (Equiv.ofBijective _ (Set.powersetCard.mulActionHom_singleton_bijective
    (Equiv.Perm (Fin n)) (Fin n))).symm

private theorem powersetCardOneEquiv_smul (n : ℕ) (σ : Equiv.Perm (Fin n))
    (s : Set.powersetCard (Fin n) 1) :
    powersetCardOneEquiv n (σ • s) = σ • powersetCardOneEquiv n s := by
  set e := Equiv.ofBijective _ (Set.powersetCard.mulActionHom_singleton_bijective
    (Equiv.Perm (Fin n)) (Fin n))
  apply e.injective
  have he : ∀ g : Equiv.Perm (Fin n), ∀ x : Fin n, e (g • x) = g • e x :=
    (Set.powersetCard.mulActionHom_singleton (Equiv.Perm (Fin n)) (Fin n)).map_smul'
  change e ((powersetCardOneEquiv n) (σ • s)) = e (σ • (powersetCardOneEquiv n) s)
  rw [he, show e (powersetCardOneEquiv n (σ • s)) = σ • s from e.apply_symm_apply _,
    show e (powersetCardOneEquiv n s) = s from e.apply_symm_apply _]

/-- **Natural permutation isomorphism for $M^{(n - 1, 1)}$**: over any commutative ring $R$, for
$n \ge 2$, $M^{(n - 1, 1)}$ is isomorphic to $R[\mathrm{Fin}\,n]$. -/
noncomputable def permutationModuleTwoRowOneIso (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn) ≅
      Rep.ofMulAction R (Equiv.Perm (Fin n)) (Fin n) :=
  (permutationModuleTwoRowIso R n 1 hn).trans
    (TauCeti.ofMulActionIsoCongr R (powersetCardOneEquiv n) (powersetCardOneEquiv_smul n))

/-- Forward action of `Rep.permutationModuleTwoRowOneIso` on a tabloid basis vector. -/
@[simp]
theorem permutationModuleTwoRowOneIso_hom_hom_single (R : Type*) [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (g : Equiv.Perm (Fin n)) (c : R) :
    (permutationModuleTwoRowOneIso R hn).hom.hom
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n 1 hn)) c) =
      MonoidAlgebra.single (g ⟨n - 1, by omega⟩) c := by
  have hsub : Nat.Partition.twoRowSubset n 1 (by omega) =
      Set.powersetCard.mulActionHom_singleton (Equiv.Perm (Fin n)) (Fin n) ⟨n - 1, by omega⟩ := by
    apply Subtype.ext
    ext x
    rw [Nat.Partition.val_twoRowSubset]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change n - 1 ≤ (x : ℕ) ↔ x ∈ ({⟨n - 1, by omega⟩} : Finset (Fin n))
    rw [Finset.mem_singleton, Fin.ext_iff]
    have hx := x.isLt
    change n - 1 ≤ (x : ℕ) ↔ (x : ℕ) = n - 1
    omega
  have hpe : powersetCardOneEquiv n (Nat.Partition.twoRowSubset n 1 (by omega)) =
      ⟨n - 1, by omega⟩ := by
    rw [hsub]
    exact (Equiv.ofBijective _ (Set.powersetCard.mulActionHom_singleton_bijective
      (Equiv.Perm (Fin n)) (Fin n))).symm_apply_apply ⟨n - 1, by omega⟩
  change (TauCeti.ofMulActionIsoCongr R (powersetCardOneEquiv n)
      (powersetCardOneEquiv_smul n)).hom.hom
      ((permutationModuleTwoRowIso R n 1 hn).hom.hom
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n 1 hn)) c)) = _
  rw [permutationModuleTwoRowIso_hom_hom_single, TauCeti.ofMulActionIsoCongr_hom_hom_single,
    powersetCardOneEquiv_smul, hpe]
  rfl

/-- Inverse action of `Rep.permutationModuleTwoRowOneIso` on a point basis vector. -/
@[simp]
theorem permutationModuleTwoRowOneIso_inv_hom_single (R : Type*) [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (x : Fin n) (c : R) :
    (permutationModuleTwoRowOneIso R hn).inv.hom (MonoidAlgebra.single x c) =
      MonoidAlgebra.single
        ((Nat.Partition.twoRowTabloidEquiv n 1 hn).symm
          ⟨{x}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton x)⟩) c := by
  change (permutationModuleTwoRowIso R n 1 hn).inv.hom
      ((TauCeti.ofMulActionIsoCongr R (powersetCardOneEquiv n)
        (powersetCardOneEquiv_smul n)).inv.hom (MonoidAlgebra.single x c)) = _
  rw [TauCeti.ofMulActionIsoCongr_inv_hom_single, permutationModuleTwoRowIso_inv_hom_single]
  rfl

end Rep

/-! ### Characters and Characteristic Polynomials of Two-Row Permutation Modules -/

namespace Representation

/-- Over any field $k$, the character of $M^{(n - r, r)}$ at $\sigma \in S_n$ counts the
$r$-element subsets fixed by $\sigma$. -/
theorem char_permutationModule_twoRow (k : Type*) [Field k] {n r : ℕ} (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModule (R := k) (Nat.Partition.twoRow n r hr)).ρ.character σ =
      (Nat.card {s : Set.powersetCard (Fin n) r // σ • s = s} : k) := by
  let e := Representation.equivOfIso (Rep.permutationModuleTwoRowIso k n r hr)
  rw [Representation.char_iso e, TauCeti.char_ofMulAction]

/-- **Two-row Young's rule on characters**: for every field $k$, every $2r \le n$, and every
$\sigma \in S_n$,
$$\chi_{M^{(n - r, r)}}(\sigma) = \sum_{j = 0}^r \chi^{(n - j, j)}(\sigma).$$ -/
theorem char_permutationModule_twoRow_eq_sum_spechtChar (k : Type*) [Field k] {n r : ℕ}
    (hr : 2 * r ≤ n) (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModule (R := k) (Nat.Partition.twoRow n r hr)).ρ.character σ =
      ∑ j : Fin (r + 1), (TauCeti.spechtChar (Nat.Partition.twoRow n j.val (by omega)) σ : k) := by
  have hq : ((Nat.card
        {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n r hr) //
          σ • q = q} : ℤ) : ℚ) =
      ((∑ j : Fin (r + 1),
        TauCeti.spechtChar (Nat.Partition.twoRow n j.val (by omega)) σ : ℤ) : ℚ) := by
    have h1 := TauCeti.char_permutationModule (R := ℚ) (Nat.Partition.twoRow n r hr) σ
    have h2 := TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar
      (Nat.Partition.twoRow n r hr) σ
    have hsum_part : (∑ l : n.Partition,
        (TauCeti.kostkaNumber l (Nat.Partition.twoRow n r hr) : ℚ) *
          (TauCeti.spechtChar l σ : ℚ)) =
        ∑ j : Fin (r + 1),
          (TauCeti.spechtChar (Nat.Partition.twoRow n j.val (by omega)) σ : ℚ) := by
      let f : Fin (r + 1) → n.Partition := fun j ↦ Nat.Partition.twoRow n j.val (by omega)
      have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦
        Fin.ext (Nat.Partition.twoRow_inj hj)
      have hzero : ∀ l ∈ (Finset.univ : Finset n.Partition),
          l ∉ Finset.univ.image f →
          (TauCeti.kostkaNumber l (Nat.Partition.twoRow n r hr) : ℚ) *
            (TauCeti.spechtChar l σ : ℚ) = 0 := by
        intro l _ hl
        have hnot : ¬ ∃ (j : ℕ) (hj : j ≤ r), l = Nat.Partition.twoRow n j (by omega) := by
          rintro ⟨j, hj, rfl⟩
          exact hl (Finset.mem_image.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finset.mem_univ _, rfl⟩)
        rw [TauCeti.kostkaNumber_twoRow_eq_zero_of_not hr hnot, Nat.cast_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
        Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.kostkaNumber_twoRow_of_le hr (Nat.lt_succ_iff.mp j.isLt), Nat.cast_one, one_mul]
    rw [h1] at h2
    push_cast
    exact h2.trans hsum_part
  have hz := Int.cast_injective (α := ℚ) hq
  have hk := congrArg (Int.cast : ℤ → k) hz
  rw [TauCeti.char_permutationModule (R := k) (Nat.Partition.twoRow n r hr) σ]
  push_cast at hk ⊢
  exact hk

/-- Over any commutative ring $R$, the characteristic polynomial of $\sigma \in S_n$ on
$M^{(n - r, r)}$ equals that of $\sigma$ acting on `Set.powersetCard (Fin n) r`. -/
theorem charpoly_permutationModule_twoRow (R : Type*) [CommRing R] {n r : ℕ} (hr : 2 * r ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ).charpoly =
      (Representation.ofMulAction R (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r)
        σ).charpoly := by
  let e := Representation.equivOfIso (Rep.permutationModuleTwoRowIso R n r hr)
  have hconj : e.toLinearEquiv.conj
      ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ) =
      Representation.ofMulAction R (Equiv.Perm (Fin n)) (Set.powersetCard (Fin n) r) σ := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _)
        ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ
          (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ
            (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n r hr)).ρ σ
            (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Over any commutative ring $R$, the characteristic polynomial of $\sigma \in S_n$ on
$M^{(n - 1, 1)}$ ($n \ge 2$) equals $\prod_{d \in \mathrm{cyc}(\sigma)} (X^d - 1)$. -/
theorem charpoly_permutationModule_twoRow_one (R : Type*) [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ).charpoly =
      (σ.fullCycleType.map fun d ↦ Polynomial.X ^ d - 1).prod := by
  let e := Representation.equivOfIso (Rep.permutationModuleTwoRowOneIso R hn)
  have hconj : e.toLinearEquiv.conj
      ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ) =
      Representation.ofMulAction R (Equiv.Perm (Fin n)) (Fin n) σ := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' σ) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _)
        ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ
          (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ
            (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _)
          ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ
            (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
  rw [← LinearEquiv.charpoly_conj e.toLinearEquiv
    ((TauCeti.permutationModule (R := R) (Nat.Partition.twoRow n 1 hn)).ρ σ), hconj]
  have hperm : (MulAction.toPerm σ : Equiv.Perm (Fin n)) = σ := rfl
  change (Representation.ofMulAction R (Equiv.Perm (Fin n)) (Fin n) σ).charpoly = _
  rw [Representation.charpoly_ofMulAction, hperm]

end Representation

/-! ### Bundled Direct-Sum Decompositions in `FDRep ℚ` and `FDRep ℂ` -/

namespace FDRep

open CategoryTheory Limits

private noncomputable def biprodEquivProd {k : Type*} {G : Type*} [Field k] [Monoid G]
    (X Y : FDRep k G) :
    _root_.Representation.Equiv (X ⊞ Y).ρ (_root_.Representation.prod X.ρ Y.ρ) where
  toFun v :=
    ((biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom v, (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom v)
  invFun w :=
    (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom w.1 + (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom w.2
  map_add' v₁ v₂ := by simp
  map_smul' c v := by simp
  left_inv v := by
    change (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
      X ⊞ Y ⟶ X ⊞ Y).hom.hom.hom v = (𝟙 (X ⊞ Y) : X ⊞ Y ⟶ X ⊞ Y).hom.hom.hom v
    rw [biprod.total]
  right_inv w := by
    have h11 := congrArg (fun t : X ⟶ X ↦ t.hom.hom.hom w.1) (biprod.inl_fst (X := X) (Y := Y))
    have h12 := congrArg (fun t : X ⟶ Y ↦ t.hom.hom.hom w.1) (biprod.inl_snd (X := X) (Y := Y))
    have h21 := congrArg (fun t : Y ⟶ X ↦ t.hom.hom.hom w.2) (biprod.inr_fst (X := X) (Y := Y))
    have h22 := congrArg (fun t : Y ⟶ Y ↦ t.hom.hom.hom w.2) (biprod.inr_snd (X := X) (Y := Y))
    simp only [Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply, Action.id_hom,
      FGModuleCat.hom_hom_id, LinearMap.id_apply, Action.zero_hom] at h11 h12 h21 h22
    ext <;> simp_all
  isIntertwining' g := by
    refine LinearMap.ext fun v ↦ ?_
    have hf := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.fst : X ⊞ Y ⟶ X) g) v
    have hs := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.snd : X ⊞ Y ⟶ Y) g) v
    ext
    · exact hf
    · exact hs

/-- **Multiplicativity of characteristic polynomials on binary biproducts** in `FDRep k G`. -/
theorem charpoly_biprod {k : Type*} {G : Type*} [Field k] [Monoid G]
    (X Y : FDRep k G) (g : G) :
    ((X ⊞ Y).ρ g).charpoly = (X.ρ g).charpoly * (Y.ρ g).charpoly := by
  let e := biprodEquivProd X Y
  have hconj : e.toLinearEquiv.conj ((X ⊞ Y).ρ g) = (X.ρ g).prodMap (Y.ρ g) := by
    refine LinearMap.ext fun v ↦ ?_
    have hinter := LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm v)
    simp only [LinearMap.comp_apply] at hinter
    change (e.toLinearEquiv : _ → _) ((X ⊞ Y).ρ g (e.toLinearEquiv.symm v)) = _
    have h1 : (e.toLinearEquiv : _ → _) ((X ⊞ Y).ρ g (e.toLinearEquiv.symm v)) =
        (e.toLinearMap : _ → _) ((X ⊞ Y).ρ g (e.toLinearEquiv.symm v)) := rfl
    have h2 : (e.toLinearMap : _ → _) (e.toLinearEquiv.symm v) = v :=
      e.toLinearEquiv.apply_symm_apply v
    rw [h1, hinter, h2]
    rfl
  rw [← LinearEquiv.charpoly_conj e.toLinearEquiv ((X ⊞ Y).ρ g), hconj, LinearMap.charpoly_prodMap]

/-- Iterated binary biproduct of a nonempty finite family `Fin (m + 1) → FDRep k G`. -/
noncomputable def finBiprod {k : Type*} {G : Type*} [Field k] [Monoid G] :
    ∀ {m : ℕ}, (Fin (m + 1) → FDRep k G) → FDRep k G
  | 0, F => F 0
  | _ + 1, F => finBiprod (fun j ↦ F j.castSucc) ⊞ F (Fin.last _)

/-- Base case of `FDRep.finBiprod` for a singleton family. -/
@[simp]
theorem finBiprod_zero {k : Type*} {G : Type*} [Field k] [Monoid G]
    (F : Fin 1 → FDRep k G) :
    finBiprod F = F 0 :=
  (rfl)

/-- Inductive step of `FDRep.finBiprod` peeling off the last summand. -/
@[simp]
theorem finBiprod_succ {k : Type*} {G : Type*} [Field k] [Monoid G]
    {m : ℕ} (F : Fin (m + 2) → FDRep k G) :
    finBiprod F = (finBiprod (fun j ↦ F j.castSucc) ⊞ F (Fin.last _)) :=
  (rfl)

/-- Additivity of the character on `FDRep.finBiprod`. -/
theorem char_finBiprod {k : Type*} {G : Type*} [Field k] [Monoid G] :
    ∀ {m : ℕ} (F : Fin (m + 1) → FDRep k G) (g : G),
      (finBiprod F).character g = ∑ j : Fin (m + 1), (F j).character g
  | 0, F, g => by simp [finBiprod]
  | m + 1, F, g => by
    rw [finBiprod, FDRep.char_biprod, Pi.add_apply, char_finBiprod]
    exact (Fin.sum_univ_castSucc (fun j : Fin (m + 2) ↦ (F j).character g)).symm

private theorem char_permutationModuleFDRep_eq (R : Type*) [Field R] {n : ℕ} (μ : n.Partition)
    (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModuleFDRep (R := R) μ).character σ =
      (TauCeti.permutationModule (R := R) μ).ρ.character σ :=
  (TauCeti.char_permutationModuleFDRep μ σ).trans (TauCeti.char_permutationModule μ σ).symm

/-- **Two-row splitting $M^{(n - 2, 2)} \cong S^{(n - 2, 2)} \oplus M^{(n - 1, 1)}$ over
$\mathbb{Q}$**, for every $n \ge 4$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_two {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 2 hn) ≅
      TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n 2 hn) ⊞
        TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 1 (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_biprod, Pi.add_apply, ← TauCeti.spechtChar_cast,
    char_permutationModuleFDRep_eq, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℚ hn σ,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℚ (by omega : 2 * 1 ≤ n) σ,
    Fin.sum_univ_three, Fin.sum_univ_two]
  dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  ring

/-- **Two-row splitting $M^{(n - 2, 2)} \cong S^{(n - 2, 2)} \oplus M^{(n - 1, 1)}$ over
$\mathbb{C}$**, for every $n \ge 4$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn) ⊞
        TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_biprod, Pi.add_apply, TauCeti.character_spechtModuleℂ_intCast,
    char_permutationModuleFDRep_eq, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hn σ,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ (by omega : 2 * 1 ≤ n) σ,
    Fin.sum_univ_three, Fin.sum_univ_two]
  dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  ring

/-- **Complex standard splitting $M^{(n - 1, 1)} \cong S^{(n - 1, 1)} \oplus S^{(n)}$**, for
every $n \ge 2$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_one_ℂ {n : ℕ} (hn : 2 ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 1 hn) ⊞
        TauCeti.spechtModuleℂ (Nat.Partition.indiscrete n)) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [FDRep.char_biprod, Pi.add_apply, TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.character_spechtModuleℂ_intCast, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hn σ, Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [Nat.Partition.twoRow_zero, add_comm]

/-- **Young's rule for two-row permutation modules over $\mathbb{Q}$**: for every $2r \le n$,
$M^{(n - r, r)}$ is isomorphic to the direct sum of $S^{(n - j, j)}$ for $0 \le j \le r$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_sum {n r : ℕ} (hr : 2 * r ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n r hr) ≅
      finBiprod fun j : Fin (r + 1) ↦
        TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n j.val (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [char_finBiprod, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℚ hr σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact TauCeti.spechtChar_cast _ _

/-- **Young's rule for two-row permutation modules over $\mathbb{C}$**: for every $2r \le n$,
$M^{(n - r, r)}$ is isomorphic to the direct sum of $S_{\mathbb{C}}^{(n - j, j)}$ for
$0 \le j \le r$. -/
theorem nonempty_iso_permutationModuleFDRep_twoRow_sum_ℂ {n r : ℕ} (hr : 2 * r ≤ n) :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n r hr) ≅
      finBiprod fun j : Fin (r + 1) ↦
        TauCeti.spechtModuleℂ (Nat.Partition.twoRow n j.val (by omega))) := by
  refine FDRep.nonempty_iso_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [char_finBiprod, char_permutationModuleFDRep_eq,
    Representation.char_permutationModule_twoRow_eq_sum_spechtChar ℂ hr σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.character_spechtModuleℂ_intCast]

/-- **Characteristic polynomial factorization for $(n - 2, 2)$ over $\mathbb{Q}$**: for every
$n \ge 4$ and $\sigma \in S_n$,
$$\chi_{M^{(n - 2, 2)}}(\sigma; X)
= \chi_{S^{(n - 2, 2)}}(\sigma; X) \cdot \chi_{M^{(n - 1, 1)}}(\sigma; X).$$ -/
theorem charpoly_permutationModuleFDRep_twoRow_two {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly =
      ((TauCeti.spechtModule (R := ℚ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly *
        ((TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 1 (by omega))).ρ
          σ).charpoly := by
  obtain ⟨iso⟩ := nonempty_iso_permutationModuleFDRep_twoRow_two hn
  have hconj := FDRep.Iso.conj_ρ iso σ
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  exact hcp.symm.trans (charpoly_biprod _ _ σ)

/-- **Characteristic polynomial factorization for $(n - 2, 2)$ over $\mathbb{C}$**: for every
$n \ge 4$ and $\sigma \in S_n$,
$$\chi_{M_{\mathbb{C}}^{(n - 2, 2)}}(\sigma; X)
= \chi_{S_{\mathbb{C}}^{(n - 2, 2)}}(\sigma; X) \cdot
  \chi_{M_{\mathbb{C}}^{(n - 1, 1)}}(\sigma; X).$$ -/
theorem charpoly_permutationModuleFDRep_twoRow_two_ℂ {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly =
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly *
        ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 (by omega))).ρ
          σ).charpoly := by
  obtain ⟨iso⟩ := nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ hn
  have hconj := FDRep.Iso.conj_ρ iso σ
  have hcp := congrArg LinearMap.charpoly hconj
  rw [LinearEquiv.charpoly_conj] at hcp
  exact hcp.symm.trans (charpoly_biprod _ _ σ)

end FDRep

/-! ### Non-Vacuity and Sharpness Witnesses on $S_5$ -/

namespace Rep

/-- Concrete $S_5$ dimension witness: $\dim_{\mathbb{Q}} M^{(3, 2)} = \binom{5}{2} = 10$. -/
theorem finrank_permutationModule_twoRow_five_two :
    Module.finrank ℚ (TauCeti.permutationModule (R := ℚ)
      (Nat.Partition.twoRow 5 2 (by decide))).V = 10 :=
  (finrank_permutationModule_twoRow ℚ 5 2 (by decide)).trans (by decide)

end Rep

namespace FDRep

/-- Concrete $S_5$ complex splitting witness:
$M_{\mathbb{C}}^{(3, 2)} \cong S_{\mathbb{C}}^{(3, 2)} \oplus M_{\mathbb{C}}^{(4, 1)}$. -/
theorem nonempty_iso_permutationModuleFDRep_five_two_ℂ :
    Nonempty (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow 5 2 (by decide)) ≅
      TauCeti.spechtModuleℂ (Nat.Partition.twoRow 5 2 (by decide)) ⊞
        TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow 5 1 (by decide))) :=
  nonempty_iso_permutationModuleFDRep_twoRow_two_ℂ (n := 5) (by decide)

end FDRep
