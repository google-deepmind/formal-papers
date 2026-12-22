module

public import PaperLib.GroupTheory.HomotopyBraid.HomotopyBraidGroup
public import PaperLib.GroupTheory.HomotopyBraid.WeldedBraid

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Homotopy Welded Braid Groups, Faithfulness of the Artin Representation, and Classical Embedding

This module defines the $n$-strand homotopy welded braid group $hWB_n$
(`HomotopyWeldedBraidGroup n`) as the quotient of `WeldedBraidGroup n` by the self-virtualization
relations of Audoux–Bellingeri–Meilhan–Wagner, descends the strand-permutation homomorphism and
pure subgroup $hWPB_n$, proves under standard Lean axioms that the homotopy welded Artin
representation
`HomotopyWeldedBraidGroup.artinRep : HomotopyWeldedBraidGroup n →* MulAut (ReducedFreeGroup n)` is
well-defined and injective, establishes the head-subgroup sorting factorization and Graff's
fixed-point obstruction for the cyclic virtual braid $\lambda_n$, and constructs the injective
embedding `HomotopyWeldedBraidGroup.ofHomotopyBraid : HomotopyBraidGroup n →*
HomotopyWeldedBraidGroup n`.

## Main declarations

- `HomotopyWeldedBraidGroup.relSet`, `HomotopyWeldedBraidGroup.relNormal`,
  `HomotopyWeldedBraidGroup`, `HomotopyWeldedBraidGroup.mk`, `HomotopyWeldedBraidGroup.sigma`,
  `HomotopyWeldedBraidGroup.rho`, `HomotopyWeldedBraidGroup.chi`,
  `HomotopyWeldedBraidGroup.ofPerm`, `HomotopyWeldedBraidGroup.lambda`,
  `HomotopyWeldedBraidGroup.subsingleton_zero`, `HomotopyWeldedBraidGroup.subsingleton_one`:
  self-virtualization presentation and generators of $hWB_n$.
- `HomotopyWeldedBraidGroup.relNormal_le_pureSubgroup`, `HomotopyWeldedBraidGroup.permHom`,
  `HomotopyWeldedBraidGroup.pureSubgroup`, `HomotopyWeldedBraidGroup.pureSubgroup_eq_closure_chi`,
  `HomotopyWeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv`,
  `HomotopyWeldedBraidGroup.lambda_mul_chi_mul_lambda_inv`,
  `HomotopyWeldedBraidGroup.lambda_pow_self`, `HomotopyWeldedBraidGroup.orderOf_lambda`,
  `HomotopyWeldedBraidGroup.commute_chi_of_disjoint`,
  `HomotopyWeldedBraidGroup.commute_chi_same_tail`,
  `HomotopyWeldedBraidGroup.commute_chi_mul_chi`,
  `HomotopyWeldedBraidGroup.commute_chi_conj_chi`,
  `HomotopyWeldedBraidGroup.commute_chi_conj_chi_symm`:
  permutation homomorphism, pure subgroup, cyclic virtual braid order, descended McCool relations,
  and self-virtualization commutation laws.
- `HomotopyWeldedBraidGroup.relNormal_le_ker_weldedArtinRep`,
  `HomotopyWeldedBraidGroup.artinRep`, `HomotopyWeldedBraidGroup.artinRep_chi`,
  `HomotopyWeldedBraidGroup.artinRep_lambda`, `HomotopyWeldedBraidGroup.exists_conj_artinRep_of`,
  `HomotopyWeldedBraidGroup.topDegSum_magnusHom_artinRep`,
  `HomotopyWeldedBraidGroup.artinRep_lambda_ne_self_of_two_le`:
  homotopy welded Artin representation, top-degree Magnus invariance, and Graff's fixed-point
  obstruction.
- `HomotopyWeldedBraidGroup.headSubgroup`, `HomotopyWeldedBraidGroup.headRangeSubgroup`,
  `HomotopyWeldedBraidGroup.artinRep_of_mem_headSubgroup_ne`,
  `HomotopyWeldedBraidGroup.artinRep_injective_on_headSubgroup`,
  `HomotopyWeldedBraidGroup.headSubgroup_mul_comm_set`,
  `HomotopyWeldedBraidGroup.exists_headSubgroup_split`,
  `HomotopyWeldedBraidGroup.artinRep_injective`:
  head subgroups, head-sorting factorization, and (under standard Lean axioms) faithfulness of
  `artinRep`.
- `HomotopyWeldedBraidGroup.ofHomotopyBraid`, `HomotopyWeldedBraidGroup.ofHomotopyBraid_injective`,
  `HomotopyWeldedBraidGroup.artinRep_orderedGenProd_of_mem_range_ofHomotopyBraid`:
  injective classical-to-welded embedding $hB_n \hookrightarrow hWB_n$ and boundary monodromy
  invariance.
- `HomotopyWeldedBraidGroup.sigma_ne_rho_three`, `HomotopyWeldedBraidGroup.chi_ne_one_three`,
  `HomotopyWeldedBraidGroup.orderOf_lambda_three`: non-vacuity witnesses.

## References

* Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace HomotopyWeldedBraidGroup

/-! ### 1. Self-Virtualization Presentation, Generators, and Pure Subgroup -/

section Presentation

/-- The self-virtualization relator set in `WeldedBraidGroup n` (Audoux–Bellingeri–Meilhan–Wagner):
commutators of `chi i j hij` with pure conjugates of `chi i j hij` and `chi j i hij.symm`. -/
def relSet (n : ℕ) : Set (WeldedBraidGroup n) :=
  { x | ∃ (i j : Fin n) (hij : i ≠ j) (w : WeldedBraidGroup n),
      w ∈ WeldedBraidGroup.pureSubgroup n ∧
      (x = ⁅WeldedBraidGroup.chi i j hij, w * WeldedBraidGroup.chi i j hij * w⁻¹⁆ ∨
       x = ⁅WeldedBraidGroup.chi i j hij, w * WeldedBraidGroup.chi j i hij.symm * w⁻¹⁆) }

/-- Definitional formula for `relSet n`. -/
lemma relSet_def (n : ℕ) :
    relSet n = { x | ∃ (i j : Fin n) (hij : i ≠ j) (w : WeldedBraidGroup n),
      w ∈ WeldedBraidGroup.pureSubgroup n ∧
      (x = ⁅WeldedBraidGroup.chi i j hij, w * WeldedBraidGroup.chi i j hij * w⁻¹⁆ ∨
       x = ⁅WeldedBraidGroup.chi i j hij, w * WeldedBraidGroup.chi j i hij.symm * w⁻¹⁆) } := (rfl)

/-- The normal closure of the self-virtualization relators `relSet n` in `WeldedBraidGroup n`. -/
def relNormal (n : ℕ) : Subgroup (WeldedBraidGroup n) := Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `WeldedBraidGroup n`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation
end HomotopyWeldedBraidGroup

/-- The $n$-strand homotopy welded braid group $hWB_n$, defined as the quotient of
`WeldedBraidGroup n` by the self-virtualization normal subgroup
`HomotopyWeldedBraidGroup.relNormal n`. -/
abbrev HomotopyWeldedBraidGroup (n : ℕ) : Type :=
  WeldedBraidGroup n ⧸ HomotopyWeldedBraidGroup.relNormal n

namespace HomotopyWeldedBraidGroup

section Basic

/-- The canonical quotient homomorphism `WeldedBraidGroup n →* HomotopyWeldedBraidGroup n`. -/
def mk (n : ℕ) : WeldedBraidGroup n →* HomotopyWeldedBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- A welded braid vanishes in `HomotopyWeldedBraidGroup n` iff it belongs to `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {w : WeldedBraidGroup n} : mk n w = 1 ↔ w ∈ relNormal n :=
  QuotientGroup.eq_one_iff w

/-- Quotient induction principle for `HomotopyWeldedBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : HomotopyWeldedBraidGroup n → Prop}
    (b : HomotopyWeldedBraidGroup n) (h : ∀ w : WeldedBraidGroup n, P (mk n w)) : P b :=
  Quotient.inductionOn b h

/-- The `i`-th classical Artin crossing generator $\sigma_i \in hWB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : HomotopyWeldedBraidGroup n :=
  mk n (WeldedBraidGroup.sigma i)

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (WeldedBraidGroup.sigma i) := (rfl)

/-- The `i`-th virtual (permutation) crossing generator $\rho_i \in hWB_n$. -/
def rho {n : ℕ} (i : Fin (n - 1)) : HomotopyWeldedBraidGroup n :=
  mk n (WeldedBraidGroup.rho i)

/-- Definitional formula for `rho i`. -/
lemma rho_def {n : ℕ} (i : Fin (n - 1)) : rho i = mk n (WeldedBraidGroup.rho i) := (rfl)

/-- The elementary pure homotopy welded braid generator $\chi_{i,j} \in hWB_n$. -/
def chi {n : ℕ} (i j : Fin n) (hij : i ≠ j) : HomotopyWeldedBraidGroup n :=
  mk n (WeldedBraidGroup.chi i j hij)

/-- Definitional formula for `chi i j hij`. -/
lemma chi_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    chi i j hij = mk n (WeldedBraidGroup.chi i j hij) := (rfl)

/-- Canonical virtual permutation section `Equiv.Perm (Fin n) →* HomotopyWeldedBraidGroup n`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* HomotopyWeldedBraidGroup n :=
  (mk n).comp (WeldedBraidGroup.ofPerm n)

/-- Definitional formula for `ofPerm n`. -/
lemma ofPerm_def (n : ℕ) : ofPerm n = (mk n).comp (WeldedBraidGroup.ofPerm n) := (rfl)

/-- Evaluating `ofPerm n` on an adjacent transposition gives `rho i`. -/
@[simp, grind =] theorem ofPerm_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPerm n (TauCeti.BraidGroup.transposition i) = rho i := by
  rw [ofPerm_def, MonoidHom.comp_apply, WeldedBraidGroup.ofPerm_transposition, rho_def]

/-- The cyclic virtual homotopy welded braid $\lambda_n = \rho_0 \cdots \rho_{n-2} \in hWB_n$. -/
def lambda (n : ℕ) : HomotopyWeldedBraidGroup n := mk n (WeldedBraidGroup.lambda n)

/-- Definitional formula for `lambda n`. -/
lemma lambda_def (n : ℕ) : lambda n = mk n (WeldedBraidGroup.lambda n) := (rfl)

/-- The virtual permutation embedding sends `TauCeti.BraidGroup.cyclicShiftPerm n` to `lambda n`. -/
theorem ofPerm_cyclicShiftPerm (n : ℕ) :
    ofPerm n (TauCeti.BraidGroup.cyclicShiftPerm n) = lambda n := by
  rw [ofPerm_def, MonoidHom.comp_apply, WeldedBraidGroup.ofPerm_cyclicShiftPerm, lambda_def]

/-- On zero strands, `HomotopyWeldedBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (HomotopyWeldedBraidGroup 0) :=
  ⟨fun a b ↦ by
    induction a with | h x => induction b with | h y =>
    exact congrArg (mk 0) (WeldedBraidGroup.subsingleton_zero.elim x y)⟩

/-- On one strand, `HomotopyWeldedBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (HomotopyWeldedBraidGroup 1) :=
  ⟨fun a b ↦ by
    induction a with | h x => induction b with | h y =>
    exact congrArg (mk 1) (WeldedBraidGroup.subsingleton_one.elim x y)⟩

/-- Every self-virtualization relation lies in `WeldedBraidGroup.pureSubgroup n`. -/
theorem relNormal_le_pureSubgroup (n : ℕ) :
    relNormal n ≤ WeldedBraidGroup.pureSubgroup n := by
  have hnorm : (WeldedBraidGroup.pureSubgroup n).Normal :=
    ⟨fun g hg h ↦ by
      rw [WeldedBraidGroup.mem_pureSubgroup_iff, map_mul, map_mul, map_inv,
        WeldedBraidGroup.mem_pureSubgroup_iff.mp hg, mul_one, mul_inv_cancel]⟩
  rw [relNormal_def]; refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨i, j, hij, w, hw, rfl | rfl⟩ <;>
    simp [WeldedBraidGroup.mem_pureSubgroup_iff,
      WeldedBraidGroup.mem_pureSubgroup_iff.mp (WeldedBraidGroup.chi_mem_pureSubgroup i j hij),
      WeldedBraidGroup.mem_pureSubgroup_iff.mp (WeldedBraidGroup.chi_mem_pureSubgroup j i hij.symm),
      WeldedBraidGroup.mem_pureSubgroup_iff.mp hw]

/-- The strand-permutation homomorphism `HomotopyWeldedBraidGroup n →* Equiv.Perm (Fin n)`
descending `WeldedBraidGroup.permHom n`. -/
def permHom (n : ℕ) : HomotopyWeldedBraidGroup n →* Equiv.Perm (Fin n) :=
  QuotientGroup.lift (relNormal n) (WeldedBraidGroup.permHom n) fun _ hw ↦
    WeldedBraidGroup.mem_pureSubgroup_iff.mp (relNormal_le_pureSubgroup n hw)

/-- Evaluating `permHom n` on `mk n w` recovers `WeldedBraidGroup.permHom n w`. -/
@[simp, grind =] theorem permHom_mk (n : ℕ) (w : WeldedBraidGroup n) :
    permHom n (mk n w) = WeldedBraidGroup.permHom n w := by rfl

/-- Evaluating `permHom n` on `sigma i` gives `TauCeti.BraidGroup.transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = TauCeti.BraidGroup.transposition i := by
  rw [sigma_def, permHom_mk, WeldedBraidGroup.permHom_sigma]

/-- Evaluating `permHom n` on `rho i` gives `TauCeti.BraidGroup.transposition i`. -/
@[simp, grind =] theorem permHom_rho {n : ℕ} (i : Fin (n - 1)) :
    permHom n (rho i) = TauCeti.BraidGroup.transposition i := by
  rw [rho_def, permHom_mk, WeldedBraidGroup.permHom_rho]

/-- Evaluating `permHom n (ofPerm n π)` returns `π`. -/
@[simp, grind =] theorem permHom_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHom n (ofPerm n π) = π := by
  rw [ofPerm_def, MonoidHom.comp_apply, permHom_mk, WeldedBraidGroup.permHom_ofPerm]

/-- The strand permutation of `lambda n` is `TauCeti.BraidGroup.cyclicShiftPerm n`. -/
@[simp, grind =] theorem permHom_lambda (n : ℕ) :
    permHom n (lambda n) = TauCeti.BraidGroup.cyclicShiftPerm n := by
  rw [lambda_def, permHom_mk, WeldedBraidGroup.permHom_lambda]

/-- The virtual permutation section `ofPerm n` is injective. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (ofPerm n) :=
  Function.LeftInverse.injective (permHom_ofPerm (n := n))

/-- The strand-permutation homomorphism `permHom n` is surjective. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom n) :=
  Function.RightInverse.surjective (permHom_ofPerm (n := n))

/-- The pure homotopy welded braid group $hWPB_n = \ker(\bar{\pi}_n^W)$. -/
def pureSubgroup (n : ℕ) : Subgroup (HomotopyWeldedBraidGroup n) := (permHom n).ker

/-- Membership in `pureSubgroup n` is triviality of `permHom n`. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {b : HomotopyWeldedBraidGroup n} :
    b ∈ pureSubgroup n ↔ permHom n b = 1 := MonoidHom.mem_ker

/-- A welded braid projects into `pureSubgroup n` iff it lies in `WeldedBraidGroup.pureSubgroup n`.
-/
theorem mk_mem_pureSubgroup_iff {n : ℕ} {w : WeldedBraidGroup n} :
    mk n w ∈ pureSubgroup n ↔ w ∈ WeldedBraidGroup.pureSubgroup n := by
  rw [mem_pureSubgroup_iff, permHom_mk, WeldedBraidGroup.mem_pureSubgroup_iff]

/-- Every elementary generator `chi i j hij` lies in `pureSubgroup n`. -/
theorem chi_mem_pureSubgroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    chi i j hij ∈ pureSubgroup n :=
  mk_mem_pureSubgroup_iff.mpr (WeldedBraidGroup.chi_mem_pureSubgroup i j hij)

/-- The pure homotopy welded braid group `pureSubgroup n` is generated by all `chi i j hij`. -/
theorem pureSubgroup_eq_closure_chi (n : ℕ) :
    pureSubgroup n =
      Subgroup.closure { x | ∃ (i j : Fin n) (hij : i ≠ j), x = chi i j hij } := by
  have himg : { x : HomotopyWeldedBraidGroup n | ∃ (i j : Fin n) (hij : i ≠ j), x = chi i j hij } =
      mk n '' { y : WeldedBraidGroup n | ∃ (i j : Fin n) (hij : i ≠ j),
        y = WeldedBraidGroup.chi i j hij } := by
    ext x; constructor
    · rintro ⟨i, j, hij, rfl⟩; exact ⟨WeldedBraidGroup.chi i j hij, ⟨i, j, hij, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩; exact ⟨i, j, hij, rfl⟩
  rw [himg, ← MonoidHom.map_closure, ← WeldedBraidGroup.pureSubgroup_eq_closure_chi]
  ext b; constructor
  · intro hb; obtain ⟨w, rfl⟩ := mk_surjective n b; exact ⟨w, mk_mem_pureSubgroup_iff.mp hb, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact mk_mem_pureSubgroup_iff.mpr hw

/-- Conjugating `chi i j hij` by `ofPerm n π` transports its indices via `π`. -/
theorem ofPerm_mul_chi_mul_ofPerm_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i ≠ j) :
    ofPerm n π * chi i j hij * (ofPerm n π)⁻¹ = chi (π i) (π j) (π.injective.ne hij) := by
  rw [ofPerm_def, MonoidHom.comp_apply, chi_def, chi_def, ← map_inv, ← map_mul, ← map_mul,
    WeldedBraidGroup.ofPerm_mul_chi_mul_ofPerm_inv]

/-- Conjugating `chi i j hij` by `lambda n` shifts both indices cyclically. -/
theorem lambda_mul_chi_mul_lambda_inv {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    lambda n * chi i j hij * (lambda n)⁻¹ =
      chi (TauCeti.BraidGroup.cyclicShiftPerm n i) (TauCeti.BraidGroup.cyclicShiftPerm n j)
        ((TauCeti.BraidGroup.cyclicShiftPerm n).injective.ne hij) := by
  rw [← ofPerm_cyclicShiftPerm, ofPerm_mul_chi_mul_ofPerm_inv]

/-- The $n$-th power of `lambda n` is `1` in `HomotopyWeldedBraidGroup n`. -/
@[simp, grind =] theorem lambda_pow_self (n : ℕ) : lambda n ^ n = 1 := by
  rw [lambda_def, ← map_pow, WeldedBraidGroup.lambda_pow_self, map_one]

/-- For every `1 ≤ n`, the cyclic virtual braid `lambda n` has exact order `n`. -/
theorem orderOf_lambda {n : ℕ} (hn : 1 ≤ n) : orderOf (lambda n) = n := by
  rw [← ofPerm_cyclicShiftPerm, orderOf_injective (ofPerm n) (ofPerm_injective n),
    ← orderOf_injective (WeldedBraidGroup.ofPerm n) (WeldedBraidGroup.ofPerm_injective n),
    WeldedBraidGroup.ofPerm_cyclicShiftPerm, WeldedBraidGroup.orderOf_lambda hn]

/-- First McCool relation in `HomotopyWeldedBraidGroup n`: generators on disjoint pairs commute. -/
theorem commute_chi_of_disjoint {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (chi i j hij) (chi k l hkl) :=
  (WeldedBraidGroup.commute_chi_of_disjoint hij hkl hik hil hjk hjl).map (mk n)

/-- Second McCool relation in `HomotopyWeldedBraidGroup n`: generators with equal tail commute. -/
theorem commute_chi_same_tail {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hkj : k ≠ j) (hik : i ≠ k) :
    Commute (chi i j hij) (chi k j hkj) :=
  (WeldedBraidGroup.commute_chi_same_tail hij hkj hik).map (mk n)

/-- Third McCool relation in `HomotopyWeldedBraidGroup n`: `chi i k * chi j k` commutes with
`chi i j` for distinct `i, j, k`. -/
theorem commute_chi_mul_chi {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Commute (chi i k hik * chi j k hjk) (chi i j hij) := by
  rw [chi_def, chi_def, chi_def, ← map_mul]
  exact (WeldedBraidGroup.commute_chi_mul_chi hij hjk hik).map (mk n)

/-- First self-virtualization relation: `chi i j hij` commutes with every pure conjugate of
itself. -/
theorem commute_chi_conj_chi {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    {w : HomotopyWeldedBraidGroup n} (hw : w ∈ pureSubgroup n) :
    Commute (chi i j hij) (w * chi i j hij * w⁻¹) := by
  obtain ⟨w₀, rfl⟩ := mk_surjective n w
  rw [← commutatorElement_eq_one_iff_commute, chi_def, ← map_inv, ← map_mul, ← map_mul,
    ← map_commutatorElement, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure ⟨i, j, hij, w₀, mk_mem_pureSubgroup_iff.mp hw, Or.inl rfl⟩

/-- Second self-virtualization relation: `chi i j hij` commutes with every pure conjugate of
`chi j i hij.symm`. -/
theorem commute_chi_conj_chi_symm {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    {w : HomotopyWeldedBraidGroup n} (hw : w ∈ pureSubgroup n) :
    Commute (chi i j hij) (w * chi j i hij.symm * w⁻¹) := by
  obtain ⟨w₀, rfl⟩ := mk_surjective n w
  rw [← commutatorElement_eq_one_iff_commute, chi_def, chi_def, ← map_inv, ← map_mul, ← map_mul,
    ← map_commutatorElement, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure ⟨i, j, hij, w₀, mk_mem_pureSubgroup_iff.mp hw, Or.inr rfl⟩

end Basic

/-! ### 2. Homotopy Welded Artin Representation and Graff's Fixed-Point Obstruction -/

section ArtinRep

open ReducedFreeGroup ReducedMagnusAlg

private lemma hasLetter_zsmul {n : ℕ} {i : Fin n} {a : ReducedMagnusAlg n} (k : ℤ)
    (ha : HasLetter i a) : HasLetter i (k • a) := fun w hw ↦
  ha w (right_ne_zero_of_mul (by rwa [coeff_zsmul] at hw))

private lemma hasLetter_sum {n : ℕ} {ι : Type*} {i : Fin n} (s : Finset ι)
    (f : ι → ReducedMagnusAlg n) (hf : ∀ x ∈ s, HasLetter i (f x)) :
    HasLetter i (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasLetter_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact hasLetter_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private lemma magnusAut_chi_var {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij) (var k) =
      if k = i then var i + var i * var j - var j * var i else var k := by
  have hm := WeldedBraidGroup.magnusAut_magnusHom (WeldedBraidGroup.chi i j hij) (of k)
  rw [magnusHom_of, val_genUnit, map_add, map_one, WeldedBraidGroup.artinRep_chi] at hm
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, map_mul, map_inv, magnusHom_of, Units.val_mul, val_genUnit,
      inv_genUnit] at hm ⊢
    have hjij : var j * var k * var j = 0 :=
      mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var j)) (hasLetter_var j)
    refine add_left_cancel (a := (1 : ReducedMagnusAlg n)) ?_
    rw [hm]; simp only [sub_mul, add_mul, mul_add, one_mul, mul_one, var_mul_var_self, hjij]; abel
  · simp only [hki, ↓reduceIte, magnusHom_of, val_genUnit] at hm ⊢; exact add_left_cancel hm

private lemma hasLetter_magnusAut_chi_sub_self {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (a : ReducedMagnusAlg n) :
    HasLetter i (WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij) a - a) ∧
      HasLetter j (WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij) a - a) := by
  set C := WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij)
  have hvar : ∀ k : Fin n, HasLetter i (C (var k) - var k) ∧ HasLetter j (C (var k) - var k) :=
    fun k ↦ by
      rw [show C (var k) = _ from magnusAut_chi_var i j hij k]
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]
        rw [show var k + var k * var j - var j * var k - var k =
            var k * var j - var j * var k by abel]
        exact ⟨hasLetter_sub (hasLetter_mul_left (hasLetter_var k))
            (hasLetter_mul_right (hasLetter_var k)),
          hasLetter_sub (hasLetter_mul_right (hasLetter_var j))
            (hasLetter_mul_left (hasLetter_var j))⟩
      · simp only [hki, ↓reduceIte, sub_self]; exact ⟨hasLetter_zero i, hasLetter_zero j⟩
  have hbasis : ∀ w : NodupeWord n,
      HasLetter i (C (basis w) - basis w) ∧ HasLetter j (C (basis w) - basis w) := by
    rintro ⟨l, hl⟩; induction l with
    | nil => simp only [basis_nil, map_one, sub_self]; exact ⟨hasLetter_zero i, hasLetter_zero j⟩
    | cons c t ih =>
      have hdecomp : ∀ x y : ReducedMagnusAlg n,
          C (x * y) - x * y = (C x - x) * C y + x * (C y - y) := fun x y ↦ by
        rw [map_mul, sub_mul, mul_sub]; abel
      rw [basis_cons c ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1, hdecomp]
      have hx := hvar c; have hy := ih (List.nodup_cons.mp hl).2
      exact ⟨hasLetter_add (hasLetter_mul_left hx.1) (hasLetter_mul_right hy.1),
        hasLetter_add (hasLetter_mul_left hx.2) (hasLetter_mul_right hy.2)⟩
  rw [eq_sum_coeff_smul_basis a, map_sum, ← Finset.sum_sub_distrib]
  exact ⟨hasLetter_sum Finset.univ _ fun w _ ↦ by
      rw [map_zsmul, ← smul_sub]; exact hasLetter_zsmul _ (hbasis w).1,
    hasLetter_sum Finset.univ _ fun w _ ↦ by
      rw [map_zsmul, ← smul_sub]; exact hasLetter_zsmul _ (hbasis w).2⟩

private lemma magnusAut_chi_eq_self_of_hasLetter {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    {a : ReducedMagnusAlg n} (hj : HasLetter j a) :
    WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij) a = a := by
  set C := WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij)
  have hfix_not_mem : ∀ (l : List (Fin n)) (hl : l.Nodup), i ∉ l →
      C (basis ⟨l, hl⟩) = basis ⟨l, hl⟩ := fun l hl hi ↦ by
    induction l with
    | nil => rw [basis_nil, map_one]
    | cons c t ih =>
      have hci : c ≠ i := fun h ↦ hi (h ▸ List.mem_cons_self)
      have hCc : C (var c) = var c := by
        rw [show C (var c) = _ from magnusAut_chi_var i j hij c]; simp [hci]
      rw [basis_cons c ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1, map_mul, hCc,
        ih (List.nodup_cons.mp hl).2 (fun h ↦ hi (List.mem_cons_of_mem c h))]
  have hbasis : ∀ w : NodupeWord n, j ∈ w.val → C (basis w) = basis w := fun w hjw ↦ by
    by_cases hiw : i ∈ w.val
    · obtain ⟨l₁, l₂, hw⟩ := List.append_of_mem hiw
      have hnd : (l₁ ++ i :: l₂).Nodup := hw ▸ w.property
      have hdisj := List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
      have hl₁ := (List.nodup_append.mp hnd).1
      have hl₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
      have hi₁ : i ∉ l₁ := fun h ↦ hdisj h List.mem_cons_self
      have hi₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hbase : basis ⟨l₁, hl₁⟩ * var i * basis ⟨l₂, hl₂⟩ = basis w := by
        rw [mul_assoc, ← basis_cons i ⟨l₂, hl₂⟩ hi₂, basis_mul_basis_of_disjoint hdisj]
        exact congrArg basis (Subtype.ext hw.symm)
      have hCi : C (var i) = var i + (var i * var j - var j * var i) := by
        rw [show C (var i) = _ from magnusAut_chi_var i j hij i]; simp only [↓reduceIte]; abel
      have hj_side : j ∈ l₁ ∨ j ∈ l₂ := by
        rw [hw, List.mem_append, List.mem_cons] at hjw
        rcases hjw with h | h | h; exacts [Or.inl h, absurd h.symm hij, Or.inr h]
      have hcomm_j : HasLetter j (var i * var j - var j * var i) :=
        hasLetter_sub (hasLetter_mul_right (hasLetter_var j))
          (hasLetter_mul_left (hasLetter_var j))
      have hzero : basis ⟨l₁, hl₁⟩ * (var i * var j - var j * var i) * basis ⟨l₂, hl₂⟩ = 0 := by
        rcases hj_side with hm | hm
        · rw [mul_eq_zero_of_hasLetter (fun u hu ↦ by
              rw [coeff_basis] at hu; split_ifs at hu with h; exacts [h ▸ hm, absurd rfl hu])
              hcomm_j, zero_mul]
        · rw [mul_assoc, mul_eq_zero_of_hasLetter hcomm_j (fun u hu ↦ by
              rw [coeff_basis] at hu; split_ifs at hu with h; exacts [h ▸ hm, absurd rfl hu]),
            mul_zero]
      rw [← hbase, map_mul, map_mul, hfix_not_mem l₁ hl₁ hi₁, hfix_not_mem l₂ hl₂ hi₂, hCi,
        mul_add, add_mul, hzero, add_zero]
    · exact hfix_not_mem w.val w.property hiw
  conv_lhs => rw [eq_sum_coeff_smul_basis a]
  conv_rhs => rw [eq_sum_coeff_smul_basis a]
  rw [map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [map_zsmul]
  by_cases hw : a.coeff w = 0; · simp [hw]
  · rw [hbasis w (hj w hw)]

private lemma commute_magnusAut_chi_conj {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {w c : WeldedBraidGroup n} (hw : w ∈ WeldedBraidGroup.pureSubgroup n)
    (hc : c = WeldedBraidGroup.chi i j hij ∨ c = WeldedBraidGroup.chi j i hij.symm) :
    Commute (WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij))
      (WeldedBraidGroup.magnusAut n (w * c * w⁻¹)) := by
  set A := WeldedBraidGroup.magnusAut n (WeldedBraidGroup.chi i j hij)
  set C₀ := WeldedBraidGroup.magnusAut n c
  set W := WeldedBraidGroup.magnusAut n w; set Winv := WeldedBraidGroup.magnusAut n w⁻¹
  set B := WeldedBraidGroup.magnusAut n (w * c * w⁻¹)
  have hWWinv : ∀ a, W (Winv a) = a := fun a ↦ by
    change (W * Winv) a = a; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  have hB_sub : ∀ a, B a - a = W (C₀ (Winv a) - Winv a) := fun a ↦ by
    rw [map_sub, hWWinv]; change WeldedBraidGroup.magnusAut n (w * c * w⁻¹) a - a = _
    rw [map_mul, map_mul]; rfl
  have hC₀_let : ∀ a, HasLetter i (C₀ a - a) ∧ HasLetter j (C₀ a - a) := fun a ↦ by
    rcases hc with rfl | rfl
    · exact hasLetter_magnusAut_chi_sub_self i j hij a
    · exact (hasLetter_magnusAut_chi_sub_self j i hij.symm a).symm
  have hC₀_fix : ∀ a, HasLetter i a → HasLetter j a → C₀ a = a := fun a hi hj ↦ by
    rcases hc with rfl | rfl
    · exact magnusAut_chi_eq_self_of_hasLetter i j hij hj
    · exact magnusAut_chi_eq_self_of_hasLetter j i hij.symm hi
  have hwinv : w⁻¹ ∈ WeldedBraidGroup.pureSubgroup n := Subgroup.inv_mem _ hw
  refine RingEquiv.ext fun a ↦ ?_; change A (B a) = B (A a)
  have h1 : A (B a - a) = B a - a :=
    magnusAut_chi_eq_self_of_hasLetter i j hij
      (hB_sub a ▸ WeldedBraidGroup.hasLetter_magnusAut_of_mem_pureSubgroup hw (hC₀_let (Winv a)).2)
  have h2 : B (A a - a) = A a - a := sub_eq_zero.mp <| by
    rw [hB_sub, hC₀_fix (Winv (A a - a))
      (WeldedBraidGroup.hasLetter_magnusAut_of_mem_pureSubgroup hwinv
        (hasLetter_magnusAut_chi_sub_self i j hij a).1)
      (WeldedBraidGroup.hasLetter_magnusAut_of_mem_pureSubgroup hwinv
        (hasLetter_magnusAut_chi_sub_self i j hij a).2), sub_self, map_zero]
  rw [map_sub] at h1 h2
  have h1' : A (B a) = A a + B a - a := by
    rw [← sub_eq_zero]; convert sub_eq_zero.mpr h1 using 1; abel
  have h2' : B (A a) = A a + B a - a := by
    rw [← sub_eq_zero]; convert sub_eq_zero.mpr h2 using 1; abel
  rw [h1', h2']

/-- Under standard Lean axioms, descent theorem: every self-virtualization relator acts trivially
on
`ReducedFreeGroup n` under `WeldedBraidGroup.artinRep n`. -/
theorem relNormal_le_ker_weldedArtinRep (n : ℕ) :
    relNormal n ≤ (WeldedBraidGroup.artinRep n).ker := by
  rw [relNormal_def]; refine Subgroup.normalClosure_le_normal ?_
  rintro x ⟨i, j, hij, w, hw, hx⟩; rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have hmag : WeldedBraidGroup.magnusAut n x = 1 := by
    rcases hx with rfl | rfl
    · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact commute_magnusAut_chi_conj hij hw (Or.inl rfl)
    · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact commute_magnusAut_chi_conj hij hw (Or.inr rfl)
  refine MulEquiv.toMonoidHom_injective (ReducedFreeGroup.hom_ext fun k ↦
    ReducedFreeGroup.magnusHom_injective n (Units.ext ?_))
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
    ← WeldedBraidGroup.magnusAut_magnusHom, hmag]; rfl

/-- The homotopy welded Artin representation
`HomotopyWeldedBraidGroup n →* MulAut (ReducedFreeGroup n)`, descending
`WeldedBraidGroup.artinRep n`. -/
def artinRep (n : ℕ) : HomotopyWeldedBraidGroup n →* MulAut (ReducedFreeGroup n) :=
  QuotientGroup.lift (relNormal n) (WeldedBraidGroup.artinRep n)
    (relNormal_le_ker_weldedArtinRep n)

/-- Evaluating `artinRep n` on `mk n w` recovers `WeldedBraidGroup.artinRep n w`. -/
@[simp, grind =] theorem artinRep_mk (n : ℕ) (w : WeldedBraidGroup n) :
    artinRep n (mk n w) = WeldedBraidGroup.artinRep n w := by rfl

/-- Under `artinRep n`, `sigma i` acts by `ReducedFreeGroup.graffArtinAut i`. -/
@[simp, grind =] theorem artinRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i) = ReducedFreeGroup.graffArtinAut i := by
  rw [sigma_def, artinRep_mk, WeldedBraidGroup.artinRep_sigma]

/-- Under `artinRep n`, `rho i` acts by `ReducedFreeGroup.permAut (transposition i)`. -/
@[simp, grind =] theorem artinRep_rho {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (rho i) = ReducedFreeGroup.permAut (TauCeti.BraidGroup.transposition i) := by
  rw [rho_def, artinRep_mk, WeldedBraidGroup.artinRep_rho]

/-- Under `artinRep n`, `ofPerm n π` acts by `ReducedFreeGroup.permAut π`. -/
@[simp, grind =] theorem artinRep_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    artinRep n (ofPerm n π) = ReducedFreeGroup.permAut π := by
  rw [ofPerm_def, MonoidHom.comp_apply, artinRep_mk, WeldedBraidGroup.artinRep_ofPerm]

/-- Action of `chi i j hij` under `artinRep n`: conjugates `of i` by `of j` and fixes `of k`
for $k \neq i$. -/
theorem artinRep_chi {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : Fin n) :
    artinRep n (chi i j hij) (ReducedFreeGroup.of k) =
      if k = i then (ReducedFreeGroup.of j)⁻¹ * ReducedFreeGroup.of i * ReducedFreeGroup.of j
      else ReducedFreeGroup.of k := by
  rw [chi_def, artinRep_mk, WeldedBraidGroup.artinRep_chi]

/-- Under `artinRep n`, `lambda n` acts as the cyclic generator permutation automorphism. -/
@[simp, grind =] theorem artinRep_lambda (n : ℕ) :
    artinRep n (lambda n) = ReducedFreeGroup.permAut (TauCeti.BraidGroup.cyclicShiftPerm n) := by
  rw [← ofPerm_cyclicShiftPerm, artinRep_ofPerm]

/-- Every homotopy welded braid `b` sends each generator `of i` to a conjugate of
`of (permHom n b i)` under `artinRep n`. -/
theorem exists_conj_artinRep_of {n : ℕ} (b : HomotopyWeldedBraidGroup n) (i : Fin n) :
    ∃ w : ReducedFreeGroup n,
      artinRep n b (ReducedFreeGroup.of i) =
        w * ReducedFreeGroup.of (permHom n b i) * w⁻¹ := by
  induction b with | h x => exact WeldedBraidGroup.exists_conj_artinRep_of x i

/-- Every homotopy welded braid preserves the top-degree Magnus coefficient sum of any element of
`ReducedFreeGroup n`. -/
theorem topDegSum_magnusHom_artinRep {n : ℕ} (b : HomotopyWeldedBraidGroup n)
    (g : ReducedFreeGroup n) :
    topDegSum n (magnusHom n (artinRep n b g)).val = topDegSum n (magnusHom n g).val := by
  induction b with | h x => exact WeldedBraidGroup.topDegSum_magnusHom_artinRep x g

/-- Graff's algebraic fixed-point obstruction: for `2 ≤ n` and any homotopy welded braid `β`,
the cyclic virtual braid `lambda n` never fixes `artinRep n β (orderedGenProd n)`. -/
theorem artinRep_lambda_ne_self_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (β : HomotopyWeldedBraidGroup n) :
    artinRep n (lambda n) (artinRep n β (ReducedFreeGroup.orderedGenProd n)) ≠
      artinRep n β (ReducedFreeGroup.orderedGenProd n) := by
  intro h
  have hmag : permAlgAut (TauCeti.BraidGroup.cyclicShiftPerm n)
      (magnusHom n (artinRep n β (orderedGenProd n))).val =
      (magnusHom n (artinRep n β (orderedGenProd n))).val := by
    rw [← magnusHom_permAut, ← artinRep_lambda, h]
  have hdvd := dvd_topDegSum_of_permAlgAut_eq hmag
  rw [topDegSum_magnusHom_artinRep, topDegSum_magnusHom_orderedGenProd] at hdvd
  have hord : orderOf (TauCeti.BraidGroup.cyclicShiftPerm n) = n := by
    rw [← orderOf_injective (ofPerm n) (ofPerm_injective n), ofPerm_cyclicShiftPerm,
      orderOf_lambda (by omega)]
  rw [hord] at hdvd
  have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

end ArtinRep

/-! ### 3. Head Subgroups, Head-Sorting Factorization, and Faithfulness of `artinRep` -/

section HeadSubgroupsAndFaithfulness

open ReducedFreeGroup ReducedMagnusAlg

/-- The `i`-th head subgroup $\bar{U}_i = \langle \chi_{i,j} \mid j \neq i \rangle \le hWB_n$. -/
def headSubgroup (n : ℕ) (i : Fin n) : Subgroup (HomotopyWeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ (j : Fin n) (hij : i ≠ j), x = chi i j hij }

/-- Every generator `chi i j hij` belongs to `headSubgroup n i`. -/
theorem chi_mem_headSubgroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    chi i j hij ∈ headSubgroup n i := Subgroup.subset_closure ⟨j, hij, rfl⟩

/-- Every head subgroup `headSubgroup n i` is contained in `pureSubgroup n`. -/
theorem headSubgroup_le_pureSubgroup (n : ℕ) (i : Fin n) :
    headSubgroup n i ≤ pureSubgroup n := by
  refine (Subgroup.closure_le _).2 ?_; rintro _ ⟨j, hij, rfl⟩; exact chi_mem_pureSubgroup i j hij

/-- Conjugating `headSubgroup n i` by `ofPerm n π` lands in `headSubgroup n (π i)`. -/
theorem ofPerm_mul_headSubgroup_mul_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n)
    {u : HomotopyWeldedBraidGroup n} (hu : u ∈ headSubgroup n i) :
    ofPerm n π * u * (ofPerm n π)⁻¹ ∈ headSubgroup n (π i) := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ ihx ihy ↦ by
      rw [show ofPerm n π * (x * y) * (ofPerm n π)⁻¹ =
          (ofPerm n π * x * (ofPerm n π)⁻¹) * (ofPerm n π * y * (ofPerm n π)⁻¹) by group]
      exact (headSubgroup n (π i)).mul_mem ihx ihy)
    (fun x _ ihx ↦ by
      rw [show ofPerm n π * x⁻¹ * (ofPerm n π)⁻¹ =
          (ofPerm n π * x * (ofPerm n π)⁻¹)⁻¹ by group]
      exact (headSubgroup n (π i)).inv_mem ihx) hu
  rcases hx with ⟨j, hij, rfl⟩; rw [ofPerm_mul_chi_mul_ofPerm_inv]
  exact chi_mem_headSubgroup (π i) (π j) (π.injective.ne hij)

/-- Conjugating `headSubgroup n i` by `lambda n` shifts its head index by `cyclicShiftPerm n`. -/
theorem lambda_mul_headSubgroup_mul_inv {n : ℕ} (i : Fin n) {u : HomotopyWeldedBraidGroup n}
    (hu : u ∈ headSubgroup n i) :
    lambda n * u * (lambda n)⁻¹ ∈ headSubgroup n (TauCeti.BraidGroup.cyclicShiftPerm n i) := by
  rw [← ofPerm_cyclicShiftPerm]; exact ofPerm_mul_headSubgroup_mul_inv _ i hu

/-- Every element of `headSubgroup n i` fixes `ReducedFreeGroup.of k` for `k ≠ i` under
`artinRep n`. -/
theorem artinRep_of_mem_headSubgroup_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i)
    {u : HomotopyWeldedBraidGroup n} (hu : u ∈ headSubgroup n i) :
    artinRep n u (ReducedFreeGroup.of k) = ReducedFreeGroup.of k := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [map_mul, MulAut.mul_apply, ihy, ihx])
    (fun x _ ihx ↦ by
      apply (artinRep n x).injective
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, ihx]) hu
  rcases hx with ⟨j, hij, rfl⟩; rw [artinRep_chi]; simp [hki]

private def headLift {m : ℕ} (i : Fin (m + 1)) :
    ReducedFreeGroup m →* HomotopyWeldedBraidGroup (m + 1) :=
  ReducedFreeGroup.lift (fun r : Fin m ↦ chi i (i.succAbove r) (Fin.succAbove_ne i r).symm)
    fun r w ↦ by
      have hw : FreeGroup.lift (fun s : Fin m ↦ chi i (i.succAbove s)
          (Fin.succAbove_ne i s).symm) w ∈ pureSubgroup (m + 1) := by
        induction w using FreeGroup.induction_on with
        | one => exact (pureSubgroup (m + 1)).one_mem
        | of s => rw [FreeGroup.lift_apply_of]; exact chi_mem_pureSubgroup _ _ _
        | inv_of s =>
          rw [map_inv, FreeGroup.lift_apply_of]
          exact (pureSubgroup (m + 1)).inv_mem (chi_mem_pureSubgroup _ _ _)
        | mul a b ha hb => rw [map_mul]; exact (pureSubgroup (m + 1)).mul_mem ha hb
      exact (commute_chi_conj_chi i (i.succAbove r) (Fin.succAbove_ne i r).symm hw).symm

private lemma headLift_mem_headSubgroup {m : ℕ} (i : Fin (m + 1)) (v : ReducedFreeGroup m) :
    headLift i v ∈ headSubgroup (m + 1) i := by
  induction v using ReducedFreeGroup.induction_on with | h w =>
  rw [headLift, ReducedFreeGroup.lift_mk]
  induction w using FreeGroup.induction_on with
  | one => exact (headSubgroup (m + 1) i).one_mem
  | of r => rw [FreeGroup.lift_apply_of]; exact chi_mem_headSubgroup _ _ _
  | inv_of r =>
    rw [map_inv, FreeGroup.lift_apply_of]
    exact (headSubgroup (m + 1) i).inv_mem (chi_mem_headSubgroup _ _ _)
  | mul a b ha hb => rw [map_mul]; exact (headSubgroup (m + 1) i).mul_mem ha hb

private lemma headSubgroup_le_range_headLift {m : ℕ} (i : Fin (m + 1)) :
    headSubgroup (m + 1) i ≤ (headLift i).range := by
  refine (Subgroup.closure_le _).2 ?_; rintro _ ⟨j, hij, rfl⟩
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  exact ⟨ReducedFreeGroup.of r, by rw [headLift, ReducedFreeGroup.lift_of]⟩

private lemma artinRep_headLift_of_self {m : ℕ} (i : Fin (m + 1)) (v : ReducedFreeGroup m) :
    artinRep (m + 1) (headLift i v) (ReducedFreeGroup.of i) =
      (ReducedFreeGroup.map (Fin.succAbove i) v)⁻¹ * ReducedFreeGroup.of i *
        ReducedFreeGroup.map (Fin.succAbove i) v := by
  have hfix : ∀ (u : HomotopyWeldedBraidGroup (m + 1)) (w : ReducedFreeGroup m),
      u ∈ headSubgroup (m + 1) i →
      artinRep (m + 1) u (ReducedFreeGroup.map (Fin.succAbove i) w) =
        ReducedFreeGroup.map (Fin.succAbove i) w := fun u w hu ↦ by
    induction w using ReducedFreeGroup.induction_on with | h x =>
    rw [ReducedFreeGroup.map_mk]; induction x using FreeGroup.induction_on with
    | one => simp
    | of r =>
      rw [FreeGroup.map.of, ← ReducedFreeGroup.of_def]
      exact artinRep_of_mem_headSubgroup_ne (Fin.succAbove_ne i r) hu
    | inv_of r =>
      rw [map_inv, map_inv, map_inv, FreeGroup.map.of, ← ReducedFreeGroup.of_def,
        artinRep_of_mem_headSubgroup_ne (Fin.succAbove_ne i r) hu]
    | mul a b iha ihb => rw [map_mul, map_mul, map_mul, iha, ihb]
  induction v using ReducedFreeGroup.induction_on with | h w =>
  induction w using FreeGroup.induction_on with
  | one => simp
  | of r =>
    rw [← ReducedFreeGroup.of_def, ReducedFreeGroup.map_of, headLift, ReducedFreeGroup.lift_of,
      artinRep_chi]; simp
  | inv_of r =>
    rw [map_inv, ← ReducedFreeGroup.of_def, map_inv, map_inv, map_inv, inv_inv,
      ReducedFreeGroup.map_of]
    apply (artinRep (m + 1) (headLift i (ReducedFreeGroup.of r))).injective
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, map_mul, map_mul, map_inv,
      artinRep_of_mem_headSubgroup_ne (Fin.succAbove_ne i r) (headLift_mem_headSubgroup i _)]
    have hgen : artinRep (m + 1) (headLift i (ReducedFreeGroup.of r)) (ReducedFreeGroup.of i) =
        (ReducedFreeGroup.of (i.succAbove r))⁻¹ * ReducedFreeGroup.of i *
          ReducedFreeGroup.of (i.succAbove r) := by
      rw [headLift, ReducedFreeGroup.lift_of, artinRep_chi]; simp
    rw [hgen]; group
  | mul a b iha ihb =>
    rw [map_mul, map_mul, map_mul, map_mul, MulAut.mul_apply, ihb, map_mul, map_mul, map_inv,
      hfix _ _ (headLift_mem_headSubgroup i _), iha]; group

private lemma map_succAbove_injective {m : ℕ} (i : Fin (m + 1)) :
    Function.Injective (ReducedFreeGroup.map (Fin.succAbove i)) := by
  classical
  let killAt : ReducedFreeGroup (m + 1) →* ReducedFreeGroup m :=
    ReducedFreeGroup.lift
      (fun j : Fin (m + 1) ↦
        if h : j = i then 1
        else ReducedFreeGroup.of (Classical.choose (Fin.exists_succAbove_eq h)))
      fun j _ ↦ by
        split_ifs; · exact Commute.one_right _
        · exact ReducedFreeGroup.commute_conj_of _ _
  have hcomp : killAt.comp (ReducedFreeGroup.map (Fin.succAbove i)) =
      MonoidHom.id (ReducedFreeGroup m) := ReducedFreeGroup.hom_ext fun r ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, ReducedFreeGroup.map_of,
      ReducedFreeGroup.lift_of]
    simp only [Fin.succAbove_ne i r, ↓reduceDIte]; congr 1
    exact Fin.succAbove_right_injective
      (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i r)))
  exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)

private lemma map_succAbove_mem_closure_ne {m : ℕ} (i : Fin (m + 1)) (v : ReducedFreeGroup m) :
    ReducedFreeGroup.map (Fin.succAbove i) v ∈
      Subgroup.closure { g : ReducedFreeGroup (m + 1) | ∃ k ≠ i, g = ReducedFreeGroup.of k } := by
  induction v using ReducedFreeGroup.induction_on with | h w =>
  rw [ReducedFreeGroup.map_mk]; induction w using FreeGroup.induction_on with
  | one => exact Subgroup.one_mem _
  | of r =>
    rw [FreeGroup.map.of, ← ReducedFreeGroup.of_def]
    exact Subgroup.subset_closure ⟨i.succAbove r, Fin.succAbove_ne i r, rfl⟩
  | inv_of r =>
    rw [map_inv, map_inv, FreeGroup.map.of, ← ReducedFreeGroup.of_def]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i.succAbove r, Fin.succAbove_ne i r, rfl⟩)
  | mul a b ha hb => rw [map_mul, map_mul]; exact Subgroup.mul_mem _ ha hb

/-- On each head subgroup `headSubgroup n i`, the action of `artinRep n` on `of i` is faithful. -/
theorem artinRep_injective_on_headSubgroup {n : ℕ} (i : Fin n) {u : HomotopyWeldedBraidGroup n}
    (hu : u ∈ headSubgroup n i)
    (hfix : artinRep n u (ReducedFreeGroup.of i) = ReducedFreeGroup.of i) : u = 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    obtain ⟨v, rfl⟩ := headSubgroup_le_range_headLift i hu
    rw [artinRep_headLift_of_self] at hfix
    have hv1 : ReducedFreeGroup.map (Fin.succAbove i) v = 1 :=
      ReducedFreeGroup.conj_of_eq_self_of_mem_closure_ne i (map_succAbove_mem_closure_ne i v) hfix
    rw [show v = 1 from map_succAbove_injective i (hv1.trans (map_one _).symm), map_one]

private def pureNormalChi {n : ℕ} (i k : Fin n) (hik : i ≠ k) :
    Subgroup (HomotopyWeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ w ∈ pureSubgroup n, x = w * chi i k hik * w⁻¹ }

private def headAvoid {n : ℕ} (i k : Fin n) : Subgroup (HomotopyWeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ (j : Fin n) (hij : i ≠ j), j ≠ k ∧ x = chi i j hij }

private lemma headAvoid_le_headSubgroup {n : ℕ} (i k : Fin n) :
    headAvoid i k ≤ headSubgroup n i := by
  refine (Subgroup.closure_le _).2 ?_; rintro _ ⟨j, hij, _, rfl⟩
  exact chi_mem_headSubgroup i j hij

private lemma conj_mem_pureNormalChi {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {w x : HomotopyWeldedBraidGroup n} (hw : w ∈ pureSubgroup n)
    (hx : x ∈ pureNormalChi i k hik) : w * x * w⁻¹ ∈ pureNormalChi i k hik := by
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (by simp)
    (fun y z _ _ ihy ihz ↦ by
      rw [show w * (y * z) * w⁻¹ = (w * y * w⁻¹) * (w * z * w⁻¹) by group]
      exact (pureNormalChi i k hik).mul_mem ihy ihz)
    (fun y _ ihy ↦ by
      rw [show w * y⁻¹ * w⁻¹ = (w * y * w⁻¹)⁻¹ by group]
      exact (pureNormalChi i k hik).inv_mem ihy) hx
  rcases hy with ⟨v, hv, rfl⟩
  exact Subgroup.subset_closure ⟨w * v, (pureSubgroup n).mul_mem hw hv, by group⟩

private lemma headSubgroup_factor {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u : HomotopyWeldedBraidGroup n} (hu : u ∈ headSubgroup n i) :
    ∃ u₀ ∈ headSubgroup n i ⊓ pureNormalChi i k hik, ∃ u₁ ∈ headAvoid i k, u = u₀ * u₁ := by
  have hnorm : ∀ {a b : HomotopyWeldedBraidGroup n}, a ∈ headSubgroup n i →
      b ∈ headSubgroup n i ⊓ pureNormalChi i k hik →
      a * b * a⁻¹ ∈ headSubgroup n i ⊓ pureNormalChi i k hik := fun ha hb ↦
    ⟨(headSubgroup n i).mul_mem ((headSubgroup n i).mul_mem ha hb.1)
        ((headSubgroup n i).inv_mem ha),
      conj_mem_pureNormalChi hik (headSubgroup_le_pureSubgroup n i ha) hb.2⟩
  refine Subgroup.closure_induction (fun x hx ↦ ?_)
    ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
    (fun x y _ _ ihx ihy ↦ ?_) (fun x _ ihx ↦ ?_) hu
  · rcases hx with ⟨j, hij, rfl⟩
    by_cases hjk : j = k
    · subst hjk
      exact ⟨chi i j hij, ⟨chi_mem_headSubgroup i j hij,
          Subgroup.subset_closure ⟨1, Subgroup.one_mem _, by simp⟩⟩,
        1, Subgroup.one_mem _, by simp⟩
    · exact ⟨1, Subgroup.one_mem _, chi i j hij, Subgroup.subset_closure ⟨j, hij, hjk, rfl⟩,
        by simp⟩
  · rcases ihx with ⟨u₀, hu₀, u₁, hu₁, rfl⟩; rcases ihy with ⟨v₀, hv₀, v₁, hv₁, rfl⟩
    exact ⟨u₀ * (u₁ * v₀ * u₁⁻¹), Subgroup.mul_mem _ hu₀
        (hnorm (headAvoid_le_headSubgroup i k hu₁) hv₀),
      u₁ * v₁, Subgroup.mul_mem _ hu₁ hv₁, by group⟩
  · rcases ihx with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
    exact ⟨u₁⁻¹ * u₀⁻¹ * u₁, by
        simpa only [inv_inv] using
          hnorm ((headSubgroup n i).inv_mem (headAvoid_le_headSubgroup i k hu₁))
            (Subgroup.inv_mem _ hu₀),
      u₁⁻¹, Subgroup.inv_mem _ hu₁, by group⟩

private lemma commute_pureNormalChi {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {a b : HomotopyWeldedBraidGroup n}
    (ha : a ∈ pureNormalChi i k hik) (hb : b ∈ pureNormalChi k i hik.symm) : Commute a b := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (Commute.one_left b)
    (fun _ _ _ _ ihx ihy ↦ ihx.mul_left ihy) (fun _ _ ihx ↦ ihx.inv_left) ha
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (Commute.one_right x)
    (fun _ _ _ _ ihy ihz ↦ ihy.mul_right ihz) (fun _ _ ihy ↦ ihy.inv_right) hb
  rcases hx with ⟨w₁, hw₁, rfl⟩; rcases hy with ⟨w₂, hw₂, rfl⟩
  have hw12 : w₁⁻¹ * w₂ ∈ pureSubgroup n :=
    (pureSubgroup n).mul_mem ((pureSubgroup n).inv_mem hw₁) hw₂
  have h := congrArg (MulAut.conj w₁) (commute_chi_conj_chi_symm i k hik hw12).eq
  simpa [Commute, SemiconjBy, MulAut.conj_apply, mul_assoc] using h

private lemma commute_headAvoid {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u₁ v₁ : HomotopyWeldedBraidGroup n} (hu₁ : u₁ ∈ headAvoid i k) (hv₁ : v₁ ∈ headAvoid k i) :
    Commute u₁ v₁ := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (Commute.one_left v₁)
    (fun _ _ _ _ ihx ihy ↦ ihx.mul_left ihy) (fun _ _ ihx ↦ ihx.inv_left) hu₁
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (Commute.one_right x)
    (fun _ _ _ _ ihy ihz ↦ ihy.mul_right ihz) (fun _ _ ihy ↦ ihy.inv_right) hv₁
  rcases hx with ⟨j, hij, hjk, rfl⟩; rcases hy with ⟨l, hkl, hli, rfl⟩
  by_cases hjl : j = l
  · subst hjl; exact commute_chi_same_tail hij hkl hik
  · exact commute_chi_of_disjoint hij hkl hik hli.symm hjk hjl

private lemma headAvoid_normalizes_headSubgroup {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u₁ v : HomotopyWeldedBraidGroup n} (hu₁ : u₁ ∈ headAvoid i k) (hv : v ∈ headSubgroup n k) :
    u₁ * v * u₁⁻¹ ∈ headSubgroup n k := by
  have hboth : ∀ w ∈ headAvoid i k, ∀ y ∈ headSubgroup n k,
      w * y * w⁻¹ ∈ headSubgroup n k ∧ w⁻¹ * y * w ∈ headSubgroup n k := fun w hw ↦ by
    refine Subgroup.closure_induction (fun x hx ↦ ?_) (fun y hy ↦ by simp [hy])
      (fun x z _ _ ihx ihz y hy ↦
        ⟨by rw [show (x * z) * y * (x * z)⁻¹ = x * (z * y * z⁻¹) * x⁻¹ by group]
            exact (ihx _ (ihz y hy).1).1,
          by rw [show (x * z)⁻¹ * y * (x * z) = z⁻¹ * (x⁻¹ * y * x) * z by group]
             exact (ihz _ (ihx y hy).2).2⟩)
      (fun x _ ihx y hy ↦ by simpa only [inv_inv] using (ihx y hy).symm) hw
    rcases hx with ⟨j, hij, hjk, rfl⟩; intro y hy
    refine Subgroup.closure_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦
        ⟨by rw [show chi i j hij * (a * b) * (chi i j hij)⁻¹ =
                (chi i j hij * a * (chi i j hij)⁻¹) * (chi i j hij * b * (chi i j hij)⁻¹) by group]
            exact (headSubgroup n k).mul_mem iha.1 ihb.1,
          by rw [show (chi i j hij)⁻¹ * (a * b) * chi i j hij =
                ((chi i j hij)⁻¹ * a * chi i j hij) * ((chi i j hij)⁻¹ * b * chi i j hij) by group]
             exact (headSubgroup n k).mul_mem iha.2 ihb.2⟩)
      (fun a _ iha ↦
        ⟨by rw [show chi i j hij * a⁻¹ * (chi i j hij)⁻¹ =
                (chi i j hij * a * (chi i j hij)⁻¹)⁻¹ by group]
            exact (headSubgroup n k).inv_mem iha.1,
          by rw [show (chi i j hij)⁻¹ * a⁻¹ * chi i j hij =
                ((chi i j hij)⁻¹ * a * chi i j hij)⁻¹ by group]
             exact (headSubgroup n k).inv_mem iha.2⟩) hy
    rcases hz with ⟨l, hkl, rfl⟩
    by_cases hli : l = i
    · rcases hli with rfl
      have hcomm1 : (chi k j hjk.symm * chi l j hij) * chi k l hkl =
          chi k l hkl * (chi k j hjk.symm * chi l j hij) :=
        (commute_chi_mul_chi hik.symm hij hjk.symm).eq
      have hsame : chi k j hjk.symm * chi l j hij = chi l j hij * chi k j hjk.symm :=
        (commute_chi_same_tail hjk.symm hij hik.symm).eq
      have hfwd : chi l j hij * chi k l hkl * (chi l j hij)⁻¹ =
          (chi k j hjk.symm)⁻¹ * chi k l hkl * chi k j hjk.symm := by
        calc chi l j hij * chi k l hkl * (chi l j hij)⁻¹
            = (chi k j hjk.symm)⁻¹ * ((chi k j hjk.symm * chi l j hij) * chi k l hkl) *
                (chi l j hij)⁻¹ := by group
          _ = (chi k j hjk.symm)⁻¹ * (chi k l hkl * (chi k j hjk.symm * chi l j hij)) *
                (chi l j hij)⁻¹ := by rw [hcomm1]
          _ = (chi k j hjk.symm)⁻¹ * chi k l hkl * chi k j hjk.symm := by group
      have hbwd : (chi l j hij)⁻¹ * chi k l hkl * chi l j hij =
          chi k j hjk.symm * chi k l hkl * (chi k j hjk.symm)⁻¹ := by
        calc (chi l j hij)⁻¹ * chi k l hkl * chi l j hij
            = (chi l j hij)⁻¹ * (chi k l hkl * (chi l j hij * chi k j hjk.symm)) *
                (chi k j hjk.symm)⁻¹ := by group
          _ = (chi l j hij)⁻¹ * ((chi l j hij * chi k j hjk.symm) * chi k l hkl) *
                (chi k j hjk.symm)⁻¹ := by rw [← hsame, ← hcomm1]
          _ = chi k j hjk.symm * chi k l hkl * (chi k j hjk.symm)⁻¹ := by group
      rw [hfwd, hbwd]
      exact ⟨(headSubgroup n k).mul_mem ((headSubgroup n k).mul_mem
          ((headSubgroup n k).inv_mem (chi_mem_headSubgroup k j hjk.symm))
          (chi_mem_headSubgroup k l hkl)) (chi_mem_headSubgroup k j hjk.symm),
        (headSubgroup n k).mul_mem ((headSubgroup n k).mul_mem
          (chi_mem_headSubgroup k j hjk.symm) (chi_mem_headSubgroup k l hkl))
          ((headSubgroup n k).inv_mem (chi_mem_headSubgroup k j hjk.symm))⟩
    · have hc : Commute (chi i j hij) (chi k l hkl) :=
        commute_headAvoid hik (Subgroup.subset_closure ⟨j, hij, hjk, rfl⟩)
          (Subgroup.subset_closure ⟨l, hkl, hli, rfl⟩)
      exact ⟨by rw [hc.eq, mul_inv_cancel_right]; exact chi_mem_headSubgroup k l hkl,
        by rw [hc.inv_left.eq, inv_mul_cancel_right]; exact chi_mem_headSubgroup k l hkl⟩
  exact (hboth u₁ hu₁ v hv).1

/-- Head-subgroup swap lemma: for distinct heads `i ≠ k`, every product `u * v` with
`u ∈ headSubgroup n i` and `v ∈ headSubgroup n k` rewrites as `v' * u'` with
`v' ∈ headSubgroup n k` and `u' ∈ headSubgroup n i`. -/
theorem headSubgroup_mul_comm_set {n : ℕ} {i k : Fin n} (hik : i ≠ k)
    {u v : HomotopyWeldedBraidGroup n}
    (hu : u ∈ headSubgroup n i) (hv : v ∈ headSubgroup n k) :
    ∃ v' ∈ headSubgroup n k, ∃ u' ∈ headSubgroup n i, u * v = v' * u' := by
  obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := headSubgroup_factor hik hu
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := headSubgroup_factor hik.symm hv
  set v₀' := u₁ * v₀ * u₁⁻¹
  have hv₀'_head : v₀' ∈ headSubgroup n k := headAvoid_normalizes_headSubgroup hik hu₁ hv₀.1
  have hv₀'_norm : v₀' ∈ pureNormalChi k i hik.symm :=
    conj_mem_pureNormalChi hik.symm
      (headSubgroup_le_pureSubgroup n i (headAvoid_le_headSubgroup i k hu₁)) hv₀.2
  have hcomm_0 : Commute u₀ v₀' := commute_pureNormalChi hik hu₀.2 hv₀'_norm
  have hcomm_1 : Commute u₁ v₁ := commute_headAvoid hik hu₁ hv₁
  set u₀' := v₁⁻¹ * u₀ * v₁
  have hu₀'_head : u₀' ∈ headSubgroup n i := by
    simpa only [u₀', inv_inv] using
      headAvoid_normalizes_headSubgroup hik.symm ((headAvoid k i).inv_mem hv₁) hu₀.1
  refine ⟨v₀' * v₁, (headSubgroup n k).mul_mem hv₀'_head (headAvoid_le_headSubgroup k i hv₁),
    u₀' * u₁, (headSubgroup n i).mul_mem hu₀'_head (headAvoid_le_headSubgroup i k hu₁), ?_⟩
  calc u₀ * u₁ * (v₀ * v₁) = u₀ * v₀' * (u₁ * v₁) := by simp only [v₀']; group
    _ = v₀' * u₀ * (v₁ * u₁) := by rw [hcomm_0.eq, hcomm_1.eq]
    _ = v₀' * v₁ * (u₀' * u₁) := by simp only [u₀']; group

/-- Subgroup of `HomotopyWeldedBraidGroup n` generated by all `headSubgroup n i` with `P i`. -/
def headRangeSubgroup {n : ℕ} (P : Fin n → Prop) : Subgroup (HomotopyWeldedBraidGroup n) :=
  Subgroup.closure { x | ∃ i : Fin n, P i ∧ x ∈ headSubgroup n i }

/-- Each head subgroup `headSubgroup n i` with `P i` is contained in `headRangeSubgroup P`. -/
theorem headSubgroup_le_headRangeSubgroup {n : ℕ} {P : Fin n → Prop} {i : Fin n} (hi : P i) :
    headSubgroup n i ≤ headRangeSubgroup P := fun _ hx ↦ Subgroup.subset_closure ⟨i, hi, hx⟩

/-- Monotonicity of `headRangeSubgroup` in the head-index predicate. -/
theorem headRangeSubgroup_mono {n : ℕ} {P Q : Fin n → Prop} (h : ∀ i, P i → Q i) :
    headRangeSubgroup P ≤ headRangeSubgroup Q :=
  Subgroup.closure_mono fun _ ⟨i, hi, hx⟩ ↦ ⟨i, h i hi, hx⟩

/-- Every element of `headRangeSubgroup P` fixes `of k` whenever `¬ P k`. -/
theorem artinRep_of_mem_headRangeSubgroup_not {n : ℕ} {P : Fin n → Prop} {k : Fin n}
    (hk : ¬ P k) {v : HomotopyWeldedBraidGroup n} (hv : v ∈ headRangeSubgroup P) :
    artinRep n v (ReducedFreeGroup.of k) = ReducedFreeGroup.of k := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp)
    (fun x y _ _ ihx ihy ↦ by rw [map_mul, MulAut.mul_apply, ihy, ihx])
    (fun x _ ihx ↦ by
      apply (artinRep n x).injective
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, ihx]) hv
  rcases hx with ⟨i, hi, hx⟩
  have hki : k ≠ i := fun h ↦ hk (h ▸ hi)
  exact artinRep_of_mem_headSubgroup_ne hki hx

/-- The pure subgroup `pureSubgroup n` coincides with `headRangeSubgroup (fun _ ↦ True)`. -/
theorem pureSubgroup_eq_headRangeSubgroup (n : ℕ) :
    pureSubgroup n = headRangeSubgroup (fun _ : Fin n ↦ True) := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
  · rw [pureSubgroup_eq_closure_chi]; refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, hij, rfl⟩
    exact Subgroup.subset_closure ⟨i, trivial, chi_mem_headSubgroup i j hij⟩
  · rintro _ ⟨i, _, hx⟩; exact headSubgroup_le_pureSubgroup n i hx

private lemma mem_submonoid_closure_of_inv_mem {G : Type*} [Group G] {S : Set G}
    (hinv : ∀ x ∈ S, x⁻¹ ∈ S) {g : G} (hg : g ∈ Subgroup.closure S) :
    g ∈ Submonoid.closure S := by
  have hinv_m : ∀ x ∈ Submonoid.closure S, x⁻¹ ∈ Submonoid.closure S := fun x hx ↦ by
    refine Submonoid.closure_induction (fun y hy ↦ Submonoid.subset_closure (hinv y hy))
      (by simp) (fun y z _ _ ihy ihz ↦ by rw [mul_inv_rev]; exact Submonoid.mul_mem _ ihz ihy) hx
  exact Subgroup.closure_induction (fun x hx ↦ Submonoid.subset_closure hx)
    (Submonoid.one_mem _) (fun _ _ _ _ ihx ihy ↦ Submonoid.mul_mem _ ihx ihy)
    (fun _ _ ihx ↦ hinv_m _ ihx) hg

private lemma headRangeSubgroup_mul_headSubgroup_swap {n : ℕ} {Q : Fin n → Prop} {k : Fin n}
    (hk : ¬ Q k) {v u : HomotopyWeldedBraidGroup n}
    (hv : v ∈ headRangeSubgroup Q) (hu : u ∈ headSubgroup n k) :
    ∃ u' ∈ headSubgroup n k, ∃ v' ∈ headRangeSubgroup Q, v * u = u' * v' := by
  have hvm : v ∈ Submonoid.closure { x | ∃ i : Fin n, Q i ∧ x ∈ headSubgroup n i } :=
    mem_submonoid_closure_of_inv_mem (S := { x | ∃ i : Fin n, Q i ∧ x ∈ headSubgroup n i })
      (fun _ ⟨i, hi, hx⟩ ↦ ⟨i, hi, (headSubgroup n i).inv_mem hx⟩) hv
  clear hv
  induction hvm using Submonoid.closure_induction generalizing u with
  | mem x hx =>
    rcases hx with ⟨i, hi, hxi⟩
    have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
    obtain ⟨u', hu', x', hx', heq⟩ := headSubgroup_mul_comm_set hik hxi hu
    exact ⟨u', hu', x', Subgroup.subset_closure ⟨i, hi, hx'⟩, heq⟩
  | one => exact ⟨u, hu, 1, Subgroup.one_mem _, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u₁, hu₁, y', hy', heq1⟩ := ihy hu
    obtain ⟨u₂, hu₂, x', hx', heq2⟩ := ihx hu₁
    exact ⟨u₂, hu₂, x' * y', (headRangeSubgroup Q).mul_mem hx' hy', by
      rw [mul_assoc, heq1, ← mul_assoc, heq2, mul_assoc]⟩

/-- Head-sorting factorization: any element of `headRangeSubgroup P` splits as `u * v` with
`u ∈ headSubgroup n k` and `v ∈ headRangeSubgroup (fun i ↦ P i ∧ i ≠ k)`. -/
theorem exists_headSubgroup_split {n : ℕ} (P : Fin n → Prop) (k : Fin n)
    {b : HomotopyWeldedBraidGroup n} (hb : b ∈ headRangeSubgroup P) :
    ∃ u ∈ headSubgroup n k, ∃ v ∈ headRangeSubgroup (fun i ↦ P i ∧ i ≠ k), b = u * v := by
  have hbm : b ∈ Submonoid.closure { x | ∃ i : Fin n, P i ∧ x ∈ headSubgroup n i } :=
    mem_submonoid_closure_of_inv_mem (S := { x | ∃ i : Fin n, P i ∧ x ∈ headSubgroup n i })
      (fun _ ⟨i, hi, hx⟩ ↦ ⟨i, hi, (headSubgroup n i).inv_mem hx⟩) hb
  refine Submonoid.closure_induction (fun x hx ↦ ?_)
    ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩ (fun x y _ _ ihx ihy ↦ ?_) hbm
  · rcases hx with ⟨i, hi, hxi⟩
    by_cases hik : i = k
    · subst hik; exact ⟨x, hxi, 1, Subgroup.one_mem _, by simp⟩
    · exact ⟨1, Subgroup.one_mem _, x, Subgroup.subset_closure ⟨i, ⟨hi, hik⟩, hxi⟩, by simp⟩
  · rcases ihx with ⟨u₁, hu₁, v₁, hv₁, rfl⟩; rcases ihy with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    obtain ⟨u₂', hu₂', v₁', hv₁', hswap⟩ :=
      headRangeSubgroup_mul_headSubgroup_swap (Q := fun i ↦ P i ∧ i ≠ k) (fun h ↦ h.2 rfl) hv₁ hu₂
    refine ⟨u₁ * u₂', (headSubgroup n k).mul_mem hu₁ hu₂',
      v₁' * v₂, (headRangeSubgroup _).mul_mem hv₁' hv₂, ?_⟩
    calc u₁ * v₁ * (u₂ * v₂) = u₁ * (v₁ * u₂) * v₂ := by group
      _ = u₁ * (u₂' * v₁') * v₂ := by rw [hswap]
      _ = u₁ * u₂' * (v₁' * v₂) := by group

private lemma eq_of_of_eq_conj_of {n : ℕ} {i j : Fin n} {w : ReducedFreeGroup n}
    (h : ReducedFreeGroup.of i = w * ReducedFreeGroup.of j * w⁻¹) : i = j := by
  have hmul : (magnusHom n w).val * ((magnusHom n w)⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hlet : HasLetter j (var i) := by
    have hv : var i = (magnusHom n w).val * var j * ((magnusHom n w)⁻¹).val := by
      have h1 : var i = (magnusHom n (w * ReducedFreeGroup.of j * w⁻¹)).val - 1 := by
        rw [← h, magnusHom_of, val_genUnit]; abel
      rw [h1, map_mul, map_mul, map_inv, magnusHom_of, Units.val_mul, Units.val_mul, val_genUnit,
        mul_add, add_mul, mul_one, hmul]; abel
    rw [hv]; exact hasLetter_mul_left (hasLetter_mul_right (hasLetter_var j))
  exact (List.mem_singleton.mp (hlet ⟨[i], List.nodup_singleton i⟩ (by simp))).symm

/-- Under standard Lean axioms, faithfulness of the homotopy welded Artin representation
(Audoux–Bellingeri–Meilhan–Wagner): `artinRep n` is injective for every `n`. -/
theorem artinRep_injective (n : ℕ) : Function.Injective (artinRep n) := by
  classical
  rw [injective_iff_map_eq_one]
  have hpure_inj : ∀ (m : ℕ) (P : Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter P).card = m →
      ∀ b ∈ headRangeSubgroup P, artinRep n b = 1 → b = 1 := fun m ↦ by
    induction m with
    | zero =>
      intro P _ hcard b hb _
      have hempty : Finset.univ.filter P = ∅ := Finset.card_eq_zero.mp hcard
      have hnone : ∀ i : Fin n, ¬ P i := fun i hi ↦ by
        have hmem : i ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hempty] at hmem; exact Finset.notMem_empty i hmem
      have hset : { x : HomotopyWeldedBraidGroup n | ∃ i : Fin n, P i ∧ x ∈ headSubgroup n i } =
          ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, hi, _⟩ ↦ hnone i hi
      rw [headRangeSubgroup, hset, Subgroup.closure_empty, Subgroup.mem_bot] at hb; exact hb
    | succ m ih =>
      intro P _ hcard b hb hker
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter P).card)
      obtain ⟨u, hu, v, hv, rfl⟩ := exists_headSubgroup_split P k hb
      have hv_fix : artinRep n v (ReducedFreeGroup.of k) = ReducedFreeGroup.of k :=
        artinRep_of_mem_headRangeSubgroup_not (fun h ↦ h.2 rfl) hv
      have hu_fix : artinRep n u (ReducedFreeGroup.of k) = ReducedFreeGroup.of k := by
        have h := congrArg (fun φ : MulAut (ReducedFreeGroup n) ↦ φ (ReducedFreeGroup.of k)) hker
        rwa [map_mul, MulAut.mul_apply, hv_fix, MulAut.one_apply] at h
      have hu1 : u = 1 := artinRep_injective_on_headSubgroup k hu hu_fix
      subst hu1; rw [one_mul] at hker ⊢
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ P i ∧ i ≠ k) =
          (Finset.univ.filter P).erase k := by ext i; simp [and_comm]
      have hcard' : (Finset.univ.filter (fun i : Fin n ↦ P i ∧ i ≠ k)).card = m := by
        rw [hfilt, Finset.card_erase_of_mem hk, hcard]; simp
      exact ih (fun i ↦ P i ∧ i ≠ k) hcard' v hv hker
  intro b hb
  have hperm : permHom n b = 1 := Equiv.ext fun i ↦ by
    obtain ⟨w, hw⟩ := exists_conj_artinRep_of b i
    rw [hb, MulAut.one_apply] at hw; exact (eq_of_of_eq_conj_of hw).symm
  have hb_mem : b ∈ headRangeSubgroup (fun _ : Fin n ↦ True) := by
    rw [← pureSubgroup_eq_headRangeSubgroup, mem_pureSubgroup_iff]; exact hperm
  exact hpure_inj _ (fun _ ↦ True) rfl b hb_mem hb

end HeadSubgroupsAndFaithfulness

/-! ### 4. Classical-to-Welded Embedding `ofHomotopyBraid` -/

section ClassicalEmbedding

private lemma artinRep_comp_mk_ofBraid (n : ℕ) :
    (artinRep n).comp ((mk n).comp (WeldedBraidGroup.ofBraid n)) =
      HomotopyBraidGroup.braidToRFArtin n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, WeldedBraidGroup.ofBraid_sigma,
      ← sigma_def, artinRep_sigma, HomotopyBraidGroup.braidToRFArtin_sigma]

/-- Canonical classical-to-welded homomorphism
`HomotopyBraidGroup n →* HomotopyWeldedBraidGroup n`, descending `WeldedBraidGroup.ofBraid n`. -/
noncomputable def ofHomotopyBraid (n : ℕ) : HomotopyBraidGroup n →* HomotopyWeldedBraidGroup n :=
  MonoidHom.liftOfSurjective (HomotopyBraidGroup.mk n) (HomotopyBraidGroup.mk_surjective n)
    ⟨(mk n).comp (WeldedBraidGroup.ofBraid n), fun x hx ↦ by
      rw [MonoidHom.mem_ker, HomotopyBraidGroup.mk_eq_one_iff] at hx
      rw [MonoidHom.mem_ker]; apply artinRep_injective n
      rw [map_one, ← MonoidHom.comp_apply, artinRep_comp_mk_ofBraid]
      exact HomotopyBraidGroup.relNormal_le_ker_braidToRFArtin n hx⟩

/-- Evaluating `ofHomotopyBraid n` on `HomotopyBraidGroup.mk n b` gives
`mk n (WeldedBraidGroup.ofBraid n b)`. -/
@[simp, grind =] theorem ofHomotopyBraid_mk (n : ℕ) (b : TauCeti.BraidGroup n) :
    ofHomotopyBraid n (HomotopyBraidGroup.mk n b) = mk n (WeldedBraidGroup.ofBraid n b) := by
  exact MonoidHom.liftOfRightInverse_comp_apply (HomotopyBraidGroup.mk n) _ _ _ b

/-- Evaluating `ofHomotopyBraid n` on `HomotopyBraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofHomotopyBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofHomotopyBraid n (HomotopyBraidGroup.sigma i) = sigma i := by
  rw [HomotopyBraidGroup.sigma_def, ofHomotopyBraid_mk, WeldedBraidGroup.ofBraid_sigma, sigma_def]

/-- `artinRep n` restricts along `ofHomotopyBraid n` to `HomotopyBraidGroup.artinRep n`. -/
@[simp, grind =] theorem artinRep_ofHomotopyBraid (n : ℕ) (b : HomotopyBraidGroup n) :
    artinRep n (ofHomotopyBraid n b) = HomotopyBraidGroup.artinRep n b := by
  induction b with | h x =>
  rw [ofHomotopyBraid_mk, HomotopyBraidGroup.artinRep_mk]
  exact DFunLike.congr_fun (artinRep_comp_mk_ofBraid n) x

/-- `permHom n` restricts along `ofHomotopyBraid n` to `HomotopyBraidGroup.permHom n`. -/
@[simp, grind =] theorem permHom_ofHomotopyBraid (n : ℕ) (b : HomotopyBraidGroup n) :
    permHom n (ofHomotopyBraid n b) = HomotopyBraidGroup.permHom n b := by
  induction b with | h x =>
  rw [ofHomotopyBraid_mk, permHom_mk, ← MonoidHom.comp_apply, WeldedBraidGroup.permHom_ofBraid,
    HomotopyBraidGroup.permHom_mk]

/-- The classical-to-welded homomorphism `ofHomotopyBraid n : hB_n → hWB_n` is injective for every
`n`. -/
theorem ofHomotopyBraid_injective (n : ℕ) : Function.Injective (ofHomotopyBraid n) :=
  fun a b hab ↦ HomotopyBraidGroup.artinRep_injective n <| by
    rw [← artinRep_ofHomotopyBraid, ← artinRep_ofHomotopyBraid, hab]

/-- Every classical homotopy welded braid fixes `ReducedFreeGroup.orderedGenProd n` under
`artinRep n`. -/
theorem artinRep_orderedGenProd_of_mem_range_ofHomotopyBraid {n : ℕ}
    {β : HomotopyWeldedBraidGroup n} (hβ : β ∈ (ofHomotopyBraid n).range) :
    artinRep n β (ReducedFreeGroup.orderedGenProd n) = ReducedFreeGroup.orderedGenProd n := by
  obtain ⟨b, rfl⟩ := hβ; rw [artinRep_ofHomotopyBraid, HomotopyBraidGroup.artinRep_orderedGenProd]

end ClassicalEmbedding

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

open ReducedFreeGroup ReducedMagnusAlg

/-- Non-vacuity witness: in `HomotopyWeldedBraidGroup 3`, `sigma 0` differs from `rho 0`. -/
theorem sigma_ne_rho_three : sigma (0 : Fin (3 - 1)) ≠ rho (0 : Fin (3 - 1)) := by
  intro h
  have h1 := congrArg (fun b : HomotopyWeldedBraidGroup 3 ↦
    (magnusHom 3 (artinRep 3 b (of (1 : Fin 3)))).val.coeff ⟨[0, 1], by decide⟩) h
  have hsig : artinRep 3 (sigma (0 : Fin (3 - 1))) (of (1 : Fin 3)) =
      (of (1 : Fin 3))⁻¹ * of (0 : Fin 3) * of (1 : Fin 3) := by
    rw [artinRep_sigma, graffArtinAut_of]; rfl
  have hrho : artinRep 3 (rho (0 : Fin (3 - 1))) (of (1 : Fin 3)) = of (0 : Fin 3) := by
    rw [artinRep_rho, permAut_of]
    congr 1; ext; rw [TauCeti.BraidGroup.val_transposition_apply]; decide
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

/-- Non-vacuity witness: in `HomotopyWeldedBraidGroup 3`, `chi 0 1` is nontrivial. -/
theorem chi_ne_one_three : chi (0 : Fin 3) (1 : Fin 3) (by decide) ≠ 1 := by
  intro h
  have h' : mk 3 (WeldedBraidGroup.chi (⟨(0 : Fin (3 - 1)).val, by decide⟩ : Fin 3)
      ⟨(0 : Fin (3 - 1)).val + 1, by decide⟩ (by decide)) = 1 := h
  rw [WeldedBraidGroup.chi_adjacent_lt (0 : Fin (3 - 1)), map_mul, ← sigma_def, ← rho_def] at h'
  have hrho_inv : (rho (0 : Fin (3 - 1)))⁻¹ = rho (0 : Fin (3 - 1)) := by
    rw [rho_def, ← map_inv, WeldedBraidGroup.rho_inv]
  exact sigma_ne_rho_three (by simpa only [hrho_inv] using eq_inv_of_mul_eq_one_left h')

/-- Non-vacuity witness: in `HomotopyWeldedBraidGroup 3`, `lambda 3` has exact order `3`. -/
theorem orderOf_lambda_three : orderOf (lambda 3) = 3 := orderOf_lambda (by decide)

end Witnesses

end HomotopyWeldedBraidGroup
