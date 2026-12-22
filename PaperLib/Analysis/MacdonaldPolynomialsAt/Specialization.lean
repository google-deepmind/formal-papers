module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.TorusInner.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

import PaperLib.Analysis.MacdonaldPolynomialsAt.TorusInner.Orthogonality
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary

/-!
# Dominance Unitriangularity, Uniqueness, and Global Macdonald Specializations

This module formalizes Macdonald's axiomatic characterization of monic Macdonald polynomials on an
arbitrary finite alphabet `σ`: unitriangular expansion in the monomial symmetric basis
`MvPolynomial.msymm` along the dominance partial order (`Nat.Partition.Dominates`), together with
orthogonality against strictly dominated shapes (`Nat.Partition.StrictlyDominates`) under the
normalized Macdonald torus inner product `TauCeti.macdonaldTorusInner` (or the $t = 1$
constant-term torus pairing `TauCeti.torusConstInner`).

We prove the dominance-unitriangular basis theorem (`TauCeti.dominanceUnitriangularBasis`) over any
commutative ring, establish the equivalence between lower-monomial orthogonality and pairwise
strict-dominance orthogonality for sesquilinear pairings, deduce orthogonal uniqueness of monic
Macdonald polynomials for real parameters $q, t \in (-1, 1)$ and at $t = 1$, and establish global
$N$-variable specializations across parameter regimes:
1. **Schur specialization ($t = q$)**: `TauCeti.schurPoly σ ℂ μ` is a monic Macdonald polynomial at
   $(q, q)$ for `‖q‖ < 1`, and is the unique one when $q \in (-1, 1)$.
2. **Monomial specialization ($t = 1$)**: `MvPolynomial.msymm σ ℂ μ` is the unique monic Macdonald
   polynomial for `TauCeti.torusConstInner`.
3. **Minimal elementary shape $(1^n)$**: `MvPolynomial.esymm σ ℂ n` is a monic Macdonald polynomial
   of minimal shape `TauCeti.Nat.Partition.ones n` for *all* complex parameters $(q, t)$ whenever
   `n ≤ Fintype.card σ`, and is the unique one when $q, t \in (-1, 1)$.

## Main declarations

* `TauCeti.IsDominanceUnitriangular`: predicate stating that `P: MvPolynomial σ R` is symmetric,
  homogeneous of degree `n`, has coefficient `1` at `partWeight σ μ`, and has coefficient `0` at
  `partWeight σ ν` whenever `ν.parts.card ≤ Fintype.card σ` and `¬ μ.Dominates ν`.
* `TauCeti.isDominanceUnitriangular_iff_exists_sum_strictlyDominates`: equivalence of
  `TauCeti.IsDominanceUnitriangular` with an explicit monic expansion
  `m_μ + ∑_{ν <_dom μ} c_ν • m_ν`.
* `TauCeti.IsMacdonaldPoly`, `TauCeti.IsMacdonaldConstPoly`: Macdonald's monic dominance-orthogonal
  characterizations with respect to `TauCeti.macdonaldTorusInner` and `TauCeti.torusConstInner`.
* `TauCeti.dominanceUnitriangularBasis`, `TauCeti.coe_dominanceUnitriangularBasis`: any
  dominance-unitriangular family forms an `R`-basis of `TauCeti.symmetricHomogeneousSubmodule σ R n`
  over a commutative ring `R`.
* `TauCeti.forall_strictlyDominates_msymm_eq_zero_iff`,
  `TauCeti.macdonaldTorusInner_strictlyDominates_msymm_iff`,
  `TauCeti.torusConstInner_strictlyDominates_msymm_iff`: equivalence of lower-monomial
  orthogonality and pairwise strict-dominance orthogonality.
* `TauCeti.IsMacdonaldPoly.eq_of_ofReal`, `TauCeti.IsMacdonaldConstPoly.unique`: orthogonal
  uniqueness of monic Macdonald polynomials for real $q, t \in (-1, 1)$ and at $t = 1$.
* `TauCeti.isDominanceUnitriangular_schurPoly`, `TauCeti.isMacdonaldPoly_self_schurPoly`,
  `TauCeti.isMacdonaldPoly_self_ofReal_iff`: global Schur specialization at $t = q$.
* `TauCeti.isDominanceUnitriangular_msymm`, `TauCeti.isMacdonaldConstPoly_msymm`,
  `TauCeti.isMacdonaldConstPoly_iff_eq_msymm`: global monomial specialization at $t = 1$.
* `TauCeti.dominates_ones`, `TauCeti.not_strictlyDominates_ones`,
  `TauCeti.isDominanceUnitriangular_esymm`, `TauCeti.isMacdonaldPoly_ones_esymm`,
  `TauCeti.isMacdonaldPoly_ones_ofReal_iff`: global elementary specialization at minimal shape
  `TauCeti.Nat.Partition.ones n`.
* `TauCeti.isMacdonaldPoly_fin2_zero_schurPoly`, `TauCeti.not_isMacdonaldPoly_fin2_zero_msymm`,
  `TauCeti.not_isMacdonaldConstPoly_fin2_schurPoly`,
  `TauCeti.not_isDominanceUnitriangular_fin2_two_smul_msymm`: `Fin 2` positive, separation, and
  negative witnesses for `TauCeti.IsDominanceUnitriangular`, `TauCeti.IsMacdonaldPoly`, and
  `TauCeti.IsMacdonaldConstPoly`.

## Source correspondence

* `TauCeti.IsDominanceUnitriangular`,
  `TauCeti.IsMacdonaldPoly`, `TauCeti.IsMacdonaldConstPoly`,
  `TauCeti.dominanceUnitriangularBasis`.
*
  `TauCeti.IsDominanceUnitriangular`, `TauCeti.isDominanceUnitriangular_def`,
  `TauCeti.isDominanceUnitriangular_iff`,
  `TauCeti.isDominanceUnitriangular_iff_exists_sum_strictlyDominates`,
  `TauCeti.IsMacdonaldPoly`, `TauCeti.isMacdonaldPoly_def`, `TauCeti.isMacdonaldPoly_iff`,
  `TauCeti.isMacdonaldPoly_iff_msymm`, `TauCeti.IsMacdonaldConstPoly`,
  `TauCeti.isMacdonaldConstPoly_def`, `TauCeti.isMacdonaldConstPoly_iff`,
  `TauCeti.isMacdonaldConstPoly_iff_msymm`.
*
  `TauCeti.dominanceUnitriangularBasis`, `TauCeti.coe_dominanceUnitriangularBasis`,
  `TauCeti.forall_strictlyDominates_msymm_eq_zero_iff`,
  `TauCeti.macdonaldTorusInner_strictlyDominates_msymm_iff`,
  `TauCeti.torusConstInner_strictlyDominates_msymm_iff`,
  `TauCeti.IsMacdonaldPoly.eq_of_ofReal`, `TauCeti.IsMacdonaldConstPoly.unique`.
*
  `TauCeti.isDominanceUnitriangular_schurPoly`, `TauCeti.isMacdonaldPoly_self_schurPoly`,
  `TauCeti.isMacdonaldPoly_self_ofReal_iff`, `TauCeti.isDominanceUnitriangular_msymm`,
  `TauCeti.isMacdonaldConstPoly_msymm`, `TauCeti.isMacdonaldConstPoly_iff_eq_msymm`,
  `TauCeti.dominates_ones`, `TauCeti.not_strictlyDominates_ones`,
  `TauCeti.isDominanceUnitriangular_esymm`, `TauCeti.isMacdonaldPoly_ones_esymm`,
  `TauCeti.isMacdonaldPoly_ones_ofReal_iff`,
  `TauCeti.isMacdonaldPoly_fin2_zero_schurPoly`,
  `TauCeti.not_isMacdonaldPoly_fin2_zero_msymm`,
  `TauCeti.not_isMacdonaldConstPoly_fin2_schurPoly`,
  `TauCeti.not_isDominanceUnitriangular_fin2_two_smul_msymm`.
-/

@[expose] public section

namespace TauCeti

/-! ### Dominance unitriangularity and monic Macdonald polynomial predicates -/

section Definitions

/-- A multivariate polynomial `P : MvPolynomial σ R` is **dominance-unitriangular** of partition
shape `μ : n.Partition` if `P` is symmetric and homogeneous of degree `n`, has coefficient `1` at
the sorted monomial `partWeight σ μ`, and has coefficient `0` at `partWeight σ ν` for every
alphabet-recorded partition `ν` not dominated by `μ`. -/
def IsDominanceUnitriangular {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    (μ : n.Partition) (P : MvPolynomial σ R) : Prop :=
  P ∈ symmetricHomogeneousSubmodule σ R n ∧
    P.coeff (partWeight σ μ) = 1 ∧
    ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → ¬ μ.Dominates ν →
      P.coeff (partWeight σ ν) = 0

/-- Defining conjunction for `IsDominanceUnitriangular μ P`. -/
theorem isDominanceUnitriangular_def {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    (μ : n.Partition) (P : MvPolynomial σ R) :
    IsDominanceUnitriangular μ P =
      (P ∈ symmetricHomogeneousSubmodule σ R n ∧
        P.coeff (partWeight σ μ) = 1 ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → ¬ μ.Dominates ν →
          P.coeff (partWeight σ ν) = 0) :=
  rfl

/-- Logical characterization of `IsDominanceUnitriangular μ P`. -/
@[simp, grind =]
theorem isDominanceUnitriangular_iff {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    {μ : n.Partition} {P : MvPolynomial σ R} :
    IsDominanceUnitriangular μ P ↔
      P ∈ symmetricHomogeneousSubmodule σ R n ∧
        P.coeff (partWeight σ μ) = 1 ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → ¬ μ.Dominates ν →
          P.coeff (partWeight σ ν) = 0 :=
  Iff.rfl

/-- Membership in `symmetricHomogeneousSubmodule σ R n` extracted from
`IsDominanceUnitriangular`. -/
theorem IsDominanceUnitriangular.mem_symmetricHomogeneousSubmodule
    {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ} {μ : n.Partition} {P : MvPolynomial σ R}
    (h : IsDominanceUnitriangular μ P) :
    P ∈ symmetricHomogeneousSubmodule σ R n :=
  h.1

/-- Symmetry of a dominance-unitriangular polynomial. -/
theorem IsDominanceUnitriangular.isSymmetric
    {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ} {μ : n.Partition} {P : MvPolynomial σ R}
    (h : IsDominanceUnitriangular μ P) :
    P.IsSymmetric :=
  (TauCeti.mem_symmetricHomogeneousSubmodule.mp h.1).1

/-- Degree-`n` homogeneity of a dominance-unitriangular polynomial. -/
theorem IsDominanceUnitriangular.isHomogeneous
    {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ} {μ : n.Partition} {P : MvPolynomial σ R}
    (h : IsDominanceUnitriangular μ P) :
    P.IsHomogeneous n :=
  (TauCeti.mem_symmetricHomogeneousSubmodule.mp h.1).2

/-- Monicity (`P.coeff (partWeight σ μ) = 1`) extracted from `IsDominanceUnitriangular`. -/
theorem IsDominanceUnitriangular.coeff_partWeight_self
    {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ} {μ : n.Partition} {P : MvPolynomial σ R}
    (h : IsDominanceUnitriangular μ P) :
    P.coeff (partWeight σ μ) = 1 :=
  h.2.1

/-- Vanishing of `P.coeff (partWeight σ ν)` outside the dominance lower ideal extracted from
`IsDominanceUnitriangular`. -/
theorem IsDominanceUnitriangular.coeff_partWeight_eq_zero_of_not_dominates
    {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ} {μ : n.Partition} {P : MvPolynomial σ R}
    (h : IsDominanceUnitriangular μ P) {ν : n.Partition}
    (hν : ν.parts.card ≤ Fintype.card σ) (hndom : ¬ μ.Dominates ν) :
    P.coeff (partWeight σ ν) = 0 :=
  h.2.2 ν hν hndom

/-- When `μ.parts.card ≤ Fintype.card σ`, `IsDominanceUnitriangular μ P` is equivalent to an
explicit monic expansion `P = m_μ + ∑_{ν <_dom μ} c ν • m_ν` in the monomial symmetric basis. -/
theorem isDominanceUnitriangular_iff_exists_sum_strictlyDominates
    {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] {n : ℕ}
    {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ) {P : MvPolynomial σ R} :
    IsDominanceUnitriangular μ P ↔
      ∃ c : n.Partition → R,
        P = MvPolynomial.msymm σ R μ +
          ∑ ν ∈ Finset.univ.filter
              (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ ∧ μ.StrictlyDominates ν),
            c ν • MvPolynomial.msymm σ R ν := by
  constructor
  · rintro ⟨hmem, hdiag, htri⟩
    refine ⟨fun ν ↦ P.coeff (partWeight σ ν), ?_⟩
    let pElem : symmetricHomogeneousSubmodule σ R n := ⟨P, hmem⟩
    have hrepr : P = ∑ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        P.coeff (partWeight σ ν.val) • MvPolynomial.msymm σ R ν.val := by
      have h := congrArg Subtype.val ((msymmBasis σ R n).sum_repr pElem)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_msymmBasis,
        msymmBasis_repr_apply, pElem] using h.symm
    have hsub_sum : ∑ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
          P.coeff (partWeight σ ν.val) • MvPolynomial.msymm σ R ν.val =
        ∑ ν ∈ Finset.univ.filter (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ),
          P.coeff (partWeight σ ν) • MvPolynomial.msymm σ R ν :=
      (Finset.sum_subtype (Finset.univ.filter fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ)
        (fun _ ↦ by simp) (fun ν ↦ P.coeff (partWeight σ ν) • MvPolynomial.msymm σ R ν)).symm
    have hmem_μ : μ ∈ Finset.univ.filter
        (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ) := by simp [hμ]
    have hsplit : ∑ ν ∈ Finset.univ.filter (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ),
          P.coeff (partWeight σ ν) • MvPolynomial.msymm σ R ν =
        MvPolynomial.msymm σ R μ +
          ∑ ν ∈ (Finset.univ.filter (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ)).erase μ,
            P.coeff (partWeight σ ν) • MvPolynomial.msymm σ R ν := by
      rw [← Finset.add_sum_erase _ _ hmem_μ, hdiag, one_smul]
    have hsub : Finset.univ.filter
          (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ ∧ μ.StrictlyDominates ν) ⊆
        (Finset.univ.filter (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ)).erase μ := by
      intro ν hν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        _root_.Nat.Partition.strictlyDominates_iff] at hν ⊢
      exact ⟨Ne.symm hν.2.2, hν.1⟩
    have herase : ∑ ν ∈ (Finset.univ.filter
          (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ)).erase μ,
          P.coeff (partWeight σ ν) • MvPolynomial.msymm σ R ν =
        ∑ ν ∈ Finset.univ.filter
          (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ ∧ μ.StrictlyDominates ν),
          P.coeff (partWeight σ ν) • MvPolynomial.msymm σ R ν := by
      refine (Finset.sum_subset hsub fun ν hν hnot ↦ ?_).symm
      have hν_er := Finset.mem_erase.mp hν
      have hν_card : ν.parts.card ≤ Fintype.card σ := (Finset.mem_filter.mp hν_er.2).2
      have hndom : ¬ μ.Dominates ν := fun hdom ↦ hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hν_card,
          _root_.Nat.Partition.strictlyDominates_iff.mpr ⟨hdom, Ne.symm hν_er.1⟩⟩)
      rw [htri ν hν_card hndom, zero_smul]
    exact hrepr.trans (hsub_sum.trans (hsplit.trans (congrArg _ herase)))
  · rintro ⟨c, rfl⟩
    refine ⟨Submodule.add_mem _ (msymm_mem_symmetricHomogeneousSubmodule μ)
      (Submodule.sum_mem _ fun ν _ ↦
        Submodule.smul_mem _ _ (msymm_mem_symmetricHomogeneousSubmodule ν)), ?_, ?_⟩
    · rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, coeff_msymm_partWeight R μ μ hμ, ite_eq_left rfl,
        MvPolynomial.coeff_sum]
      suffices hzero : ∑ x ∈ Finset.univ.filter
          (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ ∧ μ.StrictlyDominates ν),
          (c x • MvPolynomial.msymm σ R x).coeff (partWeight σ μ) = 0 by
        rw [hzero, add_zero]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hne : μ ≠ ν := (_root_.Nat.Partition.strictlyDominates_iff.mp
        (Finset.mem_filter.mp hν).2.2).2
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_msymm_partWeight R ν μ hμ,
        ite_eq_right hne, smul_zero]
    · intro ξ hξ hndom
      have hne : ξ ≠ μ := fun h ↦ hndom (h ▸ _root_.Nat.Partition.dominates_refl μ)
      rw [← MvPolynomial.lcoeff_apply, map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply, coeff_msymm_partWeight R μ ξ hξ, ite_eq_right hne, zero_add,
        MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      have hsd : μ.StrictlyDominates ν := (Finset.mem_filter.mp hν).2.2
      have hdom : μ.Dominates ν := (_root_.Nat.Partition.strictlyDominates_iff.mp hsd).1
      have hne' : ξ ≠ ν := fun h ↦ hndom (h ▸ hdom)
      rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_msymm_partWeight R ν ξ hξ,
        ite_eq_right hne', smul_zero]

/-- A polynomial `P : MvPolynomial σ ℂ` is a **monic Macdonald polynomial** of shape `μ` at
parameters `(q, t)` if `P` is dominance-unitriangular of shape `μ` and orthogonal under
`macdonaldTorusInner σ q t` to `m_ν` for every alphabet-recorded `ν` strictly dominated by `μ`. -/
def IsMacdonaldPoly {σ : Type*} [Fintype σ] (q t : ℂ) {n : ℕ}
    (μ : n.Partition) (P : MvPolynomial σ ℂ) : Prop :=
  IsDominanceUnitriangular μ P ∧
    ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
      macdonaldTorusInner σ q t P (by classical exact MvPolynomial.msymm σ ℂ ν) = 0

/-- Defining conjunction for `IsMacdonaldPoly q t μ P`. -/
theorem isMacdonaldPoly_def {σ : Type*} [Fintype σ] (q t : ℂ) {n : ℕ}
    (μ : n.Partition) (P : MvPolynomial σ ℂ) :
    IsMacdonaldPoly q t μ P =
      (IsDominanceUnitriangular μ P ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
          macdonaldTorusInner σ q t P (by classical exact MvPolynomial.msymm σ ℂ ν) = 0) :=
  rfl

/-- Logical characterization of `IsMacdonaldPoly q t μ P` without `[DecidableEq σ]`. -/
@[simp, grind =]
theorem isMacdonaldPoly_iff {σ : Type*} [Fintype σ] {q t : ℂ} {n : ℕ}
    {μ : n.Partition} {P : MvPolynomial σ ℂ} :
    IsMacdonaldPoly q t μ P ↔
      IsDominanceUnitriangular μ P ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
          macdonaldTorusInner σ q t P (by classical exact MvPolynomial.msymm σ ℂ ν) = 0 :=
  Iff.rfl

/-- Characterization of `IsMacdonaldPoly q t μ P` directly in terms of `MvPolynomial.msymm` when
`[DecidableEq σ]` is available. -/
theorem isMacdonaldPoly_iff_msymm {σ : Type*} [Fintype σ] [DecidableEq σ] {q t : ℂ} {n : ℕ}
    {μ : n.Partition} {P : MvPolynomial σ ℂ} :
    IsMacdonaldPoly q t μ P ↔
      IsDominanceUnitriangular μ P ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
          macdonaldTorusInner σ q t P (MvPolynomial.msymm σ ℂ ν) = 0 := by
  rw [isMacdonaldPoly_iff]
  congr!

/-- A polynomial `P : MvPolynomial σ ℂ` is a **monic Macdonald polynomial at $t = 1$** of shape
`μ` if `P` is dominance-unitriangular of shape `μ` and orthogonal under `torusConstInner σ` to
`m_ν` for every alphabet-recorded `ν` strictly dominated by `μ`. -/
def IsMacdonaldConstPoly {σ : Type*} [Fintype σ] {n : ℕ}
    (μ : n.Partition) (P : MvPolynomial σ ℂ) : Prop :=
  IsDominanceUnitriangular μ P ∧
    ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
      torusConstInner σ P (by classical exact MvPolynomial.msymm σ ℂ ν) = 0

/-- Defining conjunction for `IsMacdonaldConstPoly μ P`. -/
theorem isMacdonaldConstPoly_def {σ : Type*} [Fintype σ] {n : ℕ}
    (μ : n.Partition) (P : MvPolynomial σ ℂ) :
    IsMacdonaldConstPoly μ P =
      (IsDominanceUnitriangular μ P ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
          torusConstInner σ P (by classical exact MvPolynomial.msymm σ ℂ ν) = 0) :=
  rfl

/-- Logical characterization of `IsMacdonaldConstPoly μ P` without `[DecidableEq σ]`. -/
@[simp, grind =]
theorem isMacdonaldConstPoly_iff {σ : Type*} [Fintype σ] {n : ℕ}
    {μ : n.Partition} {P : MvPolynomial σ ℂ} :
    IsMacdonaldConstPoly μ P ↔
      IsDominanceUnitriangular μ P ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
          torusConstInner σ P (by classical exact MvPolynomial.msymm σ ℂ ν) = 0 :=
  Iff.rfl

/-- Characterization of `IsMacdonaldConstPoly μ P` directly in terms of `MvPolynomial.msymm` when
`[DecidableEq σ]` is available. -/
theorem isMacdonaldConstPoly_iff_msymm {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {μ : n.Partition} {P : MvPolynomial σ ℂ} :
    IsMacdonaldConstPoly μ P ↔
      IsDominanceUnitriangular μ P ∧
        ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
          torusConstInner σ P (MvPolynomial.msymm σ ℂ ν) = 0 := by
  rw [isMacdonaldConstPoly_iff]
  congr!

end Definitions

/-! ### Dominance-unitriangular basis theorem and orthogonal uniqueness -/

section BasisAndUniqueness

open scoped PartitionLex in
/-- The transition determinant from `msymmBasis σ R n` to any dominance-unitriangular family is a
unit (`1`). -/
theorem isUnit_det_dominanceUnitriangular {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    {P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ R}
    (hP : ∀ μ, IsDominanceUnitriangular μ.val (P μ)) :
    IsUnit ((msymmBasis σ R n).det fun μ ↦ ⟨P μ, (hP μ).1⟩) := by
  let pElem (μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ}) :
      symmetricHomogeneousSubmodule σ R n := ⟨P μ, (hP μ).1⟩
  have htri : ((msymmBasis σ R n).toMatrix pElem).IsUpperTriangular := by
    intro ν μ hμν
    have hlt : (μ : n.Partition) < (ν : n.Partition) := Subtype.coe_lt_coe.mpr hμν
    rw [Module.Basis.toMatrix_apply, msymmBasis_repr_apply]
    exact (hP μ).2.2 ν.val ν.property fun hdom ↦
      not_le.mpr hlt (_root_.Nat.Partition.lex_le_of_dominates hdom)
  have hdiag : ∏ ν, (msymmBasis σ R n).toMatrix pElem ν ν = 1 :=
    Finset.prod_eq_one fun ν _ ↦ by
      rw [Module.Basis.toMatrix_apply, msymmBasis_repr_apply]
      exact (hP ν).2.1
  rw [Module.Basis.det_apply, Matrix.det_of_isUpperTriangular htri, hdiag]
  exact isUnit_one

/-- **Dominance-unitriangular basis theorem**: over any commutative ring `R`, any family
`P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ R` of
dominance-unitriangular polynomials forms an `R`-basis of `symmetricHomogeneousSubmodule σ R n`. -/
noncomputable def dominanceUnitriangularBasis {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    {P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ R}
    (hP : ∀ μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ},
      IsDominanceUnitriangular μ.val (P μ)) :
    Module.Basis {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} R
      (symmetricHomogeneousSubmodule σ R n) :=
  .mk ((Module.Basis.is_basis_iff_det _).mpr (isUnit_det_dominanceUnitriangular hP)).1
    ((Module.Basis.is_basis_iff_det _).mpr (isUnit_det_dominanceUnitriangular hP)).2.ge

/-- Coercing the `μ`-th vector of `dominanceUnitriangularBasis hP` to `MvPolynomial σ R` recovers
`P μ`. -/
@[simp, grind =]
theorem coe_dominanceUnitriangularBasis {σ R : Type*} [Fintype σ] [CommRing R] {n : ℕ}
    {P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ R}
    (hP : ∀ μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ},
      IsDominanceUnitriangular μ.val (P μ))
    (μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ}) :
    ((dominanceUnitriangularBasis hP μ : symmetricHomogeneousSubmodule σ R n) :
      MvPolynomial σ R) = P μ := by
  simp [dominanceUnitriangularBasis]

private theorem sum_right_conj_additive {α : Type*} [AddCommMonoid α] [Module ℂ α]
    {ι : Type*} (s : Finset ι) {B : α → ℂ} (h0 : B 0 = 0)
    (hadd : ∀ g₁ g₂, B (g₁ + g₂) = B g₁ + B g₂)
    (hsmul : ∀ (c : ℂ) g, B (c • g) = star c * B g)
    (c : ι → ℂ) (v : ι → α) :
    B (∑ i ∈ s, c i • v i) = ∑ i ∈ s, star (c i) * B (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, hadd, hsmul, ih, Finset.sum_insert ha]

/-- **Equivalence of lower-monomial orthogonality and pairwise strict-dominance orthogonality**:
for any pairing `B` on `MvPolynomial σ ℂ` that is conjugate-linear in its second argument at `P μ`
and any dominance-unitriangular family `P`, `B (P μ)` annihilates `m_ν` for all `ν <_dom μ` if and
only if `B (P μ)` annihilates `P ν` for all `ν <_dom μ`. -/
theorem forall_strictlyDominates_msymm_eq_zero_iff {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ ℂ}
    (hP : ∀ μ, IsDominanceUnitriangular μ.val (P μ))
    (B : MvPolynomial σ ℂ → MvPolynomial σ ℂ → ℂ)
    (μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ})
    (h0 : B (P μ) 0 = 0)
    (hadd : ∀ g₁ g₂, B (P μ) (g₁ + g₂) = B (P μ) g₁ + B (P μ) g₂)
    (hsmul : ∀ (c : ℂ) g, B (P μ) (c • g) = star c * B (P μ) g) :
    (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        μ.val.StrictlyDominates ν.val → B (P μ) (MvPolynomial.msymm σ ℂ ν.val) = 0) ↔
      (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        μ.val.StrictlyDominates ν.val → B (P μ) (P ν) = 0) := by
  have hP_exp : ∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
      P ν = MvPolynomial.msymm σ ℂ ν.val +
        ∑ ξ ∈ Finset.univ.filter
            (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ} ↦
              ν.val.StrictlyDominates ξ.val),
          (P ν).coeff (partWeight σ ξ.val) • MvPolynomial.msymm σ ℂ ξ.val := by
    intro ν
    have hPν := hP ν
    let pElem : symmetricHomogeneousSubmodule σ ℂ n := ⟨P ν, hPν.1⟩
    have hrepr : P ν = ∑ ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ},
        (P ν).coeff (partWeight σ ξ.val) • MvPolynomial.msymm σ ℂ ξ.val := by
      have h := congrArg Subtype.val ((msymmBasis σ ℂ n).sum_repr pElem)
      simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_msymmBasis,
        msymmBasis_repr_apply, pElem] using h.symm
    have hsplit : ∑ ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ},
          (P ν).coeff (partWeight σ ξ.val) • MvPolynomial.msymm σ ℂ ξ.val =
        MvPolynomial.msymm σ ℂ ν.val +
          ∑ ξ ∈ (Finset.univ : Finset {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ}).erase ν,
            (P ν).coeff (partWeight σ ξ.val) • MvPolynomial.msymm σ ℂ ξ.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν), hPν.2.1, one_smul]
    have hsub : Finset.univ.filter
          (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ} ↦
            ν.val.StrictlyDominates ξ.val) ⊆
        (Finset.univ : Finset _).erase ν := by
      intro ξ hξ
      rw [Finset.mem_erase]
      have hsd : ν.val.StrictlyDominates ξ.val := (Finset.mem_filter.mp hξ).2
      refine ⟨fun h ↦ (_root_.Nat.Partition.strictlyDominates_iff.mp hsd).2
        (congrArg Subtype.val h.symm), Finset.mem_univ _⟩
    have herase : ∑ ξ ∈ (Finset.univ : Finset _).erase ν,
          (P ν).coeff (partWeight σ ξ.val) • MvPolynomial.msymm σ ℂ ξ.val =
        ∑ ξ ∈ Finset.univ.filter
            (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ} ↦
              ν.val.StrictlyDominates ξ.val),
          (P ν).coeff (partWeight σ ξ.val) • MvPolynomial.msymm σ ℂ ξ.val := by
      refine (Finset.sum_subset hsub fun ξ hξ hnot ↦ ?_).symm
      have hne : ξ ≠ ν := (Finset.mem_erase.mp hξ).1
      have hndom : ¬ ν.val.Dominates ξ.val := fun hdom ↦ hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, _root_.Nat.Partition.strictlyDominates_iff.mpr
          ⟨hdom, fun h ↦ hne (Subtype.ext h.symm)⟩⟩)
      rw [hPν.2.2 ξ.val ξ.property hndom, zero_smul]
    exact hrepr.trans (hsplit.trans (congrArg _ herase))
  constructor
  · intro hm ν hμν
    conv_lhs => rw [hP_exp ν]
    rw [hadd, hm ν hμν, zero_add, sum_right_conj_additive _ h0 hadd hsmul]
    refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
    have hνξ : ν.val.StrictlyDominates ξ.val := (Finset.mem_filter.mp hξ).2
    rw [hm ξ (IsTrans.trans _ _ _ hμν hνξ), mul_zero]
  · intro hBP
    have hmain : ∀ k : ℕ, ∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        (Finset.univ.filter
          (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ} ↦
            ν.val.StrictlyDominates ξ.val)).card = k →
        μ.val.StrictlyDominates ν.val → B (P μ) (MvPolynomial.msymm σ ℂ ν.val) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro ν hk hμν
        have h1 : B (P μ) (P ν) = B (P μ) (MvPolynomial.msymm σ ℂ ν.val) +
            ∑ ξ ∈ Finset.univ.filter
                (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ} ↦
                  ν.val.StrictlyDominates ξ.val),
              star ((P ν).coeff (partWeight σ ξ.val)) *
                B (P μ) (MvPolynomial.msymm σ ℂ ξ.val) := by
          conv_lhs => rw [hP_exp ν]
          rw [hadd, sum_right_conj_additive _ h0 hadd hsmul]
        rw [hBP ν hμν] at h1
        have hsum_zero : ∑ ξ ∈ Finset.univ.filter
              (fun ξ : {ξ : n.Partition // ξ.parts.card ≤ Fintype.card σ} ↦
                ν.val.StrictlyDominates ξ.val),
            star ((P ν).coeff (partWeight σ ξ.val)) *
              B (P μ) (MvPolynomial.msymm σ ℂ ξ.val) = 0 := by
          refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
          have hνξ : ν.val.StrictlyDominates ξ.val := (Finset.mem_filter.mp hξ).2
          have hlt : (Finset.univ.filter
              (fun η : {η : n.Partition // η.parts.card ≤ Fintype.card σ} ↦
                ξ.val.StrictlyDominates η.val)).card < k := by
            rw [← hk]
            refine Finset.card_lt_card ⟨fun η hη ↦ ?_, fun hsub_rev ↦ ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                IsTrans.trans _ _ _ hνξ (Finset.mem_filter.mp hη).2⟩
            · exact irrefl ξ.val (Finset.mem_filter.mp (hsub_rev hξ)).2
          rw [ih _ hlt ξ rfl (IsTrans.trans _ _ _ hμν hνξ), mul_zero]
        rw [hsum_zero, add_zero] at h1
        exact h1.symm
    exact fun ν hμν ↦ hmain _ ν rfl hμν

/-- Specialization of `forall_strictlyDominates_msymm_eq_zero_iff` to `macdonaldTorusInner σ q t`
when `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem macdonaldTorusInner_strictlyDominates_msymm_iff
    {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ} {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    {P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ ℂ}
    (hP : ∀ μ, IsDominanceUnitriangular μ.val (P μ))
    (μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ}) :
    (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        μ.val.StrictlyDominates ν.val →
          macdonaldTorusInner σ q t (P μ) (MvPolynomial.msymm σ ℂ ν.val) = 0) ↔
      (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        μ.val.StrictlyDominates ν.val → macdonaldTorusInner σ q t (P μ) (P ν) = 0) :=
  forall_strictlyDominates_msymm_eq_zero_iff hP (macdonaldTorusInner σ q t) μ
    (macdonaldTorusInner_zero_right q t (P μ))
    (macdonaldTorusInner_add_right hq ht (P μ))
    (fun c g ↦ macdonaldTorusInner_smul_right q t c (P μ) g)

/-- Specialization of `forall_strictlyDominates_msymm_eq_zero_iff` to `torusConstInner σ`. -/
theorem torusConstInner_strictlyDominates_msymm_iff
    {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {P : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ} → MvPolynomial σ ℂ}
    (hP : ∀ μ, IsDominanceUnitriangular μ.val (P μ))
    (μ : {μ : n.Partition // μ.parts.card ≤ Fintype.card σ}) :
    (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        μ.val.StrictlyDominates ν.val →
          torusConstInner σ (P μ) (MvPolynomial.msymm σ ℂ ν.val) = 0) ↔
      (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ},
        μ.val.StrictlyDominates ν.val → torusConstInner σ (P μ) (P ν) = 0) :=
  forall_strictlyDominates_msymm_eq_zero_iff hP (torusConstInner σ) μ
    (torusConstInner_zero_right (P μ))
    (torusConstInner_add_right (P μ))
    (fun c g ↦ torusConstInner_smul_right c (P μ) g)

private theorem unique_of_sesquilinear_anisotropic {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {B : MvPolynomial σ ℂ → MvPolynomial σ ℂ → ℂ}
    (h0_right : ∀ f, B f 0 = 0)
    (hadd_left : ∀ f₁ f₂ g, B (f₁ + f₂) g = B f₁ g + B f₂ g)
    (hadd_right : ∀ f g₁ g₂, B f (g₁ + g₂) = B f g₁ + B f g₂)
    (hsmul_left : ∀ (c : ℂ) f g, B (c • f) g = c * B f g)
    (hsmul_right : ∀ (c : ℂ) f g, B f (c • g) = star c * B f g)
    (haniso : ∀ h, B h h = 0 → h = 0)
    {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ)
    {P₁ P₂ : MvPolynomial σ ℂ}
    (h₁ : IsDominanceUnitriangular μ P₁)
    (horth₁ : ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
      B P₁ (MvPolynomial.msymm σ ℂ ν) = 0)
    (h₂ : IsDominanceUnitriangular μ P₂)
    (horth₂ : ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card σ → μ.StrictlyDominates ν →
      B P₂ (MvPolynomial.msymm σ ℂ ν) = 0) :
    P₁ = P₂ := by
  obtain ⟨c₁, hc₁⟩ := (isDominanceUnitriangular_iff_exists_sum_strictlyDominates hμ).mp h₁
  obtain ⟨c₂, hc₂⟩ := (isDominanceUnitriangular_iff_exists_sum_strictlyDominates hμ).mp h₂
  let S := Finset.univ.filter
    (fun ν : n.Partition ↦ ν.parts.card ≤ Fintype.card σ ∧ μ.StrictlyDominates ν)
  have hdiff : P₁ - P₂ = ∑ ν ∈ S, (c₁ ν - c₂ ν) • MvPolynomial.msymm σ ℂ ν := by
    calc P₁ - P₂
        = (MvPolynomial.msymm σ ℂ μ + ∑ ν ∈ S, c₁ ν • MvPolynomial.msymm σ ℂ ν) -
            (MvPolynomial.msymm σ ℂ μ + ∑ ν ∈ S, c₂ ν • MvPolynomial.msymm σ ℂ ν) := by
          rw [hc₁, hc₂]
      _ = ∑ ν ∈ S, c₁ ν • MvPolynomial.msymm σ ℂ ν -
            ∑ ν ∈ S, c₂ ν • MvPolynomial.msymm σ ℂ ν := add_sub_add_left_eq_sub _ _ _
      _ = ∑ ν ∈ S, (c₁ ν - c₂ ν) • MvPolynomial.msymm σ ℂ ν := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ν _ ↦ (sub_smul (c₁ ν) (c₂ ν) _).symm
  have hsub_left : ∀ f₁ f₂ g, B (f₁ - f₂) g = B f₁ g - B f₂ g := by
    intro f₁ f₂ g
    have hneg : f₁ - f₂ = f₁ + (-1 : ℂ) • f₂ := by simp [sub_eq_add_neg]
    rw [hneg, hadd_left, hsmul_left]
    ring
  have hBself : B (P₁ - P₂) (P₁ - P₂) = 0 := by
    conv_rhs in B (P₁ - P₂) _ => rw [hdiff]
    rw [sum_right_conj_additive S (h0_right _) (hadd_right _)
      (fun c g ↦ hsmul_right c _ g)]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    obtain ⟨hν_card, hμν⟩ := (Finset.mem_filter.mp hν).2
    rw [hsub_left, horth₁ ν hν_card hμν, horth₂ ν hν_card hμν, sub_self, mul_zero]
  exact sub_eq_zero.mp (haniso (P₁ - P₂) hBself)

/-- **Orthogonal uniqueness of monic Macdonald polynomials**: for real parameters
$q, t \in (-1, 1)$ and `μ.parts.card ≤ Fintype.card σ`, at most one polynomial satisfies
`IsMacdonaldPoly (q : ℂ) (t : ℂ) μ`. -/
theorem IsMacdonaldPoly.eq_of_ofReal {σ : Type*} [Fintype σ] {q t : ℝ}
    (hq : |q| < 1) (ht : |t| < 1) {n : ℕ} {μ : n.Partition}
    (hμ : μ.parts.card ≤ Fintype.card σ) {P₁ P₂ : MvPolynomial σ ℂ}
    (h₁ : IsMacdonaldPoly (q : ℂ) (t : ℂ) μ P₁)
    (h₂ : IsMacdonaldPoly (q : ℂ) (t : ℂ) μ P₂) :
    P₁ = P₂ := by
  classical
  have hq' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have ht' : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real] using ht
  obtain ⟨hdu₁, horth₁⟩ := isMacdonaldPoly_iff_msymm.mp h₁
  obtain ⟨hdu₂, horth₂⟩ := isMacdonaldPoly_iff_msymm.mp h₂
  exact unique_of_sesquilinear_anisotropic
    (macdonaldTorusInner_zero_right (q : ℂ) (t : ℂ))
    (macdonaldTorusInner_add_left hq' ht')
    (macdonaldTorusInner_add_right hq' ht')
    (macdonaldTorusInner_smul_left (q : ℂ) (t : ℂ))
    (macdonaldTorusInner_smul_right (q : ℂ) (t : ℂ))
    (fun h hh ↦ (macdonaldTorusInner_self_ofReal_eq_zero_iff hq ht h).mp hh)
    hμ hdu₁ horth₁ hdu₂ horth₂

/-- **Orthogonal uniqueness at $t = 1$**: for `μ.parts.card ≤ Fintype.card σ`, at most one
polynomial satisfies `IsMacdonaldConstPoly μ`. -/
theorem IsMacdonaldConstPoly.unique {σ : Type*} [Fintype σ] {n : ℕ} {μ : n.Partition}
    (hμ : μ.parts.card ≤ Fintype.card σ) {P₁ P₂ : MvPolynomial σ ℂ}
    (h₁ : IsMacdonaldConstPoly μ P₁) (h₂ : IsMacdonaldConstPoly μ P₂) :
    P₁ = P₂ := by
  classical
  obtain ⟨hdu₁, horth₁⟩ := isMacdonaldConstPoly_iff_msymm.mp h₁
  obtain ⟨hdu₂, horth₂⟩ := isMacdonaldConstPoly_iff_msymm.mp h₂
  exact unique_of_sesquilinear_anisotropic
    torusConstInner_zero_right
    torusConstInner_add_left
    torusConstInner_add_right
    torusConstInner_smul_left
    torusConstInner_smul_right
    (fun h hh ↦ (torusConstInner_self_eq_zero_iff h).mp hh)
    hμ hdu₁ horth₁ hdu₂ horth₂

end BasisAndUniqueness

/-! ### Global $N$-variable Macdonald specializations -/

section GlobalSpecializations

/-- **Schur polynomials are dominance-unitriangular** over any commutative semiring `R` whenever
`μ.parts.card ≤ Fintype.card σ`. -/
theorem isDominanceUnitriangular_schurPoly {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ) :
    IsDominanceUnitriangular μ (schurPoly σ R μ) := by
  refine ⟨schurPoly_mem_symmetricHomogeneousSubmodule μ, ?_, ?_⟩
  · rw [coeff_schurPoly_partWeight μ μ (by rwa [YoungDiagram.colLen_zero_ofPartition]),
      kostkaNumber_self, Nat.cast_one]
  · intro ν _ hndom
    exact coeff_schurPoly_partWeight_eq_zero_of_not_dominates μ ν hndom

/-- **Schur specialization at $t = q$**: for `‖q‖ < 1` and `μ.parts.card ≤ Fintype.card σ`,
`schurPoly σ ℂ μ` is a monic Macdonald polynomial of shape `μ` at $(q, q)$. -/
theorem isMacdonaldPoly_self_schurPoly {σ : Type*} [Fintype σ] {n : ℕ} {q : ℂ}
    (hq : ‖q‖ < 1) {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ) :
    IsMacdonaldPoly q q μ (schurPoly σ ℂ μ) := by
  classical
  rw [isMacdonaldPoly_iff_msymm]
  refine ⟨isDominanceUnitriangular_schurPoly hμ, fun ν hν hsd ↦ ?_⟩
  have horth := (macdonaldTorusInner_strictlyDominates_msymm_iff (σ := σ) (n := n) hq hq
    (P := fun ξ ↦ schurPoly σ ℂ ξ.val)
    (fun ξ ↦ isDominanceUnitriangular_schurPoly ξ.property)
    ⟨μ, hμ⟩).mpr fun ξ hμξ ↦ by
      have hne : μ ≠ ξ.val := (_root_.Nat.Partition.strictlyDominates_iff.mp hμξ).2
      rw [macdonaldTorusInner_self_schurPoly hq μ ξ.val ξ.property, ite_eq_right hne]
  exact horth ⟨ν, hν⟩ hsd

/-- **Unique Schur characterization at real $t = q \in (-1, 1)$**: for `|q| < 1` and
`μ.parts.card ≤ Fintype.card σ`, `P` is a monic Macdonald polynomial of shape `μ` at `(q, q)` if
and only if `P = schurPoly σ ℂ μ`. -/
theorem isMacdonaldPoly_self_ofReal_iff {σ : Type*} [Fintype σ] {n : ℕ} {q : ℝ}
    (hq : |q| < 1) {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ)
    {P : MvPolynomial σ ℂ} :
    IsMacdonaldPoly (q : ℂ) (q : ℂ) μ P ↔ P = schurPoly σ ℂ μ := by
  have hq' : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  refine ⟨fun hP ↦ hP.eq_of_ofReal hq hq hμ (isMacdonaldPoly_self_schurPoly hq' hμ), ?_⟩
  rintro rfl
  exact isMacdonaldPoly_self_schurPoly hq' hμ

/-- **Monomial symmetric polynomials are dominance-unitriangular** over any commutative semiring
`R` whenever `μ.parts.card ≤ Fintype.card σ`. -/
theorem isDominanceUnitriangular_msymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n : ℕ} {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ) :
    IsDominanceUnitriangular μ (MvPolynomial.msymm σ R μ) := by
  refine ⟨msymm_mem_symmetricHomogeneousSubmodule μ, ?_, ?_⟩
  · rw [coeff_msymm_partWeight R μ μ hμ, ite_eq_left rfl]
  · intro ν hν hndom
    have hne : ν ≠ μ := fun h ↦ hndom (h ▸ _root_.Nat.Partition.dominates_refl μ)
    rw [coeff_msymm_partWeight R μ ν hν, ite_eq_right hne]

/-- **Monomial specialization at $t = 1$**: for `μ.parts.card ≤ Fintype.card σ`,
`MvPolynomial.msymm σ ℂ μ` satisfies `IsMacdonaldConstPoly μ`. -/
theorem isMacdonaldConstPoly_msymm {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ) :
    IsMacdonaldConstPoly μ (MvPolynomial.msymm σ ℂ μ) := by
  rw [isMacdonaldConstPoly_iff_msymm]
  refine ⟨isDominanceUnitriangular_msymm hμ, fun ν _ hsd ↦ ?_⟩
  exact torusConstInner_msymm_of_ne (_root_.Nat.Partition.strictlyDominates_iff.mp hsd).2

/-- **Unique monomial characterization at $t = 1$**: for `μ.parts.card ≤ Fintype.card σ`, `P`
satisfies `IsMacdonaldConstPoly μ` if and only if `P = MvPolynomial.msymm σ ℂ μ`. -/
theorem isMacdonaldConstPoly_iff_eq_msymm {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {μ : n.Partition} (hμ : μ.parts.card ≤ Fintype.card σ) {P : MvPolynomial σ ℂ} :
    IsMacdonaldConstPoly μ P ↔ P = MvPolynomial.msymm σ ℂ μ :=
  ⟨fun hP ↦ hP.unique hμ (isMacdonaldConstPoly_msymm hμ), fun h ↦ h ▸ isMacdonaldConstPoly_msymm hμ⟩

/-- **Minimality of `(1ⁿ)` in the dominance order**: every partition `ν` of `n` dominates
`TauCeti.Nat.Partition.ones n`. -/
@[simp]
theorem dominates_ones {n : ℕ} (ν : n.Partition) :
    ν.Dominates (TauCeti.Nat.Partition.ones n) := by
  rw [_root_.Nat.Partition.dominates_iff_forall_sum_map_min_le]
  intro k
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate, Multiset.sum_replicate,
    smul_eq_mul]
  rcases _root_.Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [min_eq_right hk, mul_one]
    calc (ν.parts.map (min k)).sum
        ≤ (ν.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ fun _ _ ↦ min_le_right _ _
      _ = n := by rw [Multiset.map_id, ν.parts_sum]

/-- No partition `ν` of `n` is strictly dominated by `TauCeti.Nat.Partition.ones n`. -/
theorem not_strictlyDominates_ones {n : ℕ} (ν : n.Partition) :
    ¬ (TauCeti.Nat.Partition.ones n).StrictlyDominates ν := by
  rw [_root_.Nat.Partition.strictlyDominates_iff]
  rintro ⟨hdom, hne⟩
  exact hne (hdom.antisymm (dominates_ones ν))

/-- Whenever `n ≤ Fintype.card σ`, the `n`-th elementary symmetric polynomial
`MvPolynomial.esymm σ R n` is dominance-unitriangular of minimal shape
`TauCeti.Nat.Partition.ones n` over any commutative semiring `R`. -/
theorem isDominanceUnitriangular_esymm {σ R : Type*} [Fintype σ] [CommSemiring R] {n : ℕ}
    (hn : n ≤ Fintype.card σ) :
    IsDominanceUnitriangular (TauCeti.Nat.Partition.ones n) (MvPolynomial.esymm σ R n) := by
  rw [← schurPoly_ones]
  refine isDominanceUnitriangular_schurPoly ?_
  simpa [TauCeti.Nat.Partition.ones_parts] using hn

/-- **Elementary specialization at minimal shape `(1ⁿ)`**: whenever `n ≤ Fintype.card σ`,
`MvPolynomial.esymm σ ℂ n` is a monic Macdonald polynomial of shape
`TauCeti.Nat.Partition.ones n` at `(q, t)` for *all* complex parameters `q, t : ℂ`. -/
theorem isMacdonaldPoly_ones_esymm {σ : Type*} [Fintype σ] {n : ℕ}
    (hn : n ≤ Fintype.card σ) (q t : ℂ) :
    IsMacdonaldPoly q t (TauCeti.Nat.Partition.ones n) (MvPolynomial.esymm σ ℂ n) :=
  ⟨isDominanceUnitriangular_esymm hn, fun ν _ hsd ↦ absurd hsd (not_strictlyDominates_ones ν)⟩

/-- **Unique elementary characterization at minimal shape `(1ⁿ)`**: for real $q, t \in (-1, 1)$
and `n ≤ Fintype.card σ`, `P` satisfies `IsMacdonaldPoly (q : ℂ) (t : ℂ) (ones n) P` if and only if
`P = MvPolynomial.esymm σ ℂ n`. -/
theorem isMacdonaldPoly_ones_ofReal_iff {σ : Type*} [Fintype σ] {n : ℕ} {q t : ℝ}
    (hq : |q| < 1) (ht : |t| < 1) (hn : n ≤ Fintype.card σ) {P : MvPolynomial σ ℂ} :
    IsMacdonaldPoly (q : ℂ) (t : ℂ) (TauCeti.Nat.Partition.ones n) P ↔
      P = MvPolynomial.esymm σ ℂ n := by
  have hcard : (TauCeti.Nat.Partition.ones n).parts.card ≤ Fintype.card σ := by
    simpa [TauCeti.Nat.Partition.ones_parts] using hn
  refine ⟨fun hP ↦ hP.eq_of_ofReal hq ht hcard (isMacdonaldPoly_ones_esymm hn _ _), ?_⟩
  rintro rfl
  exact isMacdonaldPoly_ones_esymm hn _ _

end GlobalSpecializations

/-! ### Active separation and non-vacuity witnesses on `Fin 2` -/

section Witnesses

private theorem schurPoly_ne_msymm_fin2_indiscrete2 :
    schurPoly (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2) ≠
      MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2) := by
  intro h
  have hd_card : (TauCeti.Nat.Partition.ones 2).parts.card ≤ Fintype.card (Fin 2) := by simp
  have hne_part : TauCeti.Nat.Partition.ones 2 ≠ _root_.Nat.Partition.indiscrete 2 := by
    intro heq
    have hc := congrArg (fun p : _root_.Nat.Partition 2 ↦ p.parts.card) heq
    simp [_root_.Nat.Partition.indiscrete_parts] at hc
  have hm : (MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)).coeff
      (partWeight (Fin 2) (TauCeti.Nat.Partition.ones 2)) = 0 := by
    rw [coeff_msymm_partWeight ℂ _ _ hd_card, ite_eq_right hne_part]
  have hs : (schurPoly (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)).coeff
      (partWeight (Fin 2) (TauCeti.Nat.Partition.ones 2)) = 1 := by
    rw [schurPoly_indiscrete, hsymm_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_prod_univ_X_pow]
    have hmem : (fun i : Fin 2 ↦ partWeight (Fin 2) (TauCeti.Nat.Partition.ones 2) i) ∈
        Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 := by
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      have hdeg := degree_partWeight (σ := Fin 2) (TauCeti.Nat.Partition.ones 2) hd_card
      rwa [Finsupp.degree_eq_sum] at hdeg
    rw [Finset.sum_eq_single (fun i ↦ partWeight (Fin 2) (TauCeti.Nat.Partition.ones 2) i)]
    · simp
    · intro γ _ hne
      rw [ite_eq_right]
      exact fun hall ↦ hne (funext hall)
    · exact fun habs ↦ absurd hmem habs
  rw [h, hm] at hs
  exact zero_ne_one hs

/-- Positive witness on `Fin 2` (`n = 2`): `schurPoly (Fin 2) ℂ (indiscrete 2)` satisfies
`IsMacdonaldPoly 0 0 (indiscrete 2)`. -/
theorem isMacdonaldPoly_fin2_zero_schurPoly :
    IsMacdonaldPoly 0 0 (_root_.Nat.Partition.indiscrete 2)
      (schurPoly (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) := by
  have hcard : (_root_.Nat.Partition.indiscrete 2).parts.card ≤ Fintype.card (Fin 2) := by
    simp [_root_.Nat.Partition.indiscrete_parts]
  exact isMacdonaldPoly_self_schurPoly (by norm_num) hcard

/-- Separation witness on `Fin 2` (`n = 2`): `MvPolynomial.msymm (Fin 2) ℂ (indiscrete 2)` is
dominance-unitriangular and satisfies `IsMacdonaldConstPoly`, yet does *not* satisfy
`IsMacdonaldPoly 0 0 (indiscrete 2)`. -/
theorem not_isMacdonaldPoly_fin2_zero_msymm :
    IsDominanceUnitriangular (_root_.Nat.Partition.indiscrete 2)
        (MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) ∧
      IsMacdonaldConstPoly (_root_.Nat.Partition.indiscrete 2)
        (MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) ∧
      ¬ IsMacdonaldPoly 0 0 (_root_.Nat.Partition.indiscrete 2)
        (MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) := by
  have hcard : (_root_.Nat.Partition.indiscrete 2).parts.card ≤ Fintype.card (Fin 2) := by
    simp [_root_.Nat.Partition.indiscrete_parts]
  refine ⟨isDominanceUnitriangular_msymm hcard, isMacdonaldConstPoly_msymm hcard, fun hmac ↦ ?_⟩
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  have hmac' : IsMacdonaldPoly ((0 : ℝ) : ℂ) ((0 : ℝ) : ℂ)
      (_root_.Nat.Partition.indiscrete 2)
      (MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) := by
    simpa using hmac
  have heq := (isMacdonaldPoly_self_ofReal_iff h0 hcard).mp hmac'
  exact schurPoly_ne_msymm_fin2_indiscrete2 heq.symm

/-- Separation witness on `Fin 2` (`n = 2`): `schurPoly (Fin 2) ℂ (indiscrete 2)` is
dominance-unitriangular and satisfies `IsMacdonaldPoly 0 0 (indiscrete 2)`, yet does *not* satisfy
`IsMacdonaldConstPoly (indiscrete 2)`. -/
theorem not_isMacdonaldConstPoly_fin2_schurPoly :
    IsDominanceUnitriangular (_root_.Nat.Partition.indiscrete 2)
        (schurPoly (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) ∧
      IsMacdonaldPoly 0 0 (_root_.Nat.Partition.indiscrete 2)
        (schurPoly (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) ∧
      ¬ IsMacdonaldConstPoly (_root_.Nat.Partition.indiscrete 2)
        (schurPoly (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) := by
  have hcard : (_root_.Nat.Partition.indiscrete 2).parts.card ≤ Fintype.card (Fin 2) := by
    simp [_root_.Nat.Partition.indiscrete_parts]
  refine ⟨isDominanceUnitriangular_schurPoly hcard, isMacdonaldPoly_fin2_zero_schurPoly,
    fun hconst ↦ schurPoly_ne_msymm_fin2_indiscrete2
      ((isMacdonaldConstPoly_iff_eq_msymm hcard).mp hconst)⟩

/-- Non-tautology witness on `Fin 2` (`n = 2`): `(2 : ℂ) • m_{(2)}` belongs to
`symmetricHomogeneousSubmodule (Fin 2) ℂ 2`, yet fails `IsDominanceUnitriangular`. -/
theorem not_isDominanceUnitriangular_fin2_two_smul_msymm :
    (2 : ℂ) • MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2) ∈
        symmetricHomogeneousSubmodule (Fin 2) ℂ 2 ∧
      ¬ IsDominanceUnitriangular (_root_.Nat.Partition.indiscrete 2)
        ((2 : ℂ) • MvPolynomial.msymm (Fin 2) ℂ (_root_.Nat.Partition.indiscrete 2)) := by
  have hcard : (_root_.Nat.Partition.indiscrete 2).parts.card ≤ Fintype.card (Fin 2) := by
    simp [_root_.Nat.Partition.indiscrete_parts]
  refine ⟨Submodule.smul_mem _ _ (msymm_mem_symmetricHomogeneousSubmodule _), fun hdu ↦ ?_⟩
  have h1 := hdu.coeff_partWeight_self
  rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_msymm_partWeight ℂ _ _ hcard,
    ite_eq_left rfl, smul_eq_mul, mul_one] at h1
  norm_num at h1

end Witnesses

end TauCeti
