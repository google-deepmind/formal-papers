module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Projective Linear Systems of Hypersurfaces

Foundational theory for projective linear systems of degree-`d` hypersurfaces in `ℙⁿ(K)`,
represented canonically as vector subspaces
`W : Submodule K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)` and projective subspaces
`L : Projectivization.Subspace K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)`:

1. **Dimension formulas & Grassmann intersection**: exact binomial dimension
   `MvPolynomial.finrank_homogeneousSubmodule_fin_succ` (`(n + d).choose n`) together with
   submodule and projective Grassmann intersection principles
   (`Submodule.exists_mem_inter_ne_zero_of_add_finrank_gt`,
   `Submodule.exists_mem_inter_ne_zero_of_le_of_add_finrank_gt`,
   `Projectivization.Subspace.nonempty_inter_of_add_finrank_gt`).
2. **Homogeneity and irreducibility**: characterization of irreducibility of nonzero homogeneous
   polynomials via positive-degree homogeneous factorizations
   (`MvPolynomial.IsHomogeneous.irreducible_iff_not_exists_mul`), unconditional irreducibility
   in degree `1` (`MvPolynomial.irreducible_of_isHomogeneous_one`), and automatic reducibility of
   binary forms of degree `d ≥ 2` over algebraically closed fields
   (`MvPolynomial.not_irreducible_of_isAlgClosed_fin_two`).
3. **Fixed-hyperplane reducible linear systems**: the submodule
   `MvPolynomial.hyperplaneMultipleSubmodule K n d` of multiples `X 0 * g` of degree `d + 1`,
   with exact dimension `(n + d).choose n` and reducibility of every member when `1 ≤ d`.
4. **Fixed-component bounds & prime-avoidance over infinite fields**: the dimension bound
   `MvPolynomial.finrank_le_choose_of_common_dvd` for systems sharing a non-unit factor, subspace
   avoidance over large or infinite fields (`Submodule.exists_mem_notMem_biUnion_of_card_lt`,
   `Submodule.exists_mem_notMem_biUnion`, `Submodule.exists_mem_notMem_iUnion`), and existence of
   coprime members when no non-unit common divisor exists
   (`MvPolynomial.exists_relPrime_mem_of_not_common_dvd`,
   `MvPolynomial.exists_relPrime_mem_of_forall_dvd_isUnit`).
5. **Vanishing systems at extension points**: the linear system
   `MvPolynomial.vanishingSubmodule` of degree-`d` forms over `K` vanishing at a point
   `P ∈ ℙⁿ(E)`, its codimension bound, and irreducibility from avoidance of lower-degree
   hypersurfaces.
6. **Base cases and sharpness witnesses under standard Lean axioms**: irreducibility of
   `X 0 * X 2 - X 1 ^ 2` over `ℚ` and `ℂ`, `X 0 ^ 2 + X 1 ^ 2` over `ℚ` vs. `ℂ`,
   `hyperplaneMultipleSubmodule ℚ 2 1` of dimension `3`, and finite-field failure of subspace
   avoidance over `ZMod 2`.

## Main declarations

* `MvPolynomial.finrank_homogeneousSubmodule_fin_succ`
* `Submodule.exists_mem_inter_ne_zero_of_le_of_add_finrank_gt`,
  `Submodule.exists_mem_inter_ne_zero_of_add_finrank_gt`,
  `Projectivization.Subspace.nonempty_inter_of_add_finrank_gt`,
  `Projectivization.Subspace.nonempty_inter_homogeneous_of_add_finrank_gt`
* `Submodule.exists_mem_notMem_biUnion_of_card_lt`, `Submodule.exists_mem_notMem_biUnion`,
  `Submodule.exists_mem_notMem_iUnion`
* `MvPolynomial.IsHomogeneous.irreducible_iff_not_exists_mul`,
  `MvPolynomial.irreducible_of_isHomogeneous_one`,
  `MvPolynomial.not_irreducible_of_isAlgClosed_fin_two`
* `MvPolynomial.hyperplaneMultipleSubmodule`, `MvPolynomial.hyperplaneMultipleSubmodule_def`,
  `MvPolynomial.mem_hyperplaneMultipleSubmodule_iff`,
  `MvPolynomial.mem_hyperplaneMultipleSubmodule_iff_X_dvd`,
  `MvPolynomial.finrank_hyperplaneMultipleSubmodule`,
  `MvPolynomial.not_irreducible_of_mem_hyperplaneMultipleSubmodule`,
  `MvPolynomial.hyperplaneMultipleSubspace`, `MvPolynomial.hyperplaneMultipleSubspace_def`,
  `MvPolynomial.submodule_hyperplaneMultipleSubspace`,
  `MvPolynomial.mk_mem_hyperplaneMultipleSubspace_iff`,
  `MvPolynomial.mem_hyperplaneMultipleSubspace_iff_rep`,
  `MvPolynomial.finrank_submodule_hyperplaneMultipleSubspace`,
  `MvPolynomial.not_irreducible_rep_of_mem_hyperplaneMultipleSubspace`
* `MvPolynomial.eq_bot_of_common_dvd_zero`, `MvPolynomial.finrank_le_choose_of_common_dvd`,
  `MvPolynomial.exists_relPrime_mem_of_not_common_dvd`,
  `MvPolynomial.exists_relPrime_mem_of_forall_dvd_isUnit`
* `MvPolynomial.vanishingSubmodule`, `MvPolynomial.vanishingSubmodule_def`,
  `MvPolynomial.mem_vanishingSubmodule_iff`,
  `MvPolynomial.finrank_homogeneousSubmodule_le_add_vanishingSubmodule`,
  `MvPolynomial.not_mem_projectiveZeroSet_of_le_of_not_mem_projectiveZeroSet`,
  `MvPolynomial.irreducible_of_mem_vanishingSubmodule_of_not_mem_projectiveZeroSet`,
  `MvPolynomial.vanishingSubspace`, `MvPolynomial.vanishingSubspace_def`,
  `MvPolynomial.submodule_vanishingSubspace`, `MvPolynomial.mk_mem_vanishingSubspace_iff`,
  `MvPolynomial.mem_vanishingSubspace_iff_rep`,
  `MvPolynomial.finrank_homogeneousSubmodule_le_add_vanishingSubspace`,
  `MvPolynomial.irreducible_rep_of_mem_vanishingSubspace_of_not_mem_projectiveZeroSet`
* `MvPolynomial.irreducible_conic_fin_three`, `MvPolynomial.irreducible_conic_fin_three_rat`,
  `MvPolynomial.irreducible_conic_fin_three_complex`, `MvPolynomial.irreducible_sum_sq_fin_two_rat`,
  `MvPolynomial.not_irreducible_sum_sq_fin_two_complex`,
  `MvPolynomial.hyperplaneMultipleSubmodule_finrank_and_reducible_rat`,
  `MvPolynomial.exists_irreducible_mem_hyperplaneMultipleSubmodule_zero_rat`,
  `Submodule.exists_notMem_biUnion_fails_zmod_two`

## References

* Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein, *Linear system of hypersurfaces passing
  through a Galois orbit*, arXiv:2310.10361 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Submodule

section GrassmannAndAvoidance

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Grassmann submodule intersection inside an ambient finite-dimensional submodule**: if
`U, W ≤ P` with `[Module.Finite K P]` and `finrank K P < finrank K U + finrank K W`, then `U ∩ W`
contains a nonzero vector. -/
theorem exists_mem_inter_ne_zero_of_le_of_add_finrank_gt {P U W : Submodule K V}
    [Module.Finite K P] (hU : U ≤ P) (hW : W ≤ P)
    (h : Module.finrank K P < Module.finrank K U + Module.finrank K W) :
    ∃ v : V, v ∈ U ∧ v ∈ W ∧ v ≠ 0 := by
  have hfinU : Module.Finite K U := Submodule.finiteDimensional_of_le hU
  have hfinW : Module.Finite K W := Submodule.finiteDimensional_of_le hW
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup : Module.finrank K (U ⊔ W : Submodule K V) ≤ Module.finrank K P :=
    Submodule.finrank_mono (sup_le hU hW)
  have hpos : 0 < Module.finrank K (U ⊓ W : Submodule K V) := by omega
  have hne : (U ⊓ W : Submodule K V) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv.1, hv.2, hv0⟩

/-- **Grassmann submodule intersection**: in a finite-dimensional module `V` over a division ring
`K`, if `finrank K V < finrank K U + finrank K W`, then `U` and `W` share a nonzero vector. -/
theorem exists_mem_inter_ne_zero_of_add_finrank_gt [Module.Finite K V] {U W : Submodule K V}
    (h : Module.finrank K V < Module.finrank K U + Module.finrank K W) :
    ∃ v : V, v ∈ U ∧ v ∈ W ∧ v ≠ 0 := by
  have htop : Module.finrank K (⊤ : Submodule K V) < Module.finrank K U + Module.finrank K W := by
    simpa only [finrank_top] using h
  exact exists_mem_inter_ne_zero_of_le_of_add_finrank_gt le_top le_top htop

end GrassmannAndAvoidance

section SubmoduleAvoidance

/-- **Finite-union avoidance for submodules over a sufficiently large field**: if `s.card < |K|`
(in `ℕ∞`) and `W` is not contained in `S i` for any `i ∈ s`, then some `v ∈ W` avoids every
`S i` (`i ∈ s`). -/
theorem exists_mem_notMem_biUnion_of_card_lt {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] {W : Submodule K V} (s : Finset ι) {S : ι → Submodule K V}
    (hS : ∀ i ∈ s, ¬ W ≤ S i) (hcard : (s.card : ℕ∞) < ENat.card K) :
    ∃ v ∈ W, ∀ i ∈ s, v ∉ S i := by
  classical
  have hne : ∀ i : s, (S i.val).comap W.subtype ≠ ⊤ := fun i htop ↦
    hS i.val i.property fun v hv ↦ by
      have hmem : (⟨v, hv⟩ : W) ∈ (⊤ : Submodule K W) := trivial
      rw [← htop] at hmem
      exact hmem
  have hcard' : (Finset.univ : Finset s).card < ENat.card K := by simpa using hcard
  have hsub := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
    (Finset.univ : Finset s) (fun i : s ↦ (S i.val).comap W.subtype) hne hcard'
  rw [Set.ssubset_univ_iff, ne_eq] at hsub
  simp only [Finset.mem_univ, Set.iUnion_true, Set.iUnion_eq_univ_iff, not_forall,
    not_exists] at hsub
  obtain ⟨⟨v, hvW⟩, hv⟩ := hsub
  exact ⟨v, hvW, fun i hi ↦ hv ⟨i, hi⟩⟩

/-- **Finite-union avoidance for submodules over an infinite field (`Finset` form)**: over an
infinite field `K`, if `¬ W ≤ S i` for every `i ∈ s`, then some `v ∈ W` avoids every `S i`
(`i ∈ s`). -/
theorem exists_mem_notMem_biUnion {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] {W : Submodule K V} (s : Finset ι) {S : ι → Submodule K V}
    (hS : ∀ i ∈ s, ¬ W ≤ S i) :
    ∃ v ∈ W, ∀ i ∈ s, v ∉ S i :=
  exists_mem_notMem_biUnion_of_card_lt s hS (by simp)

/-- **Finite-union avoidance for submodules over an infinite field (`Finite` index form)**: over an
infinite field `K`, if `ι` is finite and `¬ W ≤ S i` for all `i : ι`, then some `v ∈ W` avoids
every `S i`. -/
theorem exists_mem_notMem_iUnion {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] [Finite ι] {W : Submodule K V} {S : ι → Submodule K V}
    (hS : ∀ i, ¬ W ≤ S i) :
    ∃ v ∈ W, ∀ i, v ∉ S i := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨v, hvW, hv⟩ := exists_mem_notMem_biUnion Finset.univ fun i _ ↦ hS i
  exact ⟨v, hvW, fun i ↦ hv i (Finset.mem_univ i)⟩

end SubmoduleAvoidance

end Submodule

namespace Projectivization.Subspace

/-- **Projective Grassmann intersection**: in a finite-dimensional space `V` over a division ring
`K`, two projective subspaces `L, M` satisfying
`Module.finrank K V < Module.finrank K L.submodule + Module.finrank K M.submodule` intersect
nontrivially. -/
theorem nonempty_inter_of_add_finrank_gt {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {L M : Subspace K V}
    (h : Module.finrank K V < Module.finrank K L.submodule + Module.finrank K M.submodule) :
    ((L : Set (ℙ K V)) ∩ M).Nonempty := by
  obtain ⟨v, hvL, hvM, hv0⟩ := Submodule.exists_mem_inter_ne_zero_of_add_finrank_gt h
  exact ⟨Projectivization.mk K v hv0,
    (Subspace.mem_submodule_iff L hv0).mp hvL,
    (Subspace.mem_submodule_iff M hv0).mp hvM⟩

end Projectivization.Subspace

namespace MvPolynomial

/-! ### 1. Dimension of spaces of homogeneous polynomials -/

section Finrank

/-- Over a commutative ring `R` with the strong rank condition, the `R`-module of degree-`d`
homogeneous polynomials in `n + 1` variables has `finrank` equal to `(n + d).choose n`. -/
theorem finrank_homogeneousSubmodule_fin_succ (R : Type*) [CommRing R] [StrongRankCondition R]
    (n d : ℕ) :
    Module.finrank R (homogeneousSubmodule (Fin (n + 1)) R d) = (n + d).choose n := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show n + 1 + d - 1 = n + d by omega]
  exact Nat.choose_symm_of_eq_add (Nat.add_comm n d)

end Finrank

/-! ### 2. Homogeneity and irreducibility -/

section Irreducibility

/-- A nonzero homogeneous polynomial `f` of degree `d ≥ 1` over a field `K` is irreducible if and
only if it admits no factorization `f = g * h` into homogeneous polynomials `g, h` of positive
degrees `d₁, d₂ ≥ 1` with `d₁ + d₂ = d`. -/
theorem IsHomogeneous.irreducible_iff_not_exists_mul {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hd : 1 ≤ d) :
    Irreducible f ↔
      ¬ ∃ d₁ d₂, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ + d₂ = d ∧
        ∃ g h, g.IsHomogeneous d₁ ∧ h.IsHomogeneous d₂ ∧ f = g * h := by
  constructor
  · rintro hfirr ⟨d₁, d₂, hd₁, hd₂, -, g, h, hg, hh, rfl⟩
    have hg0 : g ≠ 0 := left_ne_zero_of_mul hf0
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hf0
    have hgu : ¬ IsUnit g := by
      rw [isUnit_iff_totalDegree_eq_zero hg0, hg.totalDegree hg0]
      omega
    have hhu : ¬ IsUnit h := by
      rw [isUnit_iff_totalDegree_eq_zero hh0, hh.totalDegree hh0]
      omega
    exact (hfirr.isUnit_or_isUnit rfl).elim hgu hhu
  · intro hnot
    refine ⟨?_, fun {g h} hmul ↦ ?_⟩
    · rw [isUnit_iff_totalDegree_eq_zero hf0, hf.totalDegree hf0]
      omega
    · have hg0 : g ≠ 0 := fun hg' ↦ hf0 (by simp [hmul, hg'])
      have hh0 : h ≠ 0 := fun hh' ↦ hf0 (by simp [hmul, hh'])
      have hmul_hom : (g * h).IsHomogeneous d := hmul ▸ hf
      have hg := IsHomogeneous.of_mul_left hmul_hom hh0
      have hh := IsHomogeneous.of_mul_right hmul_hom hg0
      have hdeg : g.totalDegree + h.totalDegree = d := by
        rw [← totalDegree_mul_of_isDomain hg0 hh0, ← hmul, hf.totalDegree hf0]
      by_cases hgdeg : g.totalDegree = 0
      · exact Or.inl ((isUnit_iff_totalDegree_eq_zero hg0).mpr hgdeg)
      · by_cases hhdeg : h.totalDegree = 0
        · exact Or.inr ((isUnit_iff_totalDegree_eq_zero hh0).mpr hhdeg)
        · exact (hnot ⟨g.totalDegree, h.totalDegree, Nat.pos_of_ne_zero hgdeg,
            Nat.pos_of_ne_zero hhdeg, hdeg, g, h, hg, hh, hmul⟩).elim

/-- Every nonzero homogeneous polynomial of degree `1` over a field `K` is irreducible. -/
theorem irreducible_of_isHomogeneous_one {σ K : Type*} [Field K] {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous 1) (hf0 : f ≠ 0) : Irreducible f := by
  rw [hf.irreducible_iff_not_exists_mul hf0 le_rfl]
  rintro ⟨d₁, d₂, hd₁, hd₂, hsum, -⟩
  omega

/-- Over an algebraically closed field `K`, every homogeneous polynomial in two variables of degree
`d ≥ 2` is not irreducible. -/
theorem not_irreducible_of_isAlgClosed_fin_two {K : Type*} [Field K] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 2 ≤ d) :
    ¬ Irreducible f := by
  by_cases hf0 : f = 0
  · subst hf0
    exact not_irreducible_zero
  rw [hf.irreducible_iff_not_exists_mul hf0 (by omega), not_not]
  let p : Polynomial K := MvPolynomial.aeval ![Polynomial.X, 1] f
  have hp_deg : p.natDegree ≤ d := hf.natDegree_aeval_le fun i ↦ by fin_cases i <;> simp
  have hp_hom : p.homogenize d = f := Polynomial.homogenize_eq_of_isHomogeneous hf rfl
  by_cases hp0 : p.natDegree = 0
  · refine ⟨1, d - 1, le_rfl, by omega, by omega, X 1,
      X 1 ^ (d - 1) * p.homogenize 0, isHomogeneous_X K 1, ?_, ?_⟩
    · simpa using (isHomogeneous_X_pow (R := K) (1 : Fin 2) (d - 1)).mul
        (Polynomial.isHomogeneous_homogenize (n := 0) p)
    · have hhom := Polynomial.homogenize_mul (1 : Polynomial K) p
        (m := d) (n := 0) (by simp) (le_of_eq hp0)
      rw [one_mul, add_zero, Polynomial.homogenize_one, hp_hom] at hhom
      rw [hhom, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · have hp_deg_ne : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (fun hpz ↦ hp0 (by simp [hpz]))]
      exact Nat.cast_ne_zero.mpr hp0
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p hp_deg_ne
    let q : Polynomial K := p /ₘ (Polynomial.X - Polynomial.C a)
    have hmul_p : (Polynomial.X - Polynomial.C a) * q = p :=
      Polynomial.mul_divByMonic_eq_iff_isRoot.mpr ha
    have hq_ne : q ≠ 0 := fun hq0 ↦ hf0 (by
      rw [← hp_hom, ← hmul_p, hq0, mul_zero, Polynomial.homogenize_zero])
    have hp_nat : p.natDegree = 1 + q.natDegree := by
      rw [← hmul_p, (Polynomial.monic_X_sub_C a).natDegree_mul' hq_ne,
        Polynomial.natDegree_X_sub_C]
    have hq_deg : q.natDegree ≤ d - 1 := by omega
    refine ⟨1, d - 1, le_rfl, by omega, by omega,
      (Polynomial.X - Polynomial.C a).homogenize 1, q.homogenize (d - 1),
      Polynomial.isHomogeneous_homogenize _, Polynomial.isHomogeneous_homogenize _, ?_⟩
    have hhom := Polynomial.homogenize_mul (Polynomial.X - Polynomial.C a) q
      (Polynomial.natDegree_X_sub_C_le a) hq_deg
    rw [hmul_p, show 1 + (d - 1) = d by omega, hp_hom] at hhom
    exact hhom

end Irreducibility

/-! ### 3. Fixed-hyperplane reducible linear systems -/

section HyperplaneMultiple

/-- The `K`-linear system of degree-`(d + 1)` homogeneous polynomials in `n + 1` variables divisible
by the coordinate hyperplane `X 0`, consisting of `X 0 * g` for
`g ∈ homogeneousSubmodule (Fin (n + 1)) K d`. -/
@[expose] def hyperplaneMultipleSubmodule (K : Type*) [Field K] (n d : ℕ) :
    Submodule K (homogeneousSubmodule (Fin (n + 1)) K (d + 1)) where
  carrier := {f | ∃ g ∈ homogeneousSubmodule (Fin (n + 1)) K d,
    (f : MvPolynomial (Fin (n + 1)) K) = X 0 * g}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    exact ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, by simp [h₁, h₂, mul_add]⟩
  smul_mem' := by
    rintro c f ⟨g, hg, hf⟩
    refine ⟨c • g, Submodule.smul_mem _ c hg, ?_⟩
    simp only [SetLike.val_smul, hf, smul_eq_C_mul]
    ring

/-- Definitional carrier formula for `MvPolynomial.hyperplaneMultipleSubmodule`. -/
theorem hyperplaneMultipleSubmodule_def (K : Type*) [Field K] (n d : ℕ) :
    (hyperplaneMultipleSubmodule K n d :
        Set (homogeneousSubmodule (Fin (n + 1)) K (d + 1))) =
      {f : homogeneousSubmodule (Fin (n + 1)) K (d + 1) |
        ∃ g ∈ homogeneousSubmodule (Fin (n + 1)) K d,
          (f : MvPolynomial (Fin (n + 1)) K) = X 0 * g} := rfl

/-- Membership characterization for `MvPolynomial.hyperplaneMultipleSubmodule`. -/
@[simp, grind =]
theorem mem_hyperplaneMultipleSubmodule_iff {K : Type*} [Field K] {n d : ℕ}
    {f : homogeneousSubmodule (Fin (n + 1)) K (d + 1)} :
    f ∈ hyperplaneMultipleSubmodule K n d ↔
      ∃ g ∈ homogeneousSubmodule (Fin (n + 1)) K d,
        (f : MvPolynomial (Fin (n + 1)) K) = X 0 * g := Iff.rfl

/-- A degree-`(d + 1)` homogeneous polynomial lies in `hyperplaneMultipleSubmodule K n d` if and
only if `X 0` divides it. -/
theorem mem_hyperplaneMultipleSubmodule_iff_X_dvd {K : Type*} [Field K] {n d : ℕ}
    {f : homogeneousSubmodule (Fin (n + 1)) K (d + 1)} :
    f ∈ hyperplaneMultipleSubmodule K n d ↔ X 0 ∣ (f : MvPolynomial (Fin (n + 1)) K) := by
  constructor
  · rintro ⟨g, -, hfg⟩
    exact ⟨g, hfg⟩
  · rintro ⟨g, hfg⟩
    by_cases hf0 : (f : MvPolynomial (Fin (n + 1)) K) = 0
    · exact ⟨0, Submodule.zero_mem _, by simp [hf0]⟩
    · have hg0 : g ≠ 0 := fun hg' ↦ hf0 (by simp [hfg, hg'])
      have hmul_hom : (X 0 * g).IsHomogeneous (d + 1) := hfg ▸ f.property
      have hg_hom := IsHomogeneous.of_mul_right hmul_hom (X_ne_zero 0)
      have hg_deg : g.totalDegree = d := by
        have hdeg := totalDegree_mul_of_isDomain (X_ne_zero (R := K) (0 : Fin (n + 1))) hg0
        rw [← hfg, f.property.totalDegree hf0, totalDegree_X] at hdeg
        omega
      exact ⟨g, (mem_homogeneousSubmodule d g).mpr (hg_deg ▸ hg_hom), hfg⟩

/-- The `K`-dimension of `hyperplaneMultipleSubmodule K n d` equals `(n + d).choose n`. -/
theorem finrank_hyperplaneMultipleSubmodule (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (hyperplaneMultipleSubmodule K n d) = (n + d).choose n := by
  let mulX0 : homogeneousSubmodule (Fin (n + 1)) K d →ₗ[K]
      homogeneousSubmodule (Fin (n + 1)) K (d + 1) :=
    { toFun := fun g ↦ ⟨X 0 * g.val, by simpa [add_comm] using (isHomogeneous_X K 0).mul g.property⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun c g ↦ Subtype.ext (by simp [smul_eq_C_mul]; ring) }
  have hinj : Function.Injective mulX0 := by
    intro g₁ g₂ h
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    exact mul_left_cancel₀ (X_ne_zero 0) hval
  have hrange : LinearMap.range mulX0 = hyperplaneMultipleSubmodule K n d := by
    ext f
    simp only [LinearMap.mem_range, mem_hyperplaneMultipleSubmodule_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.val, g.property, rfl⟩
    · rintro ⟨g, hg, hfg⟩
      exact ⟨⟨g, hg⟩, Subtype.ext hfg.symm⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_homogeneousSubmodule_fin_succ]

/-- When `1 ≤ d`, every member of `hyperplaneMultipleSubmodule K n d` is not irreducible. -/
theorem not_irreducible_of_mem_hyperplaneMultipleSubmodule {K : Type*} [Field K] {n d : ℕ}
    (hd : 1 ≤ d) {f : homogeneousSubmodule (Fin (n + 1)) K (d + 1)}
    (hf : f ∈ hyperplaneMultipleSubmodule K n d) :
    ¬ Irreducible (f : MvPolynomial (Fin (n + 1)) K) := by
  by_cases hf0 : (f : MvPolynomial (Fin (n + 1)) K) = 0
  · rw [hf0]
    exact not_irreducible_zero
  obtain ⟨g, hg, hfg⟩ := mem_hyperplaneMultipleSubmodule_iff.mp hf
  rw [f.property.irreducible_iff_not_exists_mul hf0 (by omega), not_not]
  exact ⟨1, d, le_rfl, hd, add_comm 1 d, X 0, g, isHomogeneous_X K 0, hg, hfg⟩

/-- The projective linear system of degree-`(d + 1)` hypersurfaces in `ℙⁿ(K)` containing the
coordinate hyperplane `X 0 = 0`, obtained by projectivizing `hyperplaneMultipleSubmodule K n d`. -/
@[expose] noncomputable def hyperplaneMultipleSubspace (K : Type*) [Field K] (n d : ℕ) :
    Projectivization.Subspace K (homogeneousSubmodule (Fin (n + 1)) K (d + 1)) :=
  (hyperplaneMultipleSubmodule K n d).projectivization

/-- Definitional unfolding of `MvPolynomial.hyperplaneMultipleSubspace`. -/
theorem hyperplaneMultipleSubspace_def (K : Type*) [Field K] (n d : ℕ) :
    hyperplaneMultipleSubspace K n d = (hyperplaneMultipleSubmodule K n d).projectivization :=
  by rfl

/-- The underlying `K`-submodule of `hyperplaneMultipleSubspace K n d` is
`hyperplaneMultipleSubmodule K n d`. -/
@[simp, grind =]
theorem submodule_hyperplaneMultipleSubspace (K : Type*) [Field K] (n d : ℕ) :
    (hyperplaneMultipleSubspace K n d).submodule = hyperplaneMultipleSubmodule K n d :=
  Projectivization.Subspace.submodule.apply_symm_apply _

/-- Homogeneous-representative membership criterion for
`MvPolynomial.hyperplaneMultipleSubspace`. -/
@[simp, grind =]
theorem mk_mem_hyperplaneMultipleSubspace_iff {K : Type*} [Field K] {n d : ℕ}
    {f : homogeneousSubmodule (Fin (n + 1)) K (d + 1)} (hf : f ≠ 0) :
    Projectivization.mk K f hf ∈ hyperplaneMultipleSubspace K n d ↔
      f ∈ hyperplaneMultipleSubmodule K n d :=
  Submodule.mk_mem_projectivization_iff _ hf

/-- A projective point lies in `hyperplaneMultipleSubspace K n d` if and only if its canonical
representative lies in `hyperplaneMultipleSubmodule K n d`. -/
theorem mem_hyperplaneMultipleSubspace_iff_rep {K : Type*} [Field K] {n d : ℕ}
    {p : ℙ K (homogeneousSubmodule (Fin (n + 1)) K (d + 1))} :
    p ∈ hyperplaneMultipleSubspace K n d ↔ p.rep ∈ hyperplaneMultipleSubmodule K n d := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_hyperplaneMultipleSubspace_iff p.rep_ne_zero

/-- The underlying `K`-submodule of `hyperplaneMultipleSubspace K n d` has dimension
`(n + d).choose n`. -/
theorem finrank_submodule_hyperplaneMultipleSubspace (K : Type*) [Field K] (n d : ℕ) :
    Module.finrank K (hyperplaneMultipleSubspace K n d).submodule = (n + d).choose n := by
  rw [submodule_hyperplaneMultipleSubspace, finrank_hyperplaneMultipleSubmodule]

/-- When `1 ≤ d`, the representative polynomial of every point in `hyperplaneMultipleSubspace K n d`
is reducible. -/
theorem not_irreducible_rep_of_mem_hyperplaneMultipleSubspace {K : Type*} [Field K] {n d : ℕ}
    (hd : 1 ≤ d) {p : ℙ K (homogeneousSubmodule (Fin (n + 1)) K (d + 1))}
    (hp : p ∈ hyperplaneMultipleSubspace K n d) :
    ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) K) :=
  not_irreducible_of_mem_hyperplaneMultipleSubmodule hd
    (mem_hyperplaneMultipleSubspace_iff_rep.mp hp)

end HyperplaneMultiple

/-! ### 4. Common-factor bounds and coprime members -/

section CommonDivisor

/-- If a submodule `W` of degree-`0` homogeneous polynomials shares a non-unit nonzero divisor,
then `W = ⊥`. -/
theorem eq_bot_of_common_dvd_zero {K : Type*} [Field K] {n : ℕ}
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K 0)}
    (h : ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K)) :
    W = ⊥ := by
  obtain ⟨g, hgu, -, hdiv⟩ := h
  rw [Submodule.eq_bot_iff]
  intro f hfW
  by_contra hf0
  have hf_ne : (f : MvPolynomial (Fin (n + 1)) K) ≠ 0 := Subtype.coe_injective.ne hf0
  have hf_unit : IsUnit (f : MvPolynomial (Fin (n + 1)) K) :=
    (isUnit_iff_totalDegree_eq_zero hf_ne).mpr (f.property.totalDegree hf_ne)
  exact hgu (isUnit_of_dvd_unit (hdiv f hfW) hf_unit)

/-- **Fixed-component dimension bound**: if every element of `W` is divisible by a fixed non-unit
nonzero polynomial `g`, then `Module.finrank K W ≤ (n + d - 1).choose n`. -/
theorem finrank_le_choose_of_common_dvd {K : Type*} [Field K] {n d : ℕ}
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (h : ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K)) :
    Module.finrank K W ≤ (n + d - 1).choose n := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [eq_bot_of_common_dvd_zero h, finrank_bot]
    exact Nat.zero_le _
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  by_cases hbot : W = ⊥
  · rw [hbot, finrank_bot]
    exact Nat.zero_le _
  obtain ⟨f₀, hf₀W, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hf₀_ne : (f₀ : MvPolynomial (Fin (n + 1)) K) ≠ 0 := Subtype.coe_injective.ne hf₀0
  obtain ⟨g, hgu, hg0, hdiv⟩ := h
  obtain ⟨q₀, hq₀⟩ := hdiv f₀ hf₀W
  have hq₀_ne : q₀ ≠ 0 := fun hq ↦ hf₀_ne (by simp [hq₀, hq])
  have hg_hom : g.IsHomogeneous g.totalDegree :=
    IsHomogeneous.of_mul_left (hq₀ ▸ f₀.property) hq₀_ne
  have hg_pos : 1 ≤ g.totalDegree := by
    have h0 : g.totalDegree ≠ 0 := fun hdeg ↦ hgu ((isUnit_iff_totalDegree_eq_zero hg0).mpr hdeg)
    exact Nat.pos_of_ne_zero h0
  have hg_le : g.totalDegree ≤ d := by
    have hdeg := totalDegree_mul_of_isDomain hg0 hq₀_ne
    rw [← hq₀, f₀.property.totalDegree hf₀_ne] at hdeg
    omega
  set k := g.totalDegree
  let mulG : homogeneousSubmodule (Fin (n + 1)) K (d - k) →ₗ[K]
      homogeneousSubmodule (Fin (n + 1)) K d :=
    { toFun := fun q ↦ ⟨g * q.val, by
        simpa [Nat.add_sub_cancel' hg_le] using hg_hom.mul q.property⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun c q ↦ Subtype.ext (by simp [smul_eq_C_mul]; ring) }
  have hle_range : W ≤ LinearMap.range mulG := by
    intro f hfW
    rw [LinearMap.mem_range]
    by_cases hf0 : (f : MvPolynomial (Fin (n + 1)) K) = 0
    · exact ⟨0, Subtype.ext (by simp [mulG, hf0])⟩
    · obtain ⟨q, hq⟩ := hdiv f hfW
      have hq_ne : q ≠ 0 := fun hq' ↦ hf0 (by simp [hq, hq'])
      have hq_hom := IsHomogeneous.of_mul_right (hq ▸ f.property) hg0
      have hq_deg : q.totalDegree = d - k := by
        have hdeg := totalDegree_mul_of_isDomain hg0 hq_ne
        rw [← hq, f.property.totalDegree hf0] at hdeg
        omega
      exact ⟨⟨q, (mem_homogeneousSubmodule (d - k) q).mpr (hq_deg ▸ hq_hom)⟩,
        Subtype.ext hq.symm⟩
  calc
    Module.finrank K W ≤ Module.finrank K (LinearMap.range mulG) :=
      Submodule.finrank_mono hle_range
    _ ≤ Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K (d - k)) :=
      LinearMap.finrank_range_le mulG
    _ = (n + (d - k)).choose n := finrank_homogeneousSubmodule_fin_succ K n (d - k)
    _ ≤ (n + d - 1).choose n := by
      have hsub : n + (d - k) ≤ n + d - 1 := by omega
      exact Nat.choose_le_choose n hsub

/-- **Coprime member selection over an infinite field**: if `W` is a linear system over an infinite
field `K` having no non-unit nonzero common divisor across all elements of `W`, and `f₀ ∈ W` is
nonzero, then there exists a nonzero `g ∈ W` relatively prime to `f₀`. -/
theorem exists_relPrime_mem_of_not_common_dvd {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hno : ¬ ∃ g : MvPolynomial (Fin (n + 1)) K,
      ¬ IsUnit g ∧ g ≠ 0 ∧ ∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K))
    {f₀ : homogeneousSubmodule (Fin (n + 1)) K d} (hf₀W : f₀ ∈ W) (hf₀ : f₀ ≠ 0) :
    ∃ g ∈ W, g ≠ 0 ∧ IsRelPrime (f₀ : MvPolynomial (Fin (n + 1)) K)
      (g : MvPolynomial (Fin (n + 1)) K) := by
  classical
  have hf₀_ne : (f₀ : MvPolynomial (Fin (n + 1)) K) ≠ 0 := Subtype.coe_injective.ne hf₀
  by_cases hunit : IsUnit (f₀ : MvPolynomial (Fin (n + 1)) K)
  · exact ⟨f₀, hf₀W, hf₀, fun _ hdvd _ ↦ isUnit_of_dvd_unit hdvd hunit⟩
  let fac := (UniqueFactorizationMonoid.factors (f₀ : MvPolynomial (Fin (n + 1)) K)).toFinset
  have hfac_ne : fac.Nonempty := by
    obtain ⟨p, hp⟩ := UniqueFactorizationMonoid.exists_mem_factors hf₀_ne hunit
    exact ⟨p, Multiset.mem_toFinset.mpr hp⟩
  let dvdSub (p : MvPolynomial (Fin (n + 1)) K) :
      Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) :=
    { carrier := {f | p ∣ (f : MvPolynomial (Fin (n + 1)) K)}
      zero_mem' := dvd_zero p
      add_mem' := fun hf₁ hf₂ ↦ dvd_add hf₁ hf₂
      smul_mem' := fun c f hf ↦ by
        change p ∣ ((c • f : homogeneousSubmodule (Fin (n + 1)) K d) :
          MvPolynomial (Fin (n + 1)) K)
        rw [SetLike.val_smul, smul_eq_C_mul]
        exact dvd_mul_of_dvd_right hf (C c) }
  have hnot_le : ∀ p ∈ fac, ¬ W ≤ dvdSub p := by
    intro p hp hle
    have hirr : Irreducible p :=
      UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp)
    exact hno ⟨p, hirr.not_isUnit, hirr.ne_zero, fun f hfW ↦ hle hfW⟩
  obtain ⟨g, hgW, hgavoid⟩ := Submodule.exists_mem_notMem_biUnion fac hnot_le
  have hg_ne : g ≠ 0 := by
    intro hg0
    obtain ⟨p, hp⟩ := hfac_ne
    apply hgavoid p hp
    simp [dvdSub, hg0]
  refine ⟨g, hgW, hg_ne, ?_⟩
  rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hf₀_ne]
  intro q hqf₀ hqg hqprime
  obtain ⟨p, hp_fac, hqp⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd
    hf₀_ne hqprime.irreducible hqf₀
  apply hgavoid p (Multiset.mem_toFinset.mpr hp_fac)
  exact hqp.dvd_iff_dvd_left.mp hqg

/-- Equivalent formulation of `exists_relPrime_mem_of_not_common_dvd` where the common-divisor
hypothesis states that every common divisor of `W` is a unit. -/
theorem exists_relPrime_mem_of_forall_dvd_isUnit {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hno : ∀ g : MvPolynomial (Fin (n + 1)) K,
      (∀ f ∈ W, g ∣ (f : MvPolynomial (Fin (n + 1)) K)) → IsUnit g)
    {f₀ : homogeneousSubmodule (Fin (n + 1)) K d} (hf₀W : f₀ ∈ W) (hf₀ : f₀ ≠ 0) :
    ∃ g ∈ W, g ≠ 0 ∧ IsRelPrime (f₀ : MvPolynomial (Fin (n + 1)) K)
      (g : MvPolynomial (Fin (n + 1)) K) :=
  exists_relPrime_mem_of_not_common_dvd (fun ⟨g, hgu, _, hdiv⟩ ↦ hgu (hno g hdiv)) hf₀W hf₀

end CommonDivisor

/-! ### 5. Vanishing linear systems at points over field extensions -/

section VanishingSubmodule

/-- The `K`-linear system of degree-`d` homogeneous forms over `K` in `n + 1` variables vanishing
at a projective point `P ∈ ℙⁿ(E)` over a field extension `E / K`. -/
@[expose] def vanishingSubmodule (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (d : ℕ) (P : Projectivization E (Fin (n + 1) → E)) :
    Submodule K (homogeneousSubmodule (Fin (n + 1)) K d) where
  carrier := {f | P ∈ (f : MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E}
  zero_mem' := by simp
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂
    change P ∈ ((f₁ + f₂ : homogeneousSubmodule (Fin (n + 1)) K d) :
      MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E
    rw [(f₁ + f₂).property.mem_projectiveZeroSet_iff_aeval_rep]
    have h₁ : aeval P.rep (f₁ : MvPolynomial (Fin (n + 1)) K) = 0 :=
      (f₁.property.mem_projectiveZeroSet_iff_aeval_rep P).mp hf₁
    have h₂ : aeval P.rep (f₂ : MvPolynomial (Fin (n + 1)) K) = 0 :=
      (f₂.property.mem_projectiveZeroSet_iff_aeval_rep P).mp hf₂
    simp [h₁, h₂]
  smul_mem' := by
    intro c f hf
    change P ∈ ((c • f : homogeneousSubmodule (Fin (n + 1)) K d) :
      MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E
    rw [(c • f).property.mem_projectiveZeroSet_iff_aeval_rep]
    have hf' : aeval P.rep (f : MvPolynomial (Fin (n + 1)) K) = 0 :=
      (f.property.mem_projectiveZeroSet_iff_aeval_rep P).mp hf
    simp [smul_eq_C_mul, hf']

/-- Definitional carrier formula for `MvPolynomial.vanishingSubmodule`. -/
theorem vanishingSubmodule_def (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (d : ℕ) (P : Projectivization E (Fin (n + 1) → E)) :
    (vanishingSubmodule K d P : Set (homogeneousSubmodule (Fin (n + 1)) K d)) =
      {f : homogeneousSubmodule (Fin (n + 1)) K d |
        P ∈ (f : MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E} := rfl

/-- Membership characterization for `MvPolynomial.vanishingSubmodule`. -/
@[simp, grind =]
theorem mem_vanishingSubmodule_iff {K E : Type*} [Field K] [Field E] [Algebra K E] {n d : ℕ}
    {P : Projectivization E (Fin (n + 1) → E)}
    {f : homogeneousSubmodule (Fin (n + 1)) K d} :
    f ∈ vanishingSubmodule K d P ↔
      P ∈ (f : MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E := Iff.rfl

/-- Vanishing at a projective point `P ∈ ℙⁿ(E)` imposes at most `[E : K]` linear conditions on
degree-`d` forms over `K`. -/
theorem finrank_homogeneousSubmodule_le_add_vanishingSubmodule {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Module.Finite K E] {n : ℕ} (d : ℕ)
    (P : Projectivization E (Fin (n + 1) → E)) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) ≤
      Module.finrank K (vanishingSubmodule K d P) + Module.finrank K E := by
  let evalP : homogeneousSubmodule (Fin (n + 1)) K d →ₗ[K] E :=
    { toFun := fun f ↦ aeval P.rep (f : MvPolynomial (Fin (n + 1)) K)
      map_add' := fun f₁ f₂ ↦ by simp
      map_smul' := fun c f ↦ by simp [Algebra.smul_def] }
  have hker : LinearMap.ker evalP = vanishingSubmodule K d P := by
    ext f
    rw [LinearMap.mem_ker, mem_vanishingSubmodule_iff,
        f.property.mem_projectiveZeroSet_iff_aeval_rep]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker evalP
  have hrange : Module.finrank K (LinearMap.range evalP) ≤ Module.finrank K E :=
    Submodule.finrank_le (LinearMap.range evalP)
  rw [hker] at hrn
  omega

/-- If `P ∈ ℙⁿ(E)` does not lie on any nonzero `K`-hypersurface of degree `m`, then it does not
lie on any nonzero `K`-hypersurface of degree `k ≤ m`. -/
theorem not_mem_projectiveZeroSet_of_le_of_not_mem_projectiveZeroSet {K E : Type*} [Field K]
    [Field E] [Algebra K E] {n m : ℕ} {P : Projectivization E (Fin (n + 1) → E)}
    (havoid : ∀ h : MvPolynomial (Fin (n + 1)) K,
      h.IsHomogeneous m → h ≠ 0 → P ∉ h.projectiveZeroSet E)
    {k : ℕ} (hkm : k ≤ m) {g : MvPolynomial (Fin (n + 1)) K}
    (hg : g.IsHomogeneous k) (hg0 : g ≠ 0) :
    P ∉ g.projectiveZeroSet E := by
  intro hgP
  obtain ⟨i, _⟩ := Function.ne_iff.mp P.rep_ne_zero
  let h := g * X i ^ (m - k)
  have hh_hom : h.IsHomogeneous m := by
    simpa [h, Nat.add_sub_cancel' hkm] using hg.mul (isHomogeneous_X_pow i (m - k))
  have hh0 : h ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ (X_ne_zero i))
  apply havoid h hh_hom hh0
  rw [hh_hom.mem_projectiveZeroSet_iff_aeval_rep]
  have hg_rep : aeval P.rep g = 0 := (hg.mem_projectiveZeroSet_iff_aeval_rep P).mp hgP
  simp [h, hg_rep]

/-- If `1 ≤ d` and `P ∈ ℙⁿ(E)` lies on no nonzero `K`-hypersurface of degree `d - 1`, then every
nonzero form `f ∈ vanishingSubmodule K d P` is irreducible over `K`. -/
theorem irreducible_of_mem_vanishingSubmodule_of_not_mem_projectiveZeroSet {K E : Type*} [Field K]
    [Field E] [Algebra K E] {n d : ℕ} (hd : 1 ≤ d) {P : Projectivization E (Fin (n + 1) → E)}
    (havoid : ∀ h : MvPolynomial (Fin (n + 1)) K,
      h.IsHomogeneous (d - 1) → h ≠ 0 → P ∉ h.projectiveZeroSet E)
    {f : homogeneousSubmodule (Fin (n + 1)) K d}
    (hfP : f ∈ vanishingSubmodule K d P) (hf0 : f ≠ 0) :
    Irreducible (f : MvPolynomial (Fin (n + 1)) K) := by
  have hf_ne : (f : MvPolynomial (Fin (n + 1)) K) ≠ 0 := Subtype.coe_injective.ne hf0
  rw [f.property.irreducible_iff_not_exists_mul hf_ne hd]
  rintro ⟨d₁, d₂, hd₁, hd₂, hsum, g, h, hg, hh, hmul⟩
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hmul ▸ hf_ne)
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (hmul ▸ hf_ne)
  have hP_mul : P ∈ (g * h).projectiveZeroSet E := hmul ▸ (mem_vanishingSubmodule_iff.mp hfP)
  rw [hg.projectiveZeroSet_mul E hh] at hP_mul
  rcases hP_mul with hgP | hhP
  · exact not_mem_projectiveZeroSet_of_le_of_not_mem_projectiveZeroSet
      havoid (by omega) hg hg0 hgP
  · exact not_mem_projectiveZeroSet_of_le_of_not_mem_projectiveZeroSet
      havoid (by omega) hh hh0 hhP

/-- The projective linear system of degree-`d` hypersurfaces over `K` in `ℙⁿ(K)` passing through a
point `P ∈ ℙⁿ(E)`, obtained by projectivizing `vanishingSubmodule K d P`. -/
@[expose] noncomputable def vanishingSubspace (K : Type*) {E : Type*} [Field K] [Field E]
    [Algebra K E] {n : ℕ} (d : ℕ) (P : Projectivization E (Fin (n + 1) → E)) :
    Projectivization.Subspace K (homogeneousSubmodule (Fin (n + 1)) K d) :=
  (vanishingSubmodule K d P).projectivization

/-- Definitional unfolding of `MvPolynomial.vanishingSubspace`. -/
theorem vanishingSubspace_def (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (d : ℕ) (P : Projectivization E (Fin (n + 1) → E)) :
    vanishingSubspace K d P = (vanishingSubmodule K d P).projectivization := by rfl

/-- The underlying `K`-submodule of `vanishingSubspace K d P` is `vanishingSubmodule K d P`. -/
@[simp, grind =]
theorem submodule_vanishingSubspace (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (d : ℕ) (P : Projectivization E (Fin (n + 1) → E)) :
    (vanishingSubspace K d P).submodule = vanishingSubmodule K d P :=
  Projectivization.Subspace.submodule.apply_symm_apply _

/-- Homogeneous-representative membership criterion for `MvPolynomial.vanishingSubspace`. -/
@[simp, grind =]
theorem mk_mem_vanishingSubspace_iff {K E : Type*} [Field K] [Field E] [Algebra K E] {n d : ℕ}
    {P : Projectivization E (Fin (n + 1) → E)}
    {f : homogeneousSubmodule (Fin (n + 1)) K d} (hf : f ≠ 0) :
    Projectivization.mk K f hf ∈ vanishingSubspace K d P ↔
      P ∈ (f : MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E :=
  Submodule.mk_mem_projectivization_iff _ hf

/-- A projective hypersurface `[f]` lies in `vanishingSubspace K d P` if and only if `P` lies on
its representative `f.rep`. -/
theorem mem_vanishingSubspace_iff_rep {K E : Type*} [Field K] [Field E] [Algebra K E] {n d : ℕ}
    {P : Projectivization E (Fin (n + 1) → E)}
    {p : ℙ K (homogeneousSubmodule (Fin (n + 1)) K d)} :
    p ∈ vanishingSubspace K d P ↔
      P ∈ (p.rep : MvPolynomial (Fin (n + 1)) K).projectiveZeroSet E := by
  conv_lhs => rw [← p.mk_rep]
  exact mk_mem_vanishingSubspace_iff p.rep_ne_zero

/-- Vanishing at `P ∈ ℙⁿ(E)` imposes at most `[E : K]` linear conditions on the projective linear
system `vanishingSubspace K d P`. -/
theorem finrank_homogeneousSubmodule_le_add_vanishingSubspace {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Module.Finite K E] {n : ℕ} (d : ℕ)
    (P : Projectivization E (Fin (n + 1) → E)) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) ≤
      Module.finrank K (vanishingSubspace K d P).submodule + Module.finrank K E := by
  rw [submodule_vanishingSubspace]
  exact finrank_homogeneousSubmodule_le_add_vanishingSubmodule d P

/-- If `1 ≤ d` and `P ∈ ℙⁿ(E)` lies on no nonzero `K`-hypersurface of degree `d - 1`, then the
representative of every member of `vanishingSubspace K d P` is irreducible over `K`. -/
theorem irreducible_rep_of_mem_vanishingSubspace_of_not_mem_projectiveZeroSet {K E : Type*}
    [Field K] [Field E] [Algebra K E] {n d : ℕ} (hd : 1 ≤ d)
    {P : Projectivization E (Fin (n + 1) → E)}
    (havoid : ∀ h : MvPolynomial (Fin (n + 1)) K,
      h.IsHomogeneous (d - 1) → h ≠ 0 → P ∉ h.projectiveZeroSet E)
    {p : ℙ K (homogeneousSubmodule (Fin (n + 1)) K d)} (hp : p ∈ vanishingSubspace K d P) :
    Irreducible (p.rep : MvPolynomial (Fin (n + 1)) K) :=
  irreducible_of_mem_vanishingSubmodule_of_not_mem_projectiveZeroSet hd havoid
    (mem_vanishingSubspace_iff_rep.mp hp) p.rep_ne_zero

end VanishingSubmodule

/-! ### 6. Base cases and sharpness witnesses under standard Lean axioms -/

section Witnesses

/-- Over any field `K`, the smooth projective conic `X 0 * X 2 - X 1 ^ 2` in `ℙ²(K)` is
homogeneous of degree `2` and irreducible. -/
theorem irreducible_conic_fin_three (K : Type*) [Field K] :
    (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) K).IsHomogeneous 2 ∧
      Irreducible (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) K) := by
  refine ⟨?_, ?_⟩
  · exact ((isHomogeneous_X K 0).mul (isHomogeneous_X K 2)).sub
      (by simpa using (isHomogeneous_X K 1).pow 2)
  · have heq : (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) K) = X 2 * X 0 + -(X 1 ^ 2) := by
      ring
    rw [heq]
    refine irreducible_mul_X_add (X 2) (-(X 1 ^ 2)) 0 (X_ne_zero 2) ?_ ?_ ?_
    · simp
    · intro hmem
      have hsub := vars_pow (X (1 : Fin 3) : MvPolynomial (Fin 3) K) 2
      rw [vars_neg] at hmem
      have hx := hsub hmem
      simp at hx
    · intro p hp2 hpsq
      by_contra hnu
      have hX2p : X (2 : Fin 3) ∣ p := by
        rcases prime_X.irreducible.dvd_iff.mp hp2 with hu | ha
        · exact (hnu hu).elim
        · exact ha.dvd
      have hX2_sq : X (2 : Fin 3) ∣ (X (1 : Fin 3) : MvPolynomial (Fin 3) K) ^ 2 :=
        dvd_neg.mp (hX2p.trans hpsq)
      have hX21 : X (2 : Fin 3) ∣ (X (1 : Fin 3) : MvPolynomial (Fin 3) K) :=
        prime_X.dvd_of_dvd_pow hX2_sq
      have h21 : (2 : Fin 3) = 1 := X_dvd_X.mp hX21
      exact absurd h21 (by decide)

/-- Over `ℚ`, `X 0 * X 2 - X 1 ^ 2` is homogeneous of degree `2` and irreducible. -/
theorem irreducible_conic_fin_three_rat :
    (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℚ).IsHomogeneous 2 ∧
      Irreducible (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) :=
  irreducible_conic_fin_three ℚ

/-- Over `ℂ`, `X 0 * X 2 - X 1 ^ 2` is homogeneous of degree `2` and irreducible, showing that
`Fin 2` is sharp in `not_irreducible_of_isAlgClosed_fin_two`. -/
theorem irreducible_conic_fin_three_complex :
    (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 ∧
      Irreducible (X 0 * X 2 - X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) :=
  irreducible_conic_fin_three ℂ

/-- Over `ℚ`, the binary form `X 0 ^ 2 + X 1 ^ 2` is homogeneous of degree `2` and irreducible,
showing that `[IsAlgClosed K]` is sharp in `not_irreducible_of_isAlgClosed_fin_two`. -/
theorem irreducible_sum_sq_fin_two_rat :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 ∧
      Irreducible (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  have hhom : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous 2 :=
    (isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) 2).add (isHomogeneous_X_pow (1 : Fin 2) 2)
  refine ⟨hhom, ?_⟩
  have hne : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ eval ![1, 0] p) h0
    simp at hc
  rw [hhom.irreducible_iff_not_exists_mul hne (by omega)]
  rintro ⟨d₁, d₂, hd₁, hd₂, hsum, g, h, hg, hh, hmul⟩
  have hd₁_eq : d₁ = 1 := by omega
  subst hd₁_eq
  let a₀ := g.coeff (Finsupp.single 0 1)
  let a₁ := g.coeff (Finsupp.single 1 1)
  have hg_eq : g = C a₀ * X 0 + C a₁ * X 1 := by
    have hg1 : g = homogeneousComponent 1 g := (homogeneousComponent_eq_self hg).symm
    rw [hg1, MvPolynomial.homogeneousComponent_one_eq_sum, Fin.sum_univ_two]
    simp [a₀, a₁, smul_eq_C_mul]
  have hga : (a₀, a₁) ≠ (0, 0) := by
    rintro hpair
    have ha₀ : a₀ = 0 := congrArg Prod.fst hpair
    have ha₁ : a₁ = 0 := congrArg Prod.snd hpair
    have hg0 : g = 0 := by rw [hg_eq, ha₀, ha₁]; simp
    exact hne (by simp [hmul, hg0])
  have hev := congrArg (fun p : MvPolynomial (Fin 2) ℚ ↦ eval ![a₁, -a₀] p) hmul
  have hg_ev : eval ![a₁, -a₀] g = 0 := by
    rw [hg_eq]
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [map_mul, hg_ev, zero_mul] at hev
  simp only [map_add, map_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, even_two,
    Even.neg_pow] at hev
  have hpos : 0 < a₁ ^ 2 + a₀ ^ 2 := by
    by_cases ha₀ : a₀ = 0
    · have ha₁ : a₁ ≠ 0 := fun h1 ↦ hga (Prod.ext ha₀ h1)
      rw [ha₀, zero_pow two_ne_zero, add_zero]
      exact sq_pos_of_ne_zero ha₁
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a₁) (sq_pos_of_ne_zero ha₀)
  exact hpos.ne' hev

/-- Over `ℂ`, `X 0 ^ 2 + X 1 ^ 2` is homogeneous of degree `2` and reducible. -/
theorem not_irreducible_sum_sq_fin_two_complex :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 ∧
      ¬ Irreducible (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) := by
  have hhom : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
    (isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) 2).add (isHomogeneous_X_pow (1 : Fin 2) 2)
  exact ⟨hhom, not_irreducible_of_isAlgClosed_fin_two hhom le_rfl⟩

/-- `hyperplaneMultipleSubmodule ℚ 2 1` is a nontrivial `3`-dimensional linear system of quadrics in
`ℙ²(ℚ)`, every member of which is reducible (matching `finrank_le_choose_of_common_dvd` with
equality `(2 + 2 - 1).choose 2 = 3`). -/
theorem hyperplaneMultipleSubmodule_finrank_and_reducible_rat :
    Module.finrank ℚ (hyperplaneMultipleSubmodule ℚ 2 1) = 3 ∧
      (∃ f ∈ hyperplaneMultipleSubmodule ℚ 2 1, f ≠ 0) ∧
      ∀ f ∈ hyperplaneMultipleSubmodule ℚ 2 1,
        ¬ Irreducible (f : MvPolynomial (Fin 3) ℚ) := by
  refine ⟨?_, ?_, fun f hf ↦ not_irreducible_of_mem_hyperplaneMultipleSubmodule le_rfl hf⟩
  · rw [finrank_hyperplaneMultipleSubmodule]
    decide
  · refine ⟨⟨X 0 * X 1, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)⟩, ?_, ?_⟩
    · exact mem_hyperplaneMultipleSubmodule_iff.mpr
        ⟨X 1, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℚ 1), rfl⟩
    · intro h0
      have hev := congrArg (fun p : homogeneousSubmodule (Fin 3) ℚ 2 ↦
        eval ![1, 1, 0] (p : MvPolynomial (Fin 3) ℚ)) h0
      simp at hev

/-- Sharpness of `1 ≤ d` in `not_irreducible_of_mem_hyperplaneMultipleSubmodule`: at `d = 0`,
`hyperplaneMultipleSubmodule ℚ 2 0` contains the irreducible linear form `X 0`. -/
theorem exists_irreducible_mem_hyperplaneMultipleSubmodule_zero_rat :
    ∃ f ∈ hyperplaneMultipleSubmodule ℚ 2 0,
      Irreducible (f : MvPolynomial (Fin 3) ℚ) := by
  refine ⟨⟨X 0, (isHomogeneous_X ℚ 0)⟩, ?_,
    irreducible_of_isHomogeneous_one (isHomogeneous_X ℚ 0) (X_ne_zero 0)⟩
  exact mem_hyperplaneMultipleSubmodule_iff.mpr
    ⟨1, (mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_one _ ℚ), (mul_one (X 0)).symm⟩

end Witnesses

end MvPolynomial

namespace Submodule

/-- Sharpness of `[Infinite K]` in `Submodule.exists_mem_notMem_biUnion`: over `ZMod 2`, the
`2`-dimensional vector space `Fin 2 → ZMod 2` is covered by the three `1`-dimensional lines
`span {![1, 0]}`, `span {![0, 1]}`, and `span {![1, 1]}`. -/
theorem exists_notMem_biUnion_fails_zmod_two :
    ∃ S : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2),
      (∀ i, ¬ (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) ≤ S i) ∧
      ∀ v : Fin 2 → ZMod 2, ∃ i, v ∈ S i := by
  let v₀ : Fin 2 → ZMod 2 := ![1, 0]
  let v₁ : Fin 2 → ZMod 2 := ![0, 1]
  let v₂ : Fin 2 → ZMod 2 := ![1, 1]
  let S : Fin 3 → Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
    ![Submodule.span (ZMod 2) {v₀}, Submodule.span (ZMod 2) {v₁}, Submodule.span (ZMod 2) {v₂}]
  refine ⟨S, fun i hle ↦ ?_, fun v ↦ ?_⟩
  · fin_cases i
    · have hv₁ : v₁ ∈ Submodule.span (ZMod 2) {v₀} := hle Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₁
      have h1 := congrFun hc 1
      simp [v₀, v₁] at h1
    · have hv₀ : v₀ ∈ Submodule.span (ZMod 2) {v₁} := hle Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₀
      have h0 := congrFun hc 0
      simp [v₀, v₁] at h0
    · have hv₀ : v₀ ∈ Submodule.span (ZMod 2) {v₂} := hle Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv₀
      have h0 : c * 1 = 1 := by simpa [v₀, v₂] using congrFun hc 0
      have h1 : c * 1 = 0 := by simpa [v₀, v₂] using congrFun hc 1
      exact one_ne_zero (h0.symm.trans h1)
  · have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hz2 (v 0) with h0 | h0 <;> rcases hz2 (v 1) with h1 | h1
    · refine ⟨0, ?_⟩
      rw [show v = 0 by ext i; fin_cases i <;> simp [h0, h1]]
      exact Submodule.zero_mem _
    · refine ⟨1, Submodule.mem_span_singleton.mpr ⟨1, ?_⟩⟩
      ext i; fin_cases i <;> simp [v₁, h0, h1]
    · refine ⟨0, Submodule.mem_span_singleton.mpr ⟨1, ?_⟩⟩
      ext i; fin_cases i <;> simp [v₀, h0, h1]
    · refine ⟨2, Submodule.mem_span_singleton.mpr ⟨1, ?_⟩⟩
      ext i; fin_cases i <;> simp [v₂, h0, h1]

end Submodule

namespace Projectivization.Subspace

/-- **Projective Grassmann intersection for linear systems of degree-`d` hypersurfaces**: any two
projective linear systems `L, M` in `ℙ(homogeneousSubmodule (Fin (n + 1)) K d)` whose underlying
submodule dimensions sum strictly above `(n + d).choose n` intersect nontrivially. -/
theorem nonempty_inter_homogeneous_of_add_finrank_gt {K : Type*} [Field K] {n d : ℕ}
    {L M : Subspace K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d)}
    (h : (n + d).choose n < Module.finrank K L.submodule + Module.finrank K M.submodule) :
    ((L : Set (ℙ K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d))) ∩ M).Nonempty := by
  have hfin : Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K d) =
      (n + d).choose n := MvPolynomial.finrank_homogeneousSubmodule_fin_succ K n d
  exact nonempty_inter_of_add_finrank_gt (hfin ▸ h)

end Projectivization.Subspace
