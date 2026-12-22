module

public import PaperLib.LinearAlgebra.Submodule.LinearCovering.Basic
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.KummerAvoidance
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.PowerFree
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.RelativePrimeDensity
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.List.TFAE

import PaperLib.NumberTheory.Prime.PowerResidueDensity.CyclotomicKummer
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Hyperplane-Covering Criterion for Odd Prime Power-Residue Density

Four-way equivalence (`PaperLib.Nat.powerResidue_hyperplane_covering_tfae`) connecting density-$1$
$q$-th power-residue coverage, local $q$-th power residuacity outside $\{q, p_0, \dots, p_{k-1}\}$,
containment of a linear covering, and forming a linear covering of $\mathbb{F}_q^k$ by the
associated coordinate hyperplanes for an odd prime $q$ and $k \ge 2$, together with separating
cubic-residue witnesses at $q = 3$, $k = 2$, proved under standard Lean axioms.

## Main declarations

* `PaperLib.Nat.powerResidue_hyperplane_covering_tfae`: four-way `List.TFAE` hyperplane-covering
  theorem.
* `PaperLib.Nat.containsPowerResidueAlmostEveryPrime_three_witness_one`,
  `PaperLib.Nat.containsPowerResidueAlmostEveryPrime_three_witness_two`,
  `PaperLib.Nat.not_containsPowerResidueAlmostEveryPrime_three_nonwitness_one`,
  `PaperLib.Nat.not_containsPowerResidueAlmostEveryPrime_three_nonwitness_two`: separating
  cubic-residue benchmarks at $q = 3$, $k = 2$.

## References

* Abram Samoilovitch Besicovitch, *On the Linear Independence of Fractional Powers of Integers*,
  J. London Math. Soc. **15** (1940), 3--6, DOI `10.1112/jlms/s1-15.1.3`.
* John William Scott Cassels and Albrecht Fröhlich (eds.), *Algebraic Number Theory*,
  Academic Press, 1967.
* Kenneth Ireland and Michael Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Springer, 1990, DOI `10.1007/978-1-4757-2103-4`.
* Jürgen Neukirch, *Algebraic Number Theory*, Springer, 1999,
  DOI `10.1007/978-3-662-03983-0`.
* Lawrence C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997,
  DOI `10.1007/978-1-4612-1934-7`.
* Bhawesh Mishra, *Polynomials with factors of the form $(x^q-a)$ with roots modulo every
  integer*, arXiv:2408.05872 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial IntermediateField IsDedekindDomain
open scoped NumberField Topology BigOperators symmDiff

namespace PaperLib

/-! ### Four-way hyperplane-covering criterion for odd prime $q$ and $k \ge 2$ -/

namespace Nat

/-- **Four-way hyperplane-covering criterion for odd prime power-residue density**:
for an odd prime $q$, a finite family $a_0, \dots, a_{l-1} \in \mathbb{Z} \setminus \{0\}$ of
non-$q$-th powers, and the $k \ge 2$ distinct rational primes $p_0, \dots, p_{k-1}$ dividing
$\{\mathrm{rad}_q(|a_j|)\}$ with exact valuations $p_i^{\nu_{ij}} \parallel \mathrm{rad}_q(|a_j|)$,
the following four conditions are pairwise equivalent:
1. $\{a_0, \dots, a_{l-1}\}$ contains a $q$-th power residue modulo almost every prime;
2. every prime $p \notin \{q, p_0, \dots, p_{k-1}\}$ admits a $q$-th power residue among the $a_j$;
3. the family of coordinate hyperplanes $\{H_j\}_{j=0}^{l-1}$ contains a linear covering of
   $\mathbb{F}_q^k$;
4. the family of coordinate hyperplanes $\{H_j\}_{j=0}^{l-1}$ forms a linear covering of
   $\mathbb{F}_q^k$. -/
theorem powerResidue_hyperplane_covering_tfae {q : ℕ} [Fact q.Prime] (hq : Odd q) {l : ℕ}
    {a : Fin l → ℤ} (ha0 : ∀ j, a j ≠ 0) (ha_pow : ∀ j, ¬ ∃ y : ℤ, y ^ q = a j) {k : ℕ}
    (hk : 2 ≤ k) {p : Fin k → ℕ} (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hp_supp : ∀ r : ℕ, r.Prime →
      ((∃ j : Fin l, (r : ℤ) ∣ Int.powerFreePart q (a j).natAbs) ↔ r ∈ Set.range p))
    {ν : Fin k → Fin l → ℕ}
    (hν : ∀ i j, Int.ExactPrimePowDvd (p i) (ν i j) (Int.powerFreePart q (a j).natAbs)) :
    [Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a),
      ∀ r : ℕ, r.Prime → r ≠ q → r ∉ Set.range p → ∃ j : Fin l, ∃ x : ℤ, (r : ℤ) ∣ x ^ q - a j,
      ∃ S : Set (Submodule (ZMod q) (Fin k → ZMod q)),
        S ⊆ Set.range (fun j : Fin l ↦ ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q))) ∧
          Submodule.IsLinearCovering S,
      Submodule.IsLinearCovering
        (Set.range (fun j : Fin l ↦
          ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q))))].TFAE := by
  classical
  let b : Fin l → ℤ := fun j ↦ (Int.powerFreePart q (a j).natAbs : ℤ)
  let H : Fin l → Submodule (ZMod q) (Fin k → ZMod q) :=
    fun j ↦ ZMod.coordHyperplane (fun i : Fin k ↦ (ν i j : ZMod q))
  have hl_pos : 1 ≤ l := by
    by_contra hl0
    have hlz : l = 0 := by omega
    subst hlz
    have hk_pos : 0 < k := by omega
    obtain ⟨j, _⟩ := (hp_supp (p ⟨0, hk_pos⟩) (hp_prime ⟨0, hk_pos⟩)).mpr ⟨⟨0, hk_pos⟩, rfl⟩
    exact j.elim0
  have hb_gt : ∀ j : Fin l, 1 < Nat.powerFreePart q (a j).natAbs := by
    intro j
    have h1 : (1 : ℤ) < Int.powerFreePart q |a j| :=
      (Int.one_lt_powerFreePart_abs_iff_not_exists_pow hq).mpr (ha_pow j)
    rw [← Int.natCast_natAbs, Int.powerFreePart_natCast] at h1
    exact Int.ofNat_lt.mp h1
  have hν_eq : ∀ i j, ν i j = (Nat.powerFreePart q (a j).natAbs).factorization (p i) := by
    intro i j
    have hv := hν i j
    rw [Int.powerFreePart_natCast, Int.exactPrimePowDvd_iff_factorization_eq (hp_prime i)
      (Int.natCast_ne_zero.mpr (by have := hb_gt j; omega)), Int.natAbs_natCast] at hv
    exact hv.symm
  have hν_lt : ∀ i j, ν i j < q := by
    intro i j
    rw [hν_eq i j]
    have hpf := Int.isPowerFree_powerFreePart (Fact.out : q.Prime).pos
      (Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (ha0 j)))
    rw [Int.powerFreePart_natCast] at hpf
    have hlt := (Int.isPowerFree_iff_factorization_lt.mp hpf).2 (p i) (hp_prime i)
    rwa [Int.natAbs_natCast] at hlt
  have hb_prod : ∀ j : Fin l, Nat.powerFreePart q (a j).natAbs = ∏ i : Fin k, p i ^ ν i j := by
    intro j
    apply Nat.eq_of_factorization_eq (by have := hb_gt j; omega)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)
    intro r
    rw [Nat.factorization_prod (fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)]
    simp only [sum_apply]
    by_cases hr : r ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hr
      rw [Finset.sum_eq_single i]
      · rw [(hp_prime i).factorization_pow, Finsupp.single_eq_same, hν_eq i j]
      · intro i' _ hi'i
        rw [(hp_prime i').factorization_pow, Finsupp.single_eq_of_ne (hp_inj.ne hi'i.symm)]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · have hsum0 : (∑ i : Fin k, (p i ^ ν i j).factorization r) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [(hp_prime i).factorization_pow, Finsupp.single_eq_of_ne]
        intro hpi
        exact hr ⟨i, hpi.symm⟩
      rw [hsum0]
      by_contra hne0
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne0)
      have hdvd : (r : ℤ) ∣ Int.powerFreePart q (a j).natAbs := by
        rw [Int.powerFreePart_natCast, Int.natCast_dvd]
        exact (hrp.dvd_iff_one_le_factorization
          (Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (ha0 j)))).mpr
          (Nat.one_le_iff_ne_zero.mpr hne0)
      exact hr ((hp_supp r hrp).mp ⟨j, hdvd⟩)
  have hH_proper : ∀ j : Fin l, H j < ⊤ := by
    intro j
    rw [lt_top_iff_ne_top]
    apply (ZMod.coordHyperplane_ne_top_iff).mpr
    intro hc0
    have hall0 : ∀ i : Fin k, ν i j = 0 := by
      intro i
      have hi0 : (ν i j : ZMod q) = 0 := congrFun hc0 i
      have hv := congrArg ZMod.val hi0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hν_lt i j), ZMod.val_zero] at hv
      exact hv
    have h1 : Nat.powerFreePart q (a j).natAbs = 1 := by
      rw [hb_prod j]
      exact Finset.prod_eq_one fun i _ ↦ by rw [hall0 i, pow_zero]
    have := hb_gt j
    omega
  have hH_ne_top : ∀ W ∈ Set.range H, W ≠ ⊤ := by
    rintro _ ⟨j, rfl⟩
    exact lt_top_iff_ne_top.mp (hH_proper j)
  tfae_have 4 → 3 := fun h4 ↦ ⟨Set.range H, Set.Subset.rfl, h4⟩
  tfae_have 3 → 4 := by
    rintro ⟨S, hS_sub, hS_cov⟩
    rw [Submodule.isLinearCovering_iff] at hS_cov ⊢
    refine ⟨hH_ne_top, fun x ↦ ?_⟩
    obtain ⟨W, hWS, hxW⟩ := hS_cov.2 x
    exact ⟨W, hS_sub hWS, hxW⟩
  tfae_have 2 → 1 := by
    intro h2
    rw [Nat.containsPowerResidueAlmostEveryPrime_def]
    refine Nat.hasRelativePrimeDensity_one_of_finite_compl_prime ?_
    let E : Finset ℕ := insert q (Finset.univ.image p)
    refine E.finite_toSet.subset fun r hr ↦ ?_
    obtain ⟨hrp, hr_not⟩ := hr
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
    by_contra hnotE
    push Not at hnotE
    obtain ⟨hrq, hrp_range⟩ := hnotE
    have hnot_range : r ∉ Set.range p := fun ⟨i, hi⟩ ↦ hrp_range i (Finset.mem_univ i) hi
    obtain ⟨j, x, hdvd⟩ := h2 r hrp hrq hnot_range
    exact hr_not (Nat.mem_powerResiduePrimeSet_iff.mpr ⟨hrp, a j, ⟨j, rfl⟩, x, hdvd⟩)
  tfae_have 1 → 4 := by
    intro h1
    by_contra hnot4
    rw [Submodule.isLinearCovering_iff] at hnot4
    push Not at hnot4
    rcases hnot4 hH_ne_top with ⟨x, hx_not⟩
    have hx_nonzero : ∀ j : Fin l, ∑ i : Fin k, (ν i j : ZMod q) * x i ≠ 0 := by
      intro j h0
      exact hx_not (H j) ⟨j, rfl⟩ (ZMod.mem_coordHyperplane_iff.mpr h0)
    obtain ⟨ζ, hζ⟩ : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ q := by
      have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
        Polynomial.cyclotomic.irreducible_rat (Fact.out : q.Prime).pos
      obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
        (Polynomial.cyclotomic q ℚ) (Polynomial.degree_pos_of_irreducible hirr).ne'
      refine ⟨ζ, ?_⟩
      rw [← Polynomial.isRoot_cyclotomic_iff, Polynomial.IsRoot.def,
        ← Polynomial.map_cyclotomic q (algebraMap ℚ (AlgebraicClosure ℚ)),
        ← Polynomial.eval₂_eq_eval_map]
      exact hζ
    have hπ_ex : ∀ i : Fin k, ∃ π_i : AlgebraicClosure ℚ,
        π_i ^ q = algebraMap ℕ (AlgebraicClosure ℚ) (p i) := fun i ↦
      IsAlgClosed.exists_pow_nat_eq _ (Fact.out : q.Prime).pos
    choose π hπ using hπ_ex
    set K := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
    set L_p := IntermediateField.adjoin K (Set.range π)
    obtain ⟨σ, hσ_eq⟩ := (NumberField.kummerGalEquiv hζ hp_prime hp_inj hπ).surjective x
    let β : Fin l → AlgebraicClosure ℚ := fun j ↦ ∏ i : Fin k, π i ^ ν i j
    have hβ : ∀ j, β j ^ q = algebraMap ℤ (AlgebraicClosure ℚ) (b j) := by
      intro j
      calc
        β j ^ q = ∏ i : Fin k, (π i ^ ν i j) ^ q :=
          (Finset.prod_pow Finset.univ q (fun i ↦ π i ^ ν i j)).symm
        _ = ∏ i : Fin k, (π i ^ q) ^ ν i j :=
          Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
        _ = ∏ i : Fin k, algebraMap ℕ (AlgebraicClosure ℚ) (p i ^ ν i j) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hπ i, map_pow]
        _ = algebraMap ℕ (AlgebraicClosure ℚ) (∏ i : Fin k, p i ^ ν i j) :=
          (map_prod (algebraMap ℕ (AlgebraicClosure ℚ)) _ _).symm
        _ = algebraMap ℤ (AlgebraicClosure ℚ) (b j) := by
          dsimp only [b]
          rw [← hb_prod j, Int.powerFreePart_natCast]
          simp
    have hb0 : ∀ j, b j ≠ 0 := fun j ↦ by
      dsimp only [b]
      rw [Int.powerFreePart_natCast]
      exact Int.natCast_ne_zero.mpr (by have := hb_gt j; omega)
    set L_b := IntermediateField.adjoin K (Set.range β)
    have hLb_le : L_b ≤ L_p := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact prod_mem fun i _ ↦
        pow_mem (IntermediateField.subset_adjoin K (Set.range π) ⟨i, rfl⟩) (ν i j)
    have : IsGalois ℚ L_p := NumberField.isGalois_adjoin_radicals_rat hζ
      (fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero) (fun i ↦ by simpa using hπ i)
    have : IsGalois K L_p := NumberField.isGalois_adjoin_radicals_over_cyclotomic hζ
      (fun i ↦ Int.natCast_ne_zero.mpr (hp_prime i).ne_zero) (fun i ↦ by simpa using hπ i)
    have : Normal K L_b :=
      (NumberField.isGalois_adjoin_radicals_over_cyclotomic hζ hb0 hβ).to_normal
    let _ : Algebra L_b L_p := (IntermediateField.inclusion hLb_le).toAlgebra
    have : IsScalarTower K L_b L_p := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let σ_b : L_b ≃ₐ[K] L_b := AlgEquiv.restrictNormalHom L_b σ
    have hσ_b_moves : ∀ j : Fin l,
        (σ_b ⟨β j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : AlgebraicClosure ℚ) ≠ β j := by
      intro j
      have hcomm :
          (σ_b ⟨β j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : AlgebraicClosure ℚ) =
            (σ ⟨β j, hLb_le (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩ :
              AlgebraicClosure ℚ) :=
        congrArg Subtype.val
          (AlgEquiv.restrictNormal_commutes σ L_b
            ⟨β j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩)
      rw [hcomm]
      have hπ_act : ∀ i : Fin k,
          (σ ⟨π i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ : AlgebraicClosure ℚ) =
            ζ ^ (x i).val * π i := by
        intro i
        have hspec := NumberField.kummerGalEquiv_spec hζ hp_prime hp_inj hπ σ i
        have hσ_i :
            (NumberField.kummerGalEquiv hζ hp_prime hp_inj hπ) σ i = x i :=
          congrFun hσ_eq i
        rw [hσ_i] at hspec
        exact hspec
      have hβ_act :
          (σ ⟨β j, hLb_le (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩ :
            AlgebraicClosure ℚ) =
            ζ ^ (∑ i : Fin k, (x i).val * ν i j) * β j := by
        have helem :
            (⟨β j, hLb_le (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩ : L_p) =
              ∏ i : Fin k, (⟨π i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ : L_p) ^ ν i j :=
          Subtype.ext (by simp [β])
        rw [helem, map_prod]
        simp only [IntermediateField.coe_prod, map_pow, IntermediateField.coe_pow]
        calc
          (∏ i : Fin k,
              ((σ ⟨π i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩ :
                AlgebraicClosure ℚ)) ^ ν i j) =
              ∏ i : Fin k, (ζ ^ (x i).val * π i) ^ ν i j :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hπ_act i]
          _ = ∏ i : Fin k, (ζ ^ ((x i).val * ν i j) * π i ^ ν i j) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, ← pow_mul]
          _ = (∏ i : Fin k, ζ ^ ((x i).val * ν i j)) * β j := by
            rw [Finset.prod_mul_distrib]
          _ = ζ ^ (∑ i : Fin k, (x i).val * ν i j) * β j := by
            rw [Finset.prod_pow_eq_pow_sum]
      rw [hβ_act]
      intro heq
      have hβ0 : β j ≠ 0 := by
        intro h0
        have hβj := hβ j
        rw [h0, zero_pow (Fact.out : q.Prime).ne_zero] at hβj
        exact Int.cast_ne_zero.mpr (hb0 j) hβj.symm
      have hζ1 : ζ ^ (∑ i : Fin k, (x i).val * ν i j) = 1 :=
        mul_right_cancel₀ hβ0 (heq.trans (one_mul _).symm)
      have hq_dvd : q ∣ ∑ i : Fin k, (x i).val * ν i j :=
        (hζ.pow_eq_one_iff_dvd _).mp hζ1
      apply hx_nonzero j
      rw [← ZMod.natCast_eq_zero_iff] at hq_dvd
      push_cast at hq_dvd
      simpa [ZMod.natCast_zmod_val, mul_comm] using hq_dvd
    obtain ⟨S_b, δ, _, hδ_pos, hSb_rel, hSb_prop, _, _⟩ :=
      Nat.kummer_chebotarev_avoidance hζ hb0 hβ σ_b hσ_b_moves
    let R_a : Finset ℕ := Finset.univ.biUnion fun j : Fin l ↦ (a j).natAbs.primeFactors
    let S' : Set ℕ := S_b \ (R_a : Set ℕ)
    have hsymm_fin : ((S' ∆ S_b) ∩ {r : ℕ | r.Prime}).Finite := by
      refine (R_a.finite_toSet).subset fun r hr ↦ ?_
      obtain ⟨hsd, _⟩ := hr
      rcases Set.mem_symmDiff.mp hsd with ⟨⟨hrSb, _⟩, hnot⟩ | ⟨hrSb, hnot⟩
      · exact absurd hrSb hnot
      · by_contra hrR
        exact hnot ⟨hrSb, hrR⟩
    have hS'_rel : Nat.HasRelativePrimeDensity S' δ :=
      (Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime hsymm_fin δ).mpr hSb_rel
    rw [Nat.containsPowerResidueAlmostEveryPrime_def] at h1
    have hcompl := h1.compl_primes
    rw [sub_self] at hcompl
    have hsub :
        {r : ℕ | r ∈ S' ∧ r.Prime} ⊆
          {r : ℕ |
            r ∈ ({r : ℕ | r.Prime} \ Nat.powerResiduePrimeSet q (Set.range a)) ∧ r.Prime} := by
      intro r ⟨⟨hrSb, hrRa⟩, hrp⟩
      refine ⟨⟨hrp, ?_⟩, hrp⟩
      rw [Nat.mem_powerResiduePrimeSet_iff]
      rintro ⟨_, _, ⟨j, rfl⟩, y, hdvd_a⟩
      have hr_ndvd_a : ¬ ((r : ℤ) ∣ a j) := by
        intro hdvd
        rw [Int.natCast_dvd] at hdvd
        apply hrRa
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩)
        exact Nat.mem_primeFactors.mpr ⟨hrp, hdvd, Int.natAbs_ne_zero.mpr (ha0 j)⟩
      obtain ⟨z, hz⟩ :=
        (Int.exists_pow_sub_dvd_iff_powerFreePart_abs hq hrp hr_ndvd_a).mp ⟨y, hdvd_a⟩
      exact (hSb_prop r hrSb).2.2 j |>.2 z (by simpa [b] using hz)
    have hle := hS'_rel.mono hsub hcompl
    linarith
  tfae_have 4 → 2 := by
    intro h4 r hrp hrq hr_not_p
    have : Fact r.Prime := ⟨hrp⟩
    by_cases hq_dvd_pred : q ∣ r - 1
    · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod r)ˣ)
      have hcard_units : Fintype.card (ZMod r)ˣ = r - 1 := ZMod.card_units r
      have hord_g : orderOf g = r - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
      obtain ⟨m, hm⟩ := hq_dvd_pred
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hr2 := hrp.two_le
          omega
        · exact hm_pos
      let d : ℕ := (r - 1) / q
      have hd_eq : d = m := by
        dsimp only [d]
        rw [hm, Nat.mul_div_cancel_left _ (Fact.out : q.Prime).pos]
      let ζ_r : (ZMod r)ˣ := g ^ d
      have hord_ζ : orderOf ζ_r = q := by
        dsimp only [ζ_r]
        rw [orderOf_pow, hord_g, hd_eq, hm, Nat.gcd_eq_right (dvd_mul_left m q),
          Nat.mul_div_cancel q hm_pos]
      have hζ_pow_q : ζ_r ^ q = 1 := by
        rw [← hord_ζ]
        exact pow_orderOf_eq_one ζ_r
      have hpow_q_iff : ∀ u : (ZMod r)ˣ, u ^ d = 1 ↔ ∃ w : (ZMod r)ˣ, w ^ q = u := by
        intro u
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
        rw [← hn]
        have hud : (g ^ n) ^ d = ζ_r ^ n := by
          dsimp only [ζ_r]
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        rw [hud, ← orderOf_dvd_iff_zpow_eq_one, hord_ζ]
        constructor
        · rintro ⟨s, hs⟩
          refine ⟨g ^ s, ?_⟩
          rw [← zpow_natCast, ← zpow_mul, mul_comm s (q : ℤ), ← hs]
        · rintro ⟨w, hw⟩
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hg w)
          rw [← ht, ← zpow_natCast, ← zpow_mul] at hw
          have hdvd_ord : ((orderOf g : ℕ) : ℤ) ∣ (t * (q : ℤ) - n) := by
            rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hw, hn, mul_inv_cancel]
          rw [hord_g, hm, Nat.cast_mul] at hdvd_ord
          obtain ⟨k₀, hk₀⟩ := hdvd_ord
          refine ⟨t - k₀ * (m : ℤ), ?_⟩
          linarith
      have hp_ne_r : ∀ i : Fin k, (p i : ZMod r) ≠ 0 := by
        intro i hp0
        rw [ZMod.natCast_eq_zero_iff] at hp0
        have heq := (Nat.prime_dvd_prime_iff_eq hrp (hp_prime i)).mp hp0
        exact hr_not_p ⟨i, heq.symm⟩
      let u_p : Fin k → (ZMod r)ˣ := fun i ↦ Units.mk0 (p i : ZMod r) (hp_ne_r i)
      have hx_ex : ∀ i : Fin k, ∃ c : ZMod q, ζ_r ^ c.val = (u_p i) ^ d := by
        intro i
        obtain ⟨n_i, hn_i⟩ := Subgroup.mem_zpowers_iff.mp (hg (u_p i))
        have hud : (u_p i) ^ d = ζ_r ^ n_i := by
          rw [← hn_i]
          dsimp only [ζ_r]
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        let c : ZMod q := (n_i : ZMod q)
        refine ⟨c, ?_⟩
        rw [hud]
        have hmod : (c.val : ℤ) ≡ n_i [ZMOD (q : ℤ)] := by
          rw [Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
          simp [c]
        obtain ⟨s, hs⟩ := hmod.symm.dvd
        have h1 : n_i = (c.val : ℤ) + (q : ℤ) * (-s) := by linarith
        rw [h1, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hζ_pow_q, one_zpow, mul_one]
      choose x hx using hx_ex
      rw [Submodule.isLinearCovering_iff] at h4
      obtain ⟨W, ⟨j, rfl⟩, hxW⟩ := h4.2 x
      rw [ZMod.mem_coordHyperplane_iff] at hxW
      have hq_dvd_sum : q ∣ ∑ i : Fin k, ν i j * (x i).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hxW
      have hprod_d : (∏ i : Fin k, (u_p i) ^ ν i j) ^ d = 1 := by
        calc
          (∏ i : Fin k, (u_p i) ^ ν i j) ^ d =
              ∏ i : Fin k, ((u_p i) ^ ν i j) ^ d :=
            (Finset.prod_pow Finset.univ d (fun i ↦ u_p i ^ ν i j)).symm
          _ = ∏ i : Fin k, ((u_p i) ^ d) ^ ν i j :=
            Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
          _ = ∏ i : Fin k, (ζ_r ^ (x i).val) ^ ν i j :=
            Finset.prod_congr rfl fun i _ ↦ by rw [hx i]
          _ = ∏ i : Fin k, ζ_r ^ (ν i j * (x i).val) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
          _ = ζ_r ^ (∑ i : Fin k, ν i j * (x i).val) := by
            rw [Finset.prod_pow_eq_pow_sum]
          _ = 1 := by
            obtain ⟨s, hs⟩ := hq_dvd_sum
            rw [hs, pow_mul, hζ_pow_q, one_pow]
      obtain ⟨w, hw⟩ := (hpow_q_iff _).mp hprod_d
      have hw_bmod : ∃ y : ℤ, (r : ℤ) ∣ y ^ q - b j := by
        refine ⟨((w : (ZMod r)ˣ) : ZMod r).val, ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hw]
        dsimp only [b]
        rw [Int.powerFreePart_natCast, hb_prod j]
        push_cast
        simp [u_p]
      by_cases hr_dvd_aj : (r : ℤ) ∣ a j
      · refine ⟨j, 0, ?_⟩
        rw [zero_pow (Fact.out : q.Prime).ne_zero, zero_sub, dvd_neg]
        exact hr_dvd_aj
      · have hex_iff := Int.exists_pow_sub_dvd_iff_powerFreePart_abs hq hrp hr_dvd_aj
        rw [← Int.natCast_natAbs] at hex_iff
        obtain ⟨y, hy⟩ := hex_iff.mpr hw_bmod
        exact ⟨j, y, hy⟩
    · have hcop : Nat.Coprime q (r - 1) :=
        (Fact.out : q.Prime).coprime_iff_not_dvd.mpr hq_dvd_pred
      have hbez :
          (1 : ℤ) = (q : ℤ) * Nat.gcdA q (r - 1) + ((r - 1 : ℕ) : ℤ) * Nat.gcdB q (r - 1) := by
        have hg := Nat.gcd_eq_gcd_ab q (r - 1)
        rw [hcop.gcd_eq_one, Nat.cast_one] at hg
        exact hg
      let j0 : Fin l := ⟨0, hl_pos⟩
      let a₀ : ZMod r := (a j0 : ZMod r)
      by_cases ha₀_zero : a₀ = 0
      · refine ⟨j0, 0, ?_⟩
        rw [zero_pow (Fact.out : q.Prime).ne_zero, zero_sub, dvd_neg,
          ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ha₀_zero
      · let u₀ : (ZMod r)ˣ := Units.mk0 a₀ ha₀_zero
        have hu₀_card : (u₀ ^ (r - 1) : (ZMod r)ˣ) = 1 :=
          Units.ext (by push_cast; exact ZMod.pow_card_sub_one_eq_one u₀.ne_zero)
        have hu₀_pow : ((u₀ ^ Nat.gcdA q (r - 1)) ^ q : (ZMod r)ˣ) = u₀ := by
          calc
            ((u₀ ^ Nat.gcdA q (r - 1)) ^ q : (ZMod r)ˣ) =
                (u₀ ^ Nat.gcdA q (r - 1)) ^ (q : ℤ) := (zpow_natCast _ q).symm
            _ = u₀ ^ ((q : ℤ) * Nat.gcdA q (r - 1)) := by
                rw [← zpow_mul, mul_comm]
            _ = u₀ ^ ((1 : ℤ) - ((r - 1 : ℕ) : ℤ) * Nat.gcdB q (r - 1)) := by
                congr 1
                linarith
            _ = u₀ ^ (1 : ℤ) * ((u₀ ^ ((r - 1 : ℕ) : ℤ)) ^ Nat.gcdB q (r - 1))⁻¹ := by
                rw [zpow_sub, zpow_mul]
            _ = u₀ := by
                rw [zpow_one, zpow_natCast, hu₀_card, one_zpow, inv_one, mul_one]
        refine ⟨j0, ((u₀ ^ Nat.gcdA q (r - 1) : (ZMod r)ˣ) : ZMod r).val, ?_⟩
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu₀_pow]
        simp [u₀, a₀]
  tfae_finish

/-! ### Separating cubic-residue benchmarks at $q = 3$, $k = 2$ -/

private lemma isPowerFree_three_of_pos_lt_27 {n : ℤ} (hn0 : 0 < n) (hn27 : n < 27)
    (h8 : ¬ ((8 : ℤ) ∣ n)) : Int.IsPowerFree 3 n := by
  rw [Int.isPowerFree_def]
  intro p hp hdvd
  have hle : (p : ℤ) ^ 3 ≤ n := Int.le_of_dvd hn0 hdvd
  have hp_lt3 : p < 3 := by
    by_contra hp3
    have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hp27 : (27 : ℤ) ≤ (p : ℤ) ^ 3 :=
      calc
        (27 : ℤ) = 3 ^ 3 := by norm_num
        _ ≤ (p : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp3' 3
    omega
  have hp2 : p = 2 := by
    have := hp.two_le
    omega
  subst hp2
  exact h8 hdvd

private lemma powerFreePart_three_of_pos_lt_27 {n : ℤ} (hn0 : 0 < n) (hn27 : n < 27)
    (h8 : ¬ ((8 : ℤ) ∣ n)) : Int.powerFreePart 3 n = n :=
  Int.powerFreePart_eq_self_of_isPowerFree (isPowerFree_three_of_pos_lt_27 hn0 hn27 h8)

private lemma not_exists_cube_of_two_le_lt_27 {n : ℤ} (hn2 : 2 ≤ n) (hn27 : n < 27)
    (h8 : ¬ ((8 : ℤ) ∣ n)) : ¬ ∃ y : ℤ, y ^ 3 = n := by
  have hpf := powerFreePart_three_of_pos_lt_27 (by omega) hn27 h8
  have h1 : (1 : ℤ) < Int.powerFreePart 3 |n| := by
    rw [abs_of_pos (by omega), hpf]
    omega
  exact (Int.one_lt_powerFreePart_abs_iff_not_exists_pow (by decide : Odd 3)).mp h1

private lemma zmod_three_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  rcases z with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

/-- **Three-element non-covering witness $B_1 = \{2, 5, 10\}$ at $q = 3$**: since $l = 3 \le 3$ and
none of $2, 5, 10$ is a perfect cube in $\mathbb{Z}$, $\{2, 5, 10\}$ does not contain a cubic
residue modulo almost every prime. -/
theorem not_containsPowerResidueAlmostEveryPrime_three_nonwitness_one :
    ¬ Nat.ContainsPowerResidueAlmostEveryPrime 3 (Set.range (![2, 5, 10] : Fin 3 → ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine (Nat.not_containsPowerResidueAlmostEveryPrime_of_card_le (q := 3) (l := 3) le_rfl
    (a := ![2, 5, 10]) ?_).2
  intro j
  fin_cases j <;> exact not_exists_cube_of_two_le_lt_27 (by decide) (by decide) (by decide)

/-- **Three-element non-covering witness $B_2 = \{2, 3, 6\}$ at $q = 3$**. -/
theorem not_containsPowerResidueAlmostEveryPrime_three_nonwitness_two :
    ¬ Nat.ContainsPowerResidueAlmostEveryPrime 3 (Set.range (![2, 3, 6] : Fin 3 → ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine (Nat.not_containsPowerResidueAlmostEveryPrime_of_card_le (q := 3) (l := 3) le_rfl
    (a := ![2, 3, 6]) ?_).2
  intro j
  fin_cases j <;> exact not_exists_cube_of_two_le_lt_27 (by decide) (by decide) (by decide)

/-- **Four-element covering witness $A_1 = \{2, 5, 10, 20\}$ at $q = 3$, $k = 2$**: its four
hyperplanes $x_1 = 0, x_2 = 0, x_1 + x_2 = 0, 2x_1 + x_2 = 0$ cover $\mathbb{F}_3^2$, so
$\{2, 5, 10, 20\}$ contains a cubic residue modulo almost every prime. -/
theorem containsPowerResidueAlmostEveryPrime_three_witness_one :
    Nat.ContainsPowerResidueAlmostEveryPrime 3 (Set.range (![2, 5, 10, 20] : Fin 4 → ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let a : Fin 4 → ℤ := ![2, 5, 10, 20]
  let p : Fin 2 → ℕ := ![2, 5]
  let ν : Fin 2 → Fin 4 → ℕ := ![![1, 0, 1, 2], ![0, 1, 1, 1]]
  have ha_pf : ∀ j : Fin 4, Int.powerFreePart 3 (a j).natAbs = a j := by
    intro j
    fin_cases j <;>
      exact powerFreePart_three_of_pos_lt_27 (by decide) (by decide) (by decide)
  have htfae := Nat.powerResidue_hyperplane_covering_tfae (q := 3) (by decide : Odd 3)
    (a := a)
    (by intro j; fin_cases j <;> decide)
    (by
      intro j
      fin_cases j <;> exact not_exists_cube_of_two_le_lt_27 (by decide) (by decide) (by decide))
    (k := 2) le_rfl
    (p := p)
    (by intro i; fin_cases i <;> decide)
    (by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [p])
    (by
      intro r hrp
      constructor
      · rintro ⟨j, hdvd⟩
        rw [ha_pf j] at hdvd
        fin_cases j
        · exact ⟨0, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp
            (Int.natCast_dvd.mp hdvd)).symm⟩
        · exact ⟨1, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp
            (Int.natCast_dvd.mp hdvd)).symm⟩
        · rcases hrp.dvd_mul.mp (show r ∣ 2 * 5 from Int.natCast_dvd.mp hdvd) with h2 | h5
          · exact ⟨0, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h2).symm⟩
          · exact ⟨1, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h5).symm⟩
        · rcases hrp.dvd_mul.mp (show r ∣ 4 * 5 from Int.natCast_dvd.mp hdvd) with h4 | h5
          · have h2 : r ∣ 2 := hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h4)
            exact ⟨0, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h2).symm⟩
          · exact ⟨1, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h5).symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · refine ⟨0, ?_⟩
          rw [ha_pf 0]
          decide
        · refine ⟨1, ?_⟩
          rw [ha_pf 1]
          decide)
    (ν := ν)
    (by
      intro i j
      rw [ha_pf j, Int.exactPrimePowDvd_def]
      fin_cases i <;> fin_cases j <;> decide)
  refine (htfae.out 1 4).mpr ?_
  rw [Submodule.isLinearCovering_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    rw [ZMod.coordHyperplane_ne_top_iff]
    fin_cases j
    · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
    · refine Function.ne_iff.mpr ⟨1, fun h ↦ by cases h⟩
    · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
    · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
  · intro x
    rcases zmod_three_cases (x 0) with h0 | h0 | h0 <;>
      rcases zmod_three_cases (x 1) with h1 | h1 | h1
    · exact ⟨_, ⟨0, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨0, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨0, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨1, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨3, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩
    · exact ⟨_, ⟨2, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩
    · exact ⟨_, ⟨1, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨2, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩
    · exact ⟨_, ⟨3, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩

/-- **Four-element covering witness $A_2 = \{2, 3, 6, 12\}$ at $q = 3$, $k = 2$** (including the
ramified prime $p_2 = 3 = q$). -/
theorem containsPowerResidueAlmostEveryPrime_three_witness_two :
    Nat.ContainsPowerResidueAlmostEveryPrime 3 (Set.range (![2, 3, 6, 12] : Fin 4 → ℤ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let a : Fin 4 → ℤ := ![2, 3, 6, 12]
  let p : Fin 2 → ℕ := ![2, 3]
  let ν : Fin 2 → Fin 4 → ℕ := ![![1, 0, 1, 2], ![0, 1, 1, 1]]
  have ha_pf : ∀ j : Fin 4, Int.powerFreePart 3 (a j).natAbs = a j := by
    intro j
    fin_cases j <;>
      exact powerFreePart_three_of_pos_lt_27 (by decide) (by decide) (by decide)
  have htfae := Nat.powerResidue_hyperplane_covering_tfae (q := 3) (by decide : Odd 3)
    (a := a)
    (by intro j; fin_cases j <;> decide)
    (by
      intro j
      fin_cases j <;> exact not_exists_cube_of_two_le_lt_27 (by decide) (by decide) (by decide))
    (k := 2) le_rfl
    (p := p)
    (by intro i; fin_cases i <;> decide)
    (by intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all [p])
    (by
      intro r hrp
      constructor
      · rintro ⟨j, hdvd⟩
        rw [ha_pf j] at hdvd
        fin_cases j
        · exact ⟨0, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp
            (Int.natCast_dvd.mp hdvd)).symm⟩
        · exact ⟨1, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp
            (Int.natCast_dvd.mp hdvd)).symm⟩
        · rcases hrp.dvd_mul.mp (show r ∣ 2 * 3 from Int.natCast_dvd.mp hdvd) with h2 | h3
          · exact ⟨0, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h2).symm⟩
          · exact ⟨1, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h3).symm⟩
        · rcases hrp.dvd_mul.mp (show r ∣ 4 * 3 from Int.natCast_dvd.mp hdvd) with h4 | h3
          · have h2 : r ∣ 2 := hrp.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from h4)
            exact ⟨0, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h2).symm⟩
          · exact ⟨1, ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp h3).symm⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · refine ⟨0, ?_⟩
          rw [ha_pf 0]
          decide
        · refine ⟨1, ?_⟩
          rw [ha_pf 1]
          decide)
    (ν := ν)
    (by
      intro i j
      rw [ha_pf j, Int.exactPrimePowDvd_def]
      fin_cases i <;> fin_cases j <;> decide)
  refine (htfae.out 1 4).mpr ?_
  rw [Submodule.isLinearCovering_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    rw [ZMod.coordHyperplane_ne_top_iff]
    fin_cases j
    · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
    · refine Function.ne_iff.mpr ⟨1, fun h ↦ by cases h⟩
    · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
    · refine Function.ne_iff.mpr ⟨0, fun h ↦ by cases h⟩
  · intro x
    rcases zmod_three_cases (x 0) with h0 | h0 | h0 <;>
      rcases zmod_three_cases (x 1) with h1 | h1 | h1
    · exact ⟨_, ⟨0, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨0, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨0, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨1, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨3, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩
    · exact ⟨_, ⟨2, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩
    · exact ⟨_, ⟨1, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]⟩
    · exact ⟨_, ⟨2, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩
    · exact ⟨_, ⟨3, rfl⟩, by simp [ν, Fin.sum_univ_two, h0, h1]; rfl⟩

end Nat

end PaperLib

end
