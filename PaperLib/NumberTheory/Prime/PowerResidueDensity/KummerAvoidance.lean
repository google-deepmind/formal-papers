module

public import PaperLib.NumberTheory.Prime.PowerResidueDensity.PowerFree
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.RelativePrimeDensity
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.LinearAlgebra.Submodule.LinearCovering.Basic
import PaperLib.LinearAlgebra.Submodule.LinearCovering.FiniteField
import PaperLib.NumberTheory.Prime.PowerResidueDensity.CyclotomicKummer
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount

/-!
# Coordinate Hyperplanes and Kummer--Chebotarev Avoidance

Coordinate linear functionals and hyperplanes in $\mathbb{F}_q^k$, the Kummer--Chebotarev
avoidance lemma producing positive-density prime sets avoiding $q$-th power residues when an
automorphism moves every radical, and the universal $l \le q$ and single-prime $k = 1$
obstructions.

This module develops (under standard Lean axioms):
1. Coordinate linear functionals `PaperLib.ZMod.coordLinearForm` and coordinate hyperplanes
   `PaperLib.ZMod.coordHyperplane` in $\mathbb{F}_q^k$, properness iff $c \neq 0$, and unit
   scaling invariance.
2. The Kummer--Chebotarev avoidance lemma `PaperLib.Nat.kummer_chebotarev_avoidance`, producing
   a positive-density prime set avoiding $q$ and all $a_j$ where no $a_j$ is a $q$-th power
   residue.
3. The universal $l \le q$ obstruction
   `PaperLib.Nat.not_containsPowerResidueAlmostEveryPrime_of_card_le` via Clark's linear covering
   number theorem and the single-prime $k = 1$ obstruction
   `PaperLib.Nat.not_containsPowerResidueAlmostEveryPrime_of_single_prime`.

## Main declarations

* `PaperLib.ZMod.coordLinearForm`, `PaperLib.ZMod.coordHyperplane`: coordinate linear functionals
  and hyperplanes in $\mathbb{F}_q^k$.
* `PaperLib.ZMod.coordLinearForm_apply`, `PaperLib.ZMod.mem_coordHyperplane_iff`,
  `PaperLib.ZMod.coordHyperplane_ne_top_iff`, `PaperLib.ZMod.coordHyperplane_units_smul`:
  evaluation, membership, properness, and unit-scaling invariance for coordinate hyperplanes.
* `PaperLib.Nat.kummer_chebotarev_avoidance`: positive-density avoidance of $q$-th power residues
  when an automorphism moves every radical.
* `PaperLib.Nat.not_containsPowerResidueAlmostEveryPrime_of_card_le`,
  `PaperLib.Nat.not_containsPowerResidueAlmostEveryPrime_of_single_prime`: universal $l \le q$ and
  single-prime $k = 1$ obstructions.

## References

* Abram Samoilovitch Besicovitch, *On the Linear Independence of Fractional Powers of Integers*,
  J. London Math. Soc. **15** (1940), 3--6, DOI `10.1112/jlms/s1-15.1.3`.
* John William Scott Cassels and Albrecht Fröhlich (eds.), *Algebraic Number Theory*,
  Academic Press, 1967.
* Serge Lang, *Algebra*, 3rd ed., Springer, 2002, DOI `10.1007/978-1-4613-0041-0`.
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

/-! ### Coordinate hyperplanes in $\mathbb{F}_q^k$ -/

namespace ZMod

/-- The $\mathbb{F}_q$-linear functional $x \mapsto \sum_{i=0}^{k-1} c_i x_i$ on
$\mathbb{F}_q^k$. -/
def coordLinearForm {q k : ℕ} (c : Fin k → ZMod q) : (Fin k → ZMod q) →ₗ[ZMod q] ZMod q where
  toFun x := ∑ i : Fin k, c i * x i
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

@[simp]
theorem coordLinearForm_apply {q k : ℕ} (c x : Fin k → ZMod q) :
    coordLinearForm c x = ∑ i : Fin k, c i * x i := by
  rfl

/-- The coordinate hyperplane $H_c = \{x \in \mathbb{F}_q^k \mid \sum_{i=0}^{k-1} c_i x_i = 0\}$
associated to $c \in \mathbb{F}_q^k$. -/
def coordHyperplane {q k : ℕ} (c : Fin k → ZMod q) : Submodule (ZMod q) (Fin k → ZMod q) :=
  LinearMap.ker (coordLinearForm c)

@[simp]
theorem mem_coordHyperplane_iff {q k : ℕ} {c x : Fin k → ZMod q} :
    x ∈ coordHyperplane c ↔ ∑ i : Fin k, c i * x i = 0 := by
  rfl

/-- $H_c$ is a proper subspace of $\mathbb{F}_q^k$ if and only if $c \neq 0$. -/
theorem coordHyperplane_ne_top_iff {q k : ℕ} [Fact q.Prime] {c : Fin k → ZMod q} :
    coordHyperplane c ≠ ⊤ ↔ c ≠ 0 := by
  constructor
  · intro hne hc0
    subst hc0
    apply hne
    ext x
    simp
  · intro hc0 htop
    have hex : ∃ i : Fin k, c i ≠ 0 := Function.ne_iff.mp hc0
    obtain ⟨i, hi⟩ := hex
    have hmem : Pi.single i (1 : ZMod q) ∈ coordHyperplane c := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_coordHyperplane_iff] at hmem
    have hsum :
        (∑ j : Fin k, c j * Pi.single (M := fun _ : Fin k ↦ ZMod q) i (1 : ZMod q) j) = c i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    rw [hsum] at hmem
    exact hi hmem

/-- Scaling a coefficient vector by a unit $u \in \mathbb{F}_q^\times$ leaves its coordinate
hyperplane unchanged. -/
theorem coordHyperplane_units_smul {q k : ℕ} (u : (ZMod q)ˣ) (c : Fin k → ZMod q) :
    coordHyperplane (u • c) = coordHyperplane c := by
  ext x
  simp only [mem_coordHyperplane_iff, Pi.smul_apply, Units.smul_def, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  exact u.mul_right_eq_zero

end ZMod

/-! ### Kummer–Chebotarev avoidance and Clark obstructions -/

private lemma exists_isPrimitiveRoot_algClosure (q : ℕ) [Fact q.Prime] :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ q := by
  have hirr : Irreducible (Polynomial.cyclotomic q ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (Fact.out : q.Prime).pos
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (Polynomial.cyclotomic q ℚ) (Polynomial.degree_pos_of_irreducible hirr).ne'
  refine ⟨ζ, ?_⟩
  rw [← Polynomial.isRoot_cyclotomic_iff, Polynomial.IsRoot.def,
    ← Polynomial.map_cyclotomic q (algebraMap ℚ (AlgebraicClosure ℚ)),
    ← Polynomial.eval₂_eq_eval_map]
  exact hζ

namespace Nat

/-- **Kummer–Chebotarev avoidance lemma**: if an automorphism $\sigma \in \mathrm{Gal}(L / K)$
moves every chosen radical $\alpha_j$ ($\alpha_j^q = a_j$), then Chebotarev's density theorem
produces a set $S_\sigma$ of rational primes of relative prime density
$\delta_\sigma \ge 1 / [L : \mathbb{Q}] > 0$ avoiding $q$ and all $a_j$ such that no $a_j$ is a
$q$-th power residue modulo any $p \in S_\sigma$. -/
theorem kummer_chebotarev_avoidance {q : ℕ} [Fact q.Prime] {F : Type*} [Field F]
    [Algebra ℚ F] {ζ : F} (hζ : IsPrimitiveRoot ζ q) {l : ℕ} {a : Fin l → ℤ}
    (ha : ∀ j, a j ≠ 0) {α : Fin l → F} (hα : ∀ j, α j ^ q = algebraMap ℤ F (a j))
    (σ : IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α)
      ≃ₐ[IntermediateField.adjoin ℚ ({ζ} : Set F)]
      IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F)) (Set.range α))
    (hσ : ∀ j : Fin l,
      (σ ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ : F) ≠ α j) :
    ∃ (S : Set ℕ) (δ : ℝ),
      1 / (Module.finrank ℚ
        (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({ζ} : Set F))
          (Set.range α)) : ℝ) ≤ δ ∧
      0 < δ ∧
      Nat.HasRelativePrimeDensity S δ ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ q ∧ ∀ j : Fin l, ¬ ((p : ℤ) ∣ a j) ∧
        ∀ x : ℤ, ¬ ((p : ℤ) ∣ x ^ q - a j)) ∧
      S.Infinite ∧
      ¬ Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a) := by
  let K := IntermediateField.adjoin ℚ ({ζ} : Set F)
  let L := IntermediateField.adjoin K (Set.range α)
  have : IsGalois ℚ L := NumberField.isGalois_adjoin_radicals_rat hζ ha hα
  have : FiniteDimensional ℚ L := NumberField.finiteDimensional_adjoin_radicals_rat hζ ha hα
  have : NumberField L := ⟨⟩
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let σ_ℚ : L ≃ₐ[ℚ] L := σ.restrictScalars ℚ
  let C : ConjClasses (L ≃ₐ[ℚ] L) := ConjClasses.mk σ_ℚ
  let F_raw : Set ℕ :=
    {p : ℕ | ∃ v : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = p ∧
      v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ L C}
  let δ : ℝ := (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ)
  have hC_card : 1 ≤ Nat.card C.carrier := by
    have : Finite C.carrier := Subtype.finite
    exact Nat.one_le_iff_ne_zero.mpr
      (Finite.card_pos_iff.mpr ⟨⟨σ_ℚ, ConjClasses.mem_carrier_mk⟩⟩).ne'
  have hG_card : Nat.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := IsGalois.card_aut_eq_finrank ℚ L
  have hfin_pos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hδ_ge : 1 / (Module.finrank ℚ L : ℝ) ≤ δ := by
    dsimp only [δ]
    rw [hG_card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hC_card) (Nat.cast_nonneg _)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by exact_mod_cast hfin_pos)) hδ_ge
  have hF_nat :
      NumberField.Set.HasNaturalDensity
        {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ F_raw} δ := by
    have heq :
        {v : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal ∈ F_raw} =
          NumberField.Chebotarev.frobeniusPrimeSet ℚ L C := by
      ext v
      simp only [Set.mem_ofPred_eq, F_raw]
      constructor
      · rintro ⟨w, hw, hwC⟩
        have hvw : w = v := by
          rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at hw
          exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hw)
        rwa [← hvw]
      · intro hv
        exact ⟨v, rfl, hv⟩
    rw [heq]
    exact NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet ℚ L C
  have hF_rel : Nat.HasRelativePrimeDensity F_raw δ :=
    (Nat.hasRelativePrimeDensity_iff_hasNaturalDensity_rat F_raw δ).mpr hF_nat
  let R : Finset ℕ :=
    insert q (Finset.univ.biUnion fun j : Fin l ↦ (a j).natAbs.primeFactors)
  let S : Set ℕ := F_raw \ (R : Set ℕ)
  have hsymm_fin : ((S ∆ F_raw) ∩ {p : ℕ | p.Prime}).Finite := by
    refine (R.finite_toSet).subset fun p hp ↦ ?_
    obtain ⟨hsd, _⟩ := hp
    rcases Set.mem_symmDiff.mp hsd with ⟨⟨hpF, _⟩, hnot⟩ | ⟨hpF, hnot⟩
    · exact absurd hpF hnot
    · by_contra hpR
      exact hnot ⟨hpF, hpR⟩
  have hS_rel : Nat.HasRelativePrimeDensity S δ :=
    (Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime hsymm_fin δ).mpr hF_rel
  have hS_prop :
      ∀ p ∈ S, p.Prime ∧ p ≠ q ∧ ∀ j : Fin l, ¬ ((p : ℤ) ∣ a j) ∧
        ∀ x : ℤ, ¬ ((p : ℤ) ∣ x ^ q - a j) := by
    intro p hp
    obtain ⟨⟨v, rfl, hvC⟩, hpR⟩ := hp
    have hpp : (Ideal.absNorm v.asIdeal).Prime := by
      simpa [Rat.HeightOneSpectrum.absNorm_asIdeal] using Rat.HeightOneSpectrum.prime_natGenerator v
    have hp_ne_q : Ideal.absNorm v.asIdeal ≠ q := fun h ↦
      hpR (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl h)))
    have hp_ndvd : ∀ j : Fin l, ¬ (((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ a j) := by
      intro j hdvd
      rw [Int.natCast_dvd] at hdvd
      apply hpR
      refine Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩))
      exact Nat.mem_primeFactors.mpr ⟨hpp, hdvd, Int.natAbs_ne_zero.mpr (ha j)⟩
    refine ⟨hpp, hp_ne_q, fun j ↦ ⟨hp_ndvd j, fun x hdvd_x ↦ ?_⟩⟩
    obtain ⟨Q, hQ_frob⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hvC
    let _ : Q.val.IsPrime := Q.property.1
    let _ : Q.val.LiesOver v.asIdeal := Q.property.2
    have : Q.val.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) :=
      Rat.HeightOneSpectrum.liesOver_span_absNorm v Q.val
    have hQ_frob_int : IsArithFrobAt ℤ σ_ℚ Q.val :=
      (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ_ℚ Q.val).mp hQ_frob
    have hspan_ne : (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact Int.natCast_ne_zero.mpr hpp.ne_zero
    have hQ_ne : Q.val ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan_ne Q.val
    have : Q.val.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ_ne inferInstance
    let ζ_K : K := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    have hζ_K : IsPrimitiveRoot ζ_K q :=
      (IsPrimitiveRoot.map_iff_of_injective (f := K.val) Subtype.val_injective).mp hζ
    let ζ_L : L := algebraMap K L ζ_K
    have hζ_L : IsPrimitiveRoot ζ_L q :=
      hζ_K.map_of_injective (algebraMap K L).injective
    let α_L : L := ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩
    have hζ_int : IsIntegral ℤ ζ_L :=
      ⟨Polynomial.X ^ q - 1, Polynomial.monic_X_pow_sub_C 1 (Fact.out : q.Prime).ne_zero,
        by simp [ζ_L, hζ_L.pow_eq_one]⟩
    have hα_int : IsIntegral ℤ α_L :=
      ⟨Polynomial.X ^ q - Polynomial.C (a j),
        Polynomial.monic_X_pow_sub_C (a j) (Fact.out : q.Prime).ne_zero,
        by
          have hpow : α_L ^ q = algebraMap ℤ L (a j) := Subtype.ext (by simpa [α_L] using hα j)
          rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hpow]
          exact sub_self _⟩
    let ζ_O : 𝓞 L := ⟨ζ_L, hζ_int⟩
    let α_O : 𝓞 L := ⟨α_L, hα_int⟩
    have hσ_pow : (σ_ℚ α_L) ^ q = α_L ^ q := by
      have h1 : (σ_ℚ α_L) ^ q = σ_ℚ (α_L ^ q) := (map_pow σ_ℚ α_L q).symm
      have h2 : α_L ^ q = ((a j : ℤ) : L) := Subtype.ext (by simpa [α_L] using hα j)
      rw [h2, map_intCast] at h1
      exact h1.trans h2.symm
    obtain ⟨r, hr_lt, hr_eq⟩ := PaperLib.IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ_L hσ_pow
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_zero : r = 0 := by omega
      subst hr_zero
      simp only [pow_zero, one_mul] at hr_eq
      exact hσ j (congrArg Subtype.val hr_eq)
    have hσ_ζ_O : σ_ℚ • ζ_O = ζ_O :=
      Subtype.ext (Subtype.ext (congrArg Subtype.val (σ.commutes ζ_K)))
    have hσ_α_O : σ_ℚ • α_O = ζ_O ^ r * α_O := Subtype.ext hr_eq
    let π_Q : 𝓞 L →+* (𝓞 L ⧸ Q.val) := Ideal.Quotient.mk Q.val
    have hchar : CharP (𝓞 L ⧸ Q.val) (Ideal.absNorm v.asIdeal) := by
      have hunder : Q.val.under ℤ = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)} :=
        (Ideal.LiesOver.over (p := Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)})
          (P := Q.val)).symm
      refine ⟨fun m ↦ ?_⟩
      rw [← map_natCast π_Q, ← Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem]
      change algebraMap ℤ (𝓞 L) (m : ℤ) ∈ Q.val ↔ Ideal.absNorm v.asIdeal ∣ m
      rw [← Ideal.mem_comap (f := algebraMap ℤ (𝓞 L)), ← Ideal.under_def, hunder,
        Ideal.mem_span_singleton, Int.natCast_dvd, Int.natAbs_natCast]
    have : NeZero ((q : ℕ) : 𝓞 L ⧸ Q.val) := by
      refine ⟨fun hq0 ↦ hp_ne_q ?_⟩
      have hdvd_q : Ideal.absNorm v.asIdeal ∣ q :=
        (CharP.cast_eq_zero_iff (𝓞 L ⧸ Q.val) (Ideal.absNorm v.asIdeal) q).mp hq0
      exact (Nat.prime_dvd_prime_iff_eq hpp Fact.out).mp hdvd_q
    have hζ_Q : IsPrimitiveRoot (π_Q ζ_O) q := by
      rw [← Polynomial.isRoot_cyclotomic_iff]
      have haeval_Z : Polynomial.aeval ζ_O (Polynomial.cyclotomic q ℤ) = 0 := by
        apply Subtype.ext
        have h1 : ((Polynomial.aeval ζ_O (Polynomial.cyclotomic q ℤ) : 𝓞 L) : L) =
            Polynomial.aeval ζ_L (Polynomial.cyclotomic q ℤ) :=
          (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 L) L) ζ_O _).symm
        refine h1.trans ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        change Polynomial.eval ζ_L (Polynomial.cyclotomic q L) = 0
        exact Polynomial.isRoot_cyclotomic_iff.mpr hζ_L
      have hmap := congrArg π_Q haeval_Z
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hmap
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic q (algebraMap ℤ (𝓞 L ⧸ Q.val)),
        ← Polynomial.eval₂_eq_eval_map]
      convert hmap using 1
    have hxq_eq : π_Q (x : 𝓞 L) ^ q = π_Q α_O ^ q := by
      rw [← map_pow, ← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hsub_O : ((x : 𝓞 L) ^ q - α_O ^ q) = ((x ^ q - a j : ℤ) : 𝓞 L) := by
        apply Subtype.ext
        have hα_L : (α_O : L) ^ q = ((a j : ℤ) : L) := by
          apply Subtype.ext
          change (α j) ^ q = algebraMap ℤ F (a j)
          exact hα j
        change ((x : 𝓞 L) : L) ^ q - (α_O : L) ^ q = (((x ^ q - a j : ℤ) : 𝓞 L) : L)
        rw [hα_L]
        push_cast
        rfl
      rw [hsub_O]
      have hmem_under : (x ^ q - a j : ℤ) ∈ Q.val.under ℤ := by
        rw [← Q.val.over_def (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}),
          Ideal.mem_span_singleton]
        exact hdvd_x
      exact hmem_under
    let _ : Field (𝓞 L ⧸ Q.val) := Ideal.Quotient.field Q.val
    have hxq_eq' : π_Q (x : 𝓞 L) ^ q = π_Q α_O ^ q := hxq_eq
    obtain ⟨m, _, hm_eq⟩ := PaperLib.IsPrimitiveRoot.eq_pow_mul_of_pow_eq_pow hζ_Q hxq_eq'
    have hx_ne : π_Q (x : 𝓞 L) ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (Fact.out : q.Prime).ne_zero, eq_comm,
        pow_eq_zero_iff (Fact.out : q.Prime).ne_zero] at hxq_eq
      have ha_mem : ((a j : ℤ) : 𝓞 L) ∈ Q.val := by
        have hα_pow : α_O ^ q = ((a j : ℤ) : 𝓞 L) := by
          apply Subtype.ext
          apply Subtype.ext
          change (α j) ^ q = algebraMap ℤ F (a j)
          exact hα j
        rw [← hα_pow, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, hxq_eq,
          zero_pow (Fact.out : q.Prime).ne_zero]
      have ha_dvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ a j := by
        rw [← Ideal.mem_span_singleton,
          Q.val.over_def (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)})]
        exact ha_mem
      exact hp_ndvd j ha_dvd
    let y : 𝓞 L := ζ_O ^ m * α_O
    have hy_eq : π_Q y = π_Q (x : 𝓞 L) := by
      dsimp only [y]
      rw [map_mul, map_pow, ← hm_eq]
    have hfrob_y : π_Q (σ_ℚ • y) = π_Q y ^ (Ideal.absNorm v.asIdeal) := by
      have hmem := hQ_frob_int y
      have hcard_under : Nat.card (ℤ ⧸ Q.val.under ℤ) = Ideal.absNorm v.asIdeal := by
        rw [← Q.val.over_def (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}),
          Nat.card_congr (Int.quotientSpanNatEquivZMod (Ideal.absNorm v.asIdeal)).toEquiv,
          Nat.card_zmod]
      rw [hcard_under, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hmem
      exact hmem
    have hxp : π_Q (x : 𝓞 L) ^ (Ideal.absNorm v.asIdeal) = π_Q (x : 𝓞 L) := by
      have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨hpp⟩
      rw [← map_pow, ← Int.cast_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hdvd_flt : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ x ^ (Ideal.absNorm v.asIdeal) - x := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, ZMod.pow_card,
          sub_self]
      rw [← Ideal.mem_span_singleton,
        Q.val.over_def (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)})] at hdvd_flt
      have hmem_Q : (((x ^ (Ideal.absNorm v.asIdeal) - x : ℤ) : 𝓞 L)) ∈ Q.val :=
        (Ideal.mem_comap (f := algebraMap ℤ (𝓞 L))).mp hdvd_flt
      simpa using hmem_Q
    have hσy_act : π_Q (σ_ℚ • y) = π_Q ζ_O ^ r * π_Q (x : 𝓞 L) := by
      have hact : σ_ℚ • y = ζ_O ^ r * y := by
        dsimp only [y]
        rw [smul_mul', smul_pow', hσ_ζ_O, hσ_α_O]
        ring
      rw [hact, map_mul, map_pow, hy_eq]
    have hunit_eq : π_Q ζ_O ^ r * π_Q (x : 𝓞 L) = 1 * π_Q (x : 𝓞 L) := by
      rw [one_mul, ← hσy_act, hfrob_y, hy_eq, hxp]
    have hζ_r_one : π_Q ζ_O ^ r = 1 := mul_right_cancel₀ hx_ne hunit_eq
    have hq_dvd_r : q ∣ r := (hζ_Q.pow_eq_one_iff_dvd r).mp hζ_r_one
    exact absurd (Nat.le_of_dvd (by omega) hq_dvd_r) (by omega)
  have hS_inf : S.Infinite :=
    (hS_rel.infinite_inter_prime hδ_pos.ne').mono Set.inter_subset_left
  have hnot_almost : ¬ Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a) := by
    intro halm
    rw [Nat.containsPowerResidueAlmostEveryPrime_def] at halm
    have hcompl := halm.compl_primes
    rw [sub_self] at hcompl
    have hsub :
        {p : ℕ | p ∈ S ∧ p.Prime} ⊆
          {p : ℕ |
            p ∈ ({p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (Set.range a)) ∧ p.Prime} := by
      intro p ⟨hpS, hpp⟩
      refine ⟨⟨hpp, ?_⟩, hpp⟩
      rw [Nat.mem_powerResiduePrimeSet_iff]
      rintro ⟨_, _, ⟨j, rfl⟩, x, hdvd⟩
      exact (hS_prop p hpS).2.2 j |>.2 x hdvd
    have hle := hS_rel.mono hsub hcompl
    linarith
  exact ⟨S, δ, hδ_ge, hδ_pos, hS_rel, hS_prop, hS_inf, hnot_almost⟩

/-- **All-prime $l \le q$ obstruction**: for ANY prime $q$ (including $q = 2$) and any $l \le q$
integers $a_0, \dots, a_{l-1}$ none of which is a perfect $q$-th power in $\mathbb{Z}$, infinitely
many primes $p \nmid q \prod_j a_j$ admit no $q$-th power residue in $\{a_0, \dots, a_{l-1}\}$, and
$\{a_0, \dots, a_{l-1}\}$ does not contain a $q$-th power residue modulo almost every prime. -/
theorem not_containsPowerResidueAlmostEveryPrime_of_card_le {q : ℕ} [Fact q.Prime] {l : ℕ}
    (hl : l ≤ q) {a : Fin l → ℤ} (ha : ∀ j, ¬ ∃ y : ℤ, y ^ q = a j) :
    (∃ S : Set ℕ, S.Infinite ∧
      ∀ p ∈ S, p.Prime ∧ ¬ ((p : ℤ) ∣ (q : ℤ) * ∏ j : Fin l, a j) ∧
        ∀ j : Fin l, ∀ x : ℤ, ¬ ((p : ℤ) ∣ x ^ q - a j)) ∧
      ¬ Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a) := by
  have ha0 : ∀ j, a j ≠ 0 := fun j h0 ↦ ha j ⟨0, by rw [h0, zero_pow (Fact.out : q.Prime).ne_zero]⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · refine ⟨⟨{p : ℕ | p.Prime} \ {q}, ?_, ?_⟩, ?_⟩
    · exact Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton q)
    · intro p ⟨hpp, hpq⟩
      refine ⟨hpp, ?_, fun j ↦ j.elim0⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Int.natCast_dvd]
      intro hdvd
      exact hpq (Set.mem_singleton_iff.mpr ((Nat.prime_dvd_prime_iff_eq hpp Fact.out).mp hdvd))
    · intro halm
      have hemp : Set.range a = ∅ := Set.range_eq_empty a
      rw [hemp, Nat.containsPowerResidueAlmostEveryPrime_def] at halm
      have h0 : Nat.HasRelativePrimeDensity (Nat.powerResiduePrimeSet q ∅) 0 := by
        have heq : Nat.powerResiduePrimeSet q ∅ = ∅ := by
          ext p
          simp
        rw [heq]
        exact Nat.hasRelativePrimeDensity_empty
      exact zero_ne_one (h0.unique halm)
  · obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure q
    have hα_ex : ∀ j : Fin l, ∃ α : AlgebraicClosure ℚ,
        α ^ q = algebraMap ℤ (AlgebraicClosure ℚ) (a j) := fun j ↦
      IsAlgClosed.exists_pow_nat_eq _ (Fact.out : q.Prime).pos
    choose α hα using hα_ex
    set K := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
    set L := IntermediateField.adjoin K (Set.range α)
    have : IsGalois K L := NumberField.isGalois_adjoin_radicals_over_cyclotomic hζ ha0 hα
    have : FiniteDimensional K L :=
      NumberField.finiteDimensional_adjoin_radicals_over_cyclotomic hζ ha0 hα
    let χ := NumberField.kummerExponentHom hζ ha0 hα
    let W : Submodule (ZMod q) (Fin l → ZMod q) :=
      { carrier := Set.range χ
        zero_mem' := ⟨1, NumberField.kummerExponentHom_one hζ ha0 hα⟩
        add_mem' := by
          rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
          exact ⟨σ * τ, NumberField.kummerExponentHom_mul hζ ha0 hα σ τ⟩
        smul_mem' := by
          rintro c _ ⟨σ, rfl⟩
          have hsmul : c • χ σ = c.val • χ σ := by
            ext j
            simp
          rw [hsmul]
          induction c.val with
          | zero =>
            rw [zero_smul]
            exact ⟨1, NumberField.kummerExponentHom_one hζ ha0 hα⟩
          | succ n ih =>
            obtain ⟨τ, hτ⟩ := ih
            rw [succ_nsmul, ← hτ]
            exact ⟨τ * σ, NumberField.kummerExponentHom_mul hζ ha0 hα τ σ⟩ }
    let H : Fin l → Submodule (ZMod q) W := fun j ↦
      { carrier := {w : W | w.val j = 0}
        zero_mem' := rfl
        add_mem' := fun {u v} hu hv ↦ by
          change u.val j + v.val j = 0
          rw [hu, hv, add_zero]
        smul_mem' := fun c {u} hu ↦ by
          change c * u.val j = 0
          rw [hu, mul_zero] }
    have hH_proper : ∀ j : Fin l, H j < ⊤ := by
      intro j
      rw [lt_top_iff_ne_top]
      intro htop
      have hfix_j : ∀ σ : L ≃ₐ[K] L,
          σ ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ =
            ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ := by
        intro σ
        have hmem : (⟨χ σ, ⟨σ, rfl⟩⟩ : W) ∈ H j := by
          rw [htop]
          exact Submodule.mem_top
        have h0 : NumberField.kummerExponentHom hζ ha0 hα σ j = 0 := hmem
        apply Subtype.ext
        rw [NumberField.kummerExponentHom_spec hζ ha0 hα σ j, h0]
        simp
      obtain ⟨α₀, hα₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
        (⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : L)).mpr hfix_j
      have hα₀_pow : α₀ ^ q = algebraMap ℤ K (a j) := by
        apply (algebraMap K L).injective
        rw [map_pow, hα₀]
        exact Subtype.ext (by simpa using hα j)
      exact ha j ((Int.exists_pow_eq_iff_cyclotomic hζ (ha0 j)).mp ⟨α₀, hα₀_pow⟩)
    have hnot_cov : ¬ Submodule.IsLinearCovering (Set.range H) := by
      intro hcov
      have hcov_fin :
          Submodule.IsLinearCovering
            ((Finset.univ.image H : Finset (Submodule (ZMod q) W)) :
              Set (Submodule (ZMod q) W)) := by
        simpa using hcov
      have hle := Submodule.natCard_add_one_le_card_of_isLinearCovering hcov_fin
      rw [Nat.card_zmod] at hle
      have hcard_le : (Finset.univ.image H).card ≤ l :=
        le_trans Finset.card_image_le (by simp)
      omega
    rw [Submodule.isLinearCovering_iff] at hnot_cov
    push Not at hnot_cov
    have hH_ne_top : ∀ M ∈ Set.range H, M ≠ ⊤ := by
      rintro _ ⟨j, rfl⟩
      exact lt_top_iff_ne_top.mp (hH_proper j)
    rcases hnot_cov hH_ne_top with ⟨⟨_, ⟨σ, rfl⟩⟩, hv_not⟩
    have hσ_moves : ∀ j : Fin l,
        (σ ⟨α j, IntermediateField.subset_adjoin K _ ⟨j, rfl⟩⟩ : AlgebraicClosure ℚ) ≠ α j := by
      intro j heq
      apply hv_not (H j) ⟨j, rfl⟩
      change χ σ j = 0
      have hspec := NumberField.kummerExponentHom_spec hζ ha0 hα σ j
      rw [heq] at hspec
      have hαj0 : α j ≠ 0 := by
        intro h0
        have hαj := hα j
        rw [h0, zero_pow (Fact.out : q.Prime).ne_zero] at hαj
        exact Int.cast_ne_zero.mpr (ha0 j) hαj.symm
      have hζ1 : ζ ^ (χ σ j).val = 1 := mul_right_cancel₀ hαj0 (hspec.symm.trans (one_mul _).symm)
      have hq_dvd : q ∣ (χ σ j).val := (hζ.pow_eq_one_iff_dvd (χ σ j).val).mp hζ1
      exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hq_dvd (ZMod.val_lt _))
    obtain ⟨S, _, _, _, _, hS_prop, hS_inf, hnot_alm⟩ :=
      Nat.kummer_chebotarev_avoidance hζ ha0 hα σ hσ_moves
    refine ⟨⟨S, hS_inf, fun p hpS ↦ ?_⟩, hnot_alm⟩
    obtain ⟨hpp, hpq, hp_rest⟩ := hS_prop p hpS
    refine ⟨hpp, ?_, fun j x ↦ (hp_rest j).2 x⟩
    intro hdvd_prod
    have hp_prime_int : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    rcases hp_prime_int.dvd_or_dvd hdvd_prod with hdvd_q | hdvd_fin
    · rw [Int.natCast_dvd] at hdvd_q
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp Fact.out).mp hdvd_q)
    · obtain ⟨j, _, hdvd_j⟩ := Prime.exists_mem_finset_dvd hp_prime_int hdvd_fin
      exact (hp_rest j).1 hdvd_j

/-- **Single-prime $k = 1$ obstruction**: for an odd prime $q$, a prime $p_1$, and nonzero integers
$a_0, \dots, a_{l-1}$ none of which is a perfect $q$-th power in $\mathbb{Z}$, if every prime
dividing $\mathrm{rad}_q(|a_j|)$ equals $p_1$, then infinitely many primes $p \notin \{q, p_1\}$
admit no $q$-th power residue in $\{a_0, \dots, a_{l-1}\}$, and $\{a_0, \dots, a_{l-1}\}$ does not
contain a $q$-th power residue modulo almost every prime. -/
theorem not_containsPowerResidueAlmostEveryPrime_of_single_prime {q : ℕ} [Fact q.Prime]
    (hq : Odd q) {p₁ : ℕ} (hp₁ : p₁.Prime) {l : ℕ} {a : Fin l → ℤ} (ha0 : ∀ j, a j ≠ 0)
    (ha_pow : ∀ j, ¬ ∃ y : ℤ, y ^ q = a j)
    (ha_supp : ∀ j : Fin l, ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ Int.powerFreePart q (a j).natAbs → p = p₁) :
    (∃ S : Set ℕ, S.Infinite ∧
      ∀ p ∈ S, p.Prime ∧ p ≠ q ∧ p ≠ p₁ ∧
        ∀ j : Fin l, ∀ x : ℤ, ¬ ((p : ℤ) ∣ x ^ q - a j)) ∧
      ¬ Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · refine ⟨⟨{p : ℕ | p.Prime} \ ({q, p₁} : Finset ℕ), ?_, ?_⟩, ?_⟩
    · exact Nat.infinite_setOfPred_prime.sdiff (Finset.finite_toSet {q, p₁})
    · intro p ⟨hpp, hp_not⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hp_not
      exact ⟨hpp, hp_not.1, hp_not.2, fun j ↦ j.elim0⟩
    · intro halm
      have hemp : Set.range a = ∅ := Set.range_eq_empty a
      rw [hemp, Nat.containsPowerResidueAlmostEveryPrime_def] at halm
      have h0 : Nat.HasRelativePrimeDensity (Nat.powerResiduePrimeSet q ∅) 0 := by
        have heq : Nat.powerResiduePrimeSet q ∅ = ∅ := by ext p; simp
        rw [heq]
        exact Nat.hasRelativePrimeDensity_empty
      exact zero_ne_one (h0.unique halm)
  · let b : Fin l → ℤ := fun j ↦ (Int.powerFreePart q (a j).natAbs : ℤ)
    have hb_gt : ∀ j : Fin l, 1 < Nat.powerFreePart q (a j).natAbs := by
      intro j
      have h1 : (1 : ℤ) < Int.powerFreePart q |a j| :=
        (Int.one_lt_powerFreePart_abs_iff_not_exists_pow hq).mpr (ha_pow j)
      rw [← Int.natCast_natAbs, Int.powerFreePart_natCast] at h1
      exact Int.ofNat_lt.mp h1
    have hb_eq_pow : ∀ j : Fin l, ∃ ν : ℕ, 1 ≤ ν ∧ ν < q ∧ b j = (p₁ : ℤ) ^ ν := by
      intro j
      set r := Nat.powerFreePart q (a j).natAbs
      have hr_gt : 1 < r := hb_gt j
      have hr_pf : Int.IsPowerFree q (r : ℤ) := by
        have hpf := Int.isPowerFree_powerFreePart (Fact.out : q.Prime).pos
          (Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (ha0 j)))
        rwa [Int.powerFreePart_natCast] at hpf
      have hr_eq : r = p₁ ^ r.factorization p₁ := by
        apply Nat.eq_of_factorization_eq (by omega) (pow_ne_zero _ hp₁.ne_zero)
        intro p
        by_cases hp : p = p₁
        · subst hp
          rw [hp₁.factorization_pow, Finsupp.single_eq_same]
        · rw [hp₁.factorization_pow, Finsupp.single_eq_of_ne hp]
          by_contra hne0
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors
            (Finsupp.mem_support_iff.mpr hne0)
          have hdvd : (p : ℤ) ∣ Int.powerFreePart q (a j).natAbs := by
            rw [Int.powerFreePart_natCast, Int.natCast_dvd]
            exact (hpp.dvd_iff_one_le_factorization
              (Nat.powerFreePart_ne_zero (Int.natAbs_ne_zero.mpr (ha0 j)))).mpr
              (Nat.one_le_iff_ne_zero.mpr hne0)
          exact hp (ha_supp j p hpp hdvd)
      have hν_lt : r.factorization p₁ < q := by
        have hlt := (Int.isPowerFree_iff_factorization_lt.mp hr_pf).2 p₁ hp₁
        rwa [Int.natAbs_natCast] at hlt
      have hν_pos : 1 ≤ r.factorization p₁ := by
        by_contra h0
        have hz : r.factorization p₁ = 0 := by omega
        rw [hz, pow_zero] at hr_eq
        omega
      refine ⟨r.factorization p₁, hν_pos, hν_lt, ?_⟩
      dsimp only [b]
      rw [Int.powerFreePart_natCast]
      exact_mod_cast hr_eq
    choose ν hν_pos hν_lt hb_pow using hb_eq_pow
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_algClosure q
    obtain ⟨π₁, hπ₁⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℕ (AlgebraicClosure ℚ) p₁)
      (Fact.out : q.Prime).pos
    let p_vec : Fin 1 → ℕ := fun _ ↦ p₁
    let π_vec : Fin 1 → AlgebraicClosure ℚ := fun _ ↦ π₁
    have hp_vec_prime : ∀ i, (p_vec i).Prime := fun _ ↦ hp₁
    have hp_vec_inj : Function.Injective p_vec := fun i₁ i₂ _ ↦ Subsingleton.elim i₁ i₂
    have hπ_vec : ∀ i, π_vec i ^ q = algebraMap ℕ (AlgebraicClosure ℚ) (p_vec i) := fun _ ↦ hπ₁
    let β : Fin l → AlgebraicClosure ℚ := fun j ↦ π₁ ^ ν j
    have hβ : ∀ j, β j ^ q = algebraMap ℤ (AlgebraicClosure ℚ) (b j) := by
      intro j
      dsimp only [β]
      rw [← pow_mul, mul_comm, pow_mul, hπ₁, ← map_pow, hb_pow j]
      simp
    have hb0 : ∀ j, b j ≠ 0 := fun j ↦ by
      rw [hb_pow j]
      exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hp₁.ne_zero)
    set K := IntermediateField.adjoin ℚ ({ζ} : Set (AlgebraicClosure ℚ))
    set L₁ := IntermediateField.adjoin K (Set.range π_vec)
    set L_b := IntermediateField.adjoin K (Set.range β)
    obtain ⟨σ, hσ_eq⟩ :=
      (NumberField.kummerGalEquiv hζ hp_vec_prime hp_vec_inj hπ_vec).surjective
        (fun _ ↦ (1 : ZMod q))
    have hLb_le : L_b ≤ L₁ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      have hπ₁_mem : π₁ ∈ L₁ :=
        IntermediateField.subset_adjoin K (Set.range π_vec) ⟨(0 : Fin 1), rfl⟩
      exact pow_mem hπ₁_mem (ν j)
    have : IsGalois ℚ L₁ := NumberField.isGalois_adjoin_radicals_rat hζ
      (fun _ ↦ Int.natCast_ne_zero.mpr hp₁.ne_zero) (fun _ ↦ by simpa using hπ₁)
    have : IsGalois K L₁ := NumberField.isGalois_adjoin_radicals_over_cyclotomic hζ
      (fun _ ↦ Int.natCast_ne_zero.mpr hp₁.ne_zero) (fun _ ↦ by simpa using hπ₁)
    have : Normal K L_b :=
      (NumberField.isGalois_adjoin_radicals_over_cyclotomic hζ hb0 hβ).to_normal
    let _ : Algebra L_b L₁ := (IntermediateField.inclusion hLb_le).toAlgebra
    have : IsScalarTower K L_b L₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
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
      have hπ₁_act :
          (σ ⟨π₁, IntermediateField.subset_adjoin K (Set.range π_vec) ⟨(0 : Fin 1), rfl⟩⟩ :
            AlgebraicClosure ℚ) = ζ * π₁ := by
        have hspec := NumberField.kummerGalEquiv_spec hζ hp_vec_prime hp_vec_inj hπ_vec σ 0
        have hσ_0 :
            (NumberField.kummerGalEquiv hζ hp_vec_prime hp_vec_inj hπ_vec) σ 0 = 1 :=
          congrArg (fun f : Fin 1 → ZMod q ↦ f 0) hσ_eq
        rw [hσ_0, ZMod.val_one q, pow_one] at hspec
        exact hspec
      have hβ_act :
          (σ ⟨β j, hLb_le (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩ :
            AlgebraicClosure ℚ) = ζ ^ ν j * β j := by
        have helem :
            (⟨β j, hLb_le (IntermediateField.subset_adjoin K _ ⟨j, rfl⟩)⟩ : L₁) =
              (⟨π₁, IntermediateField.subset_adjoin K (Set.range π_vec) ⟨(0 : Fin 1), rfl⟩⟩ :
                L₁) ^ ν j :=
          Subtype.ext rfl
        rw [helem, map_pow, Subalgebra.coe_pow, hπ₁_act, mul_pow]
      rw [hβ_act]
      intro heq
      have hβ0 : β j ≠ 0 := by
        dsimp only [β]
        refine pow_ne_zero _ fun h0 ↦ ?_
        rw [h0, zero_pow (Fact.out : q.Prime).ne_zero] at hπ₁
        exact Nat.cast_ne_zero.mpr hp₁.ne_zero hπ₁.symm
      have hζ1 : ζ ^ ν j = 1 := mul_right_cancel₀ hβ0 (heq.trans (one_mul _).symm)
      have hq_dvd : q ∣ ν j := (hζ.pow_eq_one_iff_dvd (ν j)).mp hζ1
      have hle := Nat.le_of_dvd (hν_pos j) hq_dvd
      have hlt := hν_lt j
      omega
    obtain ⟨S_b, δ, _, hδ_pos, hSb_rel, hSb_prop, _, _⟩ :=
      Nat.kummer_chebotarev_avoidance hζ hb0 hβ σ_b hσ_b_moves
    let R_a : Finset ℕ :=
      insert p₁ (Finset.univ.biUnion fun j : Fin l ↦ (a j).natAbs.primeFactors)
    let S : Set ℕ := S_b \ (R_a : Set ℕ)
    have hsymm_fin : ((S ∆ S_b) ∩ {p : ℕ | p.Prime}).Finite := by
      classical
      refine (R_a.finite_toSet).subset fun p hp ↦ ?_
      obtain ⟨hsd, _⟩ := hp
      rcases Set.mem_symmDiff.mp hsd with ⟨⟨hpSb, _⟩, hnot⟩ | ⟨hpSb, hnot⟩
      · exact absurd hpSb hnot
      · by_contra hpR
        exact hnot ⟨hpSb, hpR⟩
    have hS_rel : Nat.HasRelativePrimeDensity S δ :=
      (Nat.hasRelativePrimeDensity_iff_of_finite_symmDiff_prime hsymm_fin δ).mpr hSb_rel
    have hS_prop :
        ∀ p ∈ S, p.Prime ∧ p ≠ q ∧ p ≠ p₁ ∧
          ∀ j : Fin l, ∀ x : ℤ, ¬ ((p : ℤ) ∣ x ^ q - a j) := by
      intro p ⟨hpSb, hpRa⟩
      obtain ⟨hpp, hpq, hp_b⟩ := hSb_prop p hpSb
      have hpp₁ : p ≠ p₁ := fun h ↦
        hpRa (Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl h)))
      refine ⟨hpp, hpq, hpp₁, fun j x hdvd_a ↦ ?_⟩
      have hp_ndvd_a : ¬ ((p : ℤ) ∣ a j) := by
        intro hdvd
        rw [Int.natCast_dvd] at hdvd
        apply hpRa
        refine Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩))
        exact Nat.mem_primeFactors.mpr ⟨hpp, hdvd, Int.natAbs_ne_zero.mpr (ha0 j)⟩
      have hex_b :=
        (Int.exists_pow_sub_dvd_iff_powerFreePart_abs hq hpp hp_ndvd_a).mp ⟨x, hdvd_a⟩
      obtain ⟨y, hy⟩ := hex_b
      exact (hp_b j).2 y (by simpa [b] using hy)
    have hS_inf : S.Infinite :=
      (hS_rel.infinite_inter_prime hδ_pos.ne').mono Set.inter_subset_left
    have hnot_alm : ¬ Nat.ContainsPowerResidueAlmostEveryPrime q (Set.range a) := by
      intro halm
      rw [Nat.containsPowerResidueAlmostEveryPrime_def] at halm
      have hcompl := halm.compl_primes
      rw [sub_self] at hcompl
      have hsub :
          {p : ℕ | p ∈ S ∧ p.Prime} ⊆
            {p : ℕ |
              p ∈ ({p : ℕ | p.Prime} \ Nat.powerResiduePrimeSet q (Set.range a)) ∧ p.Prime} := by
        intro p ⟨hpS, hpp⟩
        refine ⟨⟨hpp, ?_⟩, hpp⟩
        rw [Nat.mem_powerResiduePrimeSet_iff]
        rintro ⟨_, _, ⟨j, rfl⟩, x, hdvd⟩
        exact (hS_prop p hpS).2.2.2 j x hdvd
      have hle := hS_rel.mono hsub hcompl
      linarith
    exact ⟨⟨S, hS_inf, hS_prop⟩, hnot_alm⟩

end Nat

end PaperLib

end
