module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.MvPolynomial.VNumber
public import Mathlib.Order.LiminfLimsup

import PaperLib.Algebra.MvPolynomial.Content
import PaperLib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Initial Degrees, Symbolic Powers, and the Waldschmidt Constant of Squarefree Monomial Ideals

This module develops initial degrees, the Waldschmidt constant, symbolic power decompositions of
squarefree monomial ideals, the Bocci--Cooper--Guardo--Harbourne--Janssen--Nagel--Seceleanu--
Tuyl--Vu (BCGHJNSTV) linear-programming duality theorem for the Waldschmidt constant, and a
concrete `Fin 3` triangle-edge witness:

1. **Initial degree (`MvPolynomial.initialDegree`)**: minimum total degree of a nonzero element of
   an ideal `I : Ideal (MvPolynomial σ R)` (totalized to `0` at `⊥`), with boundary values at `⊥`
   and `⊤`, attainment for nonzero ideals, antitonicity on nonzero ideals, and monomial-exponent
   degree minimization (`IsMonomialIdeal.initialDegree_eq_min_degree`).
2. **Waldschmidt constant (`MvPolynomial.waldschmidtConstant`)**: asymptotic initial degree
   `Filter.liminf (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m) Filter.atTop`,
   with nonnegativity and vanishing at `⊤` and `⊥`.
3. **Coordinate prime symbolic powers and squarefree decomposition**: building on
   `PaperLib.RingTheory.MvPolynomial.VNumber` (`coordVarIdeal_symbolicPow_eq_pow`,
   `IsSquarefreeMonomialIdeal.associatedPrimes_eq_minimalPrimes`, `mem_coordVarIdeal_pow_iff`),
   gives finite-subset degree-sum membership `MvPolynomial.mem_coordVarIdeal_finset_pow_iff`,
   finite coordinate-prime decomposition indexed by `MvPolynomial.minimalPrimeFinsets I`, and
   antitonicity of `waldschmidtConstant` on proper nonzero squarefree monomial ideals.
4. **Waldschmidt--LP duality theorem**: incidence matrices `MvPolynomial.assocPrimeIncidenceMatrix`
   and `MvPolynomial.assocPrimeIncidenceMatrixRat`, convergence of
   `(initialDegree (I.minimalSymbolicPow m) : ℝ) / m` to `waldschmidtConstant I` via rational LP
   strong duality and denominator clearing (`m = q * D + r`), primal `sInf` and dual `sSup`
   characterizations, matrix LP characterization, and direct primal/dual bounding corollaries.
5. **Concrete `Fin 3` witness**:
   `MvPolynomial.edgeTriangleIdeal = (X 0 * X 1, X 1 * X 2, X 0 * X 2)` in `MvPolynomial (Fin 3) ℚ`
   satisfies `waldschmidtConstant edgeTriangleIdeal = 3 / 2`.

## Main declarations

- `MvPolynomial.initialDegree`, `MvPolynomial.initialDegree_def`, `MvPolynomial.initialDegree_bot`,
  `MvPolynomial.initialDegree_top`, `MvPolynomial.initialDegree_le_totalDegree`,
  `MvPolynomial.exists_mem_ne_zero_totalDegree_eq`, `MvPolynomial.initialDegree_antitone`,
  `MvPolynomial.IsMonomialIdeal.initialDegree_eq_min_degree`.
- `MvPolynomial.waldschmidtConstant`, `MvPolynomial.waldschmidtConstant_def`,
  `MvPolynomial.waldschmidtConstant_nonneg`, `MvPolynomial.waldschmidtConstant_top`,
  `MvPolynomial.waldschmidtConstant_bot`.
- `MvPolynomial.mem_coordVarIdeal_finset_pow_iff`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.minimalPrimes_eq_associatedPrimes`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.existsUnique_coordVarIdeal_of_mem_minimalPrimes`,
  `MvPolynomial.minimalPrimeFinsets`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.eq_iInf_minimalPrimeFinsets`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.minimalSymbolicPow_eq_iInf`,
  `MvPolynomial.waldschmidtConstant_antitone`.
- `MvPolynomial.assocPrimeIncidenceMatrix`, `MvPolynomial.assocPrimeIncidenceMatrixRat`,
  `MvPolynomial.tendsto_initialDegree_minimalSymbolicPow_div`,
  `MvPolynomial.exists_rat_primal_dual_optimal_waldschmidtConstant`,
  `MvPolynomial.exists_rat_matrix_primal_dual_optimal_waldschmidtConstant`,
  `MvPolynomial.waldschmidtConstant_eq_sInf_primal`,
  `MvPolynomial.waldschmidtConstant_eq_sSup_dual`,
  `MvPolynomial.waldschmidtConstant_eq_sInf_matrixPrimal`,
  `MvPolynomial.waldschmidtConstant_le_of_primal`,
  `MvPolynomial.le_waldschmidtConstant_of_dual`.
- `MvPolynomial.edgeTriangleIdeal`, `MvPolynomial.waldschmidtConstant_edgeTriangleIdeal`,
  `MvPolynomial.exists_waldschmidtConstant_fin3_witness`.

## References

* Ajay Kumar, Rajiv Kumar, Paramhans Kushwaha, *The Waldschmidt constant of square-free
  principal Borel ideals*, arXiv:2609.32524 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix nonZeroDivisors

namespace MvPolynomial

/-! ### 1. Initial degree of multivariate polynomial ideals -/

section InitialDegree

variable {σ R : Type*} [CommSemiring R]

/-- The initial degree `\alpha(I)` of an ideal `I : Ideal (MvPolynomial σ R)`, defined as the
minimum total degree `f.totalDegree` among nonzero elements `f ∈ I` (and `0` when `I = ⊥`). -/
noncomputable def initialDegree (I : Ideal (MvPolynomial σ R)) : ℕ :=
  sInf {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = d}

/-- Definitional unfolding of `MvPolynomial.initialDegree`. -/
lemma initialDegree_def (I : Ideal (MvPolynomial σ R)) :
    initialDegree I = sInf {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = d} :=
  rfl

/-- The initial degree of the zero ideal `⊥` is `0`. -/
@[simp, grind =]
theorem initialDegree_bot :
    initialDegree (⊥ : Ideal (MvPolynomial σ R)) = 0 := by
  rw [initialDegree_def, Nat.sInf_eq_zero]
  exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, hne, _⟩ ↦
    hne (Ideal.mem_bot.mp hf))

/-- The initial degree of the unit ideal `⊤` is `0`. -/
@[simp, grind =]
theorem initialDegree_top :
    initialDegree (⊤ : Ideal (MvPolynomial σ R)) = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (⊤ : Ideal (MvPolynomial σ R)) ⊥, initialDegree_bot]
  · exact Nat.eq_zero_of_le_zero
      (Nat.sInf_le ⟨1, Submodule.mem_top, one_ne_zero, totalDegree_one⟩)

/-- Every nonzero element `f ∈ I` has total degree at least `initialDegree I`. -/
theorem initialDegree_le_totalDegree {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (hf : f ∈ I) (hne : f ≠ 0) :
    initialDegree I ≤ f.totalDegree :=
  Nat.sInf_le ⟨f, hf, hne, rfl⟩

/-- Every nonzero ideal `I ≠ ⊥` contains a nonzero element `f` attaining `initialDegree I`. -/
theorem exists_mem_ne_zero_totalDegree_eq {I : Ideal (MvPolynomial σ R)} (hne : I ≠ ⊥) :
    ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = initialDegree I := by
  have hne_set : {d : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = d}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (eq_bot_iff.mpr fun f hf ↦ by_contra fun hf0 ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp f.totalDegree) ⟨f, hf, hf0, rfl⟩)
  exact Nat.sInf_mem hne_set

/-- If `J ≠ ⊥` and `J ≤ I`, then `initialDegree I ≤ initialDegree J`. -/
theorem initialDegree_le_of_ne_bot_of_le {J I : Ideal (MvPolynomial σ R)}
    (hJ : J ≠ ⊥) (hJI : J ≤ I) :
    initialDegree I ≤ initialDegree J := by
  obtain ⟨f, hfJ, hf0, hdeg⟩ := exists_mem_ne_zero_totalDegree_eq hJ
  exact hdeg ▸ initialDegree_le_totalDegree (hJI hfJ) hf0

/-- Antitonicity of `initialDegree` on nonzero ideals: if `⊥ < J` and `J ≤ I`, then
`initialDegree I ≤ initialDegree J`. -/
theorem initialDegree_antitone {J I : Ideal (MvPolynomial σ R)}
    (hJ : ⊥ < J) (hJI : J ≤ I) :
    initialDegree I ≤ initialDegree J :=
  initialDegree_le_of_ne_bot_of_le hJ.ne' hJI

private lemma nontrivial_of_ideal_ne_bot {I : Ideal (MvPolynomial σ R)} (hne : I ≠ ⊥) :
    Nontrivial R :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦ hne (Subsingleton.elim I ⊥)

/-- For a nonzero monomial ideal `I`, every monic monomial `monomial e 1 ∈ I` satisfies
`initialDegree I ≤ e.degree`. -/
theorem IsMonomialIdeal.initialDegree_le_degree {I : Ideal (MvPolynomial σ R)}
    (_hI : IsMonomialIdeal I) (hne : I ≠ ⊥) {e : σ →₀ ℕ} (he : monomial e (1 : R) ∈ I) :
    initialDegree I ≤ e.degree := by
  have _ := nontrivial_of_ideal_ne_bot hne
  have hle := initialDegree_le_totalDegree he (monomial_eq_zero.not.mpr (one_ne_zero (α := R)))
  rwa [totalDegree_monomial e (one_ne_zero (α := R))] at hle

/-- For a nonzero monomial ideal `I`, `initialDegree I` is attained by some monic monomial
`monomial e 1 ∈ I`. -/
theorem IsMonomialIdeal.exists_monomial_mem_degree_eq {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    ∃ e : σ →₀ ℕ, monomial e (1 : R) ∈ I ∧ e.degree = initialDegree I := by
  classical
  obtain ⟨f, hfI, hf0, hdeg⟩ := exists_mem_ne_zero_totalDegree_eq hne
  obtain ⟨e, he_supp, he_max⟩ :=
    Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0) Finsupp.degree
  refine ⟨e, hI.mem_iff.mp hfI e he_supp, ?_⟩
  rw [← hdeg, totalDegree, ← he_max]; rfl

/-- For a nonzero monomial ideal `I`, `initialDegree I` equals the minimum `e.degree` over all
monic monomials `monomial e 1 ∈ I`. -/
theorem IsMonomialIdeal.initialDegree_eq_min_degree {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    initialDegree I = sInf {d : ℕ | ∃ e : σ →₀ ℕ, monomial e (1 : R) ∈ I ∧ e.degree = d} := by
  have _ := nontrivial_of_ideal_ne_bot hne
  rw [initialDegree_def]
  congr 1; ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hfI, hf0, rfl⟩
    classical
    obtain ⟨e, he_supp, he_max⟩ :=
      Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0) Finsupp.degree
    exact ⟨e, hI.mem_iff.mp hfI e he_supp, he_max.symm⟩
  · rintro ⟨e, heI, rfl⟩
    exact ⟨monomial e (1 : R), heI, monomial_eq_zero.not.mpr one_ne_zero,
      totalDegree_monomial e one_ne_zero⟩

/-- For a nonzero monomial ideal `I`, `initialDegree I` is the least element of
`Finsupp.degree '' {e : σ →₀ ℕ | monomial e (1 : R) ∈ I}`. -/
theorem IsMonomialIdeal.isLeast_initialDegree {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hne : I ≠ ⊥) :
    IsLeast (Finsupp.degree '' {e : σ →₀ ℕ | monomial e (1 : R) ∈ I}) (initialDegree I) := by
  obtain ⟨e, heI, hdeg⟩ := hI.exists_monomial_mem_degree_eq hne
  exact ⟨⟨e, heI, hdeg⟩, fun _ ⟨e', he'I, he'deg⟩ ↦ he'deg ▸ hI.initialDegree_le_degree hne he'I⟩

end InitialDegree

/-! ### 2. The Waldschmidt constant -/

section WaldschmidtConstant

variable {σ R : Type*}

/-- The Waldschmidt constant `\widehat{\alpha}(I)` of an ideal `I : Ideal (MvPolynomial σ R)`,
defined as `Filter.liminf (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m)
Filter.atTop`. -/
noncomputable def waldschmidtConstant [CommSemiring R] (I : Ideal (MvPolynomial σ R)) : ℝ :=
  Filter.liminf (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m) Filter.atTop

/-- Definitional unfolding of `MvPolynomial.waldschmidtConstant`. -/
lemma waldschmidtConstant_def [CommSemiring R] (I : Ideal (MvPolynomial σ R)) :
    waldschmidtConstant I =
      Filter.liminf (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m)
        Filter.atTop :=
  rfl

/-- The Waldschmidt constant of any ideal `I : Ideal (MvPolynomial σ R)` is nonnegative. -/
theorem waldschmidtConstant_nonneg [CommSemiring R] (I : Ideal (MvPolynomial σ R)) :
    0 ≤ waldschmidtConstant I := by
  rw [waldschmidtConstant_def, Filter.liminf_eq]
  set S : Set ℝ :=
    {a : ℝ | ∀ᶠ m : ℕ in Filter.atTop, a ≤ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m}
  have h0 : (0 : ℝ) ∈ S := Filter.Eventually.of_forall fun m ↦ by positivity
  by_cases hbdd : BddAbove S
  · exact le_csSup hbdd h0
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- The Waldschmidt constant of the unit ideal `⊤` is `0`. -/
@[simp, grind =]
theorem waldschmidtConstant_top [CommSemiring R] :
    waldschmidtConstant (⊤ : Ideal (MvPolynomial σ R)) = 0 := by
  rw [waldschmidtConstant_def]
  have hfun :
      (fun m : ℕ ↦
          (initialDegree ((⊤ : Ideal (MvPolynomial σ R)).minimalSymbolicPow m) : ℝ) / m) =
        fun _ ↦ (0 : ℝ) := by
    ext m; rw [Ideal.minimalSymbolicPow_top, initialDegree_top, Nat.cast_zero, zero_div]
  rw [hfun, Filter.liminf_const]

private lemma coeff_zero_mem_symbolicPow_of_mem_map_C_symbolicPow [CommRing R]
    {p : Ideal R} [hp : p.IsPrime] [(p.map (C : R →+* MvPolynomial σ R)).IsPrime]
    {m : ℕ} {f : MvPolynomial σ R}
    (hf : f ∈ (p.map (C : R →+* MvPolynomial σ R)).symbolicPow m) (α : σ →₀ ℕ) :
    f.coeff α ∈ p.symbolicPow m := by
  classical
  obtain ⟨s, hs, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf
  rw [← Ideal.map_mvPolynomial_C_pow p m] at hsf
  have hex_coeff : ∃ β : σ →₀ ℕ, s.coeff β ∉ p := by
    by_contra hnot; push Not at hnot; exact hs (Ideal.mem_map_mvPolynomial_C_iff.mpr hnot)
  obtain ⟨β, hβ⟩ := hex_coeff
  let S := Localization.AtPrime p
  let maxS := IsLocalRing.maximalIdeal S
  let B := S ⧸ (maxS ^ m)
  let φ : R →+* B := (Ideal.Quotient.mk (maxS ^ m)).comp (algebraMap R S)
  have hs_unit : IsUnit ((s.map φ).coeff β) := by
    rw [coeff_map]
    exact RingHom.isUnit_map (Ideal.Quotient.mk (maxS ^ m))
      (IsLocalization.map_units S (⟨s.coeff β, hβ⟩ : p.primeCompl))
  have hs_nzd : s.map φ ∈ (MvPolynomial σ B)⁰ :=
    mem_nonZeroDivisors_of_coeff_mem_nonZeroDivisors hs_unit.mem_nonZeroDivisors
  have hsf_zero : (s * f).map φ = 0 := by
    ext γ
    rw [coeff_map, AddMonoidAlgebra.coeff_zero, zero_apply]
    have hγ_mem : (s * f).coeff γ ∈ p ^ m := Ideal.mem_map_mvPolynomial_C_iff.mp hsf γ
    have hmap_mem : algebraMap R S ((s * f).coeff γ) ∈ maxS ^ m := by
      change algebraMap R S ((s * f).coeff γ) ∈ IsLocalRing.maximalIdeal S ^ m
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p S, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem (algebraMap R S) hγ_mem
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmap_mem
  rw [map_mul] at hsf_zero
  have hf_zero : f.map φ = 0 :=
    (mem_nonZeroDivisors_iff_right.mp hs_nzd) (f.map φ) (mul_comm (s.map φ) (f.map φ) ▸ hsf_zero)
  have hα_zero : φ (f.coeff α) = 0 := by
    have h := congr_arg (fun q : MvPolynomial σ B ↦ q.coeff α) hf_zero
    simpa [coeff_map] using h
  change (Ideal.Quotient.mk (maxS ^ m)) (algebraMap R S (f.coeff α)) = 0 at hα_zero
  rw [← Ideal.comap_algebraMap_maximalIdeal_pow_eq_symbolicPow p S m]
  exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hα_zero)

private lemma initialDegree_bot_minimalSymbolicPow [CommRing R] (m : ℕ) :
    initialDegree ((⊥ : Ideal (MvPolynomial σ R)).minimalSymbolicPow m) = 0 := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Ideal.minimalSymbolicPow_zero, initialDegree_top]
  · by_cases hbot : (⊥ : Ideal (MvPolynomial σ R)).minimalSymbolicPow m = ⊥
    · rw [hbot, initialDegree_bot]
    · obtain ⟨f, hf, hf0, -⟩ := exists_mem_ne_zero_totalDegree_eq hbot
      obtain ⟨α, hα⟩ := support_nonempty.mpr hf0
      set c : R := f.coeff α
      have hCc_mem : C c ∈ (⊥ : Ideal (MvPolynomial σ R)).minimalSymbolicPow m := by
        rw [Ideal.mem_minimalSymbolicPow_iff]
        rintro ⟨Q, hQ⟩
        have hQ_prime : Q.IsPrime := hQ.isPrime
        obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le
          (I := (⊥ : Ideal R)) (J := Q.comap (C : R →+* MvPolynomial σ R)) bot_le
        have hp_prime : p.IsPrime := hp.isPrime
        have hmap_prime : (p.map (C : R →+* MvPolynomial σ R)).IsPrime :=
          Ideal.isPrime_map_mvPolynomial_C_iff.mpr hp_prime
        have hQ_eq : Q = p.map (C : R →+* MvPolynomial σ R) :=
          le_antisymm (hQ.2 ⟨hmap_prime, bot_le⟩ (Ideal.map_le_iff_le_comap.mpr hpQ))
            (Ideal.map_le_iff_le_comap.mpr hpQ)
        have hfQ : f ∈ (p.map (C : R →+* MvPolynomial σ R)).symbolicPow m := by
          have hf' := Ideal.mem_minimalSymbolicPow_iff.mp hf ⟨Q, hQ⟩
          subst hQ_eq; exact hf'
        obtain ⟨t, ht, htc⟩ := Ideal.mem_symbolicPow_iff.mp
          (coeff_zero_mem_symbolicPow_of_mem_map_C_symbolicPow hfQ α)
        have hCt_not : C t ∉ p.map (C : R →+* MvPolynomial σ R) := fun hmem ↦ by
          have h0 := Ideal.mem_map_mvPolynomial_C_iff.mp hmem 0
          rw [coeff_C, ite_eq_left rfl] at h0
          exact ht h0
        have hCtc_mem : C t * C c ∈ (p.map (C : R →+* MvPolynomial σ R)) ^ m := by
          rw [← map_mul, ← Ideal.map_mvPolynomial_C_pow p m]
          exact Ideal.mem_map_of_mem C htc
        subst hQ_eq
        exact Ideal.mem_symbolicPow_iff.mpr ⟨C t, hCt_not, hCtc_mem⟩
      exact Nat.eq_zero_of_le_zero ((totalDegree_C c) ▸
        initialDegree_le_totalDegree hCc_mem (C_ne_zero.mpr (mem_support_iff.mp hα)))

/-- Over any commutative ring `R`, the Waldschmidt constant of the zero ideal `⊥` is `0`. -/
@[simp, grind =]
theorem waldschmidtConstant_bot [CommRing R] :
    waldschmidtConstant (⊥ : Ideal (MvPolynomial σ R)) = 0 := by
  rw [waldschmidtConstant_def]
  have hfun :
      (fun m : ℕ ↦
          (initialDegree ((⊥ : Ideal (MvPolynomial σ R)).minimalSymbolicPow m) : ℝ) / m) =
        fun _ ↦ (0 : ℝ) := by
    ext m; rw [initialDegree_bot_minimalSymbolicPow, Nat.cast_zero, zero_div]
  rw [hfun, Filter.liminf_const]

end WaldschmidtConstant

/-! ### 3. Coordinate prime symbolic powers and squarefree decomposition -/

section CoordVarSymbolicPower

/-- Membership in the `m`-th power `(coordVarIdeal R (C : Set σ)) ^ m` of a finite coordinate
prime ideal: `f ∈ (coordVarIdeal R C) ^ m` iff `m ≤ ∑ v ∈ C, e v` for every `e ∈ f.support`. -/
theorem mem_coordVarIdeal_finset_pow_iff {σ R : Type*} [CommSemiring R] {C : Finset σ} {m : ℕ}
    {f : MvPolynomial σ R} :
    f ∈ (coordVarIdeal R (C : Set σ)) ^ m ↔ ∀ e ∈ f.support, m ≤ ∑ v ∈ C, e v := by
  classical
  rw [mem_coordVarIdeal_pow_iff]
  refine forall₂_congr fun e _ ↦ ?_
  have hsum : coordVarDeg (C : Set σ) e = ∑ v ∈ C, e v := by
    rw [coordVarDeg_eq_sum_filter]
    calc ∑ v ∈ e.support with v ∈ (C : Set σ), e v
        = ∑ v ∈ e.support ∩ C, e v := by
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v; simp
      _ = ∑ v ∈ C, e v :=
            Finset.sum_subset Finset.inter_subset_right fun v hvC hvn ↦
              Finsupp.notMem_support_iff.mp fun hve ↦ hvn (Finset.mem_inter.mpr ⟨hve, hvC⟩)
  rw [hsum]

private lemma mem_coordVarIdeal_X_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set σ} {v : σ} :
    (X v : MvPolynomial σ R) ∈ coordVarIdeal R S ↔ v ∈ S := by
  classical
  rw [mem_coordVarIdeal_iff]
  refine ⟨fun h ↦ ?_, fun hv e he ↦ ?_⟩
  · obtain ⟨u, huS, huv⟩ := h (Finsupp.single v 1)
      (by rw [X, support_monomial, ite_eq_right one_ne_zero]; simp)
    rcases eq_or_ne u v with rfl | huv_eq
    · exact huS
    · exact False.elim (huv (Finsupp.single_eq_of_ne huv_eq))
  · have he_eq : e = Finsupp.single v 1 := Finset.mem_singleton.mp (support_monomial_subset he)
    subst he_eq
    exact ⟨v, hv, by simp⟩

private lemma coordVarIdeal_inj_finset {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {C₁ C₂ : Finset σ} (h : coordVarIdeal R (C₁ : Set σ) = coordVarIdeal R (C₂ : Set σ)) :
    C₁ = C₂ := by
  ext v
  rw [← Finset.mem_coe, ← Finset.mem_coe, ← mem_coordVarIdeal_X_iff (R := R), h,
    mem_coordVarIdeal_X_iff]

end CoordVarSymbolicPower

section SquarefreeDecomposition

variable {V K : Type*} [Field K] [Finite V]

/-- Over `[Field K] [Finite V]`, `I.minimalPrimes = I.associatedPrimes` for any squarefree
monomial ideal `I`. -/
theorem IsSquarefreeMonomialIdeal.minimalPrimes_eq_associatedPrimes
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) :
    I.minimalPrimes = I.associatedPrimes :=
  hI.associatedPrimes_eq_minimalPrimes.symm

/-- Over `[Field K] [Finite V]`, every minimal prime `P ∈ I.minimalPrimes` of a squarefree monomial
ideal `I` equals `coordVarIdeal K (C : Set V)` for a unique `C : Finset V`. -/
theorem IsSquarefreeMonomialIdeal.existsUnique_coordVarIdeal_of_mem_minimalPrimes
    {I P : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hP : P ∈ I.minimalPrimes) :
    ∃! C : Finset V, P = coordVarIdeal K (C : Set V) := by
  have hP_assoc : P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, hI.associatedPrimes_eq_minimalPrimes]
    exact hP
  have hP_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime hP_assoc
  set T : Set V := {v : V | X v ∈ P}
  refine ⟨T.toFinite.toFinset, ?_, fun C' hC' ↦ ?_⟩
  · dsimp only
    rw [Set.Finite.coe_toFinset]
    exact hP_eq
  · apply coordVarIdeal_inj_finset (R := K)
    rw [← hC', Set.Finite.coe_toFinset]
    exact hP_eq

/-- The finite set of variable subsets `C : Finset V` whose coordinate prime ideal
`coordVarIdeal K (C : Set V)` is a minimal prime over `I`. -/
noncomputable def minimalPrimeFinsets (I : Ideal (MvPolynomial V K)) : Finset (Finset V) := by
  classical
  exact (Set.toFinite {C : Finset V | coordVarIdeal K (C : Set V) ∈ I.minimalPrimes}).toFinset

/-- Definitional unfolding of `MvPolynomial.minimalPrimeFinsets`. -/
lemma minimalPrimeFinsets_def (I : Ideal (MvPolynomial V K)) :
    minimalPrimeFinsets I =
      (Set.toFinite {C : Finset V | coordVarIdeal K (C : Set V) ∈ I.minimalPrimes}).toFinset :=
  rfl

/-- Membership characterization of `MvPolynomial.minimalPrimeFinsets I`:
`C ∈ minimalPrimeFinsets I ↔ coordVarIdeal K (C : Set V) ∈ I.minimalPrimes`. -/
@[simp, grind =]
theorem mem_minimalPrimeFinsets_iff {I : Ideal (MvPolynomial V K)} {C : Finset V} :
    C ∈ minimalPrimeFinsets I ↔ coordVarIdeal K (C : Set V) ∈ I.minimalPrimes := by
  rw [minimalPrimeFinsets_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma IsSquarefreeMonomialIdeal.nonempty_of_mem_minimalPrimeFinsets
    {I : Ideal (MvPolynomial V K)} (hbot : I ≠ ⊥) {C : Finset V}
    (hC : C ∈ minimalPrimeFinsets I) :
    C.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  have hmem := mem_minimalPrimeFinsets_iff.mp hC
  rw [Finset.coe_empty, coordVarIdeal_empty] at hmem
  exact hbot (le_bot_iff.mp hmem.le)

/-- Every squarefree monomial ideal `I` over `[Field K] [Finite V]` equals the intersection of
`coordVarIdeal K (C : Set V)` over `C ∈ minimalPrimeFinsets I`. -/
theorem IsSquarefreeMonomialIdeal.eq_iInf_minimalPrimeFinsets
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) :
    I = ⨅ C ∈ minimalPrimeFinsets I, coordVarIdeal K (C : Set V) := by
  have hrad : I = sInf I.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, hI.isRadical.radical]
  conv_lhs => rw [hrad]
  refine le_antisymm (le_iInf₂ fun C hC ↦ sInf_le (mem_minimalPrimeFinsets_iff.mp hC))
    (le_sInf fun P hP ↦ ?_)
  obtain ⟨C, rfl, -⟩ := hI.existsUnique_coordVarIdeal_of_mem_minimalPrimes hP
  exact iInf_le_of_le C (iInf_le (fun _ ↦ coordVarIdeal K (C : Set V))
    (mem_minimalPrimeFinsets_iff.mpr hP))

private lemma symbolicPow_eq_of_eq {A : Type*} [CommSemiring A] {P Q : Ideal A}
    [P.IsPrime] [Q.IsPrime] (h : P = Q) (m : ℕ) :
    P.symbolicPow m = Q.symbolicPow m := by
  subst h; rfl

/-- Every minimal-prime symbolic power `I.minimalSymbolicPow m` of a squarefree monomial ideal `I`
over `[Field K] [Finite V]` equals `⨅ C ∈ minimalPrimeFinsets I, (coordVarIdeal K (C : Set V)) ^ m`.
-/
theorem IsSquarefreeMonomialIdeal.minimalSymbolicPow_eq_iInf
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (m : ℕ) :
    I.minimalSymbolicPow m = ⨅ C ∈ minimalPrimeFinsets I, (coordVarIdeal K (C : Set V)) ^ m := by
  rw [Ideal.minimalSymbolicPow_def]
  refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf fun p ↦ ?_)
  · have hP : coordVarIdeal K (C : Set V) ∈ I.minimalPrimes := mem_minimalPrimeFinsets_iff.mp hC
    calc ⨅ p : I.minimalPrimes, p.val.symbolicPow m
        ≤ (coordVarIdeal K (C : Set V)).symbolicPow m :=
          iInf_le (fun p : I.minimalPrimes ↦ p.val.symbolicPow m) ⟨coordVarIdeal K (C : Set V), hP⟩
      _ = (coordVarIdeal K (C : Set V)) ^ m :=
          coordVarIdeal_symbolicPow_eq_pow (R := K) (C : Set V) m
  · obtain ⟨C, hC_eq, -⟩ := hI.existsUnique_coordVarIdeal_of_mem_minimalPrimes p.property
    calc ⨅ C' ∈ minimalPrimeFinsets I, (coordVarIdeal K (C' : Set V)) ^ m
        ≤ (coordVarIdeal K (C : Set V)) ^ m := iInf_le_of_le C
          (iInf_le (fun _ ↦ (coordVarIdeal K (C : Set V)) ^ m)
            (mem_minimalPrimeFinsets_iff.mpr (hC_eq ▸ p.property)))
      _ = (coordVarIdeal K (C : Set V)).symbolicPow m :=
          (coordVarIdeal_symbolicPow_eq_pow (R := K) (C : Set V) m).symm
      _ = p.val.symbolicPow m := symbolicPow_eq_of_eq hC_eq.symm m

omit [Finite V] in
private lemma IsSquarefreeMonomialIdeal.minimalSymbolicPow_ne_bot
    {I : Ideal (MvPolynomial V K)} (hbot : I ≠ ⊥) (m : ℕ) :
    I.minimalSymbolicPow m ≠ ⊥ := by
  obtain ⟨f, hfI, hf0, -⟩ := exists_mem_ne_zero_totalDegree_eq hbot
  intro hbot_m
  have hmem := Ideal.pow_le_minimalSymbolicPow I m (Ideal.pow_mem_pow hfI m)
  rw [hbot_m, Ideal.mem_bot] at hmem
  exact pow_ne_zero m hf0 hmem

private lemma IsSquarefreeMonomialIdeal.minimalSymbolicPow_mono
    {J I : Ideal (MvPolynomial V K)} (hJ : IsSquarefreeMonomialIdeal J)
    (hI : IsSquarefreeMonomialIdeal I) (hJI : J ≤ I) (m : ℕ) :
    J.minimalSymbolicPow m ≤ I.minimalSymbolicPow m := by
  rw [hJ.minimalSymbolicPow_eq_iInf, hI.minimalSymbolicPow_eq_iInf]
  refine le_iInf₂ fun C hC ↦ ?_
  obtain ⟨P, hPJ, hPC⟩ := Ideal.exists_minimalPrimes_le
    (hJI.trans (mem_minimalPrimeFinsets_iff.mp hC).le)
  obtain ⟨C', rfl, -⟩ := hJ.existsUnique_coordVarIdeal_of_mem_minimalPrimes hPJ
  exact (iInf_le_of_le C' (iInf_le (fun _ ↦ (coordVarIdeal K (C' : Set V)) ^ m)
    (mem_minimalPrimeFinsets_iff.mpr hPJ))).trans (Ideal.pow_right_mono hPC m)

/-- Antitonicity of the Waldschmidt constant on proper nonzero squarefree monomial ideals: if
`J ≤ I` with `J ≠ ⊥` and `I ≠ ⊤`, then `waldschmidtConstant I ≤ waldschmidtConstant J`. -/
theorem waldschmidtConstant_antitone {J I : Ideal (MvPolynomial V K)}
    (hJ : IsSquarefreeMonomialIdeal J) (hI : IsSquarefreeMonomialIdeal I)
    (hJbot : J ≠ ⊥) (_hItop : I ≠ ⊤) (hJI : J ≤ I) :
    waldschmidtConstant I ≤ waldschmidtConstant J := by
  rw [waldschmidtConstant_def, waldschmidtConstant_def]
  have hle : ∀ m : ℕ,
      (initialDegree (I.minimalSymbolicPow m) : ℝ) / m ≤
        (initialDegree (J.minimalSymbolicPow m) : ℝ) / m := fun m ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (initialDegree_le_of_ne_bot_of_le
      (IsSquarefreeMonomialIdeal.minimalSymbolicPow_ne_bot hJbot m)
      (hJ.minimalSymbolicPow_mono hI hJI m))) (Nat.cast_nonneg m)
  have hlb_I : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m) :=
    ⟨(0 : ℝ), Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ by change 0 ≤ _; positivity⟩⟩
  obtain ⟨g, hgJ, hg0, -⟩ := exists_mem_ne_zero_totalDegree_eq hJbot
  have hub_J : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun m : ℕ ↦ (initialDegree (J.minimalSymbolicPow m) : ℝ) / m) := by
    refine ⟨(g.totalDegree : ℝ), Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hdeg_le : initialDegree (J.minimalSymbolicPow m) ≤ m * g.totalDegree :=
      (initialDegree_le_totalDegree (Ideal.pow_le_minimalSymbolicPow J m (Ideal.pow_mem_pow hgJ m))
        (pow_ne_zero m hg0)).trans (totalDegree_pow g m)
    change (initialDegree (J.minimalSymbolicPow m) : ℝ) / m ≤ g.totalDegree
    rw [div_le_iff₀ hm_pos]
    calc (initialDegree (J.minimalSymbolicPow m) : ℝ)
        ≤ ((m * g.totalDegree : ℕ) : ℝ) := Nat.cast_le.mpr hdeg_le
      _ = (g.totalDegree : ℝ) * m := by push_cast; ring
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall hle) hlb_I hub_J.isCoboundedUnder_ge

end SquarefreeDecomposition

/-! ### 4. The Waldschmidt--LP duality theorem -/

section WaldschmidtLPDuality

/-- Real incidence matrix `A : Matrix (Fin t) V ℝ` of a family `C : Fin t → Finset V` of variable
subsets, with entry `1` if `v ∈ C i` and `0` otherwise. -/
noncomputable def assocPrimeIncidenceMatrix {t : ℕ} {V : Type*} (C : Fin t → Finset V) :
    Matrix (Fin t) V ℝ := by
  classical
  exact Matrix.of fun i v ↦ if v ∈ C i then (1 : ℝ) else 0

/-- Definitional unfolding of `MvPolynomial.assocPrimeIncidenceMatrix`. -/
lemma assocPrimeIncidenceMatrix_def {t : ℕ} {V : Type*} (C : Fin t → Finset V) :
    assocPrimeIncidenceMatrix C = by
      classical
      exact Matrix.of fun i v ↦ if v ∈ C i then (1 : ℝ) else 0 :=
  rfl

/-- Entry evaluation for `MvPolynomial.assocPrimeIncidenceMatrix`. -/
@[simp, grind =]
theorem assocPrimeIncidenceMatrix_apply {t : ℕ} {V : Type*} [DecidableEq V]
    (C : Fin t → Finset V) (i : Fin t) (v : V) :
    assocPrimeIncidenceMatrix C i v = if v ∈ C i then (1 : ℝ) else 0 := by
  classical
  simp [assocPrimeIncidenceMatrix]

/-- Rational incidence matrix `A : Matrix (Fin t) V ℚ` of a family `C : Fin t → Finset V` of
variable subsets, with entry `1` if `v ∈ C i` and `0` otherwise. -/
noncomputable def assocPrimeIncidenceMatrixRat {t : ℕ} {V : Type*} (C : Fin t → Finset V) :
    Matrix (Fin t) V ℚ := by
  classical
  exact Matrix.of fun i v ↦ if v ∈ C i then (1 : ℚ) else 0

/-- Definitional unfolding of `MvPolynomial.assocPrimeIncidenceMatrixRat`. -/
lemma assocPrimeIncidenceMatrixRat_def {t : ℕ} {V : Type*} (C : Fin t → Finset V) :
    assocPrimeIncidenceMatrixRat C = by
      classical
      exact Matrix.of fun i v ↦ if v ∈ C i then (1 : ℚ) else 0 :=
  rfl

/-- Entry evaluation for `MvPolynomial.assocPrimeIncidenceMatrixRat`. -/
@[simp, grind =]
theorem assocPrimeIncidenceMatrixRat_apply {t : ℕ} {V : Type*} [DecidableEq V]
    (C : Fin t → Finset V) (i : Fin t) (v : V) :
    assocPrimeIncidenceMatrixRat C i v = if v ∈ C i then (1 : ℚ) else 0 := by
  classical
  simp [assocPrimeIncidenceMatrixRat]

section DualityProofs

variable {V K : Type*} [Field K]

private lemma IsSquarefreeMonomialIdeal.monomial_mem_minimalSymbolicPow_iff [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (m : ℕ) (e : V →₀ ℕ) :
    monomial e (1 : K) ∈ I.minimalSymbolicPow m ↔
      ∀ C ∈ minimalPrimeFinsets I, m ≤ ∑ v ∈ C, e v := by
  classical
  rw [hI.minimalSymbolicPow_eq_iInf, Ideal.mem_iInf]
  refine forall_congr' fun C ↦ ?_
  rw [Ideal.mem_iInf]
  refine forall_congr' fun _ ↦ ?_
  rw [mem_coordVarIdeal_finset_pow_iff, support_monomial, ite_eq_right one_ne_zero]
  simp

private lemma finsupp_degree_eq_fintype_sum [Fintype V] (e : V →₀ ℕ) :
    e.degree = ∑ v : V, e v :=
  Finset.sum_subset (Finset.subset_univ _) fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv

private lemma IsSquarefreeMonomialIdeal.initialDegree_minimalSymbolicPow_le_of_forall_le
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (hbot : I ≠ ⊥)
    [Fintype V] (m : ℕ) (e : V → ℕ) (he : ∀ C ∈ minimalPrimeFinsets I, m ≤ ∑ v ∈ C, e v) :
    initialDegree (I.minimalSymbolicPow m) ≤ ∑ v : V, e v := by
  let e' : V →₀ ℕ := Finsupp.equivFunOnFinite.symm e
  have he'_mem : monomial e' (1 : K) ∈ I.minimalSymbolicPow m := by
    rw [hI.monomial_mem_minimalSymbolicPow_iff]
    intro C hC; simpa [e'] using he C hC
  have hdeg : e'.degree = ∑ v : V, e v := by rw [finsupp_degree_eq_fintype_sum]; simp [e']
  exact hdeg ▸ (hI.isMonomialIdeal_minimalSymbolicPow m).initialDegree_le_degree
    (IsSquarefreeMonomialIdeal.minimalSymbolicPow_ne_bot hbot m) he'_mem

private lemma IsSquarefreeMonomialIdeal.exists_nat_initialDegree_minimalSymbolicPow
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (hbot : I ≠ ⊥)
    [Fintype V] (m : ℕ) :
    ∃ e : V → ℕ, (∀ C ∈ minimalPrimeFinsets I, m ≤ ∑ v ∈ C, e v) ∧
      ∑ v : V, e v = initialDegree (I.minimalSymbolicPow m) := by
  obtain ⟨e', he'_mem, hdeg⟩ :=
    (hI.isMonomialIdeal_minimalSymbolicPow m).exists_monomial_mem_degree_eq
      (IsSquarefreeMonomialIdeal.minimalSymbolicPow_ne_bot hbot m)
  rw [hI.monomial_mem_minimalSymbolicPow_iff] at he'_mem
  exact ⟨fun v ↦ e' v, he'_mem, (finsupp_degree_eq_fintype_sum e').symm.trans hdeg⟩

private lemma waldschmidt_weak_duality [Fintype V] [DecidableEq V]
    (I : Ideal (MvPolynomial V K))
    {y : V → ℝ} (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v)
    {z : Finset V → ℝ} (hz0 : ∀ C, 0 ≤ z C)
    (hz1 : ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1) :
    ∑ C ∈ minimalPrimeFinsets I, z C ≤ ∑ v : V, y v := by
  calc ∑ C ∈ minimalPrimeFinsets I, z C
      = ∑ C ∈ minimalPrimeFinsets I, z C * 1 := by simp
    _ ≤ ∑ C ∈ minimalPrimeFinsets I, z C * ∑ v ∈ C, y v :=
      Finset.sum_le_sum fun C hC ↦ mul_le_mul_of_nonneg_left (hy1 C hC) (hz0 C)
    _ = ∑ C ∈ minimalPrimeFinsets I, ∑ v : V, (if v ∈ C then z C * y v else 0) :=
      Finset.sum_congr rfl fun C _ ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    _ = ∑ v : V, ∑ C ∈ minimalPrimeFinsets I, (if v ∈ C then z C * y v else 0) :=
      Finset.sum_comm
    _ = ∑ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) * y v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [Finset.sum_mul, ← Finset.sum_filter]
    _ ≤ ∑ v : V, 1 * y v :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hz1 v) (hy0 v)
    _ = ∑ v : V, y v := by simp

private lemma IsSquarefreeMonomialIdeal.waldschmidt_lower_bound [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (hbot : I ≠ ⊥)
    [DecidableEq V] {z : Finset V → ℝ} (hz0 : ∀ C, 0 ≤ z C)
    (hz1 : ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∑ C ∈ minimalPrimeFinsets I, z C ≤ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m := by
  have _ := Fintype.ofFinite V
  obtain ⟨e, he_mem, he_sum⟩ := hI.exists_nat_initialDegree_minimalSymbolicPow hbot m
  let y : V → ℝ := fun v ↦ (e v : ℝ) / m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hy1 : ∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v := fun C hC ↦ by
    have hsum : ∑ v ∈ C, y v = ((∑ v ∈ C, e v : ℕ) : ℝ) / m := by simp [y, Finset.sum_div]
    rw [hsum, le_div_iff₀ hm_pos, one_mul]
    exact Nat.cast_le.mpr (he_mem C hC)
  have hy_sum : ∑ v : V, y v = (initialDegree (I.minimalSymbolicPow m) : ℝ) / m := by
    simp only [y, ← Finset.sum_div, ← Nat.cast_sum, he_sum]
  exact (waldschmidt_weak_duality I (fun _ ↦ by positivity) hy1 hz0 hz1).trans_eq hy_sum

private lemma exists_waldschmidt_lp_rat_witness
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (hbot : I ≠ ⊥)
    [Fintype V] [DecidableEq V] :
    ∃ (y : V → ℚ) (z : Finset V → ℚ),
      (∀ v, 0 ≤ y v) ∧
      (∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v) ∧
      (∀ C, 0 ≤ z C) ∧
      (∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1) ∧
      Filter.Tendsto (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m)
        Filter.atTop (nhds ((∑ v : V, y v : ℚ) : ℝ)) ∧
      ((∑ v : V, y v : ℚ) : ℝ) = waldschmidtConstant I ∧
      ((∑ C ∈ minimalPrimeFinsets I, z C : ℚ) : ℝ) = waldschmidtConstant I := by
  let t : ℕ := (minimalPrimeFinsets I).card
  let eFin : minimalPrimeFinsets I ≃ Fin t := (minimalPrimeFinsets I).equivFin
  let C_enum : Fin t → Finset V := fun i ↦ (eFin.symm i).val
  let A : Matrix (Fin t) V ℚ := assocPrimeIncidenceMatrixRat C_enum
  have hmulVec_primal : ∀ (y : V → ℚ) (i : Fin t), (A *ᵥ y) i = ∑ v ∈ C_enum i, y v :=
    fun y i ↦ by simp [A, Matrix.mulVec, dotProduct, assocPrimeIncidenceMatrixRat_apply]
  have hmulVec_dual : ∀ (z : Fin t → ℚ) (v : V),
      (Aᵀ *ᵥ z) v = ∑ i : Fin t with v ∈ C_enum i, z i := fun z v ↦ by
    simp [A, Matrix.mulVec, dotProduct, assocPrimeIncidenceMatrixRat_apply, Finset.sum_filter,
      mul_comm]
  have hP : ∃ y : V → ℚ, LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y := by
    refine ⟨fun _ ↦ 1, fun i ↦ ?_, fun _ ↦ zero_le_one⟩
    rw [hmulVec_primal]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr
      (IsSquarefreeMonomialIdeal.nonempty_of_mem_minimalPrimeFinsets hbot (eFin.symm i).property))
  have hbdd : BddBelow (((fun _ : V ↦ (1 : ℚ)) ⬝ᵥ ·) ''
      {y : V → ℚ | LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y}) :=
    ⟨0, by
      rintro _ ⟨y, hy, rfl⟩
      exact Finset.sum_nonneg fun v _ ↦ mul_nonneg zero_le_one (hy.nonneg v)⟩
  obtain ⟨y_opt, z_opt, hy_opt, hz_opt, hEq_opt⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
  let zℚ : Finset V → ℚ := fun C ↦
    if hC : C ∈ minimalPrimeFinsets I then z_opt (eFin ⟨C, hC⟩) else 0
  have hyℚ0 : ∀ v, 0 ≤ y_opt v := hy_opt.isIneqPrimalFeasible.nonneg
  have hyℚ1 : ∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y_opt v := fun C hC ↦ by
    let i : Fin t := eFin ⟨C, hC⟩
    have hi_le : (1 : ℚ) ≤ (A *ᵥ y_opt) i := hy_opt.isIneqPrimalFeasible.le_mulVec i
    rw [hmulVec_primal] at hi_le
    simpa [C_enum, i] using hi_le
  have hzℚ0 : ∀ C, 0 ≤ zℚ C := fun C ↦ by
    dsimp [zℚ]; split_ifs
    · exact hz_opt.isIneqDualFeasible.nonneg _
    · exact le_rfl
  have hzℚ1 : ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, zℚ C) ≤ 1 := fun v ↦ by
    have hsum_eq : (∑ C ∈ minimalPrimeFinsets I with v ∈ C, zℚ C) =
        ∑ i : Fin t with v ∈ C_enum i, z_opt i := by
      refine Finset.sum_bij (fun C hC ↦ eFin ⟨C, (Finset.mem_filter.mp hC).1⟩)
        (fun C hC ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [C_enum] using (Finset.mem_filter.mp hC).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (eFin.injective h))
        (fun i hi ↦ ⟨C_enum i, Finset.mem_filter.mpr
          ⟨(eFin.symm i).property, (Finset.mem_filter.mp hi).2⟩, by simp [C_enum]⟩)
        (fun C hC ↦ dite_eq_left (Finset.mem_filter.mp hC).1)
    rw [hsum_eq, ← hmulVec_dual]
    exact hz_opt.isIneqDualFeasible.le v
  have hEqℚ : ∑ C ∈ minimalPrimeFinsets I, zℚ C = ∑ v : V, y_opt v := by
    have hsum_z : ∑ C ∈ minimalPrimeFinsets I, zℚ C = ∑ i : Fin t, z_opt i := by
      refine Finset.sum_bij (fun C hC ↦ eFin ⟨C, hC⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (eFin.injective h))
        (fun i _ ↦ ⟨(eFin.symm i).val, (eFin.symm i).property, by simp⟩)
            (fun C hC ↦ dite_eq_left hC)
    have hEq_sum : (∑ i : Fin t, z_opt i) = ∑ v : V, y_opt v := by
      simpa [dotProduct] using hEq_opt.symm
    exact hsum_z.trans hEq_sum
  let yℝ : V → ℝ := fun v ↦ ((y_opt v : ℚ) : ℝ)
  let zℝ : Finset V → ℝ := fun C ↦ ((zℚ C : ℚ) : ℝ)
  let D : ℕ := ∏ v : V, (y_opt v).den
  have hD_pos : 0 < D := Finset.prod_pos fun v _ ↦ (y_opt v).pos
  let d : V → ℕ := fun v ↦ (y_opt v).num.toNat * ∏ u ∈ Finset.univ.erase v, (y_opt u).den
  have hd_cast : ∀ v : V, (d v : ℚ) = (D : ℚ) * y_opt v := fun v ↦ by
    have hnum : ((y_opt v).num.toNat : ℚ) = (y_opt v).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hyℚ0 v))
    have hD_split : (D : ℚ) =
        (y_opt v).den * (∏ u ∈ Finset.univ.erase v, (y_opt u).den : ℕ) := by
      exact_mod_cast (Finset.mul_prod_erase Finset.univ
        (fun u : V ↦ (y_opt u).den) (Finset.mem_univ v)).symm
    rw [Nat.cast_mul, hnum, hD_split, ← Rat.mul_den_eq_num (y_opt v)]; ring
  have hyℝ0 : ∀ v, 0 ≤ yℝ v := fun v ↦ Rat.cast_nonneg.mpr (hyℚ0 v)
  have hzℝ0 : ∀ C, 0 ≤ zℝ C := fun C ↦ Rat.cast_nonneg.mpr (hzℚ0 C)
  have hzℝ1 : ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, zℝ C) ≤ 1 := fun v ↦ by
    simpa [zℝ] using (Rat.cast_le (K := ℝ)).mpr (hzℚ1 v)
  have hEqℝ : ∑ C ∈ minimalPrimeFinsets I, zℝ C = ∑ v : V, yℝ v := by
    simpa [yℝ, zℝ] using congrArg (Rat.cast : ℚ → ℝ) hEqℚ
  have hub : ∀ m : ℕ, 1 ≤ m →
      (initialDegree (I.minimalSymbolicPow m) : ℝ) / m ≤
        (∑ v : V, yℝ v) + (D : ℝ) * (∑ v : V, yℝ v) / m := fun m hm ↦ by
    let q : ℕ := m / D
    let e : V → ℕ := fun v ↦ (q + 1) * d v
    have he_mem : ∀ C ∈ minimalPrimeFinsets I, m ≤ ∑ v ∈ C, e v := fun C hC ↦ by
      have hC_sum : D ≤ ∑ v ∈ C, d v := Nat.cast_le (α := ℚ).mp (by
        calc (D : ℚ) = (D : ℚ) * 1 := (mul_one _).symm
          _ ≤ (D : ℚ) * ∑ v ∈ C, y_opt v :=
            mul_le_mul_of_nonneg_left (hyℚ1 C hC) (Nat.cast_nonneg D)
          _ = ∑ v ∈ C, (D : ℚ) * y_opt v := Finset.mul_sum _ _ _
          _ = ∑ v ∈ C, (d v : ℚ) := Finset.sum_congr rfl fun v _ ↦ (hd_cast v).symm
          _ = ((∑ v ∈ C, d v : ℕ) : ℚ) := by push_cast; rfl)
      have hm_lt : m < (q + 1) * D := by rw [mul_comm]; exact Nat.lt_mul_div_succ m hD_pos
      calc m ≤ (q + 1) * D := hm_lt.le
        _ ≤ (q + 1) * ∑ v ∈ C, d v := Nat.mul_le_mul_left (q + 1) hC_sum
        _ = ∑ v ∈ C, (q + 1) * d v := Finset.mul_sum _ _ _
    have hd_total : ((∑ v : V, d v : ℕ) : ℝ) = (D : ℝ) * ∑ v : V, yℝ v := by
      have hq_eq : ((∑ v : V, d v : ℕ) : ℚ) = (D : ℚ) * ∑ v : V, y_opt v := by
        rw [Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ hd_cast v
      simpa [yℝ] using congr_arg (Rat.cast : ℚ → ℝ) hq_eq
    have hsum_e : ((∑ v : V, e v : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) * ((D : ℝ) * ∑ v : V, yℝ v) := by
      rw [← Finset.mul_sum, Nat.cast_mul, hd_total]
    have hqD_le : ((q + 1 : ℕ) : ℝ) * (D : ℝ) ≤ (m : ℝ) + (D : ℝ) := by
      exact_mod_cast (by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self m D) D :
        (q + 1) * D ≤ m + D)
    have hy_nonneg : 0 ≤ ∑ v : V, yℝ v := Finset.sum_nonneg fun v _ ↦ hyℝ0 v
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hm_pos]
    calc (initialDegree (I.minimalSymbolicPow m) : ℝ)
        ≤ ((∑ v : V, e v : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hI.initialDegree_minimalSymbolicPow_le_of_forall_le hbot m e he_mem)
      _ = (((q + 1 : ℕ) : ℝ) * (D : ℝ)) * (∑ v : V, yℝ v) := by rw [hsum_e]; ring
      _ ≤ ((m : ℝ) + (D : ℝ)) * (∑ v : V, yℝ v) := mul_le_mul_of_nonneg_right hqD_le hy_nonneg
      _ = ((∑ v : V, yℝ v) + (D : ℝ) * (∑ v : V, yℝ v) / m) * m := by field_simp [hm_pos.ne']
  set L : ℝ := ∑ v : V, yℝ v
  have hL_eq : ((∑ v : V, y_opt v : ℚ) : ℝ) = L := by simp [L, yℝ]
  have htend : Filter.Tendsto (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m)
      Filter.atTop (nhds L) := by
    have hupper : Filter.Tendsto (fun m : ℕ ↦ L + (D : ℝ) * L / m) Filter.atTop (nhds L) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦
        hEqℝ ▸ hI.waldschmidt_lower_bound hbot hzℝ0 hzℝ1 hm⟩)
      (Filter.eventually_atTop.mpr ⟨1, hub⟩)
  have hW : waldschmidtConstant I = L := by rw [waldschmidtConstant_def, htend.liminf_eq]
  exact ⟨y_opt, zℚ, hyℚ0, hyℚ1, hzℚ0, hzℚ1, hL_eq.symm ▸ htend,
    hL_eq.trans hW.symm, by rw [hEqℚ, hL_eq, hW]⟩

private lemma exists_waldschmidt_lp_witness
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) (hbot : I ≠ ⊥)
    [Fintype V] [DecidableEq V] :
    ∃ (y : V → ℝ) (z : Finset V → ℝ),
      (∀ v, 0 ≤ y v) ∧
      (∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v) ∧
      (∀ C, 0 ≤ z C) ∧
      (∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1) ∧
      Filter.Tendsto (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m)
        Filter.atTop (nhds (∑ v : V, y v)) ∧
      ∑ v : V, y v = waldschmidtConstant I ∧
      ∑ C ∈ minimalPrimeFinsets I, z C = waldschmidtConstant I := by
  obtain ⟨y, z, hy0, hy1, hz0, hz1, htend, hyW, hzW⟩ := exists_waldschmidt_lp_rat_witness hI hbot
  refine ⟨fun v ↦ (y v : ℝ), fun C ↦ (z C : ℝ),
    fun v ↦ Rat.cast_nonneg.mpr (hy0 v),
    fun C hC ↦ by simpa using (Rat.cast_le (K := ℝ)).mpr (hy1 C hC),
    fun C ↦ Rat.cast_nonneg.mpr (hz0 C),
    fun v ↦ by simpa using (Rat.cast_le (K := ℝ)).mpr (hz1 v),
    by simpa using htend, by simpa using hyW, by simpa using hzW⟩

/-- **Waldschmidt--LP Duality (convergence of symbolic initial-degree quotients).** For a proper
nonzero squarefree monomial ideal `I` over `[Field K] [Finite V]`, the sequence
`m ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m` converges to `waldschmidtConstant I`. -/
theorem tendsto_initialDegree_minimalSymbolicPow_div [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (_htop : I ≠ ⊤) :
    Filter.Tendsto (fun m : ℕ ↦ (initialDegree (I.minimalSymbolicPow m) : ℝ) / m)
      Filter.atTop (nhds (waldschmidtConstant I)) := by
  classical
  have _ := Fintype.ofFinite V
  obtain ⟨y, _, _, _, _, _, htend, hyW, _⟩ := exists_waldschmidt_lp_witness hI hbot
  exact hyW ▸ htend

/-- **Waldschmidt--LP Duality (rational primal and dual attainment).** For a proper nonzero
squarefree monomial ideal `I` over `[Field K] [Fintype V]`, there exist rational vectors
`y : V → ℚ` and `z : Finset V → ℚ` that are primal- and dual-feasible and attain
`waldschmidtConstant I`. -/
theorem exists_rat_primal_dual_optimal_waldschmidtConstant [Fintype V] [DecidableEq V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (_htop : I ≠ ⊤) :
    ∃ (y : V → ℚ) (z : Finset V → ℚ),
      (∀ v, 0 ≤ y v) ∧
      (∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v) ∧
      (∀ C, 0 ≤ z C) ∧
      (∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1) ∧
      ((∑ v : V, y v : ℚ) : ℝ) = waldschmidtConstant I ∧
      ((∑ C ∈ minimalPrimeFinsets I, z C : ℚ) : ℝ) = waldschmidtConstant I := by
  obtain ⟨y, z, hy0, hy1, hz0, hz1, _, hyW, hzW⟩ := exists_waldschmidt_lp_rat_witness hI hbot
  exact ⟨y, z, hy0, hy1, hz0, hz1, hyW, hzW⟩

/-- **Waldschmidt--LP Duality (rational matrix primal and dual attainment).** For any bijection
`C : Fin t ≃ minimalPrimeFinsets I`, the rational inequality-form primal and dual linear programs
defined by `assocPrimeIncidenceMatrixRat (fun i ↦ (C i).1)` attain optimal rational solutions
`y : V → ℚ` and `z : Fin t → ℚ` whose common objective value equals `waldschmidtConstant I`. -/
theorem exists_rat_matrix_primal_dual_optimal_waldschmidtConstant [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) {t : ℕ} (C : Fin t ≃ minimalPrimeFinsets I) :
    ∃ (y : V → ℚ) (z : Fin t → ℚ),
      LinearProgramming.IsIneqPrimalOptimal
        (assocPrimeIncidenceMatrixRat fun i ↦ (C i).val) (fun _ ↦ 1) (fun _ ↦ 1) y ∧
      LinearProgramming.IsIneqDualOptimal
        (assocPrimeIncidenceMatrixRat fun i ↦ (C i).val) (fun _ ↦ 1) (fun _ ↦ 1) z ∧
      (((fun _ : V ↦ (1 : ℚ)) ⬝ᵥ y : ℚ) : ℝ) = waldschmidtConstant I ∧
      (((fun _ : Fin t ↦ (1 : ℚ)) ⬝ᵥ z : ℚ) : ℝ) = waldschmidtConstant I := by
  classical
  obtain ⟨y, z, hy0, hy1, hz0, hz1, hyW, hzW⟩ :=
    exists_rat_primal_dual_optimal_waldschmidtConstant hI hbot htop
  let A : Matrix (Fin t) V ℚ := assocPrimeIncidenceMatrixRat fun i ↦ (C i).val
  let z' : Fin t → ℚ := fun i ↦ z (C i).val
  have hy_feas : LinearProgramming.IsIneqPrimalFeasible A (fun _ ↦ 1) y := by
    refine ⟨fun i ↦ ?_, hy0⟩
    have hmul : (A *ᵥ y) i = ∑ v ∈ (C i).val, y v := by
      simp [A, Matrix.mulVec, dotProduct, assocPrimeIncidenceMatrixRat_apply]
    rw [hmul]
    exact hy1 (C i).val (C i).property
  have hz_feas : LinearProgramming.IsIneqDualFeasible A (fun _ ↦ 1) z' := by
    refine ⟨fun v ↦ ?_, fun i ↦ hz0 (C i).val⟩
    have hmul : (Aᵀ *ᵥ z') v = ∑ i : Fin t with v ∈ (C i).val, z' i := by
      simp [A, Matrix.mulVec, dotProduct, assocPrimeIncidenceMatrixRat_apply, Finset.sum_filter,
        mul_comm]
    have hsum : (∑ i : Fin t with v ∈ (C i).val, z' i) =
        ∑ S ∈ minimalPrimeFinsets I with v ∈ S, z S := by
      refine Finset.sum_bij (fun i _ ↦ (C i).val)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨(C i).property, (Finset.mem_filter.mp hi).2⟩)
        (fun i₁ _ i₂ _ h ↦ C.injective (Subtype.ext h))
        (fun S hS ↦ ⟨C.symm ⟨S, (Finset.mem_filter.mp hS).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hS).2⟩,
          by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hmul, hsum]
    exact hz1 v
  have hdot_y : (fun _ : V ↦ (1 : ℚ)) ⬝ᵥ y = ∑ v : V, y v := by simp [dotProduct]
  have hdot_z : (fun _ : Fin t ↦ (1 : ℚ)) ⬝ᵥ z' = ∑ S ∈ minimalPrimeFinsets I, z S := by
    simp only [dotProduct, one_mul]
    refine Finset.sum_bij (fun i _ ↦ (C i).val) (fun i _ ↦ (C i).property)
      (fun i₁ _ i₂ _ h ↦ C.injective (Subtype.ext h))
      (fun S hS ↦ ⟨C.symm ⟨S, hS⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
  have heq : (fun _ : V ↦ (1 : ℚ)) ⬝ᵥ y = (fun _ : Fin t ↦ (1 : ℚ)) ⬝ᵥ z' := by
    apply Rat.cast_injective (α := ℝ)
    rw [hdot_y, hdot_z, hyW, hzW]
  refine ⟨y, z',
    ⟨hy_feas, fun y' hy' ↦ heq ▸ LinearProgramming.ineq_weak_duality hy' hz_feas⟩,
    ⟨hz_feas, fun z'' hz'' ↦ heq ▸ LinearProgramming.ineq_weak_duality hy_feas hz''⟩,
    by rw [hdot_y, hyW], by rw [hdot_z, hzW]⟩

/-- **Waldschmidt--LP Duality (Primal `sInf` characterization).** For a proper nonzero squarefree
monomial ideal `I` over `[Field K] [Fintype V]`, `waldschmidtConstant I` equals the infimum of
`∑ v : V, y v` over all `y : V → ℝ` with `∀ v, 0 ≤ y v` and
`∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v`. -/
theorem waldschmidtConstant_eq_sInf_primal [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (_htop : I ≠ ⊤) :
    waldschmidtConstant I =
      sInf { ∑ v : V, y v | (y : V → ℝ)
        (_ : (∀ v, 0 ≤ y v) ∧ ∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v) } := by
  classical
  obtain ⟨y, z, hy0, hy1, hz0, hz1, _, hyW, hzW⟩ := exists_waldschmidt_lp_witness hI hbot
  have hleast : IsLeast
      { ∑ v : V, y' v | (y' : V → ℝ)
        (_ : (∀ v, 0 ≤ y' v) ∧ ∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y' v) }
      (waldschmidtConstant I) := by
    refine ⟨⟨y, ⟨hy0, hy1⟩, hyW⟩, ?_⟩
    rintro _ ⟨y', ⟨hy'0, hy'1⟩, rfl⟩
    exact hzW ▸ waldschmidt_weak_duality I hy'0 hy'1 hz0 hz1
  exact hleast.csInf_eq.symm

/-- **Waldschmidt--LP Duality (Dual `sSup` characterization).** For a proper nonzero squarefree
monomial ideal `I` over `[Field K] [Finite V]`, `waldschmidtConstant I` equals the supremum of
`∑ C ∈ minimalPrimeFinsets I, z C` over all `z : Finset V → ℝ` with `∀ C, 0 ≤ z C` and
`∀ v : V, ∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C ≤ 1`. -/
theorem waldschmidtConstant_eq_sSup_dual [Finite V] [DecidableEq V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (_htop : I ≠ ⊤) :
    waldschmidtConstant I =
      sSup { ∑ C ∈ minimalPrimeFinsets I, z C | (z : Finset V → ℝ)
        (_ : (∀ C, 0 ≤ z C) ∧ ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1) } := by
  have _ := Fintype.ofFinite V
  obtain ⟨y, z, hy0, hy1, hz0, hz1, _, hyW, hzW⟩ := exists_waldschmidt_lp_witness hI hbot
  have hgreatest : IsGreatest
      { ∑ C ∈ minimalPrimeFinsets I, z' C | (z' : Finset V → ℝ)
        (_ : (∀ C, 0 ≤ z' C) ∧ ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z' C) ≤ 1) }
      (waldschmidtConstant I) := by
    refine ⟨⟨z, ⟨hz0, fun v ↦ by simpa using hz1 v⟩, hzW⟩, ?_⟩
    rintro _ ⟨z', ⟨hz'0, hz'1⟩, rfl⟩
    exact hyW ▸ waldschmidt_weak_duality I hy0 hy1 hz'0 fun v ↦ by simpa using hz'1 v
  exact hgreatest.csSup_eq.symm

/-- **Waldschmidt--LP Duality (Matrix LP characterization for indexed minimal primes).** For any
enumeration `C : Fin t → Finset V` whose range is `minimalPrimeFinsets I`, `waldschmidtConstant I`
equals the infimal inequality-form primal LP value for `assocPrimeIncidenceMatrix C`. -/
theorem waldschmidtConstant_eq_sInf_matrixPrimal_of_range [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) {t : ℕ} (C : Fin t → Finset V)
    (hC : Set.range C = (minimalPrimeFinsets I : Set (Finset V))) :
    waldschmidtConstant I =
      sInf { (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ y | (y : V → ℝ)
        (_ : LinearProgramming.IsIneqPrimalFeasible (assocPrimeIncidenceMatrix C)
          (fun _ ↦ 1) y) } := by
  classical
  rw [waldschmidtConstant_eq_sInf_primal hI hbot htop]
  refine congrArg sInf (Set.ext fun _ ↦ exists_congr fun y ↦ ?_)
  have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ y = ∑ v : V, y v := by simp [dotProduct]
  have hmul : ∀ i : Fin t, (assocPrimeIncidenceMatrix C *ᵥ y) i = ∑ v ∈ C i, y v := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, assocPrimeIncidenceMatrix_apply]
  have hfeas :
      LinearProgramming.IsIneqPrimalFeasible (assocPrimeIncidenceMatrix C) (fun _ ↦ 1) y ↔
        (∀ v, 0 ≤ y v) ∧ ∀ S ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ S, y v := by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, and_comm]
    refine and_congr_right fun _ ↦ ?_
    simp_rw [hmul]
    exact ⟨fun hi S hS ↦ let ⟨i, hiC⟩ := hC ▸ Finset.mem_coe.mpr hS; hiC ▸ hi i,
      fun hS i ↦ hS (C i) (Finset.mem_coe.mp (hC ▸ Set.mem_range_self i))⟩
  rw [hfeas, hdot]

/-- **Waldschmidt--LP Duality (Matrix LP characterization).** For any bijection
`C : Fin t ≃ minimalPrimeFinsets I`, `waldschmidtConstant I` equals the infimal inequality-form
primal LP value for `assocPrimeIncidenceMatrix (fun i ↦ (C i).1)`. -/
theorem waldschmidtConstant_eq_sInf_matrixPrimal [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤) {t : ℕ} (C : Fin t ≃ minimalPrimeFinsets I) :
    waldschmidtConstant I =
      sInf { (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ y | (y : V → ℝ)
        (_ : LinearProgramming.IsIneqPrimalFeasible
          (assocPrimeIncidenceMatrix fun i ↦ (C i).val) (fun _ ↦ 1) y) } := by
  refine waldschmidtConstant_eq_sInf_matrixPrimal_of_range hI hbot htop (fun i ↦ (C i).val) ?_
  ext S; simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (C i).property, fun hS ↦ ⟨C.symm ⟨S, hS⟩, by simp⟩⟩

/-- **Primal upper bound for the Waldschmidt constant.** If `y : V → ℝ` satisfies `∀ v, 0 ≤ y v`
and `∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v`, then `waldschmidtConstant I ≤ ∑ v : V, y v`.
-/
theorem waldschmidtConstant_le_of_primal [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (_htop : I ≠ ⊤) {y : V → ℝ}
    (hy0 : ∀ v, 0 ≤ y v) (hy1 : ∀ C ∈ minimalPrimeFinsets I, 1 ≤ ∑ v ∈ C, y v) :
    waldschmidtConstant I ≤ ∑ v : V, y v := by
  classical
  obtain ⟨_, z, _, _, hz0, hz1, _, _, hzW⟩ := exists_waldschmidt_lp_witness hI hbot
  exact hzW ▸ waldschmidt_weak_duality I hy0 hy1 hz0 hz1

/-- **Dual lower bound for the Waldschmidt constant.** If `z : Finset V → ℝ` satisfies
`∀ C, 0 ≤ z C`, `∀ C, z C ≠ 0 → C ∈ minimalPrimeFinsets I`, and
`∀ v : V, ∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C ≤ 1`, then
`∑ C ∈ minimalPrimeFinsets I, z C ≤ waldschmidtConstant I`. -/
theorem le_waldschmidtConstant_of_dual [Finite V] [DecidableEq V]
    {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hbot : I ≠ ⊥) (_htop : I ≠ ⊤) {z : Finset V → ℝ}
    (hz0 : ∀ C, 0 ≤ z C) (_hz_supp : ∀ C, z C ≠ 0 → C ∈ minimalPrimeFinsets I)
    (hz1 : ∀ v : V, (∑ C ∈ minimalPrimeFinsets I with v ∈ C, z C) ≤ 1) :
    ∑ C ∈ minimalPrimeFinsets I, z C ≤ waldschmidtConstant I := by
  have _ := Fintype.ofFinite V
  obtain ⟨y, _, hy0, hy1, _, _, _, hyW, _⟩ := exists_waldschmidt_lp_witness hI hbot
  exact (waldschmidt_weak_duality I hy0 hy1 hz0 hz1).trans_eq hyW

end DualityProofs

end WaldschmidtLPDuality

/-! ### 5. Concrete `Fin 3` witness (`waldschmidtConstant = 3 / 2`) -/

section Fin3Witness

/-- The squarefree monomial ideal `(X 0 * X 1, X 1 * X 2, X 0 * X 2)` in
`MvPolynomial (Fin 3) ℚ`, whose minimal primes are `(X 0, X 1)`, `(X 1, X 2)`, and `(X 0, X 2)`.
-/
noncomputable def edgeTriangleIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}

/-- Definitional unfolding of `MvPolynomial.edgeTriangleIdeal`. -/
lemma edgeTriangleIdeal_def :
    edgeTriangleIdeal =
      Ideal.span ({X (0 : Fin 3) * X 1, X 1 * X 2, X 0 * X 2} :
        Set (MvPolynomial (Fin 3) ℚ)) :=
  rfl

private lemma edgeTriangleIdeal_eq_span_squarefree :
    edgeTriangleIdeal =
      Ideal.span ((squarefreeMonomial ℚ) ''
        ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Set (Finset (Fin 3)))) := by
  have h01 : squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)) = X 0 * X 1 := by
    simp [squarefreeMonomial_def]
  have h12 : squarefreeMonomial ℚ ({1, 2} : Finset (Fin 3)) = X 1 * X 2 := by
    simp [squarefreeMonomial_def]
  have h02 : squarefreeMonomial ℚ ({0, 2} : Finset (Fin 3)) = X 0 * X 2 := by
    simp [squarefreeMonomial_def]
  rw [edgeTriangleIdeal_def]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
  exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨{0, 1}, Or.inl rfl, h01⟩,
      ⟨{1, 2}, Or.inr (Or.inl rfl), h12⟩, ⟨{0, 2}, Or.inr (Or.inr rfl), h02⟩],
    by rintro ⟨S, rfl | rfl | rfl, rfl⟩; exacts [Or.inl h01, Or.inr (Or.inl h12),
      Or.inr (Or.inr h02)]⟩

/-- `edgeTriangleIdeal` is a squarefree monomial ideal in `MvPolynomial (Fin 3) ℚ`. -/
theorem isSquarefreeMonomialIdeal_edgeTriangleIdeal :
    IsSquarefreeMonomialIdeal edgeTriangleIdeal :=
  edgeTriangleIdeal_eq_span_squarefree ▸ isSquarefreeMonomialIdeal_span_image _

/-- `edgeTriangleIdeal` is a nonzero ideal of `MvPolynomial (Fin 3) ℚ`. -/
theorem edgeTriangleIdeal_ne_bot : edgeTriangleIdeal ≠ ⊥ := by
  intro hbot
  have hmem : (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) ∈ edgeTriangleIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [hbot, Ideal.mem_bot] at hmem
  exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1) hmem

/-- `edgeTriangleIdeal` is a proper ideal of `MvPolynomial (Fin 3) ℚ`. -/
theorem edgeTriangleIdeal_ne_top : edgeTriangleIdeal ≠ ⊤ := by
  intro htop
  have hle : edgeTriangleIdeal ≤ coordVarIdeal ℚ ({0, 1} : Set (Fin 3)) := by
    rw [edgeTriangleIdeal_def, coordVarIdeal_def, Ideal.span_le]
    have h0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ∈
        Ideal.span ((X : Fin 3 → MvPolynomial (Fin 3) ℚ) '' ({0, 1} : Set (Fin 3))) :=
      Ideal.subset_span (Set.mem_image_of_mem X (Set.mem_insert 0 _))
    have h1 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) ∈
        Ideal.span ((X : Fin 3 → MvPolynomial (Fin 3) ℚ) '' ({0, 1} : Set (Fin 3))) :=
      Ideal.subset_span (Set.mem_image_of_mem X (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)))
    rintro _ (rfl | rfl | rfl)
    · exact Ideal.mul_mem_right _ _ h0
    · exact Ideal.mul_mem_right _ _ h1
    · exact Ideal.mul_mem_right _ _ h0
  exact (isPrime_coordVarIdeal ℚ ({0, 1} : Set (Fin 3))).ne_top (top_unique (htop ▸ hle))

private lemma X_mul_X_mem_edgeTriangleIdeal {u v : Fin 3} (huv : u ≠ v) :
    (X u * X v : MvPolynomial (Fin 3) ℚ) ∈ edgeTriangleIdeal := by
  have h01 : (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℚ) ∈ edgeTriangleIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h12 : (X (1 : Fin 3) * X 2 : MvPolynomial (Fin 3) ℚ) ∈ edgeTriangleIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h02 : (X (0 : Fin 3) * X 2 : MvPolynomial (Fin 3) ℚ) ∈ edgeTriangleIdeal :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  fin_cases u <;> fin_cases v
  · exact False.elim (huv rfl)
  · exact h01
  · exact h02
  · rw [mul_comm]; exact h01
  · exact False.elim (huv rfl)
  · exact h12
  · rw [mul_comm]; exact h02
  · rw [mul_comm]; exact h12
  · exact False.elim (huv rfl)

private lemma mem_pair_of_ne {a b c u : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huc : u ≠ c) : u = a ∨ u = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases u <;> simp_all

private lemma pair_mem_minimalPrimeFinsets_edgeTriangleIdeal {a b : Fin 3} (c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b} : Finset (Fin 3)) ∈ minimalPrimeFinsets edgeTriangleIdeal := by
  rw [mem_minimalPrimeFinsets_iff]
  have hsub : edgeTriangleIdeal ≤ coordVarIdeal ℚ (({a, b} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [edgeTriangleIdeal_def, Ideal.span_le]
    have hmem2 : ∀ u v : Fin 3, u ≠ v →
        (X u * X v : MvPolynomial (Fin 3) ℚ) ∈
          coordVarIdeal ℚ (({a, b} : Finset (Fin 3)) : Set (Fin 3)) := fun u v huv ↦ by
      have hvar : ∀ w : Fin 3, w ≠ c → (X w : MvPolynomial (Fin 3) ℚ) ∈
          coordVarIdeal ℚ (({a, b} : Finset (Fin 3)) : Set (Fin 3)) := fun w hwc ↦ by
        rw [mem_coordVarIdeal_X_iff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact mem_pair_of_ne hab hac hbc hwc
      by_cases huc : u = c
      · exact Ideal.mul_mem_left _ _ (hvar v (huc ▸ huv.symm))
      · exact Ideal.mul_mem_right _ _ (hvar u huc)
    rintro _ (rfl | rfl | rfl)
    exacts [hmem2 0 1 (by decide), hmem2 1 2 (by decide), hmem2 0 2 (by decide)]
  refine ⟨⟨isPrime_coordVarIdeal ℚ _, hsub⟩, fun Q ⟨hQ_prime, hIQ⟩ hQ_le ↦ ?_⟩
  have hXc_not : (X c : MvPolynomial (Fin 3) ℚ) ∉ Q := fun hmem ↦ by
    have hmem' := hQ_le hmem
    rw [Finset.coe_insert, Finset.coe_singleton, mem_coordVarIdeal_X_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmem'
    rcases hmem' with rfl | rfl <;> contradiction
  have hXa_mem : (X a : MvPolynomial (Fin 3) ℚ) ∈ Q :=
    (hQ_prime.mem_or_mem (hIQ (X_mul_X_mem_edgeTriangleIdeal hac))).resolve_right hXc_not
  have hXb_mem : (X b : MvPolynomial (Fin 3) ℚ) ∈ Q :=
    (hQ_prime.mem_or_mem (hIQ (X_mul_X_mem_edgeTriangleIdeal hbc))).resolve_right hXc_not
  rw [coordVarIdeal_def, Ideal.span_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl <;> assumption

/-- The minimal prime variable subsets of `edgeTriangleIdeal` are `{0, 1}`, `{1, 2}`, and
`{0, 2}`. -/
theorem minimalPrimeFinsets_edgeTriangleIdeal :
    minimalPrimeFinsets edgeTriangleIdeal =
      ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))) := by
  refine Finset.Subset.antisymm (fun C hC ↦ ?_) (fun C hC ↦ ?_)
  · have hP := mem_minimalPrimeFinsets_iff.mp hC
    have hmem_var : ∀ u v : Fin 3, (X u * X v : MvPolynomial (Fin 3) ℚ) ∈ edgeTriangleIdeal →
        u ∈ C ∨ v ∈ C := fun u v huv ↦ by
      rcases hP.isPrime.mem_or_mem (hP.le huv) with hu | hv
      · exact Or.inl (Finset.mem_coe.mp (mem_coordVarIdeal_X_iff.mp hu))
      · exact Or.inr (Finset.mem_coe.mp (mem_coordVarIdeal_X_iff.mp hv))
    have h01 := hmem_var 0 1 (X_mul_X_mem_edgeTriangleIdeal (by decide))
    have h12 := hmem_var 1 2 (X_mul_X_mem_edgeTriangleIdeal (by decide))
    have h02 := hmem_var 0 2 (X_mul_X_mem_edgeTriangleIdeal (by decide))
    have hmin_eq : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a ∈ C → b ∈ C →
        C = ({a, b} : Finset (Fin 3)) := by
      intro a b c hab hac hbc ha hb
      have hP_pair := mem_minimalPrimeFinsets_iff.mp
        (pair_mem_minimalPrimeFinsets_edgeTriangleIdeal c hab hac hbc)
      have hsub_ideal :
          coordVarIdeal ℚ (({a, b} : Finset (Fin 3)) : Set (Fin 3)) ≤
            coordVarIdeal ℚ (C : Set (Fin 3)) := by
        refine coordVarIdeal_mono ℚ fun v hv ↦ ?_
        rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl <;> assumption
      exact coordVarIdeal_inj_finset (R := ℚ)
        (le_antisymm (hP.2 ⟨hP_pair.isPrime, hP_pair.le⟩ hsub_ideal) hsub_ideal)
    rcases h01 with h0 | h1
    · rcases h12 with h1 | h2
      · rw [hmin_eq 0 1 2 (by decide) (by decide) (by decide) h0 h1]; simp
      · rw [hmin_eq 0 2 1 (by decide) (by decide) (by decide) h0 h2]; simp
    · rcases h02 with h0 | h2
      · rw [hmin_eq 0 1 2 (by decide) (by decide) (by decide) h0 h1]; simp
      · rw [hmin_eq 1 2 0 (by decide) (by decide) (by decide) h1 h2]; simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with hC | hC | hC <;> rw [hC]
    · exact pair_mem_minimalPrimeFinsets_edgeTriangleIdeal 2 (by decide) (by decide) (by decide)
    · exact pair_mem_minimalPrimeFinsets_edgeTriangleIdeal 0 (by decide) (by decide) (by decide)
    · exact pair_mem_minimalPrimeFinsets_edgeTriangleIdeal 1 (by decide) (by decide) (by decide)

private lemma pair_ne_of_notMem {a b c d : Fin 3} (hca : c ≠ a) (hcb : c ≠ b) :
    ({c, d} : Finset (Fin 3)) ≠ {a, b} := by
  intro h
  have hc : c ∈ ({a, b} : Finset (Fin 3)) := h ▸ Finset.mem_insert_self c _
  rcases Finset.mem_insert.mp hc with h1 | h2
  · exact hca h1
  · exact hcb (Finset.mem_singleton.mp h2)

private lemma pair_ne_of_notMem_right {a b c d : Fin 3} (hda : d ≠ a) (hdb : d ≠ b) :
    ({c, d} : Finset (Fin 3)) ≠ {a, b} := by
  rw [Finset.pair_comm c d]
  exact pair_ne_of_notMem hda hdb

private lemma sum_triangle (z : Finset (Fin 3) → ℝ) :
    (∑ C ∈ ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))), z C) =
      z {0, 1} + z {1, 2} + z {0, 2} := by
  have h1 : ({0, 1} : Finset (Fin 3)) ∉
      ({({1, 2} : Finset (Fin 3)), {0, 2}} : Finset (Finset (Fin 3))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair_ne_of_notMem (by decide) (by decide),
      pair_ne_of_notMem_right (by decide) (by decide)⟩
  have h2 : ({1, 2} : Finset (Fin 3)) ∉
      ({({0, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
    rw [Finset.mem_singleton]
    exact pair_ne_of_notMem (by decide) (by decide)
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

/-- The Waldschmidt constant of `edgeTriangleIdeal = (X 0 * X 1, X 1 * X 2, X 0 * X 2)` in
`MvPolynomial (Fin 3) ℚ` equals `3 / 2`. -/
theorem waldschmidtConstant_edgeTriangleIdeal :
    waldschmidtConstant edgeTriangleIdeal = 3 / 2 := by
  have hupper : waldschmidtConstant edgeTriangleIdeal ≤ 3 / 2 := by
    let y : Fin 3 → ℝ := fun _ ↦ 1 / 2
    have hy1 : ∀ C ∈ minimalPrimeFinsets edgeTriangleIdeal, 1 ≤ ∑ v ∈ C, y v := fun C hC ↦ by
      rw [minimalPrimeFinsets_edgeTriangleIdeal] at hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl <;> norm_num [y]
    have hle := waldschmidtConstant_le_of_primal isSquarefreeMonomialIdeal_edgeTriangleIdeal
      edgeTriangleIdeal_ne_bot edgeTriangleIdeal_ne_top (fun _ ↦ by norm_num) hy1
    have hsum : ∑ v : Fin 3, y v = 3 / 2 := by
      simp only [y, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    exact hle.trans_eq hsum
  have hlower : 3 / 2 ≤ waldschmidtConstant edgeTriangleIdeal := by
    let p01 : Finset (Fin 3) := {0, 1}
    let p12 : Finset (Fin 3) := {1, 2}
    let p02 : Finset (Fin 3) := {0, 2}
    let z : Finset (Fin 3) → ℝ := fun C ↦ if C = p01 ∨ C = p12 ∨ C = p02 then 1 / 2 else 0
    have hz0 : ∀ C, 0 ≤ z C := fun C ↦ by dsimp [z]; split_ifs <;> norm_num
    have hz_supp : ∀ C, z C ≠ 0 → C ∈ minimalPrimeFinsets edgeTriangleIdeal := fun C hne ↦ by
      dsimp [z] at hne
      split_ifs at hne with hC
      · rw [minimalPrimeFinsets_edgeTriangleIdeal]; simpa [p01, p12, p02] using hC
      · exact False.elim (hne rfl)
    have hz1 : ∀ v : Fin 3,
        (∑ C ∈ minimalPrimeFinsets edgeTriangleIdeal with v ∈ C, z C) ≤ 1 := fun v ↦ by
      rw [minimalPrimeFinsets_edgeTriangleIdeal, Finset.sum_filter, sum_triangle]
      fin_cases v <;> simp [z, p01, p12, p02] <;> norm_num
    have hle := le_waldschmidtConstant_of_dual isSquarefreeMonomialIdeal_edgeTriangleIdeal
      edgeTriangleIdeal_ne_bot edgeTriangleIdeal_ne_top hz0 hz_supp hz1
    have hsum : ∑ C ∈ minimalPrimeFinsets edgeTriangleIdeal, z C = 3 / 2 := by
      rw [minimalPrimeFinsets_edgeTriangleIdeal, sum_triangle]
      norm_num [z, p01, p12, p02]
    exact hsum.symm.trans_le hle
  exact le_antisymm hupper hlower

/-- Concrete non-vacuity and fractional-value witness: in `MvPolynomial (Fin 3) ℚ`, there exists a
proper nonzero squarefree monomial ideal with `waldschmidtConstant I = 3 / 2`. -/
theorem exists_waldschmidtConstant_fin3_witness :
    ∃ I : Ideal (MvPolynomial (Fin 3) ℚ),
      IsSquarefreeMonomialIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ waldschmidtConstant I = 3 / 2 :=
  ⟨edgeTriangleIdeal, isSquarefreeMonomialIdeal_edgeTriangleIdeal,
    edgeTriangleIdeal_ne_bot, edgeTriangleIdeal_ne_top, waldschmidtConstant_edgeTriangleIdeal⟩

end Fin3Witness

end MvPolynomial
end
