module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# MacMahon's Partition Analysis Operator ($\Omega_\ge$)

This module develops MacMahon's partition analysis operator $\Omega_\ge$ on multivariate Laurent
polynomials `AddMonoidAlgebra R (ι →₀ ℤ)`, univariate Laurent polynomials `LaurentPolynomial R`,
univariate formal power series `PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))`, and multivariate formal
power series `MvPowerSeries σ (LaurentPolynomial R)`.

## Main declarations

* `AddMonoidAlgebra.omegaPart`, `AddMonoidAlgebra.omegaGe`, `AddMonoidAlgebra.IsIndepOf`,
  `AddMonoidAlgebra.omegaPart_empty`, `AddMonoidAlgebra.omegaPart_union`,
  `AddMonoidAlgebra.omegaPart_comm`, `AddMonoidAlgebra.omegaPart_idem`,
  `AddMonoidAlgebra.omegaGe_omegaPart`, `AddMonoidAlgebra.omegaPart_mul_of_isIndepOf`,
  `AddMonoidAlgebra.omegaPart_mul_of_isIndepOf_right`.
* `LaurentPolynomial.omegaGe`, `LaurentPolynomial.omegaGe_T`, `LaurentPolynomial.omegaGe_C`,
  `LaurentPolynomial.omegaGe_T_one_int`, `LaurentPolynomial.omegaGe_T_neg_one_int`,
  `LaurentPolynomial.omegaGe_mul_ne_int`.
* `PowerSeries.omegaPart`, `PowerSeries.omegaGe`, `PowerSeries.IsIndepOf`,
  `PowerSeries.omegaPart_union`, `PowerSeries.omegaPart_mul_of_isIndepOf`,
  `PowerSeries.omegaGe_map_single_zero`.
* `PowerSeries.geomXSeries`, `PowerSeries.one_sub_C_mul_X_pow_mul_geomXSeries`,
  `PowerSeries.geomXSeries_eq_ringInverse`, `PowerSeries.isIndepOf_geomXSeries`.
* `PowerSeries.coeff_omegaGe_shift_prod_geomXSeries`,
  `PowerSeries.coeff_omegaGe_prod_geomXSeries`,
  `PowerSeries.coeff_omegaGe_mul_prod_geomXSeries`.
* `PowerSeries.omegaPart_singleton_elim`, `PowerSeries.omegaPart_singleton_elim_mul`.
* `MvPowerSeries.omegaGe`, `MvPowerSeries.omegaGe_elim_inv_one_sub_finset`,
  `MvPowerSeries.omegaGe_elim_inv_one_sub`, `MvPowerSeries.omegaGe_elim_fin_two`,
  `MvPowerSeries.omegaGe_elim_fin_four`.

## References

* William Verreault, *MacMahon Partition Analysis: A discrete approach to broken stick
  problems*, arXiv:2107.10318 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### MacMahon's $\Omega_\ge$ operators on multivariate Laurent polynomials -/

namespace AddMonoidAlgebra

section Semiring

variable (R : Type*) [Semiring R] {ι : Type*}

/-- MacMahon's partial $\Omega_\ge$ elimination operator on `AddMonoidAlgebra R (ι →₀ ℤ)` with
respect to `S : Set ι`. On `single e r`, it retains `single (e.filter (· ∉ S)) r` when
`∀ i ∈ S, 0 ≤ e i`, and maps to `0` otherwise. -/
noncomputable def omegaPart (S : Set ι) :
    AddMonoidAlgebra R (ι →₀ ℤ) →ₗ[R] AddMonoidAlgebra R (ι →₀ ℤ) := by
  classical
  exact (Finsupp.lsum ℕ fun e : ι →₀ ℤ ↦
    if ∀ i ∈ S, 0 ≤ e i then lsingle (R := R) (e.filter (· ∉ S)) else 0).comp
    (coeffLinearEquiv R).toLinearMap

/-- MacMahon's total $\Omega_\ge$ elimination operator on `AddMonoidAlgebra R (ι →₀ ℤ)`, sending
`single e r` to `r` when `∀ i, 0 ≤ e i` and to `0` otherwise. -/
noncomputable def omegaGe : AddMonoidAlgebra R (ι →₀ ℤ) →ₗ[R] R := by
  classical
  exact (Finsupp.lsum ℕ fun e : ι →₀ ℤ ↦
    if ∀ i, 0 ≤ e i then LinearMap.id else 0).comp (coeffLinearEquiv R).toLinearMap

/-- Definitional expansion of `AddMonoidAlgebra.omegaPart` as a `Finsupp.sum`. -/
theorem omegaPart_def (S : Set ι) [DecidablePred (· ∉ S)]
    [∀ e : ι →₀ ℤ, Decidable (∀ i ∈ S, 0 ≤ e i)] (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R S p =
      p.coeff.sum fun e r ↦ if ∀ i ∈ S, 0 ≤ e i then single (e.filter (· ∉ S)) r else 0 := by
  rw [omegaPart]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply,
    Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun e _ ↦ ?_
  by_cases h : ∀ i ∈ S, 0 ≤ e i
  · rw [ite_eq_left h, ite_eq_left h, lsingle_apply]; congr 2
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply]

/-- Definitional expansion of `AddMonoidAlgebra.omegaGe` as a `Finsupp.sum`. -/
theorem omegaGe_def [∀ e : ι →₀ ℤ, Decidable (∀ i, 0 ≤ e i)]
    (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaGe R p = p.coeff.sum fun e r ↦ if ∀ i, 0 ≤ e i then r else 0 := by
  rw [omegaGe]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coeffLinearEquiv_apply,
    Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun e _ ↦ ?_
  by_cases h : ∀ i, 0 ≤ e i
  · rw [ite_eq_left h, ite_eq_left h, LinearMap.id_apply]
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply]

@[simp, grind =]
theorem omegaPart_single (S : Set ι) [DecidablePred (· ∉ S)] (e : ι →₀ ℤ)
    [Decidable (∀ i ∈ S, 0 ≤ e i)] (r : R) :
    omegaPart R S (single e r) =
      if ∀ i ∈ S, 0 ≤ e i then single (e.filter (· ∉ S)) r else 0 := by
  classical
  rw [omegaPart_def (R := R) (S := S), coeff_single, Finsupp.sum_single_index]
  · by_cases h : ∀ i ∈ S, 0 ≤ e i <;> simp [h]
  · split_ifs <;> simp

@[simp, grind =]
theorem omegaPart_singleton_single (i₀ : ι) (e : ι →₀ ℤ) (r : R) :
    omegaPart R {i₀} (single e r) = if 0 ≤ e i₀ then single (e.erase i₀) r else 0 := by
  classical
  rw [omegaPart_single]
  by_cases h : 0 ≤ e i₀
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]
    congr 1; ext j; by_cases hj : j = i₀ <;> simp [hj]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]

@[simp]
theorem omegaPart_single_zero (S : Set ι) (r : R) :
    omegaPart R S (single 0 r) = single 0 r := by
  classical
  rw [omegaPart_single, ite_eq_left (show ∀ i ∈ S, (0 : ℤ) ≤ (0 : ι →₀ ℤ) i from fun _ _ ↦ le_rfl)]
  simp [Finsupp.filter_zero]

@[simp]
theorem omegaPart_one (S : Set ι) : omegaPart R S 1 = 1 := omegaPart_single_zero R S 1

@[simp, grind =]
theorem omegaGe_single (e : ι →₀ ℤ) [Decidable (∀ i, 0 ≤ e i)] (r : R) :
    omegaGe R (single e r) = if ∀ i, 0 ≤ e i then r else 0 := by
  classical
  rw [omegaGe_def (R := R), coeff_single, Finsupp.sum_single_index]
  · by_cases h : ∀ i, 0 ≤ e i <;> simp [h]
  · split_ifs <;> rfl

@[simp]
theorem omegaGe_single_zero (r : R) : omegaGe R (single (0 : ι →₀ ℤ) r) = r := by
  classical
  rw [omegaGe_single, ite_eq_left (show ∀ i : ι, (0 : ℤ) ≤ (0 : ι →₀ ℤ) i from fun _ ↦ le_rfl)]

@[simp]
theorem omegaGe_one : omegaGe R (1 : AddMonoidAlgebra R (ι →₀ ℤ)) = 1 := omegaGe_single_zero R 1

/-- Eliminating the empty set of variables leaves every Laurent polynomial unchanged. -/
@[simp]
theorem omegaPart_empty (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R (∅ : Set ι) p = p := by
  classical
  induction p using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single e r => rw [omegaPart_single, ite_eq_left (by simp)]; congr 1; ext i; simp

/-- Sequential elimination (Fubini law):
`omegaPart R T (omegaPart R S p) = omegaPart R (S ∪ T) p`. -/
theorem omegaPart_union (S T : Set ι) (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R T (omegaPart R S p) = omegaPart R (S ∪ T) p := by
  classical
  induction p using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single e r =>
    rw [omegaPart_single, omegaPart_single]
    by_cases hS : ∀ i ∈ S, 0 ≤ e i
    · rw [ite_eq_left hS, omegaPart_single]
      have hiff : (∀ i ∈ T, 0 ≤ (e.filter (· ∉ S)) i) ↔ ∀ i ∈ S ∪ T, 0 ≤ e i := by
        refine ⟨fun hT i hi ↦ hi.elim (hS i) fun hiT ↦ ?_, fun hST i hiT ↦ ?_⟩ <;>
          by_cases hiS : i ∈ S
        · exact hS i hiS
        · simpa [hiS] using hT i hiT
        · simp [hiS]
        · simpa [hiS] using hST i (Or.inr hiT)
      by_cases hST : ∀ i ∈ S ∪ T, 0 ≤ e i
      · rw [ite_eq_left (hiff.mpr hST), ite_eq_left hST]
        congr 1; ext i; by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
      · rw [ite_eq_right (mt hiff.mp hST), ite_eq_right hST]
    · rw [ite_eq_right hS, map_zero, ite_eq_right fun hST ↦ hS fun i hi ↦ hST i (Or.inl hi)]

/-- Partial $\Omega_\ge$ eliminations over any two variable subsets commute. -/
theorem omegaPart_comm (S T : Set ι) (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R T (omegaPart R S p) = omegaPart R S (omegaPart R T p) := by
  rw [omegaPart_union, omegaPart_union, Set.union_comm]

/-- Partial $\Omega_\ge$ elimination over `S` is idempotent. -/
@[simp]
theorem omegaPart_idem (S : Set ι) (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R S (omegaPart R S p) = omegaPart R S p := by
  rw [omegaPart_union, Set.union_self]

/-- Total $\Omega_\ge$ elimination is invariant under precomposition with `omegaPart R S`. -/
@[simp]
theorem omegaGe_omegaPart (S : Set ι) (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaGe R (omegaPart R S p) = omegaGe R p := by
  classical
  induction p using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single e r =>
    rw [omegaPart_single, omegaGe_single]
    by_cases hS : ∀ i ∈ S, 0 ≤ e i
    · rw [ite_eq_left hS, omegaGe_single]
      have hiff : (∀ i, 0 ≤ (e.filter (· ∉ S)) i) ↔ ∀ i, 0 ≤ e i := by
        refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;> by_cases hi : i ∈ S
        · exact hS i hi
        · simpa [hi] using h i
        · simp [hi]
        · simpa [hi] using h i
      by_cases hall : ∀ i, 0 ≤ e i
      · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall]
      · rw [ite_eq_right (mt hiff.mp hall), ite_eq_right hall]
    · rw [ite_eq_right hS, map_zero, ite_eq_right fun hall ↦ hS fun i _ ↦ hall i]

variable {R}

/-- A multivariate Laurent polynomial `p : AddMonoidAlgebra R (ι →₀ ℤ)` is independent of
`S : Set ι` if every exponent vector in its support vanishes identically on `S`. -/
@[expose]
def IsIndepOf (S : Set ι) (p : AddMonoidAlgebra R (ι →₀ ℤ)) : Prop :=
  ∀ e ∈ p.coeff.support, ∀ i ∈ S, e i = 0

/-- Definitional unfolding of `AddMonoidAlgebra.IsIndepOf`. -/
theorem isIndepOf_def {S : Set ι} {p : AddMonoidAlgebra R (ι →₀ ℤ)} :
    IsIndepOf S p ↔ ∀ e ∈ p.coeff.support, ∀ i ∈ S, e i = 0 := Iff.rfl

@[simp]
theorem isIndepOf_zero (S : Set ι) : IsIndepOf S (0 : AddMonoidAlgebra R (ι →₀ ℤ)) := by
  simp [IsIndepOf]

@[simp]
theorem isIndepOf_one (S : Set ι) : IsIndepOf S (1 : AddMonoidAlgebra R (ι →₀ ℤ)) := by
  intro e he i _
  have h0 : e = 0 := by simpa using support_coeff_one_subset (k := R) (G := ι →₀ ℤ) he
  simp [h0]

@[simp]
theorem isIndepOf_single_zero (S : Set ι) (r : R) : IsIndepOf S (single (0 : ι →₀ ℤ) r) :=
  fun e' he' i _ ↦ by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he')]; rfl

theorem isIndepOf_single {S : Set ι} {e : ι →₀ ℤ} (he : ∀ i ∈ S, e i = 0) (r : R) :
    IsIndepOf S (single e r) := fun e' he' i hi ↦ by
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset he')]; exact he i hi

theorem isIndepOf_single_iff {S : Set ι} {e : ι →₀ ℤ} {r : R} (hr : r ≠ 0) :
    IsIndepOf S (single e r) ↔ ∀ i ∈ S, e i = 0 :=
  ⟨fun h i hi ↦ h e (by simp [hr]) i hi, fun h ↦ isIndepOf_single h r⟩

theorem IsIndepOf.add {S : Set ι} {p q : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hp : IsIndepOf S p) (hq : IsIndepOf S q) : IsIndepOf S (p + q) := by
  classical
  exact fun e he i hi ↦ (Finset.mem_union.mp (Finsupp.support_add he)).elim
    (fun h ↦ hp e h i hi) (fun h ↦ hq e h i hi)

theorem IsIndepOf.mul {S : Set ι} {p q : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hp : IsIndepOf S p) (hq : IsIndepOf S q) : IsIndepOf S (p * q) := by
  classical
  intro e he i hi
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset p q he)
  simp [hp e₁ he₁ i hi, hq e₂ he₂ i hi]

theorem IsIndepOf.pow {S : Set ι} {p : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hp : IsIndepOf S p) (n : ℕ) : IsIndepOf S (p ^ n) := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem IsIndepOf.smul {M : Type*} [SMulZeroClass M R] {S : Set ι}
    {p : AddMonoidAlgebra R (ι →₀ ℤ)} (c : M) (hp : IsIndepOf S p) : IsIndepOf S (c • p) :=
  fun e he i hi ↦ hp e (Finsupp.support_smul he) i hi

theorem IsIndepOf.sum {κ : Type*} {S : Set ι} {s : Finset κ}
    {f : κ → AddMonoidAlgebra R (ι →₀ ℤ)} (hf : ∀ k ∈ s, IsIndepOf S (f k)) :
    IsIndepOf S (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

@[simp]
theorem isIndepOf_omegaPart (S : Set ι) (p : AddMonoidAlgebra R (ι →₀ ℤ)) :
    IsIndepOf S (omegaPart R S p) := by
  classical
  induction p using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | single e r =>
    rw [omegaPart_single]
    split_ifs
    · exact isIndepOf_single (fun i hi ↦ by simp [hi]) r
    · exact isIndepOf_zero S

private lemma omegaPart_single_mul_of_eq_zero {S : Set ι} {e₁ e₂ : ι →₀ ℤ}
    (he₁ : ∀ i ∈ S, e₁ i = 0) (r₁ r₂ : R) :
    omegaPart R S (single e₁ r₁ * single e₂ r₂) = single e₁ r₁ * omegaPart R S (single e₂ r₂) ∧
      omegaPart R S (single e₂ r₂ * single e₁ r₁) =
        omegaPart R S (single e₂ r₂) * single e₁ r₁ := by
  classical
  have hfilt : (e₁ + e₂).filter (· ∉ S) = e₁ + e₂.filter (· ∉ S) := by
    ext i; by_cases hi : i ∈ S <;> simp [hi, he₁ i]
  have hiff : (∀ i ∈ S, 0 ≤ (e₁ + e₂) i) ↔ ∀ i ∈ S, 0 ≤ e₂ i :=
    forall₂_congr fun i hi ↦ by simp [he₁ i hi]
  rw [single_mul_single, single_mul_single, add_comm e₂ e₁, omegaPart_single, omegaPart_single,
    omegaPart_single]
  by_cases h2 : ∀ i ∈ S, 0 ≤ e₂ i
  · simp only [ite_eq_left (hiff.mpr h2), ite_eq_left h2, single_mul_single, hfilt]
    exact ⟨trivial, by rw [add_comm e₁]⟩
  · simp only [ite_eq_right (mt hiff.mp h2), ite_eq_right h2, mul_zero, zero_mul, and_self]

/-- Left projection formula for `AddMonoidAlgebra.omegaPart`: factors independent of `S` pull out
on the left. -/
theorem omegaPart_mul_of_isIndepOf {S : Set ι} {p : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hp : IsIndepOf S p) (q : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R S (p * q) = p * omegaPart R S q := by
  rw [← p.sum_coeff_single]; simp only [Finsupp.sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  induction q using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  | single e₂ r₂ => exact (omegaPart_single_mul_of_eq_zero (hp e₁ he₁) _ r₂).1

/-- Right projection formula for `AddMonoidAlgebra.omegaPart`: factors independent of `S` pull out
on the right. -/
theorem omegaPart_mul_of_isIndepOf_right {S : Set ι} {p : AddMonoidAlgebra R (ι →₀ ℤ)}
    (hp : IsIndepOf S p) (q : AddMonoidAlgebra R (ι →₀ ℤ)) :
    omegaPart R S (q * p) = omegaPart R S q * p := by
  rw [← p.sum_coeff_single]; simp only [Finsupp.sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  induction q using induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
  | single e₂ r₂ => exact (omegaPart_single_mul_of_eq_zero (hp e₁ he₁) _ r₂).2

end Semiring

section CommSemiring

theorem IsIndepOf.prod {R ι κ : Type*} [CommSemiring R] {S : Set ι} {s : Finset κ}
    {f : κ → AddMonoidAlgebra R (ι →₀ ℤ)} (hf : ∀ k ∈ s, IsIndepOf S (f k)) :
    IsIndepOf S (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

end CommSemiring

/-- Sharpness witness for the projection formula: without `IsIndepOf {0} p`, `omegaPart` need not
pull `p` outside a product (`λ₀ * λ₀⁻¹ = 1` survives while `λ₀⁻¹` is annihilated). -/
theorem omegaPart_mul_ne_of_not_isIndepOf_int :
    omegaPart ℤ ({0} : Set ℕ)
      (single (Finsupp.single (0 : ℕ) (1 : ℤ)) (1 : ℤ) *
        single (Finsupp.single (0 : ℕ) (-1 : ℤ)) (1 : ℤ)) ≠
      single (Finsupp.single (0 : ℕ) (1 : ℤ)) (1 : ℤ) *
        omegaPart ℤ ({0} : Set ℕ) (single (Finsupp.single (0 : ℕ) (-1 : ℤ)) (1 : ℤ)) := by
  have hadd : Finsupp.single (0 : ℕ) (1 : ℤ) + Finsupp.single (0 : ℕ) (-1 : ℤ) = 0 := by
    ext i; by_cases hi : i = 0 <;> simp [hi]
  rw [single_mul_single, hadd, one_mul, omegaPart_single_zero, omegaPart_singleton_single]
  simp only [Finsupp.single_eq_same, show ¬ ((0 : ℤ) ≤ -1) by omega, ↓reduceIte, mul_zero]
  intro h; have := congrArg (fun x : AddMonoidAlgebra ℤ (ℕ →₀ ℤ) ↦ x.coeff 0) h; simp at this

end AddMonoidAlgebra

/-! ### MacMahon's $\Omega_\ge$ operator on univariate Laurent polynomials -/

namespace LaurentPolynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- MacMahon's $\Omega_\ge$ operator on `LaurentPolynomial R`, retaining and summing coefficients
of all nonnegative powers `T n` (`0 ≤ n`). -/
noncomputable def omegaGe : LaurentPolynomial R →ₗ[R] R :=
  (Finsupp.lsum ℕ fun n : ℤ ↦ if 0 ≤ n then LinearMap.id else 0).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Definitional expansion of `LaurentPolynomial.omegaGe` as a `Finsupp.sum`. -/
theorem omegaGe_def (p : LaurentPolynomial R) :
    omegaGe R p = p.coeff.sum fun n r ↦ if 0 ≤ n then r else 0 := by
  rw [omegaGe]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    AddMonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun n _ ↦ ?_
  by_cases h : 0 ≤ n
  · rw [ite_eq_left h, ite_eq_left h, LinearMap.id_apply]
  · rw [ite_eq_right h, ite_eq_right h, LinearMap.zero_apply]

@[simp, grind =]
theorem omegaGe_C_mul_T (r : R) (n : ℤ) : omegaGe R (C r * T n) = if 0 ≤ n then r else 0 := by
  rw [← single_eq_C_mul_T, omegaGe_def, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  split_ifs <;> rfl

@[simp, grind =]
theorem omegaGe_T (n : ℤ) : omegaGe R (T n) = if 0 ≤ n then 1 else 0 := by
  simpa using omegaGe_C_mul_T R 1 n

@[simp, grind =]
theorem omegaGe_C (r : R) : omegaGe R (C r) = r := by simpa using omegaGe_C_mul_T R r 0

@[simp]
theorem omegaGe_one : omegaGe R 1 = 1 := by simpa using omegaGe_C R 1

end Semiring

/-- Positive evaluation witness: `LaurentPolynomial.omegaGe ℤ (T 1) = 1`. -/
theorem omegaGe_T_one_int : omegaGe ℤ (T 1) = 1 := by simp

/-- Negative-exponent annihilation witness: `LaurentPolynomial.omegaGe ℤ (T (-1)) = 0`. -/
theorem omegaGe_T_neg_one_int : omegaGe ℤ (T (-1)) = 0 := by simp

/-- Non-multiplicativity witness over `ℤ`: `omegaGe ℤ (T 1 * T (-1)) = 1 ≠ 1 * 0`. -/
theorem omegaGe_mul_ne_int :
    omegaGe ℤ (T 1 * T (-1)) ≠ omegaGe ℤ (T 1) * omegaGe ℤ (T (-1)) := by
  rw [← T_add]; simp

end LaurentPolynomial

/-! ### Lifted $\Omega_\ge$ operators on formal power series -/

namespace PowerSeries

section Semiring

variable (R : Type*) [Semiring R] {ι : Type*}

/-- Coefficientwise lift of `AddMonoidAlgebra.omegaPart R S` to univariate formal power series. -/
@[expose]
noncomputable def omegaPart (S : Set ι) :
    PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ)) →ₗ[R]
      PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ)) where
  toFun f := PowerSeries.mk fun n ↦ AddMonoidAlgebra.omegaPart R S (coeff n f)
  map_add' f g := PowerSeries.ext fun n ↦ by simp
  map_smul' r f := PowerSeries.ext fun n ↦ by simp

/-- Coefficientwise lift of `AddMonoidAlgebra.omegaGe R` to univariate formal power series. -/
@[expose]
noncomputable def omegaGe :
    PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ)) →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun n ↦ AddMonoidAlgebra.omegaGe R (coeff n f)
  map_add' f g := PowerSeries.ext fun n ↦ by simp
  map_smul' r f := PowerSeries.ext fun n ↦ by simp

/-- Definitional expansion of `PowerSeries.omegaPart`. -/
theorem omegaPart_def (S : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R S f = PowerSeries.mk fun n ↦ AddMonoidAlgebra.omegaPart R S (coeff n f) := rfl

/-- Definitional expansion of `PowerSeries.omegaGe`. -/
theorem omegaGe_def (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaGe R f = PowerSeries.mk fun n ↦ AddMonoidAlgebra.omegaGe R (coeff n f) := rfl

@[simp, grind =]
theorem coeff_omegaPart (S : Set ι) (n : ℕ) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    coeff n (omegaPart R S f) = AddMonoidAlgebra.omegaPart R S (coeff n f) := by
  simp [omegaPart_def]

@[simp, grind =]
theorem coeff_omegaGe (n : ℕ) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    coeff n (omegaGe R f) = AddMonoidAlgebra.omegaGe R (coeff n f) := by simp [omegaGe_def]

@[simp]
theorem omegaPart_empty (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R (∅ : Set ι) f = f := PowerSeries.ext fun n ↦ by simp

/-- Sequential elimination (Fubini law) for `PowerSeries.omegaPart`. -/
theorem omegaPart_union (S T : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R T (omegaPart R S f) = omegaPart R (S ∪ T) f :=
  PowerSeries.ext fun n ↦ by simp [AddMonoidAlgebra.omegaPart_union]

/-- Commutativity of partial $\Omega_\ge$ eliminations on formal power series. -/
theorem omegaPart_comm (S T : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R T (omegaPart R S f) = omegaPart R S (omegaPart R T f) := by
  rw [omegaPart_union, omegaPart_union, Set.union_comm]

@[simp]
theorem omegaPart_idem (S : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R S (omegaPart R S f) = omegaPart R S f := by rw [omegaPart_union, Set.union_self]

@[simp]
theorem omegaGe_omegaPart (S : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaGe R (omegaPart R S f) = omegaGe R f := PowerSeries.ext fun n ↦ by simp

/-- Applying `PowerSeries.omegaGe` to a parameter-free power series embedded via `single 0`
recovers the original series. -/
@[simp]
theorem omegaGe_map_single_zero (f : PowerSeries R) :
    omegaGe R (PowerSeries.map (AddMonoidAlgebra.singleZeroRingHom (M := ι →₀ ℤ)) f) = f :=
  PowerSeries.ext fun n ↦ by simp

variable {R}

/-- A formal power series `f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))` is independent of `S` if
every coefficient `coeff n f` is independent of `S`. -/
@[expose]
def IsIndepOf (S : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) : Prop :=
  ∀ n : ℕ, AddMonoidAlgebra.IsIndepOf S (coeff n f)

/-- Definitional unfolding of `PowerSeries.IsIndepOf`. -/
theorem isIndepOf_def {S : Set ι} {f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))} :
    IsIndepOf S f ↔ ∀ n : ℕ, AddMonoidAlgebra.IsIndepOf S (coeff n f) := Iff.rfl

@[simp]
theorem isIndepOf_zero (S : Set ι) :
    IsIndepOf S (0 : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) := fun _ ↦ by simp

@[simp]
theorem isIndepOf_one (S : Set ι) :
    IsIndepOf S (1 : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) := fun n ↦ by cases n <;> simp

@[simp]
theorem isIndepOf_X (S : Set ι) :
    IsIndepOf S (X : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) := fun n ↦ by
  by_cases hn : n = 1 <;> simp [coeff_X, hn]

@[simp]
theorem isIndepOf_X_pow (S : Set ι) (k : ℕ) :
    IsIndepOf S ((X : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) ^ k) := fun n ↦ by
  by_cases hn : n = k <;> simp [coeff_X_pow, hn]

@[simp]
theorem isIndepOf_C_iff {S : Set ι} {p : AddMonoidAlgebra R (ι →₀ ℤ)} :
    IsIndepOf S (C p) ↔ AddMonoidAlgebra.IsIndepOf S p :=
  ⟨fun h ↦ by simpa using h 0, fun hp n ↦ by cases n <;> simp [hp]⟩

theorem IsIndepOf.add {S : Set ι} {f g : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))}
    (hf : IsIndepOf S f) (hg : IsIndepOf S g) : IsIndepOf S (f + g) := fun n ↦ by
  rw [map_add]; exact (hf n).add (hg n)

theorem IsIndepOf.mul {S : Set ι} {f g : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))}
    (hf : IsIndepOf S f) (hg : IsIndepOf S g) : IsIndepOf S (f * g) := fun n ↦ by
  rw [coeff_mul]; exact AddMonoidAlgebra.IsIndepOf.sum fun p _ ↦ (hf p.1).mul (hg p.2)

theorem IsIndepOf.pow {S : Set ι} {f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))}
    (hf : IsIndepOf S f) (k : ℕ) : IsIndepOf S (f ^ k) := by
  induction k with | zero => simp | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem IsIndepOf.smul {S : Set ι} {f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))}
    (r : R) (hf : IsIndepOf S f) : IsIndepOf S (r • f) := fun n ↦ (hf n).smul r

@[simp]
theorem isIndepOf_omegaPart (S : Set ι) (f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    IsIndepOf S (omegaPart R S f) := fun n ↦ by
  rw [coeff_omegaPart]; exact AddMonoidAlgebra.isIndepOf_omegaPart S _

/-- Left projection formula for `PowerSeries.omegaPart`: a series independent of `S` pulls out
on the left. -/
theorem omegaPart_mul_of_isIndepOf {S : Set ι} {f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))}
    (hf : IsIndepOf S f) (g : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R S (f * g) = f * omegaPart R S g :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_omegaPart, coeff_mul, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [coeff_omegaPart]; exact AddMonoidAlgebra.omegaPart_mul_of_isIndepOf (hf p.1) (coeff p.2 g)

/-- Right projection formula for `PowerSeries.omegaPart`: a series independent of `S` pulls out
on the right. -/
theorem omegaPart_mul_of_isIndepOf_right {S : Set ι} {f : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))}
    (hf : IsIndepOf S f) (g : PowerSeries (AddMonoidAlgebra R (ι →₀ ℤ))) :
    omegaPart R S (g * f) = omegaPart R S g * f :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_omegaPart, coeff_mul, coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [coeff_omegaPart]
      exact AddMonoidAlgebra.omegaPart_mul_of_isIndepOf_right (hf p.2) (coeff p.1 g)

end Semiring

/-! ### Weighted geometric series factors -/

section GeomXSeries

variable {A : Type*}

/-- Weighted geometric formal power series `∑ k ≥ 0, u ^ k * X ^ (k * d)` for `d > 0`, totalized
to `0` when `d = 0`. -/
@[expose]
noncomputable def geomXSeries [Semiring A] (u : A) (d : ℕ) : PowerSeries A :=
  PowerSeries.mk fun N ↦ if d = 0 then 0 else if d ∣ N then u ^ (N / d) else 0

/-- Definitional expansion of `PowerSeries.geomXSeries`. -/
theorem geomXSeries_def [Semiring A] (u : A) (d : ℕ) :
    geomXSeries u d =
      PowerSeries.mk fun N ↦ if d = 0 then 0 else if d ∣ N then u ^ (N / d) else 0 := rfl

@[simp, grind =]
theorem coeff_geomXSeries [Semiring A] (u : A) (d N : ℕ) :
    coeff N (geomXSeries u d) = if d = 0 then 0 else if d ∣ N then u ^ (N / d) else 0 := by
  simp [geomXSeries_def]

@[simp]
theorem geomXSeries_zero [Semiring A] (u : A) : geomXSeries u 0 = 0 :=
  PowerSeries.ext fun _ ↦ by simp

/-- At step `d = 1`, `PowerSeries.geomXSeries u 1` coincides with `PowerSeries.mk (u ^ ·)`. -/
theorem geomXSeries_one [Semiring A] (u : A) :
    geomXSeries u 1 = PowerSeries.mk fun n ↦ u ^ n := PowerSeries.ext fun _ ↦ by simp

theorem coeff_geomXSeries_of_pos [Semiring A] (u : A) {d : ℕ} (hd : 0 < d) (N : ℕ) :
    coeff N (geomXSeries u d) = if d ∣ N then u ^ (N / d) else 0 := by simp [hd.ne']

/-- Shift recurrence `geomXSeries u d = 1 + C u * X ^ d * geomXSeries u d` for `0 < d`. -/
theorem geomXSeries_eq_one_add_mul [Semiring A] (u : A) {d : ℕ} (hd : 0 < d) :
    geomXSeries u d = 1 + C u * X ^ d * geomXSeries u d :=
  PowerSeries.ext fun N ↦ by
    rw [map_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hN0 : N = 0
    · subst hN0; simp [hd.ne', not_le.mpr hd]
    · rw [coeff_one, ite_eq_right hN0, zero_add]
      by_cases hle : d ≤ N
      · rw [ite_eq_left hle, coeff_geomXSeries_of_pos u hd, coeff_geomXSeries_of_pos u hd]
        have hdvd : d ∣ N ↔ d ∣ N - d := (Nat.dvd_sub_iff_left hle dvd_rfl).symm
        by_cases h : d ∣ N
        · obtain ⟨_ | k, rfl⟩ := h
          · exact absurd (mul_zero d) hN0
          · have hsub : d * (k + 1) - d = d * k := by rw [mul_add, mul_one, Nat.add_sub_cancel]
            rw [ite_eq_left (dvd_mul_right d (k + 1)),
              ite_eq_left (hdvd.mp (dvd_mul_right d (k + 1))), hsub,
              Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, pow_succ']
        · rw [ite_eq_right h, ite_eq_right (mt hdvd.mpr h), mul_zero]
      · rw [ite_eq_right hle, coeff_geomXSeries_of_pos u hd, mul_zero,
          ite_eq_right fun hdvd ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd)]

/-- Over any ring `A`, `geomXSeries u d` is a right inverse of `1 - C u * X ^ d` for `0 < d`. -/
theorem one_sub_C_mul_X_pow_mul_geomXSeries [Ring A] (u : A) {d : ℕ} (hd : 0 < d) :
    (1 - C u * X ^ d) * geomXSeries u d = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]; exact geomXSeries_eq_one_add_mul u hd

/-- Over any ring `A`, `geomXSeries u d` is a left inverse of `1 - C u * X ^ d` for `0 < d`. -/
theorem geomXSeries_mul_one_sub_C_mul_X_pow [Ring A] (u : A) {d : ℕ} (hd : 0 < d) :
    geomXSeries u d * (1 - C u * X ^ d) = 1 := by
  have hcomm : geomXSeries u d * (C u * X ^ d) = C u * X ^ d * geomXSeries u d :=
    PowerSeries.ext fun N ↦ by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ← mul_assoc, coeff_mul_X_pow']
      by_cases hle : d ≤ N
      · rw [ite_eq_left hle, ite_eq_left hle, coeff_mul_C, coeff_geomXSeries_of_pos u hd]
        split_ifs <;> [exact (Commute.pow_self u _).eq; simp]
      · simp [hle]
  rw [mul_sub, mul_one, hcomm, sub_eq_iff_eq_add]; exact geomXSeries_eq_one_add_mul u hd

/-- Over any ring `A`, `geomXSeries u d` equals `Ring.inverse (1 - C u * X ^ d)` for `0 < d`. -/
theorem geomXSeries_eq_ringInverse [Ring A] (u : A) {d : ℕ} (hd : 0 < d) :
    geomXSeries u d = Ring.inverse (1 - C u * X ^ d) :=
  (Ring.inverse_unit ⟨1 - C u * X ^ d, geomXSeries u d,
    one_sub_C_mul_X_pow_mul_geomXSeries u hd, geomXSeries_mul_one_sub_C_mul_X_pow u hd⟩).symm

/-- Support independence of `u` propagates to `geomXSeries u d`. -/
theorem isIndepOf_geomXSeries {R : Type*} [Semiring R] {ι : Type*} {S : Set ι}
    {u : AddMonoidAlgebra R (ι →₀ ℤ)} (hu : AddMonoidAlgebra.IsIndepOf S u) (d : ℕ) :
    IsIndepOf S (geomXSeries u d) := fun N ↦ by
  rw [coeff_geomXSeries]
  split_ifs
  · exact AddMonoidAlgebra.isIndepOf_zero S
  · exact hu.pow _
  · exact AddMonoidAlgebra.isIndepOf_zero S

end GeomXSeries

/-! ### MacMahon's fundamental Diophantine counting theorem -/

section Diophantine

private noncomputable def weightedCompFinset {κ : Type*} [Fintype κ]
    (w : κ → ℕ) (N : ℕ) : Finset (κ → ℕ) := by
  classical
  exact ((Finset.finsuppAntidiag (Finset.univ : Finset κ) N).filter
    fun l ↦ ∀ j, w j ∣ l j).image fun l j ↦ l j / w j

private lemma mem_weightedCompFinset {κ : Type*} [Fintype κ] {w : κ → ℕ}
    (hw : ∀ j, 0 < w j) {N : ℕ} {a : κ → ℕ} :
    a ∈ weightedCompFinset w N ↔ ∑ j, a j * w j = N := by
  classical
  simp only [weightedCompFinset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  constructor
  · rintro ⟨l, ⟨hl, hdvd⟩, rfl⟩
    exact (Finset.sum_congr rfl fun j _ ↦ Nat.div_mul_cancel (hdvd j)).trans hl
  · intro ha
    exact ⟨Finsupp.equivFunOnFinite.symm fun j ↦ a j * w j, ⟨by simpa using ha, fun _ ↦ by simp⟩,
      funext fun j ↦ by simpa using Nat.mul_div_cancel (a j) (hw j)⟩

private lemma coeff_prod_geomXSeries {A κ : Type*} [CommSemiring A] [Fintype κ]
    (u : κ → A) {w : κ → ℕ} (hw : ∀ j, 0 < w j) (N : ℕ) :
    coeff N (∏ j : κ, geomXSeries (u j) (w j)) =
      ∑ a ∈ weightedCompFinset w N, ∏ j : κ, u j ^ a j := by
  classical
  rw [PowerSeries.coeff_prod]
  have hfilter :
      ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset κ) N,
          ∏ j : κ, coeff (l j) (geomXSeries (u j) (w j)) =
        ∑ l ∈ (Finset.finsuppAntidiag (Finset.univ : Finset κ) N).filter
            (fun l ↦ ∀ j, w j ∣ l j), ∏ j : κ, u j ^ (l j / w j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : ∀ j, w j ∣ l j
    · rw [ite_eq_left h]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [coeff_geomXSeries_of_pos _ (hw j), ite_eq_left (h j)]
    · rw [ite_eq_right h]; push Not at h; obtain ⟨j₀, hj₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [coeff_geomXSeries_of_pos _ (hw j₀), ite_eq_right hj₀])
  rw [hfilter, weightedCompFinset, Finset.sum_image]
  intro l₁ hl₁ l₂ hl₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
  ext j; have hj : l₁ j / w j = l₂ j / w j := congrFun heq j
  rw [← Nat.div_mul_cancel (hl₁.2 j), ← Nat.div_mul_cancel (hl₂.2 j), hj]

private lemma prod_single_pow_eq {R ι κ : Type*} [CommSemiring R] [Finite ι] [Fintype κ]
    (A : ι → κ → ℤ) (a : κ → ℕ) :
    (∏ j : κ,
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) ^ a j) =
      AddMonoidAlgebra.single
        (Finsupp.equivFunOnFinite.symm fun r ↦ ∑ j : κ, (a j : ℤ) * A r j) (1 : R) := by
  suffices ∀ s : Finset κ,
      (∏ j ∈ s, (AddMonoidAlgebra.single
        (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) ^ a j) =
        AddMonoidAlgebra.single
          (Finsupp.equivFunOnFinite.symm fun r ↦ ∑ j ∈ s, (a j : ℤ) * A r j) (1 : R) from
    this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, AddMonoidAlgebra.one_def]; congr 1; ext r; simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ext r; simp [Finset.sum_insert hj]

/-- **General shifted MacMahon Diophantine counting theorem**: for positive weights `w : κ → ℕ`,
integer constraint matrix `A : ι → κ → ℤ`, and lower-bound shift `c : κ → ℕ`, the `N`-th
coefficient of `omegaGe` applied to the shifted product of weighted geometric series equals the
cardinality of nonnegative integer solutions `a : κ → ℕ` with `∑ j, a j * w j = N`,
`∀ j, c j ≤ a j`, and `∀ r, 0 ≤ ∑ j, (a j : ℤ) * A r j`. -/
theorem coeff_omegaGe_shift_prod_geomXSeries (R : Type*) [CommSemiring R] {ι κ : Type*}
    [Finite ι] [Fintype κ] (w : κ → ℕ) (hw : ∀ j, 0 < w j) (A : ι → κ → ℤ)
    (c : κ → ℕ) (N : ℕ) :
    coeff N (omegaGe R
      (C (∏ j : κ,
          (AddMonoidAlgebra.single
            (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) ^ c j) *
        X ^ (∑ j : κ, c j * w j) *
        ∏ j : κ, geomXSeries
          (AddMonoidAlgebra.single
            (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) (w j))) =
      (Nat.card {a : κ → ℕ //
        ∑ j, a j * w j = N ∧ (∀ j, c j ≤ a j) ∧
          ∀ r : ι, 0 ≤ ∑ j, (a j : ℤ) * A r j} : R) := by
  classical
  set shift := ∑ j : κ, c j * w j
  rw [coeff_omegaGe, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hle : shift ≤ N
  · rw [ite_eq_left hle, coeff_prod_geomXSeries _ hw, Finset.mul_sum, map_sum]
    have hterm : ∀ b : κ → ℕ,
        AddMonoidAlgebra.omegaGe R
          ((∏ j : κ, (AddMonoidAlgebra.single
              (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) ^ c j) *
            ∏ j : κ, (AddMonoidAlgebra.single
              (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) ^ b j) =
          if ∀ r : ι, 0 ≤ ∑ j : κ, ((c j + b j : ℕ) : ℤ) * A r j then (1 : R) else 0 := fun b ↦ by
      rw [← Finset.prod_mul_distrib]; simp_rw [← pow_add]
      rw [prod_single_pow_eq, AddMonoidAlgebra.omegaGe_single]; simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    let S := (weightedCompFinset w (N - shift)).filter
      fun b ↦ ∀ r : ι, 0 ≤ ∑ j : κ, ((c j + b j : ℕ) : ℤ) * A r j
    have hequiv : {b // b ∈ S} ≃ {a : κ → ℕ //
        ∑ j, a j * w j = N ∧ (∀ j, c j ≤ a j) ∧ ∀ r : ι, 0 ≤ ∑ j, (a j : ℤ) * A r j} :=
      { toFun := fun ⟨b, hb⟩ ↦ ⟨fun j ↦ c j + b j, by
          simp only [S, Finset.mem_filter, mem_weightedCompFinset hw] at hb
          refine ⟨?_, fun j ↦ Nat.le_add_right _ _, hb.2⟩
          simp_rw [add_mul, Finset.sum_add_distrib, hb.1]; exact Nat.add_sub_of_le hle⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨fun j ↦ a j - c j, by
          simp only [S, Finset.mem_filter, mem_weightedCompFinset hw]
          refine ⟨?_, fun r ↦ ?_⟩
          · have hadd : (∑ j, c j * w j) + ∑ j, (a j - c j) * w j = N := by
              rw [← Finset.sum_add_distrib, ← ha.1]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← add_mul, Nat.add_sub_of_le (ha.2.1 j)]
            omega
          · convert ha.2.2 r using 2 with j; rw [Nat.add_sub_of_le (ha.2.1 j)]⟩
        left_inv := fun ⟨b, _⟩ ↦ by ext j; exact Nat.add_sub_cancel_left (c j) (b j)
        right_inv := fun ⟨a, ha⟩ ↦ by ext j; exact Nat.add_sub_of_le (ha.2.1 j) }
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card, Nat.card_congr hequiv]
  · rw [ite_eq_right hle, mul_zero, map_zero]
    have : IsEmpty {a : κ → ℕ //
        ∑ j, a j * w j = N ∧ (∀ j, c j ≤ a j) ∧ ∀ r : ι, 0 ≤ ∑ j, (a j : ℤ) * A r j} :=
      ⟨fun ⟨a, hsum, hge, _⟩ ↦ hle (hsum ▸ Finset.sum_le_sum fun j _ ↦
        Nat.mul_le_mul_right (w j) (hge j))⟩
    simp

/-- **MacMahon's Fundamental Diophantine Counting Theorem**: for positive weights `w : κ → ℕ` and
integer constraint matrix `A : ι → κ → ℤ`, the `N`-th coefficient of `PowerSeries.omegaGe R`
applied to `∏ j, geomXSeries (single (A · j) 1) (w j)` counts nonnegative integer solutions
`a : κ → ℕ` to `∑ j, a j * w j = N` satisfying `∀ r, 0 ≤ ∑ j, (a j : ℤ) * A r j`. -/
theorem coeff_omegaGe_prod_geomXSeries (R : Type*) [CommSemiring R] {ι κ : Type*}
    [Finite ι] [Fintype κ] (w : κ → ℕ) (hw : ∀ j, 0 < w j) (A : ι → κ → ℤ) (N : ℕ) :
    coeff N (omegaGe R
      (∏ j : κ, geomXSeries
        (AddMonoidAlgebra.single
          (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) (w j))) =
      (Nat.card {a : κ → ℕ //
        ∑ j, a j * w j = N ∧ ∀ r : ι, 0 ≤ ∑ j, (a j : ℤ) * A r j} : R) := by
  have h := coeff_omegaGe_shift_prod_geomXSeries R w hw A (fun _ ↦ 0) N
  simp only [pow_zero, Finset.prod_const_one, map_one, zero_mul, Finset.sum_const_zero,
    one_mul] at h
  rw [h]; congr 1
  exact Nat.card_congr ⟨fun ⟨a, h1, _, h3⟩ ↦ ⟨a, h1, h3⟩,
    fun ⟨a, h1, h3⟩ ↦ ⟨a, h1, fun _ ↦ Nat.zero_le _, h3⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Shifted single-variable lower-bound variant**: multiplying inside `PowerSeries.omegaGe` by
`C (mon j₀) * X ^ (w j₀)` counts Diophantine solutions with the extra lower bound `1 ≤ a j₀`. -/
theorem coeff_omegaGe_mul_prod_geomXSeries (R : Type*) [CommSemiring R] {ι κ : Type*}
    [Finite ι] [Fintype κ] (w : κ → ℕ) (hw : ∀ j, 0 < w j) (A : ι → κ → ℤ)
    (j₀ : κ) (N : ℕ) :
    coeff N (omegaGe R
      (C (AddMonoidAlgebra.single
          (Finsupp.equivFunOnFinite.symm fun r ↦ A r j₀) (1 : R)) *
        X ^ w j₀ *
        ∏ j : κ, geomXSeries
          (AddMonoidAlgebra.single
            (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) (w j))) =
      (Nat.card {a : κ → ℕ //
        ∑ j, a j * w j = N ∧ 1 ≤ a j₀ ∧ ∀ r : ι, 0 ≤ ∑ j, (a j : ℤ) * A r j} : R) := by
  classical
  let c : κ → ℕ := fun j ↦ if j = j₀ then 1 else 0
  have h := coeff_omegaGe_shift_prod_geomXSeries R w hw A c N
  have hprod :
      (∏ j : κ, (AddMonoidAlgebra.single
          (Finsupp.equivFunOnFinite.symm fun r ↦ A r j) (1 : R)) ^ c j) =
        AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm fun r ↦ A r j₀) (1 : R) := by
    rw [Finset.prod_eq_single j₀] <;> [simp [c]; (intro j _ hj; simp [c, hj]);
      (intro hj; exact absurd (Finset.mem_univ j₀) hj)]
  have hsum : ∑ j : κ, c j * w j = w j₀ := by
    rw [Finset.sum_eq_single j₀] <;> [simp [c]; (intro j _ hj; simp [c, hj]);
      (intro hj; exact absurd (Finset.mem_univ j₀) hj)]
  rw [hprod, hsum] at h; rw [h]; congr 1
  refine Nat.card_congr ⟨fun ⟨a, h1, h2, h3⟩ ↦ ⟨a, h1, by simpa [c] using h2 j₀, h3⟩,
    fun ⟨a, h1, h2, h3⟩ ↦ ⟨a, h1, fun j ↦ ?_, h3⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  by_cases hj : j = j₀
  · subst hj; simpa [c] using h2
  · simp [c, hj]

end Diophantine

/-! ### MacMahon's master one-step elimination identities -/

section MasterElimination

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ]

private lemma prod_lamInv_pow (i₀ : ι) (a : κ → ℕ) :
    (∏ j : κ, (AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R)) ^ a j) =
      AddMonoidAlgebra.single (Finsupp.single i₀ (-(∑ j : κ, a j : ℕ) : ℤ)) (1 : R) := by
  suffices ∀ s : Finset κ,
      (∏ j ∈ s, (AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R)) ^ a j) =
        AddMonoidAlgebra.single (Finsupp.single i₀ (-(∑ j ∈ s, a j : ℕ) : ℤ)) (1 : R) from
    this Finset.univ
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, one_mul, Finset.sum_insert hj]
    congr 1; ext k; by_cases hk : k = i₀
    · subst hk; simp; ring
    · simp [hk]

private lemma omegaPart_singleton_mul_lam_pow (i₀ : ι) (m : ℕ) (a : κ → ℕ)
    {w : AddMonoidAlgebra R (ι →₀ ℤ)} (hw : AddMonoidAlgebra.IsIndepOf {i₀} w) :
    AddMonoidAlgebra.omegaPart R {i₀}
      ((AddMonoidAlgebra.single (Finsupp.single i₀ (1 : ℤ)) (1 : R)) ^ m *
        (∏ j : κ, (AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R)) ^ a j) * w) =
      if ∑ j : κ, a j ≤ m then w else 0 := by
  rw [AddMonoidAlgebra.omegaPart_mul_of_isIndepOf_right hw, prod_lamInv_pow,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, one_mul]
  have hsum : m • Finsupp.single i₀ (1 : ℤ) + Finsupp.single i₀ (-(∑ j : κ, a j : ℕ) : ℤ) =
      Finsupp.single i₀ ((m : ℤ) - (∑ j : κ, a j : ℕ)) := by
    ext j; by_cases hj : j = i₀ <;> simp [hj, sub_eq_add_neg]
  rw [hsum, AddMonoidAlgebra.omegaPart_singleton_single, Finsupp.single_eq_same,
    Finsupp.erase_single]
  by_cases hle : ∑ j : κ, a j ≤ m
  · rw [ite_eq_left (by omega), ite_eq_left hle, ← AddMonoidAlgebra.one_def, one_mul]
  · rw [ite_eq_right (by omega), ite_eq_right hle, zero_mul]

/-- **MacMahon's Master One-Step Elimination Identity** on `PowerSeries`: eliminating a variable
`i₀` appearing as `λ` in one geometric factor and as `λ⁻¹` in finitely many geometric factors
merges the `+1`-exponent factor into each `-1`-exponent factor. -/
theorem omegaPart_singleton_elim (i₀ : ι) {d₀ : ℕ} (hd₀ : 0 < d₀)
    {u₀ : AddMonoidAlgebra R (ι →₀ ℤ)} (hu₀ : AddMonoidAlgebra.IsIndepOf {i₀} u₀)
    {d : κ → ℕ} (hd : ∀ j, 0 < d j)
    {v : κ → AddMonoidAlgebra R (ι →₀ ℤ)} (hv : ∀ j, AddMonoidAlgebra.IsIndepOf {i₀} (v j)) :
    omegaPart R {i₀}
      (geomXSeries (AddMonoidAlgebra.single (Finsupp.single i₀ (1 : ℤ)) (1 : R) * u₀) d₀ *
        ∏ j : κ, geomXSeries
          (AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R) * v j) (d j)) =
      geomXSeries u₀ d₀ *
        ∏ j : κ, geomXSeries (u₀ * v j) (d₀ + d j) := by
  classical
  set lam := AddMonoidAlgebra.single (Finsupp.single i₀ (1 : ℤ)) (1 : R)
  set lamInv := AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R)
  let U := Option.elim' (lam * u₀) fun j ↦ lamInv * v j
  let D := Option.elim' d₀ d
  let U' := Option.elim' u₀ fun j ↦ u₀ * v j
  let D' := Option.elim' d₀ fun j ↦ d₀ + d j
  have hD : ∀ k : Option κ, 0 < D k := fun k ↦ by
    cases k with | none => exact hd₀ | some j => exact hd j
  have hD' : ∀ k : Option κ, 0 < D' k := fun k ↦ by
    cases k with | none => exact hd₀ | some j => exact Nat.add_pos_left hd₀ (d j)
  have hL : geomXSeries (lam * u₀) d₀ * ∏ j : κ, geomXSeries (lamInv * v j) (d j) =
      ∏ k : Option κ, geomXSeries (U k) (D k) :=
    (Fintype.prod_option fun k ↦ geomXSeries (U k) (D k)).symm
  have hR : geomXSeries u₀ d₀ * ∏ j : κ, geomXSeries (u₀ * v j) (d₀ + d j) =
      ∏ k : Option κ, geomXSeries (U' k) (D' k) :=
    (Fintype.prod_option fun k ↦ geomXSeries (U' k) (D' k)).symm
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_omegaPart, hL, hR, coeff_prod_geomXSeries U hD N, coeff_prod_geomXSeries U' hD' N,
    map_sum]
  have hterm : ∀ f : Option κ → ℕ,
      AddMonoidAlgebra.omegaPart R {i₀} (∏ k : Option κ, U k ^ f k) =
        if ∑ j : κ, f (some j) ≤ f none then u₀ ^ f none * ∏ j : κ, v j ^ f (some j) else 0 := by
    intro f; rw [Fintype.prod_option]; dsimp only [U, Option.elim']
    simp_rw [mul_pow, Finset.prod_mul_distrib]
    have hrearr :
        lam ^ f none * u₀ ^ f none *
            ((∏ j : κ, lamInv ^ f (some j)) * ∏ j : κ, v j ^ f (some j)) =
          lam ^ f none * (∏ j : κ, lamInv ^ f (some j)) *
            (u₀ ^ f none * ∏ j : κ, v j ^ f (some j)) := by ring
    rw [hrearr]
    exact omegaPart_singleton_mul_lam_pow i₀ (f none) (fun j ↦ f (some j))
      ((hu₀.pow _).mul (AddMonoidAlgebra.IsIndepOf.prod fun j _ ↦ (hv j).pow _))
  simp_rw [hterm]; rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun f _ ↦ Option.elim' (f none - ∑ j : κ, f (some j)) fun j ↦ f (some j)) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, mem_weightedCompFinset hD, mem_weightedCompFinset hD'] at hf ⊢
    rw [Fintype.sum_option] at hf ⊢; dsimp only [D, D', Option.elim'] at hf ⊢
    calc (f none - ∑ j : κ, f (some j)) * d₀ + ∑ j : κ, f (some j) * (d₀ + d j)
        = (f none - ∑ j : κ, f (some j)) * d₀ + (∑ j : κ, f (some j)) * d₀ +
            ∑ j : κ, f (some j) * d j := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, add_assoc]
      _ = N := by rw [← add_mul, Nat.sub_add_cancel hf.2]; exact hf.1
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_filter] at hf₁ hf₂
    have hsome : ∀ j : κ, f₁ (some j) = f₂ (some j) := fun j ↦ congrFun heq (some j)
    have hnone : f₁ none - ∑ j : κ, f₁ (some j) = f₂ none - ∑ j : κ, f₂ (some j) :=
      congrFun heq none
    have hsum : ∑ j : κ, f₁ (some j) = ∑ j : κ, f₂ (some j) :=
      Finset.sum_congr rfl fun j _ ↦ hsome j
    ext k; cases k with | none => have := hf₁.2; have := hf₂.2; omega | some j => exact hsome j
  · intro g hg
    simp only [mem_weightedCompFinset hD'] at hg
    refine ⟨Option.elim' (g none + ∑ j : κ, g (some j)) fun j ↦ g (some j), ?_,
      funext fun k ↦ by cases k <;> simp⟩
    simp only [Finset.mem_filter, mem_weightedCompFinset hD]; refine ⟨?_, by simp⟩
    rw [Fintype.sum_option] at hg ⊢; dsimp only [D, D', Option.elim'] at hg ⊢
    calc (g none + ∑ j : κ, g (some j)) * d₀ + ∑ j : κ, g (some j) * d j
        = g none * d₀ + ((∑ j : κ, g (some j)) * d₀ + ∑ j : κ, g (some j) * d j) := by
          rw [add_mul, add_assoc]
      _ = g none * d₀ + ∑ j : κ, g (some j) * (d₀ + d j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = N := hg
  · intro f hf
    simp only [Finset.mem_filter] at hf
    rw [Fintype.prod_option]; dsimp only [U', Option.elim']
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hf.2]

/-- **Shifted one-step elimination**: multiplying the left-hand side of
`PowerSeries.omegaPart_singleton_elim` by `C (λ⁻¹ * v_extra) * X ^ d_extra` replaces `λ⁻¹` by `u₀`
and shifts the power of `X` by `d₀`. -/
theorem omegaPart_singleton_elim_mul (i₀ : ι) {d₀ : ℕ} (hd₀ : 0 < d₀)
    {u₀ : AddMonoidAlgebra R (ι →₀ ℤ)} (hu₀ : AddMonoidAlgebra.IsIndepOf {i₀} u₀)
    {d : κ → ℕ} (hd : ∀ j, 0 < d j)
    {v : κ → AddMonoidAlgebra R (ι →₀ ℤ)} (hv : ∀ j, AddMonoidAlgebra.IsIndepOf {i₀} (v j))
    {v_extra : AddMonoidAlgebra R (ι →₀ ℤ)} (hv_extra : AddMonoidAlgebra.IsIndepOf {i₀} v_extra)
    (d_extra : ℕ) :
    omegaPart R {i₀}
      (C (AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R) * v_extra) *
        X ^ d_extra *
        geomXSeries (AddMonoidAlgebra.single (Finsupp.single i₀ (1 : ℤ)) (1 : R) * u₀) d₀ *
        ∏ j : κ, geomXSeries
          (AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R) * v j) (d j)) =
      C (u₀ * v_extra) * X ^ (d₀ + d_extra) *
        geomXSeries u₀ d₀ *
        ∏ j : κ, geomXSeries (u₀ * v j) (d₀ + d j) := by
  classical
  set lam := AddMonoidAlgebra.single (Finsupp.single i₀ (1 : ℤ)) (1 : R)
  set lamInv := AddMonoidAlgebra.single (Finsupp.single i₀ (-1 : ℤ)) (1 : R)
  have hlam : lamInv * lam = 1 := by
    simp only [lamInv, lam, AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.one_def]
    congr 1; ext j; by_cases hj : j = i₀ <;> simp [hj]
  have hC : C (lamInv * v_extra) * C (lam * u₀) = C (u₀ * v_extra) := by
    rw [← map_mul]; congr 1
    calc lamInv * v_extra * (lam * u₀) = (lamInv * lam) * (u₀ * v_extra) := by ring
      _ = u₀ * v_extra := by rw [hlam, one_mul]
  have hsplit :
      C (lamInv * v_extra) * X ^ d_extra * geomXSeries (lam * u₀) d₀ *
          ∏ j : κ, geomXSeries (lamInv * v j) (d j) =
        C (lamInv * v_extra) * X ^ d_extra * (∏ j : κ, geomXSeries (lamInv * v j) (d j)) +
          (C (u₀ * v_extra) * X ^ (d₀ + d_extra)) *
            (geomXSeries (lam * u₀) d₀ * ∏ j : κ, geomXSeries (lamInv * v j) (d j)) := by
    conv_lhs => rw [geomXSeries_eq_one_add_mul (lam * u₀) hd₀]
    rw [← hC, pow_add]; ring
  rw [hsplit, map_add]
  have hkill :
      omegaPart R {i₀}
        (C (lamInv * v_extra) * X ^ d_extra * ∏ j : κ, geomXSeries (lamInv * v j) (d j)) = 0 :=
    PowerSeries.ext fun N ↦ by
      rw [coeff_omegaPart, map_zero, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hle
      · rw [coeff_prod_geomXSeries _ hd, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp_rw [mul_pow, Finset.prod_mul_distrib]
        have hrearr : lamInv * v_extra * ((∏ j : κ, lamInv ^ a j) * ∏ j : κ, v j ^ a j) =
            (lamInv * ∏ j : κ, lamInv ^ a j) * (v_extra * ∏ j : κ, v j ^ a j) := by ring
        rw [hrearr, AddMonoidAlgebra.omegaPart_mul_of_isIndepOf_right
          (hv_extra.mul (AddMonoidAlgebra.IsIndepOf.prod fun j _ ↦ (hv j).pow _)),
          prod_lamInv_pow, AddMonoidAlgebra.single_mul_single, one_mul,
          AddMonoidAlgebra.omegaPart_singleton_single]
        have hneg : ¬ (0 : ℤ) ≤
            (Finsupp.single i₀ (-1 : ℤ) + Finsupp.single i₀ (-(∑ j : κ, a j : ℕ) : ℤ)) i₀ := by
          simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
        rw [ite_eq_right hneg, zero_mul]
      · simp
  rw [hkill, zero_add, omegaPart_mul_of_isIndepOf
    ((isIndepOf_C_iff.mpr (hu₀.mul hv_extra)).mul (isIndepOf_X_pow _ _)),
    omegaPart_singleton_elim i₀ hd₀ hu₀ hd hv]
  ring

end MasterElimination

end PowerSeries

/-! ### Multivariate formal power series $\Omega_\ge$ elimination -/

namespace MvPowerSeries

section Semiring

variable (R : Type*) [Semiring R] {σ : Type*}

/-- Coefficientwise lift of `LaurentPolynomial.omegaGe R` to multivariate formal power series
over `LaurentPolynomial R`. -/
@[expose]
noncomputable def omegaGe : MvPowerSeries σ (LaurentPolynomial R) →ₗ[R] MvPowerSeries σ R where
  toFun f n := LaurentPolynomial.omegaGe R (coeff n f)
  map_add' f g := MvPowerSeries.ext fun n ↦ by
    change LaurentPolynomial.omegaGe R (f n + g n) =
      LaurentPolynomial.omegaGe R (f n) + LaurentPolynomial.omegaGe R (g n)
    exact map_add _ (f n) (g n)
  map_smul' r f := MvPowerSeries.ext fun n ↦ by
    change LaurentPolynomial.omegaGe R (r • f n) = r • LaurentPolynomial.omegaGe R (f n)
    exact map_smul _ r (f n)

/-- Definitional expansion of `MvPowerSeries.omegaGe`. -/
theorem omegaGe_def (f : MvPowerSeries σ (LaurentPolynomial R)) (n : σ →₀ ℕ) :
    coeff n (omegaGe R f) = LaurentPolynomial.omegaGe R (coeff n f) := rfl

@[simp, grind =]
theorem coeff_omegaGe (n : σ →₀ ℕ) (f : MvPowerSeries σ (LaurentPolynomial R)) :
    coeff n (omegaGe R f) = LaurentPolynomial.omegaGe R (coeff n f) := rfl

@[simp]
theorem omegaGe_map_C (f : MvPowerSeries σ R) :
    omegaGe R (MvPowerSeries.map LaurentPolynomial.C f) = f := MvPowerSeries.ext fun n ↦ by simp

end Semiring

section SymbolicElimination

variable {A σ : Type*}

private noncomputable def mvGeomSeries [Semiring A] (c : A) (m : σ →₀ ℕ) : MvPowerSeries σ A := by
  classical
  exact fun e ↦ if h : ∃ k : ℕ, e = k • m then c ^ h.choose else 0

private lemma coeff_mvGeomSeries_nsmul [Semiring A] (c : A) {m : σ →₀ ℕ} (hm : m ≠ 0) (k : ℕ) :
    coeff (k • m) (mvGeomSeries c m) = c ^ k := by
  classical
  have hex : ∃ j : ℕ, k • m = j • m := ⟨k, rfl⟩
  change (if h : ∃ j : ℕ, k • m = j • m then c ^ h.choose else 0) = c ^ k
  rw [dite_eq_left hex]; congr 1
  have ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by by_contra h; push Not at h; exact hm (Finsupp.ext h)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi)
    (by simpa using congrArg (fun f : σ →₀ ℕ ↦ f i) hex.choose_spec.symm)

private lemma coeff_mvGeomSeries_eq_zero [Semiring A] (c : A) {m e : σ →₀ ℕ}
    (he : ¬ ∃ k : ℕ, e = k • m) : coeff e (mvGeomSeries c m) = 0 := by
  classical
  change (if h : ∃ j : ℕ, e = j • m then c ^ h.choose else 0) = 0
  rw [dite_eq_right he]

private lemma ringInverse_one_sub_monomial [CommRing A] (c : A) {m : σ →₀ ℕ} (hm : m ≠ 0) :
    Ring.inverse (1 - monomial m c) = mvGeomSeries c m := by
  classical
  have hmul : (1 - monomial m c) * mvGeomSeries c m = 1 :=
    MvPowerSeries.ext fun e ↦ by
      rw [sub_mul, one_mul, map_sub, coeff_monomial_mul]
      by_cases he0 : e = 0
      · subst he0
        have hnotle : ¬ m ≤ (0 : σ →₀ ℕ) := fun hle ↦ hm (le_antisymm hle fun _ ↦ Nat.zero_le _)
        rw [ite_eq_right hnotle, sub_zero, coeff_one, ite_eq_left rfl]
        simpa using coeff_mvGeomSeries_nsmul c hm 0
      · rw [coeff_one, ite_eq_right he0]
        by_cases hex : ∃ k : ℕ, e = k • m
        · obtain ⟨k, rfl⟩ := hex
          have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ he0 (by simp [h])
          have hle : m ≤ k • m := fun i ↦ by simpa using Nat.le_mul_of_pos_left (m i) hk
          have hsub : k • m - m = (k - 1) • m := by ext i; simp [Nat.sub_mul]
          rw [ite_eq_left hle, hsub, coeff_mvGeomSeries_nsmul c hm k,
            coeff_mvGeomSeries_nsmul c hm (k - 1), ← pow_succ', Nat.sub_add_cancel hk, sub_self]
        · rw [coeff_mvGeomSeries_eq_zero c hex]
          split_ifs with hle
          · have hex' : ¬ ∃ k : ℕ, e - m = k • m := fun ⟨k, hk⟩ ↦
              hex ⟨k + 1, by rw [add_smul, one_smul, ← hk, tsub_add_cancel_of_le hle]⟩
            rw [coeff_mvGeomSeries_eq_zero c hex', mul_zero, sub_zero]
          · simp
  exact Ring.inverse_unit ⟨1 - monomial m c, mvGeomSeries c m, hmul, by rw [mul_comm, hmul]⟩

/-- Multiplying a series `F` independent of variable `a` by `mvGeomSeries c m` with `m a = 1`
determines the `a`-component uniquely as `e a • m`. -/
private lemma coeff_mul_mvGeomSeries_of_indep [Semiring A] {F : MvPowerSeries σ A} {a : σ}
    (hF : ∀ u : σ →₀ ℕ, u a ≠ 0 → coeff u F = 0) (c : A) {m : σ →₀ ℕ} (hma : m a = 1)
    (e : σ →₀ ℕ) :
    coeff e (F * mvGeomSeries c m) =
      @ite _ (e a • m ≤ e) (Classical.propDecidable _) (coeff (e - e a • m) F * c ^ e a) 0 := by
  classical
  have hm_ne : m ≠ 0 := fun h ↦ by simp [h] at hma
  rw [coeff_mul]
  by_cases hle : e a • m ≤ e
  · rw [ite_eq_left hle]
    have huv : (e - e a • m, e a • m) ∈ Finset.antidiagonal e :=
      Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le hle)
    rw [Finset.sum_eq_single (e - e a • m, e a • m)]
    · rw [coeff_mvGeomSeries_nsmul c hm_ne]
    · rintro ⟨u, v⟩ huv' hne
      rw [Finset.mem_antidiagonal] at huv'
      by_cases hv : ∃ k : ℕ, v = k • m
      · obtain ⟨k, rfl⟩ := hv
        by_cases hu : u a = 0
        · exfalso
          have hk : k = e a := by simpa [hu, hma] using congrArg (fun f : σ →₀ ℕ ↦ f a) huv'
          subst hk; apply hne
          refine Prod.ext (Finsupp.ext fun y ↦ ?_) rfl
          have hy := congrArg (fun f : σ →₀ ℕ ↦ f y) huv'
          simp only [FunLike.coe_add, Pi.add_apply] at hy
          simp only [Finsupp.coe_tsub, Pi.sub_apply]; omega
        · rw [hF u hu, zero_mul]
      · rw [coeff_mvGeomSeries_eq_zero c hv, mul_zero]
    · intro h; exact absurd huv h
  · rw [ite_eq_right hle]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv' ↦ ?_
    rw [Finset.mem_antidiagonal] at huv'
    by_cases hv : ∃ k : ℕ, v = k • m
    · obtain ⟨k, rfl⟩ := hv
      by_cases hu : u a = 0
      · exfalso
        have hk : k = e a := by simpa [hu, hma] using congrArg (fun f : σ →₀ ℕ ↦ f a) huv'
        exact hle (hk ▸ huv' ▸ le_add_self)
      · rw [hF u hu, zero_mul]
    · rw [coeff_mvGeomSeries_eq_zero c hv, mul_zero]

private lemma coeff_lhs_prod_finset {R : Type*} [CommRing R] (x₀ : σ) (s : Finset σ)
    (hx₀ : x₀ ∉ s) (e : σ →₀ ℕ) :
    coeff e
      (Ring.inverse (1 - C (LaurentPolynomial.T 1) * X x₀) *
        ∏ x ∈ s, Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X x) :
          MvPowerSeries σ (LaurentPolynomial R)) =
      @ite _ (∀ y, y ≠ x₀ → y ∉ s → e y = 0) (Classical.propDecidable _)
        (LaurentPolynomial.T ((e x₀ : ℤ) - ∑ x ∈ s, (e x : ℤ))) 0 := by
  classical
  have hC_X : ∀ (t : LaurentPolynomial R) (x : σ),
      C t * (X x : MvPowerSeries σ (LaurentPolynomial R)) = monomial (Finsupp.single x 1) t :=
    fun t x ↦ MvPowerSeries.ext fun d ↦ by
      by_cases hd : d = Finsupp.single x 1 <;> simp [coeff_C_mul, coeff_X, coeff_monomial, hd]
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [Finset.prod_empty, mul_one, hC_X,
      ringInverse_one_sub_monomial _ (Finsupp.single_ne_zero.mpr one_ne_zero)]
    by_cases hsupp : ∀ y, y ≠ x₀ → y ∉ (∅ : Finset σ) → e y = 0
    · rw [ite_eq_left hsupp, Finset.sum_empty, sub_zero]
      have he : e = e x₀ • Finsupp.single x₀ 1 := by
        ext y; by_cases hy : y = x₀
        · subst hy; simp
        · simp [hy, hsupp y hy (Finset.notMem_empty y)]
      rw [he, coeff_mvGeomSeries_nsmul _ (Finsupp.single_ne_zero.mpr one_ne_zero)]
      simp [LaurentPolynomial.T_pow]
    · rw [ite_eq_right hsupp]
      exact coeff_mvGeomSeries_eq_zero _ fun ⟨k, hk⟩ ↦ hsupp fun y hy _ ↦ by rw [hk]; simp [hy]
  | insert a s ha ih =>
    have hax₀ : a ≠ x₀ := fun h ↦ hx₀ (h ▸ Finset.mem_insert_self a s)
    have hx₀s : x₀ ∉ s := fun h ↦ hx₀ (Finset.mem_insert_of_mem h)
    have ha_inv : Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X a :
        MvPowerSeries σ (LaurentPolynomial R)) =
        mvGeomSeries (LaurentPolynomial.T (-1)) (Finsupp.single a 1) := by
      rw [hC_X, ringInverse_one_sub_monomial _ (Finsupp.single_ne_zero.mpr one_ne_zero)]
    rw [Finset.prod_insert ha, mul_left_comm,
      mul_comm (Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X a)), ha_inv,
      coeff_mul_mvGeomSeries_of_indep
        (fun u hu ↦ by rw [ih hx₀s u, ite_eq_right fun h ↦ hu (h a hax₀ ha)]) _
        (by simp : Finsupp.single a 1 a = 1)]
    have hle : e a • Finsupp.single a 1 ≤ e := fun y ↦ by
      by_cases hy : y = a
      · subst hy; simp
      · simp [hy]
    rw [ite_eq_left hle, ih hx₀s, LaurentPolynomial.T_pow, mul_neg_one]
    have hiff : (∀ y, y ≠ x₀ → y ∉ s → (e - e a • Finsupp.single a 1 : σ →₀ ℕ) y = 0) ↔
        ∀ y, y ≠ x₀ → y ∉ insert a s → e y = 0 := by
      refine ⟨fun h y hy hys ↦ ?_, fun h y hy hys ↦ ?_⟩
      · have hya : y ≠ a := fun h' ↦ hys (h' ▸ Finset.mem_insert_self a s)
        simpa [hya] using h y hy fun h' ↦ hys (Finset.mem_insert_of_mem h')
      · by_cases hya : y = a
        · subst hya; simp
        · simpa [hya] using h y hy (by simp [hya, hys])
    by_cases h2 : ∀ y, y ≠ x₀ → y ∉ insert a s → e y = 0
    · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2, ← LaurentPolynomial.T_add,
        Finset.sum_insert ha]
      have hs : ∑ x ∈ s, ((e - e a • Finsupp.single a 1 : σ →₀ ℕ) x : ℤ) = ∑ x ∈ s, (e x : ℤ) :=
        Finset.sum_congr rfl fun x hx ↦ by have hxa : x ≠ a := fun h ↦ ha (h ▸ hx); simp [hxa]
      rw [hs]; simp only [Finsupp.coe_tsub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_of_ne hax₀.symm, smul_zero, tsub_zero]
      congr 1; ring
    · rw [ite_eq_right (mt hiff.mp h2), ite_eq_right h2, zero_mul]

private lemma coeff_rhs_prod_finset {R : Type*} [CommRing R] (x₀ : σ) (s : Finset σ)
    (hx₀ : x₀ ∉ s) (e : σ →₀ ℕ) :
    coeff e
      (Ring.inverse (1 - X x₀) *
        ∏ x ∈ s, Ring.inverse (1 - X x₀ * X x) : MvPowerSeries σ R) =
      @ite _ ((∀ y, y ≠ x₀ → y ∉ s → e y = 0) ∧ ∑ x ∈ s, e x ≤ e x₀)
        (Classical.propDecidable _) (1 : R) 0 := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    rw [Finset.prod_empty, mul_one, X_def,
      ringInverse_one_sub_monomial _ (Finsupp.single_ne_zero.mpr one_ne_zero)]
    by_cases hsupp : ∀ y, y ≠ x₀ → y ∉ (∅ : Finset σ) → e y = 0
    · rw [ite_eq_left ⟨hsupp, by simp⟩]
      have he : e = e x₀ • Finsupp.single x₀ 1 := by
        ext y; by_cases hy : y = x₀
        · subst hy; simp
        · simp [hy, hsupp y hy (Finset.notMem_empty y)]
      rw [he, coeff_mvGeomSeries_nsmul _ (Finsupp.single_ne_zero.mpr one_ne_zero), one_pow]
    · rw [ite_eq_right fun h ↦ hsupp h.1]
      exact coeff_mvGeomSeries_eq_zero _ fun ⟨k, hk⟩ ↦ hsupp fun y hy _ ↦ by rw [hk]; simp [hy]
  | insert a s ha ih =>
    have hax₀ : a ≠ x₀ := fun h ↦ hx₀ (h ▸ Finset.mem_insert_self a s)
    have hx₀s : x₀ ∉ s := fun h ↦ hx₀ (Finset.mem_insert_of_mem h)
    let m : σ →₀ ℕ := Finsupp.single x₀ 1 + Finsupp.single a 1
    have hma : m a = 1 := by simp [m, hax₀]
    have ha_inv : Ring.inverse (1 - X x₀ * X a : MvPowerSeries σ R) = mvGeomSeries 1 m := by
      rw [X_def, X_def, monomial_mul_monomial, one_mul,
        ringInverse_one_sub_monomial _ fun h ↦ by simp [m, h] at hma]
    rw [Finset.prod_insert ha, mul_left_comm, mul_comm (Ring.inverse (1 - X x₀ * X a)), ha_inv,
      coeff_mul_mvGeomSeries_of_indep
        (fun u hu ↦ by rw [ih hx₀s u, ite_eq_right fun h ↦ hu (h.1 a hax₀ ha)]) 1 hma]
    have hle_iff : e a • m ≤ e ↔ e a ≤ e x₀ := by
      refine ⟨fun h ↦ by simpa [m, hax₀] using h x₀, fun h y ↦ ?_⟩
      by_cases hy1 : y = x₀
      · subst hy1; simp [m, hax₀, h]
      · by_cases hy2 : y = a
        · subst hy2; simp [m, hy1]
        · simp [m, hy1, hy2]
    by_cases hle : e a ≤ e x₀
    · rw [ite_eq_left (hle_iff.mpr hle), ih hx₀s, one_pow, mul_one]
      have hs : ∑ x ∈ s, (e - e a • m) x = ∑ x ∈ s, e x :=
        Finset.sum_congr rfl fun x hx ↦ by
          have h1 : x ≠ x₀ := fun h ↦ hx₀s (h ▸ hx)
          have h2 : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [m, h1, h2]
      have hx0 : (e - e a • m) x₀ = e x₀ - e a := by simp [m, hax₀]
      have hiff :
          ((∀ y, y ≠ x₀ → y ∉ s → (e - e a • m) y = 0) ∧
              ∑ x ∈ s, (e - e a • m) x ≤ (e - e a • m) x₀) ↔
            ((∀ y, y ≠ x₀ → y ∉ insert a s → e y = 0) ∧ ∑ x ∈ insert a s, e x ≤ e x₀) := by
        rw [hs, hx0, Finset.sum_insert ha]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun y hy hys ↦ ?_, by omega⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun y hy hys ↦ ?_, by omega⟩⟩
        · have hya : y ≠ a := fun h ↦ hys (h ▸ Finset.mem_insert_self a s)
          simpa [m, hy, hya] using h1 y hy fun h ↦ hys (Finset.mem_insert_of_mem h)
        · by_cases hya : y = a
          · subst hya; simp [m, hax₀]
          · simpa [m, hy, hya] using h1 y hy (by simp [hya, hys])
      by_cases h2 : (∀ y, y ≠ x₀ → y ∉ insert a s → e y = 0) ∧ ∑ x ∈ insert a s, e x ≤ e x₀
      · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2]
      · rw [ite_eq_right (mt hiff.mp h2), ite_eq_right h2]
    · rw [ite_eq_right (mt hle_iff.mp hle),
        ite_eq_right fun h ↦ hle (by rw [Finset.sum_insert ha] at h; omega)]

/-- **Symbolic multivariate MacMahon elimination** over an arbitrary index set `σ`: for any
distinguished variable `x₀ : σ` and finite set `s : Finset σ` with `x₀ ∉ s`,
`MvPowerSeries.omegaGe` eliminates `T` from `(1 - T X_{x₀})⁻¹ ∏_{x ∈ s} (1 - T⁻¹ X_x)⁻¹`
to produce `(1 - X_{x₀})⁻¹ ∏_{x ∈ s} (1 - X_{x₀} X_x)⁻¹`. -/
theorem omegaGe_elim_inv_one_sub_finset (R : Type*) [CommRing R] (x₀ : σ) (s : Finset σ)
    (hx₀ : x₀ ∉ s) :
    omegaGe R
      (Ring.inverse (1 - C (LaurentPolynomial.T 1) * X x₀) *
        ∏ x ∈ s, Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X x)) =
      Ring.inverse (1 - X x₀) *
        ∏ x ∈ s, Ring.inverse (1 - X x₀ * X x) :=
  MvPowerSeries.ext fun e ↦ by
    classical
    rw [coeff_omegaGe, coeff_lhs_prod_finset x₀ s hx₀ e, coeff_rhs_prod_finset x₀ s hx₀ e]
    by_cases h1 : ∀ y, y ≠ x₀ → y ∉ s → e y = 0
    · rw [ite_eq_left h1, LaurentPolynomial.omegaGe_T]
      have hsum : (∑ x ∈ s, (e x : ℤ)) = ((∑ x ∈ s, e x : ℕ) : ℤ) := by push_cast; rfl
      rw [hsum]
      by_cases h2 : ∑ x ∈ s, e x ≤ e x₀
      · rw [ite_eq_left (show (0 : ℤ) ≤ (e x₀ : ℤ) - ((∑ x ∈ s, e x : ℕ) : ℤ) by omega),
          ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_right (show ¬ (0 : ℤ) ≤ (e x₀ : ℤ) - ((∑ x ∈ s, e x : ℕ) : ℤ) by omega),
          ite_eq_right fun h ↦ h2 h.2]
    · rw [ite_eq_right h1, map_zero, ite_eq_right fun h ↦ h1 h.1]

/-- **Symbolic `Fin (n + 1)` MacMahon elimination**: for any `n : ℕ`, `MvPowerSeries.omegaGe`
eliminates `T` from `(1 - T X_0)⁻¹ ∏_{j : Fin n} (1 - T⁻¹ X_{j.succ})⁻¹` to produce
`(1 - X_0)⁻¹ ∏_{j : Fin n} (1 - X_0 X_{j.succ})⁻¹`. -/
theorem omegaGe_elim_inv_one_sub (R : Type*) [CommRing R] (n : ℕ) :
    omegaGe R
      (Ring.inverse (1 - C (LaurentPolynomial.T 1) * X (0 : Fin (n + 1))) *
        ∏ j : Fin n,
          Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X j.succ)) =
      Ring.inverse (1 - X (0 : Fin (n + 1))) *
        ∏ j : Fin n,
          Ring.inverse (1 - X (0 : Fin (n + 1)) * X j.succ) := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
  have h := omegaGe_elim_inv_one_sub_finset R (0 : Fin (n + 1)) (Finset.univ.map emb)
    (by simp [emb])
  simpa [emb, Finset.prod_map] using h

/-- Explicit `k = 2` (`Fin 2`) specialization of `MvPowerSeries.omegaGe_elim_inv_one_sub`. -/
theorem omegaGe_elim_fin_two (R : Type*) [CommRing R] :
    omegaGe R
      (Ring.inverse (1 - C (LaurentPolynomial.T 1) * X (0 : Fin 2)) *
        Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X (1 : Fin 2))) =
      Ring.inverse (1 - X (0 : Fin 2)) *
        Ring.inverse (1 - X (0 : Fin 2) * X (1 : Fin 2)) := by
  simpa using omegaGe_elim_inv_one_sub R 1

/-- Explicit `k = 4` (`Fin 4`) specialization of `MvPowerSeries.omegaGe_elim_inv_one_sub`. -/
theorem omegaGe_elim_fin_four (R : Type*) [CommRing R] :
    omegaGe R
      (Ring.inverse (1 - C (LaurentPolynomial.T 1) * X (0 : Fin 4)) *
        Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X (1 : Fin 4)) *
        Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X (2 : Fin 4)) *
        Ring.inverse (1 - C (LaurentPolynomial.T (-1)) * X (3 : Fin 4))) =
      Ring.inverse (1 - X (0 : Fin 4)) *
        Ring.inverse (1 - X (0 : Fin 4) * X (1 : Fin 4)) *
        Ring.inverse (1 - X (0 : Fin 4) * X (2 : Fin 4)) *
        Ring.inverse (1 - X (0 : Fin 4) * X (3 : Fin 4)) := by
  simpa [Fin.prod_univ_three, mul_assoc] using omegaGe_elim_inv_one_sub R 3

end SymbolicElimination

end MvPowerSeries
