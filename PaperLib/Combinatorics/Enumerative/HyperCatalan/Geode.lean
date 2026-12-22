module

public import PaperLib.Combinatorics.Enumerative.HyperCatalan.ClosedForm

/-!
# Multivariate Geode Numbers, Wildberger–Rubine Factorization, and Specializations

This module develops the constructive Geode numbers `Nat.geode` and Geode generating series
`MvPowerSeries.geodeSeries` attached to an arity map $p : \sigma \to \mathbb{N}$, establishes
the Wildberger–Rubine factorization $\mathbf{S}_p[X] = 1 + S_1 \mathbf{G}_p[X]$ unconditionally
over any index type $\sigma$ and commutative semiring $R$, proves uniqueness under
`[Nonempty σ]` and `[IsCancelAdd R]`, and establishes the zero-sum diagonal geometric collapse,
the two-arity closed sum formula, non-vacuity witnesses, and empty-index non-uniqueness.

## Main declarations

- `Nat.geode`, `Nat.geode_zero`, `Nat.geode_def`, `Nat.geode_single`: constructive Geode
  numbers, definitional recursion, and single-axis Raney Fuss–Catalan evaluation.
- `MvPowerSeries.geodeSeries`, `MvPowerSeries.coeff_geodeSeries`,
  `MvPowerSeries.constantCoeff_geodeSeries`, `MvPowerSeries.map_geodeSeries`,
  `MvPowerSeries.geodeSeries_eq_of_finite`: Geode series and intrinsic functional equation.
- `MvPowerSeries.hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries`,
  `MvPowerSeries.hyperCatalanSeries_eq_one_add_sum_mul_geodeSeries`,
  `Nat.hyperCatalan_eq_sum_geode`: Wildberger–Rubine factorization at series and coefficient level.
- `MvPowerSeries.linearVarSum_mul_cancel`, `MvPowerSeries.geodeSeries_unique`,
  `MvPowerSeries.geode_non_unique_of_isEmpty`: left cancellation, uniqueness, and sharpness.
- `MvPowerSeries.diagPowerSeries_rescale_geodeSeries_eq_geom`,
  `MvPowerSeries.subst_geodeSeries_eq_geom`: zero-sum diagonal geometric collapse.
- `Nat.mul_geode_two_arity_eq_sum`, `MvPowerSeries.hyperCatalan_geode_witnesses`: two-arity sum
  formula and explicit $(2, 3)$ witnesses.

## References

* Tewodros Amdeberhan, Doron Zeilberger, *Proofs Of Three Geode Conjectures*, arXiv:2506.17862
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries

namespace Nat

/-- The multivariate Geode number $G_p[d] \in \mathbb{N}$ attached to an arity family
$p : \sigma \to \mathbb{N}$ and multi-index $d : \sigma \to_0 \mathbb{N}$, defined constructively by
strong recursion on `d.degree` from the intrinsic Geode equation
$G = 1 + \sum_{i \in \sigma} X_i \sum_{j=1}^{p(i)} \binom{p(i)}{j} S_1^{j-1} G^j$. -/
noncomputable def geode {σ : Type*} (p : σ → ℕ) (d : σ →₀ ℕ) : ℕ :=
  if hdeg : d.degree = 0 then 1
  else
    let g : MvPowerSeries σ ℕ := fun e ↦ if _ : e.degree < d.degree then geode p e else 0
    ∑ i ∈ d.support, ∑ j ∈ Finset.Icc 1 (p i),
      (p i).choose j *
        MvPowerSeries.coeff (d - Finsupp.single i 1)
          (MvPowerSeries.linearVarSum σ ℕ ^ (j - 1) * g ^ j)
termination_by d.degree

/-- At `0`, every multivariate Geode number `Nat.geode p 0` equals `1`. -/
@[simp, grind =]
theorem geode_zero {σ : Type*} (p : σ → ℕ) : geode p 0 = 1 := by
  rw [geode, dite_eq_left (by simp)]

end Nat

namespace MvPowerSeries

section GeodeSeries

variable {σ R : Type*}

/-- The multivariate Geode series $\mathbf{G}_p \in R\llbracket X_\sigma \rrbracket$ attached to an
arity family $p : \sigma \to \mathbb{N}$ over a commutative semiring $R$. -/
noncomputable def geodeSeries (p : σ → ℕ) (R : Type*) [CommSemiring R] :
    MvPowerSeries σ R :=
  fun d ↦ (Nat.geode p d : R)

/-- Unfolding formula for `MvPowerSeries.geodeSeries`. -/
theorem geodeSeries_def (p : σ → ℕ) (R : Type*) [CommSemiring R] :
    geodeSeries p R = fun d ↦ (Nat.geode p d : R) :=
  rfl

/-- Coefficient extraction for `MvPowerSeries.geodeSeries`. -/
@[simp, grind =]
theorem coeff_geodeSeries (p : σ → ℕ) (R : Type*) [CommSemiring R] (d : σ →₀ ℕ) :
    coeff d (geodeSeries p R) = (Nat.geode p d : R) :=
  rfl

/-- The constant coefficient of `MvPowerSeries.geodeSeries p R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_geodeSeries (p : σ → ℕ) (R : Type*) [CommSemiring R] :
    constantCoeff (geodeSeries p R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_geodeSeries, Nat.geode_zero, Nat.cast_one]

/-- Base change on coefficients commutes with `MvPowerSeries.geodeSeries`. -/
@[simp]
theorem map_geodeSeries {S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : σ → ℕ) :
    (geodeSeries p R).map f = geodeSeries p S := by
  ext d
  simp

/-- Definitional recurrence formula for `Nat.geode`. -/
theorem _root_.Nat.geode_def (p : σ → ℕ) (d : σ →₀ ℕ) :
    Nat.geode p d =
      by classical
      exact if d = 0 then 1
      else ∑ i ∈ d.support, ∑ j ∈ Finset.Icc 1 (p i),
        (p i).choose j *
          coeff (d - Finsupp.single i 1)
            (linearVarSum σ ℕ ^ (j - 1) * geodeSeries p ℕ ^ j) := by
  classical
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right hd]
    have hdeg_pos : 0 < d.degree :=
      Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd)
    conv_lhs => rw [Nat.geode]
    rw [dite_eq_right hdeg_pos.ne']
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine coeff_mul_eq_of_le_degree ?_ _ (d - Finsupp.single i 1) le_rfl
    refine coeff_pow_eq_of_le_degree (R := ℕ) ?_ j
    intro e he
    change (if _ : e.degree < d.degree then Nat.geode p e else 0) = Nat.geode p e
    rw [dite_eq_left (Nat.lt_of_le_of_lt he (degree_sub_single_one_lt hi))]

private lemma restrictSeries_geodeSeries (s : Finset σ) (p : σ → ℕ) :
    restrictSeries s (geodeSeries p ℕ) = geodeSeries (fun i : s ↦ p i.val) ℕ := by
  classical
  ext e
  induction hn : e.degree using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases he : e = 0
    · subst he
      rw [coeff_restrictSeries, Finsupp.embDomain_zero]
      simp
    · have hemb_ne : Finsupp.embDomain (embSub s) e ≠ 0 :=
        mt Finsupp.embDomain_eq_zero.mp he
      rw [coeff_restrictSeries, coeff_geodeSeries, coeff_geodeSeries]
      rw [Nat.geode_def p (Finsupp.embDomain (embSub s) e), ite_eq_right hemb_ne,
        Nat.geode_def (fun i : s ↦ p i.val) e, ite_eq_right he, Finsupp.support_embDomain,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hsub_eq : Finsupp.embDomain (embSub s) e - Finsupp.single i.val 1 =
          Finsupp.embDomain (embSub s) (e - Finsupp.single i 1) := by
        ext a
        rw [Finsupp.coe_tsub, Pi.sub_apply]
        by_cases ha : a ∈ s
        · by_cases hia : a = i.val
          · subst hia
            rw [Finsupp.single_eq_same, embSub_apply_coe s e i.val i.property,
              embSub_apply_coe s _ i.val i.property, Finsupp.coe_tsub, Pi.sub_apply,
              Finsupp.single_eq_same]
          · have hne : (⟨a, ha⟩ : s) ≠ i := fun h ↦ hia (congrArg Subtype.val h)
            rw [Finsupp.single_eq_of_ne hia, embSub_apply_coe s e a ha,
              embSub_apply_coe s _ a ha, Finsupp.coe_tsub, Pi.sub_apply,
              Finsupp.single_eq_of_ne hne]
        · have hnot : a ∉ Set.range (embSub s) := by
            rintro ⟨⟨b, hb⟩, rfl⟩
            exact ha hb
          have hia : a ≠ i.val := fun h ↦ ha (h ▸ i.property)
          rw [Finsupp.single_eq_of_ne hia,
            Finsupp.embDomain_of_notMem_range _ _ _ hnot,
            Finsupp.embDomain_of_notMem_range _ _ _ hnot, tsub_zero]
      have hdeg_lt : (e - Finsupp.single i 1).degree < n := by
        rw [← hn]
        exact degree_sub_single_one_lt hi
      change coeff (Finsupp.embDomain (embSub s) e - Finsupp.single i.val 1)
          (linearVarSum σ ℕ ^ (j - 1) * geodeSeries p ℕ ^ j) =
        coeff (e - Finsupp.single i 1)
          (linearVarSum s ℕ ^ (j - 1) * geodeSeries (fun j : s ↦ p j.val) ℕ ^ j)
      rw [hsub_eq]
      have hrm : coeff (Finsupp.embDomain (embSub s) (e - Finsupp.single i 1))
          (linearVarSum σ ℕ ^ (j - 1) * geodeSeries p ℕ ^ j) =
          coeff (e - Finsupp.single i 1)
            (linearVarSum s ℕ ^ (j - 1) * restrictSeries s (geodeSeries p ℕ) ^ j) := by
        rw [← coeff_restrictSeries, map_mul, map_pow, map_pow, restrictSeries_linearVarSum]
      rw [hrm]
      refine coeff_mul_eq_of_le_degree ?_ _ (e - Finsupp.single i 1) le_rfl
      refine coeff_pow_eq_of_le_degree ?_ j
      intro u hu
      exact ih u.degree (Nat.lt_of_le_of_lt hu hdeg_lt) u rfl

/-- Over a finite variable type $\sigma$, `MvPowerSeries.geodeSeries p R` satisfies the intrinsic
Wildberger–Rubine Geode functional equation
$$G = 1 + \sum_{i \in \sigma} X_i \sum_{j=1}^{p(i)} \binom{p(i)}{j} S_1^{j-1} G^j.$$ -/
theorem geodeSeries_eq_of_finite [Fintype σ] [CommSemiring R] (p : σ → ℕ) :
    geodeSeries p R =
      1 + ∑ i : σ, (X i : MvPowerSeries σ R) *
        ∑ j ∈ Finset.Icc 1 (p i),
          C ((p i).choose j : R) * (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j) := by
  classical
  have hnat : geodeSeries p ℕ =
      1 + ∑ i : σ, (X i : MvPowerSeries σ ℕ) *
        ∑ j ∈ Finset.Icc 1 (p i),
          C ((p i).choose j) * (linearVarSum σ ℕ ^ (j - 1) * geodeSeries p ℕ ^ j) := by
    ext d
    by_cases hd : d = 0
    · subst hd
      simp [coeff_zero_eq_constantCoeff, map_sum]
    · rw [coeff_geodeSeries, Nat.geode_def, ite_eq_right hd, map_add, coeff_one,
        ite_eq_right hd, zero_add, map_sum]
      have hsupp :
          ∑ i : σ, coeff d ((X i : MvPowerSeries σ ℕ) *
              ∑ j ∈ Finset.Icc 1 (p i),
                C ((p i).choose j) * (linearVarSum σ ℕ ^ (j - 1) * geodeSeries p ℕ ^ j)) =
            ∑ i ∈ d.support, ∑ j ∈ Finset.Icc 1 (p i),
              (p i).choose j *
                coeff (d - Finsupp.single i 1)
                  (linearVarSum σ ℕ ^ (j - 1) * geodeSeries p ℕ ^ j) := by
        rw [← Finset.sum_filter_of_ne (p := fun i ↦ i ∈ d.support)]
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [coeff_X_mul_eq, ite_eq_right (Finsupp.mem_support_iff.mp hi), map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [coeff_C_mul]
        · intro i _ hne
          rw [coeff_X_mul_eq] at hne
          by_cases hdi : d i = 0
          · simp [hdi] at hne
          · exact Finsupp.mem_support_iff.mpr hdi
      exact hsupp.symm
  have hmap := congrArg (MvPowerSeries.map (Nat.castRingHom R)) hnat
  simpa [map_add, map_one, map_sum, map_mul, map_X, map_pow, map_C, map_linearVarSum,
    map_geodeSeries] using hmap

private lemma one_add_mul_pow_eq {A : Type*} [CommSemiring A] (S1 G : A) (k : ℕ) :
    (1 + S1 * G) ^ k =
      1 + S1 * ∑ j ∈ Finset.Icc 1 k, (k.choose j : A) * (S1 ^ (j - 1) * G ^ j) := by
  rw [add_pow]
  have hsum : ∑ m ∈ Finset.range (k + 1), (1 : A) ^ m * (S1 * G) ^ (k - m) * (k.choose m : A) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : A) * (S1 * G) ^ j := by
    rw [← Finset.sum_range_reflect (fun m ↦ (1 : A) ^ m * (S1 * G) ^ (k - m) * (k.choose m : A))
      (k + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [one_pow, one_mul, Nat.add_sub_cancel, Nat.sub_sub_self hjle, Nat.choose_symm hjle, mul_comm]
  rw [hsum, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_comm _ (1 : A)]
  congr 1
  rw [Finset.mul_sum, show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j, Nat.add_sub_cancel, mul_pow]
  ring

private lemma hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries_of_finite [Finite σ]
    [CommSemiring R] (p : σ → ℕ) :
    hyperCatalanSeries p R = 1 + linearVarSum σ R * geodeSeries p R := by
  cases nonempty_fintype σ
  rw [eq_comm, eq_hyperCatalanSeries_of_finite_iff]
  let S1 : MvPowerSeries σ R := linearVarSum σ R
  let G : MvPowerSeries σ R := geodeSeries p R
  have hS1 : S1 = ∑ i : σ, (X i : MvPowerSeries σ R) := linearVarSum_eq_sum σ R
  have hG : G = 1 + ∑ i : σ, (X i : MvPowerSeries σ R) *
      ∑ j ∈ Finset.Icc 1 (p i), C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j) :=
    geodeSeries_eq_of_finite p
  have hstep : 1 + S1 * G = 1 + S1 + ∑ i : σ, (X i : MvPowerSeries σ R) *
      (S1 * ∑ j ∈ Finset.Icc 1 (p i),
        C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j)) := by
    calc
      1 + S1 * G
        = 1 + S1 * (1 + ∑ i : σ, (X i : MvPowerSeries σ R) *
            ∑ j ∈ Finset.Icc 1 (p i),
              C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j)) := by
          conv_lhs => rhs; rhs; rw [hG]
      _ = 1 + S1 + ∑ i : σ, (X i : MvPowerSeries σ R) *
            (S1 * ∑ j ∈ Finset.Icc 1 (p i),
              (C ((p i).choose j : R) : MvPowerSeries σ R) * (S1 ^ (j - 1) * G ^ j)) := by
          rw [mul_add, mul_one, Finset.mul_sum, add_assoc]
          have hsum_eq :
              ∑ i : σ, S1 * ((X i : MvPowerSeries σ R) *
                ∑ j ∈ Finset.Icc 1 (p i), C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j)) =
              ∑ i : σ, (X i : MvPowerSeries σ R) *
                (S1 * ∑ j ∈ Finset.Icc 1 (p i),
                  C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_left_comm]
          rw [hsum_eq]
  calc
    1 + S1 * G
      = 1 + S1 + ∑ i : σ, (X i : MvPowerSeries σ R) *
          (S1 * ∑ j ∈ Finset.Icc 1 (p i),
            C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j)) := hstep
    _ = 1 + ∑ i : σ, (X i : MvPowerSeries σ R) * (1 + S1 * G) ^ p i := by
        rw [add_assoc]
        conv_lhs => rhs; lhs; rw [hS1]
        rw [← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcast_i : ∑ j ∈ Finset.Icc 1 (p i),
              C ((p i).choose j : R) * (S1 ^ (j - 1) * G ^ j) =
            ∑ j ∈ Finset.Icc 1 (p i),
              (((p i).choose j : ℕ) : MvPowerSeries σ R) * (S1 ^ (j - 1) * G ^ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← map_natCast (C : R →+* MvPowerSeries σ R)]
        rw [hcast_i, one_add_mul_pow_eq S1 G (p i), mul_add, mul_one]

/-- **Wildberger–Rubine Geode Factorization (arbitrary index type $\sigma$).** For every index type
$\sigma$, arity family $p : \sigma \to \mathbb{N}$, and commutative semiring $R$,
$$\mathbf{S}_p[X] = 1 + S_1 \mathbf{G}_p[X].$$ -/
theorem hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries [CommSemiring R] (p : σ → ℕ) :
    hyperCatalanSeries p R = 1 + linearVarSum σ R * geodeSeries p R := by
  classical
  have hnat : hyperCatalanSeries p ℕ = 1 + linearVarSum σ ℕ * geodeSeries p ℕ := by
    ext d
    let s : Finset σ := d.support
    let e : s →₀ ℕ := d.subtypeDomain (· ∈ s)
    have hemb : Finsupp.embDomain (embSub s) e = d :=
      embSub_subtypeDomain (Finset.Subset.refl s)
    have hfin := congrArg (coeff e)
      (hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries_of_finite
        (σ := s) (R := ℕ) (fun i : s ↦ p i.val))
    rw [← restrictSeries_hyperCatalanSeries s p, ← restrictSeries_linearVarSum s,
      ← restrictSeries_geodeSeries s p, ← map_mul, ← map_one (restrictSeries s), ← map_add] at hfin
    simpa only [coeff_restrictSeries, hemb] using hfin
  have hmap := congrArg (MvPowerSeries.map (Nat.castRingHom R)) hnat
  simpa [map_add, map_one, map_mul, map_hyperCatalanSeries, map_linearVarSum,
    map_geodeSeries] using hmap

/-- Finite-type Geode factorization written explicitly with $\sum_{i \in \sigma} X_i$. -/
theorem hyperCatalanSeries_eq_one_add_sum_mul_geodeSeries [Fintype σ] [CommSemiring R]
    (p : σ → ℕ) :
    hyperCatalanSeries p R =
      1 + (∑ i : σ, (X i : MvPowerSeries σ R)) * geodeSeries p R := by
  rw [← linearVarSum_eq_sum, hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries]

/-- Coefficient-level Wildberger–Rubine Geode relation: for every nonzero multi-index $d$,
`Nat.hyperCatalan p d = ∑ i ∈ d.support, Nat.geode p (d - Finsupp.single i 1)`. -/
theorem _root_.Nat.hyperCatalan_eq_sum_geode {σ : Type*} (p : σ → ℕ) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    Nat.hyperCatalan p d =
      by classical exact ∑ i ∈ d.support, Nat.geode p (d - Finsupp.single i 1) := by
  classical
  have hc := congrArg (coeff d) (hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries
    (R := ℕ) p)
  rw [coeff_hyperCatalanSeries, map_add, coeff_one, ite_eq_right hd, zero_add,
    coeff_linearVarSum_mul] at hc
  simpa using hc

/-- Left-cancellation law for `MvPowerSeries.linearVarSum`: whenever `σ` is nonempty and `R` is
an additively cancellative semiring, `linearVarSum σ R` is left-cancellative on `MvPowerSeries`.
Both `[Nonempty σ]` and `[IsCancelAdd R]` are sharp. -/
theorem linearVarSum_mul_cancel [Nonempty σ] [Semiring R] [IsCancelAdd R]
    {F₁ F₂ : MvPowerSeries σ R}
    (h : linearVarSum σ R * F₁ = linearVarSum σ R * F₂) : F₁ = F₂ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hdeg : ∀ (n k : ℕ) (d : σ →₀ ℕ), d.degree = n → n - d i₀ ≤ k → coeff d F₁ = coeff d F₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n _ =>
      intro k
      induction k with
      | zero =>
        intro d hn hk
        have hdi₀ : n ≤ d i₀ := by omega
        have hcoeff := congrArg (coeff (d + Finsupp.single i₀ 1)) h
        rw [coeff_linearVarSum_mul, coeff_linearVarSum_mul] at hcoeff
        have hi₀ : i₀ ∈ (d + Finsupp.single i₀ 1).support := by
          rw [Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]
          omega
        have hsupp_eq : (d + Finsupp.single i₀ 1).support = {i₀} := by
          ext j
          rw [Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hne
            have hj0 : 0 < d j := by
              have hnz := Finsupp.mem_support_iff.mp hj
              rw [add_apply, Finsupp.single_eq_of_ne hne] at hnz
              omega
            have hsum_le : d i₀ + d j ≤ d.degree := by
              rw [Finsupp.degree_apply]
              have hsub1 : ({i₀, j} : Finset σ) ⊆ insert i₀ d.support := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact Finset.mem_insert_self _ d.support
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hj0.ne')
              calc
                d i₀ + d j = ∑ x ∈ ({i₀, j} : Finset σ), d x := (Finset.sum_pair (Ne.symm hne)).symm
                _ ≤ ∑ x ∈ insert i₀ d.support, d x := Finset.sum_le_sum_of_subset hsub1
                _ = ∑ x ∈ d.support, d x := by
                  by_cases hi₀s : i₀ ∈ d.support
                  · rw [Finset.insert_eq_of_mem hi₀s]
                  · rw [Finset.sum_insert hi₀s, Finsupp.notMem_support_iff.mp hi₀s, zero_add]
            omega
          · rintro rfl; exact hi₀
        rw [hsupp_eq, Finset.sum_singleton, Finset.sum_singleton, add_tsub_cancel_right] at hcoeff
        exact hcoeff
      | succ k ihk =>
        intro d hn hk
        have hcoeff := congrArg (coeff (d + Finsupp.single i₀ 1)) h
        rw [coeff_linearVarSum_mul, coeff_linearVarSum_mul] at hcoeff
        have hi₀ : i₀ ∈ (d + Finsupp.single i₀ 1).support := by
          rw [Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]
          omega
        rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hi₀,
          add_tsub_cancel_right] at hcoeff
        have hrest :
            ∑ i ∈ (d + Finsupp.single i₀ 1).support.erase i₀,
                coeff (d + Finsupp.single i₀ 1 - Finsupp.single i 1) F₁ =
              ∑ i ∈ (d + Finsupp.single i₀ 1).support.erase i₀,
                coeff (d + Finsupp.single i₀ 1 - Finsupp.single i 1) F₂ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have himem : i ∈ (d + Finsupp.single i₀ 1).support := (Finset.mem_erase.mp hi).2
          have hdi : 0 < d i := by
            have hnz := Finsupp.mem_support_iff.mp himem
            rw [add_apply, Finsupp.single_eq_of_ne hne] at hnz
            omega
          let d' := d + Finsupp.single i₀ 1 - Finsupp.single i 1
          have hdeg_d' : d'.degree = n := by
            rw [degree_sub_single_one_eq himem, map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ),
              Finsupp.degree_single, hn, Nat.add_sub_cancel]
          have hsum_le : d i₀ + d i ≤ d.degree := by
            rw [Finsupp.degree_apply]
            have hsub1 : ({i₀, i} : Finset σ) ⊆ insert i₀ d.support := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_insert_self _ d.support
              · rw [Finset.mem_singleton.mp hx']
                exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hdi.ne')
            calc
              d i₀ + d i = ∑ x ∈ ({i₀, i} : Finset σ), d x := (Finset.sum_pair hne.symm).symm
              _ ≤ ∑ x ∈ insert i₀ d.support, d x := Finset.sum_le_sum_of_subset hsub1
              _ = ∑ x ∈ d.support, d x := by
                by_cases hi₀s : i₀ ∈ d.support
                · rw [Finset.insert_eq_of_mem hi₀s]
                · rw [Finset.sum_insert hi₀s, Finsupp.notMem_support_iff.mp hi₀s, zero_add]
          have hdi₀_lt : d i₀ < n := by omega
          have hdi₀' : d' i₀ = d i₀ + 1 := by
            simp [d', Finsupp.single_eq_of_ne hne.symm]
          refine ihk d' hdeg_d' ?_
          rw [hdi₀']
          omega
        rw [hrest] at hcoeff
        exact add_right_cancel hcoeff
  ext d
  exact hdeg d.degree (d.degree - d i₀) d rfl le_rfl

/-- **Uniqueness of the Geode series.** Whenever `σ` is nonempty and `R` is an additively
cancellative commutative semiring, any series `G` satisfying `hyperCatalanSeries p R = 1 +
linearVarSum σ R * G` equals `geodeSeries p R`. -/
theorem geodeSeries_unique [Nonempty σ] [CommSemiring R] [IsCancelAdd R] (p : σ → ℕ)
    {G : MvPowerSeries σ R} (hG : hyperCatalanSeries p R = 1 + linearVarSum σ R * G) :
    G = geodeSeries p R := by
  refine linearVarSum_mul_cancel (σ := σ) (R := R) ?_
  have h1 := hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries (R := R) p
  rw [hG] at h1
  ext d
  exact add_left_cancel (congrArg (coeff d) h1)

/-- Along any single coordinate axis $d = k e_i$, `Nat.geode p (Finsupp.single i k)` equals
`Nat.raneyCatalan (p i) (k + 1)`. -/
@[simp]
theorem _root_.Nat.geode_single {σ : Type*} (p : σ → ℕ) (i : σ) (k : ℕ) :
    Nat.geode p (Finsupp.single i k) = Nat.raneyCatalan (p i) (k + 1) := by
  classical
  have h := Nat.hyperCatalan_eq_sum_geode p (d := Finsupp.single i (k + 1))
    (Finsupp.single_ne_zero.mpr (Nat.succ_ne_zero k))
  rw [Finsupp.support_single _ (Nat.succ_ne_zero k), Finset.sum_singleton,
    Nat.hyperCatalan_single] at h
  have hsub : Finsupp.single i (k + 1) - Finsupp.single i 1 = Finsupp.single i k := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Finsupp.single_eq_of_ne hj]
  rw [hsub] at h
  exact h.symm

end GeodeSeries

section Specializations

variable {σ R : Type*}

private lemma rescale_C [CommSemiring R] (v : σ → R) (r : R) :
    rescale v (C r : MvPowerSeries σ R) = C r := by
  classical
  ext d
  rw [coeff_rescale, coeff_C]
  split_ifs with hd
  · subst hd; simp
  · simp

private lemma diagPowerSeries_rescale_X [Finite σ] [CommSemiring R] (v : σ → R) (i : σ) :
    diagPowerSeries (rescale v (X i)) = PowerSeries.C (v i) * PowerSeries.X := by
  classical
  have hres : rescale v (X i : MvPowerSeries σ R) = C (v i) * X i := by
    ext d
    rw [coeff_rescale, coeff_X, coeff_C_mul, coeff_X]
    split_ifs with hd
    · subst hd
      rw [Finsupp.prod_single_index (by simp), pow_one]
    · simp
  rw [hres, map_mul, diagPowerSeries_C, diagPowerSeries_X]

private lemma diagPowerSeries_rescale_linearVarSum_eq_zero [Fintype σ] [CommSemiring R]
    (v : σ → R) (hv : ∑ i : σ, v i = 0) :
    diagPowerSeries (rescale v (linearVarSum σ R)) = 0 := by
  rw [linearVarSum_eq_sum, map_sum, map_sum]
  simp_rw [diagPowerSeries_rescale_X, ← Finset.sum_mul, ← map_sum, hv, map_zero, zero_mul]

/-- **Zero-sum diagonal geometric collapse (rescale form).** For any finite variable type `σ`,
commutative semiring `R`, arity map `p : σ → ℕ`, and specialization `v : σ → R` with
`∑ i, v i = 0`, the diagonal specialization of `rescale v (geodeSeries p R)` is the geometric
series $\sum_{n \ge 0} \bigl(\sum_{i \in \sigma} p(i) v_i\bigr)^n X^n$. -/
theorem diagPowerSeries_rescale_geodeSeries_eq_geom [Fintype σ] [CommSemiring R] (p : σ → ℕ)
    (v : σ → R) (hv : ∑ i : σ, v i = 0) :
    diagPowerSeries (rescale v (geodeSeries p R)) =
      PowerSeries.mk fun n ↦ (∑ i : σ, (p i : R) * v i) ^ n := by
  let a : R := ∑ i : σ, (p i : R) * v i
  let g : PowerSeries R := diagPowerSeries (rescale v (geodeSeries p R))
  have hg_eq : g = 1 + PowerSeries.C a * (PowerSeries.X * g) := by
    have hmap := congrArg (fun F ↦ diagPowerSeries (rescale v F))
      (geodeSeries_eq_of_finite (R := R) p)
    rw [map_add, map_add, map_one, map_one, map_sum, map_sum] at hmap
    have hterm : ∀ i : σ,
        diagPowerSeries (rescale v ((X i : MvPowerSeries σ R) *
          ∑ j ∈ Finset.Icc 1 (p i),
            C ((p i).choose j : R) * (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j))) =
          PowerSeries.C ((p i : R) * v i) * (PowerSeries.X * g) := fun i ↦ by
      rw [map_mul, map_mul, diagPowerSeries_rescale_X, map_sum, map_sum]
      have hsum :
          ∑ j ∈ Finset.Icc 1 (p i),
              diagPowerSeries (rescale v
                (C ((p i).choose j : R) *
                  (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j))) =
            PowerSeries.C (p i : R) * g := by
        cases hpi : p i with
        | zero => simp
        | succ m =>
          have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hrest :
              ∑ j ∈ Finset.Icc 2 (m + 1),
                  diagPowerSeries (rescale v
                    (C ((m + 1).choose j : R) *
                      (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j))) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hj2
            have hsub : j - 1 = t + 1 := by omega
            rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hsub, pow_succ,
              diagPowerSeries_rescale_linearVarSum_eq_zero v hv, mul_zero, zero_mul, mul_zero]
          rw [hrest, add_zero, Nat.sub_self, pow_zero, one_mul, pow_one,
            Nat.choose_one_right, map_mul, map_mul, rescale_C, diagPowerSeries_C,
            Nat.cast_add, Nat.cast_one]
      rw [hsum, show (p i : R) * v i = v i * (p i : R) by ring, map_mul]
      ring
    calc
      g = diagPowerSeries (rescale v (geodeSeries p R)) := rfl
      _ = 1 + ∑ i : σ, diagPowerSeries (rescale v ((X i : MvPowerSeries σ R) *
            ∑ j ∈ Finset.Icc 1 (p i),
              C ((p i).choose j : R) * (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j))) := hmap
      _ = 1 + ∑ i : σ, PowerSeries.C ((p i : R) * v i) * (PowerSeries.X * g) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = 1 + PowerSeries.C a * (PowerSeries.X * g) := by
          rw [← Finset.sum_mul, ← map_sum]
  ext n
  induction n with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) hg_eq
    change PowerSeries.coeff 0 g = PowerSeries.coeff 0 (PowerSeries.mk fun n ↦ a ^ n)
    rw [PowerSeries.coeff_mk, pow_zero]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ n ih =>
    have hs := congrArg (PowerSeries.coeff (n + 1)) hg_eq
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at hs
    change PowerSeries.coeff (n + 1) g = PowerSeries.coeff (n + 1) (PowerSeries.mk fun k ↦ a ^ k)
    rw [hs, ih, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ']

/-- **Zero-sum diagonal geometric collapse (substitution form).** Over commutative rings `R` and
`S` with `[Algebra R S]`, for any finite variable type `σ`, arity map `p : σ → ℕ`, weights
`c : σ → S` summing to `0`, and series `f : MvPowerSeries τ S` with `constantCoeff f = 0`,
substituting `fun i ↦ c i • f` into `geodeSeries p R` equals
`PowerSeries.subst f (PowerSeries.mk fun n ↦ (∑ i, (p i : S) * c i) ^ n)`. -/
theorem subst_geodeSeries_eq_geom [Fintype σ] [CommRing R] {τ S : Type*} [CommRing S]
    [Algebra R S] (p : σ → ℕ) (c : σ → S) (hc : ∑ i : σ, c i = 0) {f : MvPowerSeries τ S}
    (hf : constantCoeff f = 0) :
    MvPowerSeries.subst (fun i ↦ c i • f) (geodeSeries p R) =
      PowerSeries.subst f (PowerSeries.mk fun n ↦ (∑ i : σ, (p i : S) * c i) ^ n) := by
  have ha : MvPowerSeries.HasSubst (fun i : σ ↦ c i • f) :=
    hasSubst_of_constantCoeff_zero fun i ↦ by rw [constantCoeff_smul, hf, smul_zero]
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
  let g : MvPowerSeries τ S := MvPowerSeries.subst (fun i ↦ c i • f) (geodeSeries p R)
  let a : S := ∑ i : σ, (p i : S) * c i
  have hS1 : substAlgHom (R := R) ha (linearVarSum σ R) = 0 := by
    rw [linearVarSum_eq_sum, map_sum]
    simp_rw [coe_substAlgHom, subst_X ha, smul_eq_C_mul, ← Finset.sum_mul, ← map_sum, hc,
      map_zero, zero_mul]
  have hmap := congrArg (substAlgHom (R := R) ha) (geodeSeries_eq_of_finite (R := R) p)
  rw [map_add, map_one, map_sum] at hmap
  have hg_eq : g = 1 + C a * f * g := by
    have hterm : ∀ i : σ,
        substAlgHom (R := R) ha ((X i : MvPowerSeries σ R) *
          ∑ j ∈ Finset.Icc 1 (p i),
            C ((p i).choose j : R) * (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j)) =
          C ((p i : S) * c i) * f * g := fun i ↦ by
      rw [map_mul, map_sum, coe_substAlgHom ha, subst_X ha]
      have hsum :
          ∑ j ∈ Finset.Icc 1 (p i),
              substAlgHom (R := R) ha
                (C ((p i).choose j : R) *
                  (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j)) =
            C (p i : S) * g := by
        cases hpi : p i with
        | zero => simp
        | succ m =>
          have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          have hrest :
              ∑ j ∈ Finset.Icc 2 (m + 1),
                  substAlgHom (R := R) ha
                    (C ((m + 1).choose j : R) *
                      (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j)) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hj2
            have hsub : j - 1 = t + 1 := by omega
            rw [map_mul, map_mul, map_pow, map_pow, hsub, pow_succ, hS1,
              mul_zero, zero_mul, mul_zero]
          rw [hrest, add_zero, Nat.sub_self, pow_zero, one_mul, pow_one,
            Nat.choose_one_right, map_mul]
          have hcm : substAlgHom (R := R) ha (C ((m + 1 : ℕ) : R)) = C ((m + 1 : ℕ) : S) := by
            rw [show (C ((m + 1 : ℕ) : R) : MvPowerSeries σ R) = ((m + 1 : ℕ) : MvPowerSeries σ R)
                from by simp,
              map_natCast]
            simp
          rw [hcm, coe_substAlgHom ha]
      rw [← coe_substAlgHom ha, hsum, smul_eq_C_mul]
      calc
        C (c i) * f * (C (p i : S) * g)
          = (C (p i : S) * C (c i)) * f * g := by ring
        _ = C ((p i : S) * c i) * f * g := by rw [← map_mul]
    calc
      g = substAlgHom (R := R) ha (geodeSeries p R) := by rw [coe_substAlgHom ha]
      _ = 1 + ∑ i : σ, substAlgHom (R := R) ha ((X i : MvPowerSeries σ R) *
            ∑ j ∈ Finset.Icc 1 (p i),
              C ((p i).choose j : R) * (linearVarSum σ R ^ (j - 1) * geodeSeries p R ^ j)) := hmap
      _ = 1 + ∑ i : σ, C ((p i : S) * c i) * f * g := by
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = 1 + C a * f * g := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum]
  have hinv : (1 - C a * f) * g = 1 := by
    calc
      (1 - C a * f) * g = g - C a * f * g := by ring
      _ = 1 := by nth_rw 1 [hg_eq]; ring
  let q : PowerSeries S := PowerSeries.mk fun n ↦ a ^ n
  have hq : (1 - PowerSeries.C a * PowerSeries.X) * q = 1 := by
    ext n
    cases n with
    | zero => simp [q, sub_mul]
    | succ k =>
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ', sub_self,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
  have hsub := congrArg (PowerSeries.substAlgHom hsf) hq
  rw [map_mul, map_sub, map_one, map_mul, show PowerSeries.substAlgHom hsf (PowerSeries.C a) = C a
      from AlgHom.commutes (PowerSeries.substAlgHom hsf) a,
    PowerSeries.coe_substAlgHom hsf, PowerSeries.subst_X hsf] at hsub
  have hsub' : (1 - C a * f) * PowerSeries.subst f q = 1 := hsub
  calc
    g = 1 * g := (one_mul g).symm
    _ = ((1 - C a * f) * PowerSeries.subst f q) * g := by rw [hsub']
    _ = PowerSeries.subst f q * ((1 - C a * f) * g) := by ring
    _ = PowerSeries.subst f q := by rw [hinv, mul_one]

private lemma hyperCatalan_two_arity_step {σ : Type*} (p : σ → ℕ) {i₀ i₁ : σ} (hii : i₀ ≠ i₁)
    (n j : ℕ) (hj : j < n) :
    (Nat.hyperCatalan p (Finsupp.single i₀ (n - j) + Finsupp.single i₁ j) : ℤ) =
      if j = 0 then (Nat.geode p (Finsupp.single i₀ (n - 1 - 0) + Finsupp.single i₁ 0) : ℤ)
      else (Nat.geode p (Finsupp.single i₀ (n - 1 - j) + Finsupp.single i₁ j) : ℤ) +
        (Nat.geode p (Finsupp.single i₀ (n - 1 - (j - 1)) + Finsupp.single i₁ (j - 1)) : ℤ) := by
  classical
  let d : σ →₀ ℕ := Finsupp.single i₀ (n - j) + Finsupp.single i₁ j
  have hdne : d ≠ 0 := by
    intro h0
    have hi0 := congrArg (fun f : σ →₀ ℕ ↦ f i₀) h0
    simp only [d, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hii, add_zero, FunLike.coe_zero, Pi.zero_apply] at hi0
    omega
  have hc := Nat.hyperCatalan_eq_sum_geode p hdne
  by_cases hj0 : j = 0
  · subst hj0
    rw [ite_eq_left rfl]
    have hsupp : d.support = {i₀} := by
      simp only [d, Nat.sub_zero, Finsupp.single_zero, add_zero]
      simp [Finsupp.support_single, show n ≠ 0 by omega]
    rw [hc, hsupp, Finset.sum_singleton]
    have hsub : d - Finsupp.single i₀ 1 =
        Finsupp.single i₀ (n - 1 - 0) + Finsupp.single i₁ 0 := by
      ext x
      rw [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hx : x = i₀
      · subst hx; simp [d]
      · simp [d, Finsupp.single_eq_of_ne hx]
    rw [hsub]
  · rw [ite_eq_right hj0]
    have hsupp : d.support = {i₀, i₁} := by
      ext x
      simp only [d, Finsupp.mem_support_iff, add_apply, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hx0 : x = i₀
      · subst hx0; simp [Finsupp.single_eq_of_ne hii]; omega
      · by_cases hx1 : x = i₁
        · subst hx1; simp [Finsupp.single_eq_of_ne hii.symm]; omega
        · simp [Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hx1, hx0, hx1]
    rw [hc, hsupp, Finset.sum_pair hii, Nat.cast_add]
    have hsub0 : d - Finsupp.single i₀ 1 =
        Finsupp.single i₀ (n - 1 - j) + Finsupp.single i₁ j := by
      ext x
      rw [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hx0 : x = i₀
      · subst hx0
        simp only [d, add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hii, add_zero]
        omega
      · by_cases hx1 : x = i₁
        · subst hx1
          simp only [d, add_apply, Finsupp.single_eq_of_ne hii.symm,
            zero_add, Finsupp.single_eq_same, tsub_zero]
        · simp [d, Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hx1]
    have hsub1 : d - Finsupp.single i₁ 1 =
        Finsupp.single i₀ (n - 1 - (j - 1)) + Finsupp.single i₁ (j - 1) := by
      ext x
      rw [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hx0 : x = i₀
      · subst hx0
        simp only [d, add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hii, add_zero, tsub_zero]
        omega
      · by_cases hx1 : x = i₁
        · subst hx1
          simp only [d, add_apply, Finsupp.single_eq_of_ne hii.symm,
            zero_add, Finsupp.single_eq_same]
        · simp [d, Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hx1]
    rw [hsub0, hsub1]

private lemma mul_hyperCatalan_two_arity_eq_choose {σ : Type*} (p : σ → ℕ) {i₀ i₁ : σ}
    (hii : i₀ ≠ i₁) (m₀ m₁ j : ℕ) (hj : j ≤ m₁) :
    (((m₀ + m₁ + 1 : ℕ) : ℤ) *
        Nat.hyperCatalan p (Finsupp.single i₀ (m₀ + m₁ + 1 - j) + Finsupp.single i₁ j)) =
      ((m₀ + m₁ + 1).choose j : ℤ) *
        ((p i₀ * (m₀ + m₁ + 1 - j) + p i₁ * j).choose (m₀ + m₁) : ℤ) := by
  classical
  let n : ℕ := m₀ + m₁ + 1
  let d : σ →₀ ℕ := Finsupp.single i₀ (n - j) + Finsupp.single i₁ j
  have hdne : d ≠ 0 := by
    intro h0
    have hi0 := congrArg (fun f : σ →₀ ℕ ↦ f i₀) h0
    simp only [d, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hii, add_zero, FunLike.coe_zero, Pi.zero_apply] at hi0
    omega
  have hdeg_d : d.degree = n := by
    have hi₀d : (Finsupp.single i₀ (n - j)).degree = n - j := Finsupp.degree_single i₀ _
    have hi₁d : (Finsupp.single i₁ j).degree = j := Finsupp.degree_single i₁ _
    rw [show d = Finsupp.single i₀ (n - j) + Finsupp.single i₁ j from rfl,
      map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ), hi₀d, hi₁d]
    omega
  have hmult_d : d.multinomial = n.choose j := by
    have hsub_s : d.support ⊆ ({i₀, i₁} : Finset σ) := by
      intro x hx
      simp only [d, Finsupp.mem_support_iff, add_apply] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hx
    rw [Finsupp.multinomial_eq_of_support_subset hsub_s]
    have hbin := Nat.binomial_eq_choose (f := d) hii
    have hi0_val : d i₀ = n - j := by simp [d, Finsupp.single_eq_of_ne hii]
    have hi1_val : d i₁ = j := by simp [d, Finsupp.single_eq_of_ne hii.symm]
    rw [hi0_val, hi1_val, show (n - j) + j = n by omega, Nat.choose_symm (by omega : j ≤ n)]
      at hbin
    exact hbin
  have hw_d : d.weight p = p i₀ * (n - j) + p i₁ * j := by
    rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    ring
  have hnat := Nat.degree_mul_hyperCatalan p hdne
  rw [hdeg_d, hmult_d, hw_d, show n - 1 = m₀ + m₁ by omega] at hnat
  exact_mod_cast hnat

/-- **Two-arity Geode sum formula.** For any index type `σ` with distinct indices `i₀ ≠ i₁` and
arity map `p : σ → ℕ`, the two-arity Geode numbers satisfy
$$(m_0 + m_1 + 1)\,\mathrm{geode}(p, m_0 e_{i_0} + m_1 e_{i_1})
  = \sum_{j=0}^{m_1} (-1)^{m_1 - j} \binom{m_0 + m_1 + 1}{j}
    \binom{p(i_0)(m_0 + m_1 + 1 - j) + p(i_1) j}{m_0 + m_1}.$$ -/
theorem _root_.Nat.mul_geode_two_arity_eq_sum {σ : Type*} (p : σ → ℕ) {i₀ i₁ : σ} (hii : i₀ ≠ i₁)
    (m₀ m₁ : ℕ) :
    ((m₀ + m₁ + 1) * Nat.geode p (Finsupp.single i₀ m₀ + Finsupp.single i₁ m₁) : ℤ) =
      ∑ j ∈ Finset.range (m₁ + 1), (-1 : ℤ) ^ (m₁ - j) *
        ((m₀ + m₁ + 1).choose j : ℤ) *
        ((p i₀ * (m₀ + m₁ + 1 - j) + p i₁ * j).choose (m₀ + m₁) : ℤ) := by
  let n : ℕ := m₀ + m₁ + 1
  let dFun (j : ℕ) : σ →₀ ℕ := Finsupp.single i₀ (n - j) + Finsupp.single i₁ j
  let gFun (j : ℕ) : ℤ := (Nat.geode p (Finsupp.single i₀ (n - 1 - j) + Finsupp.single i₁ j) : ℤ)
  have htel : ∀ r : ℕ, r ≤ m₁ →
      ∑ j ∈ Finset.range (r + 1), (-1 : ℤ) ^ j * (Nat.hyperCatalan p (dFun j) : ℤ) =
        (-1 : ℤ) ^ r * gFun r := fun r hr ↦ by
    induction r with
    | zero =>
      have h0 := hyperCatalan_two_arity_step p hii n 0 (by omega)
      rw [ite_eq_left rfl] at h0
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
      simpa [dFun, gFun] using h0
    | succ r ih =>
      have hstep := hyperCatalan_two_arity_step p hii n (r + 1) (by omega)
      rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel] at hstep
      change (Nat.hyperCatalan p (dFun (r + 1)) : ℤ) = gFun (r + 1) + gFun r at hstep
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr), hstep, mul_add, pow_succ]
      ring
  have hg_m1 : gFun m₁ = (Nat.geode p (Finsupp.single i₀ m₀ + Finsupp.single i₁ m₁) : ℤ) := by
    have hm0 : n - 1 - m₁ = m₀ := by omega
    simp only [gFun, hm0]
  have hsign : ∀ j ≤ m₁, (-1 : ℤ) ^ (m₁ - j) = (-1 : ℤ) ^ m₁ * (-1 : ℤ) ^ j := fun j hj ↦ by
    have hpow : (-1 : ℤ) ^ m₁ = (-1 : ℤ) ^ (m₁ - j) * (-1 : ℤ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hsq : ((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ j) = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    calc
      (-1 : ℤ) ^ (m₁ - j) = (-1 : ℤ) ^ (m₁ - j) * (((-1 : ℤ) ^ j) * ((-1 : ℤ) ^ j)) := by
        rw [hsq, mul_one]
      _ = ((-1 : ℤ) ^ (m₁ - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by ring
      _ = (-1 : ℤ) ^ m₁ * (-1 : ℤ) ^ j := by rw [← hpow]
  have hsq_m1 : (-1 : ℤ) ^ m₁ * (-1 : ℤ) ^ m₁ = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hmul : ((n : ℤ) * (Nat.geode p (Finsupp.single i₀ m₀ + Finsupp.single i₁ m₁) : ℤ)) =
      (-1 : ℤ) ^ m₁ * ∑ j ∈ Finset.range (m₁ + 1),
        (-1 : ℤ) ^ j * ((n : ℤ) * Nat.hyperCatalan p (dFun j)) := by
    calc
      ((n : ℤ) * (Nat.geode p (Finsupp.single i₀ m₀ + Finsupp.single i₁ m₁) : ℤ))
        = (n : ℤ) * (((-1 : ℤ) ^ m₁ * (-1 : ℤ) ^ m₁) * gFun m₁) := by
          rw [hsq_m1, one_mul, hg_m1]
      _ = (-1 : ℤ) ^ m₁ * ((n : ℤ) * ((-1 : ℤ) ^ m₁ * gFun m₁)) := by ring
      _ = (-1 : ℤ) ^ m₁ *
            ((n : ℤ) * ∑ j ∈ Finset.range (m₁ + 1),
              (-1 : ℤ) ^ j * (Nat.hyperCatalan p (dFun j) : ℤ)) := by
          rw [htel m₁ le_rfl]
      _ = (-1 : ℤ) ^ m₁ * ∑ j ∈ Finset.range (m₁ + 1),
            (-1 : ℤ) ^ j * ((n : ℤ) * Nat.hyperCatalan p (dFun j)) := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    ((m₀ + m₁ + 1) * Nat.geode p (Finsupp.single i₀ m₀ + Finsupp.single i₁ m₁) : ℤ)
      = (-1 : ℤ) ^ m₁ * ∑ j ∈ Finset.range (m₁ + 1),
          (-1 : ℤ) ^ j * ((n : ℤ) * Nat.hyperCatalan p (dFun j)) := by
        simpa [n] using hmul
    _ = ∑ j ∈ Finset.range (m₁ + 1), (-1 : ℤ) ^ (m₁ - j) *
          ((m₀ + m₁ + 1).choose j : ℤ) *
          ((p i₀ * (m₀ + m₁ + 1 - j) + p i₁ * j).choose (m₀ + m₁) : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjle : j ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hch := mul_hyperCatalan_two_arity_eq_choose p hii m₀ m₁ j hjle
        change (-1 : ℤ) ^ m₁ * ((-1 : ℤ) ^ j * ((n : ℤ) * Nat.hyperCatalan p (dFun j))) = _
        rw [hch, hsign j hjle]
        ring

/-- Concrete non-vacuity witnesses for `Nat.hyperCatalan` and `Nat.geode` at two arities `(2, 3)`
as well as negative sharpness of `MvPowerSeries.linearVarSum_mul_cancel` when `σ` is empty. -/
theorem hyperCatalan_geode_witnesses :
    let p : Bool → ℕ := fun b ↦ if b then 3 else 2
    Nat.hyperCatalan p (Finsupp.single false 2 + Finsupp.single true 1) = 21 ∧
      Nat.hyperCatalan p (Finsupp.single false 1 + Finsupp.single true 2) = 28 ∧
      Nat.geode p (Finsupp.single false 2 + Finsupp.single true 0) = 5 ∧
      Nat.geode p (Finsupp.single false 1 + Finsupp.single true 1) = 16 ∧
      Nat.geode p (Finsupp.single false 0 + Finsupp.single true 2) = 12 := by
  classical
  intro p
  have hc21 : Nat.hyperCatalan p (Finsupp.single false 2 + Finsupp.single true 1) = 21 := by
    let d : Bool →₀ ℕ := Finsupp.single false 2 + Finsupp.single true 1
    have hd : d ≠ 0 := fun h0 ↦ by
      have := congrArg (fun f : Bool →₀ ℕ ↦ f false) h0
      simp [d] at this
    have hdeg : d.degree = 3 := by
      simp [d, map_add (Finsupp.degree : (Bool →₀ ℕ) →+ ℕ)]
    have hw : d.weight p = 7 := by
      rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [p]
    have hm : d.multinomial = 3 := by
      have hsub : d.support ⊆ ({false, true} : Finset Bool) := fun x _ ↦ by cases x <;> simp
      rw [Finsupp.multinomial_eq_of_support_subset hsub]
      have hbin := Nat.binomial_eq_choose (f := d) (by decide : false ≠ true)
      have hdf : d false = 2 := by simp [d]
      have hdt : d true = 1 := by simp [d]
      rw [hdf, hdt] at hbin
      norm_num at hbin
      exact hbin
    rw [Nat.hyperCatalan_eq_div p hd, hdeg, hw, hm]
    decide
  have hc12 : Nat.hyperCatalan p (Finsupp.single false 1 + Finsupp.single true 2) = 28 := by
    let d : Bool →₀ ℕ := Finsupp.single false 1 + Finsupp.single true 2
    have hd : d ≠ 0 := fun h0 ↦ by
      have := congrArg (fun f : Bool →₀ ℕ ↦ f false) h0
      simp [d] at this
    have hdeg : d.degree = 3 := by
      simp [d, map_add (Finsupp.degree : (Bool →₀ ℕ) →+ ℕ)]
    have hw : d.weight p = 8 := by
      rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp [p]
    have hm : d.multinomial = 3 := by
      have hsub : d.support ⊆ ({false, true} : Finset Bool) := fun x _ ↦ by cases x <;> simp
      rw [Finsupp.multinomial_eq_of_support_subset hsub]
      have hbin := Nat.binomial_eq_choose (f := d) (by decide : false ≠ true)
      have hdf : d false = 1 := by simp [d]
      have hdt : d true = 2 := by simp [d]
      rw [hdf, hdt] at hbin
      norm_num at hbin
      exact hbin
    rw [Nat.hyperCatalan_eq_div p hd, hdeg, hw, hm]
    decide
  have hg20 : Nat.geode p (Finsupp.single false 2 + Finsupp.single true 0) = 5 := by
    have h0 : Finsupp.single false 2 + Finsupp.single true 0 = Finsupp.single false 2 := by simp
    rw [h0, Nat.geode_single]
    have hm := Nat.mul_raneyCatalan_eq_choose 2 3
    have hc73 : (7 : ℕ).choose 3 = 35 := by decide
    rw [hc73] at hm
    have hp0 : p false = 2 := rfl
    rw [hp0, show (2 + 1 : ℕ) = 3 from rfl]
    omega
  have hg11 : Nat.geode p (Finsupp.single false 1 + Finsupp.single true 1) = 16 := by
    have hc := Nat.hyperCatalan_eq_sum_geode p (d := Finsupp.single false 2 + Finsupp.single true 1)
      (fun h0 ↦ by have := congrArg (fun f : Bool →₀ ℕ ↦ f false) h0; simp at this)
    have hsupp : (Finsupp.single false 2 + Finsupp.single true 1).support = {false, true} := by
      ext x; cases x <;> simp
    have hsub0 : Finsupp.single false 2 + Finsupp.single true 1 - Finsupp.single false 1 =
        Finsupp.single false 1 + Finsupp.single true 1 := by
      ext x; cases x <;> simp
    have hsub1 : Finsupp.single false 2 + Finsupp.single true 1 - Finsupp.single true 1 =
        Finsupp.single false 2 + Finsupp.single true 0 := by
      ext x; cases x <;> simp
    rw [hc21, hsupp, Finset.sum_pair (by decide : false ≠ true), hsub0, hsub1, hg20] at hc
    omega
  have hg02 : Nat.geode p (Finsupp.single false 0 + Finsupp.single true 2) = 12 := by
    have h0 : Finsupp.single false 0 + Finsupp.single true 2 = Finsupp.single true 2 := by simp
    rw [h0, Nat.geode_single]
    have hm := Nat.mul_raneyCatalan_eq_choose 3 3
    have hc103 : (10 : ℕ).choose 3 = 120 := by decide
    rw [hc103] at hm
    have hp1 : p true = 3 := rfl
    rw [hp1, show (2 + 1 : ℕ) = 3 from rfl]
    omega
  exact ⟨hc21, hc12, hg20, hg11, hg02⟩

/-- Sharpness counterexample: when `σ` is empty, `linearVarSum σ ℕ = 0` so left multiplication by
`linearVarSum σ ℕ` fails to be cancellative, and `1 + linearVarSum σ ℕ * G` cannot isolate `G`. -/
theorem geode_non_unique_of_isEmpty :
    linearVarSum Empty ℕ * (0 : MvPowerSeries Empty ℕ) =
      linearVarSum Empty ℕ * (1 : MvPowerSeries Empty ℕ) ∧
      (0 : MvPowerSeries Empty ℕ) ≠ 1 := by
  refine ⟨?_, zero_ne_one⟩
  ext d
  have hd0 : d = 0 := Subsingleton.elim d 0
  subst hd0
  simp

end Specializations

end MvPowerSeries
