module

public import PaperLib.Combinatorics.Enumerative.HyperCatalan.Defs

/-!
# Closed-Form Multinomial–Binomial Formula for Multivariate Hyper-Catalan Numbers

This module proves the exact closed-form multinomial–binomial identity for the multivariate
Hyper-Catalan numbers `Nat.hyperCatalan p d` using the unconditional division-free
Lagrange–Bürmann inversion theorem (`PowerSeries.nsmul_coeff_succ_implicitTreeSeries`):

$$\deg(d) \cdot \mathrm{hyperCatalan}(p, d)
  = d.\mathrm{multinomial} \cdot \binom{d.\mathrm{weight}(p)}{\deg(d) - 1}$$

for every nonzero multi-index $d : \sigma \to_0 \mathbb{N}$ and arbitrary arity family
$p : \sigma \to \mathbb{N}$, together with the divisibility corollary, exact quotient formula,
$(1 + d.\mathrm{weight}(p))$ companion identity, and specialization along coordinate axes to
Raney Fuss–Catalan numbers `Nat.raneyCatalan (p i) k`.

## Main declarations

- `Nat.degree_mul_hyperCatalan`: $\deg(d) \cdot \mathrm{hyperCatalan}(p, d) =
  d.\mathrm{multinomial} \cdot \binom{d.\mathrm{weight}(p)}{\deg(d) - 1}$.
- `Nat.dvd_multinomial_mul_choose_weight`: divisibility of the right-hand side by $\deg(d)$.
- `Nat.hyperCatalan_eq_div`: exact natural division formula.
- `Nat.one_add_weight_mul_hyperCatalan`: $(1 + d.\mathrm{weight}(p)) \cdot
  \mathrm{hyperCatalan}(p, d) = d.\mathrm{multinomial} \cdot
  \binom{d.\mathrm{weight}(p) + 1}{\deg(d)}$.
- `Nat.hyperCatalan_single`: single-variable reduction to `Nat.raneyCatalan (p i) k`.

## References

* Tewodros Amdeberhan, Doron Zeilberger, *Proofs Of Three Geode Conjectures*, arXiv:2506.17862
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries

namespace Nat

section ClosedForm

private noncomputable def truncatedHyperCatalanSeries {σ : Type*} (p : σ → ℕ)
    (s : Finset σ) : PowerSeries (MvPolynomial σ ℤ) := by
  classical
  exact PowerSeries.mk fun n ↦
    ∑ e ∈ s.finsuppAntidiag n, MvPolynomial.monomial e (Nat.hyperCatalan p e : ℤ)

private lemma coeff_coeff_truncatedHyperCatalanSeries {σ : Type*}
    (p : σ → ℕ) (s : Finset σ) (n : ℕ) (e : σ →₀ ℕ) :
    (PowerSeries.coeff n (truncatedHyperCatalanSeries p s)).coeff e =
      by classical
      exact if e.support ⊆ s ∧ e.degree = n then (Nat.hyperCatalan p e : ℤ) else 0 := by
  classical
  rw [truncatedHyperCatalanSeries, PowerSeries.coeff_mk, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hmem_iff : e ∈ s.finsuppAntidiag n ↔ e.support ⊆ s ∧ e.degree = n := by
    rw [Finset.mem_finsuppAntidiag']
    simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, and_comm]
  by_cases hcond : e.support ⊆ s ∧ e.degree = n
  · rw [ite_eq_left hcond]
    have hmem : e ∈ s.finsuppAntidiag n := hmem_iff.mpr hcond
    rw [Finset.sum_eq_single e]
    · simp
    · intro x _ hxe
      exact ite_eq_right hxe.symm
    · exact fun h ↦ absurd hmem h
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [ite_eq_right]
    rintro rfl
    exact hcond (hmem_iff.mp hx)

private lemma coeff_coeff_truncatedHyperCatalanSeries_pow {σ : Type*}
    (p : σ → ℕ) (s : Finset σ) (k n : ℕ) (e : σ →₀ ℕ) :
    (PowerSeries.coeff n (truncatedHyperCatalanSeries p s ^ k)).coeff e =
      by classical
      exact if e.support ⊆ s ∧ e.degree = n then
        MvPowerSeries.coeff e (MvPowerSeries.hyperCatalanSeries p ℤ ^ k)
      else 0 := by
  classical
  induction k generalizing n e with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hcond : e.support ⊆ s ∧ e.degree = n
    · rw [ite_eq_left hcond]
      by_cases he : e = 0
      · subst he
        obtain rfl : n = 0 := by simpa using hcond.2.symm
        simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
      · have hn : n ≠ 0 := fun hn0 ↦ he ((Finsupp.degree_eq_zero_iff e).mp (hcond.2.trans hn0))
        rw [PowerSeries.coeff_one, ite_eq_right hn, MvPowerSeries.coeff_one, ite_eq_right he]
        simp
    · rw [ite_eq_right hcond, PowerSeries.coeff_one]
      split_ifs with hn0
      · subst hn0
        rw [MvPolynomial.coeff_one, ite_eq_right]
        rintro rfl
        exact hcond ⟨by simp, by simp⟩
      · simp
  | succ k ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_comm]
    by_cases hcond : e.support ⊆ s ∧ e.degree = n
    · rw [ite_eq_left hcond]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hab' : ab.1 + ab.2 = e := by rwa [← Finset.HasAntidiagonal.mem_antidiagonal]
      have hsub1 : ab.1.support ⊆ s :=
        (Finsupp.support_mono (le_iff_exists_add.mpr ⟨ab.2, hab'.symm⟩)).trans hcond.1
      have hsub2 : ab.2.support ⊆ s :=
        (Finsupp.support_mono (le_iff_exists_add'.mpr ⟨ab.1, hab'.symm⟩)).trans hcond.1
      have hdegsum : ab.1.degree + ab.2.degree = n := by
        rw [← map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ), hab', hcond.2]
      have hmem : (ab.1.degree, ab.2.degree) ∈ Finset.antidiagonal n :=
        Finset.mem_antidiagonal.mpr hdegsum
      rw [Finset.sum_eq_single (ab.1.degree, ab.2.degree)]
      · rw [ih ab.1.degree ab.1, ite_eq_left ⟨hsub1, rfl⟩,
          coeff_coeff_truncatedHyperCatalanSeries, ite_eq_left ⟨hsub2, rfl⟩,
          MvPowerSeries.coeff_hyperCatalanSeries]
      · rintro ⟨i, j⟩ hij hne
        rw [Finset.mem_antidiagonal] at hij
        rw [coeff_coeff_truncatedHyperCatalanSeries]
        split_ifs with h2
        · exfalso; apply hne; ext
          · dsimp only; omega
          · exact h2.2.symm
        · exact mul_zero _
      · exact fun h ↦ absurd hmem h
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hab' : ab.1 + ab.2 = e := by rwa [← Finset.HasAntidiagonal.mem_antidiagonal]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [ih ij.1 ab.1, coeff_coeff_truncatedHyperCatalanSeries]
      split_ifs with h1 h2
      · exfalso
        apply hcond
        refine ⟨?_, ?_⟩
        · rw [← hab']
          exact Finsupp.support_add.trans (Finset.union_subset h1.1 h2.1)
        · rw [← hab', map_add (Finsupp.degree : (σ →₀ ℕ) →+ ℕ), h1.2, h2.2, hij]
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

private noncomputable def truncPhi {σ : Type*} (p : σ → ℕ) (s : Finset σ) :
    PowerSeries (MvPolynomial σ ℤ) :=
  ∑ i ∈ s, PowerSeries.C (MvPolynomial.X i : MvPolynomial σ ℤ) * (1 + PowerSeries.X) ^ p i

private lemma truncatedHyperCatalanSeries_eq {σ : Type*} (p : σ → ℕ) (s : Finset σ) :
    truncatedHyperCatalanSeries p s - 1 = PowerSeries.implicitTreeSeries (truncPhi p s) := by
  classical
  rw [PowerSeries.eq_implicitTreeSeries_iff]
  have hconst0 : PowerSeries.constantCoeff (truncatedHyperCatalanSeries p s - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hc0 : PowerSeries.coeff 0 (truncatedHyperCatalanSeries p s) = 1 := by
      ext e
      rw [coeff_coeff_truncatedHyperCatalanSeries, MvPolynomial.coeff_one]
      by_cases he : e = 0
      · subst he; simp
      · have hne0 : e.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff e).mp he
        rw [ite_eq_right (fun h : e.support ⊆ s ∧ e.degree = 0 ↦ hne0 h.2),
          ite_eq_right he]
    rw [hc0, sub_self]
  refine ⟨hconst0, ?_⟩
  have hTs : PowerSeries.HasSubst (truncatedHyperCatalanSeries p s - 1) :=
    .of_constantCoeff_zero' hconst0
  have hsubst : (truncPhi p s).subst (truncatedHyperCatalanSeries p s - 1) =
      ∑ i ∈ s, PowerSeries.C (MvPolynomial.X i : MvPolynomial σ ℤ) *
        (truncatedHyperCatalanSeries p s) ^ p i := by
    dsimp only [truncPhi]
    rw [← PowerSeries.coe_substAlgHom hTs, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_C, PowerSeries.subst_X hTs, ← PowerSeries.C_apply, add_sub_cancel]
  rw [hsubst]
  ext n
  cases n with
  | zero =>
    rw [← sub_eq_zero]
    have h0 : PowerSeries.coeff 0 (truncatedHyperCatalanSeries p s - 1) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst0]
    have h1 : PowerSeries.coeff 0 (PowerSeries.X * ∑ i ∈ s,
        PowerSeries.C (MvPolynomial.X i : MvPolynomial σ ℤ) *
          (truncatedHyperCatalanSeries p s) ^ p i) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        zero_mul]
    rw [h0, h1, sub_self]
  | succ n =>
    have hlhs_sub : PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s - 1) =
        PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s) := by
      have h1 : PowerSeries.coeff (n + 1) (1 : PowerSeries (MvPolynomial σ ℤ)) = 0 := by
        rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
      change (truncatedHyperCatalanSeries p s - 1) (Finsupp.single () (n + 1)) =
        (truncatedHyperCatalanSeries p s) (Finsupp.single () (n + 1))
      change PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s) -
          PowerSeries.coeff (n + 1) (1 : PowerSeries (MvPolynomial σ ℤ)) =
        PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s)
      rw [h1, sub_zero]
    rw [PowerSeries.coeff_succ_X_mul, hlhs_sub, map_sum]
    have hfin : PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s) =
        ∑ i ∈ s, PowerSeries.coeff n
          (PowerSeries.C (MvPolynomial.X i : MvPolynomial σ ℤ) *
            truncatedHyperCatalanSeries p s ^ p i) := by
      ext e
      rw [coeff_coeff_truncatedHyperCatalanSeries, MvPolynomial.coeff_sum]
      simp_rw [PowerSeries.coeff_C_mul, MvPolynomial.coeff_X_mul']
      by_cases hcond : e.support ⊆ s ∧ e.degree = n + 1
      · rw [ite_eq_left hcond]
        have he0 : e ≠ 0 := by
          intro h0
          have : e.degree = 0 := by simp [h0]
          omega
        rw [Nat.hyperCatalan_eq_sum_support p he0, Nat.cast_sum]
        calc
          ∑ i ∈ e.support,
              ((MvPowerSeries.coeff (e - Finsupp.single i 1)
                (MvPowerSeries.hyperCatalanSeries p ℕ ^ p i) : ℕ) : ℤ)
            = ∑ i ∈ e.support,
                MvPowerSeries.coeff (e - Finsupp.single i 1)
                  (MvPowerSeries.hyperCatalanSeries p ℤ ^ p i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hm : (MvPowerSeries.hyperCatalanSeries p ℕ ^ p i).map (Nat.castRingHom ℤ) =
                    MvPowerSeries.hyperCatalanSeries p ℤ ^ p i := by
                  rw [map_pow, MvPowerSeries.map_hyperCatalanSeries]
                rw [← hm, MvPowerSeries.coeff_map, Nat.coe_castRingHom]
          _ = ∑ i ∈ e.support,
                if i ∈ e.support then
                  (PowerSeries.coeff n (truncatedHyperCatalanSeries p s ^ p i)).coeff
                    (e - Finsupp.single i 1)
                else 0 := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [ite_eq_left hi]
              have hsub' : (e - Finsupp.single i 1).support ⊆ s :=
                (Finsupp.support_mono tsub_le_self).trans hcond.1
              have hdeg' : (e - Finsupp.single i 1).degree = n := by
                rw [MvPowerSeries.degree_sub_single_one_eq hi, hcond.2, Nat.add_sub_cancel]
              rw [coeff_coeff_truncatedHyperCatalanSeries_pow p s (p i) n _,
                ite_eq_left ⟨hsub', hdeg'⟩]
          _ = ∑ i ∈ s,
                if i ∈ e.support then
                  (PowerSeries.coeff n (truncatedHyperCatalanSeries p s ^ p i)).coeff
                    (e - Finsupp.single i 1)
                else 0 := by
              refine Finset.sum_subset hcond.1 fun i _ hni ↦ ?_
              rw [ite_eq_right hni]
      · rw [ite_eq_right hcond]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        split_ifs with his
        · rw [coeff_coeff_truncatedHyperCatalanSeries_pow, ite_eq_right]
          intro ⟨hsub', hdeg'⟩
          apply hcond
          refine ⟨?_, ?_⟩
          · have hsub_add : e = (e - Finsupp.single i 1) + Finsupp.single i 1 :=
              (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp his)).symm
            rw [hsub_add]
            exact Finsupp.support_add.trans (Finset.union_subset hsub' (by simp [hi]))
          · rw [MvPowerSeries.degree_sub_single_one_eq his] at hdeg'
            have hpos : 0 < e.degree := by
              have := Finsupp.mem_support_iff.mp his
              exact Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff e).mp
                (fun h0 ↦ this (by simp [h0])))
            omega
        · rfl
    exact congrArg (fun P : MvPolynomial σ ℤ ↦ P.coeff _) hfin

private lemma prod_X_pow_coeff {σ : Type*} [DecidableEq σ] (s : Finset σ)
    (k : σ → ℕ) (e : σ →₀ ℕ) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ) ^ k i).coeff e =
      if (∀ i ∈ s, e i = k i) ∧ e.support ⊆ s then 1 else 0 := by
  have hprod : ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ) ^ k i =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (k i)) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.coeff_monomial]
  have heq : (∑ i ∈ s, Finsupp.single i (k i)) = e ↔
      (∀ i ∈ s, e i = k i) ∧ e.support ⊆ s := by
    rw [Finsupp.ext_iff]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hsi := (h i).symm
        simpa [sum_apply, Finsupp.single_apply, hi] using hsi
      · by_contra his
        have hsi := (h i).symm
        simp only [sum_apply, Finsupp.single_apply] at hsi
        rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (ne_of_mem_of_not_mem hj his).symm] at hsi
        exact (Finsupp.mem_support_iff.mp hi) hsi
    · rintro ⟨hk, hsub⟩ i
      simp only [sum_apply, Finsupp.single_apply]
      by_cases hi : i ∈ s
      · rw [Finset.sum_eq_single i]
        · simp [hk i hi]
        · intro j _ hji; exact ite_eq_right hji.symm
        · exact fun h ↦ absurd hi h
      · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (ne_of_mem_of_not_mem hj hi).symm]
        exact (Finsupp.notMem_support_iff.mp (fun hmem ↦ hi (hsub hmem))).symm
  by_cases h : (∑ i ∈ s, Finsupp.single i (k i)) = e
  · rw [ite_eq_left h.symm, ite_eq_left (heq.mp h)]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right (mt heq.mpr h)]

private lemma coeff_one_add_X_pow_int {σ : Type*} (N r : ℕ) :
    PowerSeries.coeff r ((1 + PowerSeries.X : PowerSeries (MvPolynomial σ ℤ)) ^ N) =
      MvPolynomial.C (N.choose r : ℤ) := by
  have hpoly :
      (((1 + Polynomial.X : Polynomial (MvPolynomial σ ℤ)) ^ N :
          Polynomial (MvPolynomial σ ℤ)) :
        PowerSeries (MvPolynomial σ ℤ)) =
        (1 + PowerSeries.X : PowerSeries (MvPolynomial σ ℤ)) ^ N := by
    simp
  rw [← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial _), Polynomial.coeff_X_add_one_pow]
  simp

/-- **Multinomial–binomial recurrence equation for Hyper-Catalan numbers.** For every index type
$\sigma$, arity family $p : \sigma \to \mathbb{N}$, and nonzero multi-index $d : \sigma \to_0
\mathbb{N}$,
$$\deg(d) \cdot \mathrm{hyperCatalan}(p, d)
  = d.\mathrm{multinomial} \cdot \binom{d.\mathrm{weight}(p)}{\deg(d) - 1}.$$ -/
theorem degree_mul_hyperCatalan {σ : Type*} (p : σ → ℕ) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    d.degree * hyperCatalan p d = d.multinomial * (d.weight p).choose (d.degree - 1) := by
  classical
  have hdeg_pos : 0 < d.degree :=
    Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg_pos.ne'
  rw [Nat.succ_eq_add_one] at hn
  let s : Finset σ := d.support
  have hlb := PowerSeries.nsmul_coeff_succ_implicitTreeSeries (truncPhi p s) n
  have hsub1 : PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s - 1) =
      PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s) := by
    have h1 : PowerSeries.coeff (n + 1) (1 : PowerSeries (MvPolynomial σ ℤ)) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    change PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s) -
        PowerSeries.coeff (n + 1) (1 : PowerSeries (MvPolynomial σ ℤ)) =
      PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s)
    rw [h1, sub_zero]
  rw [← truncatedHyperCatalanSeries_eq p s, hsub1] at hlb
  have hcoef := congrArg (fun P : MvPolynomial σ ℤ ↦ P.coeff d) hlb
  have hlhs : ((n + 1) • PowerSeries.coeff (n + 1) (truncatedHyperCatalanSeries p s)).coeff d =
      (d.degree * hyperCatalan p d : ℤ) := by
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_coeff_truncatedHyperCatalanSeries,
      ite_eq_left ⟨Finset.Subset.refl _, hn⟩, nsmul_eq_mul, hn]
  have hterm_coeff : ∀ k ∈ s.piAntidiag (n + 1),
      (PowerSeries.coeff n
          ((Nat.multinomial s k : PowerSeries (MvPolynomial σ ℤ)) *
            ∏ i ∈ s,
              (PowerSeries.C (MvPolynomial.X i : MvPolynomial σ ℤ) *
                (1 + PowerSeries.X) ^ p i) ^ k i)).coeff d =
        if ∀ i ∈ s, d i = k i then
          ((Nat.multinomial s k * (∑ i ∈ s, p i * k i).choose n : ℕ) : ℤ)
        else 0 := fun k _ ↦ by
    have hprod_split :
        (∏ i ∈ s,
            (PowerSeries.C (MvPolynomial.X i : MvPolynomial σ ℤ) *
              (1 + PowerSeries.X) ^ p i) ^ k i) =
          PowerSeries.C (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ) ^ k i) *
            (1 + PowerSeries.X : PowerSeries (MvPolynomial σ ℤ)) ^ (∑ i ∈ s, p i * k i) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, map_prod]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ (map_pow _ _ _).symm
      · rw [show (∑ i ∈ s, p i * k i) = ∑ i ∈ s, (fun i ↦ p i * k i) i from rfl,
          Finset.prod_congr rfl (fun i _ ↦ (pow_mul (1 + PowerSeries.X : PowerSeries _)
            (p i) (k i)).symm),
          ← Finset.prod_pow_eq_pow_sum]
    have hnat_C : (Nat.multinomial s k : MvPolynomial σ ℤ) =
        MvPolynomial.C (Nat.multinomial s k : ℤ) := by
      simp
    rw [hprod_split, show (Nat.multinomial s k : PowerSeries (MvPolynomial σ ℤ)) =
        PowerSeries.C (Nat.multinomial s k : MvPolynomial σ ℤ) by rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_one_add_X_pow_int,
      hnat_C, MvPolynomial.coeff_C_mul, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, prod_X_pow_coeff s k d]
    have hsub : d.support ⊆ s := Finset.Subset.refl _
    simp only [hsub, and_true]
    split_ifs <;> simp [mul_comm]
  have hrhs : (PowerSeries.coeff n ((truncPhi p s) ^ (n + 1))).coeff d =
      (d.multinomial * (d.weight p).choose (d.degree - 1) : ℤ) := by
    dsimp only [truncPhi]
    rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum, MvPolynomial.coeff_sum]
    have hex : (d : σ → ℕ) ∈ s.piAntidiag (n + 1) := by
      rw [Finset.mem_piAntidiag]
      exact ⟨by rw [← Finsupp.degree_apply, hn], fun i hi ↦ Finsupp.mem_support_iff.mpr hi⟩
    rw [Finset.sum_eq_single (d : σ → ℕ)]
    · rw [hterm_coeff (d : σ → ℕ) hex, ite_eq_left (fun _ _ ↦ rfl)]
      have hmult : Nat.multinomial s d = d.multinomial := (Finsupp.multinomial_eq d).symm
      have hw : ∑ i ∈ s, p i * d i = d.weight p := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, mul_comm]
      rw [hmult, hw, hn, Nat.add_sub_cancel]
      simp
    · intro k hk hne
      rw [hterm_coeff k hk, ite_eq_right]
      intro heq
      apply hne
      ext i
      by_cases hi : i ∈ s
      · exact (heq i hi).symm
      · have hdi : d i = 0 := Finsupp.notMem_support_iff.mp hi
        have hki : k i = 0 := by
          by_contra hk0
          exact hi ((Finset.mem_piAntidiag.mp hk).2 i hk0)
        rw [hki, hdi]
    · exact fun h ↦ absurd hex h
  exact Int.ofNat.inj (hlhs.symm.trans (hcoef.trans hrhs))

/-- Divisibility of $d.\mathrm{multinomial} \cdot \binom{d.\mathrm{weight}(p)}{\deg(d) - 1}$ by
$\deg(d)$ for every nonzero multi-index $d$. -/
theorem dvd_multinomial_mul_choose_weight {σ : Type*} (p : σ → ℕ) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    d.degree ∣ d.multinomial * (d.weight p).choose (d.degree - 1) :=
  ⟨hyperCatalan p d, (degree_mul_hyperCatalan p hd).symm⟩

/-- Exact division closed form for `Nat.hyperCatalan` at any nonzero multi-index $d$. -/
theorem hyperCatalan_eq_div {σ : Type*} (p : σ → ℕ) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    hyperCatalan p d = d.multinomial * (d.weight p).choose (d.degree - 1) / d.degree := by
  have hdeg_pos : 0 < d.degree :=
    Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd)
  rw [← degree_mul_hyperCatalan p hd, Nat.mul_div_cancel_left _ hdeg_pos]

/-- Companion closed form $(1 + d.\mathrm{weight}(p)) \cdot \mathrm{hyperCatalan}(p, d) =
d.\mathrm{multinomial} \cdot \binom{d.\mathrm{weight}(p) + 1}{\deg(d)}$. -/
theorem one_add_weight_mul_hyperCatalan {σ : Type*} (p : σ → ℕ) (d : σ →₀ ℕ) :
    (1 + d.weight p) * hyperCatalan p d = d.multinomial * (d.weight p + 1).choose d.degree := by
  by_cases hd : d = 0
  · subst hd; simp [Finsupp.multinomial]
  · have hdeg_pos : 0 < d.degree :=
      Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff d).mp hd)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdeg_pos.ne'
    rw [Nat.succ_eq_add_one] at hn
    have hdeg_sub : d.degree - 1 = n := by rw [hn, Nat.add_sub_cancel]
    have hdeg_add : n + 1 = d.degree := hn.symm
    apply Nat.eq_of_mul_eq_mul_left hdeg_pos
    calc
      d.degree * ((1 + d.weight p) * hyperCatalan p d)
        = (1 + d.weight p) * (d.degree * hyperCatalan p d) := by ring
      _ = (d.weight p + 1) * (d.multinomial * (d.weight p).choose n) := by
        rw [degree_mul_hyperCatalan p hd, hdeg_sub, add_comm 1 (d.weight p)]
      _ = d.multinomial * ((d.weight p + 1) * (d.weight p).choose n) := by ring
      _ = d.multinomial * ((d.weight p + 1).choose (n + 1) * (n + 1)) := by
        rw [Nat.add_one_mul_choose_eq]
      _ = d.degree * (d.multinomial * (d.weight p + 1).choose d.degree) := by
        rw [hdeg_add]; ring

/-- Along any single coordinate axis $d = k e_i$, `Nat.hyperCatalan p (Finsupp.single i k)` reduces
to the Raney Fuss–Catalan number `Nat.raneyCatalan (p i) k`. -/
@[simp]
theorem hyperCatalan_single {σ : Type*} (p : σ → ℕ) (i : σ) (k : ℕ) :
    hyperCatalan p (Finsupp.single i k) = Nat.raneyCatalan (p i) k := by
  cases k with
  | zero => simp
  | succ k =>
    have hw : (Finsupp.single i (k + 1)).weight p = p i * (k + 1) := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, mul_comm]
    have hmult : (Finsupp.single i (k + 1)).multinomial = 1 := by
      rw [Finsupp.multinomial_eq, Finsupp.support_single _ (Nat.succ_ne_zero k),
        Nat.multinomial_singleton]
    have h1 := one_add_weight_mul_hyperCatalan p (Finsupp.single i (k + 1))
    rw [hw, hmult, Finsupp.degree_single, one_mul, add_comm 1 (p i * (k + 1)),
      ← Nat.mul_raneyCatalan_eq_choose (p i) (k + 1)] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h1

end ClosedForm

end Nat
