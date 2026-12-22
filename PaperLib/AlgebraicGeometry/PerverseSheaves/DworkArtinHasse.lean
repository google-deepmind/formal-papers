module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DworkTeichmuller
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Dwork Uniformizer, Restricted Power Series, and the Artin–Hasse Exponential

Constructs the Dwork uniformizer `π ∈ ℂ_[p]` solving `π ^ (p - 1) = -p`, establishes its exact
`p`-adic norm and Legendre-valuation factorial bound, develops formal exponential substitution,
rescaling, and ultrametric restricted power-series evaluation on the closed unit disk, and proves
the Dieudonné–Dwork `p`-adic integrality of the Artin–Hasse exponential
`E_p(X) = exp(∑_{k ≥ 0} X ^ (p ^ k) / p ^ k) ∈ ℚ⟦X⟧`.

## Main declarations

* `AlgebraicGeometry.Dwork.dworkPi`, `AlgebraicGeometry.Dwork.dworkPi_pow`,
  `AlgebraicGeometry.Dwork.norm_dworkPi`, `AlgebraicGeometry.Dwork.norm_dworkPi_pos`,
  `AlgebraicGeometry.Dwork.norm_dworkPi_lt_one`,
  `AlgebraicGeometry.Dwork.norm_factorial_inv_mul_dworkPi_pow_le`
* `AlgebraicGeometry.Dwork.subst_exp_add`, `AlgebraicGeometry.Dwork.subst_exp_nsmul`,
  `AlgebraicGeometry.Dwork.subst_exp_sum`, `AlgebraicGeometry.Dwork.coeff_subst_eq_sum`,
  `AlgebraicGeometry.Dwork.rescale_subst`, `AlgebraicGeometry.Dwork.map_subst_exp`
* `AlgebraicGeometry.Dwork.norm_coeff_mul_pow_mul_le`,
  `AlgebraicGeometry.Dwork.norm_coeff_mul_pow_pow_le`,
  `AlgebraicGeometry.Dwork.norm_coeff_mul_pow_prod_le`,
  `AlgebraicGeometry.Dwork.isRestricted_one_of_decay`,
  `AlgebraicGeometry.Dwork.isRestricted_subst_X_pow`,
  `AlgebraicGeometry.Dwork.evalAt_subst_X_pow`,
  `AlgebraicGeometry.Dwork.evalAt_prod_of_isRestricted`,
  `AlgebraicGeometry.Dwork.evalAt_pow_of_isRestricted`,
  `AlgebraicGeometry.Dwork.norm_le_of_hasSum_norm_le`
* `AlgebraicGeometry.Dwork.artinHasseLog`, `AlgebraicGeometry.Dwork.artinHasse`,
  `AlgebraicGeometry.Dwork.constantCoeff_artinHasse`,
  `AlgebraicGeometry.Dwork.coeff_one_artinHasse`,
  `AlgebraicGeometry.Dwork.norm_coeff_artinHasse_le_one`
-/

public section

open scoped Polynomial PowerSeries

namespace AlgebraicGeometry.Dwork

/-- Existence of a `(p - 1)`-st root `π ∈ ℂ_[p]` of `-p` for every prime `p`. -/
lemma exists_dworkPi (p : ℕ) [hp : Fact p.Prime] :
    ∃ π : ℂ_[p], π ^ (p - 1) = -(p : ℂ_[p]) := by
  let Q : Polynomial ℂ_[p] := Polynomial.X ^ (p - 1) + Polynomial.C (p : ℂ_[p])
  have hdeg : Q.degree ≠ 0 := by
    have hpm1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    have hnd : Q.natDegree = p - 1 := by
      have hlt : (Polynomial.C (p : ℂ_[p])).natDegree <
          (Polynomial.X ^ (p - 1) : Polynomial ℂ_[p]).natDegree := by
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hQne : Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hnd; omega
    rw [Polynomial.degree_eq_natDegree hQne, hnd]
    exact_mod_cast (by omega : p - 1 ≠ 0)
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_root Q hdeg
  refine ⟨π, ?_⟩
  have hev : π ^ (p - 1) + (p : ℂ_[p]) = 0 := by simpa [Q] using hπ
  exact eq_neg_of_add_eq_zero_left hev

/-- A fixed root `π ∈ ℂ_[p]` of `π ^ (p - 1) = -p`. -/
@[expose]
noncomputable def dworkPi (p : ℕ) [Fact p.Prime] : ℂ_[p] :=
  Classical.choose (exists_dworkPi p)

/-- Defining equation `(dworkPi p) ^ (p - 1) = -p` of the Dwork uniformizer in `ℂ_[p]`. -/
theorem dworkPi_pow (p : ℕ) [Fact p.Prime] : (dworkPi p) ^ (p - 1) = -(p : ℂ_[p]) :=
  Classical.choose_spec (exists_dworkPi p)

/-- Exact `p`-adic norm `‖dworkPi p‖ = p ^ (-1 / (p - 1))` of the Dwork uniformizer. -/
theorem norm_dworkPi (p : ℕ) [hp : Fact p.Prime] :
    ‖dworkPi p‖ = (p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpm1_pos.ne'
  have hpow : ‖dworkPi p‖ ^ (p - 1) =
      ((p : ℝ) ^ (-(1 : ℝ) / ((p - 1 : ℕ) : ℝ))) ^ (p - 1) := by
    rw [← norm_pow, dworkPi_pow, norm_neg, show (p : ℂ_[p]) = ((p : ℚ) : ℂ_[p]) by simp,
      norm_ratCast_cp, Rat.cast_natCast, Padic.norm_p, ← Real.rpow_natCast,
      ← Real.rpow_mul hp_pos.le, div_mul_cancel₀ _ hpm1_ne, Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hp_pos.le _) hpm1_pos.ne').mp hpow

/-- Positivity of the `p`-adic norm `‖dworkPi p‖`. -/
theorem norm_dworkPi_pos (p : ℕ) [hp : Fact p.Prime] : 0 < ‖dworkPi p‖ := by
  rw [norm_dworkPi]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _

/-- Strict unit-ball bound `‖dworkPi p‖ < 1` for the Dwork uniformizer. -/
theorem norm_dworkPi_lt_one (p : ℕ) [hp : Fact p.Prime] : ‖dworkPi p‖ < 1 := by
  rw [norm_dworkPi]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hexp : -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt))
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp

private lemma norm_factorial_inv_cp (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ‖((m.factorial : ℂ_[p])⁻¹)‖ = (p : ℝ) ^ (multiplicity p m.factorial : ℝ) := by
  rw [norm_inv, show (m.factorial : ℂ_[p]) = ((m.factorial : ℚ) : ℂ_[p]) by simp,
    norm_ratCast_cp, Rat.cast_natCast,
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    Padic.valuation_natCast, zpow_neg, inv_inv, ← Real.rpow_intCast, Int.cast_natCast]

/-- Legendre-valuation factorial bound `‖(m!)⁻¹‖ * ‖dworkPi p‖ ^ m ≤ ‖dworkPi p‖` for `m ≥ 1`. -/
theorem norm_factorial_inv_mul_dworkPi_pow_le {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    (hm : 1 ≤ m) :
    ‖((m.factorial : ℂ_[p])⁻¹)‖ * ‖dworkPi p‖ ^ m ≤ ‖dworkPi p‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp.out.one_lt.le
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hp.out.one_lt)
  have hv_lt : (p - 1) * multiplicity p m.factorial < m :=
    sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
  have hv_le : (p - 1) * multiplicity p m.factorial ≤ m - 1 := by omega
  have hv_r : (multiplicity p m.factorial : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hpm1_pos, mul_comm]
    exact_mod_cast hv_le
  rw [norm_factorial_inv_cp, norm_dworkPi, ← Real.rpow_natCast,
    ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  calc
    (multiplicity p m.factorial : ℝ) + -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) * (m : ℝ)
        ≤ ((m - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) + -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) * (m : ℝ) := by
          linarith
    _ = -(1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
          rw [hm_sub]; ring

/-- Additive law `exp(g₁ + g₂) = exp(g₁) * exp(g₂)` for formal power series with zero constant
term over a commutative `ℚ`-algebra. -/
theorem subst_exp_add {A : Type*} [CommRing A] [Algebra ℚ A] {g₁ g₂ : A⟦X⟧}
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0) :
    (PowerSeries.exp A).subst (g₁ + g₂) =
      (PowerSeries.exp A).subst g₁ * (PowerSeries.exp A).subst g₂ := by
  have hg12 : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by simp [hg₁, hg₂]
  rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp hg12)
      (by simp [hg₁, hg₂]), PowerSeries.logOf_mul (by simp [hg₁]) (by simp [hg₂]),
    PowerSeries.logOf_subst_exp hg12, PowerSeries.logOf_subst_exp hg₁,
    PowerSeries.logOf_subst_exp hg₂]

/-- Natural-multiple power law `exp(m • g) = exp(g) ^ m` for a formal power series `g` with zero
constant term over a commutative `ℚ`-algebra. -/
theorem subst_exp_nsmul {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) (m : ℕ) :
    (PowerSeries.exp A).subst (m • g) = ((PowerSeries.exp A).subst g) ^ m := by
  induction m with
  | zero =>
    rw [zero_nsmul, pow_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one, map_one]
  | succ m ih =>
    rw [succ_nsmul, subst_exp_add (by simp [hg]) hg, ih, pow_succ]

/-- Finite-sum product law `exp(∑ i ∈ s, g i) = ∏ i ∈ s, exp(g i)` for formal power series with
zero constant terms over a commutative `ℚ`-algebra. -/
theorem subst_exp_sum {A : Type*} [CommRing A] [Algebra ℚ A] {ι : Type*} (s : Finset ι)
    (g : ι → A⟦X⟧) (hg : ∀ i ∈ s, PowerSeries.constantCoeff (g i) = 0) :
    (PowerSeries.exp A).subst (∑ i ∈ s, g i) = ∏ i ∈ s, (PowerSeries.exp A).subst (g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one, map_one]
  | insert a s ha ih =>
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ s, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      subst_exp_add (hg a (Finset.mem_insert_self a s)) hsum0,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Truncated coefficient formula for formal substitution `f.subst g` when `g` has zero constant
term: `[X^k](f ∘ g) = ∑_{j = 0}^k ([X^j] f) * ([X^k] g^j)`. -/
theorem coeff_subst_eq_sum {A : Type*} [CommRing A] (f g : A⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 0) (k : ℕ) :
    PowerSeries.coeff k (f.subst g) =
      ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j f * PowerSeries.coeff k (g ^ j) := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.range (k + 1))]
  · rfl
  · intro j hj
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hj ⊢
    by_contra hge
    have hdvd : PowerSeries.X ^ j ∣ g ^ j :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hg) j
    have h0 : PowerSeries.coeff k (g ^ j) = 0 := PowerSeries.X_pow_dvd_iff.mp hdvd k (by omega)
    exact hj (by rw [h0, smul_zero])

/-- Commutation of power-series rescaling `h(X) ↦ h(c X)` with formal substitution `f.subst g`
when `g` has zero constant term. -/
theorem rescale_subst {A : Type*} [CommRing A] (c : A) (f g : A⟦X⟧)
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.rescale c (f.subst g) = f.subst (PowerSeries.rescale c g) := by
  have hcg : PowerSeries.constantCoeff (PowerSeries.rescale c g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  ext k
  rw [PowerSeries.coeff_rescale, coeff_subst_eq_sum f g hg k,
    coeff_subst_eq_sum f (PowerSeries.rescale c g) hcg k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_pow, PowerSeries.coeff_rescale]
  ring

/-- Commutation of coefficientwise ring homomorphisms `φ : A →+* B` between commutative
`ℚ`-algebras with formal exponential substitution `(exp A).subst g` when `g(0) = 0`. -/
theorem map_subst_exp {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →+* B) (g : A⟦X⟧) (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map φ ((PowerSeries.exp A).subst g) =
      (PowerSeries.exp B).subst (PowerSeries.map φ g) := by
  have hbg : PowerSeries.constantCoeff (PowerSeries.map φ g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_zero]
  ext k
  rw [PowerSeries.coeff_map, coeff_subst_eq_sum _ g hg k,
    coeff_subst_eq_sum _ (PowerSeries.map φ g) hbg k, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj_ne : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac : φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) =
      algebraMap ℚ B (1 / (j.factorial : ℚ)) := by
    have h1 : φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) * (j.factorial : B) = 1 := by
      rw [← map_natCast φ, ← map_mul, ← map_natCast (algebraMap ℚ A), ← map_mul,
        one_div_mul_cancel hj_ne, map_one, map_one]
    have h2 : (j.factorial : B) * algebraMap ℚ B (1 / (j.factorial : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ B), ← map_mul, mul_one_div_cancel hj_ne, map_one]
    calc
      φ (algebraMap ℚ A (1 / (j.factorial : ℚ)))
          = φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) *
              ((j.factorial : B) * algebraMap ℚ B (1 / (j.factorial : ℚ))) := by rw [h2, mul_one]
      _ = (φ (algebraMap ℚ A (1 / (j.factorial : ℚ))) * (j.factorial : B)) *
              algebraMap ℚ B (1 / (j.factorial : ℚ)) := by rw [mul_assoc]
      _ = algebraMap ℚ B (1 / (j.factorial : ℚ)) := by rw [h1, one_mul]
  rw [map_mul, PowerSeries.coeff_exp, PowerSeries.coeff_exp, hfac,
    ← PowerSeries.coeff_map, map_pow]

/-- Ultrametric Cauchy-product decay bound: if `‖coeff n f‖ * R ^ n ≤ M` and
`‖coeff n g‖ * R ^ n ≤ N` for all `n`, then `‖coeff n (f * g)‖ * R ^ n ≤ M * N`. -/
theorem norm_coeff_mul_pow_mul_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f g : K⟦X⟧} {R M N : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ * R ^ n ≤ M)
    (hg : ∀ n, ‖PowerSeries.coeff n g‖ * R ^ n ≤ N) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ * R ^ n ≤ M * N := by
  rw [PowerSeries.coeff_mul]
  have hRn : 0 ≤ R ^ n := pow_nonneg hR n
  calc
    ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * R ^ n
        ≤ (M * N / R ^ n) * R ^ n := by
          rcases eq_or_lt_of_le hRn with h0 | hpos
          · rw [← h0, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ hpos.le
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
              (div_nonneg (mul_nonneg hM hN) hpos.le) fun p hp ↦ ?_
            have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
            rw [norm_mul, le_div_iff₀ hpos, ← hsum, pow_add]
            calc
              ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖ * (R ^ p.1 * R ^ p.2)
                  = (‖PowerSeries.coeff p.1 f‖ * R ^ p.1) *
                      (‖PowerSeries.coeff p.2 g‖ * R ^ p.2) := by ring
              _ ≤ M * N :=
                    mul_le_mul (hf p.1) (hg p.2)
                      (mul_nonneg (norm_nonneg _) (pow_nonneg hR _)) hM
    _ ≤ M * N := by
          rcases eq_or_lt_of_le hRn with h0 | hpos
          · rw [← h0, mul_zero]; exact mul_nonneg hM hN
          · rw [div_mul_cancel₀ _ hpos.ne']

/-- Ultrametric power decay bound: if `‖coeff n f‖ * R ^ n ≤ M` for all `n`, then
`‖coeff n (f ^ m)‖ * R ^ n ≤ M ^ m` for every `m, n : ℕ`. -/
theorem norm_coeff_mul_pow_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ * R ^ n ≤ M) (m : ℕ) :
    ∀ n, ‖PowerSeries.coeff n (f ^ m)‖ * R ^ n ≤ M ^ m := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    intro n
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_pow_mul_le hR (pow_nonneg hM m) hM ih hf n

/-- Ultrametric finite-product unit decay bound: if every factor `f i` (`i ∈ s`) satisfies
`‖coeff n (f i)‖ * R ^ n ≤ 1`, then so does `∏ i ∈ s, f i`. -/
theorem norm_coeff_mul_pow_prod_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ι : Type*} (s : Finset ι) (f : ι → K⟦X⟧) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ i ∈ s, ∀ n, ‖PowerSeries.coeff n (f i)‖ * R ^ n ≤ 1) :
    ∀ n, ‖PowerSeries.coeff n (∏ i ∈ s, f i)‖ * R ^ n ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    have hmul := norm_coeff_mul_pow_mul_le hR zero_le_one zero_le_one
      (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) n
    rwa [mul_one] at hmul

/-- Any power series `f ∈ K⟦X⟧` satisfying a uniform decay bound `‖coeff n f‖ * R ^ n ≤ M` with
radius `R > 1` is restricted on the closed unit disk (`f.IsRestricted 1`). -/
theorem isRestricted_one_of_decay {K : Type*} [NormedField K] {f : K⟦X⟧} {R M : ℝ}
    (hR : 1 < R) (hf : ∀ n, ‖PowerSeries.coeff n f‖ * R ^ n ≤ M) :
    f.IsRestricted 1 := by
  rw [PowerSeries.isRestricted_iff']
  have hR_pos : 0 < R := by linarith
  have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have htend : Filter.Tendsto (fun n : ℕ ↦ M * (R⁻¹) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hR_pos.le) hinv_lt).const_mul M
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) htend
  rw [one_pow, mul_one, inv_pow]
  exact (le_mul_inv_iff₀ (pow_pos hR_pos n)).mpr (hf n)

/-- Substitution of `X ^ k` (`k ≥ 1`) preserves restrictedness on the closed unit disk. -/
theorem isRestricted_subst_X_pow {K : Type*} [NormedField K] {f : K⟦X⟧}
    (hf : f.IsRestricted 1) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.IsRestricted 1 (f.subst (PowerSeries.X ^ k : K⟦X⟧)) := by
  rw [PowerSeries.isRestricted_iff'] at hf ⊢
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨k * N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_pow, mul_one,
    PowerSeries.coeff_subst_X_pow (by omega : k ≠ 0)]
  split_ifs with hdvd
  · have hdiv : N ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn)
    have h := hN (n / k) hdiv
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), one_pow, mul_one] using h
  · simpa using hε

/-- Evaluation of `f(X ^ k)` (`k ≥ 1`) at `x ∈ ℂ_[p]` with `‖x‖ ≤ 1` agrees with `f.evalAt (x ^ k)`
for any restricted power series `f ∈ ℂ_[p]⟦X⟧`. -/
theorem evalAt_subst_X_pow {p : ℕ} [Fact p.Prime] {f : ℂ_[p]⟦X⟧}
    (hf : f.IsRestricted 1) {k : ℕ} (hk : 1 ≤ k) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    PowerSeries.evalAt (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) x = f.evalAt (x ^ k) := by
  have hsub : PowerSeries.IsRestricted 1 (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) :=
    isRestricted_subst_X_pow hf hk
  have hxk : ‖x ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg x) hx
  have h1 : HasSum (fun n ↦ PowerSeries.coeff n (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) • x ^ n)
      (PowerSeries.evalAt (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) x) :=
    PowerSeries.IsRestricted.hasSum_evalAt hsub hx
  have h2 : HasSum (fun m ↦ PowerSeries.coeff m f • (x ^ k) ^ m) (f.evalAt (x ^ k)) :=
    hf.hasSum_evalAt hxk
  have h2' : HasSum (fun n ↦ PowerSeries.coeff n (f.subst (PowerSeries.X ^ k : ℂ_[p]⟦X⟧)) • x ^ n)
      (f.evalAt (x ^ k)) := by
    have hinj : Function.Injective (fun m : ℕ ↦ k * m) := mul_right_injective₀ (by omega)
    rw [← hinj.hasSum_iff]
    · convert h2 using 1
      ext m
      dsimp only [Function.comp_apply]
      rw [PowerSeries.coeff_subst_X_pow (by omega : k ≠ 0)]
      have hdvd : k ∣ k * m := dvd_mul_right k m
      simp only [hdvd, ↓reduceIte, Nat.mul_div_right m (by omega : 0 < k), pow_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
    · intro n hn
      rw [PowerSeries.coeff_subst_X_pow (by omega : k ≠ 0)]
      have hndvd : ¬ k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
      simp only [hndvd, ↓reduceIte, zero_smul]
  exact h1.unique h2'

/-- Finite products of restricted power series in `ℂ_[p]⟦X⟧` are restricted on the closed unit disk,
and unit-disk evaluation `evalAt` is multiplicative over finite products. -/
theorem evalAt_prod_of_isRestricted {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℂ_[p]⟦X⟧) (hf : ∀ i ∈ s, (f i).IsRestricted 1) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    (∏ i ∈ s, f i).IsRestricted 1 ∧
      (∏ i ∈ s, f i).evalAt x = ∏ i ∈ s, (f i).evalAt x := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by rw [Finset.prod_empty]; exact PowerSeries.isRestricted_one 1, ?_⟩
    simp [PowerSeries.evalAt_one]
  | insert a s ha ih =>
    obtain ⟨hs_res, hs_ev⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_res : (f a).IsRestricted 1 := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · rw [Finset.prod_insert ha]
      exact MvPowerSeries.IsRestricted.mul ha_res hs_res
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, ha_res.evalAt_mul hs_res hx, hs_ev]

/-- Natural powers of a restricted power series `f ∈ ℂ_[p]⟦X⟧` are restricted on the closed unit
disk and satisfy `(f ^ m).evalAt x = (f.evalAt x) ^ m` for `‖x‖ ≤ 1`. -/
theorem evalAt_pow_of_isRestricted {p : ℕ} [Fact p.Prime] {f : ℂ_[p]⟦X⟧}
    (hf : f.IsRestricted 1) (m : ℕ) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    (f ^ m).IsRestricted 1 ∧ (f ^ m).evalAt x = (f.evalAt x) ^ m := by
  have h := evalAt_prod_of_isRestricted (Finset.range m) (fun _ ↦ f) (fun _ _ ↦ hf) hx
  simpa using h

/-- Ultrametric norm bound for convergent infinite sums: if `HasSum f s` in an ultrametric normed
field and `‖f n‖ ≤ B` for every `n` (`0 ≤ B`), then `‖s‖ ≤ B`. -/
theorem norm_le_of_hasSum_norm_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : ℕ → K} {s : K} {B : ℝ} (hB : 0 ≤ B) (hs : HasSum f s)
    (hf : ∀ n, ‖f n‖ ≤ B) :
    ‖s‖ ≤ B := by
  have hclosed : IsClosed {x : K | ‖x‖ ≤ B} := isClosed_le continuous_norm continuous_const
  refine hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun F ↦ ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun n _ ↦ hf n

/-- The Artin–Hasse logarithm series `L_p(X) = ∑_{k ≥ 0} X ^ (p ^ k) / p ^ k ∈ ℚ⟦X⟧`. -/
@[expose]
noncomputable def artinHasseLog (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n ↦ @ite _ (∃ k : ℕ, n = p ^ k) (Classical.propDecidable _) (n : ℚ)⁻¹ 0

/-- Definitional unfolding of `artinHasseLog p` as its coefficient-wise `PowerSeries.mk` formula. -/
theorem artinHasseLog_def (p : ℕ) :
    artinHasseLog p =
      PowerSeries.mk fun n ↦ @ite _ (∃ k : ℕ, n = p ^ k) (Classical.propDecidable _) (n : ℚ)⁻¹ 0 :=
  rfl

/-- The Artin–Hasse exponential `E_p(X) = exp(L_p(X)) ∈ ℚ⟦X⟧`
(factored onto `_root_.Dwork.artinHasseSeries` for `1 < p`). -/
noncomputable def artinHasse (p : ℕ) : ℚ⟦X⟧ :=
  if 1 < p then _root_.Dwork.artinHasseSeries p
  else (PowerSeries.exp ℚ).subst (artinHasseLog p)

/-- Definitional unfolding `artinHasse p = (PowerSeries.exp ℚ).subst (artinHasseLog p)`. -/
theorem artinHasse_def (p : ℕ) :
    artinHasse p = (PowerSeries.exp ℚ).subst (artinHasseLog p) := by
  by_cases hp : 1 < p
  · rw [artinHasse, ite_eq_left hp, _root_.Dwork.artinHasseSeries_eq_exp_subst hp,
      _root_.Dwork.artinHasseLog_eq_mk_exists hp, artinHasseLog_def]
  · simp [artinHasse, hp]

/-- The Artin–Hasse logarithm `artinHasseLog p` has constant term `0` for any prime `p`. -/
@[simp]
theorem constantCoeff_artinHasseLog (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.constantCoeff (artinHasseLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, artinHasseLog, PowerSeries.coeff_mk]
  have h0 : ¬ ∃ k : ℕ, (0 : ℕ) = p ^ k := fun ⟨k, hk⟩ ↦ pow_ne_zero k hp.out.ne_zero hk.symm
  simp [h0]

/-- The Artin–Hasse exponential `artinHasse p` has constant term `1` for any prime `p`. -/
@[simp]
theorem constantCoeff_artinHasse (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.constantCoeff (artinHasse p) = 1 := by
  rw [artinHasse, ite_eq_left hp.out.one_lt, _root_.Dwork.constantCoeff_artinHasseSeries]

/-- The linear coefficient `[X^1] E_p(X)` of the Artin–Hasse exponential equals `1`. -/
theorem coeff_one_artinHasse (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries.coeff 1 (artinHasse p) = 1 := by
  rw [artinHasse, ite_eq_left hp.out.one_lt, _root_.Dwork.coeff_artinHasseSeries,
    _root_.Dwork.artinHasseCoeff_succ hp.out.one_lt 0, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hp.out.one_lt.not_ge]

/-- **Dieudonné–Dwork $p$-Adic Integrality of the Artin–Hasse Exponential**: every rational
coefficient `[X^n] E_p(X)` of `artinHasse p` has `p`-adic norm at most `1`. -/
theorem norm_coeff_artinHasse_le_one {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ‖((PowerSeries.coeff n (artinHasse p) : ℚ) : ℚ_[p])‖ ≤ 1 := by
  rw [artinHasse, ite_eq_left hp.out.one_lt, _root_.Dwork.coeff_artinHasseSeries,
    ← _root_.Dwork.norm_ratCast_padicComplex (p := p)]
  exact _root_.Dwork.norm_artinHasseCoeff_le_one n

end AlgebraicGeometry.Dwork
