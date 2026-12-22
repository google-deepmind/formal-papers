module

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import Mathlib.RingTheory.PowerSeries.Substitution

import PaperLib.Combinatorics.Analytic.Multivariate.RankPeriodicity
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Periodicity Factorizations and Full-Rank Multivariate Daffodil Uniqueness

Algebraic characterizations of univariate and multivariate $q$-periodicity via shifted residue
coefficients, formal substitution $z^r C(z^q)$, bivariate weighted scaling
$B(z_1 y^{p_1}, \dots, z_d y^{p_d}) = y^r E(z, y^q)$, and univariate polynomial specialization,
together with the full-rank multivariate Daffodil uniqueness theorem, aperiodicity equivalence,
two-torus transfer of uniqueness, and sharpness counterexamples.

## Main declarations

- `PowerSeries.isQPeriodic_zero_iff`, `PowerSeries.isQPeriodic_iff_exists_coeff`,
  `PowerSeries.isQPeriodic_iff_exists_pow_mul`: univariate $q$-periodicity characterizations via
  shifted residue coefficients and formal substitution $z^r C(z^q)$.
- `MvPowerSeries.weightedScale`, `MvPowerSeries.scaleAuxPow`,
  `MvPowerSeries.isQPeriodic_iff_bivariate`,
  `MvPowerSeries.isQPeriodic_coe_mvPolynomial_iff`: multivariate $q$-periodicity characterizations
  via bivariate weighted scaling $B(z_1 y^{p_1}, \dots, z_d y^{p_d}) = y^r E(z, y^q)$ and
  univariate polynomial specialization.
- `MvPowerSeries.eq_of_norm_evalComplex_eq_of_hasFullRank_of_isAperiodic`,
  `MvPowerSeries.unique_max_on_closedPolydisc_iff_isAperiodic`,
  `MvPowerSeries.unique_max_on_polydiscTorus_iff`: full-rank multivariate Daffodil uniqueness,
  aperiodicity equivalence, and two-torus transfer of uniqueness.
- `MvPowerSeries.periodicCounterexample_not_unique_max`,
  `MvPowerSeries.rankDeficientCounterexample_not_posDef_and_not_unique_max`: sharpness
  counterexamples for aperiodicity and full support rank.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

/-!
### Section 1: Univariate and Multivariate Periodicity Factorizations
-/

/-- For $q = 0$, a univariate formal power series $B$ is $0$-periodic if and only if $B$ is a
single monomial $c X^r$. -/
theorem isQPeriodic_zero_iff {R : Type*} [Semiring R] {B : PowerSeries R} :
    B.IsQPeriodic 0 ↔ ∃ (r : ℕ) (c : R), B = PowerSeries.monomial r c := by
  rw [isQPeriodic_def]; constructor
  · rintro ⟨r, hr⟩; refine ⟨r, PowerSeries.coeff r B, ?_⟩; ext n; rw [PowerSeries.coeff_monomial]
    split_ifs with hnr
    · subst hnr; rfl
    · by_contra hne; obtain ⟨k, hk⟩ := hr n hne; omega
  · rintro ⟨r, c, rfl⟩; refine ⟨r, fun n hn ↦ ⟨0, ?_⟩⟩
    rw [PowerSeries.coeff_monomial] at hn; split_ifs at hn <;> simp_all

/-- Coefficientwise characterization of univariate $q$-periodicity over any semiring $R$ and any
modulus $q \in \mathbb{N}$. -/
theorem isQPeriodic_iff_exists_coeff {R : Type*} [Semiring R] {B : PowerSeries R} (q : ℕ) :
    B.IsQPeriodic q ↔
      ∃ (r : ℕ) (C : PowerSeries R), ∀ n : ℕ,
        PowerSeries.coeff n B =
          if r ≤ n ∧ q ∣ (n - r) then PowerSeries.coeff ((n - r) / q) C else 0 := by
  rw [isQPeriodic_def]; constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, PowerSeries.mk (fun k ↦ PowerSeries.coeff (r + q * k) B), fun n ↦ ?_⟩
    split_ifs with h
    · rcases h with ⟨hle, k, hk⟩; rw [PowerSeries.coeff_mk]
      rcases eq_or_ne q 0 with rfl | hq
      · have : n = r := by omega
        subst this; simp
      · rw [show (n - r) / q = k by rw [hk, Nat.mul_div_right k (Nat.pos_of_ne_zero hq)],
          show r + q * k = n by omega]
    · by_contra hne; obtain ⟨k, hk⟩ := hr n hne; exact h ⟨by omega, k, by omega⟩
  · rintro ⟨r, C, hC⟩; refine ⟨r, fun n hn ↦ ?_⟩; rw [hC n] at hn
    split_ifs at hn with h
    · rcases h with ⟨_, k, _⟩; exact ⟨k, by omega⟩
    · exact (hn rfl).elim

/-- Formal substitution characterization of univariate $q$-periodicity: for $q \ge 1$ over a
commutative ring $R$, $B(z)$ is $q$-periodic if and only if $B(z) = z^r C(z^q)$ for some
$r \in \mathbb{N}$ and $C(z) \in R\llbracket z \rrbracket$. -/
theorem isQPeriodic_iff_exists_pow_mul {R : Type*} [CommRing R] {B : PowerSeries R}
    {q : ℕ} (hq : 1 ≤ q) :
    B.IsQPeriodic q ↔
      ∃ (r : ℕ) (C : PowerSeries R), B = PowerSeries.X ^ r * C.subst (PowerSeries.X ^ q) := by
  have hq0 : q ≠ 0 := by omega
  rw [isQPeriodic_iff_exists_coeff]
  refine exists_congr fun r ↦ exists_congr fun C ↦ ?_
  rw [PowerSeries.ext_iff]; refine forall_congr' fun n ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hle : r ≤ n <;> simp [hle, PowerSeries.coeff_subst_X_pow hq0]

end PowerSeries

namespace MvPowerSeries

/-- Bivariate weighted variable scaling $(z, y) \mapsto B(z_1 y^{p_1}, \dots, z_d y^{p_d})$ of a
$d$-variate formal power series $B$ along weight vector $p \in \mathbb{N}^d$, represented as a
formal power series in variables $\mathrm{Fin}\, d \oplus \mathrm{Unit}$. -/
noncomputable def weightedScale {d : ℕ} {R : Type*} [Semiring R]
    (p : Fin d → ℕ) (B : MvPowerSeries (Fin d) R) : MvPowerSeries (Fin d ⊕ Unit) R :=
  fun m ↦ if m (Sum.inr ()) = ∑ j : Fin d, p j * m (Sum.inl j) then
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ m (Sum.inl j)) B else 0

/-- Unfolding definition of `MvPowerSeries.weightedScale`. -/
theorem weightedScale_def {d : ℕ} {R : Type*} [Semiring R]
    (p : Fin d → ℕ) (B : MvPowerSeries (Fin d) R) :
    B.weightedScale p = fun m ↦
      if m (Sum.inr ()) = ∑ j : Fin d, p j * m (Sum.inl j) then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ m (Sum.inl j)) B else 0 := by rfl

@[simp, grind =]
theorem coeff_weightedScale {d : ℕ} {R : Type*} [Semiring R]
    (p : Fin d → ℕ) (B : MvPowerSeries (Fin d) R) (m : (Fin d ⊕ Unit) →₀ ℕ) :
    MvPowerSeries.coeff m (B.weightedScale p) =
      if m (Sum.inr ()) = ∑ j : Fin d, p j * m (Sum.inl j) then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ m (Sum.inl j)) B else 0 := by rfl

/-- Auxiliary-variable power substitution $(z, Y) \mapsto E(z, y^q)$ on
$\mathrm{MvPowerSeries}\, (\mathrm{Fin}\, d \oplus \mathrm{Unit})\, R$.
For $q = 0$, the divisibility condition $0 \mid m_y$ selects $m_y = 0$ (with $0 / 0 = 0$), so
`E.scaleAuxPow 0` represents $E(z, 0)$. -/
noncomputable def scaleAuxPow {d : ℕ} {R : Type*} [Semiring R]
    (q : ℕ) (E : MvPowerSeries (Fin d ⊕ Unit) R) : MvPowerSeries (Fin d ⊕ Unit) R :=
  fun m ↦ if q ∣ m (Sum.inr ()) then
    MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun j ↦ m (Sum.inl j)) (fun _ ↦ m (Sum.inr ()) / q))) E else 0

/-- Unfolding definition of `MvPowerSeries.scaleAuxPow`. -/
theorem scaleAuxPow_def {d : ℕ} {R : Type*} [Semiring R]
    (q : ℕ) (E : MvPowerSeries (Fin d ⊕ Unit) R) :
    E.scaleAuxPow q = fun m ↦ if q ∣ m (Sum.inr ()) then
      MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm
          (Sum.elim (fun j ↦ m (Sum.inl j)) (fun _ ↦ m (Sum.inr ()) / q))) E else 0 := by rfl

@[simp, grind =]
theorem coeff_scaleAuxPow {d : ℕ} {R : Type*} [Semiring R]
    (q : ℕ) (E : MvPowerSeries (Fin d ⊕ Unit) R) (m : (Fin d ⊕ Unit) →₀ ℕ) :
    MvPowerSeries.coeff m (E.scaleAuxPow q) = if q ∣ m (Sum.inr ()) then
      MvPowerSeries.coeff
        (Finsupp.equivFunOnFinite.symm
          (Sum.elim (fun j ↦ m (Sum.inl j)) (fun _ ↦ m (Sum.inr ()) / q))) E else 0 := by rfl

private lemma coeff_X_inr_pow_mul {d : ℕ} {R : Type*} [CommSemiring R]
    (r : ℕ) (F : MvPowerSeries (Fin d ⊕ Unit) R) (m : (Fin d ⊕ Unit) →₀ ℕ) :
    MvPowerSeries.coeff m
        ((MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Fin d ⊕ Unit) R) ^ r * F) =
      if r ≤ m (Sum.inr ()) then
        MvPowerSeries.coeff (m - Finsupp.single (Sum.inr ()) r) F else 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]; split_ifs with hle
  · set m' := m - Finsupp.single (Sum.inr ()) r
    rw [Finset.sum_eq_single (Finsupp.single (Sum.inr ()) r, m')]
    · simp [MvPowerSeries.coeff_X_pow]
    · intro b hb hne; rw [MvPowerSeries.coeff_X_pow]; split_ifs with hb1
      · exfalso; apply hne
        have hsum : b.1 + b.2 = m := Finset.mem_antidiagonal.mp hb
        refine Prod.ext hb1 ?_; dsimp only [m']; rw [← hsum, hb1, add_tsub_cancel_left]
      · exact zero_mul _
    · intro hmem; refine (hmem (Finset.mem_antidiagonal.mpr ?_)).elim
      ext (j | ⟨⟩) <;> simp [m', Nat.add_sub_of_le hle]
  · refine Finset.sum_eq_zero fun b hb ↦ ?_; rw [MvPowerSeries.coeff_X_pow]; split_ifs with hb1
    · exfalso; have hsum := congr_arg (fun f : (Fin d ⊕ Unit) →₀ ℕ ↦ f (Sum.inr ()))
        (Finset.mem_antidiagonal.mp hb)
      simp only [add_apply, hb1, Finsupp.single_eq_same] at hsum; omega
    · exact zero_mul _

/-- Bivariate factorization characterization of multivariate $q$-periodicity: a $d$-variate formal
power series $B$ over a commutative semiring $R$ is $q$-periodic if and only if there exist a
weight vector $p \in \mathbb{N}^d$ not divisible by $q$, a shift $r \in \mathbb{N}$, and a formal
series $E(z, Y)$ such that $B(z_1 y^{p_1}, \dots, z_d y^{p_d}) = y^r E(z, y^q)$. -/
theorem isQPeriodic_iff_bivariate {d : ℕ} {R : Type*} [CommSemiring R]
    {B : MvPowerSeries (Fin d) R} (q : ℕ) :
    B.IsQPeriodic q ↔
      ∃ (p : Fin d → ℕ) (r : ℕ) (E : MvPowerSeries (Fin d ⊕ Unit) R),
        (∃ j : Fin d, ¬ (q ∣ p j)) ∧
          B.weightedScale p =
            (MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Fin d ⊕ Unit) R) ^ r *
              E.scaleAuxPow q := by
  rw [isQPeriodic_def]; constructor
  · rintro ⟨p, r, hp, hsupp⟩
    let E : MvPowerSeries (Fin d ⊕ Unit) R := fun m ↦
      if m (Sum.inr ()) * q + r = ∑ j : Fin d, p j * m (Sum.inl j) then
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ m (Sum.inl j)) B else 0
    refine ⟨p, r, E, hp, ?_⟩; ext m; rw [coeff_weightedScale, coeff_X_inr_pow_mul]
    set n : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ m (Sum.inl j)
    have hzero : ∀ j : Fin d,
        (Finsupp.single (Sum.inr ()) r : (Fin d ⊕ Unit) →₀ ℕ) (Sum.inl j) = 0 :=
      fun j ↦ Finsupp.single_eq_of_ne (by simp)
    split_ifs with hms hle
    · rw [coeff_scaleAuxPow]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      split_ifs with hdvd
      · have hcond : (m (Sum.inr ()) - r) / q * q + r =
            ∑ j : Fin d, p j * (m (Sum.inl j) -
              (Finsupp.single (Sum.inr ()) r : (Fin d ⊕ Unit) →₀ ℕ) (Sum.inl j)) := by
          simp_rw [hzero, tsub_zero, Nat.div_mul_cancel hdvd]; omega
        change _ = if _ = _ then _ else 0
        split_ifs with hc
        · congr 1; ext j; simp [n]
        · exact (hc (by simpa using hcond)).elim
      · by_contra hne; obtain ⟨k, hk⟩ := hsupp n (mem_coeffSupport_iff.mpr hne)
        simp only [n, Finsupp.equivFunOnFinite_symm_apply_apply] at hk
        exact hdvd ⟨k, by omega⟩
    · by_contra hne; obtain ⟨k, hk⟩ := hsupp n (mem_coeffSupport_iff.mpr hne)
      simp only [n, Finsupp.equivFunOnFinite_symm_apply_apply] at hk; omega
    · rw [coeff_scaleAuxPow]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      split_ifs with hdvd
      · have hcond : (m (Sum.inr ()) - r) / q * q + r ≠
            ∑ j : Fin d, p j * (m (Sum.inl j) -
              (Finsupp.single (Sum.inr ()) r : (Fin d ⊕ Unit) →₀ ℕ) (Sum.inl j)) := by
          simp_rw [hzero, tsub_zero, Nat.div_mul_cancel hdvd]; omega
        change 0 = if _ = _ then _ else 0
        split_ifs with hc
        · exact (hcond (by simpa using hc)).elim
        · rfl
      · rfl
    · rfl
  · rintro ⟨p, r, E, hp, hEq⟩; refine ⟨p, r, hp, fun n hn ↦ ?_⟩
    let s : ℕ := ∑ j : Fin d, p j * n j
    let m : (Fin d ⊕ Unit) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm (Sum.elim (fun j ↦ n j) (fun _ ↦ s))
    have hcoeff_m : MvPowerSeries.coeff m (B.weightedScale p) ≠ 0 := by
      rw [coeff_weightedScale]
      split_ifs with hs
      · convert mem_coeffSupport_iff.mp hn using 2; ext j; simp [m]
      · exfalso; apply hs; simp [m, s]
    rw [hEq, coeff_X_inr_pow_mul] at hcoeff_m
    simp only [m, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr] at hcoeff_m
    split_ifs at hcoeff_m with hle
    · rw [coeff_scaleAuxPow] at hcoeff_m
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr] at hcoeff_m
      split_ifs at hcoeff_m with hdvd
      · rcases hdvd with ⟨k, hk⟩; exact ⟨k, by omega⟩
      · exact (hcoeff_m rfl).elim
    · exact (hcoeff_m rfl).elim

/-- Univariate specialization characterization of $q$-periodicity for a multivariate polynomial
$P \in \mathbb{R}[z_1, \dots, z_d]$ with non-negative coefficients: $P$ is $q$-periodic as a
multivariate series if and only if $P(X^{p_1}, \dots, X^{p_d})$ is $q$-periodic as a univariate
series for some weight vector $p \in \mathbb{N}^d$ not divisible by $q$. -/
theorem isQPeriodic_coe_mvPolynomial_iff {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    [(P : MvPowerSeries (Fin d) ℝ).HasNonnegCoeffs] (q : ℕ) :
    (P : MvPowerSeries (Fin d) ℝ).IsQPeriodic q ↔
      ∃ p : Fin d → ℕ, (∃ j : Fin d, ¬ (q ∣ p j)) ∧
        ((MvPolynomial.aeval (fun j ↦ (Polynomial.X : Polynomial ℝ) ^ (p j)) P : Polynomial ℝ) :
          PowerSeries ℝ).IsQPeriodic q := by
  have hP_nn : ∀ n : Fin d →₀ ℕ, 0 ≤ P.coeff n := fun n ↦ by
    simpa [MvPolynomial.coeff_coe] using
      coeff_nonneg_of_hasNonnegCoeffs (P : MvPowerSeries (Fin d) ℝ) n
  have haeval_coeff : ∀ (p : Fin d → ℕ) (s : ℕ),
      (MvPolynomial.aeval (fun j ↦ (Polynomial.X : Polynomial ℝ) ^ (p j)) P).coeff s =
        ∑ n ∈ P.support with (∑ j : Fin d, p j * n j) = s, P.coeff n := by
    intro p s; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hterm : ∀ n : Fin d →₀ ℕ,
        algebraMap ℝ (Polynomial ℝ) (P.coeff n) *
            ∏ j : Fin d, ((Polynomial.X : Polynomial ℝ) ^ p j) ^ n j =
          Polynomial.C (P.coeff n) * Polynomial.X ^ (∑ j : Fin d, p j * n j) := fun n ↦ by
      congr 1; simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
    simp_rw [hterm]
    change (Polynomial.lcoeff ℝ s)
      (∑ n ∈ P.support, Polynomial.C (P.coeff n) * Polynomial.X ^ (∑ j : Fin d, p j * n j)) = _
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [eq_comm]
  have hsupp_iff : ∀ (p : Fin d → ℕ) (s : ℕ),
      PowerSeries.coeff s
          ((MvPolynomial.aeval (fun j ↦ (Polynomial.X : Polynomial ℝ) ^ (p j)) P : Polynomial ℝ) :
            PowerSeries ℝ) ≠ 0 ↔
        ∃ n ∈ P.support, (∑ j : Fin d, p j * n j) = s := by
    intro p s; rw [Polynomial.coeff_coe, haeval_coeff]; constructor
    · intro hne; obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finset.mem_filter] at hn; exact ⟨n, hn.1, hn.2⟩
    · rintro ⟨n, hn, rfl⟩
      have hpos : 0 < P.coeff n :=
        lt_of_le_of_ne (hP_nn n) (Ne.symm (MvPolynomial.mem_support_iff.mp hn))
      have hle : P.coeff n ≤
          ∑ m ∈ P.support with (∑ j : Fin d, p j * m j) = (∑ j : Fin d, p j * n j), P.coeff m :=
        Finset.single_le_sum (fun m _ ↦ hP_nn m) (Finset.mem_filter.mpr ⟨hn, rfl⟩)
      exact (lt_of_lt_of_le hpos hle).ne'
  rw [isQPeriodic_def, coeffSupport_coe_mvPolynomial]
  refine exists_congr fun p ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hp, hper⟩; refine ⟨hp, (PowerSeries.isQPeriodic_def _ _).mpr ⟨r, fun s hs ↦ ?_⟩⟩
    obtain ⟨n, hn, rfl⟩ := (hsupp_iff p s).mp hs; exact hper n hn
  · rintro ⟨hp, hper⟩; rw [PowerSeries.isQPeriodic_def] at hper; rcases hper with ⟨r, hr⟩
    exact ⟨r, hp, fun n hn ↦ hr _ ((hsupp_iff p _).mpr ⟨n, hn, rfl⟩)⟩

/-!
### Section 2: Full-Rank Multivariate Daffodil Uniqueness, Two-Torus Transfer, and Counterexamples
-/

private lemma phase_eq_of_norm_evalComplex_eq {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {ζ : Fin d → ℝ} (hζ : ∀ j, 0 < ζ j) (hconv : B.OnClosedPolydisc ζ)
    {z : Fin d → ℂ} (hz : z ∈ Complex.polydiscTorus ζ) (heq : ‖B.evalComplex z‖ = B.evalReal ζ)
    {n m : Fin d →₀ ℕ} (hn : n ∈ B.coeffSupport) (hm : m ∈ B.coeffSupport) :
    (∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (n j)) = ∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (m j) := by
  by_cases hnm : n = m
  · subst hnm; rfl
  · let f : (Fin d →₀ ℕ) → ℂ :=
      fun k ↦ ((MvPowerSeries.coeff k B : ℝ) : ℂ) * ∏ j : Fin d, z j ^ (k j)
    let g : (Fin d →₀ ℕ) → ℝ := fun k ↦ MvPowerSeries.coeff k B * ∏ j : Fin d, ζ j ^ (k j)
    have hfg : ∀ k, ‖f k‖ = g k := fun k ↦ by
      rw [norm_coeff_mul_prod_pow]; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.mem_polydiscTorus_iff.mp hz j]
    have hg_sum : Summable g := summable_evalReal_of_nonneg (fun j ↦ (hζ j).le) hconv
    have hf_sum : Summable f := (hg_sum.congr fun k ↦ (hfg k).symm).of_norm
    let s : Finset (Fin d →₀ ℕ) := {n, m}
    have hf_split : (∑ k ∈ s, f k) + (∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, f x) = B.evalComplex z :=
      evalComplex_def B z ▸ hf_sum.sum_add_tsum_compl
    have hg_split : (∑ k ∈ s, g k) + (∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, g x) = B.evalReal ζ :=
      evalReal_def B ζ ▸ hg_sum.sum_add_tsum_compl
    have hcompl : ‖∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, f x‖ ≤
        ∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, g x := by
      have h1 : Summable (fun x : ↑(s : Set (Fin d →₀ ℕ))ᶜ ↦ ‖f x‖) :=
        s.summable_compl_iff.mpr (hg_sum.congr fun k ↦ (hfg k).symm)
      have h2 : Summable (fun x : ↑(s : Set (Fin d →₀ ℕ))ᶜ ↦ g x) :=
        s.summable_compl_iff.mpr hg_sum
      exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum (fun x ↦ (hfg x.val).le) h2)
    have h_tri : ‖B.evalComplex z‖ ≤ ‖f n + f m‖ + ‖∑' x : ↑(s : Set (Fin d →₀ ℕ))ᶜ, f x‖ := by
      rw [← hf_split, Finset.sum_pair hnm]; exact norm_add_le _ _
    have h_s_le : ‖f n + f m‖ ≤ g n + g m := by
      calc ‖f n + f m‖ ≤ ‖f n‖ + ‖f m‖ := norm_add_le _ _
        _ = g n + g m := by rw [hfg n, hfg m]
    have hg_pair : ∑ k ∈ s, g k = g n + g m := Finset.sum_pair hnm
    have h_eq : ‖f n + f m‖ = ‖f n‖ + ‖f m‖ := by rw [hfg n, hfg m]; linarith
    have hn_pos : 0 < g n := mul_pos
      (lt_of_le_of_ne (coeff_nonneg_of_hasNonnegCoeffs B n) (Ne.symm (mem_coeffSupport_iff.mp hn)))
      (Finset.prod_pos fun j _ ↦ pow_pos (hζ j) _)
    have hm_pos : 0 < g m := mul_pos
      (lt_of_le_of_ne (coeff_nonneg_of_hasNonnegCoeffs B m) (Ne.symm (mem_coeffSupport_iff.mp hm)))
      (Finset.prod_pos fun j _ ↦ pow_pos (hζ j) _)
    have hfn_ne : f n ≠ 0 := by rw [← norm_pos_iff, hfg n]; exact hn_pos
    have hfm_ne : f m ≠ 0 := by rw [← norm_pos_iff, hfg m]; exact hm_pos
    have harg : (f n).arg = (f m).arg := by
      rcases Complex.norm_add_eq_iff.mp h_eq with h | h | h
      · exact (hfn_ne h).elim
      · exact (hfm_ne h).elim
      · exact h
    have hray : ((‖f m‖ / ‖f n‖ : ℝ) : ℂ) * f n = f m := by
      rw [Complex.ofReal_div]; exact (Complex.arg_eq_arg_iff hfn_ne hfm_ne).mp harg
    have hunit : ∀ k : Fin d →₀ ℕ,
        f k = (g k : ℂ) * ∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (k j) := fun k ↦ by
      have hprod : ∏ j : Fin d, z j ^ (k j) =
          (∏ j : Fin d, (ζ j : ℂ) ^ (k j)) * ∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (k j) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hζj : (ζ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hζ j).ne'
        rw [← mul_pow, mul_div_cancel₀ _ hζj]
      simp only [f, g, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow, hprod]
      ring
    rw [hfg n, hfg m, hunit n, hunit m] at hray
    have hm_c : (g m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    apply mul_left_cancel₀ hm_c
    calc (g m : ℂ) * ∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (n j)
        = ((g m / g n : ℝ) : ℂ) * ((g n : ℂ) * ∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (n j)) := by
          push_cast; field_simp [hn_pos.ne']
      _ = (g m : ℂ) * ∏ j : Fin d, (z j / (ζ j : ℂ)) ^ (m j) := hray

private lemma mem_polydiscTorus_of_norm_evalComplex_eq_of_hasFullRank {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank)
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 < ζ j) (hconv : B.OnClosedPolydisc ζ)
    {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc ζ) (heq : ‖B.evalComplex z‖ = B.evalReal ζ) :
    z ∈ Complex.polydiscTorus ζ := by
  rw [Complex.mem_closedPolydisc_iff] at hz
  refine Complex.mem_polydiscTorus_iff.mpr fun j₀ ↦ le_antisymm (hz j₀) ?_
  by_contra! hlt
  have hex : ∃ n₀ ∈ B.coeffSupport, 0 < n₀ j₀ := by
    by_contra hno; push Not at hno
    let e : Fin d → ℝ := Pi.single j₀ 1
    have h0 : ∀ v ∈ B.diffSupport, ∑ j : Fin d, (v j : ℝ) * e j = 0 := by
      rintro v hv; rw [mem_diffSupport_iff] at hv; rcases hv with ⟨n, hn, m, hm, rfl⟩
      have hn0 : n j₀ = 0 := Nat.eq_zero_of_le_zero (hno n hn)
      have hm0 : m j₀ = 0 := Nat.eq_zero_of_le_zero (hno m hm)
      rw [Finset.sum_eq_single j₀]
      · simp [e, hn0, hm0]
      · intro j _ hj; simp [e, Pi.single_eq_of_ne hj]
      · simp
    have hsing := eq_zero_of_hasFullRank_of_forall_diffSupport_sum_mul_eq_zero hrank h0
    have h1 := congr_fun hsing j₀; simp [e] at h1
  rcases hex with ⟨n₀, hn₀, hnj₀⟩
  let gz : (Fin d →₀ ℕ) → ℝ := fun n ↦ MvPowerSeries.coeff n B * ∏ j : Fin d, ‖z j‖ ^ (n j)
  let gζ : (Fin d →₀ ℕ) → ℝ := fun n ↦ MvPowerSeries.coeff n B * ∏ j : Fin d, ζ j ^ (n j)
  have hconv_z : B.OnClosedPolydisc (fun j ↦ ‖z j‖) := hconv.mono fun j ↦ by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (hζ j)]; exact hz j
  have hsum_z := summable_evalReal_of_nonneg (fun j ↦ norm_nonneg (z j)) hconv_z
  have hsum_ζ := summable_evalReal_of_nonneg (fun j ↦ (hζ j).le) hconv
  have hle_n : ∀ n, gz n ≤ gζ n := fun n ↦
    mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hz j) _)
      (coeff_nonneg_of_hasNonnegCoeffs B n)
  have hlt_n₀ : gz n₀ < gζ n₀ := by
    have hc_pos : 0 < MvPowerSeries.coeff n₀ B := lt_of_le_of_ne
      (coeff_nonneg_of_hasNonnegCoeffs B n₀) (Ne.symm (mem_coeffSupport_iff.mp hn₀))
    have hprod_lt : (∏ j : Fin d, ‖z j‖ ^ (n₀ j)) < ∏ j : Fin d, ζ j ^ (n₀ j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hpow_lt : ‖z j₀‖ ^ (n₀ j₀) < ζ j₀ ^ (n₀ j₀) :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hnj₀.ne'
      have hprod_le : ∏ j ∈ Finset.univ.erase j₀, ‖z j‖ ^ (n₀ j) ≤
          ∏ j ∈ Finset.univ.erase j₀, ζ j ^ (n₀ j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
          fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hz j) _
      have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, ζ j ^ (n₀ j) :=
        Finset.prod_pos fun j _ ↦ pow_pos (hζ j) _
      calc ‖z j₀‖ ^ (n₀ j₀) * ∏ j ∈ Finset.univ.erase j₀, ‖z j‖ ^ (n₀ j)
          ≤ ‖z j₀‖ ^ (n₀ j₀) * ∏ j ∈ Finset.univ.erase j₀, ζ j ^ (n₀ j) :=
            mul_le_mul_of_nonneg_left hprod_le (pow_nonneg (norm_nonneg _) _)
        _ < ζ j₀ ^ (n₀ j₀) * ∏ j ∈ Finset.univ.erase j₀, ζ j ^ (n₀ j) :=
            mul_lt_mul_of_pos_right hpow_lt hprod_pos
    exact mul_lt_mul_of_pos_left hprod_lt hc_pos
  have hlt_real : B.evalReal (fun j ↦ ‖z j‖) < B.evalReal ζ := by
    rw [evalReal_def, evalReal_def]; exact hsum_z.tsum_lt_tsum hle_n hlt_n₀ hsum_ζ
  have hle_tri := norm_evalComplex_le_evalReal_norm hconv_z
  linarith

/-- Full-rank multivariate Daffodil uniqueness: if $B$ has non-negative coefficients, full support
rank, is aperiodic, and converges absolutely on $\overline{D}(\zeta)$ ($\zeta > 0$), then for
every $z \in \overline{D}(\zeta)$, $\|B(z)\| = B(\zeta)$ if and only if $z = \zeta$. -/
theorem eq_of_norm_evalComplex_eq_of_hasFullRank_of_isAperiodic {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank)
    (haper : B.IsAperiodic) {ζ : Fin d → ℝ} (hζ : ∀ j, 0 < ζ j)
    (hconv : B.OnClosedPolydisc ζ) {z : Fin d → ℂ} (hz : z ∈ Complex.closedPolydisc ζ) :
    ‖B.evalComplex z‖ = B.evalReal ζ ↔ z = fun j ↦ (ζ j : ℂ) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases hd0 : d = 0
    · ext j; exact Fin.elim0 (hd0 ▸ j)
    · have hB : B ≠ 0 := fun h0 ↦ by
        rw [hasFullRank_iff, h0, supportRank_zero] at hrank; exact hd0 hrank.symm
      have htorus :=
        mem_polydiscTorus_of_norm_evalComplex_eq_of_hasFullRank hrank hζ hconv hz heq
      let w : Fin d → ℂ := fun j ↦ z j / (ζ j : ℂ)
      have hw_norm : ∀ j, ‖w j‖ = 1 := fun j ↦ by
        rw [norm_div, Complex.mem_polydiscTorus_iff.mp htorus j, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hζ j), div_self (hζ j).ne']
      let t : Fin d → ℝ := fun j ↦
        if 0 ≤ (w j).arg then (w j).arg / (2 * Real.pi)
        else ((w j).arg + 2 * Real.pi) / (2 * Real.pi)
      have ht_mem : ∀ j, 0 ≤ t j ∧ t j < 1 := fun j ↦ by
        have hmem := (w j).arg_mem_Ioc
        dsimp [t]; split_ifs with h0
        · exact ⟨div_nonneg h0 (by positivity), (div_lt_one (by positivity)).mpr
            (lt_of_le_of_lt hmem.2 (by linarith [Real.pi_pos]))⟩
        · have hneg : (w j).arg < 0 := lt_of_not_ge h0
          exact ⟨div_nonneg (by linarith [hmem.1]) (by positivity),
            (div_lt_one (by positivity)).mpr (by linarith)⟩
      have hw_exp : ∀ j, Complex.exp (2 * Real.pi * Complex.I * (t j : ℂ)) = w j := fun j ↦ by
        have hnorm1 := Complex.norm_mul_exp_arg_mul_I (w j)
        rw [hw_norm j, Complex.ofReal_one, one_mul] at hnorm1
        dsimp [t]; split_ifs with h0
        · rw [show (2 * Real.pi * Complex.I * ((w j).arg / (2 * Real.pi) : ℝ)) =
              ((w j).arg : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero], hnorm1]
        · rw [show (2 * Real.pi * Complex.I * (((w j).arg + 2 * Real.pi) / (2 * Real.pi) : ℝ)) =
              ((w j).arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
            push_cast; field_simp [Real.pi_ne_zero], Complex.exp_add,
            Complex.exp_two_pi_mul_I, mul_one, hnorm1]
      have hv_int : ∀ v ∈ B.diffSupport, ∃ k : ℤ, ∑ j : Fin d, (v j : ℝ) * t j = (k : ℝ) := by
        rintro v hv; rw [mem_diffSupport_iff] at hv; rcases hv with ⟨n, hn, m, hm, rfl⟩
        have hpeq := phase_eq_of_norm_evalComplex_eq hζ hconv htorus heq hn hm
        have hprod_eq : ∀ k : Fin d →₀ ℕ,
            (∏ j : Fin d, w j ^ (k j)) =
              Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, (k j : ℝ) * t j : ℝ) : ℂ)) :=
          fun k ↦ calc ∏ j : Fin d, w j ^ (k j)
            _ = ∏ j : Fin d, Complex.exp (2 * Real.pi * Complex.I * (t j : ℂ)) ^ (k j) :=
                Finset.prod_congr rfl fun j _ ↦ by rw [hw_exp j]
            _ = Complex.exp (∑ j : Fin d, (k j : ℂ) * (2 * Real.pi * Complex.I * (t j : ℂ))) := by
                simp_rw [← Complex.exp_natCast_mul, Complex.exp_sum]
            _ = _ := by
                congr 1; push_cast; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hprod_eq n, hprod_eq m, Complex.exp_eq_exp_iff_exists_int] at hpeq
        rcases hpeq with ⟨k, hk⟩; refine ⟨k, ?_⟩
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hc : ((∑ j : Fin d, (n j : ℝ) * t j : ℝ) : ℂ) =
            ((∑ j : Fin d, (m j : ℝ) * t j : ℝ) : ℂ) + (k : ℂ) :=
          mul_left_cancel₀ h2piI (by linear_combination hk)
        have hr : (∑ j : Fin d, (n j : ℝ) * t j) =
            (∑ j : Fin d, (m j : ℝ) * t j) + (k : ℝ) := by exact_mod_cast hc
        calc ∑ j : Fin d, (((n j : ℤ) - (m j : ℤ) : ℤ) : ℝ) * t j
            = (∑ j : Fin d, (n j : ℝ) * t j) - (∑ j : Fin d, (m j : ℝ) * t j) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
          _ = (k : ℝ) := by linarith
      obtain ⟨q, hq1, pℤ, hpℤ⟩ := exists_int_div_of_hasFullRank hrank hv_int
      have ht_zero : ∀ j : Fin d, t j = 0 := by
        by_contra hnz; push Not at hnz; rcases hnz with ⟨j₁, hj₁⟩
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
        have hp_nn : ∀ j, 0 ≤ pℤ j := fun j ↦ by
          have : (0 : ℝ) ≤ (pℤ j : ℝ) := by
            have := (ht_mem j).1; rw [hpℤ j, div_nonneg_iff] at this
            rcases this with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1; linarith]
          exact_mod_cast this
        have hp_lt : ∀ j, pℤ j < (q : ℤ) := fun j ↦ by
          have : (pℤ j : ℝ) < (q : ℝ) := by
            have := (ht_mem j).2; rw [hpℤ j, div_lt_one hq_pos] at this; exact this
          exact_mod_cast this
        have hpj₁_pos : 0 < pℤ j₁ := lt_of_le_of_ne (hp_nn j₁) fun h ↦
          hj₁ (by rw [hpℤ j₁, ← h]; simp)
        have hq2 : 2 ≤ q := by
          have : (1 : ℤ) < (q : ℤ) := lt_of_le_of_lt (by omega) (hp_lt j₁)
          exact_mod_cast this
        let p : Fin d → ℕ := fun j ↦ (pℤ j).toNat
        have hp_eq : ∀ j, (p j : ℤ) = pℤ j := fun j ↦ Int.toNat_of_nonneg (hp_nn j)
        have hndvd : ¬ q ∣ p j₁ := fun hdvd ↦ by
          have := hp_eq j₁; have := hp_lt j₁
          have hle := Nat.le_of_dvd (by omega) hdvd; omega
        obtain ⟨m₀, hm₀⟩ := coeffSupport_nonempty_iff.mpr hB
        let S : (Fin d →₀ ℕ) → ℕ := fun n ↦ ∑ j : Fin d, p j * n j
        let r : ℕ := S m₀ % q
        have hr_lt : r < q := Nat.mod_lt _ (by omega)
        have hper : B.IsQPeriodic q := by
          rw [isQPeriodic_def]; refine ⟨p, r, ⟨j₁, hndvd⟩, fun n hn ↦ ?_⟩
          obtain ⟨k, hk⟩ := hv_int _ (mem_diffSupport_iff.mpr ⟨n, hn, m₀, hm₀, rfl⟩)
          have hk_int : (∑ j : Fin d, (n j : ℤ) * (p j : ℤ)) -
              (∑ j : Fin d, (m₀ j : ℤ) * (p j : ℤ)) = (q : ℤ) * k := by
            have hk_r :
                (∑ j : Fin d, ((n j : ℝ) - (m₀ j : ℝ)) * ((p j : ℝ) / (q : ℝ))) = (k : ℝ) := by
              rw [← hk]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hpℤ j, ← hp_eq j, Int.cast_natCast]; push_cast; ring
            have hk_mul :
                (∑ j : Fin d, ((n j : ℝ) - (m₀ j : ℝ)) * (p j : ℝ)) = (q : ℝ) * (k : ℝ) := by
              rw [← hk_r, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              field_simp [hq_pos.ne']
            have hcast : ((∑ j : Fin d, (n j : ℤ) * (p j : ℤ) -
                ∑ j : Fin d, (m₀ j : ℤ) * (p j : ℤ) : ℤ) : ℝ) = ((q : ℤ) * k : ℤ) := by
              push_cast; rw [← hk_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            exact_mod_cast hcast
          have hSn : (S n : ℤ) - (S m₀ : ℤ) = (q : ℤ) * k := by simpa [S, mul_comm] using hk_int
          have hmod : (S m₀ : ℤ) = (q : ℤ) * ((S m₀ / q : ℕ) : ℤ) + (r : ℤ) := by
            exact_mod_cast (Nat.div_add_mod (S m₀) q).symm
          have hrem : (S n : ℤ) - (r : ℤ) = (q : ℤ) * (k + (S m₀ / q : ℕ)) := by linarith
          have hle_r : r ≤ S n := by
            by_contra! hlt_r
            have hneg : (S n : ℤ) - (r : ℤ) < 0 := by omega
            have hlt1 : k + (S m₀ / q : ℕ) ≤ -1 := by nlinarith
            have hle_negq : (S n : ℤ) - (r : ℤ) ≤ -(q : ℤ) := by nlinarith
            omega
          refine ⟨(S n - r) / q, ?_⟩
          have hdvd_nat : q ∣ S n - r :=
            Int.natCast_dvd_natCast.mp ⟨k + (S m₀ / q : ℕ), by omega⟩
          have hdiv := Nat.mul_div_cancel' hdvd_nat
          change S n = r + q * ((S n - r) / q); omega
        exact (isAperiodic_def B).mp haper q hq2 hper
      ext j
      have hw1 : w j = 1 := by rw [← hw_exp j, ht_zero j]; simp
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hζ j).ne')).mp hw1
  · rintro rfl
    rw [evalComplex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (evalReal_nonneg fun j ↦ (hζ j).le)]

/-- Aperiodicity equivalence for full-rank series: under non-negative coefficients, full support
rank, and absolute convergence on $\overline{D}(\zeta)$ ($\zeta > 0$), $B$ attains its maximum
modulus $B(\zeta)$ on $\overline{D}(\zeta)$ at the unique point $\zeta$ if and only if $B$ is
aperiodic. -/
theorem unique_max_on_closedPolydisc_iff_isAperiodic {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank)
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 < ζ j) (hconv : B.OnClosedPolydisc ζ) :
    (∀ z ∈ Complex.closedPolydisc ζ, ‖B.evalComplex z‖ = B.evalReal ζ →
        z = fun j ↦ (ζ j : ℂ)) ↔ B.IsAperiodic := by
  rw [isAperiodic_def]
  refine ⟨fun huniq q hq hper ↦ ?_, fun haper _ hz heq ↦
    (eq_of_norm_evalComplex_eq_of_hasFullRank_of_isAperiodic
      hrank ((isAperiodic_def B).mpr haper) hζ hconv hz).mp heq⟩
  obtain ⟨z, hz_t, hz_ne, heq⟩ :=
    exists_ne_on_polydiscTorus_norm_evalComplex_eq_of_isQPeriodic hζ hconv hq hper
  exact hz_ne (huniq z (Complex.polydiscTorus_subset_closedPolydisc ζ hz_t) heq)

/-- Two-torus transfer of uniqueness: without assuming full support rank, unique attainment of
the maximum modulus $B(\zeta)$ on the boundary torus $T(\zeta)$ at $\zeta$ is independent of the
choice of positive polyradius $\zeta$ in the domain of absolute convergence. -/
theorem unique_max_on_polydiscTorus_iff {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {ζ₁ ζ₂ : Fin d → ℝ} (hζ₁ : ∀ j, 0 < ζ₁ j) (hζ₂ : ∀ j, 0 < ζ₂ j)
    (hconv₁ : B.OnClosedPolydisc ζ₁) (hconv₂ : B.OnClosedPolydisc ζ₂) :
    (∀ z ∈ Complex.polydiscTorus ζ₁, ‖B.evalComplex z‖ = B.evalReal ζ₁ →
        z = fun j ↦ (ζ₁ j : ℂ)) ↔
      (∀ z ∈ Complex.polydiscTorus ζ₂, ‖B.evalComplex z‖ = B.evalReal ζ₂ →
        z = fun j ↦ (ζ₂ j : ℂ)) := by
  have himp : ∀ {a b : Fin d → ℝ}, (∀ j, 0 < a j) → (∀ j, 0 < b j) →
      B.OnClosedPolydisc a → B.OnClosedPolydisc b →
      (∀ z ∈ Complex.polydiscTorus a, ‖B.evalComplex z‖ = B.evalReal a →
        z = fun j ↦ (a j : ℂ)) →
      (∀ z ∈ Complex.polydiscTorus b, ‖B.evalComplex z‖ = B.evalReal b →
        z = fun j ↦ (b j : ℂ)) := by
    intro a b ha hb hca hcb huniq z hz heq
    by_cases hB : B = 0
    · by_cases hd0 : d = 0
      · ext j; exact Fin.elim0 (hd0 ▸ j)
      · exfalso
        let z' : Fin d → ℂ := fun j ↦ -(a j : ℂ)
        have hz' : z' ∈ Complex.polydiscTorus a := Complex.mem_polydiscTorus_iff.mpr fun j ↦ by
          simp [z', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha j)]
        have hz'_eq := huniq z' hz' (by simp [hB, evalComplex_def, evalReal_def])
        let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
        have hre := congr_arg Complex.re (congr_fun hz'_eq j₀)
        simp only [z', Complex.neg_re, Complex.ofReal_re] at hre
        linarith [ha j₀]
    · obtain ⟨m₀, hm₀⟩ := coeffSupport_nonempty_iff.mpr hB
      let u : Fin d → ℂ := fun j ↦ z j / (b j : ℂ)
      have hu_norm : ∀ j, ‖u j‖ = 1 := fun j ↦ by
        rw [norm_div, Complex.mem_polydiscTorus_iff.mp hz j, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hb j), div_self (hb j).ne']
      let z' : Fin d → ℂ := fun j ↦ (a j : ℂ) * u j
      have hz'_torus : z' ∈ Complex.polydiscTorus a := Complex.mem_polydiscTorus_iff.mpr fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha j), hu_norm j, mul_one]
      have hz'_div : ∀ j, z' j / (a j : ℂ) = u j := fun j ↦
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ha j).ne')
      let c : ℂ := ∏ j : Fin d, u j ^ (m₀ j)
      have hc_norm : ‖c‖ = 1 := by simp [c, norm_prod, hu_norm]
      have heval_z' : B.evalComplex z' = c * (B.evalReal a : ℂ) := by
        rw [← evalComplex_ofReal, evalComplex_def, evalComplex_def, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        by_cases hn : n ∈ B.coeffSupport
        · have hph := phase_eq_of_norm_evalComplex_eq hb hcb hz heq hn hm₀
          have hprod : ∏ j : Fin d, z' j ^ (n j) =
              (∏ j : Fin d, (a j : ℂ) ^ (n j)) * c := by
            dsimp only [c, u]; rw [← hph, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ by simp [z', u, mul_pow]
          rw [hprod]; ring
        · rw [mem_coeffSupport_iff, not_not] at hn; simp [hn]
      have hnorm_z' : ‖B.evalComplex z'‖ = B.evalReal a := by
        rw [heval_z', norm_mul, hc_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (evalReal_nonneg fun j ↦ (ha j).le)]
      have hz'_eq := huniq z' hz'_torus hnorm_z'
      ext j
      have hj := congr_fun hz'_eq j
      have hdiv_one : z' j / (a j : ℂ) = 1 := by
        rw [hj, div_self (Complex.ofReal_ne_zero.mpr (ha j).ne')]
      rw [hz'_div j] at hdiv_one
      exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr (hb j).ne')).mp hdiv_one
  exact ⟨himp hζ₁ hζ₂ hconv₁ hconv₂, himp hζ₂ hζ₁ hconv₂ hconv₁⟩

/-- Sharpness of aperiodicity: on $d = 1$, $P_1(z_1) = 1 + z_1^2$ has full support rank $1$, is
$2$-periodic (hence not aperiodic), and attains its maximum modulus $2$ at
$-1 \in T(1) \setminus \{1\}$. -/
theorem periodicCounterexample_not_unique_max :
    let P : MvPolynomial (Fin 1) ℝ := 1 + MvPolynomial.X 0 ^ 2
    let B : MvPowerSeries (Fin 1) ℝ := (P : MvPowerSeries (Fin 1) ℝ)
    B.HasNonnegCoeffs ∧ B.HasFullRank ∧ B.IsQPeriodic 2 ∧
      ∃ z ∈ Complex.polydiscTorus (fun _ : Fin 1 ↦ (1 : ℝ)),
        z ≠ (fun _ ↦ (1 : ℂ)) ∧
          ‖B.evalComplex z‖ = B.evalReal (fun _ ↦ (1 : ℝ)) := by
  dsimp only
  let P : MvPolynomial (Fin 1) ℝ := 1 + MvPolynomial.X 0 ^ 2
  let B : MvPowerSeries (Fin 1) ℝ := (P : MvPowerSeries (Fin 1) ℝ)
  have hB_eq : B = 1 + (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℝ) ^ 2 := by simp [B, P]
  have hB_nn : B.HasNonnegCoeffs := hB_eq ▸ inferInstance
  have h0_ne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single (0 : Fin 1) 2 := fun h ↦ by
    simpa using congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) h
  have h0 : (0 : Fin 1 →₀ ℕ) ∈ B.coeffSupport := by simp [mem_coeffSupport_iff, hB_eq]
  have h2 : Finsupp.single (0 : Fin 1) 2 ∈ B.coeffSupport := by
    simp [mem_coeffSupport_iff, hB_eq, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X_pow,
      h0_ne.symm]
  have hrank : B.HasFullRank := by
    rw [hasFullRank_iff_diffSupportSpan_eq_top, eq_top_iff]; intro x _
    have hx : x = (x 0 / 2) •
        (fun j : Fin 1 ↦ (((Finsupp.single (0 : Fin 1) 2 : Fin 1 →₀ ℕ) j : ℤ) -
          ((0 : Fin 1 →₀ ℕ) j : ℤ) : ℝ)) := by
      ext j; fin_cases j; simp
    rw [hx]; refine B.diffSupportSpan.smul_mem _ ?_; rw [diffSupportSpan_def]
    exact Submodule.subset_span ⟨_, mem_diffSupport_iff.mpr ⟨_, h2, _, h0, rfl⟩, by ext j; simp⟩
  have hper : B.IsQPeriodic 2 := by
    rw [isQPeriodic_def]
    refine ⟨fun _ ↦ 1, 0, ⟨0, by norm_num⟩, fun n hn ↦ ?_⟩
    rw [mem_coeffSupport_iff, hB_eq, map_add, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_X_pow] at hn
    by_cases hn0 : n = 0
    · exact ⟨0, by simp [hn0]⟩
    · by_cases hn2 : n = Finsupp.single 0 2
      · exact ⟨1, by simp [hn2]⟩
      · exfalso; apply hn; simp [hn0, hn2]
  refine ⟨hB_nn, hrank, hper, fun _ ↦ -1,
    Complex.mem_polydiscTorus_iff.mpr fun _ ↦ by simp, fun heq ↦ by
      have := congr_fun heq 0; norm_num at this, ?_⟩
  rw [evalComplex_coe_mvPolynomial, evalReal_coe_mvPolynomial]
  simp; norm_num

/-- Sharpness of full rank: on $d = 2$, $P_2(z_1, z_2) = 1 + z_1 z_2$ has support rank $< 2$, a
singular (non-positive-definite) cumulant Hessian at $0$, and attains its maximum modulus $2$ at
$(i, -i) \in T(1, 1) \setminus \{(1, 1)\}$. -/
theorem rankDeficientCounterexample_not_posDef_and_not_unique_max :
    let P : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 0 * MvPolynomial.X 1
    let B : MvPowerSeries (Fin 2) ℝ := (P : MvPowerSeries (Fin 2) ℝ)
    B.HasNonnegCoeffs ∧ ¬ B.HasFullRank ∧ ¬ (B.cumulantHessian 0).PosDef ∧
      ∃ z ∈ Complex.polydiscTorus (fun _ : Fin 2 ↦ (1 : ℝ)),
        z ≠ (fun _ ↦ (1 : ℂ)) ∧
          ‖B.evalComplex z‖ = B.evalReal (fun _ ↦ (1 : ℝ)) := by
  dsimp only
  let P : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 0 * MvPolynomial.X 1
  let B : MvPowerSeries (Fin 2) ℝ := (P : MvPowerSeries (Fin 2) ℝ)
  have hB_eq : B = 1 +
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℝ) * MvPowerSeries.X 1 := by simp [B, P]
  have hB_nn : B.HasNonnegCoeffs := hB_eq ▸ inferInstance
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have := congr_arg (MvPolynomial.eval 0) h0; simp [P] at this
  have hsupp_sub : ∀ n ∈ B.coeffSupport, n = 0 ∨ n = Finsupp.single 0 1 + Finsupp.single 1 1 := by
    intro n hn
    rw [mem_coeffSupport_iff, hB_eq, map_add, MvPowerSeries.coeff_one,
      MvPowerSeries.coeff_mul] at hn
    by_contra! hne; apply hn
    simp only [hne.1, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
    split_ifs with hp1 hp2
    · exact (hne.2 ((Finset.mem_antidiagonal.mp hp).symm.trans (by rw [hp1, hp2]))).elim
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  have horth_vec : ∀ v ∈ B.diffSupport, ∑ j : Fin 2, (v j : ℝ) * (![(1 : ℝ), -1] j) = 0 := by
    rintro v hv; rw [mem_diffSupport_iff] at hv; rcases hv with ⟨n, hn, m, hm, rfl⟩
    have hn_sum : (n 0 : ℝ) - n 1 = 0 := by rcases hsupp_sub n hn with rfl | rfl <;> simp
    have hm_sum : (m 0 : ℝ) - m 1 = 0 := by rcases hsupp_sub m hm with rfl | rfl <;> simp
    simp only [Fin.sum_univ_two, Int.cast_sub, Int.cast_natCast, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hnot_rank : ¬ B.HasFullRank := fun hr ↦ by
    have := eq_zero_of_hasFullRank_of_forall_diffSupport_sum_mul_eq_zero hr horth_vec
    have h0 := congr_fun this 0; norm_num at h0
  have hnot_pd : ¬ (B.cumulantHessian 0).PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos (x := ![(1 : ℝ), -1]) (fun h ↦ by
      have h0 := congr_fun h 0; norm_num at h0)
    have hid : star ![(1 : ℝ), -1] ⬝ᵥ (B.cumulantHessian 0).mulVec ![(1 : ℝ), -1] =
        dotProduct ![(1 : ℝ), -1] ((B.cumulantHessian 0).mulVec ![(1 : ℝ), -1]) := rfl
    rw [hid, dotProduct_cumulantHessian_mulVec_eq_zero_iff_coe_mvPolynomial hP_ne 0 _ |>.mpr
      horth_vec] at hpos
    exact lt_irrefl 0 hpos
  let z : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  refine ⟨hB_nn, hnot_rank, hnot_pd, z,
    Complex.mem_polydiscTorus_iff.mpr fun j ↦ by fin_cases j <;> simp [z], fun heq ↦ by
      have h0 : z 0 = 1 := congr_fun heq 0
      have := congr_arg Complex.im h0; simp [z] at this, ?_⟩
  rw [evalComplex_coe_mvPolynomial, evalReal_coe_mvPolynomial]
  simp [z]; norm_num

end MvPowerSeries

end
