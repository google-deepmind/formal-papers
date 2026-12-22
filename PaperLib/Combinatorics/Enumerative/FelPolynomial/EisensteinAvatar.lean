module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Exp.CongruencePart
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import TauCeti.RingTheory.PowerSeries.Exp.HasseDeriv
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Eval
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Frobenius
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Integrality
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Interpolation
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Polynomial
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental
import TauCeti.RingTheory.PowerSeries.Exp.Trunc
import TauCeti.RingTheory.PowerSeries.Exp.Ultra.Coefficient
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Eisenstein Polynomial Avatars and Ramanujan Identities

Formalizes the universal Eisenstein polynomial avatars $\mathcal{U}_{2k} \in \mathbb{Q}[E_2, E_4,
\dots, E_{2k}]$, their specializations to Ramanujan's formal $q$-series $U_{2k}(q)$ and $Y_n(q)$,
their specialization to the universal Fel polynomials $T_n(\sigma)$ via $E_{2m} \mapsto \sigma_{2m}$
and $\vartheta \mapsto \sigma_1$, and explicit closed forms for $k \le 3$ together with Ramanujan's
classical identities for $U_2(q)$, $U_4(q)$, and $U_6(q)$.

## Main definitions

* `PaperLib.PowerSeries.eisensteinAvatarLog`: the logarithmic generating series
  `∑_{m ≥ 1} (B_{2m} / (2m (2m)!)) E_{2m} X^{2m}` in `(MvPolynomial ℕ ℚ)⟦X⟧`.
* `PaperLib.PowerSeries.eisensteinAvatarSeries`: the exponential generating series
  `exp(eisensteinAvatarLog)` for the formal Eisenstein polynomial avatars.
* `PaperLib.FelPolynomial.eisensteinAvatar`: the `k`-th formal Eisenstein polynomial avatar
  `U_{2k} ∈ ℚ[E_2, ..., E_{2k}]`.
* `PaperLib.FelPolynomial.qEvalAlgHom`: the `q`-series evaluation homomorphism sending
  `ϑ ↦ θ(q)²` and `E_{2m} ↦ E_{2m}(q)`.
* `PaperLib.FelPolynomial.psiAlgHom`: the symmetric-function specialization homomorphism sending
  `ϑ ↦ σ_1` and `E_{2m} ↦ σ_{2m}`.
* `PaperLib.FelPolynomial.eisensteinAvatarY`, `PaperLib.FelPolynomial.ramanujanAvatarY`:
  the universal Eisenstein avatar polynomials `Y_n` and their symmetric-function images `Ỹ_n`.

## Main results

* `PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries`,
  `PaperLib.PowerSeries.logOf_eisensteinAvatarSeries`,
  `PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one`:
  constant-term, logarithmic, and parity properties of `eisensteinAvatarSeries`.
* `PaperLib.FelPolynomial.coeff_two_mul_eisensteinAvatarSeries`,
  `PaperLib.FelPolynomial.mem_vars_eisensteinAvatar`:
  coefficient formula and variable-support bound `U_{2k} ∈ ℚ[E_2, ..., E_{2k}]`.
* `PaperLib.FelPolynomial.psiAlgHom_eisensteinAvatarY`,
  `PaperLib.FelPolynomial.qEvalAlgHom_eisensteinAvatar`,
  `PaperLib.FelPolynomial.qEvalAlgHom_eisensteinAvatarY`:
  specializations of the universal avatars to `U_{2k}(q)`, `Y_n(q)`, and `Ỹ_n`.
* `PaperLib.FelPolynomial.ramanujanAvatarY_eq_universal`,
  `PaperLib.FelPolynomial.tupleEval_eq_aeval_ramanujanAvatarY`:
  identification `Ỹ_n = T_n(σ)` with the universal Fel polynomials and power-sum tuple evaluation.
* `PaperLib.FelPolynomial.eisensteinAvatar_zero`, `PaperLib.FelPolynomial.eisensteinAvatar_one`,
  `PaperLib.FelPolynomial.eisensteinAvatar_two`, `PaperLib.FelPolynomial.eisensteinAvatar_three`:
  explicit closed forms for `U_0`, `U_2`, `U_4`, and `U_6`.
* `PaperLib.PowerSeries.ramanujanUSeries_one_eq_eisensteinSeriesQ`,
  `PaperLib.PowerSeries.ramanujanUSeries_two_eq_eisensteinSeriesQ`,
  `PaperLib.PowerSeries.ramanujanUSeries_three_eq_eisensteinSeriesQ`:
  Ramanujan's classical identities expressing `U_2(q)`, `U_4(q)`, and `U_6(q)` in terms of
  `E_2(q)`, `E_4(q)`, and `E_6(q)`.

## References

* B. Y. Rubinstein and L. G. Fel, *Restricted partition functions as Bernoulli and Eulerian
  polynomials of higher order*, The Ramanujan Journal **11** (2006), 331–347,
  `doi:10.1007/s11139-006-8479-5`.
* D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*,
  Springer-Verlag, Berlin, 2008, `doi:10.1007/978-3-540-74119-0_1`.
* B. C. Berndt, *Analytic Eisenstein series, theta-functions, and series relations in the spirit of
  Ramanujan*, Journal für die reine und angewandte Mathematik **303/304** (1978), 332–365,
  `doi:10.1515/crll.1978.303-304.332`.
* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Springer-Verlag,
  New York, 1990, `doi:10.1007/978-1-4612-0999-7`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer-Verlag, Berlin, 1966,
  `doi:10.1007/978-3-662-30697-0`.
* Evan Chen, Chris Cummins, GSM, Dejan Grubisic, Leopold Haller, et al., *Fel's Conjecture on
  Syzygies of Numerical Semigroups*, arXiv:2602.03716 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat PowerSeries

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section Helpers

private lemma sum_range_eq_sum_even {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M)
    (hf : ∀ j, f (2 * j + 1) = 0) :
    (∑ i ∈ Finset.range (m + 1), f i) = ∑ k ∈ Finset.range (m / 2 + 1), f (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega,
        show r + r + 1 = 2 * r + 1 by omega, hf r, add_zero]
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]

private lemma binomial_half_rat {n k : ℕ} (hk : 2 * k ≤ n) :
    (n ! : ℚ) * ((1 / 2 : ℚ) ^ (n - 2 * k) * (1 / ((n - 2 * k)! : ℚ))) *
        ((1 / 2 : ℚ) ^ (2 * k) * (1 / ((2 * k + 1)! : ℚ))) =
      (1 / ((2 : ℚ) ^ n * (n + 1 : ℚ))) * ((n + 1).choose (2 * k + 1) : ℚ) := by
  have hpow : (1 / 2 : ℚ) ^ (n - 2 * k) * (1 / 2 : ℚ) ^ (2 * k) = 1 / (2 : ℚ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk, one_div_pow]
  have hch : ((n + 1)! : ℚ) =
      ((n + 1).choose (2 * k + 1) : ℚ) * ((2 * k + 1)! : ℚ) * ((n - 2 * k)! : ℚ) := by
    rw [show n - 2 * k = n + 1 - (2 * k + 1) by omega]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k + 1 ≤ n + 1)).symm
  have hfac : ((n + 1)! : ℚ) = (n + 1 : ℚ) * (n ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  calc _ = ((1 / 2 : ℚ) ^ (n - 2 * k) * (1 / 2 : ℚ) ^ (2 * k)) *
          ((n ! : ℚ) / (((2 * k + 1)! : ℚ) * ((n - 2 * k)! : ℚ))) := by ring
    _ = _ := by rw [hpow]; field_simp; linear_combination hch - hfac

end Helpers

/-! ### Generating Series of Formal Eisenstein Polynomial Avatars -/

section EisensteinAvatarSeries

/-- Logarithmic generating series
`∑_{m ≥ 1} (B_{2m} / (2m (2m)!)) E_{2m} X^{2m}` in `(MvPolynomial ℕ ℚ)⟦X⟧`, where
`MvPolynomial.X 0` represents `ϑ` and `MvPolynomial.X m` (`m ≥ 1`) represents `E_{2m}`. -/
noncomputable def eisensteinAvatarLog : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  mk fun k ↦
    if k = 0 then 0
    else if Even k then
      (bernoulli k / ((k : ℚ) * (k ! : ℚ))) • (MvPolynomial.X (k / 2) : MvPolynomial ℕ ℚ)
    else 0

/-- Definitional expansion of `PaperLib.PowerSeries.eisensteinAvatarLog`. -/
theorem eisensteinAvatarLog_def :
    eisensteinAvatarLog =
      mk fun k ↦
        if k = 0 then 0
        else if Even k then
          (bernoulli k / ((k : ℚ) * (k ! : ℚ))) • (MvPolynomial.X (k / 2) : MvPolynomial ℕ ℚ)
        else 0 := by rw [eisensteinAvatarLog]

@[simp, grind =]
theorem coeff_eisensteinAvatarLog (k : ℕ) :
    coeff k eisensteinAvatarLog =
      if k = 0 then 0
      else if Even k then
        (bernoulli k / ((k : ℚ) * (k ! : ℚ))) • (MvPolynomial.X (k / 2) : MvPolynomial ℕ ℚ)
      else 0 := by rw [eisensteinAvatarLog_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_eisensteinAvatarLog : constantCoeff eisensteinAvatarLog = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eisensteinAvatarLog]; simp

/-- Generating series
`∑_{k ≥ 0} U_{2k} (X / 2)^{2k} / (2k + 1)! := exp(eisensteinAvatarLog)` in
`(MvPolynomial ℕ ℚ)⟦X⟧`. -/
noncomputable def eisensteinAvatarSeries : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  (exp (MvPolynomial ℕ ℚ)).subst eisensteinAvatarLog

/-- Definitional expansion of `PaperLib.PowerSeries.eisensteinAvatarSeries`. -/
theorem eisensteinAvatarSeries_def :
    eisensteinAvatarSeries = (exp (MvPolynomial ℕ ℚ)).subst eisensteinAvatarLog := by
  rw [eisensteinAvatarSeries]

@[simp, grind =]
theorem constantCoeff_eisensteinAvatarSeries : constantCoeff eisensteinAvatarSeries = 1 := by
  rw [eisensteinAvatarSeries_def]; exact constantCoeff_subst_exp constantCoeff_eisensteinAvatarLog

@[simp, grind =]
theorem logOf_eisensteinAvatarSeries : logOf eisensteinAvatarSeries = eisensteinAvatarLog := by
  rw [eisensteinAvatarSeries_def]; exact logOf_subst_exp constantCoeff_eisensteinAvatarLog

/-- Odd-degree coefficients of `PaperLib.PowerSeries.eisensteinAvatarSeries` vanish because
`eisensteinAvatarLog` is an even formal power series. -/
@[simp, grind =]
theorem coeff_eisensteinAvatarSeries_two_mul_add_one (n : ℕ) :
    coeff (2 * n + 1) eisensteinAvatarSeries = 0 := by
  have heven : rescale (-1 : MvPolynomial ℕ ℚ) eisensteinAvatarSeries = eisensteinAvatarSeries := by
    have hcc : constantCoeff (rescale (-1 : MvPolynomial ℕ ℚ) eisensteinAvatarSeries) = 1 := by simp
    rw [← logOf_inj hcc constantCoeff_eisensteinAvatarSeries, logOf_eisensteinAvatarSeries]
    have hlog_neg : logOf (rescale (-1 : MvPolynomial ℕ ℚ) eisensteinAvatarSeries) =
        rescale (-1 : MvPolynomial ℕ ℚ) (logOf eisensteinAvatarSeries) := by
      have : HasUniqueDiv (MvPolynomial ℕ ℚ) := .of_module_rat (MvPolynomial ℕ ℚ)
      have hunit : IsUnit (rescale (-1 : MvPolynomial ℕ ℚ) eisensteinAvatarSeries) :=
        isUnit_iff_constantCoeff.mpr (by rw [hcc]; exact isUnit_one)
      refine derivative.ext (hunit.mul_right_cancel ?_) (by rw [constantCoeff_logOf hcc,
        constantCoeff_rescale, constantCoeff_logOf constantCoeff_eisensteinAvatarSeries])
      rw [← logDeriv_def, logDeriv_mul _ hcc, derivative_rescale, derivative_rescale]
      have hmul := congrArg (rescale (-1 : MvPolynomial ℕ ℚ))
        (logDeriv_mul eisensteinAvatarSeries constantCoeff_eisensteinAvatarSeries)
      rw [map_mul, logDeriv_def] at hmul; linear_combination -C (-1 : MvPolynomial ℕ ℚ) * hmul
    rw [hlog_neg, logOf_eisensteinAvatarSeries]; ext k
    rw [coeff_rescale, coeff_eisensteinAvatarLog]
    split_ifs with _ hev
    · simp
    · rw [hev.neg_one_pow, one_mul]
    · simp
  have hcoeff := congrArg (coeff (2 * n + 1)) heven
  rw [coeff_rescale, (odd_two_mul_add_one n).neg_one_pow, neg_one_mul] at hcoeff
  have h2 : (2 : ℚ) • coeff (2 * n + 1) eisensteinAvatarSeries = 0 := by
    rw [two_smul]; linear_combination -hcoeff
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end EisensteinAvatarSeries

end PaperLib.PowerSeries

namespace PaperLib.FelPolynomial

open scoped _root_.PowerSeries

/-! ### Universal Eisenstein Polynomial Avatars -/

section EisensteinAvatars

/-- The `k`-th **formal Eisenstein polynomial avatar**
`U_{2k} := 2^{2k} (2k + 1)! · [X^{2k}] eisensteinAvatarSeries` in `MvPolynomial ℕ ℚ`
(where `MvPolynomial.X m` for `m ≥ 1` represents `E_{2m}`). -/
noncomputable def eisensteinAvatar (k : ℕ) : MvPolynomial ℕ ℚ :=
  ((2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ)) •
    _root_.PowerSeries.coeff (2 * k) PaperLib.PowerSeries.eisensteinAvatarSeries

/-- Definitional expansion of `PaperLib.FelPolynomial.eisensteinAvatar`. -/
theorem eisensteinAvatar_def (k : ℕ) :
    eisensteinAvatar k =
      ((2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ)) •
        _root_.PowerSeries.coeff (2 * k) PaperLib.PowerSeries.eisensteinAvatarSeries := by
  rw [eisensteinAvatar]

/-- Coefficient formula for `PaperLib.PowerSeries.eisensteinAvatarSeries` in terms of
`PaperLib.FelPolynomial.eisensteinAvatar`. -/
theorem coeff_two_mul_eisensteinAvatarSeries (k : ℕ) :
    _root_.PowerSeries.coeff (2 * k) PaperLib.PowerSeries.eisensteinAvatarSeries =
      (1 / ((2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ))) • eisensteinAvatar k := by
  rw [eisensteinAvatar_def, smul_smul,
    one_div_mul_cancel (by positivity : (2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ) ≠ 0), one_smul]

private lemma mem_vars_coeff_pow_eisensteinAvatarLog :
    ∀ d n : ℕ,
      ∀ m ∈ (_root_.PowerSeries.coeff n (PaperLib.PowerSeries.eisensteinAvatarLog ^ d)).vars,
        1 ≤ m ∧ 2 * m ≤ n
  | 0, n, m, hm => by
      rw [pow_zero, _root_.PowerSeries.coeff_one] at hm
      split_ifs at hm <;> simp at hm
  | d + 1, n, m, hm => by
      rw [pow_succ, _root_.PowerSeries.coeff_mul] at hm
      obtain ⟨p, hp, hm_p⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hm)
      have hp_eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm_p) with hm1 | hm2
      · obtain ⟨h1, h2⟩ := mem_vars_coeff_pow_eisensteinAvatarLog d p.1 m hm1
        exact ⟨h1, by omega⟩
      · rw [PaperLib.PowerSeries.coeff_eisensteinAvatarLog] at hm2
        split_ifs at hm2 with h0 hev
        · simp at hm2
        · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq] at hm2
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm2) with hc | hx
          · simp [MvPolynomial.vars_C] at hc
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hx
            subst hx
            obtain ⟨r, hr⟩ := hev
            exact ⟨by omega, by omega⟩
        · simp at hm2

/-- Variable-support bound for formal Eisenstein polynomial avatars: every indeterminate appearing
in `eisensteinAvatar k` is `E_{2m}` with `1 ≤ m ≤ k` (i.e. `U_{2k} ∈ ℚ[E_2, ..., E_{2k}]`). -/
theorem mem_vars_eisensteinAvatar (k : ℕ) : ∀ m ∈ (eisensteinAvatar k).vars, 1 ≤ m ∧ m ≤ k := by
  intro m hm
  rw [eisensteinAvatar_def, Algebra.smul_def, MvPolynomial.algebraMap_eq] at hm
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with hc | hm_coeff
  · rw [MvPolynomial.vars_C] at hc
    simp at hc
  · rw [PaperLib.PowerSeries.eisensteinAvatarSeries_def,
      _root_.PowerSeries.coeff_subst_eq_sum_range _
        PaperLib.PowerSeries.constantCoeff_eisensteinAvatarLog] at hm_coeff
    obtain ⟨d, _, hm_d⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hm_coeff)
    rw [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply] at hm_d
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm_d) with hc' | hm_pow
    · rw [_root_.PowerSeries.coeff_exp, MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hc'
      simp at hc'
    · have ⟨h1, _⟩ := mem_vars_coeff_pow_eisensteinAvatarLog d (2 * k) m hm_pow
      exact ⟨h1, by omega⟩

/-! ### Evaluation Homomorphisms and Avatar Polynomials -/

/-- The **`q`-series evaluation homomorphism** `ev_q : MvPolynomial ℕ ℚ →ₐ[ℚ] R⟦X⟧` sending
`MvPolynomial.X 0 ↦ θ(q)²` (`_root_.PowerSeries.ramanujanPhi R ^ 2`) and
`MvPolynomial.X m ↦ E_{2m}(q)` (`PaperLib.PowerSeries.eisensteinSeriesQ R m`) for `m ≥ 1`. -/
noncomputable def qEvalAlgHom (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPolynomial ℕ ℚ →ₐ[ℚ] R⟦X⟧ :=
  MvPolynomial.aeval fun m ↦
    if m = 0 then _root_.PowerSeries.ramanujanPhi R ^ 2
    else PaperLib.PowerSeries.eisensteinSeriesQ R m

/-- Definitional expansion of `PaperLib.FelPolynomial.qEvalAlgHom`. -/
theorem qEvalAlgHom_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    qEvalAlgHom R =
      MvPolynomial.aeval fun m ↦
        if m = 0 then _root_.PowerSeries.ramanujanPhi R ^ 2
        else PaperLib.PowerSeries.eisensteinSeriesQ R m := by
  rw [qEvalAlgHom]

@[simp, grind =]
theorem qEvalAlgHom_X_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    qEvalAlgHom R (MvPolynomial.X 0) = _root_.PowerSeries.ramanujanPhi R ^ 2 := by
  simp [qEvalAlgHom_def]

@[simp, grind =]
theorem qEvalAlgHom_X_of_pos (R : Type*) [CommRing R] [Algebra ℚ R] {m : ℕ} (hm : 0 < m) :
    qEvalAlgHom R (MvPolynomial.X m) = PaperLib.PowerSeries.eisensteinSeriesQ R m := by
  rw [qEvalAlgHom_def, MvPolynomial.aeval_X, ite_eq_right (Nat.ne_of_gt hm)]

/-- The **Eisenstein-to-power-sum specialization homomorphism**
`Ψ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ` sending `MvPolynomial.X 0 ↦ MvPolynomial.X 1`
(`ϑ ↦ σ_1`) and `MvPolynomial.X m ↦ MvPolynomial.X (2 * m)` (`E_{2m} ↦ σ_{2m}`) for `m ≥ 1`. -/
noncomputable def psiAlgHom : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.aeval fun m ↦ if m = 0 then MvPolynomial.X 1 else MvPolynomial.X (2 * m)

/-- Definitional expansion of `PaperLib.FelPolynomial.psiAlgHom`. -/
theorem psiAlgHom_def :
    psiAlgHom =
      MvPolynomial.aeval fun m ↦ if m = 0 then MvPolynomial.X 1 else MvPolynomial.X (2 * m) := by
  rw [psiAlgHom]

@[simp, grind =]
theorem psiAlgHom_X_zero : psiAlgHom (MvPolynomial.X 0) = MvPolynomial.X 1 := by
  simp [psiAlgHom_def]

@[simp, grind =]
theorem psiAlgHom_X_of_pos {m : ℕ} (hm : 0 < m) :
    psiAlgHom (MvPolynomial.X m) = MvPolynomial.X (2 * m) := by
  rw [psiAlgHom_def, MvPolynomial.aeval_X, ite_eq_right (Nat.ne_of_gt hm)]

/-- The universal **Eisenstein avatar polynomial**
`Y_n := (1 / (2^n (n + 1))) ∑_{k = 0}^{⌊n/2⌋} (n + 1).choose (2k + 1) ϑ^{n - 2k} U_{2k}`
in `MvPolynomial ℕ ℚ`. -/
noncomputable def eisensteinAvatarY (n : ℕ) : MvPolynomial ℕ ℚ :=
  (1 / ((2 : ℚ) ^ n * (n + 1 : ℚ))) •
    ∑ k ∈ Finset.range (n / 2 + 1),
      (((n + 1).choose (2 * k + 1) : ℚ)) •
        (MvPolynomial.X 0 ^ (n - 2 * k) * eisensteinAvatar k)

/-- Definitional expansion of `PaperLib.FelPolynomial.eisensteinAvatarY`. -/
theorem eisensteinAvatarY_def (n : ℕ) :
    eisensteinAvatarY n =
      (1 / ((2 : ℚ) ^ n * (n + 1 : ℚ))) •
        ∑ k ∈ Finset.range (n / 2 + 1),
          (((n + 1).choose (2 * k + 1) : ℚ)) •
            (MvPolynomial.X 0 ^ (n - 2 * k) * eisensteinAvatar k) := by
  rw [eisensteinAvatarY]

/-- The **symmetric-function Ramanujan avatar polynomial** `Ỹ_n := Ψ(Y_n)` in `MvPolynomial ℕ ℚ`,
explicitly
`Ỹ_n = (1 / (2^n (n + 1))) ∑_{k = 0}^{⌊n/2⌋} (n + 1).choose (2k + 1) σ_1^{n - 2k} Ψ(U_{2k})`. -/
noncomputable def ramanujanAvatarY (n : ℕ) : MvPolynomial ℕ ℚ :=
  psiAlgHom (eisensteinAvatarY n)

/-- Explicit sum expansion of `PaperLib.FelPolynomial.ramanujanAvatarY`. -/
theorem ramanujanAvatarY_def (n : ℕ) :
    ramanujanAvatarY n =
      (1 / ((2 : ℚ) ^ n * (n + 1 : ℚ))) •
        ∑ k ∈ Finset.range (n / 2 + 1),
          (((n + 1).choose (2 * k + 1) : ℚ)) •
            (MvPolynomial.X 1 ^ (n - 2 * k) * psiAlgHom (eisensteinAvatar k)) := by
  rw [ramanujanAvatarY, eisensteinAvatarY_def, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_mul, map_pow, psiAlgHom_X_zero]

/-- Applying `psiAlgHom` to `eisensteinAvatarY n` yields `ramanujanAvatarY n`. -/
@[simp]
theorem psiAlgHom_eisensteinAvatarY (n : ℕ) :
    psiAlgHom (eisensteinAvatarY n) = ramanujanAvatarY n := by
  rw [ramanujanAvatarY]

/-! ### Specializations to `q`-Series and Universal Fel Polynomials -/

private lemma rat_smul_eq_C_mul {R : Type*} [CommRing R] [Algebra ℚ R] (c : ℚ) (f : R⟦X⟧) :
    c • f = _root_.PowerSeries.C (algebraMap ℚ R c) * f := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R (R⟦X⟧)]; rfl

private theorem map_qEvalAlgHom_eisensteinAvatarSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    _root_.PowerSeries.map (qEvalAlgHom R : MvPolynomial ℕ ℚ →+* R⟦X⟧)
        PaperLib.PowerSeries.eisensteinAvatarSeries =
      _root_.PowerSeries.rescale (_root_.PowerSeries.C (algebraMap ℚ R (1 / 2)))
        (PaperLib.PowerSeries.ramanujanOmegaSeries R) := by
  have hcc1 : _root_.PowerSeries.constantCoeff
      (_root_.PowerSeries.map (qEvalAlgHom R : MvPolynomial ℕ ℚ →+* R⟦X⟧)
        PaperLib.PowerSeries.eisensteinAvatarSeries) = 1 := by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.PowerSeries.coeff_map,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff,
      PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries, map_one]
  rw [← _root_.PowerSeries.logOf_inj hcc1 (by simp),
    PaperLib.PowerSeries.logOf_rescale_half_ramanujanOmegaSeries,
    ← PaperLib.PowerSeries.map_logOf (qEvalAlgHom R : MvPolynomial ℕ ℚ →+* R⟦X⟧)
      PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries,
    PaperLib.PowerSeries.logOf_eisensteinAvatarSeries]
  refine _root_.PowerSeries.ext fun k ↦ ?_
  rw [_root_.PowerSeries.coeff_map, PaperLib.PowerSeries.coeff_eisensteinAvatarLog,
    _root_.PowerSeries.coeff_mk]
  split_ifs with h0 hev
  · simp
  · have hpos : 0 < k / 2 := by obtain ⟨m, hm⟩ := hev; omega
    change qEvalAlgHom R ((bernoulli k / ((k : ℚ) * (k ! : ℚ))) • MvPolynomial.X (k / 2)) = _
    rw [map_smul, qEvalAlgHom_X_of_pos R hpos, rat_smul_eq_C_mul]
  · simp

/-- **`q`-series specialization of formal Eisenstein avatars**: for every `k : ℕ`,
`ev_q(U_{2k}) = U_{2k}(q)`. -/
theorem qEvalAlgHom_eisensteinAvatar (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    qEvalAlgHom R (eisensteinAvatar k) = PaperLib.PowerSeries.ramanujanUSeries R k := by
  have hcoeff :=
    congrArg (_root_.PowerSeries.coeff (2 * k)) (map_qEvalAlgHom_eisensteinAvatarSeries R)
  rw [_root_.PowerSeries.coeff_map, _root_.PowerSeries.coeff_rescale,
    PaperLib.PowerSeries.coeff_ramanujanOmegaSeries_two_mul] at hcoeff
  rw [eisensteinAvatar_def, map_smul, rat_smul_eq_C_mul]
  change _root_.PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ))) *
    (qEvalAlgHom R : MvPolynomial ℕ ℚ →+* R⟦X⟧)
      (_root_.PowerSeries.coeff (2 * k) PaperLib.PowerSeries.eisensteinAvatarSeries) = _
  rw [hcoeff]
  have hcancel : ((2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ)) *
      ((1 / 2 : ℚ) ^ (2 * k) * (1 / ((2 * k + 1)! : ℚ))) = 1 := by
    have h1 : ((2 : ℚ) ^ (2 * k)) ≠ 0 := by positivity
    have h2 : (((2 * k + 1)! : ℚ)) ≠ 0 := by positivity
    rw [one_div_pow]; field_simp [h1, h2]
  calc _ = _root_.PowerSeries.C (algebraMap ℚ R (((2 : ℚ) ^ (2 * k) * ((2 * k + 1)! : ℚ)) *
          ((1 / 2 : ℚ) ^ (2 * k) * (1 / ((2 * k + 1)! : ℚ))))) *
          PaperLib.PowerSeries.ramanujanUSeries R k := by simp only [← map_pow, map_mul]; ring
    _ = PaperLib.PowerSeries.ramanujanUSeries R k := by rw [hcancel, map_one, map_one, one_mul]

/-- **`q`-series specialization of `eisensteinAvatarY`**: for every `n : ℕ`,
`ev_q(Y_n) = Y_n(q)`. -/
theorem qEvalAlgHom_eisensteinAvatarY (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    qEvalAlgHom R (eisensteinAvatarY n) = PaperLib.PowerSeries.ramanujanYSeries R n := by
  rw [eisensteinAvatarY_def, PaperLib.PowerSeries.ramanujanYSeries_eq_sum, map_smul,
    rat_smul_eq_C_mul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, rat_smul_eq_C_mul, map_mul, map_pow, qEvalAlgHom_X_zero,
    qEvalAlgHom_eisensteinAvatar, ← pow_mul, show 2 * (n - 2 * k) = 2 * n - 4 * k by omega,
    mul_assoc]

private theorem coeff_eisensteinAvatarY_genSeries (n : ℕ) :
    (1 / (n ! : ℚ)) • eisensteinAvatarY n =
      _root_.PowerSeries.coeff n
        (_root_.PowerSeries.rescale ((1 / 2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial ℕ ℚ))
            (_root_.PowerSeries.exp (MvPolynomial ℕ ℚ)) *
          PaperLib.PowerSeries.eisensteinAvatarSeries) := by
  rw [mul_comm, _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PaperLib.PowerSeries.sum_range_eq_sum_even n _ (fun j ↦ by
      dsimp only; rw [PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one, zero_mul]),
    eisensteinAvatarY_def, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  dsimp only
  rw [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_exp, smul_pow,
    coeff_two_mul_eisensteinAvatarSeries]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  rw [mul_comm (eisensteinAvatar k)]; congr 1
  have h1 : (n ! : ℚ) ≠ 0 := by positivity
  calc _ = (1 / (n ! : ℚ)) * ((1 / ((2 : ℚ) ^ n * (n + 1 : ℚ))) *
            ((n + 1).choose (2 * k + 1) : ℚ)) := by ring
    _ = (1 / (n ! : ℚ)) * ((n ! : ℚ) * ((1 / 2 : ℚ) ^ (n - 2 * k) * (1 / ((n - 2 * k)! : ℚ))) *
          ((1 / 2 : ℚ) ^ (2 * k) * (1 / ((2 * k + 1)! : ℚ)))) := by
          rw [← PaperLib.PowerSeries.binomial_half_rat hk_le]
    _ = _ := by rw [one_div_pow (2 : ℚ) (2 * k)]; field_simp [h1]

/-- **Ramanujan Symmetric-Function Avatar Theorem**: for every `n : ℕ`,
`ramanujanAvatarY n = universal n`. -/
theorem ramanujanAvatarY_eq_universal (n : ℕ) : ramanujanAvatarY n = universal n := by
  have hcc_map : ∀ f : (MvPolynomial ℕ ℚ)⟦X⟧,
      _root_.PowerSeries.constantCoeff
          (_root_.PowerSeries.map (psiAlgHom : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ) f) =
        psiAlgHom (_root_.PowerSeries.constantCoeff f) := fun f ↦ by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.PowerSeries.coeff_map,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff]; rfl
  have hseries : _root_.PowerSeries.map (psiAlgHom : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ)
      (_root_.PowerSeries.rescale ((1 / 2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial ℕ ℚ))
          (_root_.PowerSeries.exp (MvPolynomial ℕ ℚ)) *
        PaperLib.PowerSeries.eisensteinAvatarSeries) = PaperLib.PowerSeries.felUniversalSeries := by
    rw [← _root_.PowerSeries.logOf_inj (by rw [hcc_map]; simp)
        PaperLib.PowerSeries.constantCoeff_felUniversalSeries,
      PaperLib.PowerSeries.felUniversalSeries_def, PaperLib.PowerSeries.logOf_felSeries, map_mul,
      ← _root_.PowerSeries.rescale_map, _root_.PowerSeries.map_exp,
      _root_.PowerSeries.logOf_mul (by simp) (by rw [hcc_map]; simp),
      PaperLib.PowerSeries.logOf_rescale_exp,
      ← PaperLib.PowerSeries.map_logOf (psiAlgHom : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ)
        PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries,
      PaperLib.PowerSeries.logOf_eisensteinAvatarSeries,
      show (psiAlgHom : MvPolynomial ℕ ℚ →+* MvPolynomial ℕ ℚ)
        ((1 / 2 : ℚ) • (MvPolynomial.X 0 : MvPolynomial ℕ ℚ)) =
        (1 / 2 : ℚ) • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) by
          change psiAlgHom ((1 / 2 : ℚ) • MvPolynomial.X 0) = _
          rw [map_smul, psiAlgHom_X_zero]]
    refine _root_.PowerSeries.ext fun k ↦ ?_; rcases k with _ | _ | k
    · simp only [map_add, _root_.PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        _root_.PowerSeries.constantCoeff_X, mul_zero, zero_add, hcc_map,
        PaperLib.PowerSeries.constantCoeff_eisensteinAvatarLog, map_zero,
        PaperLib.PowerSeries.constantCoeff_felLogSeries]
    · simp only [zero_add, map_add, _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_X,
        mul_one, _root_.PowerSeries.coeff_map, PaperLib.PowerSeries.coeff_eisensteinAvatarLog,
        one_ne_zero, ↓reduceIte, Nat.not_even_one, map_zero, add_zero,
        PaperLib.PowerSeries.coeff_felLogSeries, bernoulli'_one, Nat.cast_one, Nat.factorial_one,
        div_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, one_div]
    · rw [show k + 1 + 1 = k + 2 by rfl]
      simp only [map_add, _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_X,
        show ¬ (k + 2 = 1) by omega, ↓reduceIte, mul_zero, zero_add, _root_.PowerSeries.coeff_map,
        PaperLib.PowerSeries.coeff_eisensteinAvatarLog, show ¬ (k + 2 = 0) by omega,
        PaperLib.PowerSeries.coeff_felLogSeries]
      rcases Nat.even_or_odd (k + 2) with hev | hodd
      · rw [ite_eq_left hev]; obtain ⟨m, hm⟩ := hev
        change psiAlgHom ((bernoulli (k + 2) / (((k + 2 : ℕ) : ℚ) * ((k + 2)! : ℚ))) •
          MvPolynomial.X ((k + 2) / 2)) = _
        rw [map_smul, psiAlgHom_X_of_pos (by omega), show 2 * ((k + 2) / 2) = k + 2 by omega,
          bernoulli_eq_bernoulli'_of_ne_one (by omega), Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul]
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), map_zero,
          bernoulli'_eq_zero_of_odd hodd (by omega), zero_div, map_zero, zero_mul]
  have hcoeff := congrArg (_root_.PowerSeries.coeff n) hseries
  rw [_root_.PowerSeries.coeff_map, ← coeff_eisensteinAvatarY_genSeries] at hcoeff
  change psiAlgHom ((1 / (n ! : ℚ)) • eisensteinAvatarY n) = _ at hcoeff
  rw [map_smul, psiAlgHom_eisensteinAvatarY] at hcoeff
  have hmul := congrArg ((n ! : ℚ) • ·) hcoeff
  rw [smul_smul, mul_one_div_cancel (by positivity : (n ! : ℚ) ≠ 0), one_smul] at hmul
  rw [hmul, universal_def]

/-- Evaluating the Ramanujan avatar `ramanujanAvatarY n` at the power sums `k ↦ ∑ i, x i ^ k`
recovers the Fel tuple evaluation `tupleEval n x`. -/
theorem tupleEval_eq_aeval_ramanujanAvatarY {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ι → R) :
    tupleEval n x = MvPolynomial.aeval (fun k ↦ ∑ i, x i ^ k) (ramanujanAvatarY n) := by
  rw [ramanujanAvatarY_eq_universal, ← eval_def, eval_powerSum]

/-! ### Initial Eisenstein Polynomial Avatars -/

private theorem coeff_succ_eisensteinAvatarSeries (n : ℕ) :
    _root_.PowerSeries.coeff (n + 1) PaperLib.PowerSeries.eisensteinAvatarSeries =
      (1 / ((n + 1 : ℕ) : ℚ)) •
        ∑ k ∈ Finset.range (n + 1),
          _root_.PowerSeries.coeff k PaperLib.PowerSeries.eisensteinAvatarSeries *
            (((n - k + 1 : ℕ) : ℚ) •
              _root_.PowerSeries.coeff (n - k + 1) PaperLib.PowerSeries.eisensteinAvatarLog) := by
  have hderiv : d⁄dX PaperLib.PowerSeries.eisensteinAvatarSeries =
      PaperLib.PowerSeries.eisensteinAvatarSeries *
        d⁄dX PaperLib.PowerSeries.eisensteinAvatarLog := by
    have h := _root_.PowerSeries.logDeriv_mul PaperLib.PowerSeries.eisensteinAvatarSeries
      PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries
    rw [_root_.PowerSeries.logDeriv_def, PaperLib.PowerSeries.logOf_eisensteinAvatarSeries,
      mul_comm] at h
    exact h.symm
  have h := congrArg (_root_.PowerSeries.coeff n) hderiv
  rw [_root_.PowerSeries.coeff_derivative, _root_.PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hsum : (∑ k ∈ Finset.range (n + 1),
        _root_.PowerSeries.coeff k PaperLib.PowerSeries.eisensteinAvatarSeries *
          _root_.PowerSeries.coeff (n - k) (d⁄dX PaperLib.PowerSeries.eisensteinAvatarLog)) =
      ∑ k ∈ Finset.range (n + 1),
        _root_.PowerSeries.coeff k PaperLib.PowerSeries.eisensteinAvatarSeries *
          (((n - k + 1 : ℕ) : ℚ) •
            _root_.PowerSeries.coeff (n - k + 1) PaperLib.PowerSeries.eisensteinAvatarLog) :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [_root_.PowerSeries.coeff_derivative, Nat.cast_smul_eq_nsmul]; simp [mul_comm]
  rw [hsum, show _root_.PowerSeries.coeff (n + 1) PaperLib.PowerSeries.eisensteinAvatarSeries *
      ((n : MvPolynomial ℕ ℚ) + 1) =
    ((n + 1 : ℕ) : ℚ) •
      _root_.PowerSeries.coeff (n + 1) PaperLib.PowerSeries.eisensteinAvatarSeries by
      rw [Algebra.smul_def, mul_comm]; congr 1; push_cast; rfl] at h
  have hmul := congrArg ((1 / ((n + 1 : ℕ) : ℚ)) • ·) h
  rwa [smul_smul, one_div_mul_cancel (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0), one_smul] at hmul

private lemma coeff_two_eisensteinAvatarSeries :
    _root_.PowerSeries.coeff 2 PaperLib.PowerSeries.eisensteinAvatarSeries =
      (1 / 24 : ℚ) • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) := by
  have hc1 := PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one 0
  rw [coeff_succ_eisensteinAvatarSeries 1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff,
    PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries, hc1, zero_mul, add_zero, one_mul,
    PaperLib.PowerSeries.coeff_eisensteinAvatarLog]
  norm_num; rw [smul_smul, smul_smul]; norm_num

private lemma coeff_four_eisensteinAvatarSeries :
    _root_.PowerSeries.coeff 4 PaperLib.PowerSeries.eisensteinAvatarSeries =
      (1 / 1152 : ℚ) • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) ^ 2 -
        (1 / 2880 : ℚ) • (MvPolynomial.X 2 : MvPolynomial ℕ ℚ) := by
  have hc1 := PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one 0
  have hc3 := PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one 1
  rw [coeff_succ_eisensteinAvatarSeries 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    _root_.PowerSeries.coeff_zero_eq_constantCoeff,
    PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries, hc1,
      coeff_two_eisensteinAvatarSeries,
    hc3, zero_mul, add_zero, one_mul, PaperLib.PowerSeries.coeff_eisensteinAvatarLog,
    show Even 4 by decide, show Even 2 by decide, ↓reduceIte]
  norm_num; simp only [smul_smul, ← sq]; norm_num; abel

/-- Explicit formula `U_0 = 1`. -/
@[simp]
theorem eisensteinAvatar_zero : eisensteinAvatar 0 = 1 := by
  rw [eisensteinAvatar_def, mul_zero, _root_.PowerSeries.coeff_zero_eq_constantCoeff,
    PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries]; norm_num

/-- Explicit formula `U_2 = E_2` (`MvPolynomial.X 1`). -/
@[simp]
theorem eisensteinAvatar_one : eisensteinAvatar 1 = MvPolynomial.X 1 := by
  rw [eisensteinAvatar_def, coeff_two_eisensteinAvatarSeries, smul_smul]; norm_num

/-- Explicit formula `U_4 = (5 / 3) E_2² - (2 / 3) E_4`. -/
theorem eisensteinAvatar_two :
    eisensteinAvatar 2 =
      (5 / 3 : ℚ) • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) ^ 2 -
        (2 / 3 : ℚ) • (MvPolynomial.X 2 : MvPolynomial ℕ ℚ) := by
  rw [eisensteinAvatar_def, coeff_four_eisensteinAvatarSeries, smul_sub, smul_smul, smul_smul]
  norm_num

/-- Explicit formula `U_6 = (35 / 9) E_2³ - (42 / 9) E_2 E_4 + (16 / 9) E_6`. -/
theorem eisensteinAvatar_three :
    eisensteinAvatar 3 =
      (35 / 9 : ℚ) • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) ^ 3 -
        (42 / 9 : ℚ) • ((MvPolynomial.X 1 : MvPolynomial ℕ ℚ) * MvPolynomial.X 2) +
        (16 / 9 : ℚ) • (MvPolynomial.X 3 : MvPolynomial ℕ ℚ) := by
  have hc6 : _root_.PowerSeries.coeff 6 PaperLib.PowerSeries.eisensteinAvatarSeries =
      (1 / 82944 : ℚ) • (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) ^ 3 -
        (1 / 69120 : ℚ) • ((MvPolynomial.X 1 : MvPolynomial ℕ ℚ) * MvPolynomial.X 2) +
        (1 / 181440 : ℚ) • (MvPolynomial.X 3 : MvPolynomial ℕ ℚ) := by
    rw [coeff_succ_eisensteinAvatarSeries 5]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff,
      PaperLib.PowerSeries.constantCoeff_eisensteinAvatarSeries,
      PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one 0,
      coeff_two_eisensteinAvatarSeries,
      PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one 1,
      coeff_four_eisensteinAvatarSeries,
      PaperLib.PowerSeries.coeff_eisensteinAvatarSeries_two_mul_add_one 2, zero_mul, add_zero,
      one_mul, PaperLib.PowerSeries.coeff_eisensteinAvatarLog, show Even 6 by decide,
      show Even 4 by decide, show Even 2 by decide, ↓reduceIte]
    norm_num
    simp only [sub_mul, smul_sub, smul_mul_assoc, smul_smul,
      show (MvPolynomial.X 1 : MvPolynomial ℕ ℚ) ^ 2 * MvPolynomial.X 1 = MvPolynomial.X 1 ^ 3 by
        ring,
      show (MvPolynomial.X 2 : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 =
        MvPolynomial.X 1 * MvPolynomial.X 2 by ring]
    norm_num; module
  rw [eisensteinAvatar_def, hc6, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]; norm_num

end EisensteinAvatars

section NonVacuity

/-- The avatar `U_2 = E_2` has variable support `{1}`. -/
theorem vars_eisensteinAvatar_one : (eisensteinAvatar 1).vars = {1} := by
  rw [eisensteinAvatar_one, MvPolynomial.vars_X]

end NonVacuity

end PaperLib.FelPolynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-! ### Ramanujan Identities for `U_2(q)`, `U_4(q)`, and `U_6(q)` -/

section RamanujanUIdentities

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Ramanujan's classical identity `U_2(q) = E_2(q)`. -/
theorem ramanujanUSeries_one_eq_eisensteinSeriesQ :
    ramanujanUSeries R 1 = eisensteinSeriesQ R 1 := by
  simpa [PaperLib.FelPolynomial.eisensteinAvatar_one,
    PaperLib.FelPolynomial.qEvalAlgHom_X_of_pos R one_pos] using
    (PaperLib.FelPolynomial.qEvalAlgHom_eisensteinAvatar R 1).symm

/-- Ramanujan's classical identity `U_4(q) = (5 / 3) E_2(q)² - (2 / 3) E_4(q)`. -/
theorem ramanujanUSeries_two_eq_eisensteinSeriesQ :
    ramanujanUSeries R 2 =
      C (algebraMap ℚ R (5 / 3)) * eisensteinSeriesQ R 1 ^ 2 -
        C (algebraMap ℚ R (2 / 3)) * eisensteinSeriesQ R 2 := by
  simpa [PaperLib.FelPolynomial.eisensteinAvatar_two,
    PaperLib.FelPolynomial.qEvalAlgHom_X_of_pos R (m := 1) one_pos,
    PaperLib.FelPolynomial.qEvalAlgHom_X_of_pos R (m := 2) two_pos,
    PaperLib.FelPolynomial.rat_smul_eq_C_mul] using
    (PaperLib.FelPolynomial.qEvalAlgHom_eisensteinAvatar R 2).symm

/-- Ramanujan's classical identity
`U_6(q) = (35 / 9) E_2(q)³ - (42 / 9) E_2(q) E_4(q) + (16 / 9) E_6(q)`. -/
theorem ramanujanUSeries_three_eq_eisensteinSeriesQ :
    ramanujanUSeries R 3 =
      C (algebraMap ℚ R (35 / 9)) * eisensteinSeriesQ R 1 ^ 3 -
        C (algebraMap ℚ R (42 / 9)) * (eisensteinSeriesQ R 1 * eisensteinSeriesQ R 2) +
        C (algebraMap ℚ R (16 / 9)) * eisensteinSeriesQ R 3 := by
  simpa [PaperLib.FelPolynomial.eisensteinAvatar_three,
    PaperLib.FelPolynomial.qEvalAlgHom_X_of_pos R (m := 1) one_pos,
    PaperLib.FelPolynomial.qEvalAlgHom_X_of_pos R (m := 2) two_pos,
    PaperLib.FelPolynomial.qEvalAlgHom_X_of_pos R (m := 3) (by decide),
    PaperLib.FelPolynomial.rat_smul_eq_C_mul] using
    (PaperLib.FelPolynomial.qEvalAlgHom_eisensteinAvatar R 3).symm

end RamanujanUIdentities

section NonVacuity

/-- Over any nontrivial commutative ring `R`, `U_2(q) ≠ 0`
(since it has constant coefficient `1`). -/
theorem ramanujanUSeries_one_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ramanujanUSeries R 1 ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

end NonVacuity

end PaperLib.PowerSeries
