module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.Algebra.Polynomial.HasseDeriv
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Grid
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Extended Schwartz–Zippel Multiplicity Bounds, Prescribed-Order Interpolation, and Line Slices

This module develops multiplicity-sensitive polynomial vanishing bounds, prescribed-multiplicity
polynomial interpolation, homogeneous top-degree Hasse derivative commutation, and affine-line
restriction order bounds over arbitrary fields and integral domains (independent of
characteristic), extending `TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic`,
`TauCeti.RingTheory.MvPolynomial.OrderAt`, `TauCeti.RingTheory.MvPolynomial.HasseDeriv.Grid`,
`TauCeti.RingTheory.MvPolynomial.DirectionalOrder`, and `TauCeti.RingTheory.MvPolynomial.Finrank`:

1. **Univariate Taylor-order, Hasse-derivative, and coordinate-embedding bridge**: identifies
   `(p : PowerSeries R).order` with `p.trailingDegree`, characterizes
   `(n : ℕ∞) ≤ (p.taylor a : PowerSeries R).order` via Hasse derivatives over any semiring,
   equates `(p.taylor a : PowerSeries R).order` and `(p.taylor a).trailingDegree` with
   `(p.rootMultiplicity a : ℕ∞)` for `p ≠ 0` over commutative rings, and bridges coordinate
   embeddings `p.toMvPolynomial i` to `MvPolynomial.orderAt`.
2. **Extended Schwartz–Zippel lemma with Hasse multiplicity**: proves the
   Dvir–Kopparty–Saraf–Sudan bound `∑ a ∈ U^σ, f.orderAt a ≤ f.totalDegree * U.card ^ (card σ - 1)`
   for nonzero `f : MvPolynomial σ R` over an integral domain `R` without `[DecidableEq R]`.
3. **Multi-index dimension count and prescribed-multiplicity interpolation**: proves
   `Nat.card {α : Fin n →₀ ℕ // α.degree < M} = (M + n - 1).choose n` (`1 ≤ n`) and constructs
   nonzero polynomials of degree `≤ d` with prescribed orders `N x` across `S : Finset (σ → F)`
   whenever `∑ x ∈ S, (N x + card σ - 1).choose (card σ) < (d + card σ).choose (card σ)`.
4. **Homogeneous Hasse derivatives and affine-line restrictions**: commutes `homogeneousComponent`
   with `hasseDeriv α` under `α.degree ≤ d`, defines the affine-line restriction `R`-algebra
   homomorphism `lineRestriction a b`, identifies top coefficients with homogeneous evaluations at
   `b`, and bounds `Q.orderAt (a + t • b)` by `(lineRestriction a b Q).rootMultiplicity t`.
5. **Tightness, positive-characteristic, and degree-guard sharpness witnesses**: provides exact
   equality witnesses over `ℚ` and `ZMod 2` (including `(X 0 + X 1) ^ 2` in characteristic `2`),
   prescribed-order interpolation on `(ZMod 2)^2`, and sharpness of `α.degree ≤ d`.

## Main declarations

* `Polynomial.order_coe_eq_trailingDegree`, `Polynomial.order_coe_taylor_eq_trailingDegree_taylor`,
  `Polynomial.le_order_coe_taylor_iff_forall_eval_hasseDeriv_eq_zero`,
  `Polynomial.le_trailingDegree_taylor_iff_forall_eval_hasseDeriv_eq_zero`,
  `Polynomial.trailingDegree_taylor`, `Polynomial.order_coe_taylor`,
  `Polynomial.toNat_order_coe_taylor`: univariate Taylor-order and root-multiplicity bridge.
* `MvPolynomial.taylor_toMvPolynomial`, `MvPolynomial.orderAt_toMvPolynomial`,
  `MvPolynomial.orderAt_toMvPolynomial_eq_rootMultiplicity`,
  `MvPolynomial.toNat_orderAt_toMvPolynomial`: univariate-to-multivariate coordinate order bridge.
* `MvPolynomial.sum_toNat_orderAt_fin_le_totalDegree_mul_pow`,
  `MvPolynomial.sum_orderAt_fin_le_totalDegree_mul_pow`,
  `MvPolynomial.sum_toNat_orderAt_le_totalDegree_mul_pow`,
  `MvPolynomial.sum_orderAt_le_totalDegree_mul_pow`,
  `MvPolynomial.sum_univ_toNat_orderAt_le_totalDegree_mul_pow`,
  `MvPolynomial.sum_univ_orderAt_le_totalDegree_mul_pow`: extended Schwartz–Zippel lemma.
* `MvPolynomial.natCard_degree_le`, `MvPolynomial.natCard_degree_lt`,
  `MvPolynomial.natCard_fin_degree_lt`,
  `MvPolynomial.exists_ne_zero_totalDegree_le_orderAt`,
  `MvPolynomial.exists_ne_zero_totalDegree_le_orderAt_fin`,
  `MvPolynomial.exists_ne_zero_totalDegree_le_forall_orderAt`,
  `MvPolynomial.exists_ne_zero_totalDegree_le_forall_orderAt_fin`: prescribed-order interpolation.
* `MvPolynomial.homogeneousComponent_hasseDeriv`, `MvPolynomial.lineRestriction`,
  `MvPolynomial.lineRestriction_def`, `MvPolynomial.eval_lineRestriction`,
  `MvPolynomial.coeff_lineRestriction`, `MvPolynomial.taylor_lineRestriction`,
  `MvPolynomial.natDegree_lineRestriction_le`,
  `MvPolynomial.coeff_lineRestriction_eq_eval_homogeneousComponent`,
  `MvPolynomial.coeff_lineRestriction_totalDegree`,
  `MvPolynomial.orderAt_add_smul_le_trailingDegree_taylor_lineRestriction`,
  `MvPolynomial.orderAt_add_smul_le_rootMultiplicity_lineRestriction`,
  `MvPolynomial.toNat_orderAt_add_smul_le_rootMultiplicity_lineRestriction`,
  `MvPolynomial.sum_toNat_orderAt_add_smul_le_totalDegree`,
  `MvPolynomial.sum_orderAt_add_smul_le_totalDegree`,
  `MvPolynomial.lineRestriction_eq_zero_of_totalDegree_lt_sum_orderAt`: homogeneous Hasse
  derivatives and affine-line restriction vanishing bounds.
* `MvPolynomial.sum_toNat_orderAt_fin_eq_X_zero_sq_rat`,
  `MvPolynomial.sum_toNat_orderAt_fin_eq_add_sq_zmod_two`,
  `MvPolynomial.exists_ne_zero_totalDegree_le_orderAt_zmod_two_witness`,
  `MvPolynomial.homogeneousComponent_hasseDeriv_lt_counterexample`: sharpness witnesses.

## References

* Manik Dhar, Zeev Dvir, Ben Lund, *Simple proofs for Furstenberg sets over finite fields*,
  arXiv:1909.03180 (2019) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Univariate Taylor-order, Hasse-derivative, and coordinate-embedding bridge -/

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- The formal power series order of a univariate polynomial `p` coerced into `PowerSeries R`
equals its polynomial trailing degree `p.trailingDegree`. -/
theorem order_coe_eq_trailingDegree (p : R[X]) :
    (p : PowerSeries R).order = p.trailingDegree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [trailingDegree_eq_natTrailingDegree hp, PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa only [coeff_coe] using coeff_natTrailingDegree_ne_zero.mpr hp
    · simpa only [coeff_coe] using coeff_eq_zero_of_lt_natTrailingDegree hi

/-- For any univariate polynomial `p : R[X]` and basepoint `a : R`, the formal power series order
of `p.taylor a` equals `(p.taylor a).trailingDegree`. -/
theorem order_coe_taylor_eq_trailingDegree_taylor (p : R[X]) (a : R) :
    (p.taylor a : PowerSeries R).order = (p.taylor a).trailingDegree :=
  order_coe_eq_trailingDegree (p.taylor a)

/-- Over any semiring `R`, the formal power series order of `p.taylor a` is at least `n` if and
only if every Hasse derivative of `p` of order `< n` vanishes at `a`. -/
theorem le_order_coe_taylor_iff_forall_eval_hasseDeriv_eq_zero (p : R[X]) (a : R) (n : ℕ) :
    (n : ℕ∞) ≤ (p.taylor a : PowerSeries R).order ↔
      ∀ k < n, (hasseDeriv k p).eval a = 0 := by
  simp only [PowerSeries.nat_le_order_iff, coeff_coe, taylor_coeff]

/-- Over any semiring `R`, the trailing degree of `p.taylor a` is at least `n` if and only if
every Hasse derivative of `p` of order `< n` vanishes at `a`. -/
theorem le_trailingDegree_taylor_iff_forall_eval_hasseDeriv_eq_zero (p : R[X]) (a : R) (n : ℕ) :
    (n : ℕ∞) ≤ (p.taylor a).trailingDegree ↔
      ∀ k < n, (hasseDeriv k p).eval a = 0 := by
  rw [← order_coe_taylor_eq_trailingDegree_taylor,
    le_order_coe_taylor_iff_forall_eval_hasseDeriv_eq_zero]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, for any nonzero polynomial `p : R[X]` and `a : R`, the trailing
degree of `p.taylor a` equals `(p.rootMultiplicity a : ℕ∞)`. -/
theorem trailingDegree_taylor {p : R[X]} (hp : p ≠ 0) (a : R) :
    (p.taylor a).trailingDegree = (p.rootMultiplicity a : ℕ∞) := by
  rw [trailingDegree_eq_natTrailingDegree ((taylor_eq_zero a p).not.mpr hp),
    natTrailingDegree_taylor]

/-- Over a commutative ring `R`, for any nonzero polynomial `p : R[X]` and `a : R`, the formal
power series order `(p.taylor a : PowerSeries R).order` equals `(p.rootMultiplicity a : ℕ∞)`. -/
theorem order_coe_taylor {p : R[X]} (hp : p ≠ 0) (a : R) :
    (p.taylor a : PowerSeries R).order = (p.rootMultiplicity a : ℕ∞) := by
  rw [order_coe_taylor_eq_trailingDegree_taylor, trailingDegree_taylor hp]

/-- Over a commutative ring `R`, the natural-number truncation
`(p.taylor a : PowerSeries R).order.toNat` agrees with `p.rootMultiplicity a` for every polynomial
`p` (including `p = 0`). -/
theorem toNat_order_coe_taylor (p : R[X]) (a : R) :
    (p.taylor a : PowerSeries R).order.toNat = p.rootMultiplicity a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [order_coe_taylor hp, ENat.toNat_natCast]

end CommRing

end Polynomial

namespace MvPolynomial

section ToMvPolynomialOrder

variable {σ R : Type*}

/-- Multivariate Taylor shift of a single-variable polynomial `p.toMvPolynomial i` at `a : σ → R`
coincides with `(p.taylor (a i)).toMvPolynomial i`. -/
theorem taylor_toMvPolynomial [CommSemiring R] (a : σ → R) (i : σ) (p : Polynomial R) :
    taylor a (p.toMvPolynomial i) = (p.taylor (a i)).toMvPolynomial i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp [Polynomial.toMvPolynomial, taylor_apply, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Placing a univariate polynomial `p` in coordinate `i` yields multivariate vanishing order at
`a : σ → R` equal to `(p.taylor (a i)).trailingDegree`. -/
theorem orderAt_toMvPolynomial [CommSemiring R] (a : σ → R) (i : σ) (p : Polynomial R) :
    (p.toMvPolynomial i).orderAt a = (p.taylor (a i)).trailingDegree := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [le_orderAt_iff, Polynomial.le_trailingDegree_taylor_iff_forall_eval_hasseDeriv_eq_zero]
  constructor
  · intro h k hk
    have hsingle := h (Finsupp.single i k) (by simpa using hk)
    rwa [coeff_taylor, hasseDeriv_single_toMvPolynomial, eval_toMvPolynomial] at hsingle
  · intro h d hd
    rw [coeff_taylor]
    by_cases hsupp : ∃ j, i ≠ j ∧ d j ≠ 0
    · obtain ⟨j, hij, hdj⟩ := hsupp
      rw [hasseDeriv_toMvPolynomial_eq_zero hij hdj, map_zero]
    · push Not at hsupp
      have hd_eq : d = Finsupp.single i (d i) := by
        ext j
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij.symm, hsupp j hij]
      have hdeg : d.degree = d i := by
        conv_lhs => rw [hd_eq]
        exact Finsupp.degree_single i (d i)
      have hdi : d i < n := hdeg ▸ (ENat.natCast_lt_natCast.mp hd)
      rw [hd_eq, hasseDeriv_single_toMvPolynomial, eval_toMvPolynomial]
      exact h (d i) hdi

/-- Over a commutative ring `R`, for any nonzero univariate polynomial `p : Polynomial R`, the
vanishing order of `p.toMvPolynomial i` at `a : σ → R` equals `(p.rootMultiplicity (a i) : ℕ∞)`. -/
theorem orderAt_toMvPolynomial_eq_rootMultiplicity [CommRing R] {p : Polynomial R} (hp : p ≠ 0)
    (a : σ → R) (i : σ) :
    (p.toMvPolynomial i).orderAt a = (p.rootMultiplicity (a i) : ℕ∞) := by
  rw [orderAt_toMvPolynomial, Polynomial.trailingDegree_taylor hp]

/-- Over a commutative ring `R`, `((p.toMvPolynomial i).orderAt a).toNat = p.rootMultiplicity (a i)`
for every univariate polynomial `p` (including `p = 0`). -/
theorem toNat_orderAt_toMvPolynomial [CommRing R] (a : σ → R) (i : σ) (p : Polynomial R) :
    ((p.toMvPolynomial i).orderAt a).toNat = p.rootMultiplicity (a i) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [orderAt_toMvPolynomial_eq_rootMultiplicity hp, ENat.toNat_natCast]

end ToMvPolynomialOrder

/-! ### 2. Extended Schwartz–Zippel lemma with Hasse multiplicity -/

section SchwartzZippelHelpers

/-- Splitting a sum over `Fintype.piFinset (fun _ : Fin (n + 1) ↦ U)` into an outer sum over
`y ∈ U^n` and an inner sum over `a₀ ∈ U`, without any `DecidableEq` assumption. -/
private lemma sum_piFinset_fin_succ {R M : Type*} [AddCommMonoid M] (n : ℕ) (U : Finset R)
    (g : (Fin (n + 1) → R) → M) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ U), g a =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ U), ∑ a₀ ∈ U, g (Fin.cons a₀ y) := by
  rw [← Finset.sum_product_right (s := U) (t := Fintype.piFinset fun _ : Fin n ↦ U)
    (f := fun p ↦ g (Fin.cons p.1 p.2))]
  refine Finset.sum_nbij' (fun a ↦ (a 0, Fin.tail a)) (fun p ↦ Fin.cons p.1 p.2)
    (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun a _ ↦ Fin.cons_self_tail a)
    (fun p _ ↦ by simp) (fun a _ ↦ by rw [Fin.cons_self_tail])
  · rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨Fintype.mem_piFinset.mp ha 0, fun i ↦ Fintype.mem_piFinset.mp ha i.succ⟩
  · rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    exact Fin.cases hp.1 hp.2

/-- Viewing `f : MvPolynomial (Fin (n + 1)) R` as a polynomial `q = finSuccEquiv R n f` in `X₀`,
its `X₀`-degree plus the total degree of its nonzero `X₀`-leading coefficient never exceeds
`f.totalDegree`. -/
private lemma natDegree_add_totalDegree_leadingCoeff_finSuccEquiv_le {R : Type*} [CommSemiring R]
    {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0) :
    (finSuccEquiv R n f).natDegree + (finSuccEquiv R n f).leadingCoeff.totalDegree ≤
      f.totalDegree := by
  set q := finSuccEquiv R n f
  have hq : q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf
  have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  obtain ⟨s, hs, hsup⟩ :=
    Finset.exists_mem_eq_sup _ (support_nonempty.mpr hlead) fun m ↦ m.sum fun _ e ↦ e
  have hs_mem : Finsupp.cons q.natDegree s ∈ f.support :=
    mem_support_coeff_finSuccEquiv.mp hs
  have hle : ((Finsupp.cons q.natDegree s).sum fun _ e ↦ e) ≤ f.totalDegree :=
    le_totalDegree hs_mem
  have hcons :
      ((Finsupp.cons q.natDegree s).sum fun _ e ↦ e) =
        q.natDegree + (s.sum fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_succ]
    simp
  rw [totalDegree, hsup, ← hcons]
  exact hle

/-- Applying `Polynomial.hasseDeriv k` to `finSuccEquiv R n (hasseDeriv (Finsupp.cons 0 β) f)`
recovers `finSuccEquiv R n (hasseDeriv (Finsupp.cons k β) f)`. -/
private lemma hasseDeriv_finSuccEquiv_hasseDeriv_cons_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (k : ℕ) (β : Fin n →₀ ℕ) (f : MvPolynomial (Fin (n + 1)) R) :
    Polynomial.hasseDeriv k (finSuccEquiv R n (hasseDeriv (Finsupp.cons 0 β) f)) =
      finSuccEquiv R n (hasseDeriv (Finsupp.cons k β) f) := by
  ext j m
  have hcoeff :
      (Polynomial.hasseDeriv k (finSuccEquiv R n (hasseDeriv (Finsupp.cons 0 β) f))).coeff j =
        (finSuccEquiv R n (hasseDeriv (Finsupp.cons k β) f)).coeff j := by
    rw [Polynomial.hasseDeriv_coeff, coeff_finSuccEquiv_hasseDeriv_cons,
      Polynomial.hasseDeriv_zero, LinearMap.id_apply, coeff_finSuccEquiv_hasseDeriv_cons,
      Polynomial.hasseDeriv_coeff, ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]
  exact congrArg (fun g ↦ g.coeff m) hcoeff

end SchwartzZippelHelpers

section SchwartzZippelMultiplicity

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Fiber inequality for the inductive step of the extended Schwartz–Zippel lemma: for a nonzero
`f : MvPolynomial (Fin (n + 1)) R`, every base point `y : Fin n → R`, and every `U : Finset R`,
the sum of `(f.orderAt (Fin.cons a₀ y)).toNat` over `a₀ ∈ U` is at most
`U.card * (f_t.orderAt y).toNat + t`, where `q = finSuccEquiv R n f`, `t = q.natDegree`, and
`f_t = q.leadingCoeff`. -/
private lemma sum_toNat_orderAt_cons_le {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0)
    (U : Finset R) (y : Fin n → R) :
    ∑ a₀ ∈ U, (f.orderAt (Fin.cons a₀ y)).toNat ≤
      U.card * ((finSuccEquiv R n f).leadingCoeff.orderAt y).toNat +
        (finSuccEquiv R n f).natDegree := by
  set q := finSuccEquiv R n f
  have hq : q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf
  set t := q.natDegree
  set f_t := q.leadingCoeff
  have hf_t : f_t ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  set m_y := (f_t.orderAt y).toNat
  have hm_y_coe : f_t.orderAt y = (m_y : ℕ∞) :=
    (ENat.natCast_toNat (orderAt_eq_top_iff.not.mpr hf_t)).symm
  obtain ⟨⟨β, hβ_taylor, hβ_deg⟩, _⟩ := orderAt_eq_coe_iff.mp hm_y_coe
  have hβ_eval : eval y (hasseDeriv β f_t) ≠ 0 := by rwa [coeff_taylor] at hβ_taylor
  set P_β := finSuccEquiv R n (hasseDeriv (Finsupp.cons 0 β) f)
  set h_y : Polynomial R := P_β.map (eval y)
  have hh_coeff (i : ℕ) : h_y.coeff i = eval y (hasseDeriv β (q.coeff i)) := by
    rw [Polynomial.coeff_map, coeff_finSuccEquiv_hasseDeriv_cons, Polynomial.hasseDeriv_zero,
      LinearMap.id_apply]
  have hh_top : h_y.coeff t ≠ 0 := by
    rw [hh_coeff, Polynomial.coeff_natDegree]
    exact hβ_eval
  have hh_ne : h_y ≠ 0 := fun h0 ↦ hh_top (by simp [h0])
  have hh_deg_le : h_y.natDegree ≤ t :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
      rw [hh_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, map_zero]
  have hh_eval_deriv (a₀ : R) (k : ℕ) :
      (Polynomial.hasseDeriv k h_y).eval a₀ =
        eval (Fin.cons a₀ y) (hasseDeriv (Finsupp.cons k β) f) := by
    have hmap : Polynomial.hasseDeriv k h_y = (Polynomial.hasseDeriv k P_β).map (eval y) :=
      Polynomial.hasseDeriv_map (eval y) k P_β
    rw [hmap, hasseDeriv_finSuccEquiv_hasseDeriv_cons_zero, ← eval_eq_eval_mv_eval']
  have hpoint (a₀ : R) :
      (f.orderAt (Fin.cons a₀ y)).toNat ≤ m_y + h_y.rootMultiplicity a₀ := by
    set M := (f.orderAt (Fin.cons a₀ y)).toNat
    have hM_coe : (M : ℕ∞) = f.orderAt (Fin.cons a₀ y) :=
      ENat.natCast_toNat (orderAt_eq_top_iff.not.mpr hf)
    suffices M - m_y ≤ h_y.rootMultiplicity a₀ by omega
    refine (Polynomial.le_rootMultiplicity_iff_forall_eval_hasseDeriv_eq_zero hh_ne).mpr
      fun k hk ↦ ?_
    rw [hh_eval_deriv, ← coeff_taylor]
    refine le_orderAt_iff.mp hM_coe.le (Finsupp.cons k β) ?_
    have hdeg_cons : (Finsupp.cons k β).degree = k + m_y := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      simp [← Finsupp.degree_eq_sum, hβ_deg]
    exact ENat.natCast_lt_natCast.mpr (by omega)
  calc
    ∑ a₀ ∈ U, (f.orderAt (Fin.cons a₀ y)).toNat
      ≤ ∑ a₀ ∈ U, (m_y + h_y.rootMultiplicity a₀) :=
        Finset.sum_le_sum fun a₀ _ ↦ hpoint a₀
    _ = U.card * m_y + ∑ a₀ ∈ U, h_y.rootMultiplicity a₀ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ U.card * m_y + h_y.natDegree :=
        Nat.add_le_add_left (Polynomial.sum_rootMultiplicity_le_natDegree h_y U) _
    _ ≤ U.card * m_y + t := Nat.add_le_add_left hh_deg_le _

/-- **Extended Schwartz–Zippel lemma with Hasse multiplicity (`Fin n`, natural-number form)**
(Dvir–Kopparty–Saraf–Sudan, 2013): over an integral domain `R`, for any nonzero polynomial
`f : MvPolynomial (Fin n) R` and any finite set `U : Finset R`,
`∑ a ∈ U^n, (f.orderAt a).toNat ≤ f.totalDegree * U.card ^ (n - 1)`. -/
theorem sum_toNat_orderAt_fin_le_totalDegree_mul_pow :
    ∀ {n : ℕ} {f : MvPolynomial (Fin n) R} (_ : f ≠ 0) (U : Finset R),
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n ↦ U), (f.orderAt a).toNat ≤
        f.totalDegree * U.card ^ (n - 1)
  | 0, f, hf, U => by
    have hc : f.coeff 0 ≠ 0 := by
      intro hc0
      apply hf
      rw [eq_C_of_isEmpty f, hc0, map_zero]
    have hzero (a : Fin 0 → R) : (f.orderAt a).toNat = 0 := by
      have ho : f.orderAt a = 0 := by
        rw [eq_C_of_isEmpty f]
        exact orderAt_C_of_ne_zero hc a
      simp [ho]
    simp [hzero]
  | n + 1, f, hf, U => by
    set q := finSuccEquiv R n f
    have hq : q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf
    set t := q.natDegree
    set f_t := q.leadingCoeff
    have hf_t : f_t ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hdeg : t + f_t.totalDegree ≤ f.totalDegree :=
      natDegree_add_totalDegree_leadingCoeff_finSuccEquiv_le hf
    have hcard_pi : (Fintype.piFinset (fun _ : Fin n ↦ U)).card = U.card ^ n := by
      simp [Fintype.card_piFinset]
    have hpow_ih :
        U.card * (f_t.totalDegree * U.card ^ (n - 1)) = f_t.totalDegree * U.card ^ n := by
      rcases n with _ | m
      · have hdeg0 : f_t.totalDegree = 0 := by
          rw [eq_C_of_isEmpty f_t, totalDegree_C]
        simp [hdeg0]
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [Nat.add_sub_cancel, sum_piFinset_fin_succ]
    calc
      ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ U),
          ∑ a₀ ∈ U, (f.orderAt (Fin.cons a₀ y)).toNat
        ≤ ∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ U),
            (U.card * (f_t.orderAt y).toNat + t) :=
          Finset.sum_le_sum fun y _ ↦ sum_toNat_orderAt_cons_le hf U y
      _ = U.card * (∑ y ∈ Fintype.piFinset (fun _ : Fin n ↦ U), (f_t.orderAt y).toNat) +
            t * U.card ^ n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_pi, smul_eq_mul]
          ring
      _ ≤ U.card * (f_t.totalDegree * U.card ^ (n - 1)) + t * U.card ^ n :=
          Nat.add_le_add_right
            (Nat.mul_le_mul_left U.card (sum_toNat_orderAt_fin_le_totalDegree_mul_pow hf_t U)) _
      _ = (t + f_t.totalDegree) * U.card ^ n := by
          rw [hpow_ih]
          ring
      _ ≤ f.totalDegree * U.card ^ n :=
          Nat.mul_le_mul_right _ hdeg

/-- **Extended Schwartz–Zippel lemma with Hasse multiplicity (`Fin n`, `ℕ∞` form)**
(Dvir–Kopparty–Saraf–Sudan, 2013): over an integral domain `R`, for any nonzero polynomial
`f : MvPolynomial (Fin n) R` and any finite set `U : Finset R`,
`∑ a ∈ U^n, f.orderAt a ≤ (f.totalDegree * U.card ^ (n - 1) : ℕ∞)`. -/
theorem sum_orderAt_fin_le_totalDegree_mul_pow {n : ℕ} {f : MvPolynomial (Fin n) R} (hf : f ≠ 0)
    (U : Finset R) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin n ↦ U), f.orderAt a ≤
      (f.totalDegree * U.card ^ (n - 1) : ℕ∞) := by
  have hcoe :
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n ↦ U), f.orderAt a =
        ((∑ a ∈ Fintype.piFinset (fun _ : Fin n ↦ U), (f.orderAt a).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      (ENat.natCast_toNat (orderAt_eq_top_iff.not.mpr hf)).symm
  rw [hcoe]
  exact_mod_cast sum_toNat_orderAt_fin_le_totalDegree_mul_pow hf U

/-- **Extended Schwartz–Zippel lemma with Hasse multiplicity (arbitrary `[Fintype σ]`, natural
number form)**: over an integral domain `R`, for any finite variable type `σ`, nonzero
`f : MvPolynomial σ R`, and `U : Finset R`,
`∑ a ∈ U^σ, (f.orderAt a).toNat ≤ f.totalDegree * U.card ^ (Fintype.card σ - 1)`. -/
theorem sum_toNat_orderAt_le_totalDegree_mul_pow {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ≠ 0) (U : Finset R) :
    ∑ a ∈ Fintype.piFinset (fun _ : σ ↦ U), (f.orderAt a).toNat ≤
      f.totalDegree * U.card ^ (Fintype.card σ - 1) := by
  obtain ⟨e⟩ := Trunc.exists_rep (Fintype.truncEquivFin σ)
  set g : MvPolynomial (Fin (Fintype.card σ)) R := rename e f
  have hg : g ≠ 0 := by
    simpa only [g, ← renameEquiv_apply, EmbeddingLike.map_ne_zero_iff] using hf
  have hdeg : g.totalDegree = f.totalDegree := by
    simpa only [g, ← renameEquiv_apply] using totalDegree_renameEquiv e f
  have hsum :
      ∑ a ∈ Fintype.piFinset (fun _ : σ ↦ U), (f.orderAt a).toNat =
        ∑ b ∈ Fintype.piFinset (fun _ : Fin (Fintype.card σ) ↦ U), (g.orderAt b).toNat := by
    refine Finset.sum_nbij' (fun a : σ → R ↦ a ∘ e.symm)
      (fun b : Fin (Fintype.card σ) → R ↦ b ∘ e)
      (fun a ha ↦ Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp ha (e.symm j))
      (fun b hb ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hb (e i))
      ?_ ?_ ?_
    · intro a _; ext i; simp
    · intro b _; ext j; simp
    · intro a _
      rw [orderAt_rename e.injective f (a ∘ e.symm)]
      congr 2; ext i; simp
  rw [hsum, ← hdeg]
  exact sum_toNat_orderAt_fin_le_totalDegree_mul_pow hg U

/-- **Extended Schwartz–Zippel lemma with Hasse multiplicity (arbitrary `[Fintype σ]`, `ℕ∞`
form)**: over an integral domain `R`, for any finite variable type `σ`, nonzero
`f : MvPolynomial σ R`, and `U : Finset R`,
`∑ a ∈ U^σ, f.orderAt a ≤ (f.totalDegree * U.card ^ (Fintype.card σ - 1) : ℕ∞)`. -/
theorem sum_orderAt_le_totalDegree_mul_pow {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ≠ 0) (U : Finset R) :
    ∑ a ∈ Fintype.piFinset (fun _ : σ ↦ U), f.orderAt a ≤
      (f.totalDegree * U.card ^ (Fintype.card σ - 1) : ℕ∞) := by
  have hcoe :
      ∑ a ∈ Fintype.piFinset (fun _ : σ ↦ U), f.orderAt a =
        ((∑ a ∈ Fintype.piFinset (fun _ : σ ↦ U), (f.orderAt a).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ ↦
      (ENat.natCast_toNat (orderAt_eq_top_iff.not.mpr hf)).symm
  rw [hcoe]
  exact_mod_cast sum_toNat_orderAt_le_totalDegree_mul_pow hf U

/-- Full-space specialization of the extended Schwartz–Zippel lemma (natural-number form) over a
finite integral domain `R`, requiring no `DecidableEq R` assumption. -/
theorem sum_univ_toNat_orderAt_le_totalDegree_mul_pow {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype R] {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∑ a : σ → R, (f.orderAt a).toNat ≤
      f.totalDegree * Fintype.card R ^ (Fintype.card σ - 1) := by
  have huniv : (Finset.univ : Finset (σ → R)) =
      Fintype.piFinset (fun _ : σ ↦ (Finset.univ : Finset R)) := by ext a; simp
  rw [huniv]
  simpa using sum_toNat_orderAt_le_totalDegree_mul_pow hf (Finset.univ : Finset R)

/-- Full-space specialization of the extended Schwartz–Zippel lemma (`ℕ∞` form) over a finite
integral domain `R`, requiring no `DecidableEq R` assumption. -/
theorem sum_univ_orderAt_le_totalDegree_mul_pow {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype R] {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∑ a : σ → R, f.orderAt a ≤
      (f.totalDegree * Fintype.card R ^ (Fintype.card σ - 1) : ℕ∞) := by
  have huniv : (Finset.univ : Finset (σ → R)) =
      Fintype.piFinset (fun _ : σ ↦ (Finset.univ : Finset R)) := by ext a; simp
  rw [huniv]
  simpa using sum_orderAt_le_totalDegree_mul_pow hf (Finset.univ : Finset R)

end SchwartzZippelMultiplicity

/-! ### 3. Multi-index counts and prescribed-multiplicity polynomial interpolation -/

section Interpolation

private theorem finite_finsupp_degree_lt {σ : Type*} [Finite σ] (n : ℕ) :
    Finite {s : σ →₀ ℕ // s.degree < n} :=
  Finite.of_injective
    (fun s : {s : σ →₀ ℕ // s.degree < n} ↦ (⟨s.val, s.property.le⟩ : {s : σ →₀ ℕ // s.degree ≤ n}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Over any finite variable type `σ`, the number of multi-indices `α : σ →₀ ℕ` of total degree at
most `d` is `(d + Fintype.card σ).choose (Fintype.card σ)`. -/
theorem natCard_degree_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Nat.card {α : σ →₀ ℕ // α.degree ≤ d} =
      (d + Fintype.card σ).choose (Fintype.card σ) := by
  rw [← Module.finrank_eq_nat_card_basis (basisRestrictTotalDegree σ ℚ d)]
  exact TauCeti.finrank_restrictTotalDegree σ ℚ d

/-- Over a nonempty finite variable type `σ`, the number of multi-indices `α : σ →₀ ℕ` of total
degree strictly below `M` is `(M + Fintype.card σ - 1).choose (Fintype.card σ)`. -/
theorem natCard_degree_lt (σ : Type*) [Fintype σ] [Nonempty σ] (M : ℕ) :
    Nat.card {α : σ →₀ ℕ // α.degree < M} =
      (M + Fintype.card σ - 1).choose (Fintype.card σ) := by
  rcases M with _ | m
  · have hpos : 0 < Fintype.card σ := Fintype.card_pos
    have : IsEmpty {α : σ →₀ ℕ // α.degree < 0} := ⟨fun α ↦ Nat.not_lt_zero _ α.property⟩
    rw [Nat.card_of_isEmpty, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
  · have heq : m + 1 + Fintype.card σ - 1 = m + Fintype.card σ := by omega
    let e : {α : σ →₀ ℕ // α.degree < m + 1} ≃ {α : σ →₀ ℕ // α.degree ≤ m} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun α ↦ Nat.lt_succ_iff
    rw [Nat.card_congr e, natCard_degree_le, heq]

/-- For `1 ≤ n` and any `M : ℕ`, the number of multi-indices `α : Fin n →₀ ℕ` with `α.degree < M`
equals `(M + n - 1).choose n`. -/
theorem natCard_fin_degree_lt {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    Nat.card {α : Fin n →₀ ℕ // α.degree < M} = (M + n - 1).choose n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using natCard_degree_lt (Fin n) M

/-- **Prescribed-multiplicity polynomial interpolation (`[Fintype σ]`)**: over any field `F` and
nonempty finite variable type `σ`, if `S : Finset (σ → F)` and `N : (σ → F) → ℕ` satisfy
`∑ x ∈ S, (N x + Fintype.card σ - 1).choose (Fintype.card σ) <
(d + Fintype.card σ).choose (Fintype.card σ)`, then there exists a nonzero polynomial
`P : MvPolynomial σ F` of total degree `≤ d` with `(N x : ℕ∞) ≤ P.orderAt x` for all `x ∈ S`. -/
theorem exists_ne_zero_totalDegree_le_orderAt {σ F : Type*} [Field F] [Fintype σ] [Nonempty σ]
    {d : ℕ} (S : Finset (σ → F)) (N : (σ → F) → ℕ)
    (hcount :
      ∑ x ∈ S, (N x + Fintype.card σ - 1).choose (Fintype.card σ) <
        (d + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ P : MvPolynomial σ F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ x ∈ S, (N x : ℕ∞) ≤ P.orderAt x := by
  classical
  let V := restrictTotalDegree σ F d
  have : Module.Finite F V := Module.Finite.of_basis (basisRestrictTotalDegree σ F d)
  let instFin (x : S) : Fintype {α : σ →₀ ℕ // α.degree < N x.val} :=
    @Fintype.ofFinite _ (finite_finsupp_degree_lt (N x.val))
  let Φ : V →ₗ[F] (∀ x : S, {α : σ →₀ ℕ // α.degree < N x.val} → F) :=
    LinearMap.pi fun x ↦ LinearMap.pi fun α ↦
      (aeval x.val).toLinearMap ∘ₗ hasseDeriv α.val ∘ₗ V.subtype
  have hdimV : Module.finrank F V = (d + Fintype.card σ).choose (Fintype.card σ) :=
    TauCeti.finrank_restrictTotalDegree σ F d
  have hdimW :
      Module.finrank F (∀ x : S, {α : σ →₀ ℕ // α.degree < N x.val} → F) =
        ∑ x ∈ S, (N x + Fintype.card σ - 1).choose (Fintype.card σ) := by
    rw [Module.finrank_pi_fintype]
    have hstep (x : S) :
        Module.finrank F ({α : σ →₀ ℕ // α.degree < N x.val} → F) =
          (N x.val + Fintype.card σ - 1).choose (Fintype.card σ) := by
      rw [Module.finrank_pi, ← Nat.card_eq_fintype_card, natCard_degree_lt]
    simp_rw [hstep]
    exact Finset.sum_coe_sort S fun x ↦ (N x + Fintype.card σ - 1).choose (Fintype.card σ)
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange := (LinearMap.range Φ).finrank_le
  have hpos : 0 < Module.finrank F (LinearMap.ker Φ) := by omega
  obtain ⟨P, hP_ker, hP_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hpos)
  refine ⟨P.val, fun h0 ↦ hP_ne (Subtype.ext h0), (mem_restrictTotalDegree σ d P.val).mp P.property,
    fun x hx ↦ ?_⟩
  rw [le_orderAt_iff]
  intro α hα
  have hα' : α.degree < N x := ENat.natCast_lt_natCast.mp hα
  have hev : Φ P ⟨x, hx⟩ ⟨α, hα'⟩ = 0 := by simp [LinearMap.mem_ker.mp hP_ker]
  rw [coeff_taylor, ← aeval_eq_eval]
  exact hev

/-- **Prescribed-multiplicity polynomial interpolation (`Fin n`)**: over any field `F`, for
`1 ≤ n`, `S : Finset (Fin n → F)`, and `N : (Fin n → F) → ℕ`, if
`∑ x ∈ S, (N x + n - 1).choose n < (d + n).choose n`, then there exists a nonzero polynomial
`P : MvPolynomial (Fin n) F` with `P.totalDegree ≤ d` and `(N x : ℕ∞) ≤ P.orderAt x` for every
`x ∈ S`. -/
theorem exists_ne_zero_totalDegree_le_orderAt_fin {F : Type*} [Field F] {n d : ℕ} (hn : 1 ≤ n)
    (S : Finset (Fin n → F)) (N : (Fin n → F) → ℕ)
    (hcount : ∑ x ∈ S, (N x + n - 1).choose n < (d + n).choose n) :
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ x ∈ S, (N x : ℕ∞) ≤ P.orderAt x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_ne_zero_totalDegree_le_orderAt S N (by simpa using hcount)

/-- Full-space prescribed-multiplicity interpolation over a finite field `F` and nonempty finite
variable type `σ` (`S = Finset.univ`). -/
theorem exists_ne_zero_totalDegree_le_forall_orderAt {σ F : Type*} [Field F] [Fintype F]
    [Fintype σ] [DecidableEq σ] [Nonempty σ] {d : ℕ} (N : (σ → F) → ℕ)
    (hcount :
      ∑ x : σ → F, (N x + Fintype.card σ - 1).choose (Fintype.card σ) <
        (d + Fintype.card σ).choose (Fintype.card σ)) :
    ∃ P : MvPolynomial σ F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ x : σ → F, (N x : ℕ∞) ≤ P.orderAt x := by
  obtain ⟨P, hP0, hPdeg, hPord⟩ :=
    exists_ne_zero_totalDegree_le_orderAt (Finset.univ : Finset (σ → F)) N hcount
  exact ⟨P, hP0, hPdeg, fun x ↦ hPord x (Finset.mem_univ x)⟩

/-- Full-space prescribed-multiplicity interpolation on `Fin n → F` over a finite field `F`,
requiring no `DecidableEq F` assumption. -/
theorem exists_ne_zero_totalDegree_le_forall_orderAt_fin {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hn : 1 ≤ n) (N : (Fin n → F) → ℕ)
    (hcount : ∑ x : Fin n → F, (N x + n - 1).choose n < (d + n).choose n) :
    ∃ P : MvPolynomial (Fin n) F, P ≠ 0 ∧ P.totalDegree ≤ d ∧
      ∀ x : Fin n → F, (N x : ℕ∞) ≤ P.orderAt x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact exists_ne_zero_totalDegree_le_forall_orderAt N (by simpa using hcount)

end Interpolation

/-! ### 4. Homogeneous Hasse derivatives and affine-line restrictions -/

section HomogeneousAndLineRestriction

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- **Homogeneous component of a Hasse derivative**: whenever `α.degree ≤ d`, taking the degree
`d - α.degree` homogeneous component of `hasseDeriv α P` agrees with applying `hasseDeriv α` to the
degree-`d` homogeneous component of `P`. -/
theorem homogeneousComponent_hasseDeriv {d : ℕ} {α : σ →₀ ℕ} (hα : α.degree ≤ d)
    (P : MvPolynomial σ R) :
    homogeneousComponent (d - α.degree) (hasseDeriv α P) =
      hasseDeriv α (homogeneousComponent d P) := by
  ext m
  rw [coeff_homogeneousComponent, hasseDeriv_coeff, hasseDeriv_coeff, coeff_homogeneousComponent]
  have hdeg : (m + α).degree = m.degree + α.degree := map_add Finsupp.degree m α
  split_ifs with hm hma hma
  · rfl
  · exfalso
    omega
  · exfalso
    omega
  · simp

/-- The affine-line restriction `R`-algebra homomorphism `Q ↦ Q(a + X • b)` sending each variable
`Xᵢ` to `C (a i) + C (b i) * X : Polynomial R`. -/
@[expose]
noncomputable def lineRestriction (a b : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X

/-- Explicit `aeval` formula for `MvPolynomial.lineRestriction`. -/
theorem lineRestriction_def (a b : σ → R) (Q : MvPolynomial σ R) :
    lineRestriction a b Q =
      aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) Q :=
  rfl

/-- Restricting a coordinate polynomial `X i` to the affine line `a + X • b` yields
`C (a i) + C (b i) * X`. -/
@[simp]
theorem lineRestriction_X (a b : σ → R) (i : σ) :
    lineRestriction a b (X i) = Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X :=
  aeval_X _ i

/-- Restricting a constant polynomial `C c` to any affine line gives `Polynomial.C c`. -/
theorem lineRestriction_C (a b : σ → R) (c : R) :
    lineRestriction a b (C c) = Polynomial.C c :=
  aeval_C _ c

/-- Additivity of `MvPolynomial.lineRestriction`. -/
theorem lineRestriction_add (a b : σ → R) (P Q : MvPolynomial σ R) :
    lineRestriction a b (P + Q) = lineRestriction a b P + lineRestriction a b Q :=
  map_add (lineRestriction a b) P Q

/-- Multiplicativity of `MvPolynomial.lineRestriction`. -/
theorem lineRestriction_mul (a b : σ → R) (P Q : MvPolynomial σ R) :
    lineRestriction a b (P * Q) = lineRestriction a b P * lineRestriction a b Q :=
  map_mul (lineRestriction a b) P Q

/-- Evaluating `lineRestriction a b Q` at `t : R` yields `eval (a + t • b) Q`. -/
@[simp, grind =]
theorem eval_lineRestriction (a b : σ → R) (Q : MvPolynomial σ R) (t : R) :
    (lineRestriction a b Q).eval t = eval (a + t • b) Q :=
  eval_aeval_C_add_C_mul_X Q a b t

/-- The `m`-th coefficient of `lineRestriction a b Q` is the degree-`m` homogeneous component of
the Taylor shift `taylor a Q` evaluated at the direction `b`. -/
theorem coeff_lineRestriction (a b : σ → R) (Q : MvPolynomial σ R) (m : ℕ) :
    (lineRestriction a b Q).coeff m = eval b (homogeneousComponent m (taylor a Q)) :=
  coeff_aeval_C_add_C_mul_X Q a b m

/-- Univariate Taylor shift of `lineRestriction a b Q` by `t : R` translates the basepoint along
`b` to `a + t • b`. -/
@[simp]
theorem taylor_lineRestriction (a b : σ → R) (Q : MvPolynomial σ R) (t : R) :
    (lineRestriction a b Q).taylor t = lineRestriction (a + t • b) b Q := by
  have hhom : (Polynomial.taylorAlgHom t).comp (lineRestriction a b) =
      lineRestriction (a + t • b) b := by
    ext i : 1
    simp only [AlgHom.comp_apply, lineRestriction_X, map_add, map_mul,
      Polynomial.taylorAlgHom_apply, Polynomial.taylor_C, Polynomial.taylor_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  simpa only [AlgHom.comp_apply, Polynomial.taylorAlgHom_apply] using DFunLike.congr_fun hhom Q

/-- Restricting a multivariate polynomial `Q` to an affine line never increases degree beyond
`Q.totalDegree`. -/
theorem natDegree_lineRestriction_le (a b : σ → R) (Q : MvPolynomial σ R) :
    (lineRestriction a b Q).natDegree ≤ Q.totalDegree := by
  simpa only [lineRestriction_def, aeval_def, Polynomial.algebraMap_eq, RingHom.comp_id,
    coe_eval₂Hom] using natDegree_eval₂_C_add_C_mul_X_le Q (RingHom.id R) a b

/-- Whenever `Q.totalDegree ≤ s`, the `s`-th coefficient of `lineRestriction a b Q` equals
`eval b (homogeneousComponent s Q)`, independently of the basepoint `a`. -/
theorem coeff_lineRestriction_eq_eval_homogeneousComponent (a b : σ → R) {Q : MvPolynomial σ R}
    {s : ℕ} (hQ : Q.totalDegree ≤ s) :
    (lineRestriction a b Q).coeff s = eval b (homogeneousComponent s Q) := by
  simpa only [lineRestriction_def, aeval_def, Polynomial.algebraMap_eq, RingHom.comp_id,
    coe_eval₂Hom, eval₂_id] using
    coeff_eval₂_C_add_C_mul_X_of_totalDegree_le Q (RingHom.id R) a b hQ

/-- At `s = Q.totalDegree`, `(lineRestriction a b Q).coeff Q.totalDegree` equals the top
homogeneous component of `Q` evaluated at direction `b`. -/
theorem coeff_lineRestriction_totalDegree (a b : σ → R) (Q : MvPolynomial σ R) :
    (lineRestriction a b Q).coeff Q.totalDegree =
      eval b (homogeneousComponent Q.totalDegree Q) :=
  coeff_lineRestriction_eq_eval_homogeneousComponent a b le_rfl

/-- Over any commutative semiring `R`, the ambient vanishing order of `Q` at `a + t • b` never
exceeds the trailing degree of `(lineRestriction a b Q).taylor t`. -/
theorem orderAt_add_smul_le_trailingDegree_taylor_lineRestriction (a b : σ → R)
    (Q : MvPolynomial σ R) (t : R) :
    Q.orderAt (a + t • b) ≤ ((lineRestriction a b Q).taylor t).trailingDegree := by
  rw [taylor_lineRestriction, lineRestriction_def]
  exact Q.orderAt_le_trailingDegree_aeval_C_add_C_mul_X (a + t • b) b

end CommSemiring

section CommRing

variable {σ R : Type*} [CommRing R]

/-- **Vanishing order along an affine line vs univariate root multiplicity**: over a commutative
ring `R`, if `lineRestriction a b Q ≠ 0`, then for every scalar parameter `t : R`,
`Q.orderAt (a + t • b) ≤ ((lineRestriction a b Q).rootMultiplicity t : ℕ∞)`. -/
theorem orderAt_add_smul_le_rootMultiplicity_lineRestriction {a b : σ → R}
    {Q : MvPolynomial σ R} (hQ : lineRestriction a b Q ≠ 0) (t : R) :
    Q.orderAt (a + t • b) ≤ ((lineRestriction a b Q).rootMultiplicity t : ℕ∞) := by
  let g : σ → MvPolynomial (Fin 1) R :=
    fun i ↦ C (a i) + C (b i) * X (0 : Fin 1)
  have hcomp : aeval g Q = (lineRestriction a b Q).toMvPolynomial (0 : Fin 1) := by
    rw [lineRestriction_def, Polynomial.toMvPolynomial, comp_aeval_apply]
    congr 1
    ext i : 1
    simp [g]
  have hpt : (fun i ↦ eval (fun _ : Fin 1 ↦ t) (g i)) = a + t • b := by
    funext i
    simp [g, mul_comm]
  calc
    Q.orderAt (a + t • b)
      = Q.orderAt (fun i ↦ eval (fun _ : Fin 1 ↦ t) (g i)) := by rw [hpt]
    _ ≤ (aeval g Q).orderAt (fun _ : Fin 1 ↦ t) :=
        orderAt_le_orderAt_aeval g (fun _ : Fin 1 ↦ t) Q
    _ = ((lineRestriction a b Q).rootMultiplicity t : ℕ∞) := by
        rw [hcomp, orderAt_toMvPolynomial_eq_rootMultiplicity hQ]

/-- Natural-number version of `orderAt_add_smul_le_rootMultiplicity_lineRestriction`: if
`lineRestriction a b Q ≠ 0`, then `(Q.orderAt (a + t • b)).toNat ≤
(lineRestriction a b Q).rootMultiplicity t` for every `t : R`. -/
theorem toNat_orderAt_add_smul_le_rootMultiplicity_lineRestriction {a b : σ → R}
    {Q : MvPolynomial σ R} (hQ : lineRestriction a b Q ≠ 0) (t : R) :
    (Q.orderAt (a + t • b)).toNat ≤ (lineRestriction a b Q).rootMultiplicity t :=
  ENat.toNat_le_of_le_natCast (orderAt_add_smul_le_rootMultiplicity_lineRestriction hQ t)

end CommRing

section Domain

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, if `lineRestriction a b Q ≠ 0`, then the sum of
`(Q.orderAt (a + t • b)).toNat` over any finite parameter set `U : Finset R` is at most
`Q.totalDegree`. -/
theorem sum_toNat_orderAt_add_smul_le_totalDegree {a b : σ → R} {Q : MvPolynomial σ R}
    (hQ : lineRestriction a b Q ≠ 0) (U : Finset R) :
    ∑ t ∈ U, (Q.orderAt (a + t • b)).toNat ≤ Q.totalDegree :=
  calc
    ∑ t ∈ U, (Q.orderAt (a + t • b)).toNat
      ≤ ∑ t ∈ U, (lineRestriction a b Q).rootMultiplicity t :=
        Finset.sum_le_sum fun t _ ↦
          toNat_orderAt_add_smul_le_rootMultiplicity_lineRestriction hQ t
    _ ≤ (lineRestriction a b Q).natDegree :=
        Polynomial.sum_rootMultiplicity_le_natDegree (lineRestriction a b Q) U
    _ ≤ Q.totalDegree := natDegree_lineRestriction_le a b Q

/-- `ℕ∞` version of `sum_toNat_orderAt_add_smul_le_totalDegree`: over an integral domain `R`, if
`lineRestriction a b Q ≠ 0`, then `∑ t ∈ U, Q.orderAt (a + t • b) ≤ (Q.totalDegree : ℕ∞)`. -/
theorem sum_orderAt_add_smul_le_totalDegree {a b : σ → R} {Q : MvPolynomial σ R}
    (hQ : lineRestriction a b Q ≠ 0) (U : Finset R) :
    ∑ t ∈ U, Q.orderAt (a + t • b) ≤ (Q.totalDegree : ℕ∞) := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ hQ (by simp [h0])
  have hcoe :
      ∑ t ∈ U, Q.orderAt (a + t • b) =
        ((∑ t ∈ U, (Q.orderAt (a + t • b)).toNat : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦
      (ENat.natCast_toNat (orderAt_eq_top_iff.not.mpr hQ0)).symm
  rw [hcoe]
  exact_mod_cast sum_toNat_orderAt_add_smul_le_totalDegree hQ U

/-- Contrapositive vanishing criterion along an affine line: over an integral domain `R`, if
`(Q.totalDegree : ℕ∞) < ∑ t ∈ U, Q.orderAt (a + t • b)` for some `U : Finset R`, then
`lineRestriction a b Q = 0`. -/
theorem lineRestriction_eq_zero_of_totalDegree_lt_sum_orderAt {a b : σ → R}
    {Q : MvPolynomial σ R} {U : Finset R}
    (hlt : (Q.totalDegree : ℕ∞) < ∑ t ∈ U, Q.orderAt (a + t • b)) :
    lineRestriction a b Q = 0 := by
  by_contra hQ
  exact (sum_orderAt_add_smul_le_totalDegree hQ U).not_gt hlt

end Domain

end HomogeneousAndLineRestriction

/-! ### 5. Concrete tightness, positive-characteristic, and degree-guard sharpness witnesses -/

section Witnesses

/-- **Tightness witness over `ℚ` on `Fin 2`**: for `f = X 0 ^ 2 : MvPolynomial (Fin 2) ℚ` and
`U = {0, 1}`, `f ≠ 0`, `f.totalDegree = 2`, and `∑ a ∈ U^2, (f.orderAt a).toNat = 4 =
f.totalDegree * U.card ^ (2 - 1)`, attaining exact equality in
`sum_toNat_orderAt_fin_le_totalDegree_mul_pow`. -/
theorem sum_toNat_orderAt_fin_eq_X_zero_sq_rat :
    let f : MvPolynomial (Fin 2) ℚ := X 0 ^ 2
    let U : Finset ℚ := {0, 1}
    f ≠ 0 ∧ f.totalDegree = 2 ∧
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ U), (f.orderAt a).toNat =
        f.totalDegree * U.card ^ (2 - 1) ∧
      ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ U), (f.orderAt a).toNat = 4 := by
  intro f U
  have hf : f ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
  have hdeg : f.totalDegree = 2 := by
    rw [show f = monomial (Finsupp.single 0 2) (1 : ℚ) from X_pow_eq_monomial,
      totalDegree_monomial _ one_ne_zero]
    simp
  have hf_toMv : f = (Polynomial.X ^ 2 : Polynomial ℚ).toMvPolynomial 0 := by
    simp [f, Polynomial.toMvPolynomial]
  have hcardU : U.card = 2 := by decide
  have hord (a : Fin 2 → ℚ) : (f.orderAt a).toNat = if a 0 = 0 then 2 else 0 := by
    rw [hf_toMv, toNat_orderAt_toMvPolynomial]
    split_ifs with h0
    · rw [h0, ← sub_zero (Polynomial.X : Polynomial ℚ), ← Polynomial.C_0,
        Polynomial.rootMultiplicity_X_sub_C_pow]
    · exact Polynomial.rootMultiplicity_eq_zero (by simp [h0])
  have hsum : ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 ↦ U), (f.orderAt a).toNat = 4 := by
    rw [sum_piFinset_fin_succ 1 U, sum_piFinset_fin_succ 0 U]
    have hpi0 : Fintype.piFinset (fun _ : Fin 0 ↦ U) = {Fin.elim0} := by
      ext x; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim x Fin.elim0, fun _ i ↦ i.elim0⟩
    have hU : U = {0, 1} := rfl
    rw [hpi0, Finset.sum_singleton, hU]
    simp [Finset.sum_pair (zero_ne_one : (0 : ℚ) ≠ 1), hord]
  refine ⟨hf, hdeg, ?_, hsum⟩
  rw [hsum, hdeg, hcardU]; norm_num

/-- **Positive-characteristic tightness witness over `ZMod 2`**: for
`g = (X 0 + X 1) ^ 2 : MvPolynomial (Fin 2) (ZMod 2)`, every first-order ordinary partial
derivative `pderiv i g` vanishes identically, while Hasse vanishing orders yield
`∑ a : Fin 2 → ZMod 2, (g.orderAt a).toNat = 4 =
g.totalDegree * Fintype.card (ZMod 2) ^ (2 - 1)`. -/
theorem sum_toNat_orderAt_fin_eq_add_sq_zmod_two :
    let g : MvPolynomial (Fin 2) (ZMod 2) := (X 0 + X 1) ^ 2
    g ≠ 0 ∧ g.totalDegree = 2 ∧ (∀ i : Fin 2, pderiv i g = 0) ∧
      ∑ a : Fin 2 → ZMod 2, (g.orderAt a).toNat =
        g.totalDegree * Fintype.card (ZMod 2) ^ (2 - 1) ∧
      ∑ a : Fin 2 → ZMod 2, (g.orderAt a).toNat = 4 := by
  intro g
  let L : MvPolynomial (Fin 2) (ZMod 2) := X 0 + X 1
  have hL_ne : L ≠ 0 := fun h0 ↦ by have hc := congrArg (eval ![1, 0]) h0; simp [L] at hc
  have hg_ne : g ≠ 0 := pow_ne_zero 2 hL_ne
  have hg_deg : g.totalDegree = 2 :=
    (((isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)).pow 2).totalDegree hg_ne
  have hpderiv (i : Fin 2) : pderiv i g = 0 := by
    have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    change pderiv i (L ^ 2) = 0
    calc
      pderiv i (L ^ 2) = pderiv i (L * L) := by rw [sq]
      _ = 2 * (L * pderiv i L) := by rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
      _ = 0 := by rw [h2, zero_mul]
  have hL_ord (a : Fin 2 → ZMod 2) : L.orderAt a = if a 0 + a 1 = 0 then 1 else 0 := by
    by_cases ha : a 0 + a 1 = 0
    · rw [ite_eq_left ha]
      exact orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0) (by simpa [L] using ha) (by simp [L])
    · rw [ite_eq_right ha]; exact orderAt_eq_zero_iff.mpr (by simpa [L] using ha)
  have hg_ord (a : Fin 2 → ZMod 2) : (g.orderAt a).toNat = if a 0 + a 1 = 0 then 2 else 0 := by
    change ((L ^ 2).orderAt a).toNat = _; rw [orderAt_pow, hL_ord]; split_ifs <;> rfl
  have hsum : ∑ a : Fin 2 → ZMod 2, (g.orderAt a).toNat = 4 := by simp only [hg_ord]; decide
  refine ⟨hg_ne, hg_deg, hpderiv, ?_, hsum⟩
  rw [hsum, hg_deg, ZMod.card 2]; norm_num

/-- **Prescribed-order interpolation witness over `ZMod 2`**: imposing order `≥ 1` at all `4`
points of `(ZMod 2)^2` costs `4 < 6 = (2 + 2).choose 2` linear Hasse conditions, so there exists a
nonzero quadratic `P : MvPolynomial (Fin 2) (ZMod 2)` vanishing on all of `(ZMod 2)^2`. -/
theorem exists_ne_zero_totalDegree_le_orderAt_zmod_two_witness :
    ∃ P : MvPolynomial (Fin 2) (ZMod 2), P ≠ 0 ∧ P.totalDegree ≤ 2 ∧
      ∀ x : Fin 2 → ZMod 2, (1 : ℕ∞) ≤ P.orderAt x := by
  simpa using exists_ne_zero_totalDegree_le_forall_orderAt_fin (F := ZMod 2) (n := 2) (d := 2)
    (by omega) (fun _ ↦ 1) (by decide)

/-- **Degree-guard sharpness witness for `homogeneousComponent_hasseDeriv`**: when `d < α.degree`
(`d = 0`, `α = Finsupp.single 0 1`, `P = X 0` over `ℚ`), `homogeneousComponent (d - α.degree)
(hasseDeriv α P) = 1`, whereas `hasseDeriv α (homogeneousComponent d P) = 0`. -/
theorem homogeneousComponent_hasseDeriv_lt_counterexample :
    homogeneousComponent (0 - (Finsupp.single (0 : Fin 1) 1).degree)
        (hasseDeriv (Finsupp.single 0 1) (X 0 : MvPolynomial (Fin 1) ℚ)) = 1 ∧
      hasseDeriv (Finsupp.single 0 1)
        (homogeneousComponent 0 (X 0 : MvPolynomial (Fin 1) ℚ)) = 0 ∧
      homogeneousComponent (0 - (Finsupp.single (0 : Fin 1) 1).degree)
        (hasseDeriv (Finsupp.single 0 1) (X 0 : MvPolynomial (Fin 1) ℚ)) ≠
        hasseDeriv (Finsupp.single 0 1)
          (homogeneousComponent 0 (X 0 : MvPolynomial (Fin 1) ℚ)) := by
  have h1 : homogeneousComponent 0
      (hasseDeriv (Finsupp.single 0 1) (X 0 : MvPolynomial (Fin 1) ℚ)) = 1 := by
    rw [hasseDeriv_X]; simp [homogeneousComponent_of_mem (isHomogeneous_one (Fin 1) ℚ)]
  have h2 : hasseDeriv (Finsupp.single 0 1)
      (homogeneousComponent 0 (X 0 : MvPolynomial (Fin 1) ℚ)) = 0 := by
    have hx0 : homogeneousComponent 0 (X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by
      rw [homogeneousComponent_of_mem (isHomogeneous_X ℚ (0 : Fin 1))]; simp
    rw [hx0, map_zero]
  rw [Finsupp.degree_single, Nat.zero_sub]
  exact ⟨h1, h2, by rw [h1, h2]; exact one_ne_zero⟩

end Witnesses

end MvPolynomial
