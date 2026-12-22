module

public import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr

import PaperLib.Algebra.Polynomial.NodalDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Stieltjes Electrostatic Equilibrium for Jacobi and Hermite Zeros

Formalizes Stieltjes' (1885) / Szegő's (1975, §6.7) electrostatic interpretation of the zeros
of classical Jacobi and Hermite polynomials:

* The algebraic log-derivative / second-derivative identity at simple roots of a monic nodal
  polynomial `∏ k, (X - C (x k))` over any characteristic-zero field.
* **Szegő Theorem 6.7.1**: on the open simplex `stieltjesSimplex n` of strictly ordered
  `n`-tuples in `(-1, 1)`, the logarithmic electrostatic energy `stieltjesJacobiEnergy p q`
  (`p > 0`, `q > 0`) is strictly convex and achieves its unique minimum precisely at the ordered
  Jacobi zeros `jacobiZero (2 * p - 1) (2 * q - 1) n`.
* **Hermite electrostatic equilibrium**: a strictly ordered `n`-tuple `x : Fin n → ℝ` satisfies
  `∑ k ≠ j, (x j - x k)⁻¹ - x j = 0` for all `j` if and only if `x = hermiteZero n`.
* Exact degree-2 concrete witnesses for Legendre zeros `± 1 / √3` (`p = q = 1 / 2`) and
  physicists' Hermite zeros `± 1 / √2`.

## Main declarations

* `Polynomial.eval_derivative_prod_X_sub_C`, `Polynomial.eval_second_derivative_prod_X_sub_C`,
  `Polynomial.eval_derivative_prod_X_sub_C_ne_zero`,
  `Polynomial.stieltjes_logDeriv_eq_second_deriv_div`: nodal log-derivative identities.
* `Polynomial.stieltjesSimplex`, `Polynomial.stieltjesSimplex_def`,
  `Polynomial.mem_stieltjesSimplex_iff`, `Polynomial.stieltjesSimplex_nonempty`,
  `Polynomial.convex_stieltjesSimplex`, `Polynomial.isOpen_stieltjesSimplex`.
* `Polynomial.stieltjesJacobiEnergy`, `Polynomial.stieltjesJacobiEnergy_def`,
  `Polynomial.stieltjesJacobiEnergy_apply`, `Polynomial.stieltjesJacobiEnergy_strictConvexOn`,
  `Polynomial.jacobiEquilibrium_iff_jacobiZero`,
  `Polynomial.stieltjesJacobiEnergy_isMinOn_iff_jacobiZero`.
* `Polynomial.eq_zero_of_hermite_ode_of_natDegree_lt`,
  `Polynomial.eq_C_mul_physicistsHermiteR_of_ode`,
  `Polynomial.hermiteEquilibrium_iff_hermiteZero`.
* `Polynomial.jacobiZero_legendre_two`, `Polynomial.stieltjesJacobiEnergy_half_two_isMinOn`,
  `Polynomial.hermiteZero_two`, `Polynomial.hermiteEquilibrium_two_witness`.

## References

* K. Haritha, K. V. S. Shiv Chaitanya, *Random Matrices and Quantum Hamilton-Jacobi Method*,
  arXiv:2107.06494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Set
open scoped Topology

namespace Polynomial

section LogDerivativeIdentity

private lemma eval_derivative_finset_prod_X_sub_C {K : Type*} [CommRing K] {n : ℕ}
    (s : Finset (Fin n)) (x : Fin n → K) (z : K) :
    (∏ k ∈ s, (X - C (x k))).derivative.eval z =
      ∑ k ∈ s, ∏ m ∈ s.erase k, (z - x m) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, eval_add, eval_mul, eval_mul]
    have hda : (X - C (x a)).derivative = 1 := by simp
    rw [hda, eval_one, one_mul, eval_sub, eval_X, eval_C, ih, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha, eval_prod]
    congr 1
    · refine Finset.prod_congr rfl fun m _ ↦ by simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
      have hmem : a ∈ (insert a s).erase k :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_self a s⟩
      have her : ((insert a s).erase k).erase a = s.erase k := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3.resolve_left h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ha ∘ (· ▸ h2)), h1, Or.inr h2⟩⟩
      rw [← Finset.prod_erase_mul _ _ hmem, her]
      ring

/-- First derivative of a monic nodal polynomial `∏ k, (X - C (x k))` evaluated at a node
`x j`. -/
theorem eval_derivative_prod_X_sub_C {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → K) (j : Fin n) :
    (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) =
      ∏ k ∈ Finset.univ.erase j, (x j - x k) :=
  Lagrange.eval_derivative_nodal_eq_prod (Finset.mem_univ j)

/-- Second derivative of a monic nodal polynomial `∏ k, (X - C (x k))` evaluated at a node
`x j`. -/
theorem eval_second_derivative_prod_X_sub_C {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → K) (j : Fin n) :
    (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) =
      2 * ∑ k ∈ Finset.univ.erase j,
        ∏ m ∈ (Finset.univ.erase j).erase k, (x j - x m) := by
  have h2 := Lagrange.eval_second_derivative_nodal_at_node
    (s := (Finset.univ : Finset (Fin n))) (r := x) (Finset.mem_univ j)
  change (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) =
    2 * (∏ k ∈ Finset.univ.erase j, (X - C (x k))).derivative.eval (x j) at h2
  rw [h2, eval_derivative_finset_prod_X_sub_C]

/-- For an injective tuple `x : Fin n → K` over a field, the derivative of
`∏ k, (X - C (x k))` does not vanish at any node `x j`. -/
theorem eval_derivative_prod_X_sub_C_ne_zero {K : Type*} [Field K] {n : ℕ}
    {x : Fin n → K} (hx : Function.Injective x) (j : Fin n) :
    (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) ≠ 0 :=
  PaperLib.Algebra.eval_derivative_nodal_ne_zero hx.injOn (Finset.mem_univ j)

/-- **Stieltjes log-derivative identity**: for an injective tuple `x : Fin n → K` over a
characteristic-zero field and `f = ∏ k, (X - C (x k))`, at every node `x j`,
`f''(x j) / (2 * f'(x j)) = ∑ k ≠ j, (x j - x k)⁻¹`. -/
theorem stieltjes_logDeriv_eq_second_deriv_div {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {x : Fin n → K} (hx : Function.Injective x) (j : Fin n) :
    (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) /
        (2 * (∏ k : Fin n, (X - C (x k))).derivative.eval (x j)) =
      ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ := by
  have hdiv := Lagrange.eval_second_derivative_nodal_div_eval_derivative_nodal
    (s := (Finset.univ : Finset (Fin n))) (r := x) hx.injOn (Finset.mem_univ j)
  change (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) /
      (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) =
    2 * ∑ k ∈ Finset.univ.erase j, 1 / (x j - x k) at hdiv
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [div_mul_eq_div_div_swap, hdiv]
  simp_rw [one_div]
  field_simp [h2]

end LogDerivativeIdentity

section CommonNodalHelpers

private lemma nodal_prod_monic_and_natDegree {K : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} (x : Fin n → K) :
    (∏ k : Fin n, (X - C (x k))).Monic ∧ (∏ k : Fin n, (X - C (x k))).natDegree = n := by
  have hmon : (∏ k : Fin n, (X - C (x k))).Monic :=
    monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (x k)
  have hdeg : (∏ k : Fin n, (X - C (x k))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (x k)]; simp
  exact ⟨hmon, hdeg⟩

private lemma eq_zero_of_degree_lt_of_eval_eq_zero {K : Type*} [Field K] {n : ℕ}
    {x : Fin n → K} (hx : Function.Injective x) {L : K[X]}
    (hdeg : L.degree < (n : WithBot ℕ)) (heval : ∀ j : Fin n, L.eval (x j) = 0) :
    L = 0 := by
  classical
  by_contra hne
  have hcard_le : (Finset.univ.image x).card ≤ L.roots.card := by
    refine Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun r hr ↦ ?_)
    rw [Finset.mem_val, Finset.mem_image] at hr
    rcases hr with ⟨j, _, rfl⟩
    exact (mem_roots hne).mpr (heval j)
  have hcard_eq : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hlt : (n : WithBot ℕ) ≤ L.degree := by
    rw [degree_eq_natDegree hne]
    exact_mod_cast hcard_eq ▸ hcard_le.trans (card_roots' L)
  exact not_le_of_gt hdeg hlt

private lemma eval_nodal_second_deriv_eq {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (j : Fin n) :
    (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) =
      2 * (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) *
        ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ := by
  have hlog := stieltjes_logDeriv_eq_second_deriv_div hx j
  have hf'_ne := eval_derivative_prod_X_sub_C_ne_zero hx j
  rw [← hlog]
  field_simp [hf'_ne]

private lemma poly_eq_C_leadingCoeff_mul_nodal_of_roots {P : ℝ[X]} {n : ℕ} {z : Fin n → ℝ}
    (hsplit : P.Splits) (hnodup : P.roots.Nodup) (hz_inj : Function.Injective z)
    (hmem : ∀ r, r ∈ P.roots ↔ ∃ k : Fin n, z k = r) :
    P = C P.leadingCoeff * ∏ k : Fin n, (X - C (z k)) := by
  have hval : P.roots.toFinset.val = P.roots := Multiset.dedup_eq_self.mpr hnodup
  have hset : P.roots.toFinset = Finset.univ.image z := by
    ext r; rw [Multiset.mem_toFinset, hmem]; simp
  conv_lhs => rw [hsplit.eq_prod_roots]
  congr 1; rw [← hval]
  change P.roots.toFinset.prod (fun a ↦ X - C a) = _
  rw [hset, Finset.prod_image fun i _ j _ hij ↦ hz_inj hij]

end CommonNodalHelpers

section JacobiElectrostatic

/-- The open Stieltjes simplex of strictly increasing `n`-tuples in `(-1, 1)`. -/
def stieltjesSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1}

/-- Definitional characterization of `stieltjesSimplex`. -/
theorem stieltjesSimplex_def (n : ℕ) :
    stieltjesSimplex n = {x | StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1} := by
  rfl

/-- Membership characterization of `stieltjesSimplex`. -/
@[simp]
theorem mem_stieltjesSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ stieltjesSimplex n ↔ StrictMono x ∧ ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1 :=
  Iff.rfl

/-- `stieltjesSimplex n` is nonempty for every `n : ℕ`. -/
theorem stieltjesSimplex_nonempty (n : ℕ) : (stieltjesSimplex n).Nonempty := by
  refine ⟨fun i : Fin n ↦ -1 + 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1), ?_, ?_⟩
  · intro i j hij
    dsimp only
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    gcongr
  · intro i
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hi0 : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hin : ((i.val : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
    have hlt2 : 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1) < 2 := by rw [div_lt_iff₀ hden]; linarith
    have hpos : 0 < 2 * ((i.val : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩

/-- `stieltjesSimplex n` is convex. -/
theorem convex_stieltjesSimplex (n : ℕ) : Convex ℝ (stieltjesSimplex n) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx_mono, hx_ioo⟩
  rcases hy with ⟨hy_mono, hy_ioo⟩
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · change a * x i + b * y i < a * x j + b * y j
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy_mono hij
    · have hax : a * x i < a * x j := mul_lt_mul_of_pos_left (hx_mono hij) ha_pos
      have hby : b * y i ≤ b * y j := mul_le_mul_of_nonneg_left (hy_mono hij).le hb
      linarith
  · change a * x i + b * y i ∈ Set.Ioo (-1 : ℝ) 1
    have hxi := hx_ioo i
    have hyi := hy_ioo i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hyi
    · have h1 : a * (-1 : ℝ) < a * x i := mul_lt_mul_of_pos_left hxi.1 ha_pos
      have h2 : b * (-1 : ℝ) ≤ b * y i := mul_le_mul_of_nonneg_left hyi.1.le hb
      have h3 : a * x i < a * 1 := mul_lt_mul_of_pos_left hxi.2 ha_pos
      have h4 : b * y i ≤ b * 1 := mul_le_mul_of_nonneg_left hyi.2.le hb
      exact ⟨by linarith, by linarith⟩

/-- `stieltjesSimplex n` is an open subset of `Fin n → ℝ`. -/
theorem isOpen_stieltjesSimplex (n : ℕ) : IsOpen (stieltjesSimplex n) := by
  have heq : stieltjesSimplex n =
      (⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioo (-1 : ℝ) 1) ∩
        (⋂ p : {p : Fin n × Fin n // p.1 < p.2},
          {x : Fin n → ℝ | x p.val.1 < x p.val.2}) := by
    ext x
    simp only [mem_stieltjesSimplex_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_ofPred_eq, Subtype.forall, Prod.forall]
    exact ⟨fun ⟨hm, hi⟩ ↦ ⟨hi, fun i j hij ↦ hm hij⟩,
      fun ⟨hi, hm⟩ ↦ ⟨fun i j hij ↦ hm i j hij, hi⟩⟩
  rw [heq]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_apply p.val.1)
      (continuous_apply p.val.2))

/-- The Stieltjes logarithmic electrostatic energy for `n` movable unit charges on `(-1, 1)`
with fixed endpoint charges `p` at `1` and `q` at `-1`. -/
noncomputable def stieltjesJacobiEnergy {n : ℕ} (p q : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) -
    p * (∑ i : Fin n, Real.log |1 - x i|) -
    q * (∑ i : Fin n, Real.log |1 + x i|)

/-- Definitional formula for `stieltjesJacobiEnergy`. -/
theorem stieltjesJacobiEnergy_def {n : ℕ} (p q : ℝ) :
    stieltjesJacobiEnergy (n := n) p q = fun x ↦
      -(∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) -
        p * (∑ i : Fin n, Real.log |1 - x i|) -
        q * (∑ i : Fin n, Real.log |1 + x i|) := by
  rfl

/-- Pointwise evaluation formula for `stieltjesJacobiEnergy`. -/
@[simp, grind =]
theorem stieltjesJacobiEnergy_apply {n : ℕ} (p q : ℝ) (x : Fin n → ℝ) :
    stieltjesJacobiEnergy p q x =
      -(∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) -
        p * (∑ i : Fin n, Real.log |1 - x i|) -
        q * (∑ i : Fin n, Real.log |1 + x i|) := by
  rfl

private lemma stieltjesJacobiEnergy_eq_on_simplex {n : ℕ} (p q : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ stieltjesSimplex n) :
    stieltjesJacobiEnergy p q x =
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, -Real.log (x j - x i)) +
        (∑ i : Fin n, -p * Real.log (1 - x i)) +
        (∑ i : Fin n, -q * Real.log (1 + x i)) := by
  rcases hx with ⟨hmono, hioo⟩
  rw [stieltjesJacobiEnergy_apply]
  have h1 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j|) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log (x j - x i) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hmono (Finset.mem_Ioi.mp hj)))]
  have h2 : (∑ i : Fin n, Real.log |1 - x i|) = ∑ i : Fin n, Real.log (1 - x i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (by linarith [(hioo i).2])]
  have h3 : (∑ i : Fin n, Real.log |1 + x i|) = ∑ i : Fin n, Real.log (1 + x i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_pos (by linarith [(hioo i).1])]
  rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_neg_distrib, neg_mul]
  ring

/-- **Strict convexity** of `stieltjesJacobiEnergy p q` on `stieltjesSimplex n` for `p > 0` and
`q > 0`. -/
theorem stieltjesJacobiEnergy_strictConvexOn {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    StrictConvexOn ℝ (stieltjesSimplex n) (stieltjesJacobiEnergy p q) := by
  refine ⟨convex_stieltjesSimplex n, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y ∈ stieltjesSimplex n :=
    convex_stieltjesSimplex n hx hy ha.le hb.le hab
  rw [stieltjesJacobiEnergy_eq_on_simplex p q hcomb, stieltjesJacobiEnergy_eq_on_simplex p q hx,
    stieltjesJacobiEnergy_eq_on_simplex p q hy]
  simp_rw [smul_eq_mul]
  have hconc := StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi
  have hneg_log_le (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      -Real.log (a * u + b * v) ≤ a * (-Real.log u) + b * (-Real.log v) := by
    have h := hconc.2 hu hv ha.le hb.le hab
    simp_rw [smul_eq_mul] at h; linarith
  have haff_add (u v : ℝ) : 1 + (a * u + b * v) = a * (1 + u) + b * (1 + v) := by
    linear_combination -hab
  have haff_sub (u v : ℝ) : 1 - (a * u + b * v) = a * (1 - u) + b * (1 - v) := by
    linear_combination -hab
  have hsum1 :
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          -Real.log ((a • x + b • y) j - (a • x + b • y) i)) ≤
        a * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, -Real.log (x j - x i)) +
          b * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, -Real.log (y j - y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    rw [show (a • x + b • y) j - (a • x + b • y) i = a * (x j - x i) + b * (y j - y i) from by
      change (a * x j + b * y j) - (a * x i + b * y i) = _; ring]
    exact hneg_log_le _ _ (sub_pos.mpr (hx.1 hij)) (sub_pos.mpr (hy.1 hij))
  have hsum2 :
      (∑ i : Fin n, -q * Real.log (1 + (a • x + b • y) i)) ≤
        a * (∑ i : Fin n, -q * Real.log (1 + x i)) +
          b * (∑ i : Fin n, -q * Real.log (1 + y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := hneg_log_le (1 + x i) (1 + y i) (by linarith [(hx.2 i).1])
      (by linarith [(hy.2 i).1])
    change -q * Real.log (1 + (a * x i + b * y i)) ≤ _; rw [haff_add]; nlinarith [hq]
  have hp_le (i : Fin n) : -p * Real.log (1 - (a • x + b • y) i) ≤
      a * (-p * Real.log (1 - x i)) + b * (-p * Real.log (1 - y i)) := by
    have h := hneg_log_le (1 - x i) (1 - y i) (by linarith [(hx.2 i).2])
      (by linarith [(hy.2 i).2])
    change -p * Real.log (1 - (a * x i + b * y i)) ≤ _; rw [haff_sub]; nlinarith [hp]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hp_lt : -p * Real.log (1 - (a • x + b • y) i₀) <
      a * (-p * Real.log (1 - x i₀)) + b * (-p * Real.log (1 - y i₀)) := by
    have h := strictConcaveOn_log_Ioi.2 (by linarith [(hx.2 i₀).2] : 0 < 1 - x i₀)
      (by linarith [(hy.2 i₀).2] : 0 < 1 - y i₀) (fun h ↦ hi₀ (by linarith)) ha hb hab
    simp_rw [smul_eq_mul] at h
    change -p * Real.log (1 - (a * x i₀ + b * y i₀)) < _; rw [haff_sub]; nlinarith [hp]
  have hsum3 :
      (∑ i : Fin n, -p * Real.log (1 - (a • x + b • y) i)) <
        a * (∑ i : Fin n, -p * Real.log (1 - x i)) +
          b * (∑ i : Fin n, -p * Real.log (1 - y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hp_le i) ⟨i₀, Finset.mem_univ i₀, hp_lt⟩
  linarith

private lemma exists_isMinOn_stieltjesJacobiEnergy {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ x₀ ∈ stieltjesSimplex n, IsMinOn (stieltjesJacobiEnergy p q) (stieltjesSimplex n) x₀ := by
  let K : Set (Fin n → ℝ) := {x | Monotone x ∧ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1}
  have hK_eq : K = (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) ∩
      (⋂ u : {u : Fin n × Fin n // u.1 ≤ u.2}, {x : Fin n → ℝ | x u.val.1 ≤ x u.val.2}) := by
    ext x
    simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_iInter, Subtype.forall, Prod.forall]
    exact ⟨fun ⟨hm, hi⟩ ↦ ⟨hi, fun i j hij ↦ hm hij⟩,
      fun ⟨hi, hm⟩ ↦ ⟨fun i j hij ↦ hm i j hij, hi⟩⟩
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    refine IsCompact.inter_right (isCompact_univ_pi fun _ ↦ isCompact_Icc) ?_
    exact isClosed_iInter fun u ↦ isClosed_le (continuous_apply u.val.1) (continuous_apply u.val.2)
  have hsub : stieltjesSimplex n ⊆ K := fun x hx ↦
    ⟨hx.1.monotone, fun i ↦ Set.Ioo_subset_Icc_self (hx.2 i)⟩
  obtain ⟨y, hy⟩ := stieltjesSimplex_nonempty n
  let T : (Fin n → ℝ) → ℝ := fun x ↦
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) *
      ∏ i : Fin n, (1 - x i) ^ p * (1 + x i) ^ q
  have hT_cont : Continuous T := by
    have h1 : ∀ i : Fin n, Continuous fun x : Fin n → ℝ ↦
        ∏ j ∈ Finset.Ioi i, (x j - x i) := fun i ↦ by fun_prop
    have h2 : ∀ i : Fin n, Continuous fun x : Fin n → ℝ ↦
        (1 - x i) ^ p * (1 + x i) ^ q := fun i ↦
      ((continuous_const.sub (continuous_apply i)).rpow_const fun _ ↦ Or.inr hp.le).mul
        ((continuous_const.add (continuous_apply i)).rpow_const fun _ ↦ Or.inr hq.le)
    exact Continuous.mul (by fun_prop) (by fun_prop)
  have hT_pos : ∀ x ∈ stieltjesSimplex n, 0 < T x := fun x hx ↦
    mul_pos
      (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        sub_pos.mpr (hx.1 (Finset.mem_Ioi.mp hj)))
      (Finset.prod_pos fun i _ ↦ mul_pos
        (Real.rpow_pos_of_pos (by linarith [(hx.2 i).2]) p)
        (Real.rpow_pos_of_pos (by linarith [(hx.2 i).1]) q))
  have hT_zero : ∀ x ∈ K, x ∉ stieltjesSimplex n → T x = 0 := by
    intro x hxK hxS
    rw [mem_stieltjesSimplex_iff, not_and_or] at hxS
    rcases hxS with hnot_mono | hnot_ioo
    · have hpair : ∃ i j : Fin n, i < j ∧ ¬ x i < x j := by
        by_contra h; push Not at h; exact hnot_mono fun i j hij ↦ h i j hij
      rcases hpair with ⟨i, j, hij, hnot_lt⟩
      have heq : x j - x i = 0 := sub_eq_zero.mpr (le_antisymm (not_lt.mp hnot_lt) (hxK.1 hij.le))
      have hp0 : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (x b - x a)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hij) heq)
      simp [T, hp0]
    · push Not at hnot_ioo
      rcases hnot_ioo with ⟨i, hi⟩
      have hbd := hxK.2 i
      have hfac0 : (1 - x i) ^ p * (1 + x i) ^ q = 0 := by
        rcases lt_or_eq_of_le hbd.1 with hlt1 | heq1
        · have hx1 : x i = 1 := le_antisymm hbd.2 (not_lt.mp fun hlt ↦ hi ⟨hlt1, hlt⟩)
          rw [hx1, sub_self, Real.zero_rpow hp.ne', zero_mul]
        · rw [← heq1, add_neg_cancel, Real.zero_rpow hq.ne', mul_zero]
      have hp0 : (∏ a : Fin n, (1 - x a) ^ p * (1 + x a) ^ q) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hfac0
      simp [T, hp0]
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK_compact.exists_isMaxOn ⟨y, hsub hy⟩ hT_cont.continuousOn
  have hx₀S : x₀ ∈ stieltjesSimplex n := by
    by_contra hx₀not
    exact (lt_of_lt_of_le (hT_pos y hy) (hx₀max (hsub hy))).ne' (hT_zero x₀ hx₀K hx₀not)
  have hlog_T : ∀ z ∈ stieltjesSimplex n, Real.log (T z) = -stieltjesJacobiEnergy p q z := by
    intro z hz
    have hP1 : 0 < ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i) :=
      Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
        sub_pos.mpr (hz.1 (Finset.mem_Ioi.mp hj))
    have hP2 : 0 < ∏ i : Fin n, (1 - z i) ^ p * (1 + z i) ^ q :=
      Finset.prod_pos fun i _ ↦ mul_pos
        (Real.rpow_pos_of_pos (by linarith [(hz.2 i).2]) p)
        (Real.rpow_pos_of_pos (by linarith [(hz.2 i).1]) q)
    rw [show T z = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (z j - z i)) *
        ∏ i : Fin n, (1 - z i) ^ p * (1 + z i) ^ q from rfl,
      Real.log_mul hP1.ne' hP2.ne',
      Real.log_prod fun i _ ↦ (Finset.prod_pos fun j hj ↦
        sub_pos.mpr (hz.1 (Finset.mem_Ioi.mp hj))).ne',
      Real.log_prod fun i _ ↦ (mul_pos
        (Real.rpow_pos_of_pos (by linarith [(hz.2 i).2]) p)
        (Real.rpow_pos_of_pos (by linarith [(hz.2 i).1]) q)).ne']
    have hl1 : ∑ i : Fin n, Real.log (∏ j ∈ Finset.Ioi i, (z j - z i)) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log (z j - z i) :=
      Finset.sum_congr rfl fun i _ ↦ Real.log_prod fun j hj ↦
        (sub_pos.mpr (hz.1 (Finset.mem_Ioi.mp hj))).ne'
    have hterm (i : Fin n) : Real.log ((1 - z i) ^ p * (1 + z i) ^ q) =
        p * Real.log (1 - z i) + q * Real.log (1 + z i) := by
      have ha : 0 < 1 - z i := by linarith [(hz.2 i).2]
      have hb : 0 < 1 + z i := by linarith [(hz.2 i).1]
      rw [Real.log_mul (Real.rpow_pos_of_pos ha p).ne' (Real.rpow_pos_of_pos hb q).ne',
        Real.log_rpow ha, Real.log_rpow hb]
    rw [hl1, Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, stieltjesJacobiEnergy_eq_on_simplex p q hz]
    simp only [Finset.sum_neg_distrib, neg_mul]; rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  refine ⟨x₀, hx₀S, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  have hle : Real.log (T z) ≤ Real.log (T x₀) :=
    Real.log_le_log (hT_pos z hz) (hx₀max (hsub hz))
  rw [hlog_T z hz, hlog_T x₀ hx₀S] at hle
  linarith

private lemma hasDerivAt_stieltjesJacobiEnergy_update {n : ℕ} (p q : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ stieltjesSimplex n) (j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ stieltjesJacobiEnergy p q (Function.update x j t))
      (-(∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) + p / (1 - x j) - q / (1 + x j))
      (x j) := by
  let constPart : ℝ :=
    -(∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.Ioi i).erase j, Real.log |x i - x k|) -
      p * (∑ i ∈ Finset.univ.erase j, Real.log |1 - x i|) -
      q * (∑ i ∈ Finset.univ.erase j, Real.log |1 + x i|)
  have hdecomp : (fun t : ℝ ↦ stieltjesJacobiEnergy p q (Function.update x j t)) = fun t ↦
      (-(∑ k ∈ Finset.univ.erase j, Real.log |t - x k|) -
        p * Real.log |1 - t| - q * Real.log |1 + t|) + constPart := by
    ext t
    rw [stieltjesJacobiEnergy_apply]
    have hbd (g : ℝ → ℝ) :
        (∑ i : Fin n, g (Function.update x j t i)) =
          g t + ∑ i ∈ Finset.univ.erase j, g (x i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hpair :
        (∑ i : Fin n, ∑ k ∈ Finset.Ioi i,
            Real.log |Function.update x j t i - Function.update x j t k|) =
          (∑ k ∈ Finset.univ.erase j, Real.log |t - x k|) +
            ∑ i ∈ Finset.univ.erase j, ∑ k ∈ (Finset.Ioi i).erase j, Real.log |x i - x k| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hj_row :
          (∑ k ∈ Finset.Ioi j, Real.log |Function.update x j t j - Function.update x j t k|) =
            ∑ k ∈ (Finset.univ.erase j).filter (j < ·), Real.log |t - x k| := by
        have hset : Finset.Ioi j = (Finset.univ.erase j).filter (j < ·) := by
          ext k; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true]
          exact ⟨fun h ↦ ⟨h.ne', h⟩, fun h ↦ h.2⟩
        rw [hset]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_self,
            Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1]
      have hother_rows :
          (∑ i ∈ Finset.univ.erase j, ∑ k ∈ Finset.Ioi i,
              Real.log |Function.update x j t i - Function.update x j t k|) =
            (∑ i ∈ (Finset.univ.erase j).filter (· < j), Real.log |t - x i|) +
              ∑ i ∈ Finset.univ.erase j,
                ∑ k ∈ (Finset.Ioi i).erase j, Real.log |x i - x k| := by
        have hrow : ∀ i ∈ Finset.univ.erase j,
            (∑ k ∈ Finset.Ioi i, Real.log |Function.update x j t i - Function.update x j t k|) =
              (if i < j then Real.log |t - x i| else 0) +
                ∑ k ∈ (Finset.Ioi i).erase j, Real.log |x i - x k| := by
          intro i hi
          have hij_ne : i ≠ j := (Finset.mem_erase.mp hi).1
          by_cases hij : i < j
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
              ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.mpr hij)]
            congr 1
            · rw [Function.update_of_ne hij_ne, Function.update_self, abs_sub_comm]
            · exact Finset.sum_congr rfl fun k hk ↦ by
                rw [Function.update_of_ne hij_ne,
                  Function.update_of_ne (Finset.mem_erase.mp hk).1]
          · have hj_not : j ∉ Finset.Ioi i := fun h ↦ hij (Finset.mem_Ioi.mp h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_add,
              Finset.erase_eq_of_notMem hj_not]
            exact Finset.sum_congr rfl fun k hk ↦ by
              have hkj : k ≠ j := by rintro rfl; exact hj_not hk
              rw [Function.update_of_ne hij_ne, Function.update_of_ne hkj]
        rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hsplit : (∑ k ∈ Finset.univ.erase j, Real.log |t - x k|) =
          (∑ k ∈ (Finset.univ.erase j).filter (j < ·), Real.log |t - x k|) +
            ∑ i ∈ (Finset.univ.erase j).filter (· < j), Real.log |t - x i| := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (j < ·)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_erase, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 h1.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
      rw [hj_row, hother_rows, hsplit]; ring
    rw [hpair, hbd (fun z ↦ Real.log |1 - z|), hbd (fun z ↦ Real.log |1 + z|)]
    dsimp only [constPart]; ring
  rw [hdecomp]
  have hd_sum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.univ.erase j, Real.log |t - x k|)
      (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) (x j) := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hkj : x j - x k ≠ 0 :=
      sub_ne_zero.mpr (hx.1.injective.ne (Finset.mem_erase.mp hk).1.symm)
    simp only [Real.log_abs]
    exact ((Real.hasDerivAt_log hkj).comp (x j)
      ((hasDerivAt_id (x j)).sub_const (x k))).congr_deriv (mul_one _)
  have hd_1sub : HasDerivAt (fun t : ℝ ↦ p * Real.log |1 - t|) (-(p / (1 - x j))) (x j) := by
    have hne : 1 - x j ≠ 0 := by linarith [(hx.2 j).2]
    simp only [Real.log_abs]
    exact (((Real.hasDerivAt_log hne).comp (x j) ((hasDerivAt_const (x j) (1 : ℝ)).sub
      (hasDerivAt_id (x j)))).const_mul p).congr_deriv (by ring)
  have hd_1add : HasDerivAt (fun t : ℝ ↦ q * Real.log |1 + t|) (q / (1 + x j)) (x j) := by
    have hne : 1 + x j ≠ 0 := by linarith [(hx.2 j).1]
    simp only [Real.log_abs]
    exact (((Real.hasDerivAt_log hne).comp (x j) ((hasDerivAt_const (x j) (1 : ℝ)).add
      (hasDerivAt_id (x j)))).const_mul q).congr_deriv (by ring)
  exact (((hd_sum.neg.sub hd_1sub).sub hd_1add).add_const constPart).congr_deriv (by ring)

private lemma degree_jacobi_ode_nodal_lt {K : Type*} [Field K] (α β : K) {n : ℕ}
    {f : K[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = n) :
    ((1 - X ^ 2) * f.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * f.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * f).degree < (n : WithBot ℕ) := by
  set L : K[X] := (1 - X ^ 2) * f.derivative.derivative +
    (C (β - α) - C (α + β + 2) * X) * f.derivative +
    C ((n : K) * ((n : K) + α + β + 1)) * f
  rcases eq_or_ne n 0 with rfl | hn0
  · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hf_mon hf_deg
    have hL0 : L = 0 := by simp [L, hf1]
    simp [hL0]
  · refine (degree_lt_iff_coeff_zero L n).mpr fun m hm ↦ ?_
    have hfc : ∀ k, n < k → f.coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ hk)
    have hf'c : ∀ k, n ≤ k → f.derivative.coeff k = 0 := fun k hk ↦ by
      rw [coeff_derivative, hfc (k + 1) (by omega), zero_mul]
    have hf''c : ∀ k, n ≤ k → f.derivative.derivative.coeff k = 0 := fun k hk ↦ by
      rw [coeff_derivative, hf'c (k + 1) (by omega), zero_mul]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hx2 : (X ^ 2 * f.derivative.derivative).coeff n =
          (n : K) * ((n : K) - 1) * f.coeff n := by
        rcases n with _ | _ | r
        · contradiction
        · simp [coeff_X_pow_mul']
        · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, show r + 1 + 1 = r + 2 by rfl]
          push_cast; ring
      have hx1 : (X * f.derivative).coeff n = (n : K) * f.coeff n := by
        cases n with
        | zero => contradiction
        | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      dsimp only [L]
      rw [sub_mul, one_mul, sub_mul, mul_assoc (C (α + β + 2)) X f.derivative,
        coeff_add, coeff_add, coeff_sub, coeff_sub, hf''c n le_rfl, zero_sub, hx2, coeff_C_mul,
        hf'c n le_rfl, mul_zero, zero_sub, coeff_C_mul, hx1, coeff_C_mul]
      ring
    · have hx2 : (X ^ 2 * f.derivative.derivative).coeff m = 0 := by
        rw [coeff_X_pow_mul']
        split_ifs with h2
        · rw [coeff_derivative, coeff_derivative, show m - 2 + 1 + 1 = m by omega,
            hfc m hgt, zero_mul, zero_mul]
        · rfl
      have hx1 : (X * f.derivative).coeff m = 0 := by
        cases m with
        | zero => omega
        | succ r => rw [coeff_X_mul, coeff_derivative, hfc (r + 1) hgt, zero_mul]
      dsimp only [L]
      rw [sub_mul, one_mul, sub_mul, mul_assoc (C (α + β + 2)) X f.derivative,
        coeff_add, coeff_add, coeff_sub, coeff_sub, hf''c m hgt.le, zero_sub, hx2, coeff_C_mul,
        hf'c m hgt.le, mul_zero, zero_sub, coeff_C_mul, hx1, coeff_C_mul, hfc m hgt]
      ring

/-- **Force-balance characterization of Jacobi zeros**: for `p > 0` and `q > 0`, a configuration
`x ∈ stieltjesSimplex n` satisfies `∑ k ≠ j, (x j - x k)⁻¹ = p / (1 - x j) - q / (1 + x j)` for
every `j : Fin n` if and only if `x = jacobiZero (2 * p - 1) (2 * q - 1) n`. -/
theorem jacobiEquilibrium_iff_jacobiZero {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Fin n → ℝ} (hx : x ∈ stieltjesSimplex n) :
    (∀ j : Fin n,
      ∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ = p / (1 - x j) - q / (1 + x j)) ↔
      x = jacobiZero (2 * p - 1) (2 * q - 1) n := by
  set α : ℝ := 2 * p - 1
  set β : ℝ := 2 * q - 1
  have hα : -1 < α := by dsimp [α]; linarith
  have hβ : -1 < β := by dsimp [β]; linarith
  have hreg : ∀ k < n, (k : ℝ) + n + α + β + 1 ≠ 0 := fun k _ ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let f : ℝ[X] := ∏ k : Fin n, (X - C (x k))
  have ⟨hf_mon, hf_deg⟩ := nodal_prod_monic_and_natDegree x
  let L : ℝ[X] := (1 - X ^ 2) * f.derivative.derivative +
    (C (β - α) - C (α + β + 2) * X) * f.derivative +
    C ((n : ℝ) * ((n : ℝ) + α + β + 1)) * f
  have hL_deg : L.degree < (n : WithBot ℕ) := degree_jacobi_ode_nodal_lt α β hf_mon hf_deg
  have hf_eval : ∀ j : Fin n, f.eval (x j) = 0 := fun j ↦ by
    dsimp [f]; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hL_eval : ∀ j : Fin n,
      L.eval (x j) = 2 * f.derivative.eval (x j) * (1 - x j ^ 2) *
        (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ - (p / (1 - x j) - q / (1 + x j))) := by
    intro j
    have hf''_eq := eval_nodal_second_deriv_eq hx.1.injective j
    have h1m : 1 - x j ≠ 0 := by linarith [(hx.2 j).2]
    have h1p : 1 + x j ≠ 0 := by linarith [(hx.2 j).1]
    have hev : L.eval (x j) =
        (1 - x j ^ 2) * f.derivative.derivative.eval (x j) +
          ((β - α) - (α + β + 2) * x j) * f.derivative.eval (x j) := by
      dsimp only [L]
      simp [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, hf_eval j]
    rw [hev]
    change (1 - x j ^ 2) * (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) +
        ((β - α) - (α + β + 2) * x j) * (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) =
      2 * (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) * (1 - x j ^ 2) *
        (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹ - (p / (1 - x j) - q / (1 + x j)))
    rw [hf''_eq]
    dsimp only [α, β]
    field_simp [h1m, h1p]
    ring
  constructor
  · intro heq
    have hL_zero : L = 0 := eq_zero_of_degree_lt_of_eval_eq_zero hx.1.injective hL_deg
      fun j ↦ by rw [hL_eval j, heq j, sub_self, mul_zero]
    have hf_eq := eq_C_mul_jacobiPoly_of_ode α β n hreg hf_deg.le hL_zero
    have hc_ne : f.coeff n / (jacobiPoly ℝ α β n).coeff n ≠ 0 := by
      have hfcn : f.coeff n = 1 := by rw [← hf_deg]; exact hf_mon.leadingCoeff
      exact div_ne_zero (by rw [hfcn]; exact one_ne_zero)
        (coeff_jacobiPoly_self_ne_zero α β n hreg)
    have hj_mem : ∀ j : Fin n, x j ∈ (jacobiPoly ℝ α β n).roots.toFinset := by
      intro j
      have h0 : (∏ k : Fin n, (X - C (x k))).eval (x j) = 0 := hf_eval j
      rw [hf_eq, eval_mul, eval_C] at h0
      exact Multiset.mem_toFinset.mpr ((mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β n)).mpr
        ((mul_eq_zero.mp h0).resolve_left hc_ne))
    have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_jacobiPoly hα hβ n)
      hj_mem hx.1
    ext j
    simpa [jacobiZero_def, card_roots_toFinset_jacobiPoly hα hβ n] using congrFun huniq j
  · rintro rfl
    have hJ_ode := jacobiPoly_ode ℝ α β n
    have hnodal : (jacobiPoly ℝ α β n) = C ((jacobiPoly ℝ α β n).leadingCoeff) * f :=
      poly_eq_C_leadingCoeff_mul_nodal_of_roots (splits_jacobiPoly hα hβ n)
        (nodup_roots_jacobiPoly hα hβ n) (strictMono_jacobiZero hα hβ n).injective
        fun _ ↦ mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ
    have hlc_ne : (jacobiPoly ℝ α β n).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
    have hL_zero : L = 0 := by
      have hmul : C ((jacobiPoly ℝ α β n).leadingCoeff) * L = 0 := by
        dsimp only [L]; rw [hnodal, derivative_C_mul, derivative_C_mul] at hJ_ode
        linear_combination hJ_ode
      exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr hlc_ne)
    intro j
    have h0 : L.eval (jacobiZero α β n j) = 0 := by rw [hL_zero, eval_zero]
    rw [hL_eval j] at h0
    have hf'_ne : f.derivative.eval (jacobiZero α β n j) ≠ 0 :=
      eval_derivative_prod_X_sub_C_ne_zero hx.1.injective j
    have h1m2 : 1 - jacobiZero α β n j ^ 2 ≠ 0 := by
      have hioo := jacobiZero_mem_Ioo hα hβ n j; nlinarith [hioo.1, hioo.2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hf'_ne) h1m2))

/-- **Stieltjes electrostatic theorem for Jacobi zeros (Szegő Theorem 6.7.1)**: for `p > 0`
and `q > 0`, a configuration `x : Fin n → ℝ` lies in `stieltjesSimplex n` and minimizes
`stieltjesJacobiEnergy p q` on `stieltjesSimplex n` if and only if
`x = jacobiZero (2 * p - 1) (2 * q - 1) n`. -/
theorem stieltjesJacobiEnergy_isMinOn_iff_jacobiZero {n : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (x : Fin n → ℝ) :
    (x ∈ stieltjesSimplex n ∧ IsMinOn (stieltjesJacobiEnergy p q) (stieltjesSimplex n) x) ↔
      x = jacobiZero (2 * p - 1) (2 * q - 1) n := by
  have hnec : ∀ y : Fin n → ℝ,
      y ∈ stieltjesSimplex n → IsMinOn (stieltjesJacobiEnergy p q) (stieltjesSimplex n) y →
        y = jacobiZero (2 * p - 1) (2 * q - 1) n := by
    intro y hy_mem hy_min
    refine (jacobiEquilibrium_iff_jacobiZero hp hq hy_mem).mp fun j ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ Function.update y j t) (y j) :=
      continuousAt_pi.mpr fun i ↦ by
        by_cases hij : i = j
        · subst hij
          exact continuousAt_id.congr
            (Eventually.of_forall fun t ↦ (Function.update_self i t y).symm)
        · simp [hij, continuousAt_const]
    have hupd : Function.update y j (y j) ∈ stieltjesSimplex n := by simpa
    have hnhds : ∀ᶠ t in 𝓝 (y j), Function.update y j t ∈ stieltjesSimplex n :=
      hcont.preimage_mem_nhds ((isOpen_stieltjesSimplex n).mem_nhds hupd)
    have hloc : IsLocalMin (fun t : ℝ ↦ stieltjesJacobiEnergy p q (Function.update y j t))
        (y j) := hnhds.mono fun t ht ↦ by simpa using isMinOn_iff.mp hy_min _ ht
    have hderiv := hloc.hasDerivAt_eq_zero (hasDerivAt_stieltjesJacobiEnergy_update p q hy_mem j)
    linarith
  constructor
  · rintro ⟨hx_mem, hx_min⟩
    exact hnec x hx_mem hx_min
  · rintro rfl
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := exists_isMinOn_stieltjesJacobiEnergy (n := n) hp hq
    have hx₀_eq := hnec x₀ hx₀_mem hx₀_min
    rw [hx₀_eq] at hx₀_mem hx₀_min
    exact ⟨hx₀_mem, hx₀_min⟩

end JacobiElectrostatic

section HermiteElectrostatic

/-- Any polynomial of degree strictly less than `n` solving the `n`-th physicists' Hermite
differential equation vanishes identically over any characteristic-zero field. -/
theorem eq_zero_of_hermite_ode_of_natDegree_lt {K : Type*} [Field K] [CharZero K]
    (n : ℕ) {Q : K[X]} (hdeg : Q.natDegree < n)
    (hode : Q.derivative.derivative + (-2 * X) * Q.derivative + C (2 * (n : K)) * Q = 0) :
    Q = 0 := by
  by_contra hne
  set d := Q.natDegree
  have hcoeff := congrArg (fun R : K[X] ↦ R.coeff d) hode
  have h02 : Q.derivative.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : d < d + 1 + 1), zero_mul, zero_mul]
  have hx1 : (X * Q.derivative).coeff d = (d : K) * Q.coeff d := by
    cases hd : d with
    | zero => simp
    | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [coeff_add, coeff_add, h02, zero_add,
    show (-2 * X) * Q.derivative = C (-2 : K) * (X * Q.derivative) by
      rw [map_neg, map_ofNat]; ring,
    coeff_C_mul, hx1, coeff_C_mul, coeff_zero] at hcoeff
  have hfac : 2 * ((n : K) - (d : K)) * Q.coeff d = 0 := by linear_combination hcoeff
  rcases mul_eq_zero.mp hfac with hnd | hlc
  · rcases mul_eq_zero.mp hnd with h2 | hsub
    · exact two_ne_zero h2
    · exact sub_ne_zero.mpr (Nat.cast_injective.ne hdeg.ne') hsub
  · exact leadingCoeff_ne_zero.mpr hne hlc

/-- Any real polynomial of degree `≤ n` solving the `n`-th physicists' Hermite differential
equation is a constant multiple of `physicistsHermiteR n`. -/
theorem eq_C_mul_physicistsHermiteR_of_ode (n : ℕ) {P : ℝ[X]} (hdeg : P.natDegree ≤ n)
    (hode : P.derivative.derivative + (-2 * X) * P.derivative + C (2 * (n : ℝ)) * P = 0) :
    P = C (P.coeff n / (2 : ℝ) ^ n) * physicistsHermiteR n := by
  set c : ℝ := P.coeff n / (2 : ℝ) ^ n
  set Q : ℝ[X] := P - C c * physicistsHermiteR n
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  have hQ_ode : Q.derivative.derivative + (-2 * X) * Q.derivative +
      C (2 * (n : ℝ)) * Q = 0 := by
    have hH := congrArg (C c * ·) (physicistsHermiteR_ode n)
    simp only [mul_zero] at hH
    dsimp only [Q]
    rw [derivative_sub, derivative_C_mul, derivative_sub, derivative_C_mul]
    linear_combination hode - hH
  have hHc : (physicistsHermiteR n).coeff n = (2 : ℝ) ^ n := by
    have h1 := leadingCoeff_physicistsHermiteR n
    rwa [leadingCoeff, natDegree_physicistsHermiteR] at h1
  have hQ_coeff : Q.coeff n = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_C_mul, hHc, div_mul_cancel₀ _ (pow_ne_zero n two_ne_zero), sub_self]
  have hQ_le : Q.natDegree ≤ n :=
    natDegree_sub_le_iff_left
      ((natDegree_C_mul_le _ _).trans (natDegree_physicistsHermiteR n).le) |>.mpr hdeg
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ_le), hQ_coeff, map_zero]
  · refine eq_zero_of_hermite_ode_of_natDegree_lt n (lt_of_le_of_ne hQ_le fun hnd ↦ ?_) hQ_ode
    have hQne : Q ≠ 0 := fun hz ↦ hn0 (by rw [hz, natDegree_zero] at hnd; exact hnd.symm)
    have hlc := leadingCoeff_ne_zero.mpr hQne
    rw [leadingCoeff, hnd] at hlc
    exact hlc hQ_coeff

private lemma degree_hermite_ode_nodal_lt {K : Type*} [Field K] {n : ℕ}
    {f : K[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = n) :
    (f.derivative.derivative + (-2 * X) * f.derivative + C (2 * (n : K)) * f).degree <
      (n : WithBot ℕ) := by
  set L : K[X] := f.derivative.derivative + (-2 * X) * f.derivative + C (2 * (n : K)) * f
  rcases eq_or_ne n 0 with rfl | hn0
  · have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hf_mon hf_deg
    have hL0 : L = 0 := by simp [L, hf1]
    simp [hL0]
  · refine (degree_lt_iff_coeff_zero L n).mpr fun m hm ↦ ?_
    have hfc : ∀ k, n < k → f.coeff k = 0 := fun k hk ↦
      coeff_eq_zero_of_natDegree_lt (hf_deg.symm ▸ hk)
    have hf''c : ∀ k, n ≤ k → f.derivative.derivative.coeff k = 0 := fun k hk ↦ by
      rw [coeff_derivative, coeff_derivative, hfc (k + 1 + 1) (by omega), zero_mul, zero_mul]
    have hx1 : ∀ k, n ≤ k → (X * f.derivative).coeff k =
        if k = n then (n : K) * f.coeff n else 0 := fun k hk ↦ by
      cases k with
      | zero => omega
      | succ r =>
        rw [coeff_X_mul, coeff_derivative]
        by_cases hkr : r + 1 = n
        · subst hkr; simp; ring
        · simp [hkr, hfc (r + 1) (by omega)]
    dsimp only [L]
    rw [coeff_add, coeff_add,
      show (-2 * X) * f.derivative = C (-2 : K) * (X * f.derivative) by
        rw [map_neg, map_ofNat]; ring,
      coeff_C_mul, hx1 m hm, coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [hf''c n le_rfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; ring
    · rw [hf''c m hgt.le, ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), hfc m hgt]; ring

/-- **Stieltjes electrostatic equilibrium for Hermite zeros**: a strictly increasing `n`-tuple
`x : Fin n → ℝ` satisfies `∑ k ≠ j, (x j - x k)⁻¹ - x j = 0` for all `j : Fin n` if and only
if `x = hermiteZero n`. -/
theorem hermiteEquilibrium_iff_hermiteZero {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    (∀ j : Fin n, (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j = 0) ↔
      x = hermiteZero n := by
  let f : ℝ[X] := ∏ k : Fin n, (X - C (x k))
  have ⟨hf_mon, hf_deg⟩ := nodal_prod_monic_and_natDegree x
  let L : ℝ[X] := f.derivative.derivative + (-2 * X) * f.derivative + C (2 * (n : ℝ)) * f
  have hL_deg : L.degree < (n : WithBot ℕ) := degree_hermite_ode_nodal_lt hf_mon hf_deg
  have hf_eval : ∀ j : Fin n, f.eval (x j) = 0 := fun j ↦ by
    dsimp [f]; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hL_eval : ∀ j : Fin n,
      L.eval (x j) = 2 * f.derivative.eval (x j) *
        ((∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j) := by
    intro j
    have hf''_eq := eval_nodal_second_deriv_eq hx.injective j
    have hev : L.eval (x j) =
        f.derivative.derivative.eval (x j) + (-2 * x j) * f.derivative.eval (x j) := by
      dsimp only [L]; simp [eval_add, eval_mul, eval_neg, eval_ofNat, eval_X, eval_C, hf_eval j]
    rw [hev]
    change (∏ k : Fin n, (X - C (x k))).derivative.derivative.eval (x j) +
        (-2 * x j) * (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) =
      2 * (∏ k : Fin n, (X - C (x k))).derivative.eval (x j) *
        ((∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j)
    rw [hf''_eq]; ring
  constructor
  · intro heq
    have hL_zero : L = 0 := eq_zero_of_degree_lt_of_eval_eq_zero hx.injective hL_deg
      fun j ↦ by rw [hL_eval j, heq j, mul_zero]
    have hf_eq := eq_C_mul_physicistsHermiteR_of_ode n hf_deg.le hL_zero
    have hc_ne : f.coeff n / (2 : ℝ) ^ n ≠ 0 := by
      have hfcn : f.coeff n = 1 := by rw [← hf_deg]; exact hf_mon.leadingCoeff
      exact div_ne_zero (by rw [hfcn]; exact one_ne_zero) (pow_ne_zero n two_ne_zero)
    have hh_mem : ∀ j : Fin n, x j ∈ (physicistsHermiteR n).roots.toFinset := by
      intro j
      have h0 : (∏ k : Fin n, (X - C (x k))).eval (x j) = 0 := hf_eval j
      rw [hf_eq, eval_mul, eval_C] at h0
      exact Multiset.mem_toFinset.mpr ((mem_roots (physicistsHermiteR_ne_zero n)).mpr
        ((mul_eq_zero.mp h0).resolve_left hc_ne))
    have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_physicistsHermiteR n)
      hh_mem hx
    ext j
    simpa [hermiteZero_def] using congrFun huniq j
  · rintro rfl
    have hH_ode := physicistsHermiteR_ode n
    have hnodal : physicistsHermiteR n = C ((2 : ℝ) ^ n) * f := by
      have h := poly_eq_C_leadingCoeff_mul_nodal_of_roots (splits_physicistsHermiteR n)
        (nodup_roots_physicistsHermiteR n) (strictMono_hermiteZero n).injective
        fun _ ↦ mem_roots_physicistsHermiteR_iff_exists_hermiteZero n
      rwa [leadingCoeff_physicistsHermiteR] at h
    have hL_zero : L = 0 := by
      have hmul : C ((2 : ℝ) ^ n) * L = 0 := by
        dsimp only [L]; rw [hnodal, derivative_C_mul, derivative_C_mul] at hH_ode
        linear_combination hH_ode
      exact (mul_eq_zero.mp hmul).resolve_left (C_ne_zero.mpr (pow_ne_zero n two_ne_zero))
    intro j
    have h0 : L.eval (hermiteZero n j) = 0 := by rw [hL_zero, eval_zero]
    rw [hL_eval j] at h0
    have hf'_ne : f.derivative.eval (hermiteZero n j) ≠ 0 :=
      eval_derivative_prod_X_sub_C_ne_zero hx.injective j
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero hf'_ne)

end HermiteElectrostatic

section ConcreteWitnesses

/-- Concrete degree-2 Legendre witness (`α = β = 0`, `p = q = 1 / 2`): the ordered zeros of
`P_2^{(0, 0)}` are `-1 / √3` and `1 / √3`. -/
theorem jacobiZero_legendre_two :
    jacobiZero 0 0 2 0 = -1 / Real.sqrt 3 ∧ jacobiZero 0 0 2 1 = 1 / Real.sqrt 3 := by
  have hev : ∀ t : ℝ, (jacobiPoly ℝ 0 0 2).eval t = (3 / 2 : ℝ) * t ^ 2 - 1 / 2 := fun t ↦ by
    rw [jacobiPoly_def]; simp [Finset.sum_range_succ, Ring.choose]; ring
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let r : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -1 / Real.sqrt 3 else 1 / Real.sqrt 3
  have hr_mem : ∀ i : Fin 2, r i ∈ (jacobiPoly ℝ 0 0 2).roots.toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 2),
      IsRoot.def, hev]
    fin_cases i
    · simp only [r, Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte]
      field_simp [hs3.ne']; nlinarith [hsq3]
    · simp only [r, Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
      field_simp [hs3.ne']; nlinarith [hsq3]
  have hr_mono : StrictMono r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp only [r, Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.mk_one,
        Fin.val_one, one_ne_zero]
      rw [neg_div]; linarith [div_pos one_pos hs3]
    · simp at hij
    · exact absurd hij (lt_irrefl _)
  have hc := card_roots_toFinset_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) 2
  have huniq := Finset.orderEmbOfFin_unique hc hr_mem hr_mono
  exact ⟨by simpa [jacobiZero_def, r, hc] using (congrFun huniq 0).symm,
    by simpa [jacobiZero_def, r, hc] using (congrFun huniq 1).symm⟩

/-- Non-vacuity witness for `stieltjesJacobiEnergy_isMinOn_iff_jacobiZero` at `n = 2`,
`p = q = 1 / 2`: `(-1 / √3, 1 / √3)` lies in `stieltjesSimplex 2` and minimizes the
electrostatic energy `stieltjesJacobiEnergy (1 / 2) (1 / 2)`. -/
theorem stieltjesJacobiEnergy_half_two_isMinOn :
    let x : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -1 / Real.sqrt 3 else 1 / Real.sqrt 3
    x ∈ stieltjesSimplex 2 ∧
      IsMinOn (stieltjesJacobiEnergy (1 / 2) (1 / 2)) (stieltjesSimplex 2) x := by
  intro x
  refine (stieltjesJacobiEnergy_isMinOn_iff_jacobiZero (n := 2) (by norm_num) (by norm_num) x).mpr
    ?_
  ext i; fin_cases i
  · simpa [x] using jacobiZero_legendre_two.1.symm
  · simpa [x] using jacobiZero_legendre_two.2.symm

/-- Concrete degree-2 physicists' Hermite witness: the ordered zeros of `H_2` are
`-1 / √2` and `1 / √2`. -/
theorem hermiteZero_two :
    hermiteZero 2 0 = -1 / Real.sqrt 2 ∧ hermiteZero 2 1 = 1 / Real.sqrt 2 := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h0 := probabilistsHermiteZero_two.1
  have h1 := probabilistsHermiteZero_two.2
  rw [probabilistsHermiteZero_eq_sqrt_two_mul_hermiteZero] at h0 h1
  exact ⟨by field_simp [hs2]; linarith, by field_simp [hs2]; linarith⟩

/-- Non-vacuity witness for `hermiteEquilibrium_iff_hermiteZero` at `n = 2`: the pair
`(-1 / √2, 1 / √2)` is strictly increasing and satisfies the Hermite electrostatic balance. -/
theorem hermiteEquilibrium_two_witness :
    let x : Fin 2 → ℝ := fun i ↦ if i.val = 0 then -1 / Real.sqrt 2 else 1 / Real.sqrt 2
    StrictMono x ∧ ∀ j : Fin 2, (∑ k ∈ Finset.univ.erase j, (x j - x k)⁻¹) - x j = 0 := by
  intro x
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hmono : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · simp only [x, Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.mk_one,
        Fin.val_one, one_ne_zero]
      rw [neg_div]; linarith [div_pos one_pos hs2]
    · simp at hij
    · exact absurd hij (lt_irrefl _)
  have heq : x = hermiteZero 2 := by
    ext i; fin_cases i
    · simpa [x] using hermiteZero_two.1.symm
    · simpa [x] using hermiteZero_two.2.symm
  exact ⟨hmono, (hermiteEquilibrium_iff_hermiteZero hmono).mpr heq⟩

end ConcreteWitnesses

end Polynomial
