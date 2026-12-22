module

public import PaperLib.RingTheory.EtaleOrder.HomothetyZeta
public import PaperLib.RingTheory.EtaleOrder.MonogenicDuality

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Algebra.Polynomial.Reverse

/-!
# Rationality and Functional Equation of Monogenic Order Zeta Functions

For a nonarchimedean local field $K$ with valuation ring $\mathcal{O}_K$ and residue cardinality
$q = |\kappa_K| \ge 2$, a nonempty finite family $(L_i)_{i \in \iota}$ of local field extensions of
$K$ with compatible valuations and residue degrees $f_i = [\kappa_{L_i} : \kappa_K] \ge 1$, and a
monogenic $\mathcal{O}_K$-order $\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L =
\prod_{i \in \iota} \mathcal{O}_{L_i}$ spanning $\prod_{i \in \iota} L_i$ of index
$[\mathcal{O}_L : \Lambda] = q^n$ ($n \in \mathbb{N}$), this module establishes Yun's rationality
and functional equation theorem for the ideal-counting zeta function $\zeta_\Lambda(s)$ under
standard Lean axioms:

1. **Product Euler denominator and completed zeta function** (`EtaleOrder.prodEulerDenom`,
   `EtaleOrder.completedIdealZeta`): $\Delta_{L/K}(s) = \prod_{i \in \iota} (1 - q^{-f_i s})$ and
   $\widehat{\zeta}_{\Lambda, n}(s) = q^{n s} \Delta_{L/K}(s) \zeta_\Lambda(s)$, with nonvanishing
   of $\Delta_{L/K}(s)$ on $\mathrm{Re}(s) > 0$.
2. **Integrality, uniqueness, degree, and reciprocal coefficient symmetry**
   (`EtaleOrder.existsUnique_monogenicZetaPoly`, `EtaleOrder.monogenicZetaPoly`,
   `EtaleOrder.monogenicZetaPoly_eval_zero`, `EtaleOrder.monogenicZetaPoly_natDegree`,
   `EtaleOrder.monogenicZetaPoly_coeff_symm`): absolute convergence of $\zeta_\Lambda(s)$ for
   $\mathrm{Re}(s) > 0$, existence and uniqueness of $P_\Lambda(X) \in \mathbb{Z}[X]$ satisfying
   $\Delta_{L/K}(s) \zeta_\Lambda(s) = P_\Lambda(q^{-s})$, constant term $P_\Lambda(0) = 1$, exact
   degree $\deg P_\Lambda = 2 n$, and $P_\Lambda^{(2 n - k)} q^k = P_\Lambda^{(k)} q^n$ for all
   $0 \le k \le 2 n$.
3. **Functional equations and triadic benchmarks** (`EtaleOrder.monogenicZetaPoly_functional_eq`,
   `EtaleOrder.monogenicZetaPoly_functional_eq_complex`,
   `EtaleOrder.completedIdealZeta_functional_eq`,
   `EtaleOrder.monogenicZetaPoly_maximal_padic_three`,
   `EtaleOrder.monogenicZetaPoly_splitTriadicOrder`): algebraic functional equation over any field
   $E$ with $q \ne 0$, complex meromorphic symmetry $q^{n s} P_\Lambda(q^{-s}) = q^{n (1 - s)}
   P_\Lambda(q^{-(1 - s)})$, critical-strip symmetry $\widehat{\zeta}_{\Lambda, n}(s) =
   \widehat{\zeta}_{\Lambda, n}(1 - s)$, and concrete evaluations on $\mathbb{Q}_3$ ($n = 0$) and
   $\mathbb{Z}_3[(3, 0)] \subseteq \mathbb{Q}_3 \times \mathbb{Q}_3$ ($n = 1$).

## Main declarations

- `EtaleOrder.prodEulerDenom`, `EtaleOrder.prodEulerDenom_ne_zero`,
  `EtaleOrder.completedIdealZeta`: product Euler denominator and completed order zeta function.
- `EtaleOrder.summable_idealZeta_of_re_pos`, `EtaleOrder.existsUnique_monogenicZetaPoly`,
  `EtaleOrder.monogenicZetaPoly`, `EtaleOrder.monogenicZetaPoly_spec`: absolute convergence and
  unique integer zeta polynomial $P_\Lambda \in \mathbb{Z}[X]$.
- `EtaleOrder.monogenicZetaPoly_eval_zero`, `EtaleOrder.monogenicZetaPoly_natDegree`,
  `EtaleOrder.monogenicZetaPoly_coeff_symm`: $P_\Lambda(0) = 1$, $\deg P_\Lambda = 2 n$, and
  palindromic $q$-power coefficient symmetry.
- `EtaleOrder.monogenicZetaPoly_functional_eq`,
  `EtaleOrder.monogenicZetaPoly_functional_eq_complex`,
  `EtaleOrder.completedIdealZeta_functional_eq`: field, complex, and completed functional equations.
- `EtaleOrder.monogenicZetaPoly_maximal_padic_three`, `EtaleOrder.idealZeta_maximal_padic_three`,
  `EtaleOrder.splitTriadicOrder`, `EtaleOrder.natCard_quotient_splitTriadicOrder`,
  `EtaleOrder.monogenicZetaPoly_splitTriadicOrder`: triadic maximal and split order benchmarks.

## Source correspondence

- `sec:mz-monogenic-zeta`: module overview of monogenic order zeta rationality and functional
  equation.
- `def:mz-euler-and-completed-zeta`: `EtaleOrder.prodEulerDenom`, `EtaleOrder.prodEulerDenom_def`,
  `EtaleOrder.completedIdealZeta`, `EtaleOrder.completedIdealZeta_def`.
- `thm:mz-yun-rationality-functional-eq`: `EtaleOrder.prodEulerDenom_ne_zero`,
  `EtaleOrder.summable_idealZeta_of_re_pos`, `EtaleOrder.existsUnique_monogenicZetaPoly`,
  `EtaleOrder.monogenicZetaPoly`, `EtaleOrder.monogenicZetaPoly_spec`,
  `EtaleOrder.monogenicZetaPoly_eval_zero`, `EtaleOrder.monogenicZetaPoly_natDegree`,
  `EtaleOrder.monogenicZetaPoly_coeff_symm`, `EtaleOrder.monogenicZetaPoly_functional_eq`,
  `EtaleOrder.monogenicZetaPoly_functional_eq_complex`,
  `EtaleOrder.completedIdealZeta_functional_eq`.
- `cor:mz-triadic-benchmarks`: `EtaleOrder.adjoin_zero_eq_prodIntegerOrder_padic_three`,
  `EtaleOrder.span_prodIntegerOrder_padic_three`,
  `EtaleOrder.monogenicZetaPoly_maximal_padic_three`, `EtaleOrder.idealZeta_maximal_padic_three`,
  `EtaleOrder.splitTriadicOrder`, `EtaleOrder.splitTriadicOrder_def`,
  `EtaleOrder.gen_mem_prodIntegerOrder_splitTriadic`, `EtaleOrder.span_splitTriadicOrder`,
  `EtaleOrder.natCard_quotient_splitTriadicOrder`, `EtaleOrder.monogenicZetaPoly_splitTriadicOrder`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField Polynomial Filter Topology
open scoped BigOperators Pointwise LaurentPolynomial

namespace EtaleOrder

/-! ### 1. Product Euler denominator and complex power identities -/

section EulerAndCompletedZeta

variable {ι : Type*} [Fintype ι]
variable (K : Type*) (L : ι → Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

local instance instModuleFiniteKLMZ (i : ι) : Module.Finite K (L i) :=
  TauCeti.finite_of_valuativeExtension K (L i)

/-- The product Euler denominator $\Delta_{L/K}(s) = \prod_{i \in \iota} (1 - q^{-f_i s})$. -/
noncomputable def prodEulerDenom (s : ℂ) : ℂ :=
  ∏ i : ι, (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K (L i) : ℂ) * s))

/-- Explicit product formula for `EtaleOrder.prodEulerDenom`. -/
theorem prodEulerDenom_def (s : ℂ) :
    prodEulerDenom K L s =
      ∏ i : ι, (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K (L i) : ℂ) * s)) := rfl

/-- The completed order zeta function $\widehat{\zeta}_{\Lambda, n}(s) = q^{n s} \Delta_{L/K}(s)
\zeta_\Lambda(s)$. -/
noncomputable def completedIdealZeta (Λ : Subalgebra 𝒪[K] (∀ i, L i)) (n : ℕ) (s : ℂ) : ℂ :=
  (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * s) * prodEulerDenom K L s * Ideal.idealZeta Λ s

/-- Explicit formula for `EtaleOrder.completedIdealZeta`. -/
theorem completedIdealZeta_def (Λ : Subalgebra 𝒪[K] (∀ i, L i)) (n : ℕ) (s : ℂ) :
    completedIdealZeta K L Λ n s =
      (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * s) * prodEulerDenom K L s * Ideal.idealZeta Λ s := rfl

variable {K L}

private lemma natCast_cpow_eq_exp {q : ℕ} (hq : 0 < q) (z : ℂ) :
    (q : ℂ) ^ z = Complex.exp ((Real.log q : ℂ) * z) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hqR.ne'), ← Complex.ofReal_log hqR.le]

private lemma natCast_cpow_nat_mul {q : ℕ} (hq : 0 < q) (m : ℕ) (z : ℂ) :
    (q : ℂ) ^ ((m : ℂ) * z) = ((q : ℂ) ^ z) ^ m := by
  rw [natCast_cpow_eq_exp hq, natCast_cpow_eq_exp hq, ← Complex.exp_natCast_mul]
  exact congrArg Complex.exp (by ring)

private lemma natCast_cpow_neg_nat_mul {q : ℕ} (hq : 0 < q) (m : ℕ) (s : ℂ) :
    (q : ℂ) ^ (-(m : ℂ) * s) = ((q : ℂ) ^ (-s)) ^ m := by
  rw [show -(m : ℂ) * s = (m : ℂ) * (-s) by ring, natCast_cpow_nat_mul hq m (-s)]

private lemma prodEulerDenom_eq_prod_pow (s : ℂ) :
    prodEulerDenom K L s =
      ∏ i : ι, (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ TauCeti.inertiaDegree K (L i)) := by
  rw [prodEulerDenom_def]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [natCast_cpow_neg_nat_mul (Nat.card_pos (α := 𝓀[K]))]

/-- For $\mathrm{Re}(s) > 0$, the product Euler denominator $\Delta_{L/K}(s)$ is nonzero. -/
theorem prodEulerDenom_ne_zero {s : ℂ} (hs : 0 < s.re) : prodEulerDenom K L s ≠ 0 := by
  rw [prodEulerDenom_def, Finset.prod_ne_zero_iff]
  intro i _
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Finite.one_lt_card (α := 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := by linarith
  have hfi : 0 < TauCeti.inertiaDegree K (L i) := TauCeti.inertiaDegree_pos
  have hre : (-(TauCeti.inertiaDegree K (L i) : ℂ) * s).re < 0 := by
    have hre_eq : (-(TauCeti.inertiaDegree K (L i) : ℂ) * s).re =
        -(TauCeti.inertiaDegree K (L i) : ℝ) * s.re := by simp
    rw [hre_eq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hfi)) hs
  have hnorm : ‖(Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K (L i) : ℂ) * s)‖ < 1 := by
    rw [show (Nat.card 𝓀[K] : ℂ) = ((Nat.card 𝓀[K] : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 hre
  intro h0
  have heq : (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K (L i) : ℂ) * s) = 1 :=
    (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

end EulerAndCompletedZeta

/-! ### 2. Power-series integrality and polynomial degree-symmetry algebra -/

section LaurentToPoly

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℕ → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ a ∈ s, f a k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma eval₂_real_eq {r : ℝ} (hr : r ≠ 0) (P : ℚ[T;T⁻¹]) :
    LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
        (Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr)) P =
      ((P.coeff.sum fun n c ↦ (c : ℝ) * r ^ n : ℝ) : ℂ) := by
  rw [LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum, Finsupp.sum, Finsupp.sum,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Rat.smul_def, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  push_cast
  rfl

private lemma laurent_integrality_from_power_series {q : ℕ} (hq : 1 < q) {P : ℚ[T;T⁻¹]}
    {b : ℕ → ℤ} (hb0 : b 0 = 1)
    (hsum : ∀ k : ℕ, 1 ≤ k →
      Summable (fun m : ℕ ↦ ‖(b m : ℝ) * (((q : ℝ) ^ k)⁻¹) ^ m‖))
    (heq : ∀ k : ℕ, 1 ≤ k →
      (P.coeff.sum fun n c ↦ (c : ℝ) * (((q : ℝ) ^ k)⁻¹) ^ n) =
        ∑' m : ℕ, (b m : ℝ) * (((q : ℝ) ^ k)⁻¹) ^ m) :
    (∀ n : ℤ, n < 0 → P.coeff n = 0) ∧ (∀ m : ℕ, P.coeff (m : ℤ) = (b m : ℚ)) ∧ P.coeff 0 = 1 := by
  classical
  have hqR1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hqR0 : (0 : ℝ) < q := by linarith
  have hr_pos : ∀ k : ℕ, 0 < ((q : ℝ) ^ k)⁻¹ := fun k ↦ inv_pos.mpr (pow_pos hqR0 k)
  let rseq : ℕ → ℝ := fun k ↦ ((q : ℝ) ^ (k + 1))⁻¹
  have hrseq_tendsto : Tendsto rseq atTop (𝓝 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hqR0.le)
      (inv_lt_one_of_one_lt₀ hqR1)).comp (tendsto_add_atTop_nat 1)).congr
      fun k ↦ by dsimp [rseq]; rw [inv_pow]
  have hle_r : ∀ k : ℕ, rseq k ≤ rseq 0 := fun k ↦
    inv_anti₀ (pow_pos hqR0 1) (pow_le_pow_right₀ hqR1.le (by omega))
  have hneg : ∀ n : ℤ, n < 0 → P.coeff n = 0 := by
    by_contra hnot; push Not at hnot
    have hfilt : (P.coeff.support.filter (· < 0)).Nonempty :=
      let ⟨n, hn_lt, hn_ne⟩ := hnot
      ⟨n, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hn_ne, hn_lt⟩⟩
    set n₀ := (P.coeff.support.filter (· < 0)).min' hfilt
    have hn₀_mem := Finset.mem_filter.mp (Finset.min'_mem _ hfilt)
    have hn₀_ne : (P.coeff n₀ : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hn₀_mem.1)
    have hle_n₀ : ∀ n ∈ P.coeff.support, n₀ ≤ n := fun n hn ↦ by
      by_cases hlt : n < 0
      · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hn, hlt⟩)
      · omega
    have hmul_lhs : Tendsto (fun k : ℕ ↦ (rseq k) ^ (-n₀) *
        (P.coeff.sum fun n c ↦ (c : ℝ) * (rseq k) ^ n)) atTop (𝓝 (P.coeff n₀ : ℝ)) := by
      have hcongr : (fun k : ℕ ↦ (rseq k) ^ (-n₀) *
            (P.coeff.sum fun n c ↦ (c : ℝ) * (rseq k) ^ n)) =
          fun k : ℕ ↦ (P.coeff n₀ : ℝ) + ∑ n ∈ P.coeff.support.erase n₀,
            (P.coeff n : ℝ) * (rseq k) ^ (n - n₀).toNat := by
        ext k; rw [Finsupp.sum, Finset.mul_sum, ← Finset.add_sum_erase _ _ hn₀_mem.1]
        have hhead : (rseq k) ^ (-n₀) * ((P.coeff n₀ : ℝ) * (rseq k) ^ n₀) = (P.coeff n₀ : ℝ) := by
          rw [mul_left_comm, ← zpow_add₀ (hr_pos (k + 1)).ne', neg_add_cancel, zpow_zero, mul_one]
        rw [hhead]
        congr 1
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hle := hle_n₀ n (Finset.mem_erase.mp hn).2
        rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hle), sub_eq_add_neg,
          zpow_add₀ (hr_pos (k + 1)).ne']; ring
      rw [hcongr]
      simpa using tendsto_const_nhds.add
        (tendsto_finset_sum_zero (P.coeff.support.erase n₀) fun n hn ↦ by
          obtain ⟨hne_n, hn_supp⟩ := Finset.mem_erase.mp hn
          have hle := hle_n₀ n hn_supp
          have hpos_exp : (n - n₀).toNat ≠ 0 := by omega
          have hp := (hrseq_tendsto.pow (n - n₀).toNat).const_mul (P.coeff n : ℝ)
          rwa [zero_pow hpos_exp, mul_zero] at hp)
    let C : ℝ := ∑' m : ℕ, ‖(b m : ℝ) * (rseq 0) ^ m‖
    have hC : ∀ k : ℕ, |∑' m : ℕ, (b m : ℝ) * (rseq k) ^ m| ≤ C := fun k ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (hsum (k + 1) (by omega))).trans
        ((hsum (k + 1) (by omega)).tsum_le_tsum (fun m ↦ ?_) (hsum 1 le_rfl))
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg (hr_pos (k + 1)).le m),
        Real.norm_of_nonneg (pow_nonneg (hr_pos 1).le m)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr_pos (k + 1)).le (hle_r k) m)
        (norm_nonneg _)
    have hpos_n0 : (-n₀).toNat ≠ 0 := by omega
    have hmul_rhs : Tendsto (fun k : ℕ ↦ (rseq k) ^ (-n₀) *
        ∑' m : ℕ, (b m : ℝ) * (rseq k) ^ m) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa [zero_pow hpos_n0] using (hrseq_tendsto.pow (-n₀).toNat).mul_const C)
      have hrk0 : 0 ≤ rseq k := (hr_pos (k + 1)).le
      rw [norm_mul, Real.norm_eq_abs ((rseq k) ^ (-n₀)),
        show (rseq k) ^ (-n₀) = (rseq k) ^ (-n₀).toNat by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)],
        abs_of_nonneg (pow_nonneg hrk0 (-n₀).toNat), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC k) (pow_nonneg hrk0 (-n₀).toNat)
    have heq_seq : (fun k : ℕ ↦ (rseq k) ^ (-n₀) *
          (P.coeff.sum fun n c ↦ (c : ℝ) * (rseq k) ^ n)) =
        fun k : ℕ ↦ (rseq k) ^ (-n₀) * ∑' m : ℕ, (b m : ℝ) * (rseq k) ^ m :=
      funext fun k ↦ by rw [heq (k + 1) (by omega)]
    rw [heq_seq] at hmul_lhs
    exact hn₀_ne (tendsto_nhds_unique hmul_lhs hmul_rhs)
  have hP_nat : ∀ r : ℝ, (P.coeff.sum fun n c ↦ (c : ℝ) * r ^ n) =
      ∑ n ∈ P.coeff.support, (P.coeff n : ℝ) * r ^ n.toNat := fun r ↦ by
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnn : 0 ≤ n := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hn (hneg n hlt)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
  have hcoeff : ∀ m : ℕ, P.coeff (m : ℤ) = (b m : ℚ) := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind M ih =>
      have hdiff_eq : ∀ k : ℕ, (P.coeff (M : ℤ) : ℝ) - (b M : ℝ) +
            (∑ n ∈ P.coeff.support.filter (fun n ↦ (M : ℤ) < n),
              (P.coeff n : ℝ) * (rseq k) ^ (n.toNat - M)) =
          ∑' j : ℕ, (b (j + (M + 1)) : ℝ) * (rseq k) ^ (j + 1) := fun k ↦ by
        have hrM0 : (rseq k) ^ M ≠ 0 := pow_ne_zero M (hr_pos (k + 1)).ne'
        have hk_eq := heq (k + 1) (by omega)
        rw [hP_nat (rseq k)] at hk_eq
        have hsk : Summable (fun j : ℕ ↦ (b j : ℝ) * (rseq k) ^ j) :=
          Summable.of_norm (hsum (k + 1) (by omega))
        rw [← hsk.sum_add_tsum_nat_add (M + 1)] at hk_eq
        have hsplitP : (∑ n ∈ P.coeff.support, (P.coeff n : ℝ) * (rseq k) ^ n.toNat) =
            (∑ j ∈ Finset.range (M + 1), (P.coeff (j : ℤ) : ℝ) * (rseq k) ^ j) +
              ∑ n ∈ P.coeff.support.filter (fun n ↦ (M : ℤ) < n),
                (P.coeff n : ℝ) * (rseq k) ^ n.toNat := by
          rw [← Finset.sum_filter_add_sum_filter_not P.coeff.support (fun n ↦ n ≤ (M : ℤ))]
          congr 1
          · have hmap : P.coeff.support.filter (fun n ↦ n ≤ (M : ℤ)) =
                ((Finset.range (M + 1)).filter (fun j : ℕ ↦ P.coeff (j : ℤ) ≠ 0)).map
                  ⟨Nat.cast, Nat.cast_injective⟩ := by
              ext n; simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_map,
                Finset.mem_range, Function.Embedding.coeFn_mk]
              refine ⟨fun ⟨hne, hle⟩ ↦ ?_, fun ⟨j, ⟨hj_lt, hne⟩, hjn⟩ ↦ ?_⟩
              · have hnn : 0 ≤ n := not_lt.mp fun hlt ↦ hne (hneg n hlt)
                exact ⟨n.toNat, ⟨by omega, by rwa [Int.toNat_of_nonneg hnn]⟩,
                  Int.toNat_of_nonneg hnn⟩
              · subst hjn; exact ⟨hne, by omega⟩
            rw [hmap, Finset.sum_map, Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ ↦ by
              by_cases hPj : P.coeff (j : ℤ) = 0 <;> simp [hPj]
          · congr 1; ext n; simp [not_le]
        rw [hsplitP, Finset.sum_range_succ, Finset.sum_range_succ] at hk_eq
        have hlow : (∑ j ∈ Finset.range M, (P.coeff (j : ℤ) : ℝ) * (rseq k) ^ j) =
            ∑ j ∈ Finset.range M, (b j : ℝ) * (rseq k) ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), Rat.cast_intCast]
        rw [hlow] at hk_eq
        refine mul_left_cancel₀ hrM0 ?_
        have hlhs : ((rseq k) ^ M) * ((P.coeff (M : ℤ) : ℝ) - (b M : ℝ) +
              ∑ n ∈ P.coeff.support.filter (fun n ↦ (M : ℤ) < n),
                (P.coeff n : ℝ) * (rseq k) ^ (n.toNat - M)) =
            ((P.coeff (M : ℤ) : ℝ) - (b M : ℝ)) * (rseq k) ^ M +
              ∑ n ∈ P.coeff.support.filter (fun n ↦ (M : ℤ) < n),
                (P.coeff n : ℝ) * (rseq k) ^ n.toNat := by
          rw [mul_add, mul_comm ((rseq k) ^ M), Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hgt := (Finset.mem_filter.mp hn).2
          rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]
        have hrhs : ((rseq k) ^ M) * (∑' j : ℕ, (b (j + (M + 1)) : ℝ) * (rseq k) ^ (j + 1)) =
            ∑' j : ℕ, (b (j + (M + 1)) : ℝ) * (rseq k) ^ (j + (M + 1)) := by
          rw [← tsum_mul_left]
          exact tsum_congr fun j ↦ by
            rw [mul_left_comm, ← pow_add, show M + (j + 1) = j + (M + 1) by omega]
        linarith
      have hlhs_lim : Tendsto (fun k : ℕ ↦ (P.coeff (M : ℤ) : ℝ) - (b M : ℝ) +
            ∑ n ∈ P.coeff.support.filter (fun n ↦ (M : ℤ) < n),
              (P.coeff n : ℝ) * (rseq k) ^ (n.toNat - M)) atTop
          (𝓝 ((P.coeff (M : ℤ) : ℝ) - (b M : ℝ))) := by
        simpa using tendsto_const_nhds.add
          (tendsto_finset_sum_zero (P.coeff.support.filter (fun n ↦ (M : ℤ) < n)) fun n hn ↦ by
            have hgt := (Finset.mem_filter.mp hn).2
            have hpos_e : n.toNat - M ≠ 0 := by omega
            have hp := (hrseq_tendsto.pow (n.toNat - M)).const_mul (P.coeff n : ℝ)
            rwa [zero_pow hpos_e, mul_zero] at hp)
      have htail_norm : Summable (fun j : ℕ ↦ ‖(b (j + (M + 1)) : ℝ) * (rseq 0) ^ j‖) := by
        have hs0 := (_root_.summable_nat_add_iff (M + 1)).mpr (hsum 1 le_rfl)
        refine (hs0.mul_left (((rseq 0) ^ (M + 1))⁻¹)).congr fun j ↦ ?_
        have hr0_nn : 0 ≤ rseq 0 := (hr_pos 1).le
        have hr1_ne : (rseq 0) ^ (M + 1) ≠ 0 := pow_ne_zero _ (hr_pos 1).ne'
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hr0_nn _),
          Real.norm_of_nonneg (pow_nonneg hr0_nn _), pow_add (rseq 0) j (M + 1),
          show ((rseq 0) ^ (M + 1))⁻¹ * (‖(b (j + (M + 1)) : ℝ)‖ *
              ((rseq 0) ^ j * (rseq 0) ^ (M + 1))) =
            ‖(b (j + (M + 1)) : ℝ)‖ * (rseq 0) ^ j *
              ((rseq 0) ^ (M + 1) * ((rseq 0) ^ (M + 1))⁻¹) by ring,
          mul_inv_cancel₀ hr1_ne, mul_one]
      have hrhs_lim : Tendsto (fun k : ℕ ↦
          ∑' j : ℕ, (b (j + (M + 1)) : ℝ) * (rseq k) ^ (j + 1)) atTop (𝓝 0) := by
        let C1 : ℝ := ∑' j : ℕ, ‖(b (j + (M + 1)) : ℝ) * (rseq 0) ^ j‖
        refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using hrseq_tendsto.mul_const C1)
        have hrk0 : 0 ≤ rseq k := (hr_pos (k + 1)).le
        have hr0_nn : 0 ≤ rseq 0 := (hr_pos 1).le
        have hterm_le : ∀ j : ℕ, ‖(b (j + (M + 1)) : ℝ) * (rseq k) ^ (j + 1)‖ ≤
            rseq k * ‖(b (j + (M + 1)) : ℝ) * (rseq 0) ^ j‖ := fun j ↦ by
          rw [pow_succ, show (b (j + (M + 1)) : ℝ) * ((rseq k) ^ j * rseq k) =
              rseq k * ((b (j + (M + 1)) : ℝ) * (rseq k) ^ j) by ring,
            norm_mul, Real.norm_of_nonneg hrk0, norm_mul, norm_mul,
            Real.norm_of_nonneg (pow_nonneg hrk0 j), Real.norm_of_nonneg (pow_nonneg hr0_nn j)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrk0 (hle_r k) j) (norm_nonneg _)) hrk0
        have hsk_tail := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          (htail_norm.mul_left (rseq k))
        exact (norm_tsum_le_tsum_norm hsk_tail).trans
          ((hsk_tail.tsum_le_tsum hterm_le (htail_norm.mul_left (rseq k))).trans tsum_mul_left.le)
      rw [funext hdiff_eq] at hlhs_lim
      have hcast : ((P.coeff (M : ℤ) : ℚ) : ℝ) = (((b M : ℤ) : ℚ) : ℝ) := by
        simpa using sub_eq_zero.mp (tendsto_nhds_unique hlhs_lim hrhs_lim)
      exact Rat.cast_injective hcast
  exact ⟨hneg, hcoeff, by simpa [hb0] using hcoeff 0⟩

private lemma exists_int_poly_of_laurent {P : ℚ[T;T⁻¹]} {b : ℕ → ℤ}
    (hneg : ∀ n : ℤ, n < 0 → P.coeff n = 0) (hb : ∀ m : ℕ, P.coeff (m : ℤ) = (b m : ℚ)) :
    ∃ Q : ℤ[X], (∀ m : ℕ, Q.coeff m = b m) ∧
      ∀ x : ℂˣ, LaurentPolynomial.eval₂ (algebraMap ℚ ℂ) x P = Polynomial.aeval (x : ℂ) Q := by
  classical
  let Q : ℤ[X] := ∑ n ∈ P.coeff.support, Polynomial.monomial n.toNat (b n.toNat)
  have hsupp_eq : ∀ m : ℕ, (m : ℤ) ∈ P.coeff.support ↔ b m ≠ 0 := fun m ↦ by
    rw [Finsupp.mem_support_iff, hb m, ne_eq, Int.cast_eq_zero]
  have hcoeff : ∀ m : ℕ, Q.coeff m = b m := fun m ↦ by
    change (Polynomial.lcoeff ℤ m) Q = b m
    rw [map_sum (Polynomial.lcoeff ℤ m)]
    by_cases hbm : b m = 0
    · rw [hbm]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      change (Polynomial.monomial n.toNat (b n.toNat)).coeff m = 0
      rw [Polynomial.coeff_monomial]; by_cases hnm : n.toNat = m <;> simp [hnm, hbm]
    · rw [Finset.sum_eq_single (m : ℤ)]
      · change (Polynomial.monomial (m : ℤ).toNat (b (m : ℤ).toNat)).coeff m = b m
        rw [Int.toNat_natCast, Polynomial.coeff_monomial_same]
      · intro n hn hne
        have hnn : 0 ≤ n := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hn (hneg n hlt)
        have hne_nat : n.toNat ≠ m := fun he ↦ hne (by rw [← he, Int.toNat_of_nonneg hnn])
        change (Polynomial.monomial n.toNat (b n.toNat)).coeff m = 0
        rw [Polynomial.coeff_monomial]; simp [hne_nat]
      · intro hnot; exact absurd ((hsupp_eq m).mpr hbm) hnot
  refine ⟨Q, hcoeff, fun x ↦ ?_⟩
  rw [LaurentPolynomial.eval₂_eq_smeval, LaurentPolynomial.smeval_eq_sum, Finsupp.sum,
    Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hmap : P.coeff.support = Q.support.map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext n; simp only [Finset.mem_map, Polynomial.mem_support_iff, Function.Embedding.coeFn_mk]
    refine ⟨fun hn ↦ ?_, fun ⟨m, hm, hmn⟩ ↦ ?_⟩
    · have hnn : 0 ≤ n := not_lt.mp fun hlt ↦ Finsupp.mem_support_iff.mp hn (hneg n hlt)
      exact ⟨n.toNat, by
        rw [hcoeff]; exact (hsupp_eq n.toNat).mp (by rwa [Int.toNat_of_nonneg hnn]),
        Int.toNat_of_nonneg hnn⟩
    · subst hmn; rw [hcoeff] at hm; exact (hsupp_eq m).mpr hm
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp; rw [hb m, hcoeff m, Rat.smul_def, Units.val_zpow_eq_zpow_val, zpow_natCast]
  simp [mul_comm]

private lemma eq_of_aeval_eq_on_ne_zero {Q₁ Q₂ : ℂ[X]}
    (h : ∀ x : ℂ, x ≠ 0 → Q₁.eval x = Q₂.eval x) : Q₁ = Q₂ := by
  by_contra hne
  have hsub0 : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
  let seq : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)
  have hroot : ∀ k : ℕ, (Q₁ - Q₂).eval (seq k) = 0 := fun k ↦ by
    have hk0 : seq k ≠ 0 := by dsimp [seq]; exact_mod_cast Nat.succ_ne_zero k
    rw [Polynomial.eval_sub, h (seq k) hk0, sub_self]
  let toRoot : ℕ → {z : ℂ // z ∈ (Q₁ - Q₂).roots.toFinset} := fun k ↦
    ⟨seq k, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub0).mpr (hroot k))⟩
  have _ : Finite ℕ := Finite.of_injective toRoot fun k₁ k₂ hk ↦
    Nat.succ_injective (Nat.cast_injective (congrArg Subtype.val hk))
  exact not_finite ℕ

private lemma poly_degree_and_symm_of_functional_eq {q n : ℕ} (hq : 1 < q) {Q : ℤ[X]}
    (hQ0 : Q.coeff 0 = 1)
    (hfeq : ∀ x : ℂ, x ≠ 0 →
      ((q : ℂ) * x ^ 2) ^ n * Polynomial.aeval (((q : ℂ) * x)⁻¹) Q = Polynomial.aeval x Q) :
    Q.natDegree = 2 * n ∧
      ∀ k : ℕ, k ≤ 2 * n → Q.coeff (2 * n - k) * (q : ℤ) ^ k = Q.coeff k * (q : ℤ) ^ n := by
  have hqC0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqZ0 : (q : ℤ) ≠ 0 := by omega
  set D := max Q.natDegree (2 * n)
  let Lpoly : ℂ[X] := ∑ m ∈ Finset.range (D + 1),
    Polynomial.monomial (2 * n + D - m) ((Q.coeff m : ℂ) * (q : ℂ) ^ (n + D - m))
  let Rpoly : ℂ[X] := ∑ m ∈ Finset.range (D + 1),
    Polynomial.monomial (D + m) ((Q.coeff m : ℂ) * (q : ℂ) ^ D)
  have hQ_aeval : ∀ z : ℂ, Polynomial.aeval z Q =
      ∑ m ∈ Finset.range (D + 1), (Q.coeff m : ℂ) * z ^ m := fun z ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ)
      (Nat.lt_succ_of_le (le_max_left Q.natDegree (2 * n)))]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [eq_intCast]
  have hLR_eq : Lpoly = Rpoly := by
    refine eq_of_aeval_eq_on_ne_zero fun x hx ↦ ?_
    have hqx0 : (q : ℂ) * x ≠ 0 := mul_ne_zero hqC0 hx
    have hevalL : Lpoly.eval x =
        ((q : ℂ) * x) ^ D * (((q : ℂ) * x ^ 2) ^ n * Polynomial.aeval (((q : ℂ) * x)⁻¹) Q) := by
      change (Polynomial.evalRingHom x) Lpoly = _
      rw [map_sum (Polynomial.evalRingHom x), hQ_aeval, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      change (Polynomial.monomial (2 * n + D - m)
          ((Q.coeff m : ℂ) * (q : ℂ) ^ (n + D - m))).eval x = _
      rw [Polynomial.eval_monomial]
      refine mul_right_cancel₀ (pow_ne_zero m hqx0) ?_
      have hcancel : (((q : ℂ) * x)⁻¹) ^ m * ((q : ℂ) * x) ^ m = 1 := by
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero m hqx0)]
      calc (Q.coeff m : ℂ) * (q : ℂ) ^ (n + D - m) * x ^ (2 * n + D - m) * ((q : ℂ) * x) ^ m
          = (Q.coeff m : ℂ) * (((q : ℂ) ^ (n + D - m) * (q : ℂ) ^ m) *
              (x ^ (2 * n + D - m) * x ^ m)) := by rw [mul_pow (q : ℂ) x m]; ring
        _ = (Q.coeff m : ℂ) * ((q : ℂ) ^ (n + D) * x ^ (2 * n + D)) *
              ((((q : ℂ) * x)⁻¹) ^ m * ((q : ℂ) * x) ^ m) := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
              hcancel, mul_one]
        _ = ((q : ℂ) * x) ^ D * (((q : ℂ) * x ^ 2) ^ n * ((Q.coeff m : ℂ) *
              (((q : ℂ) * x)⁻¹) ^ m)) * ((q : ℂ) * x) ^ m := by
            rw [mul_pow (q : ℂ) x D, mul_pow (q : ℂ) (x ^ 2) n, ← pow_mul x 2 n,
              pow_add (q : ℂ) n D, pow_add x (2 * n) D]; ring
    have hevalR : Rpoly.eval x = ((q : ℂ) * x) ^ D * Polynomial.aeval x Q := by
      change (Polynomial.evalRingHom x) Rpoly = _
      rw [map_sum (Polynomial.evalRingHom x), hQ_aeval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change (Polynomial.monomial (D + m) ((Q.coeff m : ℂ) * (q : ℂ) ^ D)).eval x = _
      rw [Polynomial.eval_monomial, mul_pow (q : ℂ) x D, pow_add x D m]; ring
    rw [hevalL, hfeq x hx, hevalR]
  have hcoeffL : ∀ j : ℕ, Lpoly.coeff j =
      if 2 * n ≤ j ∧ j ≤ 2 * n + D then
        (Q.coeff (2 * n + D - j) : ℂ) * (q : ℂ) ^ (n + D - (2 * n + D - j))
      else 0 := fun j ↦ by
    change (Polynomial.lcoeff ℂ j) Lpoly = _
    rw [map_sum (Polynomial.lcoeff ℂ j)]
    by_cases hj : 2 * n ≤ j ∧ j ≤ 2 * n + D
    · simp only [hj, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (2 * n + D - j)]
      · change (Polynomial.monomial (2 * n + D - (2 * n + D - j)) _).coeff j = _
        rw [show 2 * n + D - (2 * n + D - j) = j by omega, Polynomial.coeff_monomial_same]
      · intro m hm hne
        have hm_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        change (Polynomial.monomial (2 * n + D - m) _).coeff j = 0
        rw [Polynomial.coeff_monomial]; simp [show 2 * n + D - m ≠ j by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      change (Polynomial.monomial (2 * n + D - m) _).coeff j = 0
      rw [Polynomial.coeff_monomial]; simp [show 2 * n + D - m ≠ j by omega]
  have hcoeffR : ∀ j : ℕ, Rpoly.coeff j =
      if D ≤ j ∧ j ≤ 2 * D then (Q.coeff (j - D) : ℂ) * (q : ℂ) ^ D else 0 := fun j ↦ by
    change (Polynomial.lcoeff ℂ j) Rpoly = _
    rw [map_sum (Polynomial.lcoeff ℂ j)]
    by_cases hj : D ≤ j ∧ j ≤ 2 * D
    · simp only [hj, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (j - D)]
      · change (Polynomial.monomial (D + (j - D)) _).coeff j = _
        rw [Nat.add_sub_of_le hj.1, Polynomial.coeff_monomial_same]
      · intro m _ hne
        change (Polynomial.monomial (D + m) _).coeff j = 0
        rw [Polynomial.coeff_monomial]; simp [show D + m ≠ j by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      change (Polynomial.monomial (D + m) _).coeff j = 0
      rw [Polynomial.coeff_monomial]; simp [show D + m ≠ j by omega]
  have hD_le : D ≤ 2 * n := by
    by_contra hgt
    have hD_eq : D = Q.natDegree := by have := max_choice Q.natDegree (2 * n); omega
    have hc := congrArg (fun p ↦ p.coeff (2 * D)) hLR_eq
    rw [hcoeffL (2 * D), hcoeffR (2 * D)] at hc
    have hL_f : ¬(2 * n ≤ 2 * D ∧ 2 * D ≤ 2 * n + D) := by omega
    have hR_t : D ≤ 2 * D ∧ 2 * D ≤ 2 * D := ⟨by omega, le_rfl⟩
    rw [ite_eq_right hL_f, ite_eq_left hR_t, Nat.two_mul D, Nat.add_sub_cancel_left] at hc
    have hlead0 : Q.coeff D = 0 := by
      have hc0 : (Q.coeff D : ℂ) = 0 := (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero D hqC0)
      exact_mod_cast hc0
    have hQ_ne0 : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.coeff_zero] at hQ0; exact zero_ne_one hQ0
    rw [hD_eq] at hlead0
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0 hlead0
  have hD_eq_2n : D = 2 * n := le_antisymm hD_le (le_max_right _ _)
  have hsymm : ∀ k : ℕ, k ≤ 2 * n →
      Q.coeff (2 * n - k) * (q : ℤ) ^ k = Q.coeff k * (q : ℤ) ^ n := fun k hk ↦ by
    have hc := congrArg (fun p ↦ p.coeff (D + k)) hLR_eq
    rw [hcoeffL (D + k), hcoeffR (D + k)] at hc
    simp only [show 2 * n ≤ D + k ∧ D + k ≤ 2 * n + D from ⟨by omega, by omega⟩,
      show D ≤ D + k ∧ D + k ≤ 2 * D from ⟨by omega, by omega⟩,
      and_self, ↓reduceIte, Nat.add_sub_cancel_left] at hc
    rw [show 2 * n + D - (D + k) = 2 * n - k by omega,
      show n + D - (2 * n - k) = n + k by omega, hD_eq_2n] at hc
    have hmul : ((Q.coeff (2 * n - k) * (q : ℤ) ^ k : ℤ) : ℂ) * (q : ℂ) ^ n =
        ((Q.coeff k * (q : ℤ) ^ n : ℤ) : ℂ) * (q : ℂ) ^ n := by
      push_cast
      calc (Q.coeff (2 * n - k) : ℂ) * (q : ℂ) ^ k * (q : ℂ) ^ n
          = (Q.coeff (2 * n - k) : ℂ) * (q : ℂ) ^ (n + k) := by rw [mul_assoc, ← pow_add, add_comm]
        _ = (Q.coeff k : ℂ) * (q : ℂ) ^ (2 * n) := hc
        _ = (Q.coeff k : ℂ) * (q : ℂ) ^ n * (q : ℂ) ^ n := by
            rw [mul_assoc, ← pow_add, Nat.two_mul]
    exact_mod_cast mul_right_cancel₀ (pow_ne_zero n hqC0) hmul
  have hcoeff_2n : Q.coeff (2 * n) = (q : ℤ) ^ n := by simpa [hQ0] using hsymm 0 (Nat.zero_le _)
  exact ⟨le_antisymm (hD_eq_2n ▸ le_max_left _ _)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_2n]; exact pow_ne_zero n hqZ0)), hsymm⟩

private lemma poly_field_functional_eq {E : Type*} [Field E] {q n : ℕ} {Q : ℤ[X]}
    (hdeg : Q.natDegree = 2 * n)
    (hsymm : ∀ k : ℕ, k ≤ 2 * n → Q.coeff (2 * n - k) * (q : ℤ) ^ k = Q.coeff k * (q : ℤ) ^ n)
    (hq : (q : E) ≠ 0) {x : E} (hx : x ≠ 0) :
    ((q : E) * x ^ 2) ^ n * Polynomial.aeval (((q : E) * x)⁻¹) Q = Polynomial.aeval x Q := by
  have hqx0 : (q : E) * x ≠ 0 := mul_ne_zero hq hx
  have haeval : ∀ y : E, Polynomial.aeval y Q =
      ∑ k ∈ Finset.range (2 * n + 1), (Q.coeff k : E) * y ^ k := fun y ↦ by
    rw [Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ E) (n := 2 * n + 1) (by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [eq_intCast]
  rw [haeval, haeval, Finset.mul_sum]
  have hrev : (∑ k ∈ Finset.range (2 * n + 1), (Q.coeff k : E) * x ^ k) =
      ∑ j ∈ Finset.range (2 * n + 1), (Q.coeff (2 * n - j) : E) * x ^ (2 * n - j) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show 2 * n + 1 - 1 - j = 2 * n - j by omega]
  rw [hrev]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hs_E : (Q.coeff (2 * n - k) : E) * (q : E) ^ k = (Q.coeff k : E) * (q : E) ^ n := by
    simpa using congrArg (Int.cast (R := E)) (hsymm k hk_le)
  rw [show ((q : E) * x ^ 2) ^ n = ((q : E) * x) ^ n * x ^ n by
    rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.two_mul]]
  refine mul_left_cancel₀ (pow_ne_zero k hqx0) ?_
  have hinv : ((q : E) * x) ^ k * (((q : E) * x)⁻¹) ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hqx0, one_pow]
  calc (((q : E) * x) ^ k) * ((((q : E) * x) ^ n * x ^ n) *
          ((Q.coeff k : E) * (((q : E) * x)⁻¹) ^ k))
      = ((Q.coeff k : E) * (q : E) ^ n) * x ^ (2 * n) *
          (((q : E) * x) ^ k * (((q : E) * x)⁻¹) ^ k) := by
        rw [mul_pow (q : E) x n, show x ^ (2 * n) = x ^ n * x ^ n by rw [← pow_add, Nat.two_mul]]
        ring
    _ = ((Q.coeff (2 * n - k) : E) * (q : E) ^ k) * (x ^ k * x ^ (2 * n - k)) := by
        rw [hinv, mul_one, ← hs_E, ← pow_add, Nat.add_sub_of_le hk_le]
    _ = ((q : E) * x) ^ k * ((Q.coeff (2 * n - k) : E) * x ^ (2 * n - k)) := by
        rw [mul_pow (q : E) x k]; ring

end LaurentToPoly

/-! ### 3. Ideal index grouping and integer power-series expansion -/

section IdealGrouping

variable {ι : Type*}
variable {K : Type*} {L : ι → Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

private lemma existsUnique_ideal_index_exp [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    [Submodule.IsFullLattice K Λ.toSubmodule] (I : Ideal.finiteIndexIdeals Λ) :
    ∃! m : ℕ, Nat.card (Λ ⧸ I.val) = (Nat.card 𝓀[K]) ^ m := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let W : Submodule Λ (∀ i, L i) :=
    { carrier := Λ
      zero_mem' := Λ.zero_mem
      add_mem' := fun hx hy ↦ Λ.add_mem hx hy
      smul_mem' := fun a _ hx ↦ Λ.mul_mem a.property hx }
  have hW : W.restrictScalars 𝒪[K] = Λ.toSubmodule := Submodule.ext fun _ ↦ Iff.rfl
  let _ : Submodule.IsFullLattice K (W.restrictScalars 𝒪[K]) :=
    hW.symm ▸ (inferInstance : Submodule.IsFullLattice K Λ.toSubmodule)
  let eWL : ↥Λ ≃ₗ[Λ] W :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun y ↦ ⟨y.val, y.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let Isub : Submodule Λ ↥Λ := I.val
  let J : Submodule Λ W := Isub.map eWL.toLinearMap
  have _ : Finite (W ⧸ J) :=
    @Finite.of_equiv _ _ I.property (Submodule.Quotient.equiv Isub J eWL rfl).toEquiv
  let _ : Submodule.IsFullLattice K ((J.map W.subtype).restrictScalars 𝒪[K]) :=
    isLattice_map_subtype_of_finite_quotient W J
  have hle : (J.map W.subtype).restrictScalars 𝒪[K] ≤ Λ.toSubmodule := by
    rintro _ ⟨x, _, rfl⟩; exact x.property
  have hmap_eq : (I.val.restrictScalars 𝒪[K]).map (LinearEquiv.refl 𝒪[K] ↥Λ).toLinearMap =
      ((J.map W.subtype).restrictScalars 𝒪[K]).submoduleOf Λ.toSubmodule := by
    rw [show (LinearEquiv.refl 𝒪[K] ↥Λ).toLinearMap = LinearMap.id from rfl, Submodule.map_id]
    ext x
    simp only [Submodule.restrictScalars_mem, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.mem_map, J, Isub, eWL]
    refine ⟨fun hx ↦ ⟨⟨x.val, x.property⟩, ⟨x, hx, rfl⟩, rfl⟩, fun ⟨_, ⟨z, hz, hzx⟩, hyx⟩ ↦ ?_⟩
    have h : z = x := Subtype.ext ((congrArg Subtype.val hzx).trans hyx)
    exact h ▸ hz
  let eQ : (Λ ⧸ I.val) ≃+
      (↥Λ.toSubmodule ⧸ ((J.map W.subtype).restrictScalars 𝒪[K]).submoduleOf Λ.toSubmodule) :=
    (Submodule.Quotient.equiv (I.val.restrictScalars 𝒪[K])
      (((J.map W.subtype).restrictScalars 𝒪[K]).submoduleOf Λ.toSubmodule)
      (LinearEquiv.refl 𝒪[K] ↥Λ) hmap_eq).toAddEquiv
  have hcard_eq : Nat.card (Λ ⧸ I.val) =
      Nat.card (↥Λ.toSubmodule ⧸
        ((J.map W.subtype).restrictScalars 𝒪[K]).submoduleOf Λ.toSubmodule) :=
    Nat.card_congr eQ.toEquiv
  obtain ⟨m, ⟨hm, -⟩, -⟩ := existsUnique_natCard_quotient_eq_pow_length (K := K) hle
  exact ⟨m, hcard_eq.trans hm,
    fun m' hm' ↦ Nat.pow_right_injective Finite.one_lt_card (hm'.symm.trans (hcard_eq.trans hm))⟩

private noncomputable def idealIndexExp [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    [Submodule.IsFullLattice K Λ.toSubmodule] (I : Ideal.finiteIndexIdeals Λ) : ℕ :=
  (existsUnique_ideal_index_exp I).choose

private lemma natCard_quotient_eq_pow_idealIndexExp [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    [Submodule.IsFullLattice K Λ.toSubmodule] (I : Ideal.finiteIndexIdeals Λ) :
    Nat.card (Λ ⧸ I.val) = (Nat.card 𝓀[K]) ^ idealIndexExp I :=
  (existsUnique_ideal_index_exp I).choose_spec.1

private lemma idealIndexExp_eq_zero_iff [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    [Submodule.IsFullLattice K Λ.toSubmodule] (I : Ideal.finiteIndexIdeals Λ) :
    idealIndexExp I = 0 ↔ I.val = ⊤ := by
  have _ : Finite (Λ ⧸ I.val) := I.property
  refine ⟨fun hm0 ↦ ?_, fun htop ↦ ?_⟩
  · have hc1 : Nat.card (Λ ⧸ I.val) = 1 := by
      rw [natCard_quotient_eq_pow_idealIndexExp I, hm0, pow_zero]
    exact Ideal.Quotient.subsingleton_iff.mp (Finite.card_le_one_iff_subsingleton.mp hc1.le)
  · have hc1 : Nat.card (Λ ⧸ I.val) = 1 := by rw [htop]; exact Nat.card_unique
    rw [natCard_quotient_eq_pow_idealIndexExp I] at hc1
    exact Nat.pow_right_injective Finite.one_lt_card (hc1.trans (pow_zero _).symm)

variable [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

private lemma finite_idealIndexExp_fiber [Finite ι] (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K Λ.toSubmodule] (m : ℕ) :
    Finite {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ i, Module.Finite K (L i) := fun i ↦ TauCeti.finite_of_valuativeExtension K (L i)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let N : ℕ := (Nat.card 𝓀[K]) ^ m
  let a₀ : Λ := algebraMap 𝒪[K] Λ (ϖ ^ N)
  let J₀ : Ideal Λ := Ideal.span ({a₀} : Set Λ)
  have hJ₀_le : ∀ I : {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m}, J₀ ≤ I.val.val := by
    rintro ⟨I, hm⟩
    rw [Ideal.span_singleton_le_iff_mem]
    have _ : Finite (Λ ⧸ I.val) := I.property
    let _ : Fintype (Λ ⧸ I.val) := Fintype.ofFinite _
    have hcM : Fintype.card (Λ ⧸ I.val) = N := by
      rw [← Nat.card_eq_fintype_card, natCard_quotient_eq_pow_idealIndexExp I, hm]
    have _ : Module.Finite 𝒪[K] Λ :=
      Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg K Λ.toSubmodule)
    have _ : Module.Finite 𝒪[K] (Λ ⧸ I.val) := Module.Finite.of_surjective
      (Submodule.mkQ (I.val.restrictScalars 𝒪[K])) (Submodule.mkQ_surjective _)
    let Ssub : ℕ → Submodule 𝒪[K] (Λ ⧸ I.val) :=
      fun j ↦ (ϖ ^ j) • (⊤ : Submodule 𝒪[K] (Λ ⧸ I.val))
    have hanti : ∀ j : ℕ, Ssub (j + 1) ≤ Ssub j := fun j ↦ by
      rintro _ ⟨q, _, rfl⟩
      exact ⟨ϖ • q, Submodule.mem_top, by
        change (ϖ ^ j) • (ϖ • q) = (ϖ ^ (j + 1)) • q
        rw [smul_smul, ← pow_succ]⟩
    have hcard_lt : ∀ j : ℕ, Ssub (j + 1) ≠ Ssub j →
        Fintype.card (Ssub (j + 1)) < Fintype.card (Ssub j) := fun j hne ↦
      Set.card_lt_card (lt_of_le_of_ne (hanti j) fun hset ↦ hne (SetLike.ext' hset))
    have hex_eq : ∃ j ≤ N, Ssub (j + 1) = Ssub j := by
      by_contra hall; push Not at hall
      have hdec : ∀ j ≤ N + 1, Fintype.card (Ssub j) + j ≤ Fintype.card (Λ ⧸ I.val) := by
        intro j; induction j with
        | zero => intro _; simpa using Fintype.card_subtype_le (· ∈ Ssub 0)
        | succ j ih =>
          intro hj; have := ih (by omega); have := hcard_lt j (hall j (by omega)); omega
      have hN1 := hdec (N + 1) le_rfl
      have hpos_S : 1 ≤ Fintype.card (Ssub (N + 1)) := Fintype.card_pos
      omega
    obtain ⟨j, hj_le, hj_eq⟩ := hex_eq
    have hϖ_mem_max : ϖ ∈ 𝓂[K] := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
    have hsmul_le : Ssub j ≤ 𝓂[K] • Ssub j := by
      rintro x hx
      have hx1 : x ∈ Ssub (j + 1) := hj_eq.symm ▸ hx
      obtain ⟨q, -, rfl⟩ := hx1
      have hmem_j : (ϖ ^ j) • q ∈ Ssub j := ⟨q, Submodule.mem_top, rfl⟩
      have heq_sm : (ϖ ^ (j + 1)) • q = ϖ • ((ϖ ^ j) • q) := by rw [pow_succ', mul_smul]
      change (ϖ ^ (j + 1)) • q ∈ _
      rw [heq_sm]
      exact Submodule.smul_mem_smul hϖ_mem_max hmem_j
    have hjac : 𝓂[K] ≤ Ring.jacobson 𝒪[K] := by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    have hbot : Ssub j = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝓂[K] (Ssub j)
      (IsNoetherian.noetherian _) hsmul_le hjac
    have hbotN : Ssub N = ⊥ := by
      refine le_bot_iff.mp ?_
      have hle_jN : ∀ d : ℕ, Ssub (j + d) ≤ Ssub j := fun d ↦ by
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact (hanti (j + d)).trans ih
      simpa [Nat.add_sub_of_le hj_le, hbot] using hle_jN (N - j)
    have hzero : Ideal.Quotient.mk I.val a₀ = 0 := by
      have hmemN : (ϖ ^ N) • (1 : Λ ⧸ I.val) ∈ Ssub N := ⟨1, Submodule.mem_top, rfl⟩
      rw [hbotN, Submodule.mem_bot] at hmemN
      have heq_smul : (ϖ ^ N) • (1 : Λ ⧸ I.val) = Ideal.Quotient.mk I.val a₀ := by
        change Ideal.Quotient.mk I.val ((ϖ ^ N) • (1 : Λ)) = _
        rw [Algebra.smul_def, mul_one]
      exact heq_smul ▸ hmemN
    exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
  let uK : Kˣ := Units.mk0 (algebraMap 𝒪[K] K (ϖ ^ N)) (fun h ↦ pow_ne_zero N hϖ.ne_zero
    (FaithfulSMul.algebraMap_injective 𝒪[K] K (by simpa using h)))
  let uL : (∀ i, L i)ˣ := Units.map (algebraMap K (∀ i, L i)).toMonoidHom uK
  have hJ₀_lat : ((J₀.restrictScalars 𝒪[K]).map Λ.toSubmodule.subtype) =
      (uL : ∀ i, L i) • Λ.toSubmodule := by
    ext x; simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.subtype_apply,
      Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, hb⟩ :=
        (Ideal.mem_span_singleton' (x := (⟨y.val, y.property⟩ : Λ)) (y := a₀)).mp hy
      refine ⟨b.val, b.property, ?_⟩
      change (uL : ∀ i, L i) * b.val = y.val; rw [← congrArg Subtype.val hb]; ext i
      change algebraMap K (L i) (algebraMap 𝒪[K] K (ϖ ^ N)) * b.val i =
        b.val i * (algebraMap 𝒪[K] (∀ j, L j) (ϖ ^ N) i)
      rw [← IsScalarTower.algebraMap_apply 𝒪[K] K (L i), mul_comm]; rfl
    · rintro ⟨z, hz, rfl⟩
      have hval : (uL : ∀ i, L i) • z = ((⟨z, hz⟩ : Λ) * a₀).val := by
        ext i; change algebraMap K (L i) (algebraMap 𝒪[K] K (ϖ ^ N)) * z i =
          z i * (algebraMap 𝒪[K] (∀ j, L j) (ϖ ^ N) i)
        rw [← IsScalarTower.algebraMap_apply 𝒪[K] K (L i), mul_comm]; rfl
      let w : Λ := (⟨z, hz⟩ : Λ) * a₀
      exact ⟨⟨w.val, w.property⟩,
        (Ideal.mem_span_singleton' (α := Λ) (x := w) (y := a₀)).mpr ⟨(⟨z, hz⟩ : Λ), rfl⟩,
        hval.symm⟩
  let _ : Submodule.IsFullLattice K ((uL : ∀ i, L i) • Λ.toSubmodule) :=
    isLattice_unit_smul uL Λ.toSubmodule
  have hle_lat : (uL : ∀ i, L i) • Λ.toSubmodule ≤ Λ.toSubmodule := by
    rw [← hJ₀_lat]; rintro _ ⟨y, _, rfl⟩; exact y.property
  obtain ⟨k₀, ⟨hcard₀, -⟩, -⟩ := existsUnique_natCard_quotient_eq_pow_length (K := K) hle_lat
  let eQ₀ : (Λ ⧸ J₀) ≃+
      (↥Λ.toSubmodule ⧸ ((uL : ∀ i, L i) • Λ.toSubmodule).submoduleOf Λ.toSubmodule) :=
    Submodule.Quotient.equiv (J₀.restrictScalars 𝒪[K]) _
      (LinearEquiv.refl 𝒪[K] ↥Λ.toSubmodule) (by
        ext x; rw [← hJ₀_lat]
        simp only [Submodule.mem_map, LinearEquiv.refl_toLinearMap, LinearMap.id_coe, id_eq,
          exists_eq_right, Submodule.restrictScalars_mem, Submodule.submoduleOf,
          Submodule.mem_comap, Submodule.subtype_apply]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy⟩) |>.toAddEquiv
  have hcard_J₀ : Nat.card (Λ ⧸ J₀) = (Nat.card 𝓀[K]) ^ k₀ :=
    (Nat.card_congr eQ₀.toEquiv).trans hcard₀
  have _ : Finite (Λ ⧸ J₀) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_J₀]; exact (pow_pos Nat.card_pos k₀).ne')
  let toSet : {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} → Set (Λ ⧸ J₀) :=
    fun I ↦ (I.val.val.map (Ideal.Quotient.mk J₀) : Set (Λ ⧸ J₀))
  refine Finite.of_injective toSet fun I₁ I₂ h ↦ Subtype.ext <| Subtype.ext ?_
  have h1 := congrArg (Set.preimage (Ideal.Quotient.mk J₀)) h
  have hpre : ∀ I : {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m},
      (Ideal.Quotient.mk J₀) ⁻¹' (I.val.val.map (Ideal.Quotient.mk J₀) : Set (Λ ⧸ J₀)) =
        (I.val.val : Set Λ) := fun I ↦ by
    ext x; simp only [Set.mem_preimage, SetLike.mem_coe, Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hsub := I.val.val.sub_mem hy (hJ₀_le I (Ideal.Quotient.eq.mp hyx)); simpa using hsub
  rw [hpre I₁, hpre I₂] at h1; exact SetLike.ext' h1

private lemma summable_cauchy_conv_norm_poly (E : ℤ[X]) {g : ℕ → ℝ} {r : ℝ}
    (hg : Summable (fun m : ℕ ↦ ‖g m * r ^ m‖)) :
    Summable (fun m : ℕ ↦ ‖(∑ j ∈ Finset.range (m + 1), (E.coeff j : ℝ) * g (m - j)) * r ^ m‖) := by
  classical
  have hdom : Summable (fun m : ℕ ↦ ∑ j ∈ E.support, ‖(E.coeff j : ℝ) * r ^ j‖ *
      (if j ≤ m then ‖g (m - j) * r ^ (m - j)‖ else 0)) := by
    refine summable_sum fun j _ ↦ Summable.mul_left _ ?_
    rw [← _root_.summable_nat_add_iff j]; exact hg.congr fun m ↦ by simp
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  have hbm : (∑ j ∈ Finset.range (m + 1), (E.coeff j : ℝ) * g (m - j)) * r ^ m =
      ∑ j ∈ E.support, if j ≤ m then
        ((E.coeff j : ℝ) * r ^ j) * (g (m - j) * r ^ (m - j)) else 0 := by
    rw [Finset.sum_mul]
    have h1 : (∑ j ∈ Finset.range (m + 1), (E.coeff j : ℝ) * g (m - j) * r ^ m) =
        ∑ j ∈ (Finset.range (m + 1)).filter (· ∈ E.support),
          ((E.coeff j : ℝ) * r ^ j) * (g (m - j) * r ^ (m - j)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjs : j ∈ E.support
      · simp only [hjs, ↓reduceIte]
        calc (E.coeff j : ℝ) * g (m - j) * r ^ m
            = (E.coeff j : ℝ) * g (m - j) * (r ^ j * r ^ (m - j)) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
          _ = ((E.coeff j : ℝ) * r ^ j) * (g (m - j) * r ^ (m - j)) := by ring
      · simp only [hjs, ↓reduceIte]; rw [Polynomial.mem_support_iff, not_not] at hjs; simp [hjs]
    have h2 : (Finset.range (m + 1)).filter (· ∈ E.support) = E.support.filter (· ≤ m) := by
      ext j; simp [Finset.mem_filter, Finset.mem_range, and_comm]
    rw [h1, h2, Finset.sum_filter]
  rw [hbm]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : j ≤ m <;> simp [hj, norm_mul]

private lemma exists_euler_mul_idealZeta_power_series [Fintype ι]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) [Submodule.IsFullLattice K Λ.toSubmodule]
    (hsum_zeta : ∀ s : ℂ, 0 < s.re →
      Summable (fun I : Ideal.finiteIndexIdeals Λ ↦ ((Nat.card (Λ ⧸ I.val) : ℂ) ^ s)⁻¹)) :
    ∃ b : ℕ → ℤ, b 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k →
        Summable (fun m : ℕ ↦ ‖(b m : ℝ) * (((Nat.card 𝓀[K] : ℝ) ^ k)⁻¹) ^ m‖)) ∧
      (∀ k : ℕ, 1 ≤ k →
        prodEulerDenom K L (k : ℂ) * Ideal.idealZeta Λ (k : ℂ) =
          ((∑' m : ℕ, (b m : ℝ) * (((Nat.card 𝓀[K] : ℝ) ^ k)⁻¹) ^ m : ℝ) : ℂ)) := by
  classical
  let _ : ∀ i, Module.Finite K (L i) := fun i ↦ TauCeti.finite_of_valuativeExtension K (L i)
  set q := Nat.card 𝓀[K]; have hq_pos : 0 < q := Nat.card_pos
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have _ : ∀ m : ℕ, Finite {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} :=
    finite_idealIndexExp_fiber Λ
  let c : ℕ → ℕ := fun m ↦ Nat.card {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m}
  have hc0 : c 0 = 1 := by
    let topI : Ideal.finiteIndexIdeals Λ :=
      ⟨⊤, (Ideal.mem_finiteIndexIdeals_iff Λ).mpr inferInstance⟩
    let _ : Unique {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = 0} :=
      { default := ⟨topI, (idealIndexExp_eq_zero_iff topI).mpr rfl⟩
        uniq := fun ⟨I, hm⟩ ↦ Subtype.ext <| Subtype.ext ((idealIndexExp_eq_zero_iff I).mp hm) }
    exact Nat.card_unique
  let E : ℤ[X] := ∏ i : ι, (1 - Polynomial.X ^ TauCeti.inertiaDegree K (L i))
  have hE0 : E.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [zero_pow (TauCeti.inertiaDegree_pos (K := K) (L := L i)).ne']
  let b : ℕ → ℤ := fun m ↦ ∑ j ∈ Finset.range (m + 1), E.coeff j * (c (m - j) : ℤ)
  have hb0 : b 0 = 1 := by simp [b, hE0, hc0]
  have hzeta_real : ∀ k : ℕ, 1 ≤ k →
      Summable (fun m : ℕ ↦ (c m : ℝ) * (((q : ℝ) ^ k)⁻¹) ^ m) ∧
      Ideal.idealZeta Λ (k : ℂ) = ((∑' m : ℕ, (c m : ℝ) * (((q : ℝ) ^ k)⁻¹) ^ m : ℝ) : ℂ) := by
    intro k hk; set r : ℝ := ((q : ℝ) ^ k)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (pow_pos hqR_pos k)
    have hk_re : 0 < (k : ℂ).re := by simp; omega
    have hterm_eq : ∀ I : Ideal.finiteIndexIdeals Λ,
        ((Nat.card (Λ ⧸ I.val) : ℂ) ^ (k : ℂ))⁻¹ = ((r ^ idealIndexExp I : ℝ) : ℂ) := fun I ↦ by
      set m := idealIndexExp I
      rw [natCard_quotient_eq_pow_idealIndexExp I, ← Complex.cpow_neg,
        natCast_cpow_eq_exp (pow_pos hq_pos m)]
      have hexp : Complex.exp ((Real.log ((q ^ m : ℕ) : ℝ) : ℂ) * -(k : ℂ)) =
          ((q : ℂ) ^ (-(k : ℂ))) ^ m := by
        rw [natCast_cpow_eq_exp hq_pos, ← Complex.exp_natCast_mul, Nat.cast_pow, Real.log_pow]
        push_cast; exact congrArg Complex.exp (by ring)
      rw [hexp, show (q : ℂ) ^ (-(k : ℂ)) = (r : ℂ) by
        dsimp [r]; rw [Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl]; push_cast; rfl
    let eFib : ((m : ℕ) × {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m}) ≃
        Ideal.finiteIndexIdeals Λ := Equiv.sigmaFiberEquiv idealIndexExp
    have hfib_apply : ∀ p : (m : ℕ) × {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m},
        ((Nat.card (Λ ⧸ (eFib p).val) : ℂ) ^ (k : ℂ))⁻¹ = ((r ^ p.1 : ℝ) : ℂ) := fun p ↦ by
      have heq_e : eFib p = p.2.val := rfl; rw [heq_e, hterm_eq p.2.val, p.2.property]
    have hsumC : Summable (fun p : (m : ℕ) ×
        {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} ↦ ((r ^ p.1 : ℝ) : ℂ)) :=
      (eFib.summable_iff.mpr (hsum_zeta (k : ℂ) hk_re)).congr hfib_apply
    have hsumR_sig : Summable (fun p : (m : ℕ) ×
        {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} ↦ r ^ p.1) :=
      hsumC.norm.congr fun p ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_pos.le p.1)]
    have hsumR_m : Summable (fun m : ℕ ↦ (c m : ℝ) * r ^ m) := by
      have hs := (summable_sigma_of_nonneg (fun p ↦ pow_nonneg hr_pos.le p.1)).mp hsumR_sig
      refine hs.2.congr fun m ↦ ?_
      let _ : Fintype {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} := Fintype.ofFinite _
      simp [c, tsum_fintype, Nat.card_eq_fintype_card]
    refine ⟨hsumR_m, ?_⟩
    rw [Ideal.idealZeta_def, ← eFib.tsum_eq, tsum_congr hfib_apply,
      hsumC.tsum_sigma' (fun _ ↦ Summable.of_finite)]
    have hfib_sum : (fun m : ℕ ↦
          ∑' _x : {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m}, ((r ^ m : ℝ) : ℂ)) =
        fun m : ℕ ↦ (((c m : ℝ) * r ^ m : ℝ) : ℂ) := by
      ext m; let _ : Fintype {I : Ideal.finiteIndexIdeals Λ // idealIndexExp I = m} :=
        Fintype.ofFinite _; simp [c, tsum_fintype, Nat.card_eq_fintype_card]
    rw [hfib_sum, Complex.ofReal_tsum]
  refine ⟨b, hb0, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · set r : ℝ := ((q : ℝ) ^ k)⁻¹
    have hr_nn : 0 ≤ r := inv_nonneg.mpr (pow_nonneg hqR_pos.le k)
    have hg_norm : Summable (fun m : ℕ ↦ ‖(c m : ℝ) * r ^ m‖) :=
      (hzeta_real k hk).1.congr fun m ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn m))]
    refine (summable_cauchy_conv_norm_poly E hg_norm).congr fun m ↦ ?_; dsimp [b]; push_cast; rfl
  · set r : ℝ := ((q : ℝ) ^ k)⁻¹; have hr_nn : 0 ≤ r := inv_nonneg.mpr (pow_nonneg hqR_pos.le k)
    have hf_norm : Summable (fun m : ℕ ↦ ‖(E.coeff m : ℝ) * r ^ m‖) :=
      summable_of_ne_finset_zero (s := E.support) fun m hm ↦ by
        rw [Polynomial.mem_support_iff, not_not] at hm; simp [hm]
    have hg_norm : Summable (fun m : ℕ ↦ ‖(c m : ℝ) * r ^ m‖) :=
      (hzeta_real k hk).1.congr fun m ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn m))]
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
    have hE_tsum : (∑' m : ℕ, (E.coeff m : ℝ) * r ^ m) = Polynomial.aeval r E := by
      rw [tsum_eq_sum (s := E.support) (fun m hm ↦ by
        rw [Polynomial.mem_support_iff, not_not] at hm; simp [hm]),
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [eq_intCast]
    have hEuler_eq : prodEulerDenom K L (k : ℂ) = ((Polynomial.aeval r E : ℝ) : ℂ) := by
      rw [prodEulerDenom_eq_prod_pow]
      have hbase : (q : ℂ) ^ (-(k : ℂ)) = (r : ℂ) := by
        dsimp [r]; rw [Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl
      rw [hbase]; dsimp [E]; rw [map_prod (Polynomial.aeval r : ℤ[X] →ₐ[ℤ] ℝ)]; push_cast
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    have hrhs_tsum : (∑' m : ℕ, ∑ j ∈ Finset.range (m + 1),
          ((E.coeff j : ℝ) * r ^ j) * ((c (m - j) : ℝ) * r ^ (m - j))) =
        ∑' m : ℕ, (b m : ℝ) * r ^ m := tsum_congr fun m ↦ by
      dsimp [b]; push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc ((E.coeff j : ℝ) * r ^ j) * ((c (m - j) : ℝ) * r ^ (m - j))
          = (E.coeff j : ℝ) * (c (m - j) : ℝ) * (r ^ j * r ^ (m - j)) := by ring
        _ = (E.coeff j : ℝ) * (c (m - j) : ℝ) * r ^ m := by
            rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hEuler_eq, (hzeta_real k hk).2, ← Complex.ofReal_mul, ← hE_tsum, hcauchy, hrhs_tsum]

end IdealGrouping

/-! ### 4. Yun's rationality and functional equation theorem for monogenic orders -/

section YunMonogenicZeta

variable {ι : Type*}
variable {K : Type*} {L : ι → Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

private lemma isLattice_monogenic_order [Finite ι] (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) :
    Submodule.IsFullLattice K Λ.toSubmodule where
  __ := Submodule.IsLattice.of_fg K <| by
    let _ : Fintype ι := Fintype.ofFinite ι
    rw [hΛ, toSubmodule_adjoin_eq_span_pow hΔ]
    exact Submodule.fg_span (Set.finite_range _)
  span_eq_top := hspan

private lemma exists_monogenic_zeta_poly_core [Fintype ι] [Nonempty ι]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n) :
    (∀ s : ℂ, 0 < s.re →
      Summable (fun I : Ideal.finiteIndexIdeals Λ ↦ ((Nat.card (Λ ⧸ I.val) : ℂ) ^ s)⁻¹)) ∧
    ∃ Q : ℤ[X],
      (∀ s : ℂ, 0 < s.re →
        prodEulerDenom K L s * Ideal.idealZeta Λ s =
          Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) Q) ∧
      Q.coeff 0 = 1 ∧
      Q.natDegree = 2 * n ∧
      (∀ k : ℕ, k ≤ 2 * n →
        Q.coeff (2 * n - k) * (Nat.card 𝓀[K] : ℤ) ^ k =
          Q.coeff k * (Nat.card 𝓀[K] : ℤ) ^ n) := by
  classical
  let _ : Submodule.IsFullLattice K Λ.toSubmodule := isLattice_monogenic_order Λ hΔ hΛ hspan
  have hΛ_le : Λ ≤ prodIntegerOrder K L :=
    hΛ.symm ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hΔ)
  set ℓ₀ := topPowerCoord hΔ (hΛ ▸ hspan)
  obtain ⟨c, -, -, hB, hOL_self, hcoord_self, -, hOL_le_dual, hcard_dual, -, hzeta_eq⟩ :=
    exists_unit_conductor_and_rescaled_self_dual Λ hΔ hΛ hspan hn
  set ℓ₁ := LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)
  let _ : Submodule.IsFullLattice K ((Subalgebra.dualOrderSubmodule ℓ₁ Λ).restrictScalars 𝒪[K]) :=
    Submodule.isLattice_dualSubmodule hB Λ.toSubmodule
  have hrel_n : relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ₁ Λ).restrictScalars 𝒪[K])
      (prodIntegerOrder K L).toSubmodule = (n : ℤ) := by
    rw [relLatticeExp_of_le hOL_le_dual]
    have hpow := natCard_quotient_eq_pow_sublatticeExp (K := K) hOL_le_dual
    have heq_card : Nat.card (↥((Subalgebra.dualOrderSubmodule ℓ₁ Λ).restrictScalars 𝒪[K]) ⧸
          (prodIntegerOrder K L).toSubmodule.submoduleOf
            ((Subalgebra.dualOrderSubmodule ℓ₁ Λ).restrictScalars 𝒪[K])) =
        Nat.card (Subalgebra.dualOrderSubmodule ℓ₁ Λ ⧸
          (prodIntegerOrder K L).toSubmodule.submoduleOf
            ((Subalgebra.dualOrderSubmodule ℓ₁ Λ).restrictScalars 𝒪[K])) := rfl
    rw [heq_card, hcard_dual] at hpow
    exact congrArg Nat.cast (Nat.pow_right_injective Finite.one_lt_card hpow.symm)
  obtain ⟨PL, hsum_sub, heval_sub, hfeq_PL⟩ :=
    exists_submoduleZeta_laurent_and_functional_eq hΛ_le hB hOL_self hcoord_self hrel_n
  have hsum_ideal : ∀ s : ℂ, 0 < s.re →
      Summable (fun I : Ideal.finiteIndexIdeals Λ ↦ ((Nat.card (Λ ⧸ I.val) : ℂ) ^ s)⁻¹) :=
    fun s hs ↦ (hzeta_eq s).1.mp (hsum_sub s hs)
  have hqC0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'
  have heval_ideal : ∀ s : ℂ, 0 < s.re →
      prodEulerDenom K L s * Ideal.idealZeta Λ s =
        LaurentPolynomial.eval₂ (algebraMap ℚ ℂ)
          (Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (Complex.cpow_ne_zero_iff.mpr (Or.inl hqC0)))
          PL := fun s hs ↦ by
    rw [prodEulerDenom_eq_prod_pow, ← (hzeta_eq s).2]
    exact heval_sub s hs
  obtain ⟨b, hb0, hb_norm, hb_eq⟩ := exists_euler_mul_idealZeta_power_series Λ hsum_ideal
  have hPL_real : ∀ k : ℕ, 1 ≤ k →
      (PL.coeff.sum fun m d ↦ (d : ℝ) * (((Nat.card 𝓀[K] : ℝ) ^ k)⁻¹) ^ m) =
        ∑' m : ℕ, (b m : ℝ) * (((Nat.card 𝓀[K] : ℝ) ^ k)⁻¹) ^ m := fun k hk ↦ by
    have hk_re : 0 < (k : ℂ).re := by simp; omega
    set r : ℝ := ((Nat.card 𝓀[K] : ℝ) ^ k)⁻¹
    have hr0 : r ≠ 0 :=
      inv_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[K])).ne'))
    have hbase : (Nat.card 𝓀[K] : ℂ) ^ (-(k : ℂ)) = (r : ℂ) := by
      dsimp [r]; rw [Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl
    have hunit : Units.mk0 ((Nat.card 𝓀[K] : ℂ) ^ (-(k : ℂ)))
          (Complex.cpow_ne_zero_iff.mpr (Or.inl hqC0)) =
        Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr0) := Units.ext hbase
    have hC := (heval_ideal (k : ℂ) hk_re).symm.trans (hb_eq k hk)
    rw [hunit, eval₂_real_eq hr0 PL] at hC
    exact Complex.ofReal_injective hC
  obtain ⟨hPL_neg, hPL_coeff, -⟩ :=
    laurent_integrality_from_power_series (Finite.one_lt_card (α := 𝓀[K])) hb0 hb_norm hPL_real
  obtain ⟨Q, hQ_coeff, hQ_aeval⟩ := exists_int_poly_of_laurent hPL_neg hPL_coeff
  have hQ0 : Q.coeff 0 = 1 := by rw [hQ_coeff 0, hb0]
  have hQ_feq : ∀ x : ℂ, x ≠ 0 →
      ((Nat.card 𝓀[K] : ℂ) * x ^ 2) ^ n *
          Polynomial.aeval (((Nat.card 𝓀[K] : ℂ) * x)⁻¹) Q =
        Polynomial.aeval x Q := fun x hx ↦ by
    let u : ℂˣ := Units.mk0 x hx
    have hinv_u : ((Units.mk0 (Nat.card 𝓀[K] : ℂ) hqC0 * u)⁻¹ : ℂˣ) =
        Units.mk0 (((Nat.card 𝓀[K] : ℂ) * x)⁻¹) (inv_ne_zero (mul_ne_zero hqC0 hx)) :=
      Units.ext (by simp [u])
    have hfeq_u := hfeq_PL u
    rw [hinv_u, hQ_aeval, hQ_aeval] at hfeq_u
    exact hfeq_u
  obtain ⟨hdeg, hsymm⟩ :=
    poly_degree_and_symm_of_functional_eq (Finite.one_lt_card (α := 𝓀[K])) hQ0 hQ_feq
  exact ⟨hsum_ideal, Q, fun s hs ↦ (heval_ideal s hs).trans (hQ_aeval _), hQ0, hdeg, hsymm⟩

/-- For $\mathrm{Re}(s) > 0$, the ideal-counting zeta series $\zeta_\Lambda(s)$ of a monogenic order
$\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$ converges absolutely. -/
theorem summable_idealZeta_of_re_pos [Finite ι] [Nonempty ι] (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun I : Ideal.finiteIndexIdeals Λ ↦ ((Nat.card (Λ ⧸ I.val) : ℂ) ^ s)⁻¹) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨n, ⟨hn0, -⟩, -⟩ := existsUnique_monogenic_index_pow hΔ (hΛ ▸ hspan)
  have hn : Nat.card (prodIntegerOrder K L ⧸
      Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n := by
    rwa [hΛ]
  exact (exists_monogenic_zeta_poly_core Λ hΔ hΛ hspan hn).1 s hs

variable [Fintype ι] [Nonempty ι]

/-- **Uniqueness and existence of the integer zeta polynomial $P_\Lambda(X) \in \mathbb{Z}[X]$:**
for a monogenic order $\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$, there exists a
unique integer polynomial $P \in \mathbb{Z}[X]$ satisfying $\Delta_{L/K}(s) \zeta_\Lambda(s) =
P(q^{-s})$ for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$. -/
theorem existsUnique_monogenicZetaPoly (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) :
    ∃! P : ℤ[X], ∀ s : ℂ, 0 < s.re →
      prodEulerDenom K L s * Ideal.idealZeta Λ s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) P := by
  obtain ⟨n, ⟨hn0, -⟩, -⟩ := existsUnique_monogenic_index_pow hΔ (hΛ ▸ hspan)
  have hn : Nat.card (prodIntegerOrder K L ⧸
      Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n := by
    rwa [hΛ]
  obtain ⟨_, Q, hQ_spec, -, -, -⟩ := exists_monogenic_zeta_poly_core Λ hΔ hΛ hspan hn
  refine ⟨Q, hQ_spec, fun P hP ↦ ?_⟩
  by_contra hne
  let R : ℂ[X] := (P - Q).map (Int.castRingHom ℂ)
  have hR0 : R ≠ 0 := Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ)) |>.mpr
    (sub_ne_zero.mpr hne)
  let seq : ℕ → ℂ := fun k ↦ (Nat.card 𝓀[K] : ℂ) ^ (-((k + 1 : ℕ) : ℂ))
  have hroot : ∀ k : ℕ, R.eval (seq k) = 0 := fun k ↦ by
    have hk_re : 0 < ((k + 1 : ℕ) : ℂ).re := by
      rw [Complex.natCast_re]; exact_mod_cast Nat.succ_pos k
    have heq := (hP _ hk_re).symm.trans (hQ_spec _ hk_re)
    dsimp [R, seq]
    have halg : Int.castRingHom ℂ = algebraMap ℤ ℂ := rfl
    rw [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.eval_map, Polynomial.eval_map, halg,
      ← Polynomial.aeval_def, ← Polynomial.aeval_def, heq, sub_self]
  let toRoot : ℕ → {z : ℂ // z ∈ R.roots.toFinset} := fun k ↦
    ⟨seq k, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr (hroot k))⟩
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast Finite.one_lt_card (α := 𝓀[K])
  have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := by linarith
  have _ : Finite ℕ := Finite.of_injective toRoot fun k₁ k₂ hk ↦ by
    have hv : ‖seq k₁‖ = ‖seq k₂‖ := congrArg (fun z : ℂ ↦ ‖z‖) (congrArg Subtype.val hk)
    dsimp only [seq] at hv
    rw [show (Nat.card 𝓀[K] : ℂ) = ((Nat.card 𝓀[K] : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at hv
    have hexp := Real.rpow_right_inj hq0 hq1.ne' |>.mp hv
    simp only [Complex.neg_re, Complex.natCast_re, neg_inj] at hexp
    exact Nat.succ_injective (Nat.cast_injective hexp)
  exact not_finite ℕ

/-- The canonical integer zeta polynomial $P_\Lambda(X) \in \mathbb{Z}[X]$ of a monogenic order
$\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$. -/
noncomputable def monogenicZetaPoly (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) : ℤ[X] :=
  (existsUnique_monogenicZetaPoly Λ hΔ hΛ hspan).choose

/-- Defining identity $\Delta_{L/K}(s) \zeta_\Lambda(s) = P_\Lambda(q^{-s})$ ($\mathrm{Re}(s) > 0$)
for `EtaleOrder.monogenicZetaPoly`. -/
theorem monogenicZetaPoly_spec (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {s : ℂ} (hs : 0 < s.re) :
    prodEulerDenom K L s * Ideal.idealZeta Λ s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (monogenicZetaPoly Λ hΔ hΛ hspan) :=
  (existsUnique_monogenicZetaPoly Λ hΔ hΛ hspan).choose_spec.1 s hs

private lemma monogenicZetaPoly_properties (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n) :
    (monogenicZetaPoly Λ hΔ hΛ hspan).coeff 0 = 1 ∧
      (monogenicZetaPoly Λ hΔ hΛ hspan).natDegree = 2 * n ∧
      (∀ k : ℕ, k ≤ 2 * n →
        (monogenicZetaPoly Λ hΔ hΛ hspan).coeff (2 * n - k) * (Nat.card 𝓀[K] : ℤ) ^ k =
          (monogenicZetaPoly Λ hΔ hΛ hspan).coeff k * (Nat.card 𝓀[K] : ℤ) ^ n) := by
  obtain ⟨_, Q, hQ_spec, hQ0, hdeg, hsymm⟩ := exists_monogenic_zeta_poly_core Λ hΔ hΛ hspan hn
  have heq : monogenicZetaPoly Λ hΔ hΛ hspan = Q :=
    ((existsUnique_monogenicZetaPoly Λ hΔ hΛ hspan).choose_spec.2 Q hQ_spec).symm
  rw [heq]
  exact ⟨hQ0, hdeg, hsymm⟩

/-- Constant term $P_\Lambda(0) = 1$ of `EtaleOrder.monogenicZetaPoly`. -/
@[simp, grind =]
theorem monogenicZetaPoly_eval_zero (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) :
    (monogenicZetaPoly Λ hΔ hΛ hspan).eval 0 = 1 := by
  obtain ⟨n, ⟨hn0, -⟩, -⟩ := existsUnique_monogenic_index_pow hΔ (hΛ ▸ hspan)
  have hn : Nat.card (prodIntegerOrder K L ⧸
      Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n := by
    rwa [hΛ]
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact (monogenicZetaPoly_properties Λ hΔ hΛ hspan hn).1

/-- Exact degree $\deg P_\Lambda = 2 n$ when $[\mathcal{O}_L : \Lambda] = q^n$. -/
theorem monogenicZetaPoly_natDegree (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n) :
    (monogenicZetaPoly Λ hΔ hΛ hspan).natDegree = 2 * n :=
  (monogenicZetaPoly_properties Λ hΔ hΛ hspan hn).2.1

/-- Reciprocal $q$-power coefficient symmetry $P_\Lambda^{(2 n - k)} q^k = P_\Lambda^{(k)} q^n$
($0 \le k \le 2 n$). -/
theorem monogenicZetaPoly_coeff_symm (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n)
    {k : ℕ} (hk : k ≤ 2 * n) :
    (monogenicZetaPoly Λ hΔ hΛ hspan).coeff (2 * n - k) * (Nat.card 𝓀[K] : ℤ) ^ k =
      (monogenicZetaPoly Λ hΔ hΛ hspan).coeff k * (Nat.card 𝓀[K] : ℤ) ^ n :=
  (monogenicZetaPoly_properties Λ hΔ hΛ hspan hn).2.2 k hk

/-- **Algebraic functional equation over an arbitrary field $E$:** whenever $q \ne 0$ in $E$ and
$x \in E^\times$, $(q x^2)^n P_\Lambda((q x)^{-1}) = P_\Lambda(x)$. -/
theorem monogenicZetaPoly_functional_eq {E : Type*} [Field E]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n)
    (hq : (Nat.card 𝓀[K] : E) ≠ 0) {x : E} (hx : x ≠ 0) :
    ((Nat.card 𝓀[K] : E) * x ^ 2) ^ n *
        Polynomial.aeval (((Nat.card 𝓀[K] : E) * x)⁻¹) (monogenicZetaPoly Λ hΔ hΛ hspan) =
      Polynomial.aeval x (monogenicZetaPoly Λ hΔ hΛ hspan) :=
  poly_field_functional_eq (monogenicZetaPoly_natDegree Λ hΔ hΛ hspan hn)
    (fun _ hk ↦ monogenicZetaPoly_coeff_symm Λ hΔ hΛ hspan hn hk) hq hx

/-- **Meromorphic functional equation on $\mathbb{C}$:** for every $s \in \mathbb{C}$,
$q^{n s} P_\Lambda(q^{-s}) = q^{n (1 - s)} P_\Lambda(q^{-(1 - s)})$. -/
theorem monogenicZetaPoly_functional_eq_complex (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n)
    (s : ℂ) :
    (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * s) *
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (monogenicZetaPoly Λ hΔ hΛ hspan) =
      (Nat.card 𝓀[K] : ℂ) ^ ((n : ℂ) * (1 - s)) *
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-(1 - s))) (monogenicZetaPoly Λ hΔ hΛ hspan) := by
  set q := Nat.card 𝓀[K]
  have hq_pos : 0 < q := Nat.card_pos
  have hqC0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let x : ℂ := (q : ℂ) ^ (-s)
  have hx0 : x ≠ 0 := by dsimp [x]; rw [natCast_cpow_eq_exp hq_pos]; exact Complex.exp_ne_zero _
  have hfeq := monogenicZetaPoly_functional_eq (E := ℂ) Λ hΔ hΛ hspan hn hqC0 hx0
  have hq_exp : (q : ℂ) = Complex.exp ((Real.log q : ℂ) * 1) := by
    have h1 := natCast_cpow_eq_exp hq_pos 1
    rwa [Complex.cpow_one] at h1
  have hqx_inv : ((q : ℂ) * x)⁻¹ = (q : ℂ) ^ (-(1 - s)) := by
    dsimp [x]
    rw [natCast_cpow_eq_exp hq_pos, natCast_cpow_eq_exp hq_pos]
    conv_lhs => rw [hq_exp, ← Complex.exp_add, ← Complex.exp_neg]
    exact congrArg Complex.exp (by ring)
  have hpref : (q : ℂ) ^ ((n : ℂ) * s) * ((q : ℂ) * x ^ 2) ^ n =
      (q : ℂ) ^ ((n : ℂ) * (1 - s)) := by
    dsimp [x]
    rw [natCast_cpow_nat_mul hq_pos n s, natCast_cpow_nat_mul hq_pos n (1 - s), ← mul_pow]
    congr 1
    rw [natCast_cpow_eq_exp hq_pos, natCast_cpow_eq_exp hq_pos, natCast_cpow_eq_exp hq_pos,
      ← Complex.exp_natCast_mul]
    conv_lhs => rw [hq_exp, ← Complex.exp_add, ← Complex.exp_add]
    exact congrArg Complex.exp (by push_cast; ring)
  calc (q : ℂ) ^ ((n : ℂ) * s) * Polynomial.aeval x (monogenicZetaPoly Λ hΔ hΛ hspan)
      = (q : ℂ) ^ ((n : ℂ) * s) * (((q : ℂ) * x ^ 2) ^ n *
          Polynomial.aeval (((q : ℂ) * x)⁻¹) (monogenicZetaPoly Λ hΔ hΛ hspan)) := by rw [← hfeq]
    _ = ((q : ℂ) ^ ((n : ℂ) * s) * ((q : ℂ) * x ^ 2) ^ n) *
          Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) (monogenicZetaPoly Λ hΔ hΛ hspan) := by
        rw [hqx_inv, ← mul_assoc]
    _ = (q : ℂ) ^ ((n : ℂ) * (1 - s)) *
          Polynomial.aeval ((q : ℂ) ^ (-(1 - s))) (monogenicZetaPoly Λ hΔ hΛ hspan) := by
        rw [hpref]

/-- **Completed zeta functional equation on the critical strip $0 < \mathrm{Re}(s) < 1$:**
$\widehat{\zeta}_{\Lambda, n}(s) = \widehat{\zeta}_{\Lambda, n}(1 - s)$. -/
theorem completedIdealZeta_functional_eq (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n)
    {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    completedIdealZeta K L Λ n s = completedIdealZeta K L Λ n (1 - s) := by
  have hs1_pos : 0 < (1 - s).re := by simp; linarith
  rw [completedIdealZeta_def, completedIdealZeta_def, mul_assoc, mul_assoc,
    monogenicZetaPoly_spec Λ hΔ hΛ hspan hs₀, monogenicZetaPoly_spec Λ hΔ hΛ hspan hs1_pos]
  exact monogenicZetaPoly_functional_eq_complex Λ hΔ hΛ hspan hn s

end YunMonogenicZeta

/-! ### 5. Concrete triadic benchmarks -/

section TriadicBenchmarks

/-- Prime-3 `Fact` instance for triadic local-field benchmarks. -/
local instance instFactPrimeThreeMZ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Self-extension valuation compatibility on $\mathbb{Q}_3$. -/
local instance instValuativeExtensionPadicThreeMZ : ValuativeExtension ℚ_[3] ℚ_[3] where
  vle_iff_vle := Iff.rfl

/-- The maximal order $\mathcal{O}_{\mathbb{Q}_3}$ in $\mathbb{Q}_3$ is generated over itself by
$0$. -/
theorem adjoin_zero_eq_prodIntegerOrder_padic_three :
    prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) =
      Algebra.adjoin 𝒪[ℚ_[3]] ({(0 : Fin 1 → ℚ_[3])} : Set (Fin 1 → ℚ_[3])) := by
  apply le_antisymm
  · intro x hx
    have hx_eq : x = algebraMap 𝒪[ℚ_[3]] (Fin 1 → ℚ_[3]) ⟨x 0, hx 0⟩ := by
      ext i; fin_cases i; rfl
    rw [hx_eq]; exact Subalgebra.algebraMap_mem _ _
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (prodIntegerOrder _ _).zero_mem)

/-- The maximal order $\mathcal{O}_{\mathbb{Q}_3}$ spans $\mathbb{Q}_3$ over $\mathbb{Q}_3$. -/
theorem span_prodIntegerOrder_padic_three :
    Submodule.span ℚ_[3]
      (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) : Set (Fin 1 → ℚ_[3])) = ⊤ :=
  Submodule.IsFullLattice.span_eq_top (A := ℚ_[3])
    (M := (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).toSubmodule)

/-- For the maximal order $\mathcal{O}_{\mathbb{Q}_3}$ in $\mathbb{Q}_3$ ($n = 0$), the zeta
polynomial is identically $1$. -/
theorem monogenicZetaPoly_maximal_padic_three :
    monogenicZetaPoly (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]))
      (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).zero_mem
      adjoin_zero_eq_prodIntegerOrder_padic_three span_prodIntegerOrder_padic_three = 1 := by
  set P := monogenicZetaPoly (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]))
    (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).zero_mem
    adjoin_zero_eq_prodIntegerOrder_padic_three span_prodIntegerOrder_padic_three
  have hdeg : P.natDegree = 0 := by
    simpa using monogenicZetaPoly_natDegree (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]))
      (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).zero_mem
      adjoin_zero_eq_prodIntegerOrder_padic_three span_prodIntegerOrder_padic_three (n := 0)
      (by simpa using natCard_quotient_prodIntegerOrder_self_padic_three)
  have h0 : P.eval 0 = 1 := monogenicZetaPoly_eval_zero _ _ _ _
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_zero_eq_eval_zero, h0, map_one]

/-- Euler identity $(1 - 3^{-s}) \zeta_{\mathbb{Z}_3}(s) = 1$ ($\mathrm{Re}(s) > 0$) on
$\mathbb{Q}_3$. -/
theorem idealZeta_maximal_padic_three {s : ℂ} (hs : 0 < s.re) :
    (1 - (3 : ℂ) ^ (-s)) *
        Ideal.idealZeta (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])) s = 1 := by
  have hspec := monogenicZetaPoly_spec (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]))
    (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).zero_mem
    adjoin_zero_eq_prodIntegerOrder_padic_three span_prodIntegerOrder_padic_three hs
  rw [monogenicZetaPoly_maximal_padic_three, map_one] at hspec
  have hden : prodEulerDenom ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) s = 1 - (3 : ℂ) ^ (-s) := by
    rw [prodEulerDenom_def, Fin.prod_univ_one, Padic.natCard_residueField]
    have hf1 : TauCeti.inertiaDegree ℚ_[3] ℚ_[3] = 1 :=
      (TauCeti.inertiaDegree_def ℚ_[3] ℚ_[3]).trans (Module.finrank_self 𝓀[ℚ_[3]])
    rw [hf1]; simp
  rwa [hden] at hspec

/-- The split triadic monogenic order $\mathbb{Z}_3[(3, 0)] \subseteq \mathbb{Q}_3 \times
\mathbb{Q}_3$. -/
noncomputable def splitTriadicOrder : Subalgebra 𝒪[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
  Algebra.adjoin 𝒪[ℚ_[3]] ({![(3 : ℚ_[3]), 0]} : Set (Fin 2 → ℚ_[3]))

/-- Explicit `Algebra.adjoin` formula for `EtaleOrder.splitTriadicOrder`. -/
theorem splitTriadicOrder_def :
    splitTriadicOrder =
      Algebra.adjoin 𝒪[ℚ_[3]] ({![(3 : ℚ_[3]), 0]} : Set (Fin 2 → ℚ_[3])) := rfl

/-- Integrality of the generator $(3, 0)$ of `EtaleOrder.splitTriadicOrder`. -/
theorem gen_mem_prodIntegerOrder_splitTriadic :
    (![(3 : ℚ_[3]), 0] : Fin 2 → ℚ_[3]) ∈ prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3]) := by
  intro i; fin_cases i
  · change (3 : ℚ_[3]) ∈ 𝒪[ℚ_[3]]
    rw [← map_ofNat (algebraMap 𝒪[ℚ_[3]] ℚ_[3]) 3]; exact (3 : 𝒪[ℚ_[3]]).property
  · exact (prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3])).zero_mem 1

/-- `EtaleOrder.splitTriadicOrder` spans $\mathbb{Q}_3 \times \mathbb{Q}_3$ over $\mathbb{Q}_3$. -/
theorem span_splitTriadicOrder :
    Submodule.span ℚ_[3] (splitTriadicOrder : Set (Fin 2 → ℚ_[3])) = ⊤ := by
  rw [eq_top_iff]; intro v _
  have h1_mem : (1 : Fin 2 → ℚ_[3]) ∈ splitTriadicOrder := splitTriadicOrder.one_mem
  have hg_mem : (![(3 : ℚ_[3]), 0] : Fin 2 → ℚ_[3]) ∈ splitTriadicOrder :=
    Algebra.self_mem_adjoin_singleton 𝒪[ℚ_[3]] _
  have hdecomp : v = ((v 0 - v 1) * (3 : ℚ_[3])⁻¹) • ![(3 : ℚ_[3]), 0] +
      (v 1) • (1 : Fin 2 → ℚ_[3]) := by
    have h3_ne : (3 : ℚ_[3]) ≠ 0 := by norm_num
    ext i; fin_cases i
    · change v 0 = ((v 0 - v 1) * (3 : ℚ_[3])⁻¹) * 3 + v 1 * 1
      calc v 0 = (v 0 - v 1) * ((3 : ℚ_[3])⁻¹ * 3) + v 1 := by
            rw [inv_mul_cancel₀ h3_ne, mul_one, sub_add_cancel]
        _ = ((v 0 - v 1) * (3 : ℚ_[3])⁻¹) * 3 + v 1 * 1 := by ring
    · simp
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hg_mem))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1_mem))

/-- Index $[\mathbb{Z}_3 \times \mathbb{Z}_3 : \mathbb{Z}_3[(3, 0)]] = 3$ ($n = 1$) of
`EtaleOrder.splitTriadicOrder`. -/
theorem natCard_quotient_splitTriadicOrder :
    Nat.card (prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3]) ⧸
      splitTriadicOrder.toSubmodule.submoduleOf
        (prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3])).toSubmodule) = 3 := by
  let OL := prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3])
  let eOL := prodIntegerOrderEquiv ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3])
  let I3 : Ideal 𝒪[ℚ_[3]] := Ideal.span ({(3 : 𝒪[ℚ_[3]])} : Set 𝒪[ℚ_[3]])
  have hI3_max : I3 = 𝓂[ℚ_[3]] := (TauCeti.Padic.irreducible_natCast_self 3).maximalIdeal_eq.symm
  let π₀ : OL →ₐ[𝒪[ℚ_[3]]] (𝒪[ℚ_[3]] ⧸ I3) := (Ideal.Quotient.mkₐ 𝒪[ℚ_[3]] I3).comp
    ((Pi.evalAlgHom 𝒪[ℚ_[3]] (fun _ : Fin 2 ↦ 𝒪[ℚ_[3]]) 0).comp eOL.symm.toAlgHom)
  let π₁ : OL →ₐ[𝒪[ℚ_[3]]] (𝒪[ℚ_[3]] ⧸ I3) := (Ideal.Quotient.mkₐ 𝒪[ℚ_[3]] I3).comp
    ((Pi.evalAlgHom 𝒪[ℚ_[3]] (fun _ : Fin 2 ↦ 𝒪[ℚ_[3]]) 1).comp eOL.symm.toAlgHom)
  let EqAlg : Subalgebra 𝒪[ℚ_[3]] OL := AlgHom.equalizer π₀ π₁
  have hmem_iff : ∀ x : OL, x.val ∈ splitTriadicOrder ↔
      Ideal.Quotient.mk I3 (eOL.symm x 0) = Ideal.Quotient.mk I3 (eOL.symm x 1) := fun x ↦ by
    constructor
    · intro hx
      let g : OL := ⟨![(3 : ℚ_[3]), 0], gen_mem_prodIntegerOrder_splitTriadic⟩
      have hmap_adjoin : splitTriadicOrder =
          (Algebra.adjoin 𝒪[ℚ_[3]] ({g} : Set OL)).map OL.val := by
        rw [splitTriadicOrder_def, AlgHom.map_adjoin_singleton]; rfl
      rw [hmap_adjoin] at hx; obtain ⟨y, hy, hyx⟩ := hx; obtain rfl := Subtype.ext hyx
      have hle_eq : Algebra.adjoin 𝒪[ℚ_[3]] ({g} : Set OL) ≤ EqAlg := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        change Ideal.Quotient.mk I3 (eOL.symm g 0) = Ideal.Quotient.mk I3 (eOL.symm g 1)
        have hg0 : eOL.symm g 0 = 3 := Subtype.ext (map_ofNat (algebraMap 𝒪[ℚ_[3]] ℚ_[3]) 3).symm
        have hg1 : eOL.symm g 1 = 0 := Subtype.ext (by simp [g, eOL])
        rw [hg0, hg1, map_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self _
      exact hle_eq hy
    · intro heq_mod
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq_mod)
      have hx_eq : x.val = c • ![(3 : ℚ_[3]), 0] +
          algebraMap 𝒪[ℚ_[3]] (Fin 2 → ℚ_[3]) (eOL.symm x 1) := by
        have hc_val : x.val 0 - x.val 1 = 3 * (c : ℚ_[3]) := by
          have hv := congrArg (algebraMap 𝒪[ℚ_[3]] ℚ_[3]) hc
          rw [map_sub, map_mul, map_ofNat] at hv
          rw [← prodIntegerOrderEquiv_symm_apply ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3]) x 0,
            ← prodIntegerOrderEquiv_symm_apply ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3]) x 1]; exact hv
        ext i; fin_cases i
        · change x.val 0 = (c : ℚ_[3]) * 3 + x.val 1; linear_combination hc_val
        · change x.val 1 = (c : ℚ_[3]) * 0 + x.val 1; ring
      rw [hx_eq]
      exact splitTriadicOrder.add_mem
        (splitTriadicOrder.toSubmodule.smul_mem c (Algebra.self_mem_adjoin_singleton _ _))
        (splitTriadicOrder.algebraMap_mem _)
  let ψ : OL →ₗ[𝒪[ℚ_[3]]] (𝒪[ℚ_[3]] ⧸ I3) := π₀.toLinearMap - π₁.toLinearMap
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; refine ⟨eOL ![a, 0], ?_⟩
    change Ideal.Quotient.mk I3 (eOL.symm (eOL ![a, 0]) 0) -
      Ideal.Quotient.mk I3 (eOL.symm (eOL ![a, 0]) 1) = Ideal.Quotient.mk I3 a
    rw [eOL.symm_apply_apply]; simp
  have hker : LinearMap.ker ψ = splitTriadicOrder.toSubmodule.submoduleOf OL.toSubmodule := by
    ext x; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; exact (hmem_iff x).symm
  let eqv := (Submodule.Quotient.equiv _ _ (LinearEquiv.refl 𝒪[ℚ_[3]] OL) (by
    rw [show (LinearEquiv.refl 𝒪[ℚ_[3]] OL).toLinearMap = LinearMap.id from rfl,
      Submodule.map_id, hker])).symm.trans (ψ.quotKerEquivOfSurjective hsurj)
  rw [Nat.card_congr eqv.toEquiv, hI3_max]; exact Padic.natCard_residueField 3

/-- Degree, constant term, and leading coefficient of `EtaleOrder.monogenicZetaPoly` on
`EtaleOrder.splitTriadicOrder` ($n = 1$). -/
theorem monogenicZetaPoly_splitTriadicOrder :
    let P := monogenicZetaPoly splitTriadicOrder gen_mem_prodIntegerOrder_splitTriadic
      splitTriadicOrder_def span_splitTriadicOrder
    P.natDegree = 2 ∧ P.eval 0 = 1 ∧ P.coeff 2 = 3 := by
  dsimp only
  have hn1 : Nat.card (prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3]) ⧸
      splitTriadicOrder.toSubmodule.submoduleOf
        (prodIntegerOrder ℚ_[3] (fun _ : Fin 2 ↦ ℚ_[3])).toSubmodule) =
      (Nat.card 𝓀[ℚ_[3]]) ^ 1 := by
    rw [natCard_quotient_splitTriadicOrder, Padic.natCard_residueField, pow_one]
  have hdeg := monogenicZetaPoly_natDegree splitTriadicOrder
    gen_mem_prodIntegerOrder_splitTriadic splitTriadicOrder_def span_splitTriadicOrder hn1
  have hev0 := monogenicZetaPoly_eval_zero splitTriadicOrder
    gen_mem_prodIntegerOrder_splitTriadic splitTriadicOrder_def span_splitTriadicOrder
  have hsym := monogenicZetaPoly_coeff_symm splitTriadicOrder
    gen_mem_prodIntegerOrder_splitTriadic splitTriadicOrder_def span_splitTriadicOrder hn1
    (k := 0) (Nat.zero_le 2)
  rw [Padic.natCard_residueField, pow_zero, mul_one, pow_one,
    Polynomial.coeff_zero_eq_eval_zero, hev0, one_mul] at hsym
  exact ⟨hdeg, hev0, hsym⟩

end TriadicBenchmarks

end EtaleOrder
