module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint

/-!
# Möbius-Twisted Dirichlet Series at the Boundary `s = 1` and Congruence-Class Sums

This module develops ordered and absolute convergence formulas for Möbius-twisted Dirichlet
$L$-series $L(\chi \cdot \mu, s) = L(\chi, s)^{-1}$, symmetric partial-sum congruence-class
expansions for $\sum_{m \equiv a \pmod n} \mu(\lvert m \rvert)\,m^{-r}$, and cotangent-Möbius
unit-orthogonality and parity-folding identities on $(\mathbb{Z}/n\mathbb{Z})^\times$:

1. **Boundary convergence of $\sum_{1 \le m \le K} \chi(m)\,\mu(m)\,m^{-1}$**: For every positive
   modulus $N \ge 1$ and complex Dirichlet character $\chi$ modulo $N$, applying Newman's Tauberian
   theorem `TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one` to $(L(\chi, s))^{-1}$ when
   $\chi \ne 1$ and to $(s - 1)\,\zeta_1(s)^{-1} \prod_{p \mid N} (1 - p^{-s})^{-1}$ when
   $\chi = 1$ yields the ordered partial-sum limit $L(\chi, 1)^{-1}$ (for $\chi \ne 1$) and $0$
   (for $\chi = 1$, including the untwisted prime-number-theorem relation
   $\sum_{1 \le m \le K} \mu(m)/m \to 0$).
2. **Symmetric congruence-class sums**: For odd $\chi$, symmetric partial sums over $[-K, K]$
   converge to $2\,L(\chi, 1)^{-1}$, whereas for even $\chi$ every symmetric partial sum vanishes
   identically; multiplicative character orthogonality evaluates the symmetric partial sums of
   $\mu(\lvert m \rvert)/m$ in unit residue classes $m \equiv a \pmod n$.
3. **Cotangent-Möbius unit orthogonality and higher-weight divisor cancellation**: Expressing
   $\pi \cot(\pi u / n)$ via `DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot` yields the
   conditional $r = 1$ orthogonality identity on $(\mathbb{Z}/n\mathbb{Z})^\times$, while for
   $r \ge 2$ absolute convergence and Dirichlet convolution reduce the bilinear sum over
   $(\mathbb{Z}/n\mathbb{Z})^\times$ to $2(\delta_{u, v} + (-1)^r \delta_{u, -v})$.
4. **Parity-folded positive coprime sums**: Exact finite-$K$ and $r \ge 2$ identities rewriting
   positive coprime sums $\sum_{m > 0, (m,n)=1} \mu(m)\,g(m)\,m^{-r}$ for functions of parity
   $g(-u) = (-1)^r g(u)$ as half the symmetric unit-class average over
   $(\mathbb{Z}/n\mathbb{Z})^\times$.

## Main declarations

* `DirichletCharacter.differentiableOn_inv_LFunction`,
  `DirichletCharacter.LSeriesHasSum_mul_moebius_inv_LFunction`,
  `DirichletCharacter.tendsto_sum_Icc_moebius_mul_div_inv_LFunction_one`,
  `DirichletCharacter.tendsto_sum_Icc_moebius_mul_div_zero_of_one`,
  `DirichletCharacter.tendsto_sum_Icc_moebius_mul_div`,
  `ArithmeticFunction.tendsto_sum_Icc_moebius_div_zero`
* `DirichletCharacter.sum_Icc_neg_moebius_div_eq_zero_of_even`,
  `DirichletCharacter.sum_Icc_neg_moebius_div_eq_two_mul_of_odd`,
  `DirichletCharacter.tendsto_symmetric_Icc_moebius_mul_div_of_odd`,
  `DirichletCharacter.tendsto_symmetric_Icc_moebius_mul_div`
* `ZMod.sum_Icc_neg_moebius_congruence_div_eq`,
  `ZMod.tendsto_symmetric_Icc_moebius_congruence_div`,
  `ZMod.tendsto_symmetric_Icc_moebius_congruence_div_real`
* `ZMod.sum_mul_cot_eq_zero_of_even`,
  `ZMod.cot_pi_val_div_eq_sum_odd_LFunction`,
  `ZMod.tendsto_sum_units_cot_mul_symmetric_Icc_moebius`
* `ArithmeticFunction.summable_moebius_div_int_pow`,
  `ZMod.summable_moebius_congruence_div_pow`,
  `Int.tendsto_symmetric_Icc_of_summable`,
  `ZMod.sum_units_tsum_congruence_div_pow_mul_moebius`,
  `ZMod.tsum_moebius_congruence_div_pow_eq_sum_LFunction_inv`
* `ZMod.sum_Icc_coprime_mul_eq_half_sum_units_symmetric`,
  `ZMod.tendsto_sum_Icc_coprime_mul_div_of_odd_parity`,
  `ZMod.summable_nat_coprime_mul_div_pow`,
  `ZMod.tsum_nat_coprime_mul_div_pow_eq_half_sum_units`

## References

* Kurt Girstmair, *Hecke's inverse cotangent numbers*, arXiv:2503.01349 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Finset
open scoped Topology ArithmeticFunction.Moebius ComplexConjugate Real LSeries.notation

/-! ### Ordered Boundary Convergence of Möbius-Twisted Dirichlet L-Series -/

namespace DirichletCharacter

section BoundaryConvergence

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
private lemma norm_mul_moebius_le_one (n : ℕ) : ‖χ n * (μ n : ℂ)‖ ≤ (1 : ℝ) := by
  rw [norm_mul]
  calc
    ‖χ n‖ * ‖(μ n : ℂ)‖ ≤ 1 * 1 := by
      refine mul_le_mul (χ.norm_le_one n) ?_ (norm_nonneg _) zero_le_one
      have hμ : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      rw [Complex.norm_intCast]
      exact_mod_cast hμ
    _ = 1 := one_mul 1

/-- For a nontrivial Dirichlet character `χ` of positive level, `(χ.LFunction ·)⁻¹` is
holomorphic on the open set `{s | χ.LFunction s ≠ 0}`, which contains the closed half-plane
`{s | 1 ≤ s.re}`. -/
theorem differentiableOn_inv_LFunction (hχ : χ ≠ 1) :
    IsOpen {s : ℂ | χ.LFunction s ≠ 0} ∧
      {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | χ.LFunction s ≠ 0} ∧
      DifferentiableOn ℂ (fun s ↦ (χ.LFunction s)⁻¹) {s : ℂ | χ.LFunction s ≠ 0} := by
  have hdiff := differentiable_LFunction hχ
  refine ⟨isOpen_ne.preimage hdiff.continuous, ?_, ?_⟩
  · intro s hs
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
  · intro s hs
    exact ((hdiff s).inv hs).differentiableWithinAt

/-- On `1 < s.re`, the Dirichlet series of `↗χ * ↗μ` sums unconditionally to `(χ.LFunction s)⁻¹`. -/
theorem LSeriesHasSum_mul_moebius_inv_LFunction {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (↗χ * ↗μ) s (χ.LFunction s)⁻¹ := by
  have hsum : LSeriesSummable (↗χ * ↗μ) s :=
    LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hmul : χ.LFunction s * L (↗χ * ↗μ) s = 1 := by
    rw [χ.LFunction_eq_LSeries hs]
    exact LSeries.mul_mu_eq_one χ hs
  have hinv : L (↗χ * ↗μ) s = (χ.LFunction s)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [← hinv]
  exact hsum.LSeriesHasSum

/-- For a nontrivial Dirichlet character `χ` of positive level, the ordered partial sums of its
Möbius-twisted series at `s = 1` converge to `(χ.LFunction 1)⁻¹`. -/
theorem tendsto_sum_Icc_moebius_mul_div_inv_LFunction_one (hχ : χ ≠ 1) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc 1 K, χ m * (μ m : ℂ) / (m : ℂ)) atTop
      (𝓝 (χ.LFunction 1)⁻¹) := by
  obtain ⟨hΩ, hcover, hF⟩ := differentiableOn_inv_LFunction χ hχ
  have h := TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one
    (fun n _ ↦ norm_mul_moebius_le_one χ n) hΩ hcover hF
    (fun s hs ↦ LSeriesHasSum_mul_moebius_inv_LFunction χ hs)
  refine h.congr fun K ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- For the trivial Dirichlet character `1` of positive level, the ordered partial sums of its
Möbius-twisted series at `s = 1` converge to `0`. -/
theorem tendsto_sum_Icc_moebius_mul_div_zero_of_one :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc 1 K, (1 : DirichletCharacter ℂ N) m * (μ m : ℂ) / (m : ℂ))
      atTop (𝓝 0) := by
  let P : ℂ → ℂ := fun s ↦ ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))
  let F : ℂ → ℂ := fun s ↦ (s - 1) * (riemannZeta₁ s)⁻¹ * (P s)⁻¹
  let Ω : Set ℂ := {s : ℂ | riemannZeta₁ s ≠ 0 ∧ P s ≠ 0}
  have hPcont : Continuous P := by
    refine continuous_finsetProd N.primeFactors fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
    exact continuous_const.sub (Continuous.const_cpow continuous_neg (.inl hp0))
  have hPdiff : Differentiable ℂ P := by
    intro s
    refine DifferentiableAt.fun_finsetProd fun p hp ↦ ?_
    have hp0 : (p : ℂ) ∈ Complex.slitPlane :=
      Complex.natCast_mem_slitPlane.mpr (Nat.pos_of_mem_primeFactors hp).ne'
    exact (differentiableAt_const 1).sub
      ((differentiableAt_const (p : ℂ)).cpow differentiableAt_id.neg hp0)
  have hΩ : IsOpen Ω :=
    (isOpen_ne.preimage differentiable_riemannZeta₁.continuous).inter (isOpen_ne.preimage hPcont)
  have hcover : {s : ℂ | 1 ≤ s.re} ⊆ Ω := by
    intro s hs
    change (1 : ℝ) ≤ s.re at hs
    refine ⟨?_, ?_⟩
    · rcases eq_or_ne s 1 with rfl | hs1
      · simp [riemannZeta₁_one]
      · have hz := riemannZeta_ne_zero_of_one_le_re hs
        rw [riemannZeta_eq_inv_sub_mul hs1] at hz
        exact right_ne_zero_of_mul hz
    · refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hpr.pos, Complex.neg_re]
        calc
          (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (p : ℝ)⁻¹ := Real.rpow_neg_one p
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp2
          _ < 1 := by norm_num
      exact sub_ne_zero.mpr fun h ↦ hnorm.ne (by simp [← h])
  have hF : DifferentiableOn ℂ F Ω := by
    intro s hs
    exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      ((differentiable_riemannZeta₁ s).inv hs.1)).mul
      ((hPdiff s).inv hs.2)).differentiableWithinAt
  have hseries : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (↗(1 : DirichletCharacter ℂ N) * ↗μ) s (F s) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    have heq : ((1 : DirichletCharacter ℂ N).LFunction s)⁻¹ = F s := by
      have htriv := LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
      rw [LFunctionTrivChar] at htriv
      rw [htriv, riemannZeta_eq_inv_sub_mul hs1]
      simp only [P, F, mul_inv]
      rw [inv_inv]
      ring
    rw [← heq]
    exact LSeriesHasSum_mul_moebius_inv_LFunction (1 : DirichletCharacter ℂ N) hs
  have hlim := TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one
    (fun n _ ↦ norm_mul_moebius_le_one (1 : DirichletCharacter ℂ N) n) hΩ hcover hF hseries
  have hF1 : F 1 = 0 := by simp [F]
  rw [hF1] at hlim
  refine hlim.congr fun K ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp

/-- Combined ordered limit at `s = 1` for every complex Dirichlet character `χ` of positive level:
`∑ m ∈ Icc 1 K, χ m * μ m / m → if χ = 1 then 0 else (χ.LFunction 1)⁻¹`. -/
theorem tendsto_sum_Icc_moebius_mul_div [Decidable (χ = 1)] :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc 1 K, χ m * (μ m : ℂ) / (m : ℂ)) atTop
      (𝓝 (if χ = 1 then 0 else (χ.LFunction 1)⁻¹)) := by
  by_cases hχ : χ = 1
  · subst hχ
    simpa using tendsto_sum_Icc_moebius_mul_div_zero_of_one
  · simpa [hχ] using tendsto_sum_Icc_moebius_mul_div_inv_LFunction_one χ hχ

end BoundaryConvergence

end DirichletCharacter

namespace ArithmeticFunction

/-- The ordered partial sums `∑ m ∈ Icc 1 K, μ m / m` converge to `0`. -/
theorem tendsto_sum_Icc_moebius_div_zero :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc 1 K, (μ m : ℂ) / (m : ℂ)) atTop (𝓝 0) := by
  have h := DirichletCharacter.tendsto_sum_Icc_moebius_mul_div_zero_of_one (N := 1)
  refine h.congr fun K ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp

end ArithmeticFunction

/-! ### Symmetric Partial Sums and Unit Residue-Class Limits -/

private lemma int_Icc_neg_eq_union (K : ℕ) :
    Icc (-(K : ℤ)) K =
      (Icc 1 K).map ⟨(fun m : ℕ ↦ (m : ℤ)), Nat.cast_injective⟩ ∪
        insert 0 ((Icc 1 K).map ⟨(fun m : ℕ ↦ -(m : ℤ)),
          neg_injective.comp Nat.cast_injective⟩) := by
  ext m
  simp only [mem_Icc, mem_union, mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hm
    rcases lt_trichotomy m 0 with hneg | rfl | hpos
    · right
      right
      have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hneg.le
      refine ⟨m.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · right
      left
      rfl
    · left
      have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hpos.le
      refine ⟨m.natAbs, ⟨by omega, by omega⟩, hnat⟩
  · rintro (⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩) <;> omega

private lemma int_Icc_neg_disjoint (K : ℕ) :
    Disjoint ((Icc 1 K).map ⟨(fun m : ℕ ↦ (m : ℤ)), Nat.cast_injective⟩)
      (insert 0 ((Icc 1 K).map ⟨(fun m : ℕ ↦ -(m : ℤ)),
        neg_injective.comp Nat.cast_injective⟩)) := by
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_Icc, mem_insert] at hm1 hm2
  rcases hm1 with ⟨a, ha, rfl⟩
  rcases hm2 with h0 | ⟨b, hb, h⟩ <;> omega

private lemma zero_notMem_neg_Icc_map (K : ℕ) :
    (0 : ℤ) ∉ (Icc 1 K).map
      ⟨(fun m : ℕ ↦ -(m : ℤ)), neg_injective.comp Nat.cast_injective⟩ := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_Icc]
  rintro ⟨a, ha, h⟩
  omega

namespace DirichletCharacter

section SymmetricSums

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
private lemma symm_neg_eq_of_even (hχ : χ.Even) (m : ℤ) :
    χ (-m : ℤ) * (μ (-m).natAbs : ℂ) / ((-m : ℤ) : ℂ) =
      -(χ m * (μ m.natAbs : ℂ) / (m : ℂ)) := by
  simp only [Int.cast_neg, Int.natAbs_neg, hχ.eval_neg, div_neg]

omit [NeZero N] in
private lemma symm_neg_eq_of_odd (hχ : χ.Odd) (m : ℤ) :
    χ (-m : ℤ) * (μ (-m).natAbs : ℂ) / ((-m : ℤ) : ℂ) =
      χ m * (μ m.natAbs : ℂ) / (m : ℂ) := by
  simp only [Int.cast_neg, Int.natAbs_neg, hχ.eval_neg, neg_mul, neg_div_neg_eq]

omit [NeZero N] in
/-- For an even Dirichlet character `χ`, every symmetric partial sum of `χ(m) μ(|m|) / m` over
`[-K, K]` vanishes identically. -/
theorem sum_Icc_neg_moebius_div_eq_zero_of_even (hχ : χ.Even) (K : ℕ) :
    ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ) = 0 := by
  refine Finset.sum_involution (fun m _ ↦ -m) ?_ ?_ ?_ ?_
  · intro m _
    rw [symm_neg_eq_of_even χ hχ m, add_neg_cancel]
  · intro m _ hne heq
    apply hne
    have hm0 : m = 0 := by omega
    simp [hm0]
  · intro m hm
    rw [mem_Icc] at hm ⊢
    omega
  · intro m _
    exact neg_neg m

omit [NeZero N] in
/-- For an odd Dirichlet character `χ`, every symmetric partial sum over `[-K, K]` equals twice
the positive partial sum over `Icc 1 K`. -/
theorem sum_Icc_neg_moebius_div_eq_two_mul_of_odd (hχ : χ.Odd) (K : ℕ) :
    ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ) =
      2 * ∑ m ∈ Icc 1 K, χ m * (μ m : ℂ) / (m : ℂ) := by
  let g : ℤ → ℂ := fun m ↦ χ m * (μ m.natAbs : ℂ) / (m : ℂ)
  change ∑ m ∈ Icc (-(K : ℤ)) K, g m = _
  rw [int_Icc_neg_eq_union K, Finset.sum_union (int_Icc_neg_disjoint K),
    Finset.sum_insert (zero_notMem_neg_Icc_map K)]
  have hg0 : g 0 = 0 := by simp [g]
  have hpos : ∑ m ∈ (Icc 1 K).map ⟨(fun m : ℕ ↦ (m : ℤ)), Nat.cast_injective⟩, g m =
      ∑ m ∈ Icc 1 K, χ m * (μ m : ℂ) / (m : ℂ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ by simp [g]
  have hneg : ∑ m ∈ (Icc 1 K).map
      ⟨(fun m : ℕ ↦ -(m : ℤ)), neg_injective.comp Nat.cast_injective⟩, g m =
      ∑ m ∈ Icc 1 K, χ m * (μ m : ℂ) / (m : ℂ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simpa [g] using symm_neg_eq_of_odd χ hχ m
  rw [hg0, zero_add, hpos, hneg, two_mul]

/-- For an odd Dirichlet character `χ` of positive level, the symmetric partial sums of
`χ(m) μ(|m|) / m` over `[-K, K]` converge to `2 * (χ.LFunction 1)⁻¹`. -/
theorem tendsto_symmetric_Icc_moebius_mul_div_of_odd (hχ : χ.Odd) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ))
      atTop (𝓝 (2 * (χ.LFunction 1)⁻¹)) := by
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact Odd.not_even 1 hχ even_one
  simp_rw [sum_Icc_neg_moebius_div_eq_two_mul_of_odd χ hχ]
  exact (tendsto_sum_Icc_moebius_mul_div_inv_LFunction_one χ hχ1).const_mul 2

/-- For every Dirichlet character `χ` of positive level, the symmetric partial sums of
`χ(m) μ(|m|) / m` over `[-K, K]` converge to `if χ.Odd then 2 * (χ.LFunction 1)⁻¹ else 0`. -/
theorem tendsto_symmetric_Icc_moebius_mul_div [Decidable χ.Odd] :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ))
      atTop (𝓝 (if χ.Odd then 2 * (χ.LFunction 1)⁻¹ else 0)) := by
  rcases χ.even_or_odd with h | h
  · rw [ite_eq_right_iff.mpr fun ho ↦ absurd ho h.not_odd]
    simp_rw [sum_Icc_neg_moebius_div_eq_zero_of_even χ h]
    exact tendsto_const_nhds
  · rw [ite_eq_left_iff.mpr fun hno ↦ absurd h hno]
    exact tendsto_symmetric_Icc_moebius_mul_div_of_odd χ h

end SymmetricSums

end DirichletCharacter

namespace ZMod

section CongruenceSums

/-- Character orthogonality expresses any finite symmetric partial sum of `μ(|m|) / m` over a
unit congruence class `m ≡ a [ZMOD n]` in terms of odd Dirichlet characters modulo `n`. -/
theorem sum_Icc_neg_moebius_congruence_div_eq (n : ℕ) [NeZero n]
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ n → Prop)]
    (a : (ZMod n)ˣ) (K : ℕ) :
    ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (a : ZMod n)),
        (μ m.natAbs : ℂ) / (m : ℂ) =
      (n.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (a : ZMod n) * ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ) := by
  have hφ : (n.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have hodd : ∑ χ : DirichletCharacter ℂ n with χ.Odd,
      χ⁻¹ (a : ZMod n) * ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ) =
      ∑ χ : DirichletCharacter ℂ n,
        χ⁻¹ (a : ZMod n) * ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun χ _ hχ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hev : χ.Even := by
      rcases χ.even_or_odd with he | ho
      · exact he
      · exact absurd ho hχ
    rw [DirichletCharacter.sum_Icc_neg_moebius_div_eq_zero_of_even χ hev K, mul_zero]
  rw [hodd]
  have hswap : ∑ χ : DirichletCharacter ℂ n,
      χ⁻¹ (a : ZMod n) * ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ) =
      ∑ m ∈ Icc (-(K : ℤ)) K,
        (∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * χ (m : ZMod n)) *
          ((μ m.natAbs : ℂ) / (m : ℂ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    ring
  rw [hswap]
  have horth (m : ℤ) :
      ∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * χ (m : ZMod n) =
        if (a : ZMod n) = (m : ZMod n) then (n.totient : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) a.isUnit (m : ZMod n)
  simp_rw [horth, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [inv_mul_cancel_left₀ hφ]
  refine Finset.sum_congr (Finset.ext fun m ↦ by simp [eq_comm]) fun _ _ ↦ rfl

/-- Symmetric partial sums of `μ(|m|) / m` restricted to a unit congruence class `m ≡ a (mod n)`
converge to `(2 / φ(n)) ∑_{χ odd mod n} χ⁻¹(a) L(χ, 1)⁻¹`. -/
theorem tendsto_symmetric_Icc_moebius_congruence_div (n : ℕ) [NeZero n]
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ n → Prop)]
    (a : (ZMod n)ˣ) :
    Tendsto (fun K : ℕ ↦
        ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (a : ZMod n)),
          (μ m.natAbs : ℂ) / (m : ℂ)) atTop
      (𝓝 ((2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (a : ZMod n) * (χ.LFunction 1)⁻¹)) := by
  have hsum : Tendsto (fun K : ℕ ↦ (n.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ n with χ.Odd,
        χ⁻¹ (a : ZMod n) * ∑ m ∈ Icc (-(K : ℤ)) K, χ m * (μ m.natAbs : ℂ) / (m : ℂ)) atTop
      (𝓝 ((n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
        χ⁻¹ (a : ZMod n) * (2 * (χ.LFunction 1)⁻¹))) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun χ hχ ↦ ?_)
    have hodd : χ.Odd := (Finset.mem_filter.mp hχ).2
    exact (DirichletCharacter.tendsto_symmetric_Icc_moebius_mul_div_of_odd χ hodd).const_mul _
  have heq : (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
      χ⁻¹ (a : ZMod n) * (2 * (χ.LFunction 1)⁻¹) =
      (2 / (n.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
        χ⁻¹ (a : ZMod n) * (χ.LFunction 1)⁻¹ := by
    calc
      (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (a : ZMod n) * (2 * (χ.LFunction 1)⁻¹)
          = (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
              2 * (χ⁻¹ (a : ZMod n) * (χ.LFunction 1)⁻¹) := by
            congr 1
            refine Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = 2 / (n.totient : ℂ) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
            χ⁻¹ (a : ZMod n) * (χ.LFunction 1)⁻¹ := by
            rw [← Finset.mul_sum]
            ring
  rw [← heq]
  exact hsum.congr fun K ↦ (sum_Icc_neg_moebius_congruence_div_eq n a K).symm

/-- Real-valued version of `ZMod.tendsto_symmetric_Icc_moebius_congruence_div`. -/
theorem tendsto_symmetric_Icc_moebius_congruence_div_real (n : ℕ) [NeZero n]
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ n → Prop)]
    (a : (ZMod n)ˣ) :
    Tendsto (fun K : ℕ ↦
        ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (a : ZMod n)),
          (μ m.natAbs : ℝ) / (m : ℝ)) atTop
      (𝓝 (((2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (a : ZMod n) * (χ.LFunction 1)⁻¹).re)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (tendsto_symmetric_Icc_moebius_congruence_div n a)
  refine h.congr fun K ↦ ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  norm_cast

end CongruenceSums

/-! ### Cotangent–Möbius Unit Orthogonality at Weight `r = 1` -/

section CotangentOrthogonality

private lemma cot_pi_val_div_eq_zero_of_neg_eq_self {n : ℕ} [NeZero n] {a : ZMod n}
    (ha : -a = a) : (π : ℂ) * cot (π * (a.val / n)) = 0 := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · have hnegval : (-a).val = n - a.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
    have hveq : (-a).val = a.val := congrArg ZMod.val ha
    have h2 : 2 * a.val = n := by omega
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hangle : (π : ℂ) * (a.val / n) = π / 2 := by
      have h2c : (2 : ℂ) * a.val = n := by exact_mod_cast h2
      field_simp [hn]
      rw [← h2c]
      ring
    rw [hangle, Complex.cot_eq_cos_div_sin, Complex.cos_pi_div_two, zero_div, mul_zero]

/-- For an even Dirichlet character `χ` modulo `n`, the cotangent sum
`∑ j : ZMod n, χ j * (π * cot (π * j.val / n))` vanishes identically. -/
theorem sum_mul_cot_eq_zero_of_even {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (hχ : χ.Even) :
    ∑ a : ZMod n, χ a * (π * cot (π * (a.val / n))) = 0 := by
  refine Finset.sum_involution (fun a _ ↦ -a) ?_ ?_ ?_ ?_
  · intro a _
    by_cases ha0 : a = 0
    · subst ha0
      simp
    · have hnegval : ((-a).val : ℂ) = n - a.val := by
        rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), Nat.cast_sub a.val_lt.le]
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hangle : (π : ℂ) * ((-a).val / n) = π - π * (a.val / n) := by
        rw [hnegval]
        field_simp
      have hcot : cot (π * ((-a).val / n)) = -cot (π * (a.val / n)) := by
        rw [hangle, Complex.cot_eq_cos_div_sin, Complex.cos_pi_sub, Complex.sin_pi_sub,
          Complex.cot_eq_cos_div_sin, neg_div]
      rw [hχ.eval_neg, hcot]
      ring
  · intro a _ hne heq
    apply hne
    rw [cot_pi_val_div_eq_zero_of_neg_eq_self heq, mul_zero]
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact neg_neg a

/-- Finite Fourier/L-function expansion of `π * cot (π * u.val / n)` for `u : (ZMod n)ˣ`:
`π * cot (π * u.val / n) = (2 * n / φ(n)) * ∑_{χ odd mod n} χ⁻¹(u) * L(χ, 1)`. -/
theorem cot_pi_val_div_eq_sum_odd_LFunction (n : ℕ) [NeZero n]
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ n → Prop)]
    (u : (ZMod n)ˣ) :
    (π : ℂ) * cot (π * (((u : ZMod n).val : ℂ) / n)) =
      (2 * (n : ℂ) / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd, χ⁻¹ (u : ZMod n) * χ.LFunction 1 := by
  have hφ : (n.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have horth : ∑ a : ZMod n,
      (∑ χ : DirichletCharacter ℂ n, χ (u : ZMod n)⁻¹ * χ a) *
        ((π : ℂ) * cot (π * (a.val / n))) =
      (n.totient : ℂ) * ((π : ℂ) * cot (π * (((u : ZMod n).val : ℂ) / n))) := by
    have horth' (a : ZMod n) :
        ∑ χ : DirichletCharacter ℂ n, χ (u : ZMod n)⁻¹ * χ a =
          if (u : ZMod n) = a then (n.totient : ℂ) else 0 :=
      DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) u.isUnit a
    simp only [horth', ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hswap : ∑ a : ZMod n,
      (∑ χ : DirichletCharacter ℂ n, χ (u : ZMod n)⁻¹ * χ a) *
        ((π : ℂ) * cot (π * (a.val / n))) =
      ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (u : ZMod n) *
        ∑ a : ZMod n, χ a * ((π : ℂ) * cot (π * (a.val / n))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
    ring
  have heval : ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (u : ZMod n) *
      ∑ a : ZMod n, χ a * ((π : ℂ) * cot (π * (a.val / n))) =
      ∑ χ : DirichletCharacter ℂ n with χ.Odd,
        χ⁻¹ (u : ZMod n) * (2 * (n : ℂ) * χ.LFunction 1) := by
    have hsub : ∑ χ : DirichletCharacter ℂ n with χ.Odd, χ⁻¹ (u : ZMod n) *
        ∑ a : ZMod n, χ a * ((π : ℂ) * cot (π * (a.val / n))) =
        ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (u : ZMod n) *
          ∑ a : ZMod n, χ a * ((π : ℂ) * cot (π * (a.val / n))) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun χ _ hχ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
      rcases χ.even_or_odd with he | ho
      · rw [sum_mul_cot_eq_zero_of_even χ he, mul_zero]
      · exact absurd ho hχ
    rw [← hsub]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have ho : χ.Odd := (Finset.mem_filter.mp hχ).2
    have hcot := χ.two_mul_LFunction_one_eq_sum_mul_cot ho
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hcot' : ∑ a : ZMod n, χ a * ((π : ℂ) * cot (π * (a.val / n))) =
        2 * (n : ℂ) * χ.LFunction 1 := by
      calc
        ∑ a : ZMod n, χ a * ((π : ℂ) * cot (π * (a.val / n)))
            = (n : ℂ) * ∑ a : ZMod n, χ a / n * ((π : ℂ) * cot (π * (a.val / n))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              field_simp
        _ = (n : ℂ) * (2 * χ.LFunction 1) := by rw [← hcot]
        _ = 2 * (n : ℂ) * χ.LFunction 1 := by ring
    rw [hcot']
  rw [hswap, heval] at horth
  calc
    (π : ℂ) * cot (π * (((u : ZMod n).val : ℂ) / n))
        = (n.totient : ℂ)⁻¹ * ((n.totient : ℂ) *
            ((π : ℂ) * cot (π * (((u : ZMod n).val : ℂ) / n)))) := by
          rw [inv_mul_cancel_left₀ hφ]
    _ = (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (u : ZMod n) * (2 * (n : ℂ) * χ.LFunction 1) := by rw [horth]
    _ = (2 * (n : ℂ) / (n.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ n with χ.Odd, χ⁻¹ (u : ZMod n) * χ.LFunction 1 := by
        have h2 : ∑ χ : DirichletCharacter ℂ n with χ.Odd,
              χ⁻¹ (u : ZMod n) * (2 * (n : ℂ) * χ.LFunction 1) =
            (2 * (n : ℂ)) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
              χ⁻¹ (u : ZMod n) * χ.LFunction 1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ by ring
        rw [h2]
        ring

private lemma sum_units_eq_sum_filter_isUnit {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    [DecidablePred (IsUnit : ZMod n → Prop)] (f : ZMod n → M) :
    ∑ l : (ZMod n)ˣ, f (l : ZMod n) = ∑ a ∈ Finset.univ.filter IsUnit, f a := by
  refine Finset.sum_nbij (fun l ↦ (l : ZMod n)) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isUnit⟩
  · intro l₁ _ l₂ _ h
    exact Units.ext h
  · intro a ha
    have hua : IsUnit a := (Finset.mem_filter.mp ha).2
    exact ⟨hua.unit, Finset.mem_coe.mpr (Finset.mem_univ _), IsUnit.unit_spec hua⟩
  · intro _ _
    rfl

private lemma sum_units_char_mul_inv (n : ℕ) [NeZero n]
    (χ ψ : DirichletCharacter ℂ n) [Decidable (χ = ψ)] :
    ∑ l : (ZMod n)ˣ, χ (l : ZMod n) * ψ⁻¹ (l : ZMod n) =
      if χ = ψ then (n.totient : ℂ) else 0 := by
  classical
  have h1 : ∑ l : (ZMod n)ˣ, χ (l : ZMod n) * ψ⁻¹ (l : ZMod n) =
      ∑ a : ZMod n, (χ * ψ⁻¹) a := by
    have hs : ∑ l : (ZMod n)ˣ, χ (l : ZMod n) * ψ⁻¹ (l : ZMod n) =
        ∑ l : (ZMod n)ˣ, (χ * ψ⁻¹) (l : ZMod n) :=
      Finset.sum_congr rfl fun l _ ↦ rfl
    rw [hs, sum_units_eq_sum_filter_isUnit n (fun a ↦ (χ * ψ⁻¹) a)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact MulChar.map_nonunit _ ha
  rw [h1]
  by_cases h : χ = ψ
  · subst h
    have heq : ∑ a : ZMod n, (χ * χ⁻¹) a = ∑ _l : (ZMod n)ˣ, (1 : ℂ) := by
      rw [sum_units_eq_sum_filter_isUnit n (fun _ ↦ (1 : ℂ))]
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : IsUnit a
      · rw [ite_eq_left_iff.mpr (fun hna ↦ absurd ha hna), mul_inv_cancel, MulChar.one_apply ha]
      · rw [ite_eq_right_iff.mpr (fun hua ↦ absurd hua ha), MulChar.map_nonunit _ ha]
    rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ZMod.card_units_eq_totient, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
  · have hne : χ * ψ⁻¹ ≠ 1 := fun h1' ↦ h (eq_of_mul_inv_eq_one h1')
    rw [MulChar.sum_eq_zero_of_ne_one hne, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]

/-- **Weight-one cotangent–Möbius unit orthogonality**: for any positive integer `n` and units
`u, v : (ZMod n)ˣ`, the bilinear unit average pairing `cot(π (u l⁻¹)/n)` against symmetric partial
sums of `μ(|m|)/m` over `m ≡ l v⁻¹ (mod n)` converges to `2 (δ_{u, v} - δ_{u, -v})`. -/
theorem tendsto_sum_units_cot_mul_symmetric_Icc_moebius (n : ℕ) [NeZero n]
    (u v : (ZMod n)ˣ) :
    Tendsto (fun K : ℕ ↦ ((π : ℂ) / n) * ∑ l : (ZMod n)ˣ,
        cot (π * ((((u * l⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n)) *
        ∑ m ∈ (Icc (-(K : ℤ)) K).filter
            (fun m : ℤ ↦ (m : ZMod n) = ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n)),
          (μ m.natAbs : ℂ) / (m : ℂ)) atTop
      (𝓝 (2 * ((if u = v then (1 : ℂ) else 0) - if u = -v then 1 else 0))) := by
  classical
  have hterm (l : (ZMod n)ˣ) :
      Tendsto (fun K : ℕ ↦ ((π : ℂ) *
          cot (π * ((((u * l⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℂ) / n))) *
          ∑ m ∈ (Icc (-(K : ℤ)) K).filter
              (fun m : ℤ ↦ (m : ZMod n) = ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n)),
            (μ m.natAbs : ℂ) / (m : ℂ)) atTop
        (𝓝 (((2 * (n : ℂ) / (n.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ n with χ.Odd,
              χ⁻¹ ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) * χ.LFunction 1) *
            ((2 / (n.totient : ℂ)) *
              ∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
                ψ⁻¹ ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) * (ψ.LFunction 1)⁻¹))) := by
    rw [← cot_pi_val_div_eq_sum_odd_LFunction n (u * l⁻¹)]
    exact (tendsto_symmetric_Icc_moebius_congruence_div n (l * v⁻¹)).const_mul _
  have hlim := (tendsto_finsetSum Finset.univ fun l _ ↦ hterm l).const_mul (n : ℂ)⁻¹
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hφ : (n.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  have hswap : (n : ℂ)⁻¹ * ∑ l : (ZMod n)ˣ,
      ((2 * (n : ℂ) / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) * χ.LFunction 1) *
        ((2 / (n.totient : ℂ)) *
          ∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
            ψ⁻¹ ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) * (ψ.LFunction 1)⁻¹) =
      (4 / (n.totient : ℂ) ^ 2) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          ∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
            χ⁻¹ (u : ZMod n) * ψ (v : ZMod n) * (χ.LFunction 1 * (ψ.LFunction 1)⁻¹) *
              ∑ l : (ZMod n)ˣ, χ (l : ZMod n) * ψ⁻¹ (l : ZMod n) := by
    calc
      _ = (4 / (n.totient : ℂ) ^ 2) * ∑ l : (ZMod n)ˣ,
            (∑ χ : DirichletCharacter ℂ n with χ.Odd,
              χ⁻¹ ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) * χ.LFunction 1) *
            (∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
              ψ⁻¹ ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) * (ψ.LFunction 1)⁻¹) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            field_simp
            ring
      _ = (4 / (n.totient : ℂ) ^ 2) * ∑ l : (ZMod n)ˣ,
            ∑ χ : DirichletCharacter ℂ n with χ.Odd,
              ∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
                χ⁻¹ (u : ZMod n) * ψ (v : ZMod n) * (χ.LFunction 1 * (ψ.LFunction 1)⁻¹) *
                  (χ (l : ZMod n) * ψ⁻¹ (l : ZMod n)) := by
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ψ _ ↦ ?_
            rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
            have hχl : χ⁻¹ ((l⁻¹ : (ZMod n)ˣ) : ZMod n) = χ (l : ZMod n) := by
              rw [MulChar.inv_apply, Ring.inverse_unit, inv_inv]
            have hψv : ψ⁻¹ ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = ψ (v : ZMod n) := by
              rw [MulChar.inv_apply, Ring.inverse_unit, inv_inv]
            have hψl : ψ⁻¹ (l : ZMod n) = ψ (l : ZMod n)⁻¹ := by
              rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
            rw [hχl, hψv]
            ring
      _ = _ := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ψ _ ↦ ?_
            rw [← Finset.mul_sum]
  have hdiag : ∑ χ : DirichletCharacter ℂ n with χ.Odd,
      ∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
        χ⁻¹ (u : ZMod n) * ψ (v : ZMod n) * (χ.LFunction 1 * (ψ.LFunction 1)⁻¹) *
          ∑ l : (ZMod n)ˣ, χ (l : ZMod n) * ψ⁻¹ (l : ZMod n) =
      (n.totient : ℂ) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
        χ⁻¹ (u : ZMod n) * χ (v : ZMod n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have ho : χ.Odd := (Finset.mem_filter.mp hχ).2
    have hχ1 : χ ≠ 1 := fun h ↦ DirichletCharacter.Odd.not_even 1 (h ▸ ho)
      DirichletCharacter.even_one
    have hL0 : χ.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ1
    simp_rw [sum_units_char_mul_inv n χ]
    rw [Finset.sum_eq_single χ]
    · simp only [↓reduceIte]
      rw [mul_inv_cancel₀ hL0, mul_one]
      ring
    · intro ψ _ hψ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hψ]
      ring
    · intro hnot
      exact absurd hχ hnot
  have hparity : (2 : ℂ) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
      χ⁻¹ (u : ZMod n) * χ (v : ZMod n) =
      ∑ χ : DirichletCharacter ℂ n, χ (u : ZMod n)⁻¹ * χ (v : ZMod n) -
        ∑ χ : DirichletCharacter ℂ n, χ (u : ZMod n)⁻¹ * χ (-v : ZMod n) := by
    have hsplit (χ : DirichletCharacter ℂ n) :
        χ (u : ZMod n)⁻¹ * χ (v : ZMod n) - χ (u : ZMod n)⁻¹ * χ (-v : ZMod n) =
          if χ.Odd then 2 * (χ⁻¹ (u : ZMod n) * χ (v : ZMod n)) else 0 := by
      have huinv : χ (u : ZMod n)⁻¹ = χ⁻¹ (u : ZMod n) := by
        rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
      rcases χ.even_or_odd with he | ho
      · simp [he.not_odd, he.eval_neg]
      · rw [ite_eq_left_iff.mpr fun hno ↦ absurd ho hno, ho.eval_neg, huinv]
        ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hsplit]
    symm
    calc
      ∑ χ : DirichletCharacter ℂ n,
          (if χ.Odd then 2 * (χ⁻¹ (u : ZMod n) * χ (v : ZMod n)) else 0)
          = ∑ χ : DirichletCharacter ℂ n,
              2 * (if χ.Odd then χ⁻¹ (u : ZMod n) * χ (v : ZMod n) else 0) := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            split_ifs <;> ring
      _ = 2 * ∑ χ : DirichletCharacter ℂ n,
            if χ.Odd then χ⁻¹ (u : ZMod n) * χ (v : ZMod n) else 0 := (Finset.mul_sum ..).symm
      _ = 2 * ∑ χ : DirichletCharacter ℂ n with χ.Odd, χ⁻¹ (u : ZMod n) * χ (v : ZMod n) := by
            rw [Finset.sum_filter]
  have horth1 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) u.isUnit (v : ZMod n)
  have horth2 := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) u.isUnit (-v : ZMod n)
  have heq : (n : ℂ)⁻¹ * ∑ l : (ZMod n)ˣ,
      ((2 * (n : ℂ) / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) * χ.LFunction 1) *
        ((2 / (n.totient : ℂ)) *
          ∑ ψ : DirichletCharacter ℂ n with ψ.Odd,
            ψ⁻¹ ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) * (ψ.LFunction 1)⁻¹) =
      2 * ((if u = v then (1 : ℂ) else 0) - if u = -v then 1 else 0) := by
    calc
      _ = (4 / (n.totient : ℂ) ^ 2) *
            ((n.totient : ℂ) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
              χ⁻¹ (u : ZMod n) * χ (v : ZMod n)) := by
            rw [hswap, hdiag]
      _ = (2 / (n.totient : ℂ)) * (2 * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
            χ⁻¹ (u : ZMod n) * χ (v : ZMod n)) := by
            field_simp
            ring
      _ = (2 / (n.totient : ℂ)) *
            ((if (u : ZMod n) = (v : ZMod n) then (n.totient : ℂ) else 0) -
              if (u : ZMod n) = (-v : ZMod n) then (n.totient : ℂ) else 0) := by
            rw [hparity, horth1, horth2]
      _ = 2 * ((if u = v then (1 : ℂ) else 0) - if u = -v then 1 else 0) := by
            simp_rw [← Units.val_neg, Units.val_inj]
            split_ifs <;> field_simp <;> ring
  rw [← heq]
  refine hlim.congr fun K ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

end CotangentOrthogonality

end ZMod

/-! ### Higher-Weight (`r ≥ 2`) Absolute Convergence and Divisor Cancellation -/

section HigherWeight

namespace ArithmeticFunction

/-- For `r ≥ 2`, the series `∑ m : ℤ, μ(|m|) / m^r` converges absolutely in `ℂ`. -/
theorem summable_moebius_div_int_pow {r : ℕ} (hr : 2 ≤ r) :
    Summable (fun m : ℤ ↦ (μ m.natAbs : ℂ) / (m : ℂ) ^ r) := by
  have h1 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ r) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < r)
  have hZ : Summable (fun m : ℤ ↦ (1 : ℝ) / (m.natAbs : ℝ) ^ r) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨h1.congr fun m ↦ rfl, h1.congr fun m ↦ by simp⟩
  refine Summable.of_norm_bounded hZ fun m ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_intCast, Complex.norm_intCast,
    Nat.cast_natAbs, Int.cast_abs]
  have hμ : |(μ m.natAbs : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  gcongr

end ArithmeticFunction

namespace ZMod

/-- For `r ≥ 2`, any congruence-class restriction of `μ(|m|) / m^r` on `ℤ` is summable. -/
theorem summable_moebius_congruence_div_pow (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a : ZMod n) :
    Summable (fun m : ℤ ↦ if (m : ZMod n) = a then (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0) := by
  have hi := (ArithmeticFunction.summable_moebius_div_int_pow hr).indicator
    {m : ℤ | (m : ZMod n) = a}
  refine hi.congr fun m ↦ ?_
  simp [Set.indicator]

end ZMod

namespace Int

/-- The symmetric partial sums over `Icc (-K) K` of a summable sequence on `ℤ` converge to its
`tsum`. -/
theorem tendsto_symmetric_Icc_of_summable {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {f : ℤ → E} (hf : Summable f) :
    Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc (-(K : ℤ)) K, f m) atTop (𝓝 (∑' m : ℤ, f m)) :=
  SummationFilter.hasSum_symmetricIcc_iff.mp
    (hf.hasSum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop)

end Int

namespace ZMod

private lemma lseriesSummable_indicator (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a : ZMod n) :
    LSeriesSummable (fun m : ℕ ↦ if (m : ZMod n) = a then (1 : ℂ) else 0) r := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun k _ ↦ ?_)
    (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < r))
  split_ifs <;> simp

private lemma lseriesSummable_indicator_moebius (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a : ZMod n) :
    LSeriesSummable (fun m : ℕ ↦ if (m : ZMod n) = a then (μ m : ℂ) else 0) r := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun k _ ↦ ?_)
    (by simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < r))
  split_ifs
  · rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

private lemma summable_indicator_div_int_pow (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a : ZMod n) :
    Summable (fun m : ℤ ↦ if (m : ZMod n) = a then (1 : ℂ) / (m : ℂ) ^ r else 0) := by
  have h1 : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ r) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < r)
  have hZ : Summable (fun m : ℤ ↦ (1 : ℝ) / (m.natAbs : ℝ) ^ r) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨h1.congr fun m ↦ rfl, h1.congr fun m ↦ by simp⟩
  refine Summable.of_norm_bounded hZ fun m ↦ ?_
  split_ifs
  · rw [norm_div, norm_one, norm_pow, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  · rw [norm_zero]
    positivity

private lemma tsum_int_split_eq {f : ℤ → ℂ} (hf : Summable f) (hf0 : f 0 = 0) :
    ∑' m : ℤ, f m = (∑' m : ℕ, f m) + ∑' m : ℕ, f (-m) := by
  have ⟨h1, h2⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  rw [h1.tsum_of_nat_of_neg h2, hf0, sub_zero]

/-- Splits `∑' m : ℤ, [m ≡ a (mod n)] m⁻ʳ` into positive and negative `LSeries` at `s = r`. -/
theorem tsum_indicator_div_int_pow_eq (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a : ZMod n) :
    ∑' m : ℤ, (if (m : ZMod n) = a then (1 : ℂ) / (m : ℂ) ^ r else 0) =
      L (fun m : ℕ ↦ if (m : ZMod n) = a then (1 : ℂ) else 0) r +
        (-1 : ℂ) ^ r * L (fun m : ℕ ↦ if (m : ZMod n) = -a then (1 : ℂ) else 0) r := by
  have hf := summable_indicator_div_int_pow n hr a
  have hf0 : (if ((0 : ℤ) : ZMod n) = a then (1 : ℂ) / ((0 : ℤ) : ℂ) ^ r else 0) = 0 := by
    simp [zero_pow (by omega : r ≠ 0)]
  rw [tsum_int_split_eq hf hf0]
  congr 1
  · refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term, zero_pow (by omega : r ≠ 0)]
    · simp only [Int.cast_natCast, LSeries.term_of_ne_zero hm, Complex.cpow_natCast]
      split_ifs <;> simp [div_eq_mul_inv]
  · refine (tsum_congr fun m ↦ ?_).trans tsum_mul_left
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term, zero_pow (by omega : r ≠ 0)]
    · simp only [Int.cast_neg, Int.cast_natCast, LSeries.term_of_ne_zero hm, Complex.cpow_natCast]
      have hneg : (-(m : ZMod n) = a) ↔ ((m : ZMod n) = -a) := neg_eq_iff_eq_neg
      by_cases ha : (m : ZMod n) = -a
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hneg.mpr ha) hne,
          ite_eq_left_iff.mpr fun hne ↦ absurd ha hne]
        have hcast : (-(m : ℂ)) ^ r = (-1 : ℂ) ^ r * (m : ℂ) ^ r := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hinv : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by rw [← inv_pow, inv_neg, inv_one]
        rw [hcast, div_eq_mul_inv, mul_inv, one_mul, mul_div_assoc', div_eq_mul_inv, hinv]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hneg.mp h) ha,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_div, mul_zero]

/-- Splits `∑' m : ℤ, [m ≡ a (mod n)] μ(|m|) / m^r` into positive and negative `LSeries` at `r`. -/
theorem tsum_moebius_congruence_div_pow_eq (n : ℕ) {r : ℕ} (hr : 2 ≤ r) (a : ZMod n) :
    ∑' m : ℤ, (if (m : ZMod n) = a then (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0) =
      L (fun m : ℕ ↦ if (m : ZMod n) = a then (μ m : ℂ) else 0) r +
        (-1 : ℂ) ^ r * L (fun m : ℕ ↦ if (m : ZMod n) = -a then (μ m : ℂ) else 0) r := by
  have hf := summable_moebius_congruence_div_pow n hr a
  have hf0 : (if ((0 : ℤ) : ZMod n) = a then (μ (0 : ℤ).natAbs : ℂ) / ((0 : ℤ) : ℂ) ^ r else 0) =
      0 := by
    simp [zero_pow (by omega : r ≠ 0)]
  rw [tsum_int_split_eq hf hf0]
  congr 1
  · refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term, zero_pow (by omega : r ≠ 0)]
    · simp only [Int.cast_natCast, Int.natAbs_natCast, LSeries.term_of_ne_zero hm,
        Complex.cpow_natCast]
      split_ifs <;> simp
  · refine (tsum_congr fun m ↦ ?_).trans tsum_mul_left
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term, zero_pow (by omega : r ≠ 0)]
    · simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast,
        LSeries.term_of_ne_zero hm, Complex.cpow_natCast]
      have hneg : (-(m : ZMod n) = a) ↔ ((m : ZMod n) = -a) := neg_eq_iff_eq_neg
      by_cases ha : (m : ZMod n) = -a
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hneg.mpr ha) hne,
          ite_eq_left_iff.mpr fun hne ↦ absurd ha hne]
        have hcast : (-(m : ℂ)) ^ r = (-1 : ℂ) ^ r * (m : ℂ) ^ r := by
          rw [neg_eq_neg_one_mul, mul_pow]
        have hinv : ((-1 : ℂ) ^ r)⁻¹ = (-1 : ℂ) ^ r := by rw [← inv_pow, inv_neg, inv_one]
        rw [hcast, div_eq_mul_inv, mul_inv, mul_div_assoc', div_eq_mul_inv, hinv]
        ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hneg.mp h) ha,
          ite_eq_right_iff.mpr fun h ↦ absurd h ha, zero_div, mul_zero]

private lemma sum_units_convolve_indicator_moebius (n : ℕ) [NeZero n] (x y : (ZMod n)ˣ) :
    (fun m : ℕ ↦ ∑ l : (ZMod n)ˣ,
        ((fun k : ℕ ↦ if (k : ZMod n) = ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n) then (1 : ℂ) else 0) ⍟
          (fun j : ℕ ↦ if (j : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n) then
            (μ j : ℂ) else 0)) m) =
      (if x = y then (1 : ℂ) else 0) • LSeries.delta := by
  ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LSeries.delta]
  simp only [Pi.smul_apply, smul_eq_mul, LSeries.delta]
  simp only [LSeries.convolution_def]
  rw [Finset.sum_comm]
  have hinner (p : ℕ × ℕ) (hp : p ∈ m.divisorsAntidiagonal) :
      (∑ l : (ZMod n)ˣ, (if (p.1 : ZMod n) = ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n) then (1 : ℂ) else 0) *
        (if (p.2 : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ p.2 : ℂ) else 0)) =
      if (m : ZMod n) = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ p.2 : ℂ) else 0 := by
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hp).1
    by_cases hmxy : (m : ZMod n) = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n)
    · have hpunit : IsUnit ((p.1 : ZMod n) * (p.2 : ZMod n)) := by
        rw [← Nat.cast_mul, hmul, hmxy]
        exact Units.isUnit _
      have hp2 : IsUnit (p.2 : ZMod n) := isUnit_of_mul_isUnit_right hpunit
      let l₀ : (ZMod n)ˣ := hp2.unit * y
      rw [ite_eq_left_iff.mpr (fun hna ↦ absurd hmxy hna), Finset.sum_eq_single l₀]
      · have h2 : (p.2 : ZMod n) = ((l₀ * y⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          simp [l₀, mul_assoc]
        have h1 : (p.1 : ZMod n) = ((x * l₀⁻¹ : (ZMod n)ˣ) : ZMod n) := by
          have hl : (p.1 : ZMod n) * (p.2 : ZMod n) = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n) := by
            rw [← Nat.cast_mul, hmul, hmxy]
          have hu : (hp2.unit : ZMod n) = (p.2 : ZMod n) := IsUnit.unit_spec hp2
          calc
            (p.1 : ZMod n)
                = (p.1 : ZMod n) * ((hp2.unit : ZMod n) * (hp2.unit⁻¹ : (ZMod n)ˣ)) := by
                  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
            _ = ((p.1 : ZMod n) * (p.2 : ZMod n)) * (hp2.unit⁻¹ : (ZMod n)ˣ) := by
                  rw [hu, mul_assoc]
            _ = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n) * (hp2.unit⁻¹ : (ZMod n)ˣ) := by rw [hl]
            _ = ((x * l₀⁻¹ : (ZMod n)ˣ) : ZMod n) := by
                  rw [← Units.val_mul]
                  congr 1
                  simp [l₀, mul_assoc, mul_inv_rev]
        rw [ite_eq_left_iff.mpr (fun hna ↦ absurd h1 hna),
          ite_eq_left_iff.mpr (fun hna ↦ absurd h2 hna), one_mul]
      · intro l _ hl
        by_cases h2 : (p.2 : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n)
        · exfalso
          apply hl
          ext
          calc
            (l : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n) * (y : ZMod n) := by
              rw [← Units.val_mul, inv_mul_cancel_right]
            _ = (p.2 : ZMod n) * (y : ZMod n) := by rw [h2]
            _ = (l₀ : ZMod n) := by simp [l₀]
        · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h2), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha hmxy)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases h1 : (p.1 : ZMod n) = ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n)
      · by_cases h2 : (p.2 : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n)
        · exfalso
          apply hmxy
          calc
            (m : ZMod n) = (p.1 : ZMod n) * (p.2 : ZMod n) := by rw [← Nat.cast_mul, hmul]
            _ = ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n) * ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n) := by
              rw [h1, h2]
            _ = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n) := by
              rw [← Units.val_mul]
              congr 1
              simp [mul_assoc]
        · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h1), zero_mul]
  rw [Finset.sum_congr rfl hinner]
  have hconv : ∑ _p ∈ m.divisorsAntidiagonal,
      (if (m : ZMod n) = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ _p.2 : ℂ) else 0) =
      if (m : ZMod n) = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n) then
        ∑ p ∈ m.divisorsAntidiagonal, (μ p.2 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [hconv]
  have hzeta : ∑ p ∈ m.divisorsAntidiagonal, (μ p.2 : ℂ) = if m = 1 then 1 else 0 := by
    have hdiv : ∑ p ∈ m.divisorsAntidiagonal, (μ p.2 : ℂ) = ∑ d ∈ m.divisors, (μ d : ℂ) := by
      rw [← Nat.map_div_left_divisors, Finset.sum_map]
      rfl
    have hzm : ((ArithmeticFunction.zeta * (μ : ArithmeticFunction ℂ) : ArithmeticFunction ℂ) m) =
        ∑ d ∈ m.divisors, (μ d : ℂ) := by
      rw [ArithmeticFunction.coe_zeta_mul_apply]
      rfl
    rw [ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply] at hzm
    exact hdiv.trans hzm.symm
  rw [hzeta]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, mul_one, Nat.cast_one]
    have hiff : ((1 : ZMod n) = ((x * y⁻¹ : (ZMod n)ˣ) : ZMod n)) ↔ x = y := by
      rw [← Units.val_one, Units.val_inj, eq_mul_inv_iff_mul_eq, one_mul, eq_comm]
    simp only [hiff]
  · simp [hm1]

private lemma sum_units_lseries_pair (n : ℕ) [NeZero n] {r : ℕ} (hr : 2 ≤ r) (x y : (ZMod n)ˣ) :
    ∑ l : (ZMod n)ˣ,
      L (fun k : ℕ ↦ if (k : ZMod n) = ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n) then (1 : ℂ) else 0) r *
      L (fun j : ℕ ↦ if (j : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ j : ℂ) else 0) r =
      if x = y then 1 else 0 := by
  let F : (ZMod n)ˣ → ℕ → ℂ := fun l k ↦
    if (k : ZMod n) = ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n) then 1 else 0
  let G : (ZMod n)ˣ → ℕ → ℂ := fun l j ↦
    if (j : ZMod n) = ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ j : ℂ) else 0
  have hF (l : (ZMod n)ˣ) : LSeriesSummable (F l) r :=
    lseriesSummable_indicator n hr ((x * l⁻¹ : (ZMod n)ˣ) : ZMod n)
  have hG (l : (ZMod n)ˣ) : LSeriesSummable (G l) r :=
    lseriesSummable_indicator_moebius n hr ((l * y⁻¹ : (ZMod n)ˣ) : ZMod n)
  have hmul (l : (ZMod n)ˣ) : L (F l) r * L (G l) r = L (F l ⍟ G l) r :=
    (LSeries_convolution' (hF l) (hG l)).symm
  have hfn : (∑ l : (ZMod n)ˣ, (F l ⍟ G l)) = fun m ↦ ∑ l : (ZMod n)ˣ, (F l ⍟ G l) m := by
    ext m
    simp
  have hsum : ∑ l : (ZMod n)ˣ, L (F l ⍟ G l) r =
      L (fun m ↦ ∑ l : (ZMod n)ˣ, (F l ⍟ G l) m) r := by
    rw [← hfn]
    exact (LSeries_sum (f := fun l ↦ F l ⍟ G l) fun l _ ↦ (hF l).convolution (hG l)).symm
  have hpair : ∑ l : (ZMod n)ˣ, L (F l) r * L (G l) r = ∑ l : (ZMod n)ˣ, L (F l ⍟ G l) r :=
    Finset.sum_congr rfl fun l _ ↦ hmul l
  change ∑ l : (ZMod n)ˣ, L (F l) r * L (G l) r = _
  rw [hpair, hsum, show (fun m ↦ ∑ l : (ZMod n)ˣ, (F l ⍟ G l) m) =
      (if x = y then (1 : ℂ) else 0) • LSeries.delta from
    sum_units_convolve_indicator_moebius n x y, LSeries_smul, LSeries_delta]
  simp

/-- **Higher-weight bilinear congruence-class orthogonality (`r ≥ 2`)**: for any positive integer
`n` and units `u, v : (ZMod n)ˣ`,
`∑ l, (∑' k ≡ u l⁻¹, k⁻ʳ) * (∑' j ≡ l v⁻¹, μ(|j|) j⁻ʳ) = 2 (δ_{u, v} + (-1)^r δ_{u, -v})`. -/
theorem sum_units_tsum_congruence_div_pow_mul_moebius (n : ℕ) [NeZero n] {r : ℕ} (hr : 2 ≤ r)
    (u v : (ZMod n)ˣ) :
    ∑ l : (ZMod n)ˣ,
      (∑' k : ℤ, if (k : ZMod n) = ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) then
        (1 : ℂ) / (k : ℂ) ^ r else 0) *
      (∑' j : ℤ, if (j : ZMod n) = ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) then
        (μ j.natAbs : ℂ) / (j : ℂ) ^ r else 0) =
      2 * ((if u = v then (1 : ℂ) else 0) + (-1 : ℂ) ^ r * (if u = -v then 1 else 0)) := by
  classical
  let Apos : (ZMod n)ˣ → ℂ := fun l ↦
    L (fun k : ℕ ↦ if (k : ZMod n) = ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) then (1 : ℂ) else 0) r
  let Aneg : (ZMod n)ˣ → ℂ := fun l ↦
    L (fun k : ℕ ↦ if (k : ZMod n) = ((-u * l⁻¹ : (ZMod n)ˣ) : ZMod n) then (1 : ℂ) else 0) r
  let Bpos : (ZMod n)ˣ → ℂ := fun l ↦
    L (fun j : ℕ ↦ if (j : ZMod n) = ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ j : ℂ) else 0) r
  let Bneg : (ZMod n)ˣ → ℂ := fun l ↦
    L (fun j : ℕ ↦ if (j : ZMod n) = ((l * (-v)⁻¹ : (ZMod n)ˣ) : ZMod n) then (μ j : ℂ) else 0) r
  have hrewrite (l : (ZMod n)ˣ) :
      (∑' k : ℤ, if (k : ZMod n) = ((u * l⁻¹ : (ZMod n)ˣ) : ZMod n) then
        (1 : ℂ) / (k : ℂ) ^ r else 0) *
      (∑' j : ℤ, if (j : ZMod n) = ((l * v⁻¹ : (ZMod n)ˣ) : ZMod n) then
        (μ j.natAbs : ℂ) / (j : ℂ) ^ r else 0) =
      (Apos l + (-1 : ℂ) ^ r * Aneg l) * (Bpos l + (-1 : ℂ) ^ r * Bneg l) := by
    rw [tsum_indicator_div_int_pow_eq n hr _, tsum_moebius_congruence_div_pow_eq n hr _]
    simp only [Apos, Aneg, Bpos, Bneg, Units.val_mul, neg_mul, Units.val_neg, inv_neg, mul_neg]
  simp_rw [hrewrite, add_mul, mul_add, Finset.sum_add_distrib]
  have h1 := sum_units_lseries_pair n hr u v
  have h2 : ∑ l : (ZMod n)ˣ, Apos l * ((-1 : ℂ) ^ r * Bneg l) =
      (-1 : ℂ) ^ r * if u = -v then 1 else 0 := by
    simp_rw [← mul_assoc, mul_comm (Apos _), mul_assoc, ← Finset.mul_sum]
    rw [sum_units_lseries_pair n hr u (-v)]
  have h3 : ∑ l : (ZMod n)ˣ, (-1 : ℂ) ^ r * Aneg l * Bpos l =
      (-1 : ℂ) ^ r * if -u = v then 1 else 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_units_lseries_pair n hr (-u) v]
  have h4 : ∑ l : (ZMod n)ˣ, (-1 : ℂ) ^ r * Aneg l * ((-1 : ℂ) ^ r * Bneg l) =
      if -u = -v then 1 else 0 := by
    have hsq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hexpand (l : (ZMod n)ˣ) :
        (-1 : ℂ) ^ r * Aneg l * ((-1 : ℂ) ^ r * Bneg l) = Aneg l * Bneg l := by
      calc
        (-1 : ℂ) ^ r * Aneg l * ((-1 : ℂ) ^ r * Bneg l)
            = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) * (Aneg l * Bneg l) := by ring
        _ = Aneg l * Bneg l := by rw [hsq, one_mul]
    simp_rw [hexpand]
    exact sum_units_lseries_pair n hr (-u) (-v)
  rw [show ∑ l : (ZMod n)ˣ, Apos l * Bpos l = if u = v then 1 else 0 from h1, h2, h3, h4]
  have heq1 : (-u = -v) ↔ (u = v) := neg_inj
  have heq2 : (-u = v) ↔ (u = -v) := neg_eq_iff_eq_neg
  simp only [heq1, heq2]
  ring

/-- For `r ≥ 2`, the congruence-class sum `∑' m : ℤ, [m ≡ a (mod n)] μ(|m|) / m^r` equals the
character-parity-filtered sum `(2 / φ(n)) * ∑_{χ(-1) = (-1)^r} χ⁻¹(a) * (χ.LFunction r)⁻¹`. -/
theorem tsum_moebius_congruence_div_pow_eq_sum_LFunction_inv (n : ℕ) [NeZero n] {r : ℕ}
    [DecidablePred fun χ : DirichletCharacter ℂ n ↦ χ (-1) = (-1 : ℂ) ^ r]
    (hr : 2 ≤ r) (a : (ZMod n)ˣ) :
    ∑' m : ℤ, (if (m : ZMod n) = (a : ZMod n) then (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0) =
      (2 / (n.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ n with χ (-1) = (-1 : ℂ) ^ r,
          χ⁻¹ (a : ZMod n) * (χ.LFunction r)⁻¹ := by
  have hr_re : (1 : ℝ) < ((r : ℕ) : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < r)
  have hL (b : (ZMod n)ˣ) :
      L (fun m : ℕ ↦ if (m : ZMod n) = (b : ZMod n) then (μ m : ℂ) else 0) r =
        (n.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (b : ZMod n) * (χ.LFunction r)⁻¹ := by
    have hφ : (n.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'
    let H : DirichletCharacter ℂ n → ℕ → ℂ := fun χ m ↦ χ (b : ZMod n)⁻¹ * (χ m * (μ m : ℂ))
    have hH (χ : DirichletCharacter ℂ n) : LSeriesSummable (H χ) r := by
      refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun k _ ↦ ?_) hr_re
      rw [norm_mul]
      calc
        ‖χ (b : ZMod n)⁻¹‖ * ‖χ k * (μ k : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (χ.norm_le_one _) (DirichletCharacter.norm_mul_moebius_le_one χ k)
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hterm (χ : DirichletCharacter ℂ n) :
        χ⁻¹ (b : ZMod n) * (χ.LFunction r)⁻¹ = L (H χ) r := by
      have hmu := (DirichletCharacter.LSeriesHasSum_mul_moebius_inv_LFunction χ hr_re).LSeries_eq
      rw [← hmu, ← LSeries_smul]
      refine congrArg (fun g ↦ L g r) ?_
      ext m
      have hinv : χ⁻¹ (b : ZMod n) = χ (b : ZMod n)⁻¹ := by
        rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
      simp [H, hinv, Pi.mul_apply]
    have hfn : (∑ χ : DirichletCharacter ℂ n, H χ) =
        fun m ↦ ∑ χ : DirichletCharacter ℂ n, H χ m := by
      ext m
      simp
    have hsmul : (n.totient : ℂ)⁻¹ • (∑ χ : DirichletCharacter ℂ n, H χ) =
        fun m ↦ (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n, H χ m := by
      ext m
      simp [hfn]
    have hLsum : ∑ χ : DirichletCharacter ℂ n, L (H χ) r =
        L (∑ χ : DirichletCharacter ℂ n, H χ) r :=
      (LSeries_sum (f := H) fun χ _ ↦ hH χ).symm
    have hcoeff : (fun m : ℕ ↦ if (m : ZMod n) = (b : ZMod n) then (μ m : ℂ) else 0) =
        fun m : ℕ ↦ (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n, H χ m := by
      ext m
      have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) b.isUnit (m : ZMod n)
      simp_rw [eq_comm (a := (b : ZMod n))] at horth
      have hswap : ∑ χ : DirichletCharacter ℂ n, H χ m =
          (∑ χ : DirichletCharacter ℂ n, χ (b : ZMod n)⁻¹ * χ m) * (μ m : ℂ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        simp only [H]
        ring
      rw [hswap, horth]
      split_ifs with h
      · rw [← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
      · rw [zero_mul, mul_zero]
    calc
      L (fun m : ℕ ↦ if (m : ZMod n) = (b : ZMod n) then (μ m : ℂ) else 0) r
          = L (fun m : ℕ ↦ (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n, H χ m) r := by
            rw [hcoeff]
      _ = (n.totient : ℂ)⁻¹ * L (∑ χ : DirichletCharacter ℂ n, H χ) r := by
            rw [← hsmul, LSeries_smul]
      _ = (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n, L (H χ) r := by
            rw [← hLsum]
      _ = (n.totient : ℂ)⁻¹ *
            ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (b : ZMod n) * (χ.LFunction r)⁻¹ := by
            congr 1
            refine Finset.sum_congr rfl fun χ _ ↦ (hterm χ).symm
  rw [tsum_moebius_congruence_div_pow_eq n hr (a : ZMod n), hL a, ← Units.val_neg, hL (-a)]
  have hcombine :
      (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n, χ⁻¹ (a : ZMod n) * (χ.LFunction r)⁻¹ +
        (-1 : ℂ) ^ r * ((n.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ n, χ⁻¹ ((-a : (ZMod n)ˣ) : ZMod n) * (χ.LFunction r)⁻¹) =
      (n.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ n,
        (1 + (-1 : ℂ) ^ r * χ (-1)) * (χ⁻¹ (a : ZMod n) * (χ.LFunction r)⁻¹) := by
    rw [mul_left_comm ((-1 : ℂ) ^ r), ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hneg : χ⁻¹ ((-a : (ZMod n)ˣ) : ZMod n) = χ (-1) * χ⁻¹ (a : ZMod n) := by
      have h1 : χ⁻¹ (-1 : ZMod n) = χ (-1) := by
        rw [MulChar.inv_apply_eq_inv']
        rcases χ.even_or_odd with he | ho
        · have hc : χ (-1) = 1 := by simpa using he.eval_neg (x := 1)
          rw [hc, inv_one]
        · have hc : χ (-1) = -1 := by simpa using ho.eval_neg (x := 1)
          rw [hc, inv_neg, inv_one]
      rw [Units.val_neg, ← neg_one_mul, map_mul, h1]
    rw [hneg]
    ring
  rw [hcombine]
  have hparity (χ : DirichletCharacter ℂ n) :
      (1 + (-1 : ℂ) ^ r * χ (-1)) * (χ⁻¹ (a : ZMod n) * (χ.LFunction r)⁻¹) =
        if χ (-1) = (-1 : ℂ) ^ r then
          2 * (χ⁻¹ (a : ZMod n) * (χ.LFunction r)⁻¹) else 0 := by
    rcases χ.even_or_odd with he | ho
    · have hc1 : χ (-1) = 1 := by simpa using he.eval_neg (x := 1)
      rcases Nat.even_or_odd r with hr0 | hr1
      · have hpow : (-1 : ℂ) ^ r = 1 := hr0.neg_one_pow
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hc1.trans hpow.symm) hne, hc1, hpow]
        ring
      · have hpow : (-1 : ℂ) ^ r = -1 := hr1.neg_one_pow
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hc1, hpow] at h; norm_num at h), hc1, hpow]
        ring
    · have hc1 : χ (-1) = -1 := by simpa using ho.eval_neg (x := 1)
      rcases Nat.even_or_odd r with hr0 | hr1
      · have hpow : (-1 : ℂ) ^ r = 1 := hr0.neg_one_pow
        rw [ite_eq_right_iff.mpr (fun h ↦ by rw [hc1, hpow] at h; norm_num at h), hc1, hpow]
        ring
      · have hpow : (-1 : ℂ) ^ r = -1 := hr1.neg_one_pow
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hc1.trans hpow.symm) hne, hc1, hpow]
        ring
  simp_rw [hparity]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  ring

end ZMod

end HigherWeight

/-! ### Parity-Folded Positive Coprime Sums -/

namespace ZMod

section ParityFolded

/-- **Finite parity-folded coprime sum identity**: if `n ≥ 1`, `r ≥ 1`, and `g : ZMod n → ℂ`
satisfies `g(-u) = (-1)^r g(u)` on units `u : (ZMod n)ˣ`, then for every cutoff `K : ℕ`,
`∑ m ∈ Icc 1 K, [IsUnit (m : ZMod n)] μ(m) g(m) / m^r` equals `(1 / 2)` times the symmetric unit
average over `(ZMod n)ˣ`. -/
theorem sum_Icc_coprime_mul_eq_half_sum_units_symmetric (n r K : ℕ) [NeZero n] (hr : 1 ≤ r)
    (g : ZMod n → ℂ) (hg : ∀ u : (ZMod n)ˣ, g (-(u : ZMod n)) = (-1 : ℂ) ^ r * g (u : ZMod n)) :
    ∑ m ∈ Icc 1 K, (if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0) =
      (1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
        ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (l : ZMod n)),
          (μ m.natAbs : ℂ) / (m : ℂ) ^ r := by
  classical
  have hunit (m : ℤ) :
      (∑ l : (ZMod n)ˣ, if (m : ZMod n) = (l : ZMod n) then
          g (l : ZMod n) * ((μ m.natAbs : ℂ) / (m : ℂ) ^ r) else 0) =
        if IsUnit (m : ZMod n) then g (m : ZMod n) * ((μ m.natAbs : ℂ) / (m : ℂ) ^ r) else 0 := by
    by_cases h : IsUnit (m : ZMod n)
    · rw [ite_eq_left_iff.mpr (fun hna ↦ absurd h hna), Finset.sum_eq_single h.unit]
      · simp [IsUnit.unit_spec]
      · intro l _ hl
        rw [ite_eq_right_iff]
        intro heq
        exfalso
        apply hl
        ext
        exact heq.symm.trans (IsUnit.unit_spec h)
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun hu ↦ absurd hu h)]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (heq ▸ l.isUnit) h
  have hrhs : ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
      ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (l : ZMod n)),
        (μ m.natAbs : ℂ) / (m : ℂ) ^ r =
      ∑ m ∈ Icc (-(K : ℤ)) K,
        if IsUnit (m : ZMod n) then g (m : ZMod n) * ((μ m.natAbs : ℂ) / (m : ℂ) ^ r) else 0 := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ hunit m
  rw [hrhs, int_Icc_neg_eq_union K, Finset.sum_union (int_Icc_neg_disjoint K),
    Finset.sum_insert (zero_notMem_neg_Icc_map K)]
  have hzero : (if IsUnit ((0 : ℤ) : ZMod n) then
      g ((0 : ℤ) : ZMod n) * ((μ (0 : ℤ).natAbs : ℂ) / ((0 : ℤ) : ℂ) ^ r) else 0) = 0 := by
    simp [zero_pow (by omega : r ≠ 0)]
  have hpos : ∑ m ∈ (Icc 1 K).map ⟨(fun m : ℕ ↦ (m : ℤ)), Nat.cast_injective⟩,
      (if IsUnit (m : ZMod n) then g (m : ZMod n) * ((μ m.natAbs : ℂ) / (m : ℂ) ^ r) else 0) =
      ∑ m ∈ Icc 1 K,
        (if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Int.cast_natCast, Int.natAbs_natCast]
    split_ifs <;> ring
  have hneg : ∑ m ∈ (Icc 1 K).map ⟨(fun m : ℕ ↦ -(m : ℤ)), neg_injective.comp Nat.cast_injective⟩,
      (if IsUnit (m : ZMod n) then g (m : ZMod n) * ((μ m.natAbs : ℂ) / (m : ℂ) ^ r) else 0) =
      ∑ m ∈ Icc 1 K,
        (if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Int.cast_neg, Int.cast_natCast, Int.natAbs_neg,
      Int.natAbs_natCast, IsUnit.neg_iff]
    split_ifs with h
    · have hgneg := hg h.unit
      rw [IsUnit.unit_spec] at hgneg
      have hcast : (-((m : ℕ) : ℂ)) ^ r = (-1 : ℂ) ^ r * (m : ℂ) ^ r := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hsq : (-1 : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hgneg, hcast]
      field_simp
    · rfl
  rw [hzero, zero_add, hpos, hneg, ← two_mul, ← mul_assoc]
  norm_num

/-- **Weight-one odd parity coprime sum limit**: if `g(-u) = -g(u)` on `(ZMod n)ˣ`, then the
ordered partial sums `∑ m ∈ Icc 1 K, [IsUnit (m : ZMod n)] μ(m) g(m) / m` converge to
`(1 / φ(n)) ∑_{χ odd mod n} ∑_{l ∈ (ZMod n)ˣ} g(l) χ⁻¹(l) L(χ, 1)⁻¹`. -/
theorem tendsto_sum_Icc_coprime_mul_div_of_odd_parity (n : ℕ) [NeZero n]
    [DecidablePred (DirichletCharacter.Odd : DirichletCharacter ℂ n → Prop)]
    (g : ZMod n → ℂ) (hg : ∀ u : (ZMod n)ˣ, g (-(u : ZMod n)) = -g (u : ZMod n)) :
    Tendsto (fun K : ℕ ↦
        ∑ m ∈ Icc 1 K, (if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) else 0))
      atTop (𝓝 ((1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
        ((2 / (n.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (l : ZMod n) * (χ.LFunction 1)⁻¹))) := by
  have hg1 : ∀ u : (ZMod n)ˣ, g (-(u : ZMod n)) = (-1 : ℂ) ^ 1 * g (u : ZMod n) := by
    intro u; simp [hg u]
  have hlim : Tendsto (fun K : ℕ ↦ (1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
      ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (l : ZMod n)),
        (μ m.natAbs : ℂ) / (m : ℂ)) atTop
      (𝓝 ((1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
        ((2 / (n.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ n with χ.Odd,
          χ⁻¹ (l : ZMod n) * (χ.LFunction 1)⁻¹))) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun l _ ↦ ?_)
    exact (tendsto_symmetric_Icc_moebius_congruence_div n l).const_mul _
  refine hlim.congr fun K ↦ ?_
  simpa using (sum_Icc_coprime_mul_eq_half_sum_units_symmetric n 1 K le_rfl g hg1).symm

/-- For `r ≥ 2`, `m ↦ [IsUnit (m : ZMod n)] μ(m) g(m) / m^r` is summable over `ℕ`. -/
theorem summable_nat_coprime_mul_div_pow (n : ℕ) [NeZero n] {r : ℕ} (hr : 2 ≤ r)
    (g : ZMod n → ℂ) :
    Summable (fun m : ℕ ↦
      if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0) := by
  let M : ℝ := ∑ l : (ZMod n)ˣ, ‖g (l : ZMod n)‖
  have hbase : Summable (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ r) := by
    simpa [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < r)
  have h1 : Summable (fun m : ℕ ↦ M * ((1 : ℝ) / (m : ℝ) ^ r)) := hbase.mul_left M
  refine Summable.of_norm_bounded h1 fun m ↦ ?_
  split_ifs with hu
  · have hM : ‖g (m : ZMod n)‖ ≤ M := by
      simpa [IsUnit.unit_spec hu] using
        Finset.single_le_sum (f := fun l : (ZMod n)ˣ ↦ ‖g (l : ZMod n)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ hu.unit)
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_intCast]
    have hμ : (|μ m| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hmul : (|μ m| : ℝ) * ‖g (m : ZMod n)‖ ≤ M := by
      calc
        (|μ m| : ℝ) * ‖g (m : ZMod n)‖ ≤ 1 * M :=
          mul_le_mul hμ hM (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hmul (pow_nonneg m.cast_nonneg r)
  · rw [norm_zero]
    positivity

/-- **Higher-weight (`r ≥ 2`) parity-folded coprime series identity**: if `g(-u) = (-1)^r g(u)` on
units `(ZMod n)ˣ`, then `∑' m : ℕ, [IsUnit (m : ZMod n)] μ(m) g(m) / m^r` equals `(1 / 2)` times
the symmetric unit sum of `g(l) ∑' m : ℤ, [m ≡ l (mod n)] μ(|m|) / m^r`. -/
theorem tsum_nat_coprime_mul_div_pow_eq_half_sum_units (n : ℕ) [NeZero n] {r : ℕ} (hr : 2 ≤ r)
    (g : ZMod n → ℂ) (hg : ∀ u : (ZMod n)ˣ, g (-(u : ZMod n)) = (-1 : ℂ) ^ r * g (u : ZMod n)) :
    ∑' m : ℕ, (if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0) =
      (1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
        ∑' m : ℤ, (if (m : ZMod n) = (l : ZMod n) then
          (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0) := by
  have hs := summable_nat_coprime_mul_div_pow n hr g
  have h1 : Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc 1 K,
      if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0)
      atTop (𝓝 (∑' m : ℕ,
        if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0)) := by
    have hnat := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine hnat.congr fun K ↦ ?_
    have h0 : (if IsUnit ((0 : ℕ) : ZMod n) then
        (μ 0 : ℂ) * g ((0 : ℕ) : ZMod n) / ((0 : ℕ) : ℂ) ^ r else 0) = 0 := by
      simp [zero_pow (by omega : r ≠ 0)]
    rw [Function.comp_apply, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot K.succ_pos, h0,
      zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
  have h2 : Tendsto (fun K : ℕ ↦ (1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
      ∑ m ∈ (Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ (m : ZMod n) = (l : ZMod n)),
        (μ m.natAbs : ℂ) / (m : ℂ) ^ r) atTop
      (𝓝 ((1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
        ∑' m : ℤ, if (m : ZMod n) = (l : ZMod n) then (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun l _ ↦ ?_)
    refine Tendsto.const_mul _ ?_
    have hsym := Int.tendsto_symmetric_Icc_of_summable (summable_moebius_congruence_div_pow n hr l)
    refine hsym.congr fun K ↦ ?_
    rw [← Finset.sum_filter]
  have h2' : Tendsto (fun K : ℕ ↦ ∑ m ∈ Icc 1 K,
      if IsUnit (m : ZMod n) then (μ m : ℂ) * g (m : ZMod n) / (m : ℂ) ^ r else 0) atTop
      (𝓝 ((1 / 2 : ℂ) * ∑ l : (ZMod n)ˣ, g (l : ZMod n) *
        ∑' m : ℤ, if (m : ZMod n) = (l : ZMod n) then (μ m.natAbs : ℂ) / (m : ℂ) ^ r else 0)) :=
    h2.congr fun K ↦ (sum_Icc_coprime_mul_eq_half_sum_units_symmetric n r K (by omega) g hg).symm
  exact tendsto_nhds_unique h1 h2'

end ParityFolded

end ZMod
