module

public import PaperLib.Analysis.Fourier.VilenkinSystem.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Metrizable.Basic

/-!
# Generalized Rademacher Functions, Vilenkin Characters, and Dirichlet Kernels

This module develops the harmonic analysis of characters, Fourier partial sums, and Dirichlet
kernels on compact zero-dimensional Vilenkin groups
$G_m = \prod_{k=0}^\infty \mathbb{Z}/m_k\mathbb{Z}$ associated with $m = (m_k)_{k \in \mathbb{N}}$.
Using $(M_k)$ and $(n_k)$ from `PaperLib.Analysis.Fourier.VilenkinSystem.Basic`, we construct the
generalized Rademacher functions $r_k$, Vilenkin characters $\psi_n$, Fourier coefficients
$\widehat{f}(k)$, partial sums $S_n f$, and Dirichlet kernels $D_n$, establishing character
homomorphism laws, coset constancy, $D_{M_n} = M_n \mathbf{1}_{I_n(0)}$, Paley's decomposition,
shell and logarithmic $L^1$ bounds, $L^2(G_m, \mu_m)$ `HilbertBasis` completeness, Parseval's
identity, Pontryagin dual exhaustion, and the Riemann--Lebesgue lemma.

## Main declarations

* `PaperLib.VilenkinSystem.vilenkinRademacher`, `PaperLib.VilenkinSystem.vilenkinChar`:
  generalized Rademacher functions and Vilenkin characters, homomorphism laws
  (`PaperLib.VilenkinSystem.vilenkinChar_add`, `PaperLib.VilenkinSystem.vilenkinChar_sub`),
  `tprod` form (`PaperLib.VilenkinSystem.vilenkinChar_eq_tprod`), coset constancy
  (`PaperLib.VilenkinSystem.vilenkinChar_eq_of_mem_vilenkinInterval`), and Walsh--Paley $\pm 1$
  dichotomy (`PaperLib.VilenkinSystem.vilenkinChar_walshSeq_eq_one_or_neg_one`).
* `PaperLib.VilenkinSystem.vilenkinFourierCoeff`, `PaperLib.VilenkinSystem.vilenkinPartialSum`,
  `PaperLib.VilenkinSystem.vilenkinDirichletKernel`: convolution identity
  (`PaperLib.VilenkinSystem.vilenkinPartialSum_eq_integral_dirichletKernel`), modulus formulas
  (`PaperLib.VilenkinSystem.vilenkinDirichletKernel_vilenkinModulus`,
  `PaperLib.VilenkinSystem.vilenkinPartialSum_vilenkinModulus`), Paley's decomposition
  (`PaperLib.VilenkinSystem.vilenkinDirichletKernel_paley`), shell bounds
  (`PaperLib.VilenkinSystem.norm_vilenkinDirichletKernel_le_sum_shell`), and $L^1$
  Lebesgue-constant bounds (`PaperLib.VilenkinSystem.integral_norm_vilenkinDirichletKernel_le`).
* `PaperLib.VilenkinSystem.vilenkinCharLp`, `PaperLib.VilenkinSystem.vilenkinHilbertBasis`:
  $L^2$ orthonormality (`PaperLib.VilenkinSystem.integral_vilenkinChar_mul_star`), uniform
  convergence of $S_{M_N} g$
  (`PaperLib.VilenkinSystem.tendstoUniformly_vilenkinPartialSum_vilenkinModulus`), Hilbert basis
  completeness, Parseval's identity
  (`PaperLib.VilenkinSystem.tsum_norm_vilenkinFourierCoeff_sq_eq`), Pontryagin dual exhaustion
  (`PaperLib.VilenkinSystem.existsUnique_eq_vilenkinChar_of_character`), and Riemann--Lebesgue
  (`PaperLib.VilenkinSystem.tendsto_vilenkinFourierCoeff_zero`).

## References

* George Tephnadze, *A note on the Vilenkin-Fourier coefficients*, arXiv:1410.7075 (2014)
  (source licensed under CC-PDDC).
-/

open scoped ENNReal Topology InnerProductSpace BoundedContinuousFunction

namespace PaperLib.VilenkinSystem

open MeasureTheory

public section

private lemma mul_star_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

private lemma star_mul_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, mul_star_eq_one_of_norm_eq_one hz]

/-- Decidable membership in any Vilenkin cylinder interval `vilenkinInterval m n z`. -/
instance instDecidableMemVilenkinInterval (m : ℕ → ℕ) (n : ℕ) (z x : VilenkinGroup m) :
    Decidable (x ∈ vilenkinInterval m n z) :=
  decidable_of_iff (∀ k < n, x k = z k) mem_vilenkinInterval.symm

/-- Decidable membership in any Vilenkin zero interval `vilenkinZeroInterval m n`. -/
instance instDecidableMemVilenkinZeroInterval (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    Decidable (x ∈ vilenkinZeroInterval m n) :=
  decidable_of_iff (∀ k < n, x k = 0) mem_vilenkinZeroInterval.symm

/-! ### Generalized Rademacher Functions and Vilenkin Characters -/

/-- The $k$-th generalized Rademacher function $r_k(x) = \exp(2\pi i x_k / m_k)$ on $G_m$. -/
noncomputable def vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * ↑(x k).val / ↑(m k))

theorem vilenkinRademacher_def (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k x = Complex.exp (2 * ↑Real.pi * Complex.I * ↑(x k).val / ↑(m k)) := by
  rfl

@[simp] theorem vilenkinRademacher_zero (m : ℕ → ℕ) (k : ℕ) : vilenkinRademacher m k 0 = 1 := by
  simp [vilenkinRademacher_def]

@[simp] theorem norm_vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinRademacher m k x‖ = 1 := by
  rw [vilenkinRademacher_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((x k).val : ℂ) / (m k : ℂ) =
      ((2 * Real.pi * (x k).val / m k : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Every generalized Rademacher value is nonzero. -/
theorem vilenkinRademacher_ne_zero (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k x ≠ 0 := Complex.exp_ne_zero _

/-- Every generalized Rademacher function `vilenkinRademacher m k` is continuous on $G_m$. -/
@[fun_prop] theorem continuous_vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) :
    Continuous (vilenkinRademacher m k) := by
  change Continuous ((fun z : ZMod (m k) ↦
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑z.val / ↑(m k))) ∘ fun x : VilenkinGroup m ↦ x k)
  exact continuous_of_discreteTopology.comp (continuous_apply k)

/-- Every generalized Rademacher function `vilenkinRademacher m k` is Borel measurable. -/
@[fun_prop] theorem measurable_vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) :
    Measurable (vilenkinRademacher m k) := by
  change Measurable ((fun z : ZMod (m k) ↦
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑z.val / ↑(m k))) ∘ fun x : VilenkinGroup m ↦ x k)
  exact Measurable.of_discrete.comp (measurable_pi_apply k)

section RademacherGroupProps
variable {m : ℕ → ℕ}

private lemma exp_zmod_val_eq_exp_intCast [IsVilenkinSeq m] (k : ℕ) (a : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑((a : ZMod (m k)).val) / ↑(m k)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (a : ℂ) / ↑(m k)) := by
  have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (IsVilenkinSeq.ne_zero k)
  have hval : (((a : ZMod (m k)).val : ℤ) : ℂ) = ((a % (m k : ℤ) : ℤ) : ℂ) := by
    rw [ZMod.val_intCast]
  have hdiv : (a : ℂ) = (m k : ℂ) * ((a / (m k : ℤ) : ℤ) : ℂ) + ((a % (m k : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.mul_ediv_add_emod a (m k)).symm
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m k : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((a : ZMod (m k)).val : ℤ) : ℂ) / (m k : ℂ) +
        ((a / (m k : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hval, hdiv]; field_simp [hm0]; ring
  rw [Int.cast_natCast] at hexp
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Each generalized Rademacher function is an additive-to-multiplicative character on $G_m$. -/
theorem vilenkinRademacher_add [IsVilenkinSeq m] (k : ℕ) (x y : VilenkinGroup m) :
    vilenkinRademacher m k (x + y) = vilenkinRademacher m k x * vilenkinRademacher m k y := by
  have hxy : x k + y k = ((((x k).val : ℤ) + ((y k).val : ℤ) : ℤ) : ZMod (m k)) := by
    push_cast; simp
  rw [vilenkinRademacher_def, vilenkinRademacher_def, vilenkinRademacher_def, Pi.add_apply, hxy,
    exp_zmod_val_eq_exp_intCast, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
    ← Complex.exp_add]
  congr 1; ring

/-- Negation on `VilenkinGroup m` conjugates `vilenkinRademacher m k`. -/
theorem vilenkinRademacher_neg [IsVilenkinSeq m] (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k (-x) = star (vilenkinRademacher m k x) :=
  mul_right_cancel₀ (vilenkinRademacher_ne_zero m k x) <| by
    rw [← vilenkinRademacher_add, neg_add_cancel, vilenkinRademacher_zero,
      star_mul_eq_one_of_norm_eq_one (norm_vilenkinRademacher m k x)]

/-- Subtraction formula $r_k(x - y) = r_k(x) \overline{r_k(y)}$ for Rademacher functions. -/
theorem vilenkinRademacher_sub [IsVilenkinSeq m] (k : ℕ) (x y : VilenkinGroup m) :
    vilenkinRademacher m k (x - y) =
      vilenkinRademacher m k x * star (vilenkinRademacher m k y) := by
  rw [sub_eq_add_neg, vilenkinRademacher_add, vilenkinRademacher_neg]

/-- Every value of `vilenkinRademacher m k` is an `m k`-th root of unity. -/
theorem vilenkinRademacher_pow_modulus (m : ℕ → ℕ) [IsVilenkinSeq m] (k : ℕ)
    (x : VilenkinGroup m) : vilenkinRademacher m k x ^ m k = 1 := by
  have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (IsVilenkinSeq.ne_zero k)
  rw [vilenkinRademacher_def, ← Complex.exp_natCast_mul]
  have hmul : (m k : ℂ) * (2 * ↑Real.pi * Complex.I * ↑(x k).val / ↑(m k)) =
      ↑(x k).val * (2 * ↑Real.pi * Complex.I) := by field_simp [hm0]
  rw [hmul, Complex.exp_nat_mul_two_pi_mul_I]

/-- Natural scalar multiples map to powers under `vilenkinRademacher m k`. -/
theorem vilenkinRademacher_nsmul [IsVilenkinSeq m] (k d : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k (d • x) = vilenkinRademacher m k x ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [succ_nsmul, vilenkinRademacher_add, ih, pow_succ]

/-- The $k$-th generalized Rademacher function equals `1` at $x$ if and only if $x_k = 0$. -/
theorem vilenkinRademacher_eq_one_iff [IsVilenkinSeq m] (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k x = 1 ↔ x k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [vilenkinRademacher_def, h]⟩
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.1 h
  have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (IsVilenkinSeq.ne_zero k)
  have hvalC : ((x k).val : ℂ) = (q : ℂ) * (m k : ℂ) := by
    have hq' : (2 * ↑Real.pi * Complex.I * ↑(x k).val / ↑(m k)) * (m k : ℂ) =
        (↑q * (2 * ↑Real.pi * Complex.I)) * (m k : ℂ) := congrArg (· * (m k : ℂ)) hq
    field_simp [hm0] at hq'; linear_combination hq'
  have hvalZ : ((x k).val : ℤ) = q * (m k : ℤ) := by exact_mod_cast hvalC
  have hmod : ((x k).val : ℤ) % (m k : ℤ) = 0 := by rw [hvalZ, Int.mul_emod_left]
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ZMod.val_lt (x k))] at hmod
  exact (ZMod.val_eq_zero (x k)).1 (by exact_mod_cast hmod)

/-- Geometric root-of-unity sum for powers of `vilenkinRademacher m k x` over `range (m k)`. -/
theorem sum_vilenkinRademacher_pow [IsVilenkinSeq m] (k : ℕ) (x : VilenkinGroup m) :
    ∑ q ∈ Finset.range (m k), vilenkinRademacher m k x ^ q =
      if x k = 0 then (m k : ℂ) else 0 := by
  split_ifs with hxk
  · simp [(vilenkinRademacher_eq_one_iff k x).2 hxk]
  · rw [geom_sum_eq (mt (vilenkinRademacher_eq_one_iff k x).1 hxk),
      vilenkinRademacher_pow_modulus m k x, sub_self, zero_div]

end RademacherGroupProps

/-- The $n$-th Vilenkin character $\psi_n(x) = \prod_{k < n} r_k(x)^{n_k}$ on `VilenkinGroup m`. -/
noncomputable def vilenkinChar (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  ∏ k ∈ Finset.range n, vilenkinRademacher m k x ^ vilenkinDigit m n k

theorem vilenkinChar_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n x = ∏ k ∈ Finset.range n, vilenkinRademacher m k x ^ vilenkinDigit m n k := by
  rfl

@[simp] theorem vilenkinChar_zero (m : ℕ → ℕ) (x : VilenkinGroup m) : vilenkinChar m 0 x = 1 := by
  simp [vilenkinChar_def]

@[simp] theorem vilenkinChar_apply_zero (m : ℕ → ℕ) (n : ℕ) : vilenkinChar m n 0 = 1 := by
  simp [vilenkinChar_def]

@[simp] theorem norm_vilenkinChar (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinChar m n x‖ = 1 := by rw [vilenkinChar_def, norm_prod]; simp

/-- Every Vilenkin character value is nonzero. -/
theorem vilenkinChar_ne_zero (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n x ≠ 0 := by intro h; have hn := norm_vilenkinChar m n x; simp [h] at hn

/-- Every Vilenkin character `vilenkinChar m n` is continuous on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinChar (m : ℕ → ℕ) (n : ℕ) : Continuous (vilenkinChar m n) :=
  by unfold vilenkinChar; fun_prop

/-- Every Vilenkin character `vilenkinChar m n` is Borel measurable on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinChar (m : ℕ → ℕ) (n : ℕ) : Measurable (vilenkinChar m n) :=
  by unfold vilenkinChar; fun_prop

section VilenkinCharProps
variable {m : ℕ → ℕ}

/-- Whenever $n < M_N$, `vilenkinChar m n x` is given by the product over `Finset.range N`. -/
theorem vilenkinChar_eq_prod_range_of_lt [IsVilenkinSeq m] {n N : ℕ}
    (h : n < vilenkinModulus m N) (x : VilenkinGroup m) :
    vilenkinChar m n x = ∏ k ∈ Finset.range N, vilenkinRademacher m k x ^ vilenkinDigit m n k := by
  rw [vilenkinChar_def]
  rcases le_total n N with hle | hle
  · refine Finset.prod_subset (Finset.range_mono hle) fun k _ hk ↦ ?_
    rw [vilenkinDigit_eq_zero_of_lt ((lt_vilenkinModulus_self n).trans_le
      (vilenkinModulus_mono (Nat.not_lt.1 (mt Finset.mem_range.2 hk)))), pow_zero]
  · exact (Finset.prod_subset (Finset.range_mono hle) fun k _ hk ↦ by
      rw [vilenkinDigit_eq_zero_of_lt (h.trans_le
        (vilenkinModulus_mono (Nat.not_lt.1 (mt Finset.mem_range.2 hk)))), pow_zero]).symm

/-- Infinite-product representation $\psi_n(x) = \prod_{k=0}^\infty r_k(x)^{n_k}$. -/
theorem vilenkinChar_eq_tprod [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n x = ∏' k : ℕ, vilenkinRademacher m k x ^ vilenkinDigit m n k :=
  (tprod_eq_prod (s := Finset.range n) fun k hk ↦ by
    rw [vilenkinDigit_eq_zero_of_lt ((lt_vilenkinModulus_self n).trans_le
      (vilenkinModulus_mono (Nat.not_lt.1 (mt Finset.mem_range.2 hk)))), pow_zero]).symm

/-- At a place-value modulus $M_k$, $\psi_{M_k}$ coincides with $r_k$. -/
theorem vilenkinChar_vilenkinModulus [IsVilenkinSeq m] (k : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m (vilenkinModulus m k) x = vilenkinRademacher m k x := by
  rw [vilenkinChar_eq_prod_range_of_lt (strictMono_vilenkinModulus (Nat.lt_succ_self k)) x]
  have hcongr : ∀ j ∈ Finset.range (k + 1),
      vilenkinRademacher m j x ^ vilenkinDigit m (vilenkinModulus m k) j =
        if j = k then vilenkinRademacher m k x else 1 := fun j _ ↦ by
    rw [vilenkinDigit_vilenkinModulus]; split_ifs with hjk <;> simp [hjk]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_ite_eq']; simp

private lemma vilenkinDigit_mul_vilenkinModulus_add [IsVilenkinSeq m] {N q r : ℕ}
    (hq : q < m N) (hr : r < vilenkinModulus m N) (j : ℕ) :
    vilenkinDigit m (q * vilenkinModulus m N + r) j =
      if j < N then vilenkinDigit m r j else if j = N then q else 0 := by
  let d : ℕ → ℕ := fun k ↦ if k < N then vilenkinDigit m r k else if k = N then q else 0
  have hsum : ∑ k ∈ Finset.range (N + 1), d k * vilenkinModulus m k =
      q * vilenkinModulus m N + r := by
    rw [Finset.sum_range_succ, (Finset.sum_congr rfl fun k hk ↦ by
      simp [d, Finset.mem_range.1 hk]).trans (sum_vilenkinDigit_mul_eq_of_lt hr)]
    simp [d, add_comm]
  rw [← hsum]
  refine eq_vilenkinDigit_of_sum_eq (d := d) (N := N + 1) (fun i hi ↦ ?_) (fun i hi ↦ ?_) j
  · dsimp [d]; split_ifs with hiN hi_eq
    · exact vilenkinDigit_lt r i
    · exact hi_eq ▸ hq
    · omega
  · dsimp [d]; split_ifs <;> omega

/-- Place-value factorization $\psi_{q M_N + r}(x) = \psi_r(x) r_N(x)^q$ for $q < m_N$, $r < M_N$.
-/
theorem vilenkinChar_mul_rademacher_pow [IsVilenkinSeq m] {N q r : ℕ}
    (hq : q < m N) (hr : r < vilenkinModulus m N) (x : VilenkinGroup m) :
    vilenkinChar m (q * vilenkinModulus m N + r) x =
      vilenkinChar m r x * vilenkinRademacher m N x ^ q := by
  have hlt : q * vilenkinModulus m N + r < vilenkinModulus m (N + 1) := by
    rw [vilenkinModulus_succ]
    have hq_le := Nat.mul_le_mul_right (vilenkinModulus m N) (Nat.le_sub_one_of_lt hq)
    have hsub : (m N - 1) * vilenkinModulus m N + vilenkinModulus m N =
        m N * vilenkinModulus m N := by
      rw [Nat.sub_mul, one_mul,
        Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (IsVilenkinSeq.pos N))]
    omega
  rw [vilenkinChar_eq_prod_range_of_lt hlt x, Finset.prod_range_succ,
    vilenkinChar_eq_prod_range_of_lt hr x]
  refine congrArg₂ _ (Finset.prod_congr rfl fun k hk ↦ ?_) ?_
  · rw [vilenkinDigit_mul_vilenkinModulus_add hq hr k]; simp [Finset.mem_range.1 hk]
  · rw [vilenkinDigit_mul_vilenkinModulus_add hq hr N]; simp

/-- Each Vilenkin character $\psi_n$ is an additive-to-multiplicative homomorphism on $G_m$. -/
theorem vilenkinChar_add [IsVilenkinSeq m] (n : ℕ) (x y : VilenkinGroup m) :
    vilenkinChar m n (x + y) = vilenkinChar m n x * vilenkinChar m n y := by
  rw [vilenkinChar_def, vilenkinChar_def, vilenkinChar_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [vilenkinRademacher_add, mul_pow]

/-- Group negation maps $\psi_n(-x)$ to the complex conjugate $\overline{\psi_n(x)}$. -/
theorem vilenkinChar_neg [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n (-x) = star (vilenkinChar m n x) :=
  mul_right_cancel₀ (vilenkinChar_ne_zero m n x) <| by
    rw [← vilenkinChar_add, neg_add_cancel, vilenkinChar_apply_zero,
      star_mul_eq_one_of_norm_eq_one (norm_vilenkinChar m n x)]

/-- Character subtraction identity $\psi_n(x - y) = \psi_n(x) \overline{\psi_n(y)}$. -/
theorem vilenkinChar_sub [IsVilenkinSeq m] (n : ℕ) (x y : VilenkinGroup m) :
    vilenkinChar m n (x - y) = vilenkinChar m n x * star (vilenkinChar m n y) := by
  rw [sub_eq_add_neg, vilenkinChar_add, vilenkinChar_neg]

/-- Every Vilenkin character belongs to $L^p(G_m, \mu_m)$ for all $p \in [0, \infty]$. -/
theorem memLp_vilenkinChar [IsVilenkinSeq m] (n : ℕ) (p : ℝ≥0∞) :
    MemLp (vilenkinChar m n) p (vilenkinMeasure m) :=
  MemLp.of_bound (measurable_vilenkinChar m n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ (norm_vilenkinChar m n x).le)

/-- Every Vilenkin character is Haar integrable on `VilenkinGroup m`. -/
theorem integrable_vilenkinChar [IsVilenkinSeq m] (n : ℕ) :
    Integrable (vilenkinChar m n) (vilenkinMeasure m) :=
  memLp_one_iff_integrable.1 (memLp_vilenkinChar n 1)

/-- Coset constancy: whenever $n < M_N$, $\psi_n$ is constant on every $I_N(z)$. -/
theorem vilenkinChar_eq_of_mem_vilenkinInterval [IsVilenkinSeq m] {n N : ℕ}
    {x z : VilenkinGroup m} (hn : n < vilenkinModulus m N) (hx : x ∈ vilenkinInterval m N z) :
    vilenkinChar m n x = vilenkinChar m n z := by
  rw [vilenkinChar_eq_prod_range_of_lt hn x, vilenkinChar_eq_prod_range_of_lt hn z]
  exact Finset.prod_congr rfl fun k hk ↦ by
    simp [vilenkinRademacher_def, mem_vilenkinInterval.1 hx k (Finset.mem_range.1 hk)]

/-- Subgroup triviality: whenever $n < M_N$ and $x \in I_N(0)$, $\psi_n(x) = 1$. -/
theorem vilenkinChar_eq_one_of_mem_vilenkinZeroInterval [IsVilenkinSeq m] {n N : ℕ}
    {x : VilenkinGroup m} (hn : n < vilenkinModulus m N) (hx : x ∈ vilenkinZeroInterval m N) :
    vilenkinChar m n x = 1 :=
  (vilenkinChar_eq_of_mem_vilenkinInterval hn (vilenkinZeroInterval_def m N ▸ hx)).trans
    (vilenkinChar_apply_zero m n)

private lemma sum_mod_digit_lt_vilenkinModulus [IsVilenkinSeq m] (N : ℕ) (d : ℕ → ℕ)
    (hd : ∀ k < N, d k < m k) :
    ∑ k ∈ Finset.range N, d k * vilenkinModulus m k < vilenkinModulus m N := by
  have hle := (Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right (vilenkinModulus m k)
    (Nat.le_sub_one_of_lt (hd k (Finset.mem_range.1 hk)))).trans_eq
    (sum_pred_mul_vilenkinModulus N)
  have hpos := vilenkinModulus_pos (m := m) N; omega

/-- Pointwise products of Vilenkin characters remain Vilenkin characters. -/
theorem exists_vilenkinChar_eq_mul [IsVilenkinSeq m] (n ℓ : ℕ) :
    ∃ p : ℕ, ∀ x : VilenkinGroup m,
      vilenkinChar m n x * vilenkinChar m ℓ x = vilenkinChar m p x := by
  let N := max n ℓ
  let d : ℕ → ℕ := fun k ↦ if k < N then (vilenkinDigit m n k + vilenkinDigit m ℓ k) % m k else 0
  have hd_lt : ∀ j < N, d j < m j := fun j hj ↦ by
    simp only [d, hj, ↓reduceIte]; exact Nat.mod_lt _ (IsVilenkinSeq.pos j)
  let p := ∑ k ∈ Finset.range N, d k * vilenkinModulus m k
  have hp_digit := eq_vilenkinDigit_of_sum_eq hd_lt (fun j hj ↦ by simp [d, Nat.not_lt.2 hj])
  refine ⟨p, fun x ↦ ?_⟩
  rw [vilenkinChar_eq_prod_range_of_lt ((lt_vilenkinModulus_self n).trans_le
      (vilenkinModulus_mono (le_max_left n ℓ))) x,
    vilenkinChar_eq_prod_range_of_lt ((lt_vilenkinModulus_self ℓ).trans_le
      (vilenkinModulus_mono (le_max_right n ℓ))) x,
    vilenkinChar_eq_prod_range_of_lt (sum_mod_digit_lt_vilenkinModulus N d hd_lt) x,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [hp_digit k]; simp only [d, Finset.mem_range.1 hk, ↓reduceIte, ← pow_add]
  conv_lhs => rw [← Nat.div_add_mod (vilenkinDigit m n k + vilenkinDigit m ℓ k) (m k)]
  rw [pow_add, pow_mul, vilenkinRademacher_pow_modulus m k x, one_pow, one_mul]

/-- Complex conjugates of Vilenkin characters remain Vilenkin characters. -/
theorem exists_vilenkinChar_eq_star [IsVilenkinSeq m] (n : ℕ) :
    ∃ q : ℕ, ∀ x : VilenkinGroup m, star (vilenkinChar m n x) = vilenkinChar m q x := by
  let d : ℕ → ℕ := fun k ↦ if k < n then (m k - vilenkinDigit m n k) % m k else 0
  have hd_lt : ∀ j < n, d j < m j := fun j hj ↦ by
    simp only [d, hj, ↓reduceIte]; exact Nat.mod_lt _ (IsVilenkinSeq.pos j)
  let q := ∑ k ∈ Finset.range n, d k * vilenkinModulus m k
  have hq_digit := eq_vilenkinDigit_of_sum_eq hd_lt (fun j hj ↦ by simp [d, Nat.not_lt.2 hj])
  refine ⟨q, fun x ↦ mul_left_cancel₀ (vilenkinChar_ne_zero m n x) ?_⟩
  rw [mul_star_eq_one_of_norm_eq_one (norm_vilenkinChar m n x), vilenkinChar_def,
    vilenkinChar_eq_prod_range_of_lt (sum_mod_digit_lt_vilenkinModulus n d hd_lt) x,
    ← Finset.prod_mul_distrib]
  refine (Finset.prod_eq_one fun k hk ↦ ?_).symm
  rw [hq_digit k]; simp only [d, Finset.mem_range.1 hk, ↓reduceIte, ← pow_add]
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (vilenkinDigit_lt (m := m) n k).le, Nat.mod_self])
  rw [hc, pow_mul, vilenkinRademacher_pow_modulus m k x, one_pow]

/-- On `VilenkinGroup walshSeq`, every Walsh--Paley character takes values in `{1, -1}`. -/
theorem vilenkinChar_walshSeq_eq_one_or_neg_one (n : ℕ) (x : VilenkinGroup walshSeq) :
    vilenkinChar walshSeq n x = 1 ∨ vilenkinChar walshSeq n x = -1 := by
  refine sq_eq_one_iff.1 ?_
  rw [vilenkinChar_def, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hrad : vilenkinRademacher walshSeq k x ^ 2 = 1 := by
    simpa [walshSeq_apply] using vilenkinRademacher_pow_modulus walshSeq k x
  rw [← pow_mul, mul_comm, pow_mul, hrad, one_pow]

end VilenkinCharProps

/-! ### Fourier Coefficients, Partial Sums, and Dirichlet Kernels -/

/-- The $k$-th Vilenkin--Fourier coefficient $\widehat{f}(k) = \int f(x) \overline{\psi_k(x)}$. -/
noncomputable def vilenkinFourierCoeff (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) (k : ℕ) : ℂ :=
  ∫ x, f x * star (vilenkinChar m k x) ∂vilenkinMeasure m

theorem vilenkinFourierCoeff_def (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) (k : ℕ) :
    vilenkinFourierCoeff m f k = ∫ x, f x * star (vilenkinChar m k x) ∂vilenkinMeasure m := by rfl

/-- The $n$-th Fourier partial sum $S_n f(x) = \sum_{k=0}^{n-1} \widehat{f}(k)\psi_k(x)$. -/
noncomputable def vilenkinPartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinFourierCoeff m f k * vilenkinChar m k x

theorem vilenkinPartialSum_def (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m n f x =
      ∑ k ∈ Finset.range n, vilenkinFourierCoeff m f k * vilenkinChar m k x := by rfl

/-- The $n$-th Vilenkin--Dirichlet kernel $D_n(x) = \sum_{k=0}^{n-1} \psi_k(x)$. -/
noncomputable def vilenkinDirichletKernel (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinChar m k x

theorem vilenkinDirichletKernel_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m n x = ∑ k ∈ Finset.range n, vilenkinChar m k x := by rfl

section FourierBasicAPI
variable {m : ℕ → ℕ}

private lemma integrable_mul_star_vilenkinChar {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (k : ℕ) :
    Integrable (fun x ↦ f x * star (vilenkinChar m k x)) (vilenkinMeasure m) :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul
    (continuous_star.measurable.comp (measurable_vilenkinChar m k)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by simp)

@[simp] theorem vilenkinFourierCoeff_zero (m : ℕ → ℕ) (k : ℕ) :
    vilenkinFourierCoeff m 0 k = 0 := by simp [vilenkinFourierCoeff_def]

/-- Additivity of Vilenkin--Fourier coefficients for integrable functions. -/
theorem vilenkinFourierCoeff_add {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (k : ℕ) :
    vilenkinFourierCoeff m (f + g) k = vilenkinFourierCoeff m f k + vilenkinFourierCoeff m g k := by
  simp only [vilenkinFourierCoeff_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_star_vilenkinChar hf k) (integrable_mul_star_vilenkinChar hg k)

/-- Scalar linearity of Vilenkin--Fourier coefficients. -/
theorem vilenkinFourierCoeff_smul (m : ℕ → ℕ) (c : ℂ) (f : VilenkinGroup m → ℂ) (k : ℕ) :
    vilenkinFourierCoeff m (c • f) k = c * vilenkinFourierCoeff m f k := by
  simp only [vilenkinFourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

/-- Negation linearity of Vilenkin--Fourier coefficients. -/
theorem vilenkinFourierCoeff_neg (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) (k : ℕ) :
    vilenkinFourierCoeff m (-f) k = -vilenkinFourierCoeff m f k := by
  simp only [vilenkinFourierCoeff_def, Pi.neg_apply, neg_mul]; exact integral_neg _

/-- Subtraction linearity of Vilenkin--Fourier coefficients for integrable functions. -/
theorem vilenkinFourierCoeff_sub {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (k : ℕ) :
    vilenkinFourierCoeff m (f - g) k = vilenkinFourierCoeff m f k - vilenkinFourierCoeff m g k := by
  simp only [vilenkinFourierCoeff_def, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_mul_star_vilenkinChar hf k) (integrable_mul_star_vilenkinChar hg k)

/-- Uniform $L^1$ bound $|\widehat{f}(k)| \le \int_{G_m} \|f\|\,d\mu_m$ on Fourier coefficients. -/
theorem norm_vilenkinFourierCoeff_le_integral_norm (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (k : ℕ) : ‖vilenkinFourierCoeff m f k‖ ≤ ∫ x, ‖f x‖ ∂vilenkinMeasure m :=
  (norm_integral_le_integral_norm _).trans_eq (by simp)

@[simp] theorem vilenkinPartialSum_zero (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m 0 f x = 0 := by simp [vilenkinPartialSum_def]

@[simp] theorem vilenkinPartialSum_zero_fun (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinPartialSum m n 0 x = 0 := by simp [vilenkinPartialSum_def]

/-- Step recurrence $S_{n+1} f(x) = S_n f(x) + \widehat{f}(n) \psi_n(x)$. -/
theorem vilenkinPartialSum_succ (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m (n + 1) f x =
      vilenkinPartialSum m n f x + vilenkinFourierCoeff m f n * vilenkinChar m n x :=
  Finset.sum_range_succ _ n

/-- Additivity of Vilenkin partial sums for integrable functions. -/
theorem vilenkinPartialSum_add {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (n : ℕ)
    (x : VilenkinGroup m) :
    vilenkinPartialSum m n (f + g) x = vilenkinPartialSum m n f x + vilenkinPartialSum m n g x := by
  simp [vilenkinPartialSum_def, vilenkinFourierCoeff_add hf hg, add_mul, Finset.sum_add_distrib]

/-- Scalar linearity of Vilenkin partial sums. -/
theorem vilenkinPartialSum_smul (m : ℕ → ℕ) (c : ℂ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) :
    vilenkinPartialSum m n (c • f) x = c * vilenkinPartialSum m n f x := by
  simp only [vilenkinPartialSum_def, vilenkinFourierCoeff_smul, mul_assoc, ← Finset.mul_sum]

/-- Negation linearity of Vilenkin partial sums. -/
theorem vilenkinPartialSum_neg (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m n (-f) x = -vilenkinPartialSum m n f x := by
  simp [vilenkinPartialSum_def, vilenkinFourierCoeff_neg]

/-- Subtraction linearity of Vilenkin partial sums for integrable functions. -/
theorem vilenkinPartialSum_sub {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (n : ℕ)
    (x : VilenkinGroup m) :
    vilenkinPartialSum m n (f - g) x = vilenkinPartialSum m n f x - vilenkinPartialSum m n g x := by
  simp [vilenkinPartialSum_def, vilenkinFourierCoeff_sub hf hg, sub_mul, Finset.sum_sub_distrib]

/-- Every Vilenkin partial sum $S_n f$ is continuous on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinPartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Continuous (vilenkinPartialSum m n f) := by unfold vilenkinPartialSum; fun_prop

/-- Every Vilenkin partial sum $S_n f$ is Borel measurable on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinPartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Measurable (vilenkinPartialSum m n f) := by unfold vilenkinPartialSum; fun_prop

/-- Every Vilenkin partial sum $S_n f$ belongs to $L^p(G_m, \mu_m)$ for all $p \in [0, \infty]$. -/
theorem memLp_vilenkinPartialSum [IsVilenkinSeq m] (n : ℕ) (f : VilenkinGroup m → ℂ) (p : ℝ≥0∞) :
    MemLp (vilenkinPartialSum m n f) p (vilenkinMeasure m) :=
  memLp_finsetSum _ fun k _ ↦ (memLp_vilenkinChar k p).const_mul _

/-- Every Vilenkin partial sum $S_n f$ is Haar integrable on `VilenkinGroup m`. -/
theorem integrable_vilenkinPartialSum [IsVilenkinSeq m] (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Integrable (vilenkinPartialSum m n f) (vilenkinMeasure m) :=
  memLp_one_iff_integrable.1 (memLp_vilenkinPartialSum n f 1)

@[simp] theorem vilenkinDirichletKernel_zero (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m 0 x = 0 := by simp [vilenkinDirichletKernel_def]

@[simp] theorem vilenkinDirichletKernel_one (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m 1 x = 1 := by simp [vilenkinDirichletKernel_def]

@[simp] theorem vilenkinDirichletKernel_apply_zero (m : ℕ → ℕ) (n : ℕ) :
    vilenkinDirichletKernel m n 0 = n := by simp [vilenkinDirichletKernel_def]

/-- Step recurrence $D_{n+1}(x) = D_n(x) + \psi_n(x)$ for the Vilenkin--Dirichlet kernel. -/
theorem vilenkinDirichletKernel_succ (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m (n + 1) x =
      vilenkinDirichletKernel m n x + vilenkinChar m n x := Finset.sum_range_succ _ n

/-- Every Vilenkin--Dirichlet kernel $D_n$ is continuous on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinDirichletKernel (m : ℕ → ℕ) (n : ℕ) :
    Continuous (vilenkinDirichletKernel m n) := by unfold vilenkinDirichletKernel; fun_prop

/-- Every Vilenkin--Dirichlet kernel $D_n$ is Borel measurable on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinDirichletKernel (m : ℕ → ℕ) (n : ℕ) :
    Measurable (vilenkinDirichletKernel m n) := by unfold vilenkinDirichletKernel; fun_prop

/-- Every Vilenkin--Dirichlet kernel $D_n$ is Haar integrable on `VilenkinGroup m`. -/
theorem integrable_vilenkinDirichletKernel [IsVilenkinSeq m] (n : ℕ) :
    Integrable (vilenkinDirichletKernel m n) (vilenkinMeasure m) :=
  integrable_finsetSum _ fun k _ ↦ integrable_vilenkinChar k

end FourierBasicAPI

/-! ### Convolution Identities, Paley Decomposition, Shell and $L^1$ Bounds -/

section DirichletAndPaley

variable {m : ℕ → ℕ}

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (a b : ℕ) (F : ℕ → α) :
    ∑ k ∈ Finset.range (a * b), F k =
      ∑ q ∈ Finset.range a, ∑ r ∈ Finset.range b, F (q * b + r) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Convolution representation $S_n f(x) = \int_{G_m} f(t) D_n(x - t)\,d\mu_m(t)$. -/
theorem vilenkinPartialSum_eq_integral_dirichletKernel [IsVilenkinSeq m]
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (n : ℕ)
    (x : VilenkinGroup m) : vilenkinPartialSum m n f x =
      ∫ t, f t * vilenkinDirichletKernel m n (x - t) ∂vilenkinMeasure m := by
  have hmeas_sub := (measurableEmbedding_subLeft x).measurable
  have hint : ∀ k ∈ Finset.range n,
      Integrable (fun t ↦ f t * vilenkinChar m k (x - t)) (vilenkinMeasure m) := fun k _ ↦
    hf.norm.mono' (hf.aestronglyMeasurable.mul
      ((measurable_vilenkinChar m k).comp hmeas_sub).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ by simp)
  have hsum : vilenkinPartialSum m n f x =
      ∑ k ∈ Finset.range n, ∫ t, f t * vilenkinChar m k (x - t) ∂vilenkinMeasure m :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [vilenkinFourierCoeff_def, ← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [vilenkinChar_sub, mul_assoc, mul_comm (star (vilenkinChar m k t))])
  rw [hsum, ← integral_finsetSum _ hint]
  simp_rw [← Finset.mul_sum, vilenkinDirichletKernel_def]

/-- Reflected convolution representation $S_n f(x) = \int_{G_m} f(x - t) D_n(t)\,d\mu_m(t)$. -/
theorem vilenkinPartialSum_eq_integral_sub_dirichletKernel [IsVilenkinSeq m]
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (n : ℕ)
    (x : VilenkinGroup m) : vilenkinPartialSum m n f x =
      ∫ t, f (x - t) * vilenkinDirichletKernel m n t ∂vilenkinMeasure m := by
  rw [vilenkinPartialSum_eq_integral_dirichletKernel hf n x]
  simpa only [sub_sub_cancel] using
    (VilenkinGroup.measurePreserving_sub_left (m := m) x).integral_comp
      (measurableEmbedding_subLeft x) (fun u ↦ f (x - u) * vilenkinDirichletKernel m n u)

/-- Exact modulus formula $D_{M_n}(x) = M_n \mathbf{1}_{I_n(0)}(x)$ for the Dirichlet kernel. -/
theorem vilenkinDirichletKernel_vilenkinModulus [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m (vilenkinModulus m n) x =
      if x ∈ vilenkinZeroInterval m n then (vilenkinModulus m n : ℂ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [vilenkinDirichletKernel_def, vilenkinModulus_succ, sum_range_mul,
      Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun r hr ↦
        vilenkinChar_mul_rademacher_pow (Finset.mem_range.1 hq) (Finset.mem_range.1 hr) x]
    simp_rw [← Finset.sum_mul, ← vilenkinDirichletKernel_def, ← Finset.mul_sum]
    rw [ih, sum_vilenkinRademacher_pow]
    have hmem : x ∈ vilenkinZeroInterval m (n + 1) ↔
        x ∈ vilenkinZeroInterval m n ∧ x n = 0 := by
      simp only [mem_vilenkinZeroInterval]
      exact ⟨fun h ↦ ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩,
        fun ⟨h1, h2⟩ k hk ↦ (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h1 k) (fun heq ↦ heq ▸ h2)⟩
    rw [ite_congr (propext hmem) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases hx1 : x ∈ vilenkinZeroInterval m n <;> by_cases hx2 : x n = 0 <;>
      simp [hx1, hx2, mul_comm]

/-- Conditional-average formula $S_{M_n} f(x) = M_n \int_{I_n(x)} f(t)\,d\mu_m(t)$. -/
theorem vilenkinPartialSum_vilenkinModulus [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinPartialSum m (vilenkinModulus m n) f x =
      (vilenkinModulus m n : ℂ) * ∫ t in vilenkinInterval m n x, f t ∂vilenkinMeasure m := by
  rw [vilenkinPartialSum_eq_integral_dirichletKernel hf]
  have hrew : (fun t ↦ f t * vilenkinDirichletKernel m (vilenkinModulus m n) (x - t)) =
      (vilenkinInterval m n x).indicator (fun t ↦ (vilenkinModulus m n : ℂ) * f t) := by
    ext t; rw [vilenkinDirichletKernel_vilenkinModulus]
    have hiff : x - t ∈ vilenkinZeroInterval m n ↔ t ∈ vilenkinInterval m n x := by
      rw [← neg_mem_vilenkinZeroInterval_iff, neg_sub, ← mem_vilenkinInterval_iff_sub_mem_zero]
    rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases ht : t ∈ vilenkinInterval m n x <;> simp [ht, mul_comm]
  rw [hrew, integral_indicator (measurableSet_vilenkinInterval n x), integral_const_mul]

/-- Finite-horizon Paley decomposition of the Vilenkin--Dirichlet kernel $D_n$ for $n < M_N$. -/
theorem vilenkinDirichletKernel_paley_range [IsVilenkinSeq m] {n N : ℕ}
    (hn : n < vilenkinModulus m N) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m n x = vilenkinChar m n x *
      ∑ j ∈ Finset.range N, vilenkinDirichletKernel m (vilenkinModulus m j) x *
        ∑ u ∈ Finset.Ico (m j - vilenkinDigit m n j) (m j), vilenkinRademacher m j x ^ u := by
  induction N generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    simp
  | succ N ih =>
    set M := vilenkinModulus m N
    let q := n / M; let r := n % M
    have hr_lt : r < M := Nat.mod_lt n (vilenkinModulus_pos N)
    have hn_eq : q * M + r = n := by dsimp [q, r]; linarith [Nat.div_add_mod n M]
    have hq_lt : q < m N := by
      rw [vilenkinModulus_succ] at hn; by_contra hge
      linarith [Nat.mul_le_mul_right M (Nat.not_lt.1 hge)]
    have hq_digit : vilenkinDigit m n N = q := by
      rw [vilenkinDigit_def]; exact Nat.mod_eq_of_lt hq_lt
    have hr_digit : ∀ j < N, vilenkinDigit m n j = vilenkinDigit m r j := fun j hj ↦ by
      rw [← hn_eq, vilenkinDigit_mul_vilenkinModulus_add hq_lt hr_lt j]; simp [hj]
    have hsplit : vilenkinDirichletKernel m n x =
        vilenkinDirichletKernel m M x * (∑ u ∈ Finset.range q, vilenkinRademacher m N x ^ u) +
          vilenkinDirichletKernel m r x * vilenkinRademacher m N x ^ q := by
      rw [← hn_eq, vilenkinDirichletKernel_def, Finset.sum_range_add, sum_range_mul,
        Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
          vilenkinChar_mul_rademacher_pow ((Finset.mem_range.1 hu).trans hq_lt)
            (Finset.mem_range.1 hv) x,
        Finset.sum_congr rfl fun v hv ↦
          vilenkinChar_mul_rademacher_pow hq_lt ((Finset.mem_range.1 hv).trans hr_lt) x]
      simp_rw [← Finset.sum_mul, ← vilenkinDirichletKernel_def, ← Finset.mul_sum]; rfl
    have hchar_n : vilenkinChar m n x = vilenkinChar m r x * vilenkinRademacher m N x ^ q := by
      rw [← hn_eq]; exact vilenkinChar_mul_rademacher_pow hq_lt hr_lt x
    have hpart1 := Finset.sum_congr (s₁ := Finset.range N) rfl fun j hj ↦
      congrArg (fun d ↦ vilenkinDirichletKernel m (vilenkinModulus m j) x *
        ∑ u ∈ Finset.Ico (m j - d) (m j), vilenkinRademacher m j x ^ u)
        (hr_digit j (Finset.mem_range.1 hj))
    have hpart2 : vilenkinChar m n x *
        (vilenkinDirichletKernel m M x *
          ∑ u ∈ Finset.Ico (m N - vilenkinDigit m n N) (m N), vilenkinRademacher m N x ^ u) =
        vilenkinDirichletKernel m M x * ∑ u ∈ Finset.range q, vilenkinRademacher m N x ^ u := by
      rw [hq_digit]
      by_cases hx : x ∈ vilenkinZeroInterval m N
      · rw [hchar_n, vilenkinChar_eq_one_of_mem_vilenkinZeroInterval hr_lt hx, one_mul,
          mul_left_comm, Finset.mul_sum]
        refine congrArg _ ((Finset.sum_Ico_eq_sum_range _ _ _).trans ?_)
        rw [show m N - (m N - q) = q by omega]
        exact Finset.sum_congr rfl fun v _ ↦ by
          rw [← pow_add, show q + (m N - q + v) = m N + v by omega, pow_add,
            vilenkinRademacher_pow_modulus m N x, one_mul]
      · simp [M, vilenkinDirichletKernel_vilenkinModulus, hx]
    rw [Finset.sum_range_succ, mul_add, hsplit, hpart2, hpart1, hchar_n, mul_right_comm,
      ← ih hr_lt, add_comm]

/-- Paley's infinite-series decomposition of the Vilenkin--Dirichlet kernel:
$D_n(x) = \psi_n(x) \sum_{j=0}^\infty D_{M_j}(x) \sum_{u = m_j - n_j}^{m_j - 1} r_j(x)^u$. -/
theorem vilenkinDirichletKernel_paley [IsVilenkinSeq m] (n : ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m n x = vilenkinChar m n x *
      ∑' j : ℕ, vilenkinDirichletKernel m (vilenkinModulus m j) x *
        ∑ u ∈ Finset.Ico (m j - vilenkinDigit m n j) (m j), vilenkinRademacher m j x ^ u := by
  rw [vilenkinDirichletKernel_paley_range (lt_vilenkinModulus_self n) x]
  refine congrArg _ (tsum_eq_sum (s := Finset.range n) fun j hj ↦ ?_).symm
  rw [vilenkinDigit_eq_zero_of_lt ((lt_vilenkinModulus_self n).trans_le
    (vilenkinModulus_mono (Nat.not_lt.1 (mt Finset.mem_range.2 hj)))), Nat.sub_zero,
    Finset.Ico_self, Finset.sum_empty, mul_zero]

/-- Pointwise off-origin shell bound: for $x \in I_\ell(0) \setminus I_{\ell+1}(0)$,
$\|D_n(x)\| \le \sum_{j=0}^\ell n_j M_j$. -/
theorem norm_vilenkinDirichletKernel_le_sum_shell [IsVilenkinSeq m] (n ℓ : ℕ)
    {x : VilenkinGroup m} (hx : x ∈ vilenkinZeroInterval m ℓ \ vilenkinZeroInterval m (ℓ + 1)) :
    ‖vilenkinDirichletKernel m n x‖ ≤
      ∑ j ∈ Finset.range (ℓ + 1), (vilenkinDigit m n j : ℝ) * (vilenkinModulus m j : ℝ) := by
  rw [vilenkinDirichletKernel_paley_range ((lt_vilenkinModulus_self n).trans_le
      (vilenkinModulus_mono (le_max_left n (ℓ + 1)))) x, norm_mul, norm_vilenkinChar, one_mul,
    ← Finset.sum_subset (Finset.range_mono (le_max_right n (ℓ + 1))) (fun j _ hj_not ↦ by
      have hxj : x ∉ vilenkinZeroInterval m j := fun hmem ↦
        hx.2 (vilenkinZeroInterval_anti (Nat.not_lt.1 (mt Finset.mem_range.2 hj_not)) hmem)
      simp [vilenkinDirichletKernel_vilenkinModulus, hxj])]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hxj := vilenkinZeroInterval_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hx.1
  simp only [vilenkinDirichletKernel_vilenkinModulus, hxj, ↓reduceIte, norm_mul,
    Complex.norm_natCast]
  rw [mul_comm]; gcongr
  refine (norm_sum_le _ _).trans ?_
  have hlt := vilenkinDigit_lt (m := m) n j
  simp [show m j - (m j - vilenkinDigit m n j) = vilenkinDigit m n j by omega]

/-- Modulus shell bound: on $I_\ell(0) \setminus I_{\ell+1}(0)$, $\|D_n(x)\| \le M_{\ell+1} - 1$. -/
theorem norm_vilenkinDirichletKernel_le_vilenkinModulus_succ [IsVilenkinSeq m] (n ℓ : ℕ)
    {x : VilenkinGroup m} (hx : x ∈ vilenkinZeroInterval m ℓ \ vilenkinZeroInterval m (ℓ + 1)) :
    ‖vilenkinDirichletKernel m n x‖ ≤ (vilenkinModulus m (ℓ + 1) : ℝ) - 1 := by
  refine (norm_vilenkinDirichletKernel_le_sum_shell n ℓ hx).trans ?_
  have hnat := (Finset.sum_le_sum fun j (_ : j ∈ Finset.range (ℓ + 1)) ↦
    Nat.mul_le_mul_right (vilenkinModulus m j) (vilenkinDigit_le_pred n j)).trans_eq
    (sum_pred_mul_vilenkinModulus (ℓ + 1))
  have hcast : (∑ j ∈ Finset.range (ℓ + 1),
      (vilenkinDigit m n j : ℝ) * (vilenkinModulus m j : ℝ)) ≤
      ((vilenkinModulus m (ℓ + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_sub (vilenkinModulus_pos (ℓ + 1)), Nat.cast_one] at hcast

/-- Bounded-radix shell bound: on $I_\ell(0) \setminus I_{\ell+1}(0)$,
$\|D_n(x)\| \le (\sup_k m_k) M_\ell$. -/
theorem norm_vilenkinDirichletKernel_le_supBound_mul [IsBoundedVilenkinSeq m] (n ℓ : ℕ)
    {x : VilenkinGroup m} (hx : x ∈ vilenkinZeroInterval m ℓ \ vilenkinZeroInterval m (ℓ + 1)) :
    ‖vilenkinDirichletKernel m n x‖ ≤ (vilenkinSupBound m : ℝ) * (vilenkinModulus m ℓ : ℝ) := by
  refine (norm_vilenkinDirichletKernel_le_vilenkinModulus_succ n ℓ hx).trans ?_
  have hle : (vilenkinModulus m (ℓ + 1) : ℝ) ≤
      (vilenkinSupBound m : ℝ) * (vilenkinModulus m ℓ : ℝ) := by
    exact_mod_cast vilenkinModulus_succ_le_supBound_mul (m := m) ℓ
  linarith

/-- Logarithmic $L^1$ Lebesgue-constant bound on a bounded Vilenkin group: whenever $n \le M_N$,
$\int_{G_m} \|D_n(x)\|\,d\mu_m(x) \le 1 + (\sup_k m_k) N$. -/
theorem integral_norm_vilenkinDirichletKernel_le [IsBoundedVilenkinSeq m] {n N : ℕ}
    (hn : n ≤ vilenkinModulus m N) : ∫ x, ‖vilenkinDirichletKernel m n x‖ ∂vilenkinMeasure m ≤
      1 + (vilenkinSupBound m : ℝ) * (N : ℝ) := by
  have hint := (integrable_vilenkinDirichletKernel (m := m) n).norm
  rw [← integral_add_compl (measurableSet_vilenkinZeroInterval N) hint]
  have hcore : ∫ x in vilenkinZeroInterval m N, ‖vilenkinDirichletKernel m n x‖ ∂vilenkinMeasure m
      ≤ 1 := by
    have hle := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (C := (vilenkinModulus m N : ℝ)) (hs := measure_ne_top _ _))
      (measurableSet_vilenkinZeroInterval N) fun x _ ↦ (norm_sum_le _ _).trans (by
        simp only [norm_vilenkinChar, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.2 hn)
    rwa [setIntegral_const, smul_eq_mul, measureReal_vilenkinZeroInterval,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N))] at hle
  have hshells : ∫ x in (vilenkinZeroInterval m N)ᶜ,
      ‖vilenkinDirichletKernel m n x‖ ∂vilenkinMeasure m ≤
        (vilenkinSupBound m : ℝ) * (N : ℝ) := by
    rw [compl_vilenkinZeroInterval_eq_biUnion_shells N,
      integral_biUnion_finset (Finset.range N)
        (fun ℓ _ ↦ (measurableSet_vilenkinZeroInterval ℓ).diff
          (measurableSet_vilenkinZeroInterval (ℓ + 1)))
        (pairwiseDisjoint_vilenkinShells N) (fun _ _ ↦ hint.integrableOn)]
    refine (Finset.sum_le_sum (g := fun _ ↦ (vilenkinSupBound m : ℝ)) fun ℓ _ ↦ ?_).trans_eq
      (by simp [mul_comm])
    have hle := setIntegral_mono_on hint.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _))
      ((measurableSet_vilenkinZeroInterval ℓ).diff (measurableSet_vilenkinZeroInterval (ℓ + 1)))
      (fun x hx ↦ norm_vilenkinDirichletKernel_le_supBound_mul n ℓ hx)
    rw [setIntegral_const, smul_eq_mul] at hle
    have hmeas_le := (MeasureTheory.measureReal_mono
      (Set.sdiff_subset (t := vilenkinZeroInterval m (ℓ + 1))) (measure_ne_top _ _)).trans_eq
      (measureReal_vilenkinZeroInterval (m := m) ℓ)
    have hM0 : (vilenkinModulus m ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero ℓ)
    exact hle.trans ((mul_le_mul_of_nonneg_right hmeas_le (by positivity)).trans_eq
      (by field_simp [hM0]))
  linarith

/-- Order-indexed logarithmic $L^1$ bound for $n \ge 1$ on a bounded Vilenkin group:
$\int_{G_m} \|D_n(x)\|\,d\mu_m(x) \le 1 + (\sup_k m_k)(|n| + 1)$. -/
theorem integral_norm_vilenkinDirichletKernel_le_vilenkinOrder [IsBoundedVilenkinSeq m] {n : ℕ}
    (hn : 0 < n) : ∫ x, ‖vilenkinDirichletKernel m n x‖ ∂vilenkinMeasure m ≤
      1 + (vilenkinSupBound m : ℝ) * ((vilenkinOrder m n : ℝ) + 1) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    integral_norm_vilenkinDirichletKernel_le (m := m) (lt_vilenkinModulus_vilenkinOrder_succ hn).le
end DirichletAndPaley

/-! ### $L^2(G_m, \mu_m)$ Orthonormality, Completeness, and Riemann--Lebesgue Lemma -/

section OrthonormalAndComplete
variable {m : ℕ → ℕ}

private lemma vilenkinChar_single_one [IsVilenkinSeq m] (n k : ℕ) :
    vilenkinChar m n (Pi.single k 1) =
      vilenkinRademacher m k (Pi.single k 1) ^ vilenkinDigit m n k := by
  let N := max n (k + 1)
  have hkN : k ∈ Finset.range N := Finset.mem_range.2 (le_max_right n (k + 1))
  rw [vilenkinChar_eq_prod_range_of_lt ((lt_vilenkinModulus_self n).trans_le
    (vilenkinModulus_mono (le_max_left n (k + 1))))]
  have hcongr : ∀ j ∈ Finset.range N,
      vilenkinRademacher m j (Pi.single k 1) ^ vilenkinDigit m n j =
        if j = k then vilenkinRademacher m k (Pi.single k 1) ^ vilenkinDigit m n k else 1 := by
    intro j _; split_ifs with hjk
    · subst hjk; rfl
    · rw [(vilenkinRademacher_eq_one_iff j _).2
        (Pi.single_eq_of_ne (M := fun i ↦ ZMod (m i)) hjk (1 : ZMod (m k))), one_pow]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_ite_eq']; simp [hkN]

private lemma vilenkinRademacher_single_one_pow_inj [IsVilenkinSeq m] {k a b : ℕ}
    (ha : a < m k) (hb : b < m k)
    (heq : vilenkinRademacher m k (Pi.single k 1) ^ a =
      vilenkinRademacher m k (Pi.single k 1) ^ b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha heq.symm (Nat.le_of_not_le hab)).symm
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  exfalso
  let d := b - a
  have hd1 : vilenkinRademacher m k (Pi.single k 1) ^ d = 1 :=
    mul_left_cancel₀ (pow_ne_zero a (vilenkinRademacher_ne_zero m k _))
      (by rw [mul_one, ← pow_add, show a + d = b by omega, ← heq])
  rw [← vilenkinRademacher_nsmul, vilenkinRademacher_eq_one_iff] at hd1
  have happly : (d • (Pi.single k (1 : ZMod (m k)) : VilenkinGroup m)) k = (d : ZMod (m k)) := by
    simp
  rw [happly] at hd1
  have hval : (d : ZMod (m k)).val = d := ZMod.val_natCast_of_lt (by omega)
  rw [hd1, ZMod.val_zero] at hval; omega

private lemma exists_vilenkinDigit_ne_of_ne [IsVilenkinSeq m] {n ℓ : ℕ} (hne : n ≠ ℓ) :
    ∃ k : ℕ, vilenkinDigit m n k ≠ vilenkinDigit m ℓ k := by
  by_contra hall; push Not at hall; apply hne
  rw [← tsum_vilenkinDigit_mul_vilenkinModulus (m := m) n,
    ← tsum_vilenkinDigit_mul_vilenkinModulus (m := m) ℓ]
  simp_rw [hall]

private lemma integral_eq_zero_of_add_left_mul [IsVilenkinSeq m] (g : VilenkinGroup m → ℂ)
    (e : VilenkinGroup m) {c : ℂ} (hc : c ≠ 1) (hg : ∀ x, g (e + x) = c * g x) :
    ∫ x, g x ∂vilenkinMeasure m = 0 := by
  let I := ∫ x, g x ∂vilenkinMeasure m
  have htrans : c * I = I := (integral_const_mul c g).symm.trans <|
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hg x).symm)).trans <|
      (VilenkinGroup.measurePreserving_add_left e).integral_comp (measurableEmbedding_addLeft e) g
  have hsub : (c - 1) * I = 0 := by rw [sub_mul, one_mul, htrans, sub_self]
  exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hc)

/-- $L^2(G_m, \mu_m)$ orthonormality of Vilenkin characters:
$\int_{G_m} \psi_n(x) \overline{\psi_\ell(x)}\,d\mu_m(x) = \delta_{n, \ell}$. -/
theorem integral_vilenkinChar_mul_star [IsVilenkinSeq m] (n ℓ : ℕ) :
    ∫ x, vilenkinChar m n x * star (vilenkinChar m ℓ x) ∂vilenkinMeasure m =
      if n = ℓ then 1 else 0 := by
  split_ifs with h
  · subst h; simp_rw [mul_star_eq_one_of_norm_eq_one (norm_vilenkinChar m n _)]; simp
  · obtain ⟨k, hk⟩ := exists_vilenkinDigit_ne_of_ne (m := m) h
    let e : VilenkinGroup m := Pi.single k 1
    have hce_ne : vilenkinChar m n e * star (vilenkinChar m ℓ e) ≠ 1 := fun hmul ↦ hk <| by
      have hchar_eq : vilenkinChar m n e = vilenkinChar m ℓ e := by
        rw [← mul_one (vilenkinChar m n e),
          ← star_mul_eq_one_of_norm_eq_one (norm_vilenkinChar m ℓ e), ← mul_assoc, hmul, one_mul]
      rw [vilenkinChar_single_one, vilenkinChar_single_one] at hchar_eq
      exact vilenkinRademacher_single_one_pow_inj (vilenkinDigit_lt n k) (vilenkinDigit_lt ℓ k)
        hchar_eq
    exact integral_eq_zero_of_add_left_mul (fun y ↦ vilenkinChar m n y * star (vilenkinChar m ℓ y))
      e hce_ne fun x ↦ by rw [vilenkinChar_add, vilenkinChar_add, star_mul']; ring

/-- Haar integral of a Vilenkin character: $\int_{G_m} \psi_n(x)\,d\mu_m(x) = \delta_{n, 0}$. -/
theorem integral_vilenkinChar [IsVilenkinSeq m] (n : ℕ) :
    ∫ x, vilenkinChar m n x ∂vilenkinMeasure m = if n = 0 then 1 else 0 := by
  simpa using integral_vilenkinChar_mul_star (m := m) n 0

/-- Kronecker-delta formula for Vilenkin--Fourier coefficients of a Vilenkin character. -/
@[simp] theorem vilenkinFourierCoeff_vilenkinChar [IsVilenkinSeq m] (n k : ℕ) :
    vilenkinFourierCoeff m (vilenkinChar m n) k = if n = k then 1 else 0 :=
  integral_vilenkinChar_mul_star n k

private lemma exists_vilenkinInterval_subset_of_isOpen {U : Set (VilenkinGroup m)}
    (hU : IsOpen U) {z : VilenkinGroup m} (hz : z ∈ U) :
    ∃ N : ℕ, vilenkinInterval m N z ⊆ U := by
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.1 hU z hz
  refine ⟨I.sup Nat.succ, fun y hy ↦ hpi fun i hi ↦ ?_⟩
  rw [mem_vilenkinInterval.1 hy i
    ((Nat.lt_succ_self i).trans_le (Finset.le_sup (f := Nat.succ) hi))]
  exact (hu i hi).2

/-- Uniform convergence $S_{M_N} g \to g$ on `VilenkinGroup m` as $N \to \infty$ for every
continuous function $g : G_m \to \mathbb{C}$. -/
theorem tendstoUniformly_vilenkinPartialSum_vilenkinModulus [IsVilenkinSeq m]
    {g : VilenkinGroup m → ℂ} (hg : Continuous g) :
    TendstoUniformly (fun N x ↦ vilenkinPartialSum m (vilenkinModulus m N) g x) g Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hg_int := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    (μ := vilenkinMeasure m)
  have hlocal : ∀ z : VilenkinGroup m,
      ∃ N : ℕ, ∀ y ∈ vilenkinInterval m N z, ‖g y - g z‖ < ε / 3 := fun z ↦ by
    obtain ⟨N, hN⟩ := exists_vilenkinInterval_subset_of_isOpen (Metric.isOpen_ball.preimage hg)
      (by simp [Metric.mem_ball, div_pos hε zero_lt_three] : z ∈ g ⁻¹' Metric.ball (g z) (ε / 3))
    exact ⟨N, fun y hy ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hN hy⟩
  choose Nz hNz using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z ↦ vilenkinInterval m (Nz z) z) (fun z ↦ isOpen_vilenkinInterval (Nz z) z)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, self_mem_vilenkinInterval (Nz x) x⟩)
  refine Filter.eventually_atTop.2 ⟨s.sup Nz, fun N hN x ↦ ?_⟩
  obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  have hsub : vilenkinInterval m N x ⊆ vilenkinInterval m (Nz z) z := by
    rw [← vilenkinInterval_eq_of_mem hxz]
    exact vilenkinInterval_anti x ((Finset.le_sup (f := Nz) hzs).trans hN)
  have hosc : ∀ t ∈ vilenkinInterval m N x, ‖g t - g x‖ ≤ 2 * ε / 3 := fun t ht ↦ by
    have htri : ‖g t - g x‖ ≤ ‖g t - g z‖ + ‖g z - g x‖ := by
      simpa using norm_add_le (g t - g z) (g z - g x)
    rw [norm_sub_rev (g z) (g x)] at htri; linarith [hNz z t (hsub ht), hNz z x hxz]
  have hM_neR : (vilenkinModulus m N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N)
  have hM_neC : (vilenkinModulus m N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N)
  have hconst : (vilenkinModulus m N : ℂ) *
      ∫ _t in vilenkinInterval m N x, g x ∂vilenkinMeasure m = g x := by
    rw [setIntegral_const, Complex.real_smul, measureReal_vilenkinInterval, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← mul_assoc, mul_inv_cancel₀ hM_neC, one_mul]
  have hdiff : vilenkinPartialSum m (vilenkinModulus m N) g x - g x =
      (vilenkinModulus m N : ℂ) *
        ∫ t in vilenkinInterval m N x, (g t - g x) ∂vilenkinMeasure m := by
    conv_lhs => rw [vilenkinPartialSum_vilenkinModulus hg_int N x, ← hconst]
    rw [← mul_sub, ← integral_sub hg_int.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _))]
  rw [dist_comm, dist_eq_norm, hdiff, norm_mul, Complex.norm_natCast]
  have hle := setIntegral_mono_on (hg_int.sub (integrable_const (g x))).norm.integrableOn
    (integrableOn_const (hs := measure_ne_top _ _)) (measurableSet_vilenkinInterval N x) hosc
  rw [setIntegral_const, smul_eq_mul, measureReal_vilenkinInterval] at hle
  calc
    (vilenkinModulus m N : ℝ) * ‖∫ t in vilenkinInterval m N x, (g t - g x) ∂vilenkinMeasure m‖
        ≤ (vilenkinModulus m N : ℝ) * ((vilenkinModulus m N : ℝ)⁻¹ * (2 * ε / 3)) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hle) (by positivity)
    _ = 2 * ε / 3 := by rw [← mul_assoc, mul_inv_cancel₀ hM_neR, one_mul]
    _ < ε := by linarith

/-- The $n$-th Vilenkin character realized in the Hilbert space $L^2(G_m, \mu_m)$. -/
noncomputable def vilenkinCharLp (m : ℕ → ℕ) [IsVilenkinSeq m] (n : ℕ) :
    Lp ℂ 2 (vilenkinMeasure m) := (memLp_vilenkinChar n 2).toLp (vilenkinChar m n)

theorem vilenkinCharLp_def (m : ℕ → ℕ) [IsVilenkinSeq m] (n : ℕ) :
    vilenkinCharLp m n = (memLp_vilenkinChar n 2).toLp (vilenkinChar m n) := by rfl

/-- `vilenkinCharLp m n` agrees almost everywhere with `vilenkinChar m n`. -/
theorem coeFn_vilenkinCharLp [IsVilenkinSeq m] (n : ℕ) :
    vilenkinCharLp m n =ᵐ[vilenkinMeasure m] vilenkinChar m n := (memLp_vilenkinChar n 2).coeFn_toLp

/-- Inner product in $L^2(G_m, \mu_m)$ against `vilenkinCharLp m k` computes $\widehat{f}(k)$. -/
theorem inner_vilenkinCharLp_toLp [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f 2 (vilenkinMeasure m)) (k : ℕ) :
    ⟪vilenkinCharLp m k, hf.toLp f⟫_ℂ = vilenkinFourierCoeff m f k := by
  rw [L2.inner_def, vilenkinFourierCoeff_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_vilenkinCharLp (m := m) k, hf.coeFn_toLp] with x hψ hf_eq
  rw [hψ, hf_eq, RCLike.inner_apply, ← Complex.star_def]

/-- The Vilenkin character system `vilenkinCharLp m` is orthonormal in $L^2(G_m, \mu_m)$. -/
theorem orthonormal_vilenkinCharLp [IsVilenkinSeq m] : Orthonormal ℂ (vilenkinCharLp m) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [vilenkinCharLp_def m j, inner_vilenkinCharLp_toLp (memLp_vilenkinChar j 2) i,
    vilenkinFourierCoeff_vilenkinChar]
  split_ifs with h1 h2 <;> first | rfl | omega

/-- Representation of `(memLp_vilenkinPartialSum n f 2).toLp` as a sum in $L^2(G_m, \mu_m)$. -/
theorem toLp_vilenkinPartialSum [IsVilenkinSeq m] (n : ℕ) (f : VilenkinGroup m → ℂ) :
    (memLp_vilenkinPartialSum n f 2).toLp (vilenkinPartialSum m n f) =
      ∑ k ∈ Finset.range n, vilenkinFourierCoeff m f k • vilenkinCharLp m k := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]; refine Lp.ext ?_
    filter_upwards [(memLp_vilenkinPartialSum 0 f 2).coeFn_toLp,
      Lp.coeFn_zero ℂ 2 (vilenkinMeasure m)] with x hx h0
    rw [hx, h0, Pi.zero_apply, vilenkinPartialSum_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, vilenkinCharLp_def,
      ← MemLp.toLp_const_smul (vilenkinFourierCoeff m f n) (memLp_vilenkinChar n 2),
      ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x ↦ by
      simp [vilenkinPartialSum_succ])

/-- The linear span of Vilenkin characters is dense in $L^2(G_m, \mu_m)$. -/
theorem topologicalClosure_span_vilenkinCharLp [IsVilenkinSeq m] :
    (Submodule.span ℂ (Set.range (vilenkinCharLp m))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range (vilenkinCharLp m))
  have hcont_mem : Set.range (BoundedContinuousFunction.toLp 2 (vilenkinMeasure m) ℂ :
      (VilenkinGroup m →ᵇ ℂ) →L[ℂ] Lp ℂ 2 (vilenkinMeasure m)) ⊆
        (S.topologicalClosure : Set (Lp ℂ 2 (vilenkinMeasure m))) := by
    rintro _ ⟨g, rfl⟩
    let sN : ℕ → VilenkinGroup m →ᵇ ℂ := fun N ↦ BoundedContinuousFunction.mkOfCompact
      ⟨vilenkinPartialSum m (vilenkinModulus m N) g, continuous_vilenkinPartialSum m _ g⟩
    have htend : Filter.Tendsto
        (fun N ↦ BoundedContinuousFunction.toLp 2 (vilenkinMeasure m) ℂ (sN N)) Filter.atTop
        (𝓝 (BoundedContinuousFunction.toLp 2 (vilenkinMeasure m) ℂ g)) :=
      ((BoundedContinuousFunction.toLp 2 (vilenkinMeasure m) ℂ).continuous.tendsto g).comp
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2
          (tendstoUniformly_vilenkinPartialSum_vilenkinModulus g.continuous))
    refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
    have heq : BoundedContinuousFunction.toLp 2 (vilenkinMeasure m) ℂ (sN N) =
        (memLp_vilenkinPartialSum (vilenkinModulus m N) g 2).toLp
          (vilenkinPartialSum m (vilenkinModulus m N) g) :=
      Lp.ext ((BoundedContinuousFunction.coeFn_toLp 2 (vilenkinMeasure m) ℂ (sN N)).trans
        (memLp_vilenkinPartialSum (vilenkinModulus m N) g 2).coeFn_toLp.symm)
    rw [SetLike.mem_coe, heq, toLp_vilenkinPartialSum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  have hdense := BoundedContinuousFunction.toLp_denseRange (α := VilenkinGroup m) (p := 2)
    ℂ (vilenkinMeasure m) ℂ ENNReal.ofNat_ne_top
  rw [eq_top_iff]; intro F _
  have hcl := S.isClosed_topologicalClosure.closure_subset_iff.2 hcont_mem
  rw [hdense.closure_eq] at hcl; exact hcl (Set.mem_univ F)

/-- Complete orthonormal Hilbert basis of $L^2(G_m, \mu_m)$ formed by $(\psi_n)_{n \in \mathbb{N}}$.
-/
noncomputable def vilenkinHilbertBasis (m : ℕ → ℕ) [IsVilenkinSeq m] :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (vilenkinMeasure m)) :=
  HilbertBasis.mk orthonormal_vilenkinCharLp (topologicalClosure_span_vilenkinCharLp (m := m)).ge

@[simp] theorem coe_vilenkinHilbertBasis [IsVilenkinSeq m] :
    ⇑(vilenkinHilbertBasis m) = vilenkinCharLp m :=
  HilbertBasis.coe_mk orthonormal_vilenkinCharLp _

/-- Coordinate representation in `vilenkinHilbertBasis m` equals `vilenkinFourierCoeff m f`. -/
theorem vilenkinHilbertBasis_repr_apply [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f 2 (vilenkinMeasure m)) (k : ℕ) :
    (vilenkinHilbertBasis m).repr (hf.toLp f) k = vilenkinFourierCoeff m f k := by
  rw [HilbertBasis.repr_apply_apply, coe_vilenkinHilbertBasis, inner_vilenkinCharLp_toLp]

/-- Unconditional $L^2$ expansion $f = \sum_{k=0}^\infty \widehat{f}(k) \psi_k$ in $L^2(G_m)$. -/
theorem hasSum_vilenkinFourierCoeff_smul [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f 2 (vilenkinMeasure m)) :
    HasSum (fun k ↦ vilenkinFourierCoeff m f k • vilenkinCharLp m k) (hf.toLp f) := by
  simpa [vilenkinHilbertBasis_repr_apply hf] using (vilenkinHilbertBasis m).hasSum_repr (hf.toLp f)

/-- $L^2(G_m, \mu_m)$ norm convergence $S_n f \to f$ as $n \to \infty$ for $f \in L^2(G_m)$. -/
theorem tendsto_vilenkinPartialSum_Lp_two [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f 2 (vilenkinMeasure m)) : Filter.Tendsto
      (fun n ↦ (memLp_vilenkinPartialSum n f 2).toLp (vilenkinPartialSum m n f))
      Filter.atTop (𝓝 (hf.toLp f)) := by
  simpa only [toLp_vilenkinPartialSum] using (hasSum_vilenkinFourierCoeff_smul hf).tendsto_sum_nat

/-- Parseval's identity (`HasSum` form): $\sum_{k=0}^\infty |\widehat{f}(k)|^2 = \int \|f\|^2$. -/
theorem hasSum_norm_vilenkinFourierCoeff_sq [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f 2 (vilenkinMeasure m)) :
    HasSum (fun k ↦ ‖vilenkinFourierCoeff m f k‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂vilenkinMeasure m) := by
  have hre := Complex.reCLM.hasSum
    ((vilenkinHilbertBasis m).hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f))
  have hterm : (fun k ↦ Complex.reCLM (⟪hf.toLp f, vilenkinHilbertBasis m k⟫_ℂ *
      ⟪vilenkinHilbertBasis m k, hf.toLp f⟫_ℂ)) = fun k ↦ ‖vilenkinFourierCoeff m f k‖ ^ 2 := by
    ext k; rw [coe_vilenkinHilbertBasis, ← inner_conj_symm (hf.toLp f),
      inner_vilenkinCharLp_toLp hf k, Complex.conj_mul', Complex.reCLM_apply]; norm_cast
  have hrhs : Complex.reCLM ⟪hf.toLp f, hf.toLp f⟫_ℂ = ∫ x, ‖f x‖ ^ 2 ∂vilenkinMeasure m := by
    rw [L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    change Complex.reCLM ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ = ‖f x‖ ^ 2
    rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.reCLM_apply, Complex.ofReal_re]
  rwa [hterm, hrhs] at hre

/-- Parseval's identity (`tsum` form): $\sum_{k=0}^\infty |\widehat{f}(k)|^2 = \int \|f\|^2$. -/
theorem tsum_norm_vilenkinFourierCoeff_sq_eq [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : MemLp f 2 (vilenkinMeasure m)) :
    (∑' k : ℕ, ‖vilenkinFourierCoeff m f k‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 ∂vilenkinMeasure m :=
  (hasSum_norm_vilenkinFourierCoeff_sq hf).tsum_eq

/-- Pontryagin dual exhaustion: every continuous unimodular additive character on $G_m$ equals a
unique Vilenkin character $\psi_n$. -/
theorem existsUnique_eq_vilenkinChar_of_character [IsVilenkinSeq m]
    {χ : VilenkinGroup m → ℂ} (hcont : Continuous χ)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y) (hnorm : ∀ x, ‖χ x‖ = 1) :
    ∃! n : ℕ, χ = vilenkinChar m n := by
  have hmem : MemLp χ 2 (vilenkinMeasure m) := MemLp.of_bound hcont.measurable.aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x ↦ (hnorm x).le)
  have hex : ∃ n : ℕ, χ = vilenkinChar m n := by
    by_contra hnone; push Not at hnone
    have hcoeff_zero : ∀ n : ℕ, vilenkinFourierCoeff m χ n = 0 := fun n ↦ by
      have hne_fun : ∃ x₀, χ x₀ ≠ vilenkinChar m n x₀ := by
        by_contra hall; push Not at hall; exact hnone n (funext hall)
      obtain ⟨x₀, hx₀⟩ := hne_fun
      have hmul_ne : χ x₀ * star (vilenkinChar m n x₀) ≠ 1 := fun h1 ↦ hx₀ <| by
        rw [← mul_one (χ x₀), ← star_mul_eq_one_of_norm_eq_one (norm_vilenkinChar m n x₀),
          ← mul_assoc, h1, one_mul]
      exact integral_eq_zero_of_add_left_mul (fun y ↦ χ y * star (vilenkinChar m n y)) x₀ hmul_ne
        fun x ↦ by rw [hadd, vilenkinChar_add, star_mul']; ring
    have hparseval := tsum_norm_vilenkinFourierCoeff_sq_eq hmem
    simp [hcoeff_zero, hnorm] at hparseval
  obtain ⟨n, rfl⟩ := hex
  refine ⟨n, rfl, fun ℓ hℓ ↦ ?_⟩
  have hint : ∫ x, vilenkinChar m n x * star (vilenkinChar m ℓ x) ∂vilenkinMeasure m = 1 := by
    rw [← hℓ]; simpa using integral_vilenkinChar_mul_star (m := m) n n
  rw [integral_vilenkinChar_mul_star] at hint
  split_ifs at hint with hne
  · exact hne.symm
  · exact absurd hint.symm one_ne_zero

/-- Riemann--Lebesgue lemma on $G_m$: for $f \in L^1(G_m, \mu_m)$, $\widehat{f}(n) \to 0$. -/
theorem tendsto_vilenkinFourierCoeff_zero [IsVilenkinSeq m] {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) :
    Filter.Tendsto (vilenkinFourierCoeff m f) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hg_int_sub, hg_int⟩ := hf.exists_boundedContinuous_integral_sub_le (ε := ε / 2) hε2
  have hg_mem2 : MemLp (g : VilenkinGroup m → ℂ) 2 (vilenkinMeasure m) :=
    MemLp.of_bound g.continuous.measurable.aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall g.norm_coe_le_norm)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (hasSum_norm_vilenkinFourierCoeff_sq hg_mem2).summable.tendsto_atTop_zero
    ((ε / 2) ^ 2) (sq_pos_of_pos hε2)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have hdiff : ‖vilenkinFourierCoeff m f k - vilenkinFourierCoeff m g k‖ ≤ ε / 2 := by
    rw [← vilenkinFourierCoeff_sub hf hg_int k]
    exact (norm_vilenkinFourierCoeff_le_integral_norm m (f - (g : VilenkinGroup m → ℂ)) k).trans
      hg_int_sub
  have hgk_sq : ‖vilenkinFourierCoeff m g k‖ ^ 2 < (ε / 2) ^ 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖vilenkinFourierCoeff m g k‖)] using hN k hk
  have hgk : ‖vilenkinFourierCoeff m g k‖ < ε / 2 := by
    nlinarith [norm_nonneg (vilenkinFourierCoeff m g k)]
  linarith [norm_le_norm_sub_add (vilenkinFourierCoeff m f k) (vilenkinFourierCoeff m g k)]

end OrthonormalAndComplete
end
end PaperLib.VilenkinSystem
