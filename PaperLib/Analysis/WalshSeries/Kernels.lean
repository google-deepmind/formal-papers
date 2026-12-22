module

public import PaperLib.Analysis.WalshSeries.Group
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Data.Nat.Bitwise

/-!
# Walsh–Paley Characters, Hilbert Basis, and Dirichlet & Fejér Kernels on the Cantor Group

Harmonic analysis of the Walsh–Paley character system, Walsh–Fourier partial sums and Cesàro–Fejér
means, and the Walsh–Dirichlet and Walsh–Fejér kernels on the Cantor dyadic group
$G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$ equipped with Haar probability measure $\mu$:

1. **Walsh–Paley characters and $L^2(G)$ Hilbert basis**: `MeasureTheory.walshPaley`, binary
   product and sign-power formulas, character law $w_n(x + y) = w_n(x) w_n(y)$, Paley XOR law
   $w_m(x) w_n(x) = w_{m \oplus n}(x)$, cylinder constancy, orthonormality, discrete cylinder
   inversion, and the complete Hilbert basis `MeasureTheory.walshPaleyHilbertBasis`.
2. **Walsh–Fourier series, Dirichlet kernels, and Fejér kernels**:
   `MeasureTheory.walshDirichletKernel`, `MeasureTheory.walshFejerKernel`,
   `MeasureTheory.walshFourierCoeff`, `MeasureTheory.walshPartialSum`,
   `MeasureTheory.walshFejerMean`, group convolution, translation commutation, and exact Fourier
   coefficients of characters, kernels, and Walsh polynomials.
3. **Paley, Gát, and Yano kernel identities and $L^1(G)$ bounds**: Paley's dyadic Dirichlet
   formula $D_{2^n} = 2^n \mathbf{1}_{I_n}$, cylinder averaging for $S_{2^n} f$, dyadic shift
   recursion, modified Dirichlet expansion, two-sided $L^1$ bounds
   $\frac{1}{8} V(n) \le \|D_n\|_1 \le V(n)$, Gát's closed-form $K_{2^n}$ formula, binary block
   expansion of $n K_n$, and Yano's uniform bound $\|K_n\|_1 \le 2$.

## Main declarations

* `MeasureTheory.walshPaley`, `MeasureTheory.walshPaley_add`, `MeasureTheory.walshPaley_mul`,
  `MeasureTheory.walshPaley_const_on_dyadicCylinder`, `MeasureTheory.integral_walshPaley_mul`,
  `MeasureTheory.walshPaleyL2`, `MeasureTheory.orthonormal_walshPaleyL2`,
  `MeasureTheory.walshPaleyHilbertBasis`.
* `MeasureTheory.walshDirichletKernel`, `MeasureTheory.walshFejerKernel`,
  `MeasureTheory.walshFourierCoeff`, `MeasureTheory.walshPartialSum`,
  `MeasureTheory.walshFejerMean`, `MeasureTheory.walshPartialSum_eq_integral_dirichlet`,
  `MeasureTheory.walshFejerMean_eq_integral_fejer`, `MeasureTheory.walshPartialSum_comp_add`,
  `MeasureTheory.walshFejerMean_comp_add`.
* `MeasureTheory.walshDirichletKernel_two_pow`, `MeasureTheory.walshPartialSum_two_pow_eq_average`,
  `MeasureTheory.walshDirichletKernel_add_two_pow`, `MeasureTheory.walshDirichletKernel_L1_bounds`,
  `MeasureTheory.walshFejerKernel_two_pow_succ`, `MeasureTheory.walshFejerKernel_two_pow`,
  `MeasureTheory.mul_walshFejerKernel_add_two_pow`,
  `MeasureTheory.mul_walshFejerKernel_eq_sum_bits`,
  `MeasureTheory.integral_abs_walshFejerKernel_le_two`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### 1. Walsh–Paley Characters and the $L^2(G)$ Hilbert Basis -/

/-- Membership in an order-$n$ dyadic cylinder `dyadicCylinder n x` is computably decidable. -/
instance instDecidableMemDyadicCylinder (n : ℕ) (x y : CantorGroup) :
    Decidable (y ∈ dyadicCylinder n x) :=
  decidable_of_iff (∀ j ∈ Finset.range n, y j = x j) <| by
    rw [mem_dyadicCylinder]
    exact forall_congr' fun _ ↦
      ⟨fun h hj ↦ h (Finset.mem_range.mpr hj), fun h hj ↦ h (Finset.mem_range.mp hj)⟩

/-- Membership in the order-$n$ origin cylinder `originDyadicCylinder n` is decidable. -/
instance instDecidableMemOriginDyadicCylinder (n : ℕ) (y : CantorGroup) :
    Decidable (y ∈ originDyadicCylinder n) :=
  decidable_of_iff (∀ j ∈ Finset.range n, y j = 0) <| by
    rw [mem_originDyadicCylinder]
    exact forall_congr' fun _ ↦
      ⟨fun h hj ↦ h (Finset.mem_range.mpr hj), fun h hj ↦ h (Finset.mem_range.mp hj)⟩

private lemma zmod2_eq_zero_or_one' : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma testBit_eq_true_iff_natBinDigit {n k : ℕ} :
    n.testBit k = true ↔ natBinDigit n k = 1 := by
  induction k generalizing n with
  | zero => rw [Nat.testBit_zero, natBinDigit_zero_right]; simp
  | succ _ ih => rw [Nat.testBit_succ, natBinDigit_succ]; exact ih

private lemma natBitSupport_two_pow (k : ℕ) : natBitSupport (2 ^ k) = {k} := by
  ext j; simp only [mem_natBitSupport, Finset.mem_singleton]
  exact ⟨fun hj ↦ by_contra fun hne ↦ zero_ne_one (natBinDigit_two_pow_of_ne hne ▸ hj),
    fun h ↦ h ▸ natBinDigit_two_pow_self k⟩

private lemma natBitSupport_xor (m n : ℕ) :
    natBitSupport (m ^^^ n) = symmDiff (natBitSupport m) (natBitSupport n) := by
  ext k; simp only [Finset.mem_symmDiff, mem_natBitSupport, ← testBit_eq_true_iff_natBinDigit,
    Nat.testBit_xor]
  cases m.testBit k <;> cases n.testBit k <;> decide

private lemma xor_eq_zero_iff' (m n : ℕ) : m ^^^ n = 0 ↔ m = n :=
  ⟨fun h ↦ Nat.eq_of_testBit_eq fun k ↦ by
      simpa [Nat.testBit_xor] using congrArg (fun x : ℕ ↦ x.testBit k) h,
    fun h ↦ h ▸ Nat.eq_of_testBit_eq fun _ ↦ by simp⟩

private lemma xor_two_pow_eq_add {j m : ℕ} (hj : j < 2 ^ m) : j ^^^ 2 ^ m = j + 2 ^ m := by
  have hm_not : m ∉ natBitSupport j := by
    rw [mem_natBitSupport, natBinDigit_eq_zero_of_lt hj]; exact zero_ne_one
  have hsd : symmDiff (natBitSupport j) {m} = insert m (natBitSupport j) := by
    ext k; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr h1.1) (fun h2 ↦ Or.inl h2.1),
      fun h ↦ h.elim (fun hkm ↦ Or.inr ⟨hkm, hkm.symm ▸ hm_not⟩)
        (fun hks ↦ Or.inl ⟨hks, fun hkm ↦ hm_not (hkm ▸ hks)⟩)⟩
  calc j ^^^ 2 ^ m = ∑ k ∈ natBitSupport (j ^^^ 2 ^ m), 2 ^ k := (sum_two_pow_natBitSupport _).symm
    _ = ∑ k ∈ insert m (natBitSupport j), 2 ^ k := by
        rw [natBitSupport_xor, natBitSupport_two_pow, hsd]
    _ = j + 2 ^ m := by rw [Finset.sum_insert hm_not, sum_two_pow_natBitSupport, add_comm]

private lemma sum_range_two_pow_add_one' (m : ℕ) : (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ _ ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma natBinDigit_natHighBit_of_pos {n : ℕ} (hn : 0 < n) :
    natBinDigit n (natHighBit n) = 1 := by
  have hle := two_pow_natHighBit_le hn
  have hlt : n < 2 * 2 ^ natHighBit n := by rw [← pow_succ']; exact lt_two_pow_natHighBit_succ n
  have hp := Nat.two_pow_pos (natHighBit n)
  have h1 : 1 ≤ n / 2 ^ natHighBit n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have h2 : n / 2 ^ natHighBit n < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  rw [natBinDigit_def, show n / 2 ^ natHighBit n = 1 by omega]

/-- The $n$-th Walsh–Paley character $w_n(x) = \prod_{k \in \mathrm{natBitSupport}(n)} r_k(x)$. -/
def walshPaley (n : ℕ) (x : CantorGroup) : ℝ := ∏ k ∈ natBitSupport n, walshRademacher k x

/-- Definitional formula for `walshPaley`. -/
theorem walshPaley_def (n : ℕ) (x : CantorGroup) :
    walshPaley n x = ∏ k ∈ natBitSupport n, walshRademacher k x := by rfl

/-- Finite binary-digit product representation of `walshPaley n x` up to `natHighBit n`. -/
theorem walshPaley_eq_prod_range (n : ℕ) (x : CantorGroup) :
    walshPaley n x =
      ∏ k ∈ Finset.range (natHighBit n + 1), walshRademacher k x ^ natBinDigit n k := by
  rw [walshPaley_def, natBitSupport_def, Finset.prod_filter]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rcases natBinDigit_eq_zero_or_one n k with h | h <;> simp [h]

/-- For $n < 2^m$, `walshPaley n x` equals $\prod_{k < m} r_k(x)^{\varepsilon_k(n)}$. -/
theorem walshPaley_eq_prod_range_of_lt {n m : ℕ} (h : n < 2 ^ m) (x : CantorGroup) :
    walshPaley n x = ∏ k ∈ Finset.range m, walshRademacher k x ^ natBinDigit n k := by
  have hfilt : natBitSupport n = (Finset.range m).filter (fun k ↦ natBinDigit n k = 1) := by
    ext k; simp only [Finset.mem_filter, mem_natBitSupport, Finset.mem_range]
    exact ⟨fun hk ↦ ⟨by_contra fun hmk ↦ zero_ne_one (natBinDigit_eq_zero_of_lt
      (lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos (not_lt.mp hmk))) ▸ hk), hk⟩, fun hk ↦ hk.2⟩
  rw [walshPaley_def, hfilt, Finset.prod_filter]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rcases natBinDigit_eq_zero_or_one n k with hd | hd <;> simp [hd]

/-- Sign-power representation $w_n(x) = (-1)^{\sum_{k=0}^{|n|} \varepsilon_k(n) x_k}$. -/
theorem walshPaley_eq_neg_one_pow (n : ℕ) (x : CantorGroup) :
    walshPaley n x =
      (-1 : ℝ) ^ (∑ k ∈ Finset.range (natHighBit n + 1), natBinDigit n k * (x k).val) := by
  rw [walshPaley_eq_prod_range, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [walshRademacher_eq_neg_one_pow, ← pow_mul, mul_comm]

/-- The $0$-th Walsh–Paley character is identically $1$. -/
@[simp, grind =] theorem walshPaley_zero (x : CantorGroup) : walshPaley 0 x = 1 := by
  simp [walshPaley_def]

/-- The $2^k$-th Walsh–Paley character equals `walshRademacher k`. -/
@[simp, grind =] theorem walshPaley_two_pow (k : ℕ) (x : CantorGroup) :
    walshPaley (2 ^ k) x = walshRademacher k x := by simp [walshPaley_def, natBitSupport_two_pow]

/-- Decomposition of $w_n(x)$ ($n > 0$) into $r_{|n|}(x)$ times the lower-bit sign power. -/
theorem walshPaley_eq_rademacher_mul_low {n : ℕ} (hn : 0 < n) (x : CantorGroup) :
    walshPaley n x = walshRademacher (natHighBit n) x *
        (-1 : ℝ) ^ (∑ k ∈ Finset.range (natHighBit n), natBinDigit n k * (x k).val) := by
  rw [walshPaley_eq_prod_range, Finset.prod_range_succ, natBinDigit_natHighBit_of_pos hn, pow_one,
    mul_comm, ← Finset.prod_pow_eq_pow_sum]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun k _ ↦ by
    rw [walshRademacher_eq_neg_one_pow, ← pow_mul, mul_comm])

/-- Every Walsh–Paley character evaluates to $1$ at $0 \in G$. -/
@[simp, grind =] theorem walshPaley_at_zero (n : ℕ) : walshPaley n 0 = 1 := by simp [walshPaley_def]

/-- Every Walsh–Paley character has pointwise absolute value $1$. -/
@[simp, grind =] theorem abs_walshPaley (n : ℕ) (x : CantorGroup) : |walshPaley n x| = 1 := by
  rw [walshPaley_def, Finset.abs_prod]; exact Finset.prod_eq_one fun k _ ↦ abs_walshRademacher k x

/-- Every Walsh–Paley character squares to $1$ everywhere on $G$. -/
@[simp, grind =] theorem walshPaley_sq (n : ℕ) (x : CantorGroup) : walshPaley n x ^ 2 = 1 := by
  rw [← sq_abs, abs_walshPaley, one_pow]

/-- Pointwise self-product identity $w_n(x) w_n(x) = 1$. -/
@[simp, grind =] theorem walshPaley_mul_self (n : ℕ) (x : CantorGroup) :
    walshPaley n x * walshPaley n x = 1 := by rw [← sq, walshPaley_sq]

/-- Group character homomorphism identity $w_n(x + y) = w_n(x) w_n(y)$ on `CantorGroup`. -/
theorem walshPaley_add (n : ℕ) (x y : CantorGroup) :
    walshPaley n (x + y) = walshPaley n x * walshPaley n y := by
  rw [walshPaley_def, walshPaley_def, walshPaley_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ walshRademacher_add k x y

/-- Paley multiplication law: $w_m(x) w_n(x) = w_{m \oplus n}(x)$, where `^^^` is bitwise XOR. -/
theorem walshPaley_mul (m n : ℕ) (x : CantorGroup) :
    walshPaley m x * walshPaley n x = walshPaley (m ^^^ n) x := by
  let U := max m (max n (m ^^^ n))
  have hpow : ∀ a ≤ U, a < 2 ^ (U + 1) := fun a ha ↦
    lt_of_le_of_lt (le_trans ha (Nat.le_succ _)) Nat.lt_two_pow_self
  rw [walshPaley_eq_prod_range_of_lt (hpow m (le_max_left _ _)),
    walshPaley_eq_prod_range_of_lt (hpow n (le_trans (le_max_left _ _) (le_max_right _ _))),
    walshPaley_eq_prod_range_of_lt
      (hpow (m ^^^ n) (le_trans (le_max_right _ _) (le_max_right _ _))),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hxor := Nat.testBit_xor m n k
  have hm := @testBit_eq_true_iff_natBinDigit m k
  have hn := @testBit_eq_true_iff_natBinDigit n k
  have hmn := @testBit_eq_true_iff_natBinDigit (m ^^^ n) k
  rcases natBinDigit_eq_zero_or_one m k with dm | dm <;>
    rcases natBinDigit_eq_zero_or_one n k with dn | dn <;>
    rcases natBinDigit_eq_zero_or_one (m ^^^ n) k with dmn | dmn
  all_goals simp only [dm, dn, dmn, pow_zero, pow_one, mul_one, one_mul, walshRademacher_mul_self]
  all_goals simp_all

/-- Every Walsh–Paley character $w_n$ with $n < 2^m$ is constant on each cylinder $I_m(x)$. -/
theorem walshPaley_const_on_dyadicCylinder {n m : ℕ} (h : n < 2 ^ m) {x y : CantorGroup}
    (hy : y ∈ dyadicCylinder m x) : walshPaley n y = walshPaley n x := by
  rw [walshPaley_eq_prod_range_of_lt h, walshPaley_eq_prod_range_of_lt h]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [walshRademacher_def, walshRademacher_def,
    mem_dyadicCylinder.mp hy k (Finset.mem_range.mp hk)]

/-- Every Walsh–Paley character $w_n : G \to \mathbb{R}$ is continuous on `CantorGroup`. -/
@[fun_prop] theorem continuous_walshPaley (n : ℕ) : Continuous (walshPaley n) :=
  continuous_finsetProd _ fun k _ ↦ continuous_walshRademacher k

/-- Every Walsh–Paley character $w_n : G \to \mathbb{R}$ is measurable on `CantorGroup`. -/
@[fun_prop] theorem measurable_walshPaley (n : ℕ) : Measurable (walshPaley n) :=
  Finset.measurable_prod _ fun k _ ↦ measurable_walshRademacher k

/-- Every Walsh–Paley character $w_n$ belongs to $L^p(G, \mu)$ for all $p \in [0, \infty]$. -/
theorem memLp_walshPaley (n : ℕ) (p : ℝ≥0∞) : MemLp (walshPaley n) p cantorMeasure :=
  MemLp.of_bound (measurable_walshPaley n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

/-- Every Walsh–Paley character $w_n$ is Bochner integrable under `cantorMeasure`. -/
theorem integrable_walshPaley (n : ℕ) : Integrable (walshPaley n) cantorMeasure :=
  Integrable.of_bound (measurable_walshPaley n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

/-- Haar integral of a Walsh–Paley character: $\int_G w_n \, d\mu = \delta_{n, 0}$. -/
theorem integral_walshPaley (n : ℕ) :
    ∫ x, walshPaley n x ∂cantorMeasure = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · let k₀ := natHighBit n
    have hk₀_mem : k₀ ∈ natBitSupport n :=
      mem_natBitSupport.mpr (natBinDigit_natHighBit_of_pos (Nat.pos_of_ne_zero hn))
    have heval : walshPaley n (cantorBitVec k₀) = -1 := by
      rw [walshPaley_def, ← Finset.mul_prod_erase _ _ hk₀_mem, walshRademacher_cantorBitVec_self,
        Finset.prod_eq_one (fun k hk ↦
          walshRademacher_cantorBitVec_of_ne (Finset.ne_of_mem_erase hk)), mul_one]
    have hshift := integral_add_left_cantorMeasure (cantorBitVec k₀) (walshPaley n)
    have hneg : ∫ x, walshPaley n (cantorBitVec k₀ + x) ∂cantorMeasure =
        -(∫ x, walshPaley n x ∂cantorMeasure) := by
      simp_rw [walshPaley_add, heval, neg_one_mul]; exact integral_neg (walshPaley n)
    linarith

/-- Orthonormality integral $\int_G w_m(x) w_n(x) \, d\mu(x) = \delta_{m, n}$ on `CantorGroup`. -/
theorem integral_walshPaley_mul (m n : ℕ) :
    ∫ x, walshPaley m x * walshPaley n x ∂cantorMeasure = if m = n then 1 else 0 := by
  simp_rw [walshPaley_mul, integral_walshPaley, xor_eq_zero_iff']

private lemma sum_range_two_pow_prod_natBinDigit (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ Finset.range m, f j ^ natBinDigit k j =
      ∏ j ∈ Finset.range m, (1 + f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, Finset.prod_range_succ, ← ih, mul_add,
      mul_one, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [Finset.prod_range_succ, natBinDigit_eq_zero_of_lt (Finset.mem_range.mp hk), pow_zero,
        mul_one]
    · have hkm : k < 2 ^ m := Finset.mem_range.mp hk
      have hd_top : natBinDigit (2 ^ m + k) m = 1 := by
        rw [natBinDigit_def, Nat.add_div_left _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hkm]
      rw [Finset.prod_range_succ, hd_top, pow_one]
      refine congrArg (· * _) (Finset.prod_congr rfl fun j hj ↦ ?_)
      have hjj : j < m := Finset.mem_range.mp hj
      have hpow : 2 ^ m = 2 ^ j * (2 ^ (m - 1 - j) * 2) := by
        rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
      rw [natBinDigit_def, natBinDigit_def, hpow, Nat.mul_add_div (Nat.two_pow_pos j),
        show (2 ^ (m - 1 - j) * 2 + k / 2 ^ j) % 2 = (k / 2 ^ j) % 2 by omega]

private lemma prod_one_add_walshRademacher (m : ℕ) (z : CantorGroup) :
    ∏ j ∈ Finset.range m, (1 + walshRademacher j z) =
      if z ∈ originDyadicCylinder m then (2 : ℝ) ^ m else 0 := by
  by_cases hz : z ∈ originDyadicCylinder m
  · simp only [hz, ↓reduceIte]
    have htwo : ∀ j ∈ Finset.range m, (1 : ℝ) + walshRademacher j z = 2 := fun j hj ↦ by
      rw [walshRademacher_def, mem_originDyadicCylinder.mp hz j (Finset.mem_range.mp hj)]; norm_num
    rw [Finset.prod_congr rfl htwo, Finset.prod_const, Finset.card_range]
  · simp only [hz, ↓reduceIte]; rw [mem_originDyadicCylinder] at hz; push Not at hz
    obtain ⟨j, hjm, hjz⟩ := hz; refine Finset.prod_eq_zero (Finset.mem_range.mpr hjm) ?_
    rw [walshRademacher_def]; simp only [hjz, ↓reduceIte]; ring

/-- Discrete Walsh–Paley inversion for dyadic cylinder indicators. -/
theorem indicator_dyadicCylinder_eq_sum_walshPaley (m : ℕ) (y x : CantorGroup) :
    (dyadicCylinder m y).indicator (1 : CantorGroup → ℝ) x =
      (2⁻¹ : ℝ) ^ m * ∑ k ∈ Finset.range (2 ^ m), walshPaley k y * walshPaley k x := by
  have hsum : ∑ k ∈ Finset.range (2 ^ m), walshPaley k y * walshPaley k x =
      ∏ j ∈ Finset.range m, (1 + walshRademacher j (y + x)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ (walshPaley_add k y x).symm,
      Finset.sum_congr rfl fun k hk ↦
        walshPaley_eq_prod_range_of_lt (Finset.mem_range.mp hk) (y + x),
      sum_range_two_pow_prod_natBinDigit]
  have hmem : y + x ∈ originDyadicCylinder m ↔ x ∈ dyadicCylinder m y := by
    rw [originDyadicCylinder_def, ← Set.mem_preimage, preimage_add_left_dyadicCylinder, add_zero]
  rw [hsum, prod_one_add_walshRademacher]
  by_cases hx : x ∈ dyadicCylinder m y
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, hmem.mpr hx, ↓reduceIte, inv_pow]
    exact (inv_mul_cancel₀ (pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0))).symm
  · simp [hx, mt hmem.mp hx]

/-- The $n$-th Walsh–Paley character viewed as an element of $L^2(G, \mu)$. -/
noncomputable def walshPaleyL2 (n : ℕ) : Lp ℝ 2 cantorMeasure :=
  (memLp_walshPaley n 2).toLp (walshPaley n)

/-- Definitional formula for `walshPaleyL2`. -/
theorem walshPaleyL2_def (n : ℕ) : walshPaleyL2 n = (memLp_walshPaley n 2).toLp (walshPaley n) := by
  rfl

/-- Almost-everywhere evaluation of `walshPaleyL2 n` agrees with `walshPaley n`. -/
theorem coeFn_walshPaleyL2 (n : ℕ) :
    (⇑(walshPaleyL2 n) : CantorGroup → ℝ) =ᵐ[cantorMeasure] walshPaley n :=
  (memLp_walshPaley n 2).coeFn_toLp

/-- $L^2(G, \mu)$ inner product of Walsh–Paley characters. -/
theorem inner_walshPaleyL2 (m n : ℕ) :
    ⟪walshPaleyL2 m, walshPaleyL2 n⟫_ℝ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪walshPaleyL2 m x, walshPaleyL2 n x⟫_ℝ) =ᵐ[cantorMeasure]
      (fun x ↦ walshPaley m x * walshPaley n x) := by
    filter_upwards [coeFn_walshPaleyL2 m, coeFn_walshPaleyL2 n] with x hm hn
    simp only [hm, hn, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hcongr, integral_walshPaley_mul]

/-- The Walsh–Paley system `(walshPaleyL2 n)_{n ∈ ℕ}` is orthonormal in $L^2(G, \mu)$. -/
theorem orthonormal_walshPaleyL2 : Orthonormal ℝ walshPaleyL2 :=
  orthonormal_iff_ite.mpr inner_walshPaleyL2

private lemma isPiSystem_dyadicCylinders :
    IsPiSystem {s : Set CantorGroup | ∃ m y, s = dyadicCylinder m y} := by
  rintro _ ⟨m₁, y₁, rfl⟩ _ ⟨m₂, y₂, rfl⟩ ⟨z, hz₁, hz₂⟩; refine ⟨max m₁ m₂, z, ?_⟩
  rcases le_total m₁ m₂ with hle | hle
  · rw [max_eq_right hle, dyadicCylinder_eq_of_mem hz₂, Set.inter_eq_right,
      ← dyadicCylinder_eq_of_mem hz₁, ← dyadicCylinder_eq_of_mem hz₂]
    exact dyadicCylinder_anti z hle
  · rw [max_eq_left hle, dyadicCylinder_eq_of_mem hz₁, Set.inter_eq_left,
      ← dyadicCylinder_eq_of_mem hz₁, ← dyadicCylinder_eq_of_mem hz₂]
    exact dyadicCylinder_anti z hle

private lemma generateFrom_dyadicCylinders :
    (inferInstance : MeasurableSpace CantorGroup) =
      MeasurableSpace.generateFrom {s : Set CantorGroup | ∃ m y, s = dyadicCylinder m y} := by
  classical
  let C : Set (Set CantorGroup) := {s | ∃ m y, s = dyadicCylinder m y}
  refine le_antisymm (iSup_le fun k s hs ↦ ?_)
    (MeasurableSpace.generateFrom_le fun _ ⟨m, y, hm⟩ ↦ hm ▸ measurableSet_dyadicCylinder m y)
  obtain ⟨A, -, rfl⟩ := hs
  have hsingleton : ∀ a : ZMod 2,
      MeasurableSet[MeasurableSpace.generateFrom C] ((fun x : CantorGroup ↦ x k) ⁻¹' {a}) := by
    intro a
    let extPfx : (Fin k → ZMod 2) → CantorGroup := fun p j ↦ if hj : j < k then p ⟨j, hj⟩ else a
    have hunion : (fun x : CantorGroup ↦ x k) ⁻¹' {a} =
        ⋃ p : Fin k → ZMod 2, dyadicCylinder (k + 1) (extPfx p) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, mem_dyadicCylinder]
      refine ⟨fun hxk ↦ ⟨fun i ↦ x i.val, fun j hj ↦ ?_⟩,
        fun ⟨p, hp⟩ ↦ by simpa [extPfx] using hp k (Nat.lt_succ_self k)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl <;> simp [extPfx, *]
    rw [hunion]
    exact MeasurableSet.iUnion fun p ↦
      MeasurableSpace.measurableSet_generateFrom ⟨k + 1, extPfx p, rfl⟩
  have hA : A = (if (0 : ZMod 2) ∈ A then {0} else ∅) ∪ (if (1 : ZMod 2) ∈ A then {1} else ∅) := by
    ext a; rcases zmod2_eq_zero_or_one' a with rfl | rfl <;>
      by_cases h0 : (0 : ZMod 2) ∈ A <;> by_cases h1 : (1 : ZMod 2) ∈ A <;> simp [h0, h1]
  rw [hA, Set.preimage_union]
  exact MeasurableSet.union (by split_ifs <;> simp [hsingleton 0])
    (by split_ifs <;> simp [hsingleton 1])

private lemma ae_eq_zero_of_forall_setIntegral_dyadicCylinder_eq_zero {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure)
    (hzero : ∀ m y, ∫ x in dyadicCylinder m y, f x ∂cantorMeasure = 0) :
    f =ᵐ[cantorMeasure] 0 := by
  have huniv : ∫ x, f x ∂cantorMeasure = 0 := by simpa [dyadicCylinder_zero] using hzero 0 0
  have hall : ∀ s : Set CantorGroup, MeasurableSet s → ∫ x in s, f x ∂cantorMeasure = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      generateFrom_dyadicCylinders isPiSystem_dyadicCylinders with
    | empty => simp
    | basic _ hs => rcases hs with ⟨m, y, rfl⟩; exact hzero m y
    | compl _ ht iht => linarith [integral_add_compl ht hf]
    | iUnion _ hg_disj hg_meas ihg =>
      rw [integral_iUnion hg_meas hg_disj hf.integrableOn]; simp [ihg]
  exact hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs

/-- Completeness of the Walsh–Paley system in $L^2(G, \mu)$. -/
theorem orthogonal_span_range_walshPaleyL2_eq_bot :
    (Submodule.span ℝ (Set.range walshPaleyL2)).orthogonal = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hint_f : Integrable f cantorMeasure := (Lp.memLp f).integrable one_le_two
  have horth_fun : ∀ k : ℕ, ∫ x, walshPaley k x * f x ∂cantorMeasure = 0 := fun k ↦ by
    have hinner : ⟪walshPaleyL2 k, f⟫_ℝ = 0 := hf (walshPaleyL2 k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [L2.inner_def] at hinner; rw [← hinner]; refine integral_congr_ae ?_
    filter_upwards [coeFn_walshPaleyL2 k] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hcyl : ∀ m y, ∫ x in dyadicCylinder m y, f x ∂cantorMeasure = 0 := fun m y ↦ by
    rw [← integral_indicator (measurableSet_dyadicCylinder m y)]
    have hpt : (dyadicCylinder m y).indicator (fun x ↦ (f : CantorGroup → ℝ) x) = fun x ↦
        (2⁻¹ : ℝ) ^ m * ∑ k ∈ Finset.range (2 ^ m), walshPaley k y * (walshPaley k x * f x) := by
      ext x
      have hind : (dyadicCylinder m y).indicator (fun x ↦ (f : CantorGroup → ℝ) x) x =
          (dyadicCylinder m y).indicator (1 : CantorGroup → ℝ) x * f x := by
        by_cases hx : x ∈ dyadicCylinder m y <;> simp [hx]
      rw [hind, indicator_dyadicCylinder_eq_sum_walshPaley, mul_assoc, Finset.sum_mul]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _)
    rw [hpt, integral_const_mul, integral_finsetSum]
    · simp_rw [integral_const_mul, horth_fun, mul_zero, Finset.sum_const_zero, mul_zero]
    · intro k _
      refine ((L2.integrable_inner (𝕜 := ℝ) (walshPaleyL2 k) f).congr ?_).const_mul _
      filter_upwards [coeFn_walshPaleyL2 k] with x hx
      simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [Lp.ext_iff]
  exact (ae_eq_zero_of_forall_setIntegral_dyadicCylinder_eq_zero hint_f hcyl).trans
    (Lp.coeFn_zero ℝ 2 cantorMeasure).symm

/-- Complete orthonormal Hilbert basis of $L^2(G, \mu)$ formed by the Walsh–Paley system. -/
noncomputable def walshPaleyHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 cantorMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_walshPaleyL2
    orthogonal_span_range_walshPaleyL2_eq_bot

/-- Coercion of `walshPaleyHilbertBasis` recovers `walshPaleyL2`. -/
@[simp, grind =] theorem coe_walshPaleyHilbertBasis : ⇑walshPaleyHilbertBasis = walshPaleyL2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_walshPaleyL2
    orthogonal_span_range_walshPaleyL2_eq_bot

/-! ### 2. Walsh–Fourier Coefficients, Partial Sums, Fejér Means, and Kernels -/

/-- The $n$-th Walsh–Dirichlet kernel $D_n(x) = \sum_{k=0}^{n-1} w_k(x)$ ($D_0 = 0$). -/
noncomputable def walshDirichletKernel (n : ℕ) (x : CantorGroup) : ℝ :=
  ∑ k ∈ Finset.range n, walshPaley k x

/-- The $n$-th Walsh–Fejér kernel $K_n(x) = n^{-1} \sum_{k=1}^n D_k(x)$ ($K_0 = 0$). -/
noncomputable def walshFejerKernel (n : ℕ) (x : CantorGroup) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, walshDirichletKernel k x

/-- The $k$-th Walsh–Fourier coefficient $\widehat{f}(k) = \int_G f(x) w_k(x) \, d\mu(x)$. -/
noncomputable def walshFourierCoeff (f : CantorGroup → ℝ) (k : ℕ) : ℝ :=
  ∫ x, f x * walshPaley k x ∂cantorMeasure

/-- The $n$-th Walsh–Fourier partial sum $(S_n f)(x) = \sum_{k=0}^{n-1} \widehat{f}(k) w_k(x)$. -/
noncomputable def walshPartialSum (n : ℕ) (f : CantorGroup → ℝ) (x : CantorGroup) : ℝ :=
  ∑ k ∈ Finset.range n, walshFourierCoeff f k * walshPaley k x

/-- The $n$-th Walsh–Fejér (Cesàro) mean $(\sigma_n f)(x) = n^{-1} \sum_{k=1}^n (S_k f)(x)$. -/
noncomputable def walshFejerMean (n : ℕ) (f : CantorGroup → ℝ) (x : CantorGroup) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, walshPartialSum k f x

/-- Definitional formula for `walshDirichletKernel`. -/
theorem walshDirichletKernel_def (n : ℕ) (x : CantorGroup) :
    walshDirichletKernel n x = ∑ k ∈ Finset.range n, walshPaley k x := by rfl

/-- Definitional formula for `walshFejerKernel`. -/
theorem walshFejerKernel_def (n : ℕ) (x : CantorGroup) :
    walshFejerKernel n x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, walshDirichletKernel k x := by rfl

/-- Definitional formula for `walshFourierCoeff`. -/
theorem walshFourierCoeff_def (f : CantorGroup → ℝ) (k : ℕ) :
    walshFourierCoeff f k = ∫ x, f x * walshPaley k x ∂cantorMeasure := by rfl

/-- Definitional formula for `walshPartialSum`. -/
theorem walshPartialSum_def (n : ℕ) (f : CantorGroup → ℝ) (x : CantorGroup) :
    walshPartialSum n f x = ∑ k ∈ Finset.range n, walshFourierCoeff f k * walshPaley k x := by rfl

/-- Definitional formula for `walshFejerMean`. -/
theorem walshFejerMean_def (n : ℕ) (f : CantorGroup → ℝ) (x : CantorGroup) :
    walshFejerMean n f x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, walshPartialSum k f x := by rfl

/-- The $0$-th Walsh–Dirichlet kernel vanishes everywhere. -/
@[simp, grind =] theorem walshDirichletKernel_zero (x : CantorGroup) :
    walshDirichletKernel 0 x = 0 := by simp [walshDirichletKernel_def]

/-- The $0$-th Walsh–Fejér kernel vanishes everywhere. -/
@[simp, grind =] theorem walshFejerKernel_zero (x : CantorGroup) : walshFejerKernel 0 x = 0 := by
  simp [walshFejerKernel_def]

/-- The $0$-th Walsh–Fourier partial sum vanishes everywhere. -/
@[simp, grind =] theorem walshPartialSum_zero (f : CantorGroup → ℝ) (x : CantorGroup) :
    walshPartialSum 0 f x = 0 := by simp [walshPartialSum_def]

/-- The $0$-th Walsh–Fejér mean vanishes everywhere. -/
@[simp, grind =] theorem walshFejerMean_zero (f : CantorGroup → ℝ) (x : CantorGroup) :
    walshFejerMean 0 f x = 0 := by simp [walshFejerMean_def]

/-- The $1$-st Walsh–Dirichlet kernel is identically $1$. -/
@[simp, grind =] theorem walshDirichletKernel_one (x : CantorGroup) :
    walshDirichletKernel 1 x = 1 := by simp [walshDirichletKernel_def]

/-- The $1$-st Walsh–Fejér kernel is identically $1$. -/
@[simp, grind =] theorem walshFejerKernel_one (x : CantorGroup) : walshFejerKernel 1 x = 1 := by
  simp [walshFejerKernel_def]

/-- Evaluating `walshDirichletKernel n` at $0 \in G$ yields $n$. -/
@[simp, grind =] theorem walshDirichletKernel_at_zero (n : ℕ) : walshDirichletKernel n 0 = n := by
  simp [walshDirichletKernel_def]

/-- Product identity $(n : \mathbb{R}) \cdot K_n(x) = \sum_{k=1}^n D_k(x)$ for all $n$. -/
theorem mul_walshFejerKernel (n : ℕ) (x : CantorGroup) :
    (n : ℝ) * walshFejerKernel n x = ∑ k ∈ Finset.Icc 1 n, walshDirichletKernel k x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [walshFejerKernel_def, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]

private lemma cesaro_sum_Icc_range (n : ℕ) (a : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range j, a k =
      ∑ k ∈ Finset.range n, (1 - (k : ℝ) / n) * a k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.range j, a k =
        ∑ k ∈ Finset.range m, ((m - k : ℕ) : ℝ) * a k := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, Finset.sum_range_succ,
          Nat.add_sub_cancel_left, Nat.cast_one, one_mul, add_right_comm, ← Finset.sum_add_distrib]
        exact congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.mp hk
          rw [show m + 1 - k = (m - k) + 1 by omega]; push_cast; ring)
    rw [hsum n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (Finset.mem_range.mp hk).le, ← mul_assoc]
    exact congrArg (· * _) (by field_simp [hn_ne])

/-- Cesàro weight expansion $K_n(x) = \sum_{k=0}^{n-1} (1 - k / n) w_k(x)$. -/
theorem walshFejerKernel_eq_sum_range (n : ℕ) (x : CantorGroup) :
    walshFejerKernel n x = ∑ k ∈ Finset.range n, (1 - (k : ℝ) / n) * walshPaley k x := by
  rw [walshFejerKernel_def]; simp_rw [walshDirichletKernel_def]
  exact cesaro_sum_Icc_range n (fun k ↦ walshPaley k x)

/-- Cesàro expansion $(\sigma_n f)(x) = \sum_{k=0}^{n-1} (1 - k / n) \widehat{f}(k) w_k(x)$. -/
theorem walshFejerMean_eq_sum_range (n : ℕ) (f : CantorGroup → ℝ) (x : CantorGroup) :
    walshFejerMean n f x =
      ∑ k ∈ Finset.range n, (1 - (k : ℝ) / n) * walshFourierCoeff f k * walshPaley k x := by
  rw [walshFejerMean_def]
  simp_rw [walshPartialSum_def, cesaro_sum_Icc_range n (fun k ↦ walshFourierCoeff f k * _),
    mul_assoc]

/-- Continuity of `walshDirichletKernel n` on `CantorGroup`. -/
@[fun_prop] theorem continuous_walshDirichletKernel (n : ℕ) : Continuous (walshDirichletKernel n) :=
  continuous_finsetSum _ fun k _ ↦ continuous_walshPaley k

/-- Measurability of `walshDirichletKernel n` on `CantorGroup`. -/
@[fun_prop] theorem measurable_walshDirichletKernel (n : ℕ) : Measurable (walshDirichletKernel n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_walshPaley k

/-- Bochner integrability of `walshDirichletKernel n` under `cantorMeasure`. -/
theorem integrable_walshDirichletKernel (n : ℕ) :
    Integrable (walshDirichletKernel n) cantorMeasure :=
  integrable_finsetSum _ fun k _ ↦ integrable_walshPaley k

/-- Continuity of `walshFejerKernel n` on `CantorGroup`. -/
@[fun_prop] theorem continuous_walshFejerKernel (n : ℕ) : Continuous (walshFejerKernel n) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_walshDirichletKernel k)

/-- Measurability of `walshFejerKernel n` on `CantorGroup`. -/
@[fun_prop] theorem measurable_walshFejerKernel (n : ℕ) : Measurable (walshFejerKernel n) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_walshDirichletKernel k)

/-- Bochner integrability of `walshFejerKernel n` under `cantorMeasure`. -/
theorem integrable_walshFejerKernel (n : ℕ) : Integrable (walshFejerKernel n) cantorMeasure :=
  (integrable_finsetSum _ fun k _ ↦ integrable_walshDirichletKernel k).const_mul _

/-- Continuity of `walshPartialSum n f` on `CantorGroup`. -/
@[fun_prop] theorem continuous_walshPartialSum (n : ℕ) (f : CantorGroup → ℝ) :
    Continuous (walshPartialSum n f) :=
  continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_walshPaley k)

/-- Measurability of `walshPartialSum n f` on `CantorGroup`. -/
@[fun_prop] theorem measurable_walshPartialSum (n : ℕ) (f : CantorGroup → ℝ) :
    Measurable (walshPartialSum n f) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_walshPaley k)

/-- Bochner integrability of `walshPartialSum n f` under `cantorMeasure`. -/
theorem integrable_walshPartialSum (n : ℕ) (f : CantorGroup → ℝ) :
    Integrable (walshPartialSum n f) cantorMeasure :=
  integrable_finsetSum _ fun k _ ↦ (integrable_walshPaley k).const_mul _

/-- Continuity of `walshFejerMean n f` on `CantorGroup`. -/
@[fun_prop] theorem continuous_walshFejerMean (n : ℕ) (f : CantorGroup → ℝ) :
    Continuous (walshFejerMean n f) :=
  continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_walshPartialSum k f)

/-- Measurability of `walshFejerMean n f` on `CantorGroup`. -/
@[fun_prop] theorem measurable_walshFejerMean (n : ℕ) (f : CantorGroup → ℝ) :
    Measurable (walshFejerMean n f) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_walshPartialSum k f)

/-- Bochner integrability of `walshFejerMean n f` under `cantorMeasure`. -/
theorem integrable_walshFejerMean (n : ℕ) (f : CantorGroup → ℝ) :
    Integrable (walshFejerMean n f) cantorMeasure :=
  (integrable_finsetSum _ fun k _ ↦ integrable_walshPartialSum k f).const_mul _

/-- Every positive-index Walsh–Dirichlet kernel integrates to $1$ over `cantorMeasure`. -/
theorem integral_walshDirichletKernel {n : ℕ} (hn : 0 < n) :
    ∫ x, walshDirichletKernel n x ∂cantorMeasure = 1 := by
  have hunion : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [show walshDirichletKernel n = fun x ↦ ∑ k ∈ Finset.range n, walshPaley k x from rfl,
    integral_finsetSum _ (fun k _ ↦ integrable_walshPaley k), hunion,
    Finset.sum_insert (by simp), integral_walshPaley 0]
  have hrest : ∑ k ∈ Finset.Ico 1 n, ∫ x, walshPaley k x ∂cantorMeasure = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      rw [integral_walshPaley]; simp [hk0]
  simp [hrest]

/-- Every positive-index Walsh–Fejér kernel integrates to $1$ over `cantorMeasure`. -/
theorem integral_walshFejerKernel {n : ℕ} (hn : 0 < n) :
    ∫ x, walshFejerKernel n x ∂cantorMeasure = 1 := by
  rw [show walshFejerKernel n =
      fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, walshDirichletKernel k x from rfl,
    integral_const_mul, integral_finsetSum _ (fun k _ ↦ integrable_walshDirichletKernel k),
    Finset.sum_congr rfl (fun k hk ↦ integral_walshDirichletKernel (Finset.mem_Icc.mp hk).1)]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

private lemma integrable_mul_walshPaley {f : CantorGroup → ℝ} (hf : Integrable f cantorMeasure)
    (k : ℕ) : Integrable (fun x ↦ f x * walshPaley k x) cantorMeasure :=
  Integrable.mono' hf.norm
    (hf.aestronglyMeasurable.mul (measurable_walshPaley k).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])

/-- Uniform $L^1$ bound $|\widehat{f}(k)| \le \int_G |f| \, d\mu$ for $f \in L^1(G)$. -/
theorem abs_walshFourierCoeff_le {f : CantorGroup → ℝ} (hf : Integrable f cantorMeasure) (k : ℕ) :
    |walshFourierCoeff f k| ≤ ∫ x, |f x| ∂cantorMeasure := by
  rw [walshFourierCoeff_def, abs_le]
  refine ⟨?_, integral_mono (integrable_mul_walshPaley hf k) hf.abs fun x ↦ by
    simpa [abs_mul] using le_abs_self (f x * walshPaley k x)⟩
  rw [← integral_neg]
  exact integral_mono hf.abs.neg (integrable_mul_walshPaley hf k) fun x ↦ by
    simpa [abs_mul] using neg_abs_le (f x * walshPaley k x)

/-- Group convolution formula $(S_n f)(x) = \int_G f(t) D_n(x + t) \, d\mu(t)$ ($f \in L^1(G)$). -/
theorem walshPartialSum_eq_integral_dirichlet (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    walshPartialSum n f x = ∫ t, f t * walshDirichletKernel n (x + t) ∂cantorMeasure := by
  rw [walshPartialSum_def]
  have hint : ∀ k : ℕ, Integrable (fun t ↦ f t * walshPaley k (x + t)) cantorMeasure := fun k ↦
    ((integrable_mul_walshPaley hf k).mul_const (walshPaley k x)).congr
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [walshPaley_add, mul_assoc, mul_comm (walshPaley k t)])
  have hterm : ∀ k : ℕ, walshFourierCoeff f k * walshPaley k x =
      ∫ t, f t * walshPaley k (x + t) ∂cantorMeasure := fun k ↦ by
    rw [walshFourierCoeff_def, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [walshPaley_add, mul_assoc, mul_comm (walshPaley k t)])
  simp_rw [hterm, ← integral_finsetSum _ (fun k _ ↦ hint k), ← Finset.mul_sum,
    walshDirichletKernel_def]

/-- Translated group convolution formula $(S_n f)(x) = \int_G f(x + t) D_n(t) \, d\mu(t)$. -/
theorem walshPartialSum_eq_integral_add_dirichlet (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    walshPartialSum n f x = ∫ t, f (x + t) * walshDirichletKernel n t ∂cantorMeasure := by
  rw [walshPartialSum_eq_integral_dirichlet n hf x,
    ← integral_add_left_cantorMeasure x (fun t ↦ f t * walshDirichletKernel n (x + t))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [← add_assoc, CantorGroup.add_self_eq_zero, zero_add]

/-- Convolution formula $(\sigma_n f)(x) = \int_G f(t) K_n(x + t) \, d\mu(t)$ ($f \in L^1$). -/
theorem walshFejerMean_eq_integral_fejer (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    walshFejerMean n f x = ∫ t, f t * walshFejerKernel n (x + t) ∂cantorMeasure := by
  have hint_dir : ∀ k : ℕ,
      Integrable (fun t ↦ f t * walshDirichletKernel k (x + t)) cantorMeasure := fun k ↦ by
    simp_rw [walshDirichletKernel_def, Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ ↦
      ((integrable_mul_walshPaley hf j).mul_const (walshPaley j x)).congr
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only; rw [walshPaley_add, mul_assoc, mul_comm (walshPaley j t)])
  rw [walshFejerMean_def]
  simp_rw [walshPartialSum_eq_integral_dirichlet _ hf x,
    ← integral_finsetSum _ (fun k _ ↦ hint_dir k), ← integral_const_mul,
    ← Finset.mul_sum, walshFejerKernel_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; ring)

/-- Translated group convolution formula $(\sigma_n f)(x) = \int_G f(x + t) K_n(t) \, d\mu(t)$. -/
theorem walshFejerMean_eq_integral_add_fejer (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    walshFejerMean n f x = ∫ t, f (x + t) * walshFejerKernel n t ∂cantorMeasure := by
  rw [walshFejerMean_eq_integral_fejer n hf x,
    ← integral_add_left_cantorMeasure x (fun t ↦ f t * walshFejerKernel n (x + t))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [← add_assoc, CantorGroup.add_self_eq_zero, zero_add]

/-- Translation modulation $\widehat{f(\cdot + z)}(k) = w_k(z) \widehat{f}(k)$. -/
theorem walshFourierCoeff_comp_add (z : CantorGroup) (f : CantorGroup → ℝ) (k : ℕ) :
    walshFourierCoeff (fun t ↦ f (t + z)) k = walshPaley k z * walshFourierCoeff f k := by
  rw [walshFourierCoeff_def, walshFourierCoeff_def, ← integral_const_mul,
    ← integral_add_right_cantorMeasure z (fun t ↦ walshPaley k z * (f t * walshPaley k t))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  have hzz : walshPaley k z * walshPaley k (t + z) = walshPaley k t := by
    rw [walshPaley_add, mul_left_comm, walshPaley_mul_self, mul_one]
  calc f (t + z) * walshPaley k t
      = f (t + z) * (walshPaley k z * walshPaley k (t + z)) := by rw [hzz]
    _ = walshPaley k z * (f (t + z) * walshPaley k (t + z)) := by ring

/-- Translation commutation $(S_n(f(\cdot + z)))(x) = (S_n f)(x + z)$. -/
theorem walshPartialSum_comp_add (n : ℕ) (f : CantorGroup → ℝ) (z x : CantorGroup) :
    walshPartialSum n (fun t ↦ f (t + z)) x = walshPartialSum n f (x + z) := by
  simp only [walshPartialSum_def, walshFourierCoeff_comp_add, walshPaley_add]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Translation commutation $(\sigma_n(f(\cdot + z)))(x) = (\sigma_n f)(x + z)$. -/
theorem walshFejerMean_comp_add (n : ℕ) (f : CantorGroup → ℝ) (z x : CantorGroup) :
    walshFejerMean n (fun t ↦ f (t + z)) x = walshFejerMean n f (x + z) := by
  simp_rw [walshFejerMean_def, walshPartialSum_comp_add]

/-- Exact Walsh–Fourier coefficients of the Walsh–Paley character $w_m$. -/
@[simp, grind =] theorem walshFourierCoeff_walshPaley (m k : ℕ) :
    walshFourierCoeff (walshPaley m) k = if m = k then 1 else 0 := by
  rw [walshFourierCoeff_def, integral_walshPaley_mul]

/-- Exact Walsh–Fourier coefficients of a Walsh polynomial $\sum_{j \in s} c_j w_j$. -/
theorem walshFourierCoeff_sum_walshPaley (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    walshFourierCoeff (fun x ↦ ∑ j ∈ s, c j * walshPaley j x) k =
      if k ∈ s then c k else 0 := by
  rw [walshFourierCoeff_def]; simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum s (fun j _ ↦ by
    simp_rw [walshPaley_mul]; exact (integrable_walshPaley _).const_mul _)]
  simp_rw [integral_const_mul, integral_walshPaley_mul, mul_ite, mul_one, mul_zero]
  by_cases hks : k ∈ s
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (fun hk ↦ absurd hks hk)]; simp [hks]
  · simp only [hks, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k from fun hjk ↦ hks (hjk ▸ hj)]

/-- Exact Walsh–Fourier coefficients of a prefix Walsh polynomial $\sum_{j < m} c_j w_j$. -/
theorem walshFourierCoeff_sum_range_walshPaley (m : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    walshFourierCoeff (fun x ↦ ∑ j ∈ Finset.range m, c j * walshPaley j x) k =
      if k < m then c k else 0 := by
  rw [walshFourierCoeff_sum_walshPaley]; simp only [Finset.mem_range]

/-- Exact Walsh–Fourier coefficients of the Walsh–Dirichlet kernel $D_m$. -/
@[simp, grind =] theorem walshFourierCoeff_walshDirichletKernel (m k : ℕ) :
    walshFourierCoeff (walshDirichletKernel m) k = if k < m then 1 else 0 := by
  have hfn : walshDirichletKernel m = fun x ↦ ∑ j ∈ Finset.range m, (1 : ℝ) * walshPaley j x := by
    ext x; simp [walshDirichletKernel_def]
  rw [hfn, walshFourierCoeff_sum_range_walshPaley]

/-- Exact Walsh–Fourier coefficients of the Walsh–Fejér kernel $K_m$. -/
theorem walshFourierCoeff_walshFejerKernel (m k : ℕ) :
    walshFourierCoeff (walshFejerKernel m) k = if k < m then 1 - (k : ℝ) / m else 0 := by
  rw [funext (walshFejerKernel_eq_sum_range m), walshFourierCoeff_sum_range_walshPaley]

/-- Exact Walsh–Fourier coefficients of the partial sum $S_m f$. -/
@[simp, grind =] theorem walshFourierCoeff_walshPartialSum (m : ℕ) (f : CantorGroup → ℝ) (k : ℕ) :
    walshFourierCoeff (walshPartialSum m f) k = if k < m then walshFourierCoeff f k else 0 := by
  rw [show walshPartialSum m f =
    fun x ↦ ∑ j ∈ Finset.range m, walshFourierCoeff f j * walshPaley j x from rfl,
    walshFourierCoeff_sum_range_walshPaley]

/-- Exact Walsh–Fourier coefficients of the Fejér mean $\sigma_m f$. -/
theorem walshFourierCoeff_walshFejerMean (m : ℕ) (f : CantorGroup → ℝ) (k : ℕ) :
    walshFourierCoeff (walshFejerMean m f) k =
      if k < m then (1 - (k : ℝ) / m) * walshFourierCoeff f k else 0 := by
  rw [funext (walshFejerMean_eq_sum_range m f), walshFourierCoeff_sum_range_walshPaley]

/-- Projection composition law $S_n(S_m f) = S_{\min(n, m)} f$ for Walsh–Fourier partial sums. -/
@[simp, grind =] theorem walshPartialSum_walshPartialSum (n m : ℕ) (f : CantorGroup → ℝ)
    (x : CantorGroup) : walshPartialSum n (walshPartialSum m f) x = walshPartialSum (min n m) f x :=
  by
  rw [walshPartialSum_def, walshPartialSum_def]
  simp_rw [walshFourierCoeff_walshPartialSum, ite_mul, zero_mul, ← Finset.sum_filter]
  exact congrArg (Finset.sum · _) (by ext k; simp [lt_min_iff])

/-- For $m \le n$, $S_n(\sigma_m f) = \sigma_m f$. -/
theorem walshPartialSum_walshFejerMean_of_ge {n m : ℕ} (hmn : m ≤ n) (f : CantorGroup → ℝ)
    (x : CantorGroup) : walshPartialSum n (walshFejerMean m f) x = walshFejerMean m f x := by
  rw [walshPartialSum_def, walshFejerMean_eq_sum_range]
  simp_rw [walshFourierCoeff_walshFejerMean, ite_mul, zero_mul, ← Finset.sum_filter, mul_assoc]
  exact congrArg (Finset.sum · _) (by ext k; simp; omega)

/-- Abel decomposition $S_n(\sigma_m f) = (1 - n / m) S_n f + (n / m) \sigma_n f$ for $n \le m$. -/
theorem walshPartialSum_walshFejerMean_of_le {n m : ℕ} (hnm : n ≤ m) (f : CantorGroup → ℝ)
    (x : CantorGroup) : walshPartialSum n (walshFejerMean m f) x =
      (1 - (n : ℝ) / m) * walshPartialSum n f x + ((n : ℝ) / m) * walshFejerMean n f x := by
  rcases eq_or_ne m 0 with rfl | hm0
  · obtain rfl := Nat.eq_zero_of_le_zero hnm; simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [walshPartialSum_def, walshPartialSum_def, walshFejerMean_eq_sum_range,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simp_rw [walshFourierCoeff_walshFejerMean]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := lt_of_lt_of_le (Finset.mem_range.mp hk) hnm
      simp only [hkm, ↓reduceIte]; field_simp [hm_ne, hn_ne]; ring

/-! ### 3. Paley, Gát, and Yano Kernel Identities and $L^1$ Bounds -/

/-- Paley's Rademacher product representation $D_{2^n}(x) = \prod_{k=0}^{n-1} (1 + r_k(x))$. -/
theorem walshDirichletKernel_two_pow_eq_prod (n : ℕ) (x : CantorGroup) :
    walshDirichletKernel (2 ^ n) x = ∏ k ∈ Finset.range n, (1 + walshRademacher k x) := by
  rw [walshDirichletKernel_def, ← sum_range_two_pow_prod_natBinDigit]
  exact Finset.sum_congr rfl fun k hk ↦ walshPaley_eq_prod_range_of_lt (Finset.mem_range.mp hk) x

/-- Paley's closed-form formula: $D_{2^n}(x) = 2^n$ if $x \in I_n$ and $0$ otherwise. -/
theorem walshDirichletKernel_two_pow (n : ℕ) (x : CantorGroup) :
    walshDirichletKernel (2 ^ n) x = if x ∈ originDyadicCylinder n then (2 : ℝ) ^ n else 0 := by
  rw [walshDirichletKernel_two_pow_eq_prod, prod_one_add_walshRademacher]

/-- Every dyadic Dirichlet kernel $D_{2^n}$ is nonnegative everywhere on `CantorGroup`. -/
theorem walshDirichletKernel_two_pow_nonneg (n : ℕ) (x : CantorGroup) :
    0 ≤ walshDirichletKernel (2 ^ n) x := by
  rw [walshDirichletKernel_two_pow]; split_ifs <;> positivity

/-- Every dyadic Dirichlet kernel $D_{2^n}$ has unit $L^1(G, \mu)$ norm. -/
theorem integral_abs_walshDirichletKernel_two_pow (n : ℕ) :
    ∫ x, |walshDirichletKernel (2 ^ n) x| ∂cantorMeasure = 1 := by
  rw [show (fun x ↦ |walshDirichletKernel (2 ^ n) x|) = walshDirichletKernel (2 ^ n) from
    funext fun x ↦ abs_of_nonneg (walshDirichletKernel_two_pow_nonneg n x)]
  exact integral_walshDirichletKernel (Nat.two_pow_pos n)

/-- Averaging formula $(S_{2^n} f)(x) = 2^n \int_{I_n(x)} f(t) \, d\mu(t)$ ($f \in L^1$). -/
theorem walshPartialSum_two_pow_eq_average (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    walshPartialSum (2 ^ n) f x = (2 : ℝ) ^ n * ∫ t in dyadicCylinder n x, f t ∂cantorMeasure := by
  rw [walshPartialSum_eq_integral_dirichlet (2 ^ n) hf x, ← integral_const_mul,
    ← integral_indicator (measurableSet_dyadicCylinder n x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_); dsimp only
  have hmem : x + t ∈ originDyadicCylinder n ↔ t ∈ dyadicCylinder n x := by
    rw [originDyadicCylinder_def, ← Set.mem_preimage, preimage_add_left_dyadicCylinder, add_zero]
  rw [walshDirichletKernel_two_pow]
  by_cases ht : t ∈ dyadicCylinder n x <;> simp [ht, hmem, mul_comm]

/-- Dyadic shift recursion $D_{j + 2^m}(x) = D_{2^m}(x) + w_{2^m}(x) D_j(x)$ for $j \le 2^m$. -/
theorem walshDirichletKernel_add_two_pow {j m : ℕ} (hj : j ≤ 2 ^ m) (x : CantorGroup) :
    walshDirichletKernel (j + 2 ^ m) x =
      walshDirichletKernel (2 ^ m) x + walshPaley (2 ^ m) x * walshDirichletKernel j x := by
  rw [add_comm j (2 ^ m), walshDirichletKernel_def, Finset.sum_range_add,
    ← walshDirichletKernel_def, walshDirichletKernel_def j, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkm : k < 2 ^ m := lt_of_lt_of_le (Finset.mem_range.mp hk) hj
  rw [add_comm (2 ^ m) k, ← xor_two_pow_eq_add hkm, ← walshPaley_mul, mul_comm]

private lemma walshPaley_mul_walshDirichletKernel_sum_two_pow (S : Finset ℕ) (x : CantorGroup) :
    walshPaley (∑ k ∈ S, 2 ^ k) x * walshDirichletKernel (∑ k ∈ S, 2 ^ k) x =
      ∑ k ∈ S, (walshDirichletKernel (2 ^ (k + 1)) x - walshDirichletKernel (2 ^ k) x) := by
  induction hn : S.card generalizing S with
  | zero => rw [Finset.card_eq_zero.mp hn]; simp
  | succ c ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (hn ▸ Nat.succ_pos c)
    let M := S.max' hne; have hM_mem : M ∈ S := Finset.max'_mem S hne
    let S' := S.erase M; have hS_ins : S = insert M S' := (Finset.insert_erase hM_mem).symm
    have hM_not : M ∉ S' := Finset.notMem_erase M S; let j := ∑ k ∈ S', 2 ^ k
    have hj_lt : j < 2 ^ M := by
      have hsub : S' ⊆ Finset.range M := fun k hk ↦ Finset.mem_range.mpr
        (lt_of_le_of_ne (Finset.le_max' S k (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk))
      have := Finset.sum_le_sum_of_subset (f := (2 ^ ·)) hsub
      have := sum_range_two_pow_add_one' M; omega
    have hsum_S : ∑ k ∈ S, 2 ^ k = j + 2 ^ M := by rw [hS_ins, Finset.sum_insert hM_not, add_comm]
    have hw_mul : walshPaley (j + 2 ^ M) x = walshPaley j x * walshPaley (2 ^ M) x := by
      rw [← xor_two_pow_eq_add hj_lt, ← walshPaley_mul]
    have hconst_D : walshPaley j x * walshDirichletKernel (2 ^ M) x =
        walshDirichletKernel (2 ^ M) x := by
      rw [walshDirichletKernel_two_pow]; by_cases hx : x ∈ originDyadicCylinder M
      · simp only [hx, ↓reduceIte]; rw [originDyadicCylinder_def] at hx
        rw [walshPaley_const_on_dyadicCylinder hj_lt hx, walshPaley_at_zero, one_mul]
      · simp [hx]
    have hdiff_M : walshPaley (2 ^ M) x * walshDirichletKernel (2 ^ M) x =
        walshDirichletKernel (2 ^ (M + 1)) x - walshDirichletKernel (2 ^ M) x := by
      have h2 := walshDirichletKernel_add_two_pow (le_refl (2 ^ M)) x
      rw [← two_mul, ← pow_succ'] at h2; linarith
    have hcard : S'.card = c := by dsimp only [S']; rw [Finset.card_erase_of_mem hM_mem, hn]; rfl
    calc walshPaley (∑ k ∈ S, 2 ^ k) x * walshDirichletKernel (∑ k ∈ S, 2 ^ k) x
        = walshPaley (2 ^ M) x * (walshPaley j x * walshDirichletKernel (2 ^ M) x) +
            walshPaley j x * (walshPaley (2 ^ M) x * walshPaley (2 ^ M) x) *
              walshDirichletKernel j x := by
            rw [hsum_S, hw_mul, walshDirichletKernel_add_two_pow hj_lt.le x]; ring
      _ = ∑ k ∈ S, (walshDirichletKernel (2 ^ (k + 1)) x - walshDirichletKernel (2 ^ k) x) := by
            rw [hconst_D, hdiff_M, walshPaley_mul_self, mul_one, ih S' hcard, hS_ins,
              Finset.sum_insert hM_not]

/-- Modified Dirichlet kernel expansion over binary support. -/
theorem walshPaley_mul_walshDirichletKernel (n : ℕ) (x : CantorGroup) :
    walshPaley n x * walshDirichletKernel n x =
      ∑ k ∈ natBitSupport n,
        (walshDirichletKernel (2 ^ (k + 1)) x - walshDirichletKernel (2 ^ k) x) := by
  simpa only [sum_two_pow_natBitSupport] using
    walshPaley_mul_walshDirichletKernel_sum_two_pow (natBitSupport n) x

/-- Summation-by-parts expansion of $w_n(x) D_n(x)$ in terms of binary digit transitions. -/
theorem walshPaley_mul_walshDirichletKernel_eq_sum_variation (n : ℕ) (x : CantorGroup) :
    walshPaley n x * walshDirichletKernel n x = -(natBinDigit n 0 : ℝ) * walshDirichletKernel 1 x +
      ∑ k ∈ Finset.Icc 1 (natHighBit n + 1),
        ((natBinDigit n (k - 1) : ℝ) - (natBinDigit n k : ℝ)) * walshDirichletKernel (2 ^ k) x := by
  let M := natHighBit n + 1
  have hdM : natBinDigit n M = 0 := natBinDigit_eq_zero_of_lt (lt_two_pow_natHighBit_succ n)
  have hsum1 : walshPaley n x * walshDirichletKernel n x =
      ∑ k ∈ Finset.range M, (natBinDigit n k : ℝ) *
        (walshDirichletKernel (2 ^ (k + 1)) x - walshDirichletKernel (2 ^ k) x) := by
    rw [walshPaley_mul_walshDirichletKernel, natBitSupport_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rcases natBinDigit_eq_zero_or_one n k with h | h <;> simp [h]
  have himg : Finset.Icc 1 M = (Finset.range M).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
  have htele : ∀ K : ℕ, (∑ k ∈ Finset.range K, (natBinDigit n k : ℝ) *
        (walshDirichletKernel (2 ^ (k + 1)) x - walshDirichletKernel (2 ^ k) x)) =
      -(natBinDigit n 0 : ℝ) * walshDirichletKernel 1 x +
        (natBinDigit n K : ℝ) * walshDirichletKernel (2 ^ K) x +
        ∑ k ∈ Finset.range K, ((natBinDigit n k : ℝ) - (natBinDigit n (k + 1) : ℝ)) *
          walshDirichletKernel (2 ^ (k + 1)) x := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  rw [hsum1, himg, Finset.sum_map, htele M, hdM]; simp

private lemma IsBinRunDecomp.pairwiseDisjoint_Icc {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin s)) : Set (Fin s))
      (fun i ↦ Finset.Icc (l i) (m i)) := by
  obtain ⟨_, hsep, _⟩ := (isBinRunDecomp_def n s l m).mp h
  intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
  intro q hqi hqj; rw [Finset.mem_Icc] at hqi hqj
  exact (lt_or_gt_of_ne hij).elim (fun hlt ↦ by have := hsep i j hlt; omega)
    (fun hgt ↦ by have := hsep j i hgt; omega)

private lemma sum_Icc_sub_real {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc a b, (g (k + 1) - g k) = g (b + 1) - g a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hins : Finset.Icc a (a + (d + 1)) = insert (a + d + 1) (Finset.Icc a (a + d)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih (Nat.le_add_right a d)]; ring_nf

private lemma sum_Icc_two_pow_eq_sub {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, 2 ^ k = 2 ^ (b + 1) - 2 ^ a := by
  have hr : ((∑ k ∈ Finset.Icc a b, 2 ^ k : ℕ) : ℝ) = ((2 ^ (b + 1) - 2 ^ a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos (by omega))]; push_cast
    rw [← sum_Icc_sub_real hab (fun k ↦ (2 : ℝ) ^ k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
  exact_mod_cast hr

/-- Telescoped binary-run formula for $w_n(x) D_n(x)$ under `IsBinRunDecomp n s l m`. -/
theorem IsBinRunDecomp.walshPaley_mul_walshDirichletKernel {n s : ℕ} {l m : Fin s → ℕ}
    (h : IsBinRunDecomp n s l m) (x : CantorGroup) :
    walshPaley n x * walshDirichletKernel n x =
      ∑ i : Fin s, (walshDirichletKernel (2 ^ (m i + 1)) x - walshDirichletKernel (2 ^ (l i)) x) :=
  by
  have hdisj := h.pairwiseDisjoint_Icc; obtain ⟨hle, _, hn_eq⟩ := (isBinRunDecomp_def n s l m).mp h
  have hn_bi : n = ∑ k ∈ Finset.univ.biUnion (fun i ↦ Finset.Icc (l i) (m i)), 2 ^ k := by
    rw [Finset.sum_biUnion hdisj, ← hn_eq]
  rw [hn_bi, walshPaley_mul_walshDirichletKernel_sum_two_pow, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_Icc_sub_real (hle i) (fun k ↦ walshDirichletKernel (2 ^ k) x)

private lemma dirichlet_shell_lower_bound {n s : ℕ} {l m : Fin s → ℕ}
    (hrun : IsBinRunDecomp n s l m) (i : Fin s) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder (l i + 1) (cantorBitVec (l i))) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (l i) ≤ |walshDirichletKernel n x| := by
  obtain ⟨hle, hsep, _⟩ := (isBinRunDecomp_def n s l m).mp hrun
  have habs : |walshDirichletKernel n x| = |∑ j : Fin s,
      (walshDirichletKernel (2 ^ (m j + 1)) x - walshDirichletKernel (2 ^ (l j)) x)| := by
    rw [← hrun.walshPaley_mul_walshDirichletKernel x, abs_mul, abs_walshPaley, one_mul]
  rw [habs]
  have hx_orig : ∀ k ≤ l i, x ∈ originDyadicCylinder k := fun k hk ↦
    mem_originDyadicCylinder.mpr fun q hq ↦ by
      have hqx := mem_dyadicCylinder.mp hx q (by omega)
      rwa [cantorBitVec_apply_of_ne (by omega)] at hqx
  have hx_not : ∀ k ≥ l i + 1, x ∉ originDyadicCylinder k := fun k hk hmem ↦ by
    have h0 := mem_originDyadicCylinder.mp hmem (l i) (by omega)
    have h1 := mem_dyadicCylinder.mp hx (l i) (Nat.lt_succ_self _)
    rw [cantorBitVec_apply_self] at h1; exact one_ne_zero (h1.symm.trans h0)
  have hterm : ∀ j : Fin s,
      walshDirichletKernel (2 ^ (m j + 1)) x - walshDirichletKernel (2 ^ (l j)) x =
        if j < i then ((2 ^ (m j + 1) - 2 ^ (l j) : ℕ) : ℝ)
        else if j = i then -((2 : ℝ) ^ (l i)) else 0 := fun j ↦ by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have := hsep j i hlt; have := hle j
      simp only [hlt, ↓reduceIte, walshDirichletKernel_two_pow,
        hx_orig (m j + 1) (by omega), hx_orig (l j) (by omega)]
      rw [Nat.cast_sub (Nat.pow_le_pow_right two_pos (by omega))]; push_cast; rfl
    · have := hle j
      simp [walshDirichletKernel_two_pow, hx_not (m j + 1) (by omega), hx_orig (l j) le_rfl]
    · have := hsep i j hgt; have := hle i; have := hle j
      simp [not_lt.mpr hgt.le, hgt.ne', walshDirichletKernel_two_pow,
        hx_not (m j + 1) (by omega), hx_not (l j) (by omega)]
  simp_rw [hterm]; rw [Finset.sum_ite]
  have hrest : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬j < i),
      if j = i then -((2 : ℝ) ^ (l i)) else 0) = -((2 : ℝ) ^ (l i)) := by
    rw [Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne])
      (fun hi ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_irrefl i⟩) hi)]; simp
  rw [hrest, ← Nat.cast_sum]
  have hlow_nat : ∑ j ∈ Finset.univ.filter (· < i), (2 ^ (m j + 1) - 2 ^ (l j)) ≤
      ∑ q ∈ Finset.range (l i - 1), 2 ^ q := by
    simp_rw [← fun j : Fin s ↦ sum_Icc_two_pow_eq_sub (hle j)]
    rw [← Finset.sum_biUnion
      (hrun.pairwiseDisjoint_Icc.subset (Finset.coe_subset.mpr (Finset.subset_univ _)))]
    refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hq
    obtain ⟨j, hji, _, _⟩ := hq; have := hsep j i hji; exact Finset.mem_range.mpr (by omega)
  have hlow_real : ((∑ j ∈ Finset.univ.filter (· < i), (2 ^ (m j + 1) - 2 ^ (l j)) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (l i) := by
    rcases eq_or_ne (l i) 0 with hli0 | hli_pos
    · have hempty : Finset.univ.filter (· < i) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; intro hji; have := hsep j i hji; omega
      rw [hempty, Finset.sum_empty, Nat.cast_zero, hli0, pow_zero]; norm_num
    · have := sum_range_two_pow_add_one' (l i - 1)
      have h1 : ∑ j ∈ Finset.univ.filter (· < i), (2 ^ (m j + 1) - 2 ^ (l j)) ≤
          2 ^ (l i - 1) := by omega
      have h2 : (2 ^ (l i - 1) : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (l i) := by
        conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hli_pos), pow_succ']
        ring
      rw [← h2]; exact_mod_cast h1
  exact (by linarith : (1 / 2 : ℝ) * (2 : ℝ) ^ (l i) ≤
    -(((∑ j ∈ Finset.univ.filter (· < i), (2 ^ (m j + 1) - 2 ^ (l j)) : ℕ) : ℝ) +
      -((2 : ℝ) ^ (l i)))).trans (neg_le_abs _)

/-- Paley's two-sided $L^1(G, \mu)$ Lebesgue-constant bounds for Walsh–Dirichlet kernels. -/
theorem walshDirichletKernel_L1_bounds (n : ℕ) :
    (1 / 8 : ℝ) * natBinVariation n ≤ ∫ x, |walshDirichletKernel n x| ∂cantorMeasure ∧
      ∫ x, |walshDirichletKernel n x| ∂cantorMeasure ≤ natBinVariation n := by
  have hrun := isBinRunDecomp_canonical n
  let s := binRunCount n; let l := binRunLower n; let m := binRunUpper n
  have hvar : (natBinVariation n : ℝ) = 2 * (s : ℝ) := by
    exact_mod_cast hrun.natBinVariation_eq_two_mul
  have hrun_def := (isBinRunDecomp_def n s l m).mp hrun
  have hint_abs : Integrable (fun x ↦ |walshDirichletKernel n x|) cantorMeasure :=
    (integrable_walshDirichletKernel n).abs
  constructor
  · let E : Fin s → Set CantorGroup := fun i ↦ dyadicCylinder (l i + 1) (cantorBitVec (l i))
    have hE_meas : ∀ i : Fin s, MeasurableSet (E i) := fun _ ↦ measurableSet_dyadicCylinder _ _
    have hE_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin s)) : Set (Fin s)) E := by
      intro i _ j _ hij; change Disjoint (E i) (E j); rw [Set.disjoint_left]; intro x hxi hxj
      have hlt_disj : ∀ {a b : Fin s}, a < b → x ∈ E a → x ∈ E b → False := fun {a b} hab ha hb ↦ by
        have hlt_l : l a < l b := by have := hrun_def.1 a; have := hrun_def.2.1 a b hab; omega
        have h1 := mem_dyadicCylinder.mp ha (l a) (Nat.lt_succ_self _)
        have h0 := mem_dyadicCylinder.mp hb (l a) (by omega)
        rw [cantorBitVec_apply_self] at h1; rw [cantorBitVec_apply_of_ne hlt_l.ne] at h0
        exact one_ne_zero (h1.symm.trans h0)
      exact (lt_or_gt_of_ne hij).elim (fun h ↦ hlt_disj h hxi hxj) (fun h ↦ hlt_disj h hxj hxi)
    have hcell_lo : ∀ i : Fin s, (1 / 4 : ℝ) ≤
        ∫ x in E i, |walshDirichletKernel n x| ∂cantorMeasure := fun i ↦ by
      have hconst := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hint_abs.integrableOn (hE_meas i) fun x hx ↦ dirichlet_shell_lower_bound hrun i hx
      rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder] at hconst
      have hval : (2⁻¹ : ℝ) ^ (l i + 1) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (l i)) = 1 / 4 := by
        rw [pow_succ, inv_pow]; have hp : (2 : ℝ) ^ (l i) ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp [hp]; ring
      linarith
    have hunion_le : ∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin s)), E i,
        |walshDirichletKernel n x| ∂cantorMeasure ≤
          ∫ x, |walshDirichletKernel n x| ∂cantorMeasure := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hint_abs.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    rw [integral_biUnion_finset Finset.univ (fun i _ ↦ hE_meas i) hE_disj
      (fun _ _ ↦ hint_abs.integrableOn)] at hunion_le
    have hsum_lo : (s : ℝ) * (1 / 4 : ℝ) ≤
        ∑ i : Fin s, ∫ x in E i, |walshDirichletKernel n x| ∂cantorMeasure := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcell_lo i
    linarith
  · have hpt_hi : ∀ x : CantorGroup, |walshDirichletKernel n x| ≤
        ∑ i : Fin s, (|walshDirichletKernel (2 ^ (m i + 1)) x| +
          |walshDirichletKernel (2 ^ (l i)) x|) := fun x ↦ by
      have habs : |walshDirichletKernel n x| = |∑ i : Fin s,
          (walshDirichletKernel (2 ^ (m i + 1)) x - walshDirichletKernel (2 ^ (l i)) x)| := by
        rw [← hrun.walshPaley_mul_walshDirichletKernel x, abs_mul, abs_walshPaley, one_mul]
      rw [habs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ abs_sub _ _)
    have hint_term : ∀ i : Fin s, Integrable (fun x ↦
        |walshDirichletKernel (2 ^ (m i + 1)) x| + |walshDirichletKernel (2 ^ (l i)) x|)
        cantorMeasure := fun _ ↦
      (integrable_walshDirichletKernel _).abs.add (integrable_walshDirichletKernel _).abs
    have hint_le := integral_mono hint_abs (integrable_finsetSum _ fun i _ ↦ hint_term i) hpt_hi
    rw [integral_finsetSum _ fun i _ ↦ hint_term i] at hint_le
    have h2 : ∀ i : Fin s, ∫ x, (|walshDirichletKernel (2 ^ (m i + 1)) x| +
        |walshDirichletKernel (2 ^ (l i)) x|) ∂cantorMeasure = 2 := fun _ ↦ by
      rw [integral_add (integrable_walshDirichletKernel _).abs
        (integrable_walshDirichletKernel _).abs, integral_abs_walshDirichletKernel_two_pow,
        integral_abs_walshDirichletKernel_two_pow]; norm_num
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint_le
    linarith

private lemma mul_walshFejerKernel_add_two_pow_of_le {m k : ℕ} (hm : m ≤ 2 ^ k)
    (x : CantorGroup) : ((m + 2 ^ k : ℕ) : ℝ) * walshFejerKernel (m + 2 ^ k) x =
      (2 : ℝ) ^ k * walshFejerKernel (2 ^ k) x + (m : ℝ) * walshDirichletKernel (2 ^ k) x +
        walshPaley (2 ^ k) x * ((m : ℝ) * walshFejerKernel m x) := by
  rw [mul_walshFejerKernel, mul_walshFejerKernel,
    show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by push_cast; rfl, mul_walshFejerKernel]
  induction m with
  | zero => simp
  | succ m ih =>
    have hins1 : Finset.Icc 1 (m + 1 + 2 ^ k) = insert (m + 1 + 2 ^ k) (Finset.Icc 1 (m + 2 ^ k)) :=
      by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hins2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins1, Finset.sum_insert (by simp), hins2, Finset.sum_insert (by simp),
      ih (Nat.le_of_succ_le hm), walshDirichletKernel_add_two_pow hm x]; push_cast; ring

/-- Dyadic doubling recursion for Walsh–Fejér kernels. -/
theorem walshFejerKernel_two_pow_succ (n : ℕ) (x : CantorGroup) :
    walshFejerKernel (2 ^ (n + 1)) x =
      ((1 + walshRademacher n x) / 2) * walshFejerKernel (2 ^ n) x +
        (1 / 2 : ℝ) * walshDirichletKernel (2 ^ n) x := by
  have hrec := mul_walshFejerKernel_add_two_pow_of_le (le_refl (2 ^ n)) x
  rw [← two_mul, ← pow_succ', walshPaley_two_pow] at hrec
  push_cast at hrec; rw [pow_succ' 2 n] at hrec
  have h2pos : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
  exact mul_left_cancel₀ h2pos.ne' (by linarith)

private lemma gat_walshFejerKernel_aux : ∀ (n : ℕ) (x : CantorGroup),
      (x ∈ originDyadicCylinder n → walshFejerKernel (2 ^ n) x = ((2 : ℝ) ^ n + 1) / 2) ∧
      (∀ t < n, x ∈ dyadicCylinder n (cantorBitVec t) →
        walshFejerKernel (2 ^ n) x = (2 : ℝ) ^ ((t : ℤ) - 1)) ∧
      (x ∉ originDyadicCylinder n → (∀ t < n, x ∉ dyadicCylinder n (cantorBitVec t)) →
        walshFejerKernel (2 ^ n) x = 0)
  | 0, x => ⟨fun _ ↦ by norm_num [pow_zero], fun t ht ↦ absurd ht (Nat.not_lt_zero t),
      fun h0 ↦ absurd (by simp : x ∈ originDyadicCylinder 0) h0⟩
  | n + 1, x => by
    obtain ⟨ih_orig, ih_bit, ih_zero⟩ := gat_walshFejerKernel_aux n x
    refine ⟨fun hx ↦ ?_, fun t ht hx ↦ ?_, fun h0 ht ↦ ?_⟩
    · have hxn : x ∈ originDyadicCylinder n := originDyadicCylinder_anti (Nat.le_succ n) hx
      have hx_last : x n = 0 := mem_originDyadicCylinder.mp hx n (Nat.lt_succ_self n)
      rw [walshFejerKernel_two_pow_succ, ih_orig hxn, walshDirichletKernel_two_pow,
        walshRademacher_def, pow_succ]; simp only [hxn, hx_last, ↓reduceIte]; ring
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | htn
      · have hx_sub : x ∈ dyadicCylinder n (cantorBitVec t) :=
          dyadicCylinder_anti _ (Nat.le_succ n) hx
        have hx_not_orig : x ∉ originDyadicCylinder n := fun horig ↦ by
          have h1 := mem_dyadicCylinder.mp hx_sub t hlt
          rw [cantorBitVec_apply_self] at h1
          exact one_ne_zero (h1.symm.trans (mem_originDyadicCylinder.mp horig t hlt))
        have hx_last : x n = 0 := by
          have h := mem_dyadicCylinder.mp hx n (Nat.lt_succ_self n)
          rwa [cantorBitVec_apply_of_ne hlt.ne'] at h
        rw [walshFejerKernel_two_pow_succ, ih_bit t hlt hx_sub, walshDirichletKernel_two_pow,
          walshRademacher_def]; simp only [hx_not_orig, hx_last, ↓reduceIte]; ring
      · subst htn
        have hx_orig : x ∈ originDyadicCylinder t := mem_originDyadicCylinder.mpr fun j hj ↦ by
          have h := mem_dyadicCylinder.mp hx j (Nat.lt_succ_of_lt hj)
          rwa [cantorBitVec_apply_of_ne hj.ne] at h
        have hx_last : x t ≠ 0 := by
          have h := mem_dyadicCylinder.mp hx t (Nat.lt_succ_self t)
          rw [cantorBitVec_apply_self] at h; exact h ▸ one_ne_zero
        rw [walshFejerKernel_two_pow_succ, walshDirichletKernel_two_pow, walshRademacher_def,
          zpow_sub_one₀ two_ne_zero, zpow_natCast]; simp only [hx_orig, hx_last, ↓reduceIte]; ring
    · by_cases hxn_orig : x ∈ originDyadicCylinder n
      · exfalso
        have hx_ne : x n ≠ 0 := fun hxn0 ↦ h0 (mem_originDyadicCylinder.mpr fun j hj ↦
          (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (mem_originDyadicCylinder.mp hxn_orig j)
            (fun hjn ↦ hjn ▸ hxn0))
        have hx_one : x n = 1 := (zmod2_eq_zero_or_one' (x n)).resolve_left hx_ne
        refine ht n (Nat.lt_succ_self n) (mem_dyadicCylinder.mpr fun j hj ↦ ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [mem_originDyadicCylinder.mp hxn_orig j hlt, cantorBitVec_apply_of_ne hlt.ne]
        · rw [hx_one, cantorBitVec_apply_self]
      · rw [walshFejerKernel_two_pow_succ, walshDirichletKernel_two_pow]
        simp only [hxn_orig, ↓reduceIte, mul_zero, add_zero]
        by_cases hx_last : x n = 0
        · have ht' : ∀ t < n, x ∉ dyadicCylinder n (cantorBitVec t) := fun t hlt hmem ↦
            ht t (Nat.lt_succ_of_lt hlt) (mem_dyadicCylinder.mpr fun j hj ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
              · exact mem_dyadicCylinder.mp hmem j hjlt
              · rw [hx_last, cantorBitVec_apply_of_ne hlt.ne'])
          rw [ih_zero hxn_orig ht', mul_zero]
        · rw [walshRademacher_def]; simp only [hx_last, ↓reduceIte]; ring

/-- Gát's formula on the origin dyadic cylinder: for $x \in I_n$, $K_{2^n}(x) = (2^n + 1) / 2$. -/
theorem walshFejerKernel_two_pow_of_mem_origin {n : ℕ} {x : CantorGroup}
    (hx : x ∈ originDyadicCylinder n) : walshFejerKernel (2 ^ n) x = ((2 : ℝ) ^ n + 1) / 2 :=
  (gat_walshFejerKernel_aux n x).1 hx

/-- Gát's formula on single-bit cosets: for $t < n$ and $x \in I_n(e_t)$, $K_{2^n}(x) = 2^{t-1}$. -/
theorem walshFejerKernel_two_pow_of_mem_bitVec {n t : ℕ} (ht : t < n) {x : CantorGroup}
    (hx : x ∈ dyadicCylinder n (cantorBitVec t)) :
    walshFejerKernel (2 ^ n) x = (2 : ℝ) ^ ((t : ℤ) - 1) :=
  (gat_walshFejerKernel_aux n x).2.1 t ht hx

/-- Gát's formula outside $I_n \cup \bigcup_{t < n} I_n(e_t)$: $K_{2^n}(x) = 0$. -/
theorem walshFejerKernel_two_pow_eq_zero_of_not_mem {n : ℕ} {x : CantorGroup}
    (h0 : x ∉ originDyadicCylinder n) (ht : ∀ t < n, x ∉ dyadicCylinder n (cantorBitVec t)) :
    walshFejerKernel (2 ^ n) x = 0 :=
  (gat_walshFejerKernel_aux n x).2.2 h0 ht

/-- On every double-bit complement cylinder $I_{l+1}(e_k + e_l)$ ($k < l < n$), $K_{2^n} = 0$. -/
theorem walshFejerKernel_two_pow_eq_zero_of_mem_bitPair {n k l : ℕ} (hkl : k < l) (hln : l < n)
    {x : CantorGroup} (hx : x ∈ dyadicCylinder (l + 1) (cantorBitVec k + cantorBitVec l)) :
    walshFejerKernel (2 ^ n) x = 0 := by
  refine walshFejerKernel_two_pow_eq_zero_of_not_mem (fun h0 ↦ ?_) (fun t _ ht_mem ↦
    Set.disjoint_left.mp (disjoint_dyadicCylinder_bitPair_cantorBitVec hkl hln t) hx ht_mem)
  have hxk := mem_dyadicCylinder.mp hx k (by omega)
  rw [Pi.add_apply, cantorBitVec_apply_self, cantorBitVec_apply_of_ne hkl.ne, add_zero] at hxk
  exact one_ne_zero (hxk.symm.trans (mem_originDyadicCylinder.mp h0 k (lt_trans hkl hln)))

/-- Combined closed-form evaluation of Gát's dyadic Walsh–Fejér kernel $K_{2^n}(x)$. -/
theorem walshFejerKernel_two_pow (n : ℕ) (x : CantorGroup) :
    walshFejerKernel (2 ^ n) x = if x ∈ originDyadicCylinder n then ((2 : ℝ) ^ n + 1) / 2
      else if h : ∃ t < n, x ∈ dyadicCylinder n (cantorBitVec t) then (2 : ℝ) ^ ((h.choose : ℤ) - 1)
      else 0 := by
  by_cases h0 : x ∈ originDyadicCylinder n
  · simp only [h0, ↓reduceIte]; exact walshFejerKernel_two_pow_of_mem_origin h0
  · simp only [h0, ↓reduceIte]
    by_cases h : ∃ t < n, x ∈ dyadicCylinder n (cantorBitVec t)
    · simp only [h, ↓reduceDIte]
      exact walshFejerKernel_two_pow_of_mem_bitVec h.choose_spec.1 h.choose_spec.2
    · simp only [h, ↓reduceDIte]; push Not at h
      exact walshFejerKernel_two_pow_eq_zero_of_not_mem h0 h

/-- Nonnegativity of dyadic Walsh–Fejér kernels: $K_{2^n}(x) \ge 0$ everywhere on $G$. -/
theorem walshFejerKernel_two_pow_nonneg (n : ℕ) (x : CantorGroup) :
    0 ≤ walshFejerKernel (2 ^ n) x := by rw [walshFejerKernel_two_pow]; split_ifs <;> positivity

/-- Every dyadic Walsh–Fejér kernel $K_{2^n}$ integrates to $1$ over `cantorMeasure`. -/
theorem integral_walshFejerKernel_two_pow (n : ℕ) :
    ∫ x, walshFejerKernel (2 ^ n) x ∂cantorMeasure = 1 :=
  integral_walshFejerKernel (Nat.two_pow_pos n)

/-- Every dyadic Walsh–Fejér kernel $K_{2^n}$ has unit $L^1(G, \mu)$ norm. -/
theorem integral_abs_walshFejerKernel_two_pow (n : ℕ) :
    ∫ x, |walshFejerKernel (2 ^ n) x| ∂cantorMeasure = 1 := by
  rw [show (fun x ↦ |walshFejerKernel (2 ^ n) x|) = walshFejerKernel (2 ^ n) from
    funext fun x ↦ abs_of_nonneg (walshFejerKernel_two_pow_nonneg n x)]
  exact integral_walshFejerKernel_two_pow n

/-- Binary shift recursion for $(m + 2^k) K_{m + 2^k}(x)$ when $m < 2^k$. -/
theorem mul_walshFejerKernel_add_two_pow {m k : ℕ} (hm : m < 2 ^ k) (x : CantorGroup) :
    ((m + 2 ^ k : ℕ) : ℝ) * walshFejerKernel (m + 2 ^ k) x =
      (2 : ℝ) ^ k * walshFejerKernel (2 ^ k) x + (m : ℝ) * walshDirichletKernel (2 ^ k) x +
        walshPaley (2 ^ k) x * ((m : ℝ) * walshFejerKernel m x) :=
  mul_walshFejerKernel_add_two_pow_of_le hm.le x

private lemma sum_subset_two_pow_lt {s : ℕ} {b : Fin s → ℕ} (hb : StrictMono b)
    (S : Finset (Fin s)) {M : ℕ} (hM : ∀ i ∈ S, b i < M) : ∑ i ∈ S, 2 ^ b i < 2 ^ M := by
  have himg : ∑ i ∈ S, 2 ^ b i = ∑ q ∈ S.image b, 2 ^ q :=
    (Finset.sum_image fun _ _ _ _ h ↦ hb.injective h).symm
  have hsub : S.image b ⊆ Finset.range M := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq; exact Finset.mem_range.mpr (hM i hi)
  have := Finset.sum_le_sum_of_subset (f := (2 ^ ·)) hsub
  have := sum_range_two_pow_add_one' M; omega

/-- Binary block expansion of $n K_n(x)$ for $n = \sum_{i : \mathrm{Fin}\, s} 2^{b_i}$ with
strictly increasing bit exponents $b_0 < b_1 < \dots < b_{s-1}$. -/
theorem mul_walshFejerKernel_eq_sum_bits {s : ℕ} (b : Fin s → ℕ) (hb : StrictMono b)
    (x : CantorGroup) :
    ((∑ i : Fin s, 2 ^ b i : ℕ) : ℝ) * walshFejerKernel (∑ i : Fin s, 2 ^ b i) x =
      (∑ r : Fin s, (∏ j ∈ Finset.univ.filter (r < ·), walshPaley (2 ^ b j) x) *
        (2 : ℝ) ^ b r * walshFejerKernel (2 ^ b r) x) +
      ∑ t : Fin s, (∏ j ∈ Finset.univ.filter (t < ·), walshPaley (2 ^ b j) x) *
        ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
        walshDirichletKernel (2 ^ b t) x := by
  induction s with
  | zero => simp
  | succ s ih =>
    let b' : Fin s → ℕ := b ∘ Fin.castSucc
    have hb' : StrictMono b' := hb.comp Fin.strictMono_castSucc
    let m : ℕ := ∑ i : Fin s, 2 ^ b' i; let k : ℕ := b (Fin.last s)
    have hm_lt : m < 2 ^ k :=
      sum_subset_two_pow_lt hb' Finset.univ fun i _ ↦ hb (Fin.castSucc_lt_last i)
    have hsum_n : (∑ i : Fin (s + 1), 2 ^ b i) = m + 2 ^ k := Fin.sum_univ_castSucc _
    have hfilt_gt_last : Finset.univ.filter (Fin.last s < ·) = ∅ := by ext j; simp [Fin.le_last]
    have hfilt_lt_last : (∑ i ∈ Finset.univ.filter (· < Fin.last s), 2 ^ b i) = m := by
      have hf : Finset.univ.filter (· < Fin.last s) = Finset.univ.map Fin.castSuccEmb := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        exact ⟨fun hj ↦ ⟨j.castPred hj.ne, Fin.castSucc_castPred j hj.ne⟩,
          fun ⟨i, hi⟩ ↦ hi ▸ Fin.castSucc_lt_last i⟩
      rw [hf, Finset.sum_map]; rfl
    have hprod_gt : ∀ r : Fin s,
        (∏ j ∈ Finset.univ.filter (Fin.castSucc r < ·), walshPaley (2 ^ b j) x) =
          walshPaley (2 ^ k) x * ∏ j ∈ Finset.univ.filter (r < ·), walshPaley (2 ^ b' j) x :=
      fun r ↦ by
        have hf : Finset.univ.filter (Fin.castSucc r < ·) =
            insert (Fin.last s) ((Finset.univ.filter (r < ·)).map Fin.castSuccEmb) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Fin.castSuccEmb_apply]
          exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
            (fun i ↦ by simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last i).ne]) j
        rw [hf, Finset.prod_insert (by simp), Finset.prod_map]; rfl
    have hsum_lt : ∀ t : Fin s,
        (∑ i ∈ Finset.univ.filter (· < Fin.castSucc t), 2 ^ b i) =
          ∑ i ∈ Finset.univ.filter (· < t), 2 ^ b' i := fun t ↦ by
      have hf : Finset.univ.filter (· < Fin.castSucc t) =
          (Finset.univ.filter (· < t)).map Fin.castSuccEmb := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        exact Fin.lastCases (by simp [not_lt_of_gt (Fin.castSucc_lt_last t)])
          (fun _ ↦ by simp [Fin.castSucc_lt_castSucc_iff]) j
      rw [hf, Finset.sum_map]; rfl
    rw [hsum_n, mul_walshFejerKernel_add_two_pow hm_lt x, ih b' hb', Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, hfilt_gt_last, Finset.prod_empty, one_mul, one_mul, hfilt_lt_last]
    have hr_sum : (∑ i : Fin s,
          (∏ j ∈ Finset.univ.filter (Fin.castSucc i < ·), walshPaley (2 ^ b j) x) *
            (2 : ℝ) ^ b (Fin.castSucc i) * walshFejerKernel (2 ^ b (Fin.castSucc i)) x) =
        walshPaley (2 ^ k) x * ∑ r : Fin s,
          (∏ j ∈ Finset.univ.filter (r < ·), walshPaley (2 ^ b' j) x) *
            (2 : ℝ) ^ b' r * walshFejerKernel (2 ^ b' r) x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [hprod_gt r]; dsimp only [b', Function.comp_apply]; ring
    have ht_sum : (∑ i : Fin s,
          (∏ j ∈ Finset.univ.filter (Fin.castSucc i < ·), walshPaley (2 ^ b j) x) *
            ((∑ q ∈ Finset.univ.filter (· < Fin.castSucc i), 2 ^ b q : ℕ) : ℝ) *
            walshDirichletKernel (2 ^ b (Fin.castSucc i)) x) =
        walshPaley (2 ^ k) x * ∑ t : Fin s,
          (∏ j ∈ Finset.univ.filter (t < ·), walshPaley (2 ^ b' j) x) *
            ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b' i : ℕ) : ℝ) *
            walshDirichletKernel (2 ^ b' t) x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by
        rw [hprod_gt t, hsum_lt t]; dsimp only [b', Function.comp_apply]; ring
    rw [hr_sum, ht_sum]; ring

/-- Yano's uniform $L^1(G, \mu)$ bound: $\int_G |K_n(x)| \, d\mu(x) \le 2$ for all $n \in
\mathbb{N}$. -/
theorem integral_abs_walshFejerKernel_le_two (n : ℕ) :
    ∫ x, |walshFejerKernel n x| ∂cantorMeasure ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · let s := (natBitSupport n).card
    let emb := (natBitSupport n).orderEmbOfFin rfl
    let b : Fin s → ℕ := fun i ↦ emb i; have hb : StrictMono b := emb.strictMono
    have hsum_b : ∑ i : Fin s, 2 ^ b i = n := by
      rw [show (∑ i : Fin s, 2 ^ b i) =
        ∑ k ∈ (Finset.univ : Finset (Fin s)).map emb.toEmbedding, 2 ^ k from
          (Finset.sum_map _ _ _).symm, Finset.map_orderEmbOfFin_univ, sum_two_pow_natBitSupport]
    have hpt : ∀ x : CantorGroup, (n : ℝ) * |walshFejerKernel n x| ≤
        (∑ r : Fin s, (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) x|) +
        ∑ t : Fin s, ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
          |walshDirichletKernel (2 ^ b t) x| := fun x ↦ by
      have heq := congrArg abs (mul_walshFejerKernel_eq_sum_bits b hb x)
      rw [hsum_b, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at heq; rw [heq]
      refine (abs_add_le _ _).trans (add_le_add
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_))
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)))
      · rw [abs_mul, abs_mul, Finset.abs_prod,
          Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x), one_mul, abs_of_nonneg (by positivity)]
      · rw [abs_mul, abs_mul, Finset.abs_prod,
          Finset.prod_eq_one (fun _ _ ↦ abs_walshPaley _ x), one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
    have hint_r : Integrable
        (fun x ↦ ∑ r : Fin s, (2 : ℝ) ^ b r * |walshFejerKernel (2 ^ b r) x|) cantorMeasure :=
      integrable_finsetSum _ fun _ _ ↦ (integrable_walshFejerKernel _).abs.const_mul _
    have hint_t : Integrable
        (fun x ↦ ∑ t : Fin s, ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ) *
          |walshDirichletKernel (2 ^ b t) x|) cantorMeasure :=
      integrable_finsetSum _ fun _ _ ↦ (integrable_walshDirichletKernel _).abs.const_mul _
    have hint_bound := integral_mono ((integrable_walshFejerKernel n).abs.const_mul _)
      (hint_r.fun_add hint_t) hpt
    rw [integral_const_mul, integral_add hint_r hint_t,
      integral_finsetSum _ (fun _ _ ↦ (integrable_walshFejerKernel _).abs.const_mul _),
      integral_finsetSum _ (fun _ _ ↦ (integrable_walshDirichletKernel _).abs.const_mul _)]
      at hint_bound
    simp_rw [integral_const_mul, integral_abs_walshFejerKernel_two_pow,
      integral_abs_walshDirichletKernel_two_pow, mul_one] at hint_bound
    have hsum_t_le :
        (∑ t : Fin s, ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ)) ≤ n := by
      calc (∑ t : Fin s, ((∑ i ∈ Finset.univ.filter (· < t), 2 ^ b i : ℕ) : ℝ))
          ≤ ∑ t : Fin s, (2 : ℝ) ^ b t := Finset.sum_le_sum fun t _ ↦ by
            exact_mod_cast (sum_subset_two_pow_lt hb (Finset.univ.filter (· < t))
              fun i hi ↦ hb (Finset.mem_filter.mp hi).2).le
        _ = n := by exact_mod_cast hsum_b
    have hsum_r_eq : (∑ r : Fin s, (2 : ℝ) ^ b r) = n := by exact_mod_cast hsum_b
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))

end MeasureTheory
