module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.Analysis.SpecialFunctions.Racah
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Basic Hypergeometric Series, $q$-Chu–Vandermonde Summation, and Classical Limits

This module develops basic ($q$-)hypergeometric series ${}_r\phi_s$ in the normalization of
Gasper and Rahman (*Basic Hypergeometric Series*, 2nd ed., 2004, Eq. (1.2.22)), the named
terminating families ${}_4\phi_3$, ${}_3\phi_2$, and ${}_2\phi_1$, the terminating
$q$-Chu–Vandermonde summation formula, parameter-degeneration and large-parameter asymptotic
limits, and the classical $q \to 1^-$ limit from terminating ${}_4\phi_3$ sums to unit-argument
${}_4F_3(1)$ hypergeometric sums. All declarations are proved under standard Lean axioms.

## Main declarations

* `Hypergeometric.basicCoeff`, `Hypergeometric.terminatingBasic`: $k$-th basic hypergeometric
  term with Gasper–Rahman factor $((-1)^k q^{\binom{k}{2}})^{1 + s - r}$ and degree-$m$ partial
  sums over arbitrary fields, together with rank $r = s + 1$ simplification, $q^{-m}$ upper
  termination, parameter-permutation invariance, and field-homomorphism compatibility.
* `Hypergeometric.terminating4Phi3`, `Hypergeometric.terminating3Phi2`,
  `Hypergeometric.terminating2Phi1`: terminating basic hypergeometric series with upper parameter
  $q^{-m}$, explicit range-sum formulas, unit-parameter collapses, and parameter symmetries.
* `Hypergeometric.terminating2Phi1_q_eq`: the terminating $q$-Chu–Vandermonde summation identity
  ${}_2\phi_1(q^{-m}, a; c; q, q) = a^m (c / a; q)_m / (c; q)_m$ over arbitrary fields.
* `Hypergeometric.tendsto_terminating4Phi3_terminating3Phi2`,
  `Hypergeometric.tendsto_inv_pow_mul_qPochhammer`,
  `Hypergeometric.tendsto_one_sub_cpow_div_one_sub`,
  `Hypergeometric.tendsto_qPochhammer_cpow_div_one_sub_pow`,
  `Hypergeometric.tendsto_qBinom_nhdsWithin_one`,
  `Hypergeometric.tendsto_terminating4Phi3_terminating4F3One`: ${}_4\phi_3 \to {}_3\phi_2$
  parameter degeneration, large-parameter $q$-Pochhammer asymptotics, $q$-number and
  $q$-Pochhammer classical limits, $q$-binomial limits, and the $q \to 1^-$ limit from
  terminating ${}_4\phi_3$ to `Hypergeometric.terminating4F3One`.
* `Hypergeometric.terminating3Phi2_two_rat`, `Hypergeometric.terminating4Phi3_two_rat`:
  explicit rational degree-$2$ evaluations witnessing nontriviality.

## References

* Iván Area, *Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah
  connection coefficients*, arXiv:2608.04802 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Hypergeometric

open Finset Polynomial

/-! ### 1. Private Algebraic and Analytic Helpers -/

private lemma qPochhammer_q_neg_pow_eq_zero_of_lt {K : Type*} [Field K] {q : K}
    {m k : ℕ} (hq : q ≠ 0) (hm : m < k) :
    TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k = 0 := by
  rw [TauCeti.qPochhammer_def]
  refine prod_eq_zero (mem_range.mpr hm) ?_
  have hmul : q ^ (-(m : ℤ)) * q ^ m = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
  rw [hmul, sub_self]

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {k m : ℕ}
    (hk : k ≤ m) (hm : TauCeti.qPochhammer a q m ≠ 0) :
    TauCeti.qPochhammer a q k ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [TauCeti.qPochhammer_add] at hm
  exact left_ne_zero_of_mul hm

private lemma one_sub_q_pow_succ_ne_zero_of_lt {K : Type*} [Field K] {q : K} {k m : ℕ}
    (hk : k < m) (hm : TauCeti.qPochhammer q q m ≠ 0) :
    1 - q ^ (k + 1) ≠ 0 := by
  have hk1 : TauCeti.qPochhammer q q (k + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.succ_le_of_lt hk) hm
  rw [TauCeti.qPochhammer_succ, ← pow_succ'] at hk1
  exact right_ne_zero_of_mul hk1

private lemma q_chu_pascal_step {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (m k : ℕ)
    (hqk : TauCeti.qPochhammer q q (k + 1) ≠ 0) :
    TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (k + 1) * q ^ (k + 1) /
        TauCeti.qPochhammer q q (k + 1) =
      TauCeti.qPochhammer (q ^ (-(m : ℤ))) q (k + 1) * q ^ (k + 1) /
          TauCeti.qPochhammer q q (k + 1) -
        q ^ (-(m : ℤ)) *
          (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k * q ^ k /
            TauCeti.qPochhammer q q k) := by
  have hqk0 : TauCeti.qPochhammer q q k ≠ 0 :=
    qPochhammer_ne_zero_of_le (Nat.le_succ k) hqk
  have hstep_ne : 1 - q * q ^ k ≠ 0 :=
    right_ne_zero_of_mul (TauCeti.qPochhammer_succ q q k ▸ hqk)
  have hshift : q ^ (-((m + 1 : ℕ) : ℤ)) * q = q ^ (-(m : ℤ)) := by
    have hexp : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    simpa [hexp] using (zpow_add_one₀ hq (-((m + 1 : ℕ) : ℤ))).symm
  have hinv : q ^ (-((m + 1 : ℕ) : ℤ)) = q ^ (-(m : ℤ)) * q⁻¹ := by
    rw [← hshift, mul_assoc, mul_inv_cancel₀ hq, mul_one]
  rw [TauCeti.qPochhammer_succ' (q ^ (-((m + 1 : ℕ) : ℤ))) q k, hshift, hinv,
    TauCeti.qPochhammer_succ (q ^ (-(m : ℤ))) q k, TauCeti.qPochhammer_succ q q k, pow_succ]
  field_simp [hqk0, hstep_ne, hq]
  ring

private lemma tendsto_prod {K α ι : Type*} [NormedField K] {l : Filter α} (s : Finset ι)
    {f : ι → α → K} {g : ι → K}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_sum {K α ι : Type*} [NormedField K] {l : Filter α} (s : Finset ι)
    {f : ι → α → K} {g : ι → K}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_poly_eval (p : ℂ[X]) : Continuous (fun z : ℂ ↦ p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add]
    exact hp.add hq
  | monomial n c =>
    simp_rw [eval_monomial]
    exact continuous_const.mul (continuous_pow n)

private lemma eventually_Ioo_nhdsWithin_one :
    ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), 0 < q ∧ q < 1 := by
  have h1 : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have h2 : Set.Iio (1 : ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := self_mem_nhdsWithin
  filter_upwards [h1, h2] with q hq0 hq1 using ⟨hq0, hq1⟩

private lemma tendsto_qPochhammer_left {K α : Type*} [NormedField K] {l : Filter α}
    {w : α → K} {w₀ : K} (q : K) (k : ℕ) (hw : Filter.Tendsto w l (nhds w₀)) :
    Filter.Tendsto (fun x ↦ TauCeti.qPochhammer (w x) q k) l
      (nhds (TauCeti.qPochhammer w₀ q k)) := by
  simp_rw [TauCeti.qPochhammer_def]
  exact tendsto_prod (range k) fun j _ ↦
    tendsto_const_nhds.sub (hw.mul tendsto_const_nhds)

private lemma ascPochhammer_eval_one_eq_factorial (k : ℕ) :
    (ascPochhammer ℂ k).eval 1 = (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

/-! ### 2. Basic Hypergeometric Series Coefficients and Terminating Sums -/

section BasicSeriesDefs

variable {K : Type*} [Field K]

/-- The `k`-th term of the basic hypergeometric series `${}_r\phi_s(a; b; q, z)$` in the
Gasper–Rahman normalization, carrying the factor
`((-1)^k * q ^ (k.choose 2)) ^ (1 + s - r)`. -/
noncomputable def basicCoeff {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) (k : ℕ) : K :=
  ((∏ i : Fin r, TauCeti.qPochhammer (a i) q k) *
      ((-1 : K) ^ k * q ^ (k.choose 2)) ^ ((1 : ℤ) + (s : ℤ) - (r : ℤ)) * z ^ k) /
    (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)

/-- Definitional expansion of `Hypergeometric.basicCoeff`. -/
theorem basicCoeff_def {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) (k : ℕ) :
    basicCoeff a b q z k =
      ((∏ i : Fin r, TauCeti.qPochhammer (a i) q k) *
          ((-1 : K) ^ k * q ^ (k.choose 2)) ^ ((1 : ℤ) + (s : ℤ) - (r : ℤ)) * z ^ k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k) := by
  rfl

/-- Initial value `basicCoeff a b q z 0 = 1`. -/
@[simp, grind =]
theorem basicCoeff_zero {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) :
    basicCoeff a b q z 0 = 1 := by
  simp [basicCoeff_def]

/-- Vanishing at `z = 0` for `k ≠ 0`. -/
@[simp, grind =]
theorem basicCoeff_zero_arg {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q : K) {k : ℕ}
    (hk : k ≠ 0) : basicCoeff a b q 0 k = 0 := by
  simp [basicCoeff_def, zero_pow hk]

/-- When `r = s + 1`, the quadratic power factor in `Hypergeometric.basicCoeff` has exponent `0`
and drops out. -/
theorem basicCoeff_succ_rank {s : ℕ} (a : Fin (s + 1) → K) (b : Fin s → K) (q z : K) (k : ℕ) :
    basicCoeff a b q z k =
      ((∏ i : Fin (s + 1), TauCeti.qPochhammer (a i) q k) * z ^ k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k) := by
  have hexp : (1 : ℤ) + (s : ℤ) - ((s + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [basicCoeff_def, hexp, zpow_zero, mul_one]

/-- If an upper parameter equals `q ^ (-(m : ℤ))` with `q ≠ 0` and `m < k`, then
`basicCoeff a b q z k = 0`. -/
theorem basicCoeff_q_neg_pow_eq_zero_of_lt {r s : ℕ} {a : Fin r → K} (b : Fin s → K) {q : K}
    (z : K) {i₀ : Fin r} {m k : ℕ} (ha : a i₀ = q ^ (-(m : ℤ))) (hq : q ≠ 0) (hm : m < k) :
    basicCoeff a b q z k = 0 := by
  have hzero : ∏ i : Fin r, TauCeti.qPochhammer (a i) q k = 0 :=
    prod_eq_zero (mem_univ i₀) (ha ▸ qPochhammer_q_neg_pow_eq_zero_of_lt hq hm)
  simp [basicCoeff_def, hzero]

/-- `Hypergeometric.basicCoeff` is invariant under permuting the upper parameters. -/
theorem basicCoeff_comp_perm_upper {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) (k : ℕ)
    (σ : Equiv.Perm (Fin r)) : basicCoeff (a ∘ σ) b q z k = basicCoeff a b q z k := by
  simp only [basicCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp σ (fun i ↦ TauCeti.qPochhammer (a i) q k)]

/-- `Hypergeometric.basicCoeff` is invariant under permuting the lower parameters. -/
theorem basicCoeff_comp_perm_lower {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) (k : ℕ)
    (τ : Equiv.Perm (Fin s)) : basicCoeff a (b ∘ τ) q z k = basicCoeff a b q z k := by
  simp only [basicCoeff_def, Function.comp_apply]
  rw [Equiv.prod_comp τ (fun j ↦ TauCeti.qPochhammer (b j) q k)]

/-- Degree-`m` partial sum `∑ k ∈ Finset.range (m + 1), basicCoeff a b q z k` of `${}_r\phi_s$`. -/
noncomputable def terminatingBasic (m : ℕ) {r s : ℕ} (a : Fin r → K) (b : Fin s → K)
    (q z : K) : K :=
  ∑ k ∈ Finset.range (m + 1), basicCoeff a b q z k

/-- Definitional expansion of `Hypergeometric.terminatingBasic`. -/
theorem terminatingBasic_def (m : ℕ) {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) :
    terminatingBasic m a b q z = ∑ k ∈ Finset.range (m + 1), basicCoeff a b q z k := by
  rfl

/-- Initial value `terminatingBasic 0 a b q z = 1`. -/
@[simp, grind =]
theorem terminatingBasic_zero {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q z : K) :
    terminatingBasic 0 a b q z = 1 := by
  simp [terminatingBasic_def]

/-- Origin evaluation `terminatingBasic m a b q 0 = 1`. -/
@[simp, grind =]
theorem terminatingBasic_zero_arg (m : ℕ) {r s : ℕ} (a : Fin r → K) (b : Fin s → K) (q : K) :
    terminatingBasic m a b q 0 = 1 := by
  rw [terminatingBasic_def, sum_eq_single 0 (fun k _ hk ↦ basicCoeff_zero_arg a b q hk)]
  · exact basicCoeff_zero a b q 0
  · simp

/-- Extending the truncation index above an upper parameter `a i₀ = q ^ (-(m : ℤ))` (for `q ≠ 0`)
leaves `Hypergeometric.terminatingBasic` unchanged. -/
theorem terminatingBasic_eq_sum_range_of_le {r s : ℕ} {m M : ℕ} {a : Fin r → K} (b : Fin s → K)
    {q : K} (z : K) {i₀ : Fin r} (ha : a i₀ = q ^ (-(m : ℤ))) (hq : q ≠ 0) (hm : m ≤ M) :
    terminatingBasic m a b q z = ∑ k ∈ Finset.range (M + 1), basicCoeff a b q z k := by
  rw [terminatingBasic_def]
  refine sum_subset (range_mono (Nat.succ_le_succ hm)) fun k _ hkm ↦ ?_
  have hlt : m < k := Nat.lt_of_not_ge fun hle ↦ hkm (mem_range.mpr (Nat.lt_succ_of_le hle))
  exact basicCoeff_q_neg_pow_eq_zero_of_lt b z ha hq hlt

/-- `Hypergeometric.terminatingBasic` is invariant under permuting the upper parameters. -/
theorem terminatingBasic_comp_perm_upper (m : ℕ) {r s : ℕ} (a : Fin r → K) (b : Fin s → K)
    (q z : K) (σ : Equiv.Perm (Fin r)) :
    terminatingBasic m (a ∘ σ) b q z = terminatingBasic m a b q z := by
  simp_rw [terminatingBasic_def, basicCoeff_comp_perm_upper]

/-- `Hypergeometric.terminatingBasic` is invariant under permuting the lower parameters. -/
theorem terminatingBasic_comp_perm_lower (m : ℕ) {r s : ℕ} (a : Fin r → K) (b : Fin s → K)
    (q z : K) (τ : Equiv.Perm (Fin s)) :
    terminatingBasic m a (b ∘ τ) q z = terminatingBasic m a b q z := by
  simp_rw [terminatingBasic_def, basicCoeff_comp_perm_lower]

end BasicSeriesDefs

/-- Field homomorphisms commute with `Hypergeometric.basicCoeff`. -/
theorem map_basicCoeff {K L : Type*} [Field K] [Field L] (f : K →+* L) {r s : ℕ}
    (a : Fin r → K) (b : Fin s → K) (q z : K) (k : ℕ) :
    f (basicCoeff a b q z k) = basicCoeff (f ∘ a) (f ∘ b) (f q) (f z) k := by
  simp [basicCoeff_def, map_div₀, map_prod, TauCeti.map_qPochhammer, map_zpow₀]

/-- Field homomorphisms commute with `Hypergeometric.terminatingBasic`. -/
theorem map_terminatingBasic {K L : Type*} [Field K] [Field L] (f : K →+* L) (m : ℕ) {r s : ℕ}
    (a : Fin r → K) (b : Fin s → K) (q z : K) :
    f (terminatingBasic m a b q z) = terminatingBasic m (f ∘ a) (f ∘ b) (f q) (f z) := by
  simp [terminatingBasic_def, map_sum, map_basicCoeff]

/-! ### 3. Named Terminating ${}_4\phi_3$, ${}_3\phi_2$, and ${}_2\phi_1$ Series -/

section NamedTerminating

variable {K : Type*} [Field K]

/-- The terminating `${}_4\phi_3(q^{-m}, a_1, a_2, a_3; b_1, b_2, b_3; q, z)$` basic
hypergeometric sum. -/
noncomputable def terminating4Phi3 (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) : K :=
  terminatingBasic m ![q ^ (-(m : ℤ)), a₁, a₂, a₃] ![b₁, b₂, b₃] q z

/-- Definitional expansion of `Hypergeometric.terminating4Phi3`. -/
theorem terminating4Phi3_def (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 m a₁ a₂ a₃ b₁ b₂ b₃ q z =
      terminatingBasic m ![q ^ (-(m : ℤ)), a₁, a₂, a₃] ![b₁, b₂, b₃] q z := by
  rfl

/-- Initial value `terminating4Phi3 0 a₁ a₂ a₃ b₁ b₂ b₃ q z = 1`. -/
@[simp, grind =]
theorem terminating4Phi3_zero (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 0 a₁ a₂ a₃ b₁ b₂ b₃ q z = 1 :=
  terminatingBasic_zero _ _ q z

/-- Explicit range-sum expansion of `Hypergeometric.terminating4Phi3` without quadratic sign
factors. -/
theorem terminating4Phi3_eq_sum_range (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 m a₁ a₂ a₃ b₁ b₂ b₃ q z =
      ∑ k ∈ Finset.range (m + 1),
        ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k * TauCeti.qPochhammer a₁ q k *
            TauCeti.qPochhammer a₂ q k * TauCeti.qPochhammer a₃ q k) * z ^ k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b₁ q k *
            TauCeti.qPochhammer b₂ q k * TauCeti.qPochhammer b₃ q k) := by
  rw [terminating4Phi3_def, terminatingBasic_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [basicCoeff_succ_rank, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring_nf

/-- Degree-`1` evaluation of `Hypergeometric.terminating4Phi3`. -/
theorem terminating4Phi3_one (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 1 a₁ a₂ a₃ b₁ b₂ b₃ q z =
      1 + ((1 - q⁻¹) * (1 - a₁) * (1 - a₂) * (1 - a₃) * z) /
        ((1 - q) * (1 - b₁) * (1 - b₂) * (1 - b₃)) := by
  rw [terminating4Phi3_eq_sum_range, sum_range_succ, sum_range_one]
  simp [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]

/-- Collapse of `Hypergeometric.terminating4Phi3` when `a₂ = 1`. -/
@[simp, grind =]
theorem terminating4Phi3_one_upper2 (m : ℕ) (a₁ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 m a₁ 1 a₃ b₁ b₂ b₃ q z = 1 := by
  rw [terminating4Phi3_eq_sum_range, sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [TauCeti.qPochhammer_one_left]
  · simp

/-- Symmetry of `Hypergeometric.terminating4Phi3` under swapping `a₂` and `a₃`. -/
theorem terminating4Phi3_swap_upper23 (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 m a₁ a₂ a₃ b₁ b₂ b₃ q z =
      terminating4Phi3 m a₁ a₃ a₂ b₁ b₂ b₃ q z := by
  rw [terminating4Phi3_def, terminating4Phi3_def]
  have hswap : (![q ^ (-(m : ℤ)), a₁, a₃, a₂] : Fin 4 → K) =
      ![q ^ (-(m : ℤ)), a₁, a₂, a₃] ∘ Equiv.swap 2 3 := by
    funext i; fin_cases i <;> rfl
  rw [hswap, terminatingBasic_comp_perm_upper]

/-- Collapse of `Hypergeometric.terminating4Phi3` when `a₃ = 1`. -/
@[simp, grind =]
theorem terminating4Phi3_one_upper3 (m : ℕ) (a₁ a₂ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 m a₁ a₂ 1 b₁ b₂ b₃ q z = 1 := by
  rw [terminating4Phi3_swap_upper23, terminating4Phi3_one_upper2]

/-- Symmetry of `Hypergeometric.terminating4Phi3` under swapping `b₁` and `b₂`. -/
theorem terminating4Phi3_swap_lower12 (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    terminating4Phi3 m a₁ a₂ a₃ b₁ b₂ b₃ q z =
      terminating4Phi3 m a₁ a₂ a₃ b₂ b₁ b₃ q z := by
  rw [terminating4Phi3_def, terminating4Phi3_def]
  have hswap : (![b₂, b₁, b₃] : Fin 3 → K) = ![b₁, b₂, b₃] ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> rfl
  rw [hswap, terminatingBasic_comp_perm_lower]

/-- The terminating `${}_3\phi_2(q^{-m}, a_1, a_2; b_1, b_2; q, z)$` basic hypergeometric sum. -/
noncomputable def terminating3Phi2 (m : ℕ) (a₁ a₂ b₁ b₂ q z : K) : K :=
  terminatingBasic m ![q ^ (-(m : ℤ)), a₁, a₂] ![b₁, b₂] q z

/-- Definitional expansion of `Hypergeometric.terminating3Phi2`. -/
theorem terminating3Phi2_def (m : ℕ) (a₁ a₂ b₁ b₂ q z : K) :
    terminating3Phi2 m a₁ a₂ b₁ b₂ q z =
      terminatingBasic m ![q ^ (-(m : ℤ)), a₁, a₂] ![b₁, b₂] q z := by
  rfl

/-- Initial value `terminating3Phi2 0 a₁ a₂ b₁ b₂ q z = 1`. -/
@[simp, grind =]
theorem terminating3Phi2_zero (a₁ a₂ b₁ b₂ q z : K) :
    terminating3Phi2 0 a₁ a₂ b₁ b₂ q z = 1 :=
  terminatingBasic_zero _ _ q z

/-- Explicit range-sum expansion of `Hypergeometric.terminating3Phi2`. -/
theorem terminating3Phi2_eq_sum_range (m : ℕ) (a₁ a₂ b₁ b₂ q z : K) :
    terminating3Phi2 m a₁ a₂ b₁ b₂ q z =
      ∑ k ∈ Finset.range (m + 1),
        ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k * TauCeti.qPochhammer a₁ q k *
            TauCeti.qPochhammer a₂ q k) * z ^ k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b₁ q k *
            TauCeti.qPochhammer b₂ q k) := by
  rw [terminating3Phi2_def, terminatingBasic_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [basicCoeff_succ_rank, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring_nf

/-- Degree-`1` evaluation of `Hypergeometric.terminating3Phi2`. -/
theorem terminating3Phi2_one (a₁ a₂ b₁ b₂ q z : K) :
    terminating3Phi2 1 a₁ a₂ b₁ b₂ q z =
      1 + ((1 - q⁻¹) * (1 - a₁) * (1 - a₂) * z) /
        ((1 - q) * (1 - b₁) * (1 - b₂)) := by
  rw [terminating3Phi2_eq_sum_range, sum_range_succ, sum_range_one]
  simp [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]

/-- Collapse of `Hypergeometric.terminating3Phi2` when `a₂ = 1`. -/
@[simp, grind =]
theorem terminating3Phi2_one_upper2 (m : ℕ) (a₁ b₁ b₂ q z : K) :
    terminating3Phi2 m a₁ 1 b₁ b₂ q z = 1 := by
  rw [terminating3Phi2_eq_sum_range, sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [TauCeti.qPochhammer_one_left]
  · simp

/-- The terminating `${}_2\phi_1(q^{-m}, a_1; b_1; q, z)$` basic hypergeometric sum. -/
noncomputable def terminating2Phi1 (m : ℕ) (a₁ b₁ q z : K) : K :=
  terminatingBasic m ![q ^ (-(m : ℤ)), a₁] ![b₁] q z

/-- Definitional expansion of `Hypergeometric.terminating2Phi1`. -/
theorem terminating2Phi1_def (m : ℕ) (a₁ b₁ q z : K) :
    terminating2Phi1 m a₁ b₁ q z =
      terminatingBasic m ![q ^ (-(m : ℤ)), a₁] ![b₁] q z := by
  rfl

/-- Initial value `terminating2Phi1 0 a₁ b₁ q z = 1`. -/
@[simp, grind =]
theorem terminating2Phi1_zero (a₁ b₁ q z : K) :
    terminating2Phi1 0 a₁ b₁ q z = 1 :=
  terminatingBasic_zero _ _ q z

/-- Explicit range-sum expansion of `Hypergeometric.terminating2Phi1`. -/
theorem terminating2Phi1_eq_sum_range (m : ℕ) (a₁ b₁ q z : K) :
    terminating2Phi1 m a₁ b₁ q z =
      ∑ k ∈ Finset.range (m + 1),
        ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k * TauCeti.qPochhammer a₁ q k) * z ^ k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b₁ q k) := by
  rw [terminating2Phi1_def, terminatingBasic_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [basicCoeff_succ_rank, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Degree-`1` evaluation of `Hypergeometric.terminating2Phi1`. -/
theorem terminating2Phi1_one (a₁ b₁ q z : K) :
    terminating2Phi1 1 a₁ b₁ q z =
      1 + ((1 - q⁻¹) * (1 - a₁) * z) / ((1 - q) * (1 - b₁)) := by
  rw [terminating2Phi1_eq_sum_range, sum_range_succ, sum_range_one]
  simp [TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one]

/-- **Terminating $q$-Chu–Vandermonde summation** (Gasper–Rahman 2004, Eq. (1.5.3)):
`${}_2\phi_1(q^{-m}, a; c; q, q) = a^m (c / a; q)_m / (c; q)_m$` over any field `K` whenever
`q ≠ 0`, `a ≠ 0`, `(q; q)_m ≠ 0`, and `(c; q)_m ≠ 0`. -/
theorem terminating2Phi1_q_eq {m : ℕ} {a c q : K} (hq : q ≠ 0) (ha : a ≠ 0)
    (hqq : TauCeti.qPochhammer q q m ≠ 0) (hc : TauCeti.qPochhammer c q m ≠ 0) :
    terminating2Phi1 m a c q q =
      a ^ m * TauCeti.qPochhammer (c / a) q m / TauCeti.qPochhammer c q m := by
  induction m generalizing a c with
  | zero => simp
  | succ m ih =>
    have hqq_m : TauCeti.qPochhammer q q m ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ m) hqq
    have hc_m : TauCeti.qPochhammer c q m ≠ 0 :=
      qPochhammer_ne_zero_of_le (Nat.le_succ m) hc
    have hc_step : 1 - c * q ^ m ≠ 0 :=
      right_ne_zero_of_mul (TauCeti.qPochhammer_succ c q m ▸ hc)
    have hc_left : 1 - c ≠ 0 :=
      left_ne_zero_of_mul (TauCeti.qPochhammer_succ' c q m ▸ hc)
    have hcq_m : TauCeti.qPochhammer (c * q) q m ≠ 0 :=
      right_ne_zero_of_mul (TauCeti.qPochhammer_succ' c q m ▸ hc)
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (k + 1) *
            TauCeti.qPochhammer a q (k + 1)) * q ^ (k + 1)) /
          (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) =
        ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q (k + 1) *
            TauCeti.qPochhammer a q (k + 1)) * q ^ (k + 1)) /
          (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) -
        q ^ (-(m : ℤ)) * ((1 - a) / (1 - c)) *
          (((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
              TauCeti.qPochhammer (a * q) q k) * q ^ k) /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer (c * q) q k)) := by
      intro k hk
      have hqk1 : TauCeti.qPochhammer q q (k + 1) ≠ 0 :=
        qPochhammer_ne_zero_of_le (Nat.succ_le_succ (mem_range_succ_iff.mp hk)) hqq
      have hpas := q_chu_pascal_step hq m k hqk1
      have hdiv1 :
          ((TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (k + 1) *
              TauCeti.qPochhammer a q (k + 1)) * q ^ (k + 1)) /
            (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1)) =
          (TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (k + 1) * q ^ (k + 1) /
            TauCeti.qPochhammer q q (k + 1)) *
            (TauCeti.qPochhammer a q (k + 1) / TauCeti.qPochhammer c q (k + 1)) := by ring
      rw [hdiv1, hpas, sub_mul]
      congr 1
      · ring
      · rw [TauCeti.qPochhammer_succ' a q k, TauCeti.qPochhammer_succ' c q k]
        field_simp [hc_left]
    rw [terminating2Phi1_eq_sum_range, sum_range_succ', sum_congr rfl hterm, sum_sub_distrib,
      ← mul_sum]
    have hzero0 :
        ((TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q 0 *
            TauCeti.qPochhammer a q 0) * q ^ 0) /
          (TauCeti.qPochhammer q q 0 * TauCeti.qPochhammer c q 0) =
        ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q 0 *
            TauCeti.qPochhammer a q 0) * q ^ 0) /
          (TauCeti.qPochhammer q q 0 * TauCeti.qPochhammer c q 0) := by simp
    have hfirst :
        (∑ k ∈ Finset.range (m + 1),
            ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q (k + 1) *
                TauCeti.qPochhammer a q (k + 1)) * q ^ (k + 1)) /
              (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer c q (k + 1))) +
          ((TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q 0 *
              TauCeti.qPochhammer a q 0) * q ^ 0) /
            (TauCeti.qPochhammer q q 0 * TauCeti.qPochhammer c q 0) =
        terminating2Phi1 m a c q q := by
      rw [hzero0, ← sum_range_succ' (fun k ↦
        ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
            TauCeti.qPochhammer a q k) * q ^ k) /
          (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k)) (m + 1),
        sum_range_succ, qPochhammer_q_neg_pow_eq_zero_of_lt hq (Nat.lt_succ_self m),
        zero_mul, zero_mul, zero_div, add_zero, ← terminating2Phi1_eq_sum_range]
    have hsub_add : ∀ x y z : K, (x - y) + z = (x + z) - y := fun x y z ↦ by ring
    rw [hsub_add, hfirst, ← terminating2Phi1_eq_sum_range m (a * q) (c * q) q q,
      ih ha hqq_m hc_m, ih (mul_ne_zero ha hq) hqq_m hcq_m, mul_div_mul_right c a hq]
    have hqm : q ^ (-(m : ℤ)) * (a * q) ^ m = a ^ m := by
      rw [mul_pow, ← mul_assoc, mul_comm (q ^ (-(m : ℤ))) (a ^ m), mul_assoc,
        ← zpow_natCast q m, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, mul_one]
    have hsecond :
        q ^ (-(m : ℤ)) * ((1 - a) / (1 - c)) *
          ((a * q) ^ m * TauCeti.qPochhammer (c / a) q m /
            TauCeti.qPochhammer (c * q) q m) =
        (1 - a) * a ^ m * TauCeti.qPochhammer (c / a) q m /
          ((1 - c) * TauCeti.qPochhammer (c * q) q m) := by
      have hfactor :
          q ^ (-(m : ℤ)) * ((1 - a) / (1 - c)) *
              ((a * q) ^ m * TauCeti.qPochhammer (c / a) q m /
                TauCeti.qPochhammer (c * q) q m) =
            (q ^ (-(m : ℤ)) * (a * q) ^ m) * (1 - a) *
              TauCeti.qPochhammer (c / a) q m /
                ((1 - c) * TauCeti.qPochhammer (c * q) q m) := by
        field_simp [hc_left, hcq_m]
      rw [hfactor, hqm]
      ring
    rw [hsecond, ← TauCeti.qPochhammer_succ' c q m,
      TauCeti.qPochhammer_succ (c / a) q m, TauCeti.qPochhammer_succ c q m]
    field_simp [hc_m, hc_step, ha]
    ring

end NamedTerminating

/-- Field homomorphisms commute with `Hypergeometric.terminating4Phi3`. -/
theorem map_terminating4Phi3 {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ q z : K) :
    f (terminating4Phi3 m a₁ a₂ a₃ b₁ b₂ b₃ q z) =
      terminating4Phi3 m (f a₁) (f a₂) (f a₃) (f b₁) (f b₂) (f b₃) (f q) (f z) := by
  rw [terminating4Phi3_def, terminating4Phi3_def, map_terminatingBasic]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j <;> simp

/-- Field homomorphisms commute with `Hypergeometric.terminating3Phi2`. -/
theorem map_terminating3Phi2 {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (m : ℕ) (a₁ a₂ b₁ b₂ q z : K) :
    f (terminating3Phi2 m a₁ a₂ b₁ b₂ q z) =
      terminating3Phi2 m (f a₁) (f a₂) (f b₁) (f b₂) (f q) (f z) := by
  rw [terminating3Phi2_def, terminating3Phi2_def, map_terminatingBasic]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j <;> simp

/-- Field homomorphisms commute with `Hypergeometric.terminating2Phi1`. -/
theorem map_terminating2Phi1 {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (m : ℕ) (a₁ b₁ q z : K) :
    f (terminating2Phi1 m a₁ b₁ q z) =
      terminating2Phi1 m (f a₁) (f b₁) (f q) (f z) := by
  rw [terminating2Phi1_def, terminating2Phi1_def, map_terminatingBasic]
  congr 1
  · funext i; fin_cases i <;> simp
  · funext j; fin_cases j; simp

/-! ### 4. Parameter Degeneration, Asymptotic, and Classical $q \to 1^-$ Limits -/

/-- Parameter degeneration `${}_4\phi_3 \to {}_3\phi_2$`: when `a₁ x → a₁₀`, `a₂ x → a₂₀`,
`a₃ x → 0`, and `b₂ x → 0` along a filter `l` over a normed field `K`, and the remaining
denominator $q$-Pochhammer factors are nonzero up to index `m`, `terminating4Phi3` converges to
`terminating3Phi2`. -/
theorem tendsto_terminating4Phi3_terminating3Phi2 {K α : Type*} [NormedField K]
    {l : Filter α} (m : ℕ) {a₁ a₂ a₃ b₂ : α → K} {a₁₀ a₂₀ b₁ b₃ q z : K}
    (ha₁ : Filter.Tendsto a₁ l (nhds a₁₀))
    (ha₂ : Filter.Tendsto a₂ l (nhds a₂₀))
    (ha₃ : Filter.Tendsto a₃ l (nhds 0))
    (hb₂ : Filter.Tendsto b₂ l (nhds 0))
    (hqq : ∀ k ≤ m, TauCeti.qPochhammer q q k ≠ 0)
    (hb₁ : ∀ k ≤ m, TauCeti.qPochhammer b₁ q k ≠ 0)
    (hb₃ : ∀ k ≤ m, TauCeti.qPochhammer b₃ q k ≠ 0) :
    Filter.Tendsto
      (fun x ↦ terminating4Phi3 m (a₁ x) (a₂ x) (a₃ x) b₁ (b₂ x) b₃ q z)
      l (nhds (terminating3Phi2 m a₁₀ a₂₀ b₁ b₃ q z)) := by
  simp_rw [terminating4Phi3_eq_sum_range, terminating3Phi2_eq_sum_range]
  refine tendsto_sum (Finset.range (m + 1)) fun k hk ↦ ?_
  have hkm : k ≤ m := mem_range_succ_iff.mp hk
  have ha₃_lim : Filter.Tendsto (fun x ↦ TauCeti.qPochhammer (a₃ x) q k) l (nhds 1) := by
    simpa [TauCeti.qPochhammer_zero_left] using tendsto_qPochhammer_left q k ha₃
  have hb₂_lim : Filter.Tendsto (fun x ↦ TauCeti.qPochhammer (b₂ x) q k) l (nhds 1) := by
    simpa [TauCeti.qPochhammer_zero_left] using tendsto_qPochhammer_left q k hb₂
  have hnum : Filter.Tendsto
      (fun x ↦ (TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
          TauCeti.qPochhammer (a₁ x) q k * TauCeti.qPochhammer (a₂ x) q k *
          TauCeti.qPochhammer (a₃ x) q k) * z ^ k)
      l (nhds ((TauCeti.qPochhammer (q ^ (-(m : ℤ))) q k *
          TauCeti.qPochhammer a₁₀ q k * TauCeti.qPochhammer a₂₀ q k) * z ^ k)) := by
    simpa [mul_one] using
      (((tendsto_const_nhds.mul (tendsto_qPochhammer_left q k ha₁)).mul
        (tendsto_qPochhammer_left q k ha₂)).mul ha₃_lim).mul tendsto_const_nhds
  have hden : Filter.Tendsto
      (fun x ↦ TauCeti.qPochhammer q q k * TauCeti.qPochhammer b₁ q k *
        TauCeti.qPochhammer (b₂ x) q k * TauCeti.qPochhammer b₃ q k)
      l (nhds (TauCeti.qPochhammer q q k * TauCeti.qPochhammer b₁ q k *
        TauCeti.qPochhammer b₃ q k)) := by
    simpa [mul_one] using
      (tendsto_const_nhds.mul hb₂_lim).mul tendsto_const_nhds
  have hden_ne : TauCeti.qPochhammer q q k * TauCeti.qPochhammer b₁ q k *
      TauCeti.qPochhammer b₃ q k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hqq k hkm) (hb₁ k hkm)) (hb₃ k hkm)
  exact hnum.div hden hden_ne

/-- Large-parameter asymptotic limit of a finite $q$-Pochhammer symbol: if `(Λ x)⁻¹ → 0` and
`Λ x ≠ 0` eventually along `l`, then `(Λ x)^(-r) * (Λ x * u; q)_r → (-u)^r * q^(r.choose 2)`. -/
theorem tendsto_inv_pow_mul_qPochhammer {K α : Type*} [NormedField K] {l : Filter α}
    {Λ : α → K} (u q : K) (r : ℕ)
    (hΛ_inv : Filter.Tendsto (fun x ↦ (Λ x)⁻¹) l (nhds 0))
    (hΛ_ne : ∀ᶠ x in l, Λ x ≠ 0) :
    Filter.Tendsto
      (fun x ↦ (Λ x) ^ (-(r : ℤ)) * TauCeti.qPochhammer (Λ x * u) q r)
      l (nhds ((-u) ^ r * q ^ (r.choose 2))) := by
  have heq : (fun x ↦ ∏ j ∈ Finset.range r, ((Λ x)⁻¹ - u * q ^ j)) =ᶠ[l]
      (fun x ↦ (Λ x) ^ (-(r : ℤ)) * TauCeti.qPochhammer (Λ x * u) q r) := by
    filter_upwards [hΛ_ne] with x hx
    have hzpow : (Λ x) ^ (-(r : ℤ)) = ((Λ x)⁻¹) ^ r := by
      rw [zpow_neg, zpow_natCast, inv_pow]
    have hconst : ((Λ x)⁻¹) ^ r = ∏ _j ∈ Finset.range r, (Λ x)⁻¹ := by
      rw [prod_const, card_range]
    rw [hzpow, hconst, TauCeti.qPochhammer_def, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [mul_sub, mul_one, mul_assoc (Λ x) u (q ^ j), inv_mul_cancel_left₀ hx]
  have hprod : Filter.Tendsto
      (fun x ↦ ∏ j ∈ Finset.range r, ((Λ x)⁻¹ - u * q ^ j))
      l (nhds (∏ j ∈ Finset.range r, (-u * q ^ j))) := by
    refine tendsto_prod (Finset.range r) fun j _ ↦ ?_
    simpa [zero_sub] using hΛ_inv.sub tendsto_const_nhds
  have hval : ∏ j ∈ Finset.range r, (-u * q ^ j) = (-u) ^ r * q ^ (r.choose 2) := by
    rw [prod_mul_distrib, prod_const, card_range, Finset.prod_pow_eq_pow_sum, sum_range_id,
      ← Nat.choose_two_right]
  rw [← hval]
  exact hprod.congr' heq

/-- Specialization of `Hypergeometric.tendsto_inv_pow_mul_qPochhammer` when `Λ → ∞` along
`Filter.cocompact` in a proper normed field (such as `ℂ`). -/
theorem tendsto_inv_pow_mul_qPochhammer_of_cocompact {K α : Type*} [NormedField K]
    [ProperSpace K] {l : Filter α} {Λ : α → K} (u q : K) (r : ℕ)
    (hΛ : Filter.Tendsto Λ l (Filter.cocompact K)) :
    Filter.Tendsto
      (fun x ↦ (Λ x) ^ (-(r : ℤ)) * TauCeti.qPochhammer (Λ x * u) q r)
      l (nhds ((-u) ^ r * q ^ (r.choose 2))) := by
  rw [← Metric.cobounded_eq_cocompact] at hΛ
  have hnorm : Filter.Tendsto (fun x ↦ ‖Λ x‖) l Filter.atTop :=
    tendsto_norm_cobounded_atTop.comp hΛ
  have hne : ∀ᶠ x in l, Λ x ≠ 0 := by
    filter_upwards [hnorm.eventually_gt_atTop 0] with x hx h0
    simp [h0] at hx
  have hinv_norm : Filter.Tendsto (fun x ↦ ‖(Λ x)⁻¹‖) l (nhds 0) := by
    simp_rw [norm_inv]
    exact tendsto_inv_atTop_zero.comp hnorm
  exact tendsto_inv_pow_mul_qPochhammer u q r
    (tendsto_zero_iff_norm_tendsto_zero.mpr hinv_norm) hne

/-- Classical $q \to 1^-$ limit of a complex $q$-number:
`(1 - q ^ Y) / (1 - q) → Y` as `q → 1⁻` in `ℝ`. -/
theorem tendsto_one_sub_cpow_div_one_sub (Y : ℂ) :
    Filter.Tendsto (fun q : ℝ ↦ (1 - (q : ℂ) ^ Y) / (1 - (q : ℂ)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds Y) := by
  have hdY : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (z * Y)) (-Y) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ z * Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const Y
    have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * Y)) Y 0 := by
      have h0 : Complex.exp ((0 : ℂ) * Y) * Y = Y := by simp
      simpa only [h0] using hlin.cexp
    simpa using hexp.const_sub 1
  have hd1 : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp z) (-1) 0 := by
    simpa using (Complex.hasDerivAt_exp 0).const_sub 1
  have hslopeY : Filter.Tendsto (fun z : ℂ ↦ (1 - Complex.exp (z * Y)) / z)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (-Y)) := by
    simpa [div_eq_inv_mul] using hdY.tendsto_slope_zero
  have hslope1 : Filter.Tendsto (fun z : ℂ ↦ (1 - Complex.exp z) / z)
      (nhdsWithin 0 ({0}ᶜ)) (nhds (-1)) := by
    simpa [div_eq_inv_mul] using hd1.tendsto_slope_zero
  have hquot_z : Filter.Tendsto
      (fun z : ℂ ↦ ((1 - Complex.exp (z * Y)) / z) / ((1 - Complex.exp z) / z))
      (nhdsWithin 0 ({0}ᶜ)) (nhds Y) := by
    have hdiv := hslopeY.div hslope1 (by norm_num : (-1 : ℂ) ≠ 0)
    have hY : (-Y) / (-1 : ℂ) = Y := by ring
    rwa [hY] at hdiv
  have hlog_cont : Filter.Tendsto (fun q : ℝ ↦ (Real.log q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have h1 : Filter.Tendsto Real.log (nhds (1 : ℝ)) (nhds 0) := by
      simpa using (Real.continuousAt_log one_ne_zero).tendsto
    have h2 : Filter.Tendsto (fun q : ℝ ↦ (Real.log q : ℂ)) (nhds 1) (nhds 0) := by
      have hc : ContinuousAt (fun r : ℝ ↦ (r : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt
      exact hc.tendsto.comp h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  have hlog_ne : ∀ᶠ q : ℝ in nhdsWithin 1 (Set.Iio 1), (Real.log q : ℂ) ∈ ({0}ᶜ : Set ℂ) := by
    filter_upwards [eventually_Ioo_nhdsWithin_one] with q hq
    exact Complex.ofReal_ne_zero.mpr (ne_of_lt (Real.log_neg hq.1 hq.2))
  have hlog : Filter.Tendsto (fun q : ℝ ↦ (Real.log q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 ({0}ᶜ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlog_cont, hlog_ne⟩
  have hcomp := hquot_z.comp hlog
  refine hcomp.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_one] with q hq
  have hlog_nz : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_lt (Real.log_neg hq.1 hq.2))
  have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq.1)
  have hcpow : (q : ℂ) ^ Y = Complex.exp ((Real.log q : ℂ) * Y) := by
    rw [Complex.cpow_def_of_ne_zero hq_nz, Complex.ofReal_log hq.1.le]
  have hexpq : Complex.exp (Real.log q : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hq.1]
  dsimp only [Function.comp_apply]
  rw [div_div_div_cancel_right₀ hlog_nz, hcpow, hexpq]

/-- Classical $q \to 1^-$ limit of a finite $q$-Pochhammer symbol:
`(q ^ Y; q)_j / (1 - q)^j → (Y)_j` as `q → 1⁻` in `ℝ`. -/
theorem tendsto_qPochhammer_cpow_div_one_sub_pow (Y : ℂ) (j : ℕ) :
    Filter.Tendsto
      (fun q : ℝ ↦ TauCeti.qPochhammer ((q : ℂ) ^ Y) (q : ℂ) j / (1 - (q : ℂ)) ^ j)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((ascPochhammer ℂ j).eval Y)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := ih.mul (tendsto_one_sub_cpow_div_one_sub (Y + (j : ℂ)))
    rw [← ascPochhammer_succ_eval] at hstep
    refine hstep.congr' ?_
    filter_upwards [eventually_Ioo_nhdsWithin_one] with q hq
    have hq_nz : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq.1)
    have hpow : (q : ℂ) ^ (Y + (j : ℂ)) = (q : ℂ) ^ Y * (q : ℂ) ^ j := by
      rw [Complex.cpow_add Y (j : ℂ) hq_nz, Complex.cpow_natCast]
    rw [TauCeti.qPochhammer_succ, pow_succ, hpow, mul_div_mul_comm]

/-- Classical $q \to 1^-$ limit of Gaussian $q$-binomial coefficients:
`qBinom q n k → n.choose k` as `q → 1⁻` in `ℝ`. -/
theorem tendsto_qBinom_nhdsWithin_one (n k : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qBinom (q : ℂ) n k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (n.choose k : ℂ)) := by
  simp_rw [← QAnalogue.eval_polyQBinom (R := ℂ)]
  have hcont : Continuous (fun q : ℝ ↦ (QAnalogue.polyQBinom ℂ n k).eval (q : ℂ)) :=
    (continuous_poly_eval (QAnalogue.polyQBinom ℂ n k)).comp Complex.continuous_ofReal
  have hlim : Filter.Tendsto (fun q : ℝ ↦ (QAnalogue.polyQBinom ℂ n k).eval (q : ℂ))
      (nhds 1) (nhds (n.choose k : ℂ)) := by
    have h1 := (hcont.continuousAt (x := (1 : ℝ))).tendsto
    rwa [Complex.ofReal_one, QAnalogue.polyQBinom_eval_one] at h1
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

/-- Classical $q \to 1^-$ limit from terminating `${}_4\phi_3$` at `z = q` to the terminating
unit-argument `${}_4F_3(1)$` sum `Hypergeometric.terminating4F3One`. -/
theorem tendsto_terminating4Phi3_terminating4F3One (m : ℕ) (a₁ a₂ a₃ b₁ b₂ b₃ : ℂ)
    (hb : ∀ k ≤ m, (ascPochhammer ℂ k).eval b₁ ≠ 0 ∧
      (ascPochhammer ℂ k).eval b₂ ≠ 0 ∧ (ascPochhammer ℂ k).eval b₃ ≠ 0) :
    Filter.Tendsto
      (fun q : ℝ ↦ terminating4Phi3 m ((q : ℂ) ^ a₁) ((q : ℂ) ^ a₂) ((q : ℂ) ^ a₃)
        ((q : ℂ) ^ b₁) ((q : ℂ) ^ b₂) ((q : ℂ) ^ b₃) (q : ℂ) (q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (terminating4F3One m a₁ a₂ a₃ b₁ b₂ b₃)) := by
  simp_rw [terminating4Phi3_eq_sum_range]
  rw [terminating4F3One_def, terminatingGeneralized_def]
  refine tendsto_sum (Finset.range (m + 1)) fun k hk ↦ ?_
  have hkm : k ≤ m := mem_range_succ_iff.mp hk
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb k hkm
  have hqk : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) ^ k)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have hcont : Continuous (fun q : ℝ ↦ (q : ℂ) ^ k) :=
      Complex.continuous_ofReal.pow k
    have h1 := (hcont.continuousAt (x := (1 : ℝ))).tendsto
    rw [Complex.ofReal_one, one_pow] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  have hnum := ((((tendsto_qPochhammer_cpow_div_one_sub_pow (-(m : ℂ)) k).mul
      (tendsto_qPochhammer_cpow_div_one_sub_pow a₁ k)).mul
      (tendsto_qPochhammer_cpow_div_one_sub_pow a₂ k)).mul
      (tendsto_qPochhammer_cpow_div_one_sub_pow a₃ k)).mul hqk
  have hden := (((tendsto_qPochhammer_cpow_div_one_sub_pow 1 k).mul
      (tendsto_qPochhammer_cpow_div_one_sub_pow b₁ k)).mul
      (tendsto_qPochhammer_cpow_div_one_sub_pow b₂ k)).mul
      (tendsto_qPochhammer_cpow_div_one_sub_pow b₃ k)
  rw [ascPochhammer_eval_one_eq_factorial k] at hden
  have hfac_ne : (k.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hden_ne : (k.factorial : ℂ) * (ascPochhammer ℂ k).eval b₁ *
      (ascPochhammer ℂ k).eval b₂ * (ascPochhammer ℂ k).eval b₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hfac_ne hb₁) hb₂) hb₃
  have hquot := hnum.div hden hden_ne
  have hval : (((ascPochhammer ℂ k).eval (-(m : ℂ)) * (ascPochhammer ℂ k).eval a₁ *
        (ascPochhammer ℂ k).eval a₂ * (ascPochhammer ℂ k).eval a₃) * 1) /
      ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval b₁ *
        (ascPochhammer ℂ k).eval b₂ * (ascPochhammer ℂ k).eval b₃) =
      generalizedCoeff ![-(m : ℂ), a₁, a₂, a₃] ![b₁, b₂, b₃] 1 k := by
    rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow]
    ring_nf
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_one] with q hq
  have h1q : 1 - (q : ℂ) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h ↦ ne_of_lt hq.2 (Complex.ofReal_injective h.symm)
  have hpow_ne : ((1 - (q : ℂ)) ^ k) ^ 4 ≠ 0 := pow_ne_zero 4 (pow_ne_zero k h1q)
  have hzpow : (q : ℂ) ^ (-(m : ℤ)) = (q : ℂ) ^ (-(m : ℂ)) := by
    have hcast : (-(m : ℂ)) = ((-(m : ℤ) : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.cpow_intCast]
  dsimp only [Pi.div_apply]
  rw [hzpow, Complex.cpow_one]
  field_simp [pow_ne_zero k h1q, hpow_ne]

/-! ### 5. Concrete Rational Non-Vacuity Evaluations -/

/-- Explicit degree-`2` rational evaluation witnessing nontriviality of
`Hypergeometric.terminating3Phi2`. -/
theorem terminating3Phi2_two_rat :
    terminating3Phi2 2 (3 : ℚ) 4 (-1) (-2) 2 1 = 13 / 24 := by
  rw [terminating3Phi2_eq_sum_range]
  simp only [sum_range_succ, sum_range_zero, TauCeti.qPochhammer_def, prod_range_succ,
    prod_range_zero]
  norm_num

/-- Explicit degree-`2` rational evaluation witnessing nontriviality of
`Hypergeometric.terminating4Phi3`. -/
theorem terminating4Phi3_two_rat :
    terminating4Phi3 2 (3 : ℚ) 4 5 (-1) (-2) (-3) 2 1 = 17 / 8 := by
  rw [terminating4Phi3_eq_sum_range]
  simp only [sum_range_succ, sum_range_zero, TauCeti.qPochhammer_def, prod_range_succ,
    prod_range_zero]
  norm_num

end Hypergeometric
