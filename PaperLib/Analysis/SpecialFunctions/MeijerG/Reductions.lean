module

public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values

/-!
# Meijer $G$-Function Symmetries, Modified Bessel $K_\nu$, and Lower Incomplete Gamma Reductions

This module extends the vertical-contour Mellin–Barnes theory of `Real.meijerG` under standard
Lean axioms with structural symmetries, modified Bessel $K_\nu$ reductions, and the lower
incomplete Gamma reduction.

## Main declarations

* `Complex.meijerGKernel_comp_equiv`, `Real.meijerGSeparated_comp_equiv_iff`,
  `Real.meijerGAbscissa_comp_equiv`, `Real.meijerG_comp_equiv`, `Real.meijerG_shift`:
  block-preserving parameter-permutation invariance and power-shift identity for $G^{m,n}_{p,q}$
  (DLMF 16.19.1–16.19.2).
* `Real.meijerG_zero_one_eq_rpow_mul_exp_neg`: shifted exponential evaluation
  $G^{1,0}_{0,1}(z \mid - ; b_0) = z^{b_0} e^{-z}$.
* `Real.hasMellin_besselK`, `Real.hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt`,
  `Real.meijerG_zero_two_eq_besselK`, `Real.meijerG_zero_two_pos`,
  `Real.continuousOn_meijerG_zero_two`, `Real.hasDerivAt_meijerG_zero_two_zero`,
  `Real.tendsto_meijerG_zero_two_zero_nhdsGT_zero`, `Real.tendsto_meijerG_zero_two_atTop`,
  `Real.integrableOn_rpow_mul_meijerG_zero_two`, `Real.integral_rpow_mul_meijerG_zero_two`:
  complex Heine–Basset Mellin transform of $K_\nu$, exact reduction
  $G^{2,0}_{0,2}(z \mid - ; b_0, b_1) = 2 z^{(b_0 + b_1)/2} K_{b_0 - b_1}(2\sqrt{z})$
  (Gradshteyn–Ryzhik 9.34.3), positivity, continuity, derivative, boundary limits, and Mellin
  moments.
* `Real.hasMellin_lowerIncompleteGamma`, `Real.meijerG_lowerIncompleteGamma`:
  complex Mellin transform and exact reduction
  $G^{1,1}_{1,2}(z \mid 1 ; \alpha, 0) = \gamma(\alpha, z)$ (Prudnikov 8.4.16.1; DLMF 8.14.4).
* `Real.meijerG_zero_two_half_zero`, `Real.meijerG_lowerIncompleteGamma_one`:
  concrete closed-form witnesses at $(b_0, b_1) = (1/2, 0)$ and $\alpha = 1$.

## References

* Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, Melike Erol-Kantarci, *On
  the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of
  RIS-aided Systems*, arXiv:2202.05979 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### Part 1a: Permutation invariance of the Mellin–Barnes kernel -/

/-- Block-preserving parameter-permutation invariance of `Complex.meijerGKernel`: permuting the
first $n$ and last $p - n$ entries of $a$ independently and the first $m$ and last $q - m$ entries
of $b$ independently leaves the Mellin–Barnes kernel unchanged (DLMF 16.19.1). -/
theorem meijerGKernel_comp_equiv (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (e_a : Equiv.Perm (Fin p)) (he_a : ∀ j : Fin p, (e_a j).val < n ↔ j.val < n)
    (e_b : Equiv.Perm (Fin q)) (he_b : ∀ k : Fin q, (e_b k).val < m ↔ k.val < m) (u : ℂ) :
    meijerGKernel m n (a ∘ e_a) (b ∘ e_b) u = meijerGKernel m n a b u := by
  rw [meijerGKernel_def, meijerGKernel_def]
  congr 1
  · calc (∏ k : Fin q, if k.val < m then Gamma ((b ∘ e_b) k + u)
            else (Gamma (1 - (b ∘ e_b) k - u))⁻¹)
        = ∏ k : Fin q, if (e_b k).val < m then Gamma (b (e_b k) + u)
            else (Gamma (1 - b (e_b k) - u))⁻¹ :=
          Finset.prod_congr rfl fun k _ ↦ by simp only [Function.comp_apply, he_b k]
      _ = ∏ k : Fin q, if k.val < m then Gamma (b k + u) else (Gamma (1 - b k - u))⁻¹ :=
          Equiv.prod_comp e_b
            (fun k : Fin q ↦ if k.val < m then Gamma (b k + u) else (Gamma (1 - b k - u))⁻¹)
  · calc (∏ j : Fin p, if j.val < n then Gamma (1 - (a ∘ e_a) j - u)
            else (Gamma ((a ∘ e_a) j + u))⁻¹)
        = ∏ j : Fin p, if (e_a j).val < n then Gamma (1 - a (e_a j) - u)
            else (Gamma (a (e_a j) + u))⁻¹ :=
          Finset.prod_congr rfl fun j _ ↦ by simp only [Function.comp_apply, he_a j]
      _ = ∏ j : Fin p, if j.val < n then Gamma (1 - a j - u) else (Gamma (a j + u))⁻¹ :=
          Equiv.prod_comp e_a
            (fun j : Fin p ↦ if j.val < n then Gamma (1 - a j - u) else (Gamma (a j + u))⁻¹)

end Complex

namespace Real

/-! ### Part 1b: Permutation invariance and power shift for `Real.meijerG` -/

/-- Block-preserving parameter-permutation invariance of `Real.MeijerGSeparated`. -/
theorem meijerGSeparated_comp_equiv_iff (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (e_a : Equiv.Perm (Fin p)) (he_a : ∀ j : Fin p, (e_a j).val < n ↔ j.val < n)
    (e_b : Equiv.Perm (Fin q)) (he_b : ∀ k : Fin q, (e_b k).val < m ↔ k.val < m) :
    MeijerGSeparated m n (a ∘ e_a) (b ∘ e_b) ↔ MeijerGSeparated m n a b := by
  simp only [meijerGSeparated_iff, Function.comp_apply]
  refine ⟨fun ⟨hm, hn, h⟩ ↦ ⟨hm, hn, fun j k hj hk ↦ ?_⟩,
    fun ⟨hm, hn, h⟩ ↦ ⟨hm, hn, fun j k hj hk ↦
      h (e_a j) (e_b k) ((he_a j).mpr hj) ((he_b k).mpr hk)⟩⟩
  have h1 := h (e_a.symm j) (e_b.symm k)
    ((he_a (e_a.symm j)).mp (by simpa using hj))
    ((he_b (e_b.symm k)).mp (by simpa using hk))
  simpa using h1

/-- Block-preserving parameter-permutation invariance of `Real.meijerGAbscissa`. -/
theorem meijerGAbscissa_comp_equiv (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (e_a : Equiv.Perm (Fin p)) (he_a : ∀ j : Fin p, (e_a j).val < n ↔ j.val < n)
    (e_b : Equiv.Perm (Fin q)) (he_b : ∀ k : Fin q, (e_b k).val < m ↔ k.val < m) :
    meijerGAbscissa m n (a ∘ e_a) (b ∘ e_b) = meijerGAbscissa m n a b := by
  rw [meijerGAbscissa_def, meijerGAbscissa_def]
  set sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
  set sn : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < n)
  have hsup : ∀ hsm : sm.Nonempty,
      sm.sup' hsm (fun k ↦ -(b ∘ e_b) k) = sm.sup' hsm (fun k ↦ -b k) := fun hsm ↦ by
    refine le_antisymm (Finset.sup'_le hsm _ fun k hk ↦ ?_) (Finset.sup'_le hsm _ fun k hk ↦ ?_)
    · have hk' : e_b k ∈ sm := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (he_b k).mpr (Finset.mem_filter.mp hk).2⟩
      exact Finset.le_sup' (fun i : Fin q ↦ -b i) hk'
    · have hk' : e_b.symm k ∈ sm := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (he_b (e_b.symm k)).mp (by simpa using (Finset.mem_filter.mp hk).2)⟩
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        Finset.le_sup' (fun i : Fin q ↦ -(b ∘ e_b) i) hk'
  have hinf : ∀ hsn : sn.Nonempty,
      sn.inf' hsn (fun j ↦ 1 - (a ∘ e_a) j) = sn.inf' hsn (fun j ↦ 1 - a j) := fun hsn ↦ by
    refine le_antisymm (Finset.le_inf' hsn _ fun j hj ↦ ?_) (Finset.le_inf' hsn _ fun j hj ↦ ?_)
    · have hj' : e_a.symm j ∈ sn := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (he_a (e_a.symm j)).mp (by simpa using (Finset.mem_filter.mp hj).2)⟩
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        Finset.inf'_le (fun i : Fin p ↦ 1 - (a ∘ e_a) i) hj'
    · have hj' : e_a j ∈ sn := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (he_a j).mpr (Finset.mem_filter.mp hj).2⟩
      exact Finset.inf'_le (fun i : Fin p ↦ 1 - a i) hj'
  dsimp only
  split_ifs with hsm hsn hsn'
  · rw [hsup hsm, hinf hsn]
  · rw [hsup hsm]
  · rw [hinf hsn']
  · rfl

/-- Block-preserving parameter-permutation invariance of `Real.meijerG` (DLMF 16.19.1). -/
theorem meijerG_comp_equiv (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (e_a : Equiv.Perm (Fin p)) (he_a : ∀ j : Fin p, (e_a j).val < n ↔ j.val < n)
    (e_b : Equiv.Perm (Fin q)) (he_b : ∀ k : Fin q, (e_b k).val < m ↔ k.val < m) (z : ℝ) :
    meijerG m n (a ∘ e_a) (b ∘ e_b) z = meijerG m n a b z := by
  have hK : Complex.meijerGKernel m n (fun j ↦ ((a ∘ e_a) j : ℂ)) (fun k ↦ ((b ∘ e_b) k : ℂ)) =
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) :=
    funext fun u ↦ Complex.meijerGKernel_comp_equiv m n
      (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) e_a he_a e_b he_b u
  simp only [meijerG_def, meijerGSeparated_comp_equiv_iff m n a b e_a he_a e_b he_b,
    meijerGAbscissa_comp_equiv m n a b e_a he_a e_b he_b, hK]

private lemma meijerGSeparated_shift_iff (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (c : ℝ) :
    MeijerGSeparated m n (fun j ↦ a j + c) (fun k ↦ b k + c) ↔ MeijerGSeparated m n a b := by
  simp only [meijerGSeparated_iff]
  refine ⟨fun ⟨hm, hn, h⟩ ↦ ⟨hm, hn, fun j k hj hk ↦ by linarith [h j k hj hk]⟩,
    fun ⟨hm, hn, h⟩ ↦ ⟨hm, hn, fun j k hj hk ↦ by linarith [h j k hj hk]⟩⟩

private lemma meijerGAbscissa_shift (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (c : ℝ)
    (hmn : (0 < m ∧ 0 < q) ∨ (0 < n ∧ 0 < p)) :
    meijerGAbscissa m n (fun j ↦ a j + c) (fun k ↦ b k + c) = meijerGAbscissa m n a b - c := by
  rw [meijerGAbscissa_def, meijerGAbscissa_def]
  set sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
  set sn : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < n)
  have hsup : ∀ hsm : sm.Nonempty,
      sm.sup' hsm (fun k ↦ -(b k + c)) = sm.sup' hsm (fun k ↦ -b k) - c := fun hsm ↦ by
    refine le_antisymm (Finset.sup'_le hsm _ fun k hk ↦ ?_) ?_
    · linarith [Finset.le_sup' (fun i : Fin q ↦ -b i) hk]
    · have hle : sm.sup' hsm (fun k ↦ -b k) ≤ sm.sup' hsm (fun k ↦ -(b k + c)) + c :=
        Finset.sup'_le hsm _ fun k hk ↦
          by linarith [Finset.le_sup' (fun i : Fin q ↦ -(b i + c)) hk]
      linarith
  have hinf : ∀ hsn : sn.Nonempty,
      sn.inf' hsn (fun j ↦ 1 - (a j + c)) = sn.inf' hsn (fun j ↦ 1 - a j) - c := fun hsn ↦ by
    refine le_antisymm ?_ (Finset.le_inf' hsn _ fun j hj ↦ ?_)
    · have hle : sn.inf' hsn (fun j ↦ 1 - (a j + c)) + c ≤ sn.inf' hsn (fun j ↦ 1 - a j) :=
        Finset.le_inf' hsn _ fun j hj ↦
          by linarith [Finset.inf'_le (fun i : Fin p ↦ 1 - (a i + c)) hj]
      linarith
    · linarith [Finset.inf'_le (fun i : Fin p ↦ 1 - a i) hj]
  dsimp only
  split_ifs with hsm hsn hsn'
  · rw [hsup hsm, hinf hsn]; ring
  · rw [hsup hsm]; ring
  · rw [hinf hsn']; ring
  · exfalso
    rcases hmn with ⟨hm, hq⟩ | ⟨hn, hp⟩
    · exact hsm ⟨⟨0, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    · exact hsn' ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩

private lemma meijerGKernel_shift (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (c : ℝ)
    (u : ℂ) :
    Complex.meijerGKernel m n (fun j ↦ ((a j + c : ℝ) : ℂ)) (fun k ↦ ((b k + c : ℝ) : ℂ))
        (u - (c : ℂ)) =
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) u := by
  rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_ <;> split_ifs <;>
    simp only [Complex.ofReal_add]
  · congr 1; ring
  · congr 2; ring
  · congr 1; ring
  · congr 2; ring

/-- Power-shift identity for `Real.meijerG` (DLMF 16.19.2): for $z > 0$, $c \in \mathbb{R}$, and
at least one active Gamma factor ($0 < m, q$ or $0 < n, p$),
$G^{m,n}_{p,q}(z \mid a + c ; b + c) = z^c G^{m,n}_{p,q}(z \mid a ; b)$. -/
theorem meijerG_shift (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) (c : ℝ) {z : ℝ}
    (hz : 0 < z) (hmn : (0 < m ∧ 0 < q) ∨ (0 < n ∧ 0 < p)) :
    meijerG m n (fun j ↦ a j + c) (fun k ↦ b k + c) z = z ^ c * meijerG m n a b z := by
  by_cases hsep : MeijerGSeparated m n a b
  · have hsep' : MeijerGSeparated m n (fun j ↦ a j + c) (fun k ↦ b k + c) :=
      (meijerGSeparated_shift_iff m n a b c).mpr hsep
    rw [meijerG_of_pos hz hsep', meijerG_of_pos hz hsep, meijerGAbscissa_shift m n a b c hmn]
    set σ : ℝ := meijerGAbscissa m n a b
    have hinv : mellinInv (σ - c) (Complex.meijerGKernel m n
          (fun j ↦ ((a j + c : ℝ) : ℂ)) (fun k ↦ ((b k + c : ℝ) : ℂ))) z =
        ((z ^ c : ℝ) : ℂ) * mellinInv σ (Complex.meijerGKernel m n
          (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) z := by
      simp only [mellinInv, Complex.real_smul]
      rw [mul_left_comm ((z ^ c : ℝ) : ℂ)]
      congr 1; rw [← integral_const_mul]
      refine congrArg (fun f : ℝ → ℂ ↦ ∫ t : ℝ, f t) (funext fun t ↦ ?_)
      have hu : (((σ - c : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          ((σ : ℂ) + (t : ℂ) * Complex.I) - (c : ℂ) := by push_cast; ring
      rw [smul_eq_mul, smul_eq_mul, hu, meijerGKernel_shift m n a b c, ← mul_assoc,
        Complex.ofReal_cpow hz.le,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
      congr 2; ring
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · have hsep' : ¬ MeijerGSeparated m n (fun j ↦ a j + c) (fun k ↦ b k + c) :=
      fun h ↦ hsep ((meijerGSeparated_shift_iff m n a b c).mp h)
    rw [meijerG_of_not_separated hsep', meijerG_of_not_separated hsep, mul_zero]

/-! ### Part 2: Exponential and modified Bessel $K_\nu$ reductions -/

/-- Shifted exponential reduction $G^{1,0}_{0,1}(z \mid - ; b_0) = z^{b_0} e^{-z}$ for $z > 0$. -/
theorem meijerG_zero_one_eq_rpow_mul_exp_neg (b₀ : ℝ) {z : ℝ} (hz : 0 < z) :
    meijerG 1 0 ![] ![b₀] z = z ^ b₀ * Real.exp (-z) := by
  have ha : (fun j : Fin 0 ↦ (![] j : ℝ) + b₀) = ![] := funext fun j ↦ Fin.elim0 j
  have hb : (fun k : Fin 1 ↦ (![0] k : ℝ) + b₀) = ![b₀] := by
    funext k; fin_cases k; simp
  have h := meijerG_shift 1 0 ![] ![0] b₀ hz (Or.inl ⟨zero_lt_one, zero_lt_one⟩)
  rwa [ha, hb, meijerG_exp_neg hz] at h

private lemma measurable_cpow_pair {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ f a ^ g a := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

private lemma measurable_cpow_const_ofReal (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c :=
  measurable_cpow_pair Complex.continuous_ofReal.measurable measurable_const

private lemma abs_deriv_smul_beta_pullback_complex (a b : ℂ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |((1 - v) ^ 2)⁻¹| •
      (((v / (1 - v) : ℝ) : ℂ) ^ (a - 1) * (((1 + v / (1 - v) : ℝ) : ℂ) ^ (-(a + b)))) =
        (v : ℂ) ^ (a - 1) * (1 - (v : ℂ)) ^ (b - 1) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h1v_eq : (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) := by push_cast; rfl
  have h1v_ne : (1 - (v : ℂ)) ≠ 0 := h1v_eq ▸ Complex.ofReal_ne_zero.mpr h1v.ne'
  have h1_add : 1 + v / (1 - v) = (1 - v)⁻¹ := by field_simp [h1v.ne']; ring
  have hinv_cpow : ∀ w : ℂ, (((1 - v)⁻¹ : ℝ) : ℂ) ^ w = (1 - (v : ℂ)) ^ (-w) := fun w ↦ by
    rw [Complex.ofReal_inv, ← h1v_eq, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦
      absurd (by rw [h1v_eq, Complex.arg_ofReal_of_nonneg h1v.le] at harg; exact harg)
        Real.pi_ne_zero.symm, ← Complex.cpow_neg]
  have hdiv_c : (((v / (1 - v) : ℝ) : ℂ) ^ (a - 1)) =
      (v : ℂ) ^ (a - 1) * (1 - (v : ℂ)) ^ (-(a - 1)) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow hv.1.le, hinv_cpow]
  rw [Complex.real_smul, abs_of_nonneg (by positivity), h1_add, hinv_cpow, neg_neg, hdiv_c,
    Complex.ofReal_inv, Complex.ofReal_pow, ← h1v_eq,
    show ((1 - (v : ℂ)) ^ 2)⁻¹ = (1 - (v : ℂ)) ^ (-2 : ℂ) by
      rw [← Complex.cpow_ofNat, ← Complex.cpow_neg],
    mul_left_comm ((1 - (v : ℂ)) ^ (-2 : ℂ)), mul_assoc,
    ← Complex.cpow_add _ _ h1v_ne, ← Complex.cpow_add _ _ h1v_ne]
  congr 2; ring

private lemma integral_Ioi_cpow_mul_one_add_cpow {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ w in Ioi (0 : ℝ), (w : ℂ) ^ (a - 1) * ((1 + w : ℝ) : ℂ) ^ (-(a + b)) =
      Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b) := by
  have hchart : (fun v : ℝ ↦ v / (1 - v)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  have hbeta : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (a - 1) * (1 - (v : ℂ)) ^ (b - 1) =
      Complex.betaIntegral a b := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [← hchart,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun v hv ↦ (TauCeti.hasDerivAt_div_one_sub hv.2.ne).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
    setIntegral_congr_fun measurableSet_Ioo
      (fun v hv ↦ abs_deriv_smul_beta_pullback_complex a b hv),
    hbeta, Complex.Gamma_mul_Gamma_eq_betaIntegral ha hb,
    mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero_of_re_pos (by simp [Complex.add_re]; linarith))]

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma cosh_cpow_neg_mul_exp_eq (ν : ℝ) (u : ℂ) (t : ℝ) :
    |2 * Real.exp (2 * t)| • ((2 : ℂ) ^ (u - 1) *
        (((Real.exp (2 * t) : ℝ) : ℂ) ^ ((u + (ν : ℂ)) / 2 - 1) *
          ((1 + Real.exp (2 * t) : ℝ) : ℂ) ^ (-u))) =
      ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.exp (ν * t) : ℝ) : ℂ) := by
  have hcosh : Real.cosh t = (2⁻¹ * (Real.exp t)⁻¹) * (1 + Real.exp (2 * t)) := by
    rw [Real.cosh_eq, show 2 * t = t + t by ring, Real.exp_add, Real.exp_neg]
    field_simp [(Real.exp_pos t).ne']; ring
  have hinv_cpow : ∀ {r : ℝ}, 0 < r → (((r⁻¹ : ℝ) : ℂ) ^ (-u)) = (r : ℂ) ^ u := fun {r} hr ↦ by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦
      absurd (by rw [Complex.arg_ofReal_of_nonneg hr.le] at harg; exact harg)
        Real.pi_ne_zero.symm, ← Complex.cpow_neg, neg_neg]
  have h1 : ((Real.cosh t : ℝ) : ℂ) ^ (-u) =
      (2 : ℂ) ^ u * ((Real.exp t : ℝ) : ℂ) ^ u * ((1 + Real.exp (2 * t) : ℝ) : ℂ) ^ (-u) := by
    rw [hcosh, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (by positivity), Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (by positivity),
      hinv_cpow two_pos, hinv_cpow (Real.exp_pos t)]
    norm_cast
  have h2u : (2 : ℂ) ^ u = 2 * (2 : ℂ) ^ (u - 1) := by
    conv_lhs => rw [show u = 1 + (u - 1) by ring, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one]
  have hexp_cpow : ∀ (r : ℝ) (w : ℂ),
      ((Real.exp r : ℝ) : ℂ) ^ w = Complex.exp ((r : ℂ) * w) := fun r w ↦ by
    rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  have hexp_eq : ((Real.exp (2 * t) : ℝ) : ℂ) *
        ((Real.exp (2 * t) : ℝ) : ℂ) ^ ((u + (ν : ℂ)) / 2 - 1) =
      ((Real.exp t : ℝ) : ℂ) ^ u * ((Real.exp (ν * t) : ℝ) : ℂ) := by
    rw [hexp_cpow, hexp_cpow, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2e : ((2 * Real.exp (2 * t) : ℝ) : ℂ) = (2 : ℂ) * ((Real.exp (2 * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]; norm_cast
  rw [Complex.real_smul, abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * t)), h2e, h1, h2u]
  linear_combination ((1 + Real.exp (2 * t) : ℝ) : ℂ) ^ (-u) * (2 * (2 : ℂ) ^ (u - 1) * hexp_eq)

private lemma exp_two_mul_image_univ :
    (fun t : ℝ ↦ Real.exp (2 * t)) '' (univ : Set ℝ) = Ioi 0 := by
  ext w; simp only [mem_image, mem_univ, true_and, mem_Ioi]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ Real.exp_pos _, fun hw ↦ ⟨Real.log w / 2, by
    rw [show 2 * (Real.log w / 2) = Real.log w by ring, Real.exp_log hw]⟩⟩

private lemma hasDerivWithinAt_exp_two_mul (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * t)) univ t :=
  (((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.congr_deriv (by ring)).hasDerivWithinAt

private lemma integrable_cosh_cpow_neg_mul_exp (ν : ℝ) {u : ℂ} (hu : |ν| < u.re) :
    Integrable (fun t : ℝ ↦ ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.exp (ν * t) : ℝ) : ℂ)) := by
  have hbeta : IntegrableOn (fun w : ℝ ↦
        (2 : ℝ) ^ (u.re - 1) * (w ^ ((u.re + ν) / 2 - 1) *
          (1 + w) ^ (-((u.re + ν) / 2 + (u.re - ν) / 2)))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow (by linarith [(abs_lt.mp hu).1])
      (by linarith [(abs_lt.mp hu).2])).const_mul ((2 : ℝ) ^ (u.re - 1))
  rw [← exp_two_mul_image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun t _ ↦ hasDerivWithinAt_exp_two_mul t)
    (fun _ _ _ _ ht ↦ by linarith [Real.exp_injective ht])] at hbeta
  have hnorm_int : Integrable (fun t : ℝ ↦ (Real.cosh t) ^ (-u.re) * Real.exp (ν * t)) := by
    refine integrableOn_univ.mp (hbeta.congr_fun (fun t _ ↦ ?_) MeasurableSet.univ)
    have hc := congrArg (fun z : ℂ ↦ ‖z‖) (cosh_cpow_neg_mul_exp_eq ν (u.re : ℂ) t)
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := rfl
    rw [h2, Complex.real_smul, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * t)),
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos two_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : 0 < 1 + Real.exp (2 * t)),
      Complex.norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos t)] at hc
    simpa only [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (2 * t)),
      Complex.ofReal_ofNat, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.div_ofNat_re, Complex.add_re, Complex.neg_re,
      show (u.re + ν) / 2 + (u.re - ν) / 2 = u.re by ring] using hc
  refine hnorm_int.mono'
    ((((measurable_cpow_const_ofReal (-u)).comp Real.continuous_cosh.measurable).mul
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      ).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos t), Complex.neg_re,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integral_univ_cosh_cpow_neg_mul_exp (ν : ℝ) {u : ℂ} (hu : |ν| < u.re) :
    ∫ t : ℝ, ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.exp (ν * t) : ℝ) : ℂ) =
      (2 : ℂ) ^ (u - 1) *
        (Complex.Gamma ((u + (ν : ℂ)) / 2) * Complex.Gamma ((u - (ν : ℂ)) / 2) /
          Complex.Gamma u) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ hasDerivWithinAt_exp_two_mul t)
    (fun _ _ _ _ ht ↦ by linarith [Real.exp_injective ht])
    (fun w : ℝ ↦ (2 : ℂ) ^ (u - 1) *
      ((w : ℂ) ^ ((u + (ν : ℂ)) / 2 - 1) * ((1 + w : ℝ) : ℂ) ^ (-u)))
  have ha : 0 < ((u + (ν : ℂ)) / 2).re := by
    simp [Complex.add_re]; linarith [(abs_lt.mp hu).1]
  have hb : 0 < ((u - (ν : ℂ)) / 2).re := by
    simp [Complex.sub_re]; linarith [(abs_lt.mp hu).2]
  have hab : (u + (ν : ℂ)) / 2 + (u - (ν : ℂ)) / 2 = u := by ring
  rw [exp_two_mul_image_univ, integral_const_mul,
    show (∫ w in Ioi (0 : ℝ), (w : ℂ) ^ ((u + (ν : ℂ)) / 2 - 1) * ((1 + w : ℝ) : ℂ) ^ (-u)) =
      Complex.Gamma ((u + (ν : ℂ)) / 2) * Complex.Gamma ((u - (ν : ℂ)) / 2) / Complex.Gamma u by
        simpa [hab] using integral_Ioi_cpow_mul_one_add_cpow ha hb,
    setIntegral_congr_fun MeasurableSet.univ (fun t _ ↦ cosh_cpow_neg_mul_exp_eq ν u t),
    setIntegral_univ] at hsub
  exact hsub.symm

private lemma integral_Ioi_cosh_cpow_neg_mul_cosh (ν : ℝ) {u : ℂ} (hu : |ν| < u.re) :
    ∫ t in Ioi (0 : ℝ), ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.cosh (ν * t) : ℝ) : ℂ) =
      (2 : ℂ) ^ (u - 2) *
        (Complex.Gamma ((u + (ν : ℂ)) / 2) * Complex.Gamma ((u - (ν : ℂ)) / 2) /
          Complex.Gamma u) := by
  let F : ℝ → ℂ := fun t ↦ ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.cosh (ν * t) : ℝ) : ℂ)
  have hF_int : Integrable F := by
    have h := ((integrable_cosh_cpow_neg_mul_exp ν hu).add
      (integrable_cosh_cpow_neg_mul_exp (-ν) (by rwa [abs_neg]))).div_const 2
    refine h.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F, Pi.add_apply]; rw [Real.cosh_eq (ν * t), neg_mul]; push_cast; ring
  have hsplit : (∫ t : ℝ, F t) = (∫ t in Iic (0 : ℝ), F t) + ∫ t in Ioi (0 : ℝ), F t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn]
  have hIic : (∫ t in Iic (0 : ℝ), F t) = ∫ t in Ioi (0 : ℝ), F t := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [F, Real.cosh_neg, mul_neg]
  have habs : (∫ t : ℝ, F t) = 2 * ∫ t in Ioi (0 : ℝ), F t := by
    rw [hsplit, hIic, two_mul]
  have hsum : (∫ t : ℝ, F t) =
      ((∫ t : ℝ, ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.exp (ν * t) : ℝ) : ℂ)) +
        ∫ t : ℝ, ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.exp ((-ν) * t) : ℝ) : ℂ)) / 2 := by
    rw [← integral_add (integrable_cosh_cpow_neg_mul_exp ν hu)
      (integrable_cosh_cpow_neg_mul_exp (-ν) (by rwa [abs_neg])), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F, Pi.add_apply]; rw [Real.cosh_eq (ν * t), neg_mul]; push_cast; ring
  have h2u : (2 : ℂ) ^ (u - 1) = 2 * (2 : ℂ) ^ (u - 2) := by
    conv_lhs => rw [show u - 1 = 1 + (u - 2) by ring, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one]
  rw [hsum, integral_univ_cosh_cpow_neg_mul_exp ν hu,
    integral_univ_cosh_cpow_neg_mul_exp (-ν) (by rwa [abs_neg])] at habs
  simp only [Complex.ofReal_neg, show (u + -(ν : ℂ)) / 2 = (u - (ν : ℂ)) / 2 by ring,
    show (u - -(ν : ℂ)) / 2 = (u + (ν : ℂ)) / 2 by ring,
    mul_comm (Complex.Gamma ((u - (ν : ℂ)) / 2)) (Complex.Gamma ((u + (ν : ℂ)) / 2)), h2u] at habs
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination -habs)

private lemma integral_cpow_mul_exp_neg_mul_cosh (ν : ℝ) {u : ℂ} (hu : 0 < u.re) (t : ℝ) :
    ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (u - 1) * ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ) =
      Complex.Gamma u * (((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.cosh (ν * t) : ℝ) : ℂ)) := by
  have hm := mellin_comp_mul_left (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) u (Real.cosh_pos t)
  have hGamma : mellin (fun x : ℝ ↦ (Real.exp (-x) : ℂ)) u = Complex.Gamma u := by
    rw [Complex.Gamma_eq_integral hu, Complex.GammaIntegral, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  rw [hGamma, mellin, smul_eq_mul] at hm
  have hcongr : (∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (u - 1) * ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ)) =
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) • (Real.exp (-(Real.cosh t * x)) : ℂ)) *
        ((Real.cosh (ν * t) : ℝ) : ℂ) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, Complex.ofReal_mul, mul_assoc]; congr 3; ring_nf
  rw [hcongr, hm]; ring

private lemma integrable_mellin_besselK_prod_complex (ν : ℝ) {u : ℂ} (hu : |ν| < u.re) :
    Integrable (Function.uncurry fun x t : ℝ ↦
        (x : ℂ) ^ (u - 1) * ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hu_pos : 0 < u.re := (abs_nonneg ν).trans_lt hu
  have hmeas : Measurable (Function.uncurry fun x t : ℝ ↦
      (x : ℂ) ^ (u - 1) * ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ)) :=
    ((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp (by fun_prop))
  rw [MeasureTheory.integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hreal : IntegrableOn (fun x : ℝ ↦
        x ^ (u.re - 1) * (Real.exp (-x * Real.cosh t) * Real.cosh (ν * t))) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := u.re - 1) (b := Real.cosh t)
          (by linarith) one_pos (Real.cosh_pos t)).mul_const (Real.cosh (ν * t)))
        (fun x _ ↦ by rw [Real.rpow_one]; ring_nf) measurableSet_Ioi
    refine hreal.mono' ((measurable_cpow_const_ofReal (u - 1)).mul
      (Complex.continuous_ofReal.measurable.comp (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Function.uncurry_apply_pair, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
      Complex.sub_re, Complex.one_re, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
  · have hcoshint : IntegrableOn (fun t : ℝ ↦
        Real.Gamma u.re * ((Real.cosh t) ^ (-u.re) * Real.cosh (ν * t))) (Ioi 0) := by
      have h1 := ((integrable_cosh_cpow_neg_mul_exp ν hu).norm.add
        (integrable_cosh_cpow_neg_mul_exp (-ν) (by rwa [abs_neg])).norm).div_const 2
      refine IntegrableOn.congr_fun (h1.integrableOn.const_mul (Real.Gamma u.re))
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply]
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Real.cosh_pos t), Complex.neg_re,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul, Real.cosh_eq (ν * t)]
      ring
    refine hcoshint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have hgamma := integral_rpow_mul_exp_neg_mul_Ioi hu_pos (Real.cosh_pos t)
    rw [one_div, Real.inv_rpow (Real.cosh_pos t).le, ← Real.rpow_neg (Real.cosh_pos t).le] at hgamma
    have hinner : ∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ (u - 1) *
          ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ)‖ =
        (∫ x in Ioi (0 : ℝ), x ^ (u.re - 1) * Real.exp (-(Real.cosh t * x))) *
          Real.cosh (ν * t) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
        Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
      ring_nf
    rw [show (fun x : ℝ ↦ ‖Function.uncurry (fun x t : ℝ ↦ (x : ℂ) ^ (u - 1) *
          ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ)) (x, t)‖) =
        (fun x : ℝ ↦ ‖(x : ℂ) ^ (u - 1) *
          ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ)‖) from rfl,
      hinner, hgamma]; ring

/-- Complex Heine–Basset Mellin transform of Macdonald's modified Bessel function `Real.besselK`:
for $|ν| < \mathrm{Re}(u)$,
$\mathcal{M}[K_\nu](u) = 2^{u - 2} \Gamma((u - \nu)/2) \Gamma((u + \nu)/2)$. -/
theorem hasMellin_besselK {ν : ℝ} {u : ℂ} (hu : |ν| < u.re) :
    HasMellin (fun x : ℝ ↦ (besselK ν x : ℂ)) u
      ((2 : ℂ) ^ (u - 2) * Complex.Gamma ((u - (ν : ℂ)) / 2) *
        Complex.Gamma ((u + (ν : ℂ)) / 2)) := by
  have hu_pos : 0 < u.re := (abs_nonneg ν).trans_lt hu
  have hprod := integrable_mellin_besselK_prod_complex ν hu
  have hlhs : ∀ x ∈ Ioi (0 : ℝ),
      ∫ t in Ioi (0 : ℝ),
        (x : ℂ) ^ (u - 1) * ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ) =
      (x : ℂ) ^ (u - 1) • (besselK ν x : ℂ) := fun x _ ↦ by
    rw [integral_const_mul, integral_ofReal_complex, besselK_def, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine hprod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hlhs x hx
  · rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hlhs,
      MeasureTheory.integral_integral_swap hprod]
    have hrhs : (∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (u - 1) * ((Real.exp (-x * Real.cosh t) * Real.cosh (ν * t) : ℝ) : ℂ)) =
        Complex.Gamma u * ∫ t in Ioi (0 : ℝ),
          ((Real.cosh t : ℝ) : ℂ) ^ (-u) * ((Real.cosh (ν * t) : ℝ) : ℂ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        integral_cpow_mul_exp_neg_mul_cosh ν hu_pos t
    rw [hrhs, integral_Ioi_cosh_cpow_neg_mul_cosh ν hu]
    have hΓne : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu_pos
    field_simp [hΓne]

/-- Scaled modified Bessel Mellin transform: for $b_0, b_1 \in \mathbb{R}$ and
$\max(-b_0, -b_1) < \mathrm{Re}(u)$,
$\mathcal{M}[x \mapsto 2 x^{(b_0 + b_1)/2} K_{b_0 - b_1}(2\sqrt{x})](u) =
\Gamma(b_0 + u)\,\Gamma(b_1 + u)$. -/
theorem hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt (b₀ b₁ : ℝ) {u : ℂ}
    (hu : max (-b₀) (-b₁) < u.re) :
    HasMellin
      (fun x : ℝ ↦
        ((2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x) : ℝ) : ℂ))
      u (Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u)) := by
  let v : ℂ := u + (((b₀ + b₁) / 2 : ℝ) : ℂ)
  have h2v : |b₀ - b₁| < (2 * v).re := by
    rw [abs_lt]
    have hre : (2 * v).re = 2 * u.re + b₀ + b₁ := by dsimp [v]; simp; ring
    have h0 : -b₀ < u.re := (le_max_left _ _).trans_lt hu
    have h1 : -b₁ < u.re := (le_max_right _ _).trans_lt hu
    constructor <;> linarith
  have hK := hasMellin_besselK (ν := b₀ - b₁) (u := 2 * v) h2v
  let g : ℝ → ℂ := fun y ↦ (besselK (b₀ - b₁) (2 * y) : ℂ)
  have hg_conv : MellinConvergent (fun x : ℝ ↦ g (x ^ (1 / 2 : ℝ))) v := by
    rw [MellinConvergent.comp_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show v / ((1 / 2 : ℝ) : ℂ) = 2 * v by push_cast; ring]
    exact (MellinConvergent.comp_mul_left (two_pos : (0 : ℝ) < 2)).mpr hK.1
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      (x : ℂ) ^ (u - 1) •
        ((2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x) : ℝ) : ℂ) =
      (x : ℂ) ^ (v - 1) • ((2 : ℂ) • g (x ^ (1 / 2 : ℝ))) := fun x (hx : 0 < x) ↦ by
    dsimp only [g, v]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.sqrt_eq_rpow]
    push_cast
    rw [Complex.ofReal_cpow hx.le]
    push_cast
    have hpow : (x : ℂ) ^ (u - 1) * (x : ℂ) ^ (((b₀ : ℂ) + (b₁ : ℂ)) / 2) =
        (x : ℂ) ^ (u + ((b₀ : ℂ) + (b₁ : ℂ)) / 2 - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]; congr 1; ring
    linear_combination (2 : ℂ) * (besselK (b₀ - b₁) (2 * x ^ (1 / 2 : ℝ)) : ℂ) * hpow
  refine ⟨(hg_conv.const_smul (2 : ℂ)).congr_fun (fun x hx ↦ (hcongr x hx).symm)
    measurableSet_Ioi, ?_⟩
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr,
    show (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (v - 1) • ((2 : ℂ) • g (x ^ (1 / 2 : ℝ)))) =
      (2 : ℂ) • mellin (fun x : ℝ ↦ g (x ^ (1 / 2 : ℝ))) v by
        rw [mellin, ← integral_smul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ smul_comm _ _ _,
    mellin_comp_rpow, show |(1 / 2 : ℝ)|⁻¹ = (2 : ℝ) by norm_num,
    show v / ((1 / 2 : ℝ) : ℂ) = 2 * v by push_cast; ring,
    mellin_comp_mul_left (fun y ↦ (besselK (b₀ - b₁) y : ℂ)) (2 * v) two_pos, hK.2,
    Complex.real_smul, smul_eq_mul, smul_eq_mul]
  have hpow : (2 : ℂ) * ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ (-(2 * v)) * (2 : ℂ) ^ (2 * v - 2) = 1 := by
    push_cast
    rw [show (2 : ℂ) * 2 = (2 : ℂ) ^ (2 : ℂ) by norm_num, mul_assoc ((2 : ℂ) ^ (2 : ℂ)),
      ← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero,
      show (2 : ℂ) + (-(2 * v) + (2 * v - 2)) = 0 by ring, Complex.cpow_zero]
  have harg1 : (2 * v - ((b₀ - b₁ : ℝ) : ℂ)) / 2 = (b₁ : ℂ) + u := by
    dsimp [v]; push_cast; ring
  have harg2 : (2 * v + ((b₀ - b₁ : ℝ) : ℂ)) / 2 = (b₀ : ℂ) + u := by
    dsimp [v]; push_cast; ring
  rw [harg1, harg2]
  linear_combination Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) * hpow

private lemma continuous_gamma_vertical_shift {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma verticalIntegrable_gamma_add_mul_gamma_add {b₀ b₁ σ : ℝ} (h₀ : -b₀ < σ)
    (h₁ : -b₁ < σ) :
    Complex.VerticalIntegrable
      (fun u : ℂ ↦ Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u)) σ := by
  have h1 : Integrable (fun t : ℝ ↦
      Complex.Gamma (((b₀ + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1' : Integrable (fun t : ℝ ↦
      Complex.Gamma ((b₀ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
    simpa [Complex.ofReal_add, add_assoc] using h1
  have hcont2 : Continuous (fun t : ℝ ↦
      Complex.Gamma ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_gamma_vertical_shift (show 0 < b₁ + σ by linarith)).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  refine (h1'.norm.const_mul (Real.Gamma (b₁ + σ))).mono'
    (h1'.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  have hre : 0 < ((b₁ : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by simp; linarith
  exact mul_le_mul_of_nonneg_right
    (by simpa [add_assoc] using Complex.norm_Gamma_le_Gamma_re hre) (norm_nonneg _)

/-- Modified Bessel $K_\nu$ reduction for `Real.meijerG` (Gradshteyn–Ryzhik 9.34.3): for all
$b_0, b_1 \in \mathbb{R}$ and $z > 0$,
$G^{2,0}_{0,2}(z \mid - ; b_0, b_1) = 2 z^{(b_0 + b_1)/2} K_{b_0 - b_1}(2\sqrt{z})$. -/
theorem meijerG_zero_two_eq_besselK (b₀ b₁ : ℝ) {z : ℝ} (hz : 0 < z) :
    meijerG 2 0 ![] ![b₀, b₁] z =
      2 * z ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt z) := by
  have hsep : MeijerGSeparated 2 0 ![] ![b₀, b₁] :=
    meijerGSeparated_iff.mpr ⟨le_rfl, le_rfl, fun _ _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
  set σ : ℝ := meijerGAbscissa 2 0 ![] ![b₀, b₁]
  have hσ0 : -b₀ < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσ1 : -b₁ < σ := by simpa using hvalid.2.2.1 1 (by decide)
  have hσmax : max (-b₀) (-b₁) < σ := max_lt hσ0 hσ1
  have hK : ∀ u : ℂ, Complex.meijerGKernel 2 0 (fun j : Fin 0 ↦ ((![] j : ℝ) : ℂ))
      (fun k : Fin 2 ↦ ((![b₀, b₁] k : ℝ) : ℂ)) u =
      Complex.Gamma ((b₀ : ℂ) + u) * Complex.Gamma ((b₁ : ℂ) + u) := fun u ↦ by
    rw [Complex.meijerGKernel_def, Fin.prod_univ_two, Fin.prod_univ_zero]
    simp
  have hcont : ContinuousAt
      (fun x : ℝ ↦ 2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x)) z := by
    have h1 : ContinuousAt (fun x : ℝ ↦ 2 * x ^ ((b₀ + b₁) / 2)) z :=
      continuousAt_const.mul ((continuousAt_id.rpow_const (Or.inl hz.ne')))
    have h2 : ContinuousAt (fun x : ℝ ↦ besselK (b₀ - b₁) (2 * Real.sqrt x)) z :=
      ContinuousAt.comp (f := fun x : ℝ ↦ 2 * Real.sqrt x) (g := besselK (b₀ - b₁))
        ((contDiffOn_besselK_Ioi (b₀ - b₁)).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds (by positivity : 0 < 2 * Real.sqrt z)))
        (by fun_prop)
    exact h1.mul h2
  have hconv : MellinConvergent
      (fun x : ℝ ↦ ((2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x) : ℝ) : ℂ)) σ :=
    (hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt b₀ b₁ (u := (σ : ℂ)) (by simpa using hσmax)).1
  have hmellin : ∀ t : ℝ,
      mellin (fun x : ℝ ↦
        ((2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x) : ℝ) : ℂ))
        ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 2 0 (fun j : Fin 0 ↦ ((![] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![b₀, b₁] k : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    rw [(hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt b₀ b₁
      (u := (σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσmax])).2, hK]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 2 0 (fun j : Fin 0 ↦ ((![] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![b₀, b₁] k : ℝ) : ℂ))) σ :=
    (verticalIntegrable_gamma_add_mul_gamma_add hσ0 hσ1).congr
      (Eventually.of_forall fun _ ↦ (hK _).symm)
  exact meijerG_eq_of_mellin hz hsep hcont hconv hmellin hvert

/-- Strict positivity of $G^{2,0}_{0,2}(z \mid - ; b_0, b_1)$ on $(0, \infty)$. -/
theorem meijerG_zero_two_pos (b₀ b₁ : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < meijerG 2 0 ![] ![b₀, b₁] z := by
  rw [meijerG_zero_two_eq_besselK b₀ b₁ hz]
  exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hz _))
    (besselK_pos _ (by positivity))

/-- Continuity of $z \mapsto G^{2,0}_{0,2}(z \mid - ; b_0, b_1)$ on $(0, \infty)$. -/
theorem continuousOn_meijerG_zero_two (b₀ b₁ : ℝ) :
    ContinuousOn (fun z ↦ meijerG 2 0 ![] ![b₀, b₁] z) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun z ↦
      2 * z ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt z)) ?_
    (fun z (hz : 0 < z) ↦ meijerG_zero_two_eq_besselK b₀ b₁ hz)
  refine (continuousOn_const.mul
      (continuousOn_id.rpow_const fun z (hz : 0 < z) ↦ Or.inl hz.ne')).mul
    ((contDiffOn_besselK_Ioi (b₀ - b₁)).continuousOn.comp
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn)
      fun z (hz : 0 < z) ↦ mem_Ioi.mpr (by positivity))

/-- Differentiation formula for $G^{2,0}_{0,2}(z \mid - ; b_0, 0)$ on $(0, \infty)$:
$\frac{\mathrm{d}}{\mathrm{d}z} G^{2,0}_{0,2}(z \mid - ; b_0, 0) =
-G^{2,0}_{0,2}(z \mid - ; b_0 - 1, 0)$. -/
theorem hasDerivAt_meijerG_zero_two_zero (b₀ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x ↦ meijerG 2 0 ![] ![b₀, 0] x) (-meijerG 2 0 ![] ![b₀ - 1, 0] z) z := by
  have hev : (fun x ↦ meijerG 2 0 ![] ![b₀, 0] x) =ᶠ[𝓝 z]
      fun x ↦ 2 * x ^ (b₀ / 2) * besselK b₀ (2 * Real.sqrt x) := by
    filter_upwards [eventually_gt_nhds hz] with x hx
    simpa using meijerG_zero_two_eq_besselK b₀ 0 hx
  have hsq : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have h2sq : 0 < 2 * Real.sqrt z := by positivity
  have hd_pow : HasDerivAt (fun x : ℝ ↦ 2 * x ^ (b₀ / 2)) (b₀ * z ^ (b₀ / 2 - 1)) z :=
    (((hasDerivAt_id z).rpow_const (Or.inl hz.ne')).const_mul 2).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hd_K : HasDerivAt (besselK b₀)
      (-(b₀ / (2 * Real.sqrt z) * besselK b₀ (2 * Real.sqrt z)) -
        besselK (b₀ - 1) (2 * Real.sqrt z)) (2 * Real.sqrt z) :=
    (hasDerivAt_besselK b₀ h2sq).congr_deriv
      (by linear_combination -(besselK_add_one_sub_besselK_sub_one b₀ h2sq) / 2)
  have hd_arg : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt x) ((Real.sqrt z)⁻¹) z := by
    have h := (Real.hasDerivAt_sqrt hz.ne').const_mul 2
    refine h.congr_deriv ?_
    field_simp [hsq.ne']
  have hd_comp : HasDerivAt (fun x : ℝ ↦ besselK b₀ (2 * Real.sqrt x))
      ((-(b₀ / (2 * Real.sqrt z) * besselK b₀ (2 * Real.sqrt z)) -
        besselK (b₀ - 1) (2 * Real.sqrt z)) * (Real.sqrt z)⁻¹) z :=
    hd_K.comp z hd_arg
  refine ((hd_pow.mul hd_comp).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [meijerG_zero_two_eq_besselK (b₀ - 1) 0 hz, add_zero, sub_zero]
  have hpow1 : z ^ (b₀ / 2) * z⁻¹ = z ^ (b₀ / 2 - 1) := by
    rw [← Real.rpow_neg_one z, ← Real.rpow_add hz, sub_eq_add_neg]
  have hpow2 : z ^ (b₀ / 2) * (Real.sqrt z)⁻¹ = z ^ ((b₀ - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz.le, ← Real.rpow_add hz]; congr 1; ring
  have hsq2 : (Real.sqrt z)⁻¹ * (Real.sqrt z)⁻¹ = z⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hz.le]
  have hterm1 : 2 * z ^ (b₀ / 2) * (b₀ / (2 * Real.sqrt z) * besselK b₀ (2 * Real.sqrt z)) *
      (Real.sqrt z)⁻¹ = b₀ * z ^ (b₀ / 2 - 1) * besselK b₀ (2 * Real.sqrt z) := by
    calc 2 * z ^ (b₀ / 2) * (b₀ / (2 * Real.sqrt z) * besselK b₀ (2 * Real.sqrt z)) *
            (Real.sqrt z)⁻¹
        = b₀ * (z ^ (b₀ / 2) * ((Real.sqrt z)⁻¹ * (Real.sqrt z)⁻¹)) *
            besselK b₀ (2 * Real.sqrt z) := by field_simp [hsq.ne']
      _ = b₀ * z ^ (b₀ / 2 - 1) * besselK b₀ (2 * Real.sqrt z) := by rw [hsq2, hpow1]
  have hterm2 : 2 * z ^ (b₀ / 2) * besselK (b₀ - 1) (2 * Real.sqrt z) * (Real.sqrt z)⁻¹ =
      2 * z ^ ((b₀ - 1) / 2) * besselK (b₀ - 1) (2 * Real.sqrt z) := by
    calc 2 * z ^ (b₀ / 2) * besselK (b₀ - 1) (2 * Real.sqrt z) * (Real.sqrt z)⁻¹
        = 2 * (z ^ (b₀ / 2) * (Real.sqrt z)⁻¹) * besselK (b₀ - 1) (2 * Real.sqrt z) := by ring
      _ = 2 * z ^ ((b₀ - 1) / 2) * besselK (b₀ - 1) (2 * Real.sqrt z) := by rw [hpow2]
  linarith [hterm1, hterm2]

/-- Right-hand limit at $0^+$: for $b_0 > 0$,
$\lim_{x \to 0^+} G^{2,0}_{0,2}(x \mid - ; b_0, 0) = \Gamma(b_0)$. -/
theorem tendsto_meijerG_zero_two_zero_nhdsGT_zero {b₀ : ℝ} (hb₀ : 0 < b₀) :
    Tendsto (fun x ↦ meijerG 2 0 ![] ![b₀, 0] x) (𝓝[>] 0) (𝓝 (Real.Gamma b₀)) := by
  have harg : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 2 * Real.sqrt x).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact mem_Ioi.mpr (by positivity)
  have hlim := ((tendsto_rpow_mul_besselK_nhdsGT_zero hb₀).comp harg).const_mul ((2 : ℝ) ^ (1 - b₀))
  have hval : (2 : ℝ) ^ (1 - b₀) * ((2 : ℝ) ^ (b₀ - 1) * Real.Gamma b₀) = Real.Gamma b₀ := by
    rw [← mul_assoc, ← Real.rpow_add two_pos, show 1 - b₀ + (b₀ - 1) = 0 by ring,
      Real.rpow_zero, one_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Function.comp_apply, meijerG_zero_two_eq_besselK b₀ 0 hx, add_zero, sub_zero,
    Real.mul_rpow zero_le_two (Real.sqrt_nonneg x), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hx.le, show (1 / 2 : ℝ) * b₀ = b₀ / 2 by ring, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add two_pos, show 1 - b₀ + b₀ = 1 by ring, Real.rpow_one]

private lemma besselK_le_exp_neg_sub_one_mul (ν : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    besselK ν y ≤ Real.exp (-(y - 1)) * besselK ν 1 := by
  rw [besselK_def, besselK_def, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh_mul_cosh ν (by linarith))
    ((integrableOn_exp_neg_mul_cosh_mul_cosh ν one_pos).const_mul _) measurableSet_Ioi fun t _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
  nlinarith [Real.one_le_cosh t]

/-- Vanishing at $+\infty$: for all $b_0, b_1 \in \mathbb{R}$,
$\lim_{x \to \infty} G^{2,0}_{0,2}(x \mid - ; b_0, b_1) = 0$. -/
theorem tendsto_meijerG_zero_two_atTop (b₀ b₁ : ℝ) :
    Tendsto (fun x ↦ meijerG 2 0 ![] ![b₀, b₁] x) atTop (𝓝 0) := by
  set c : ℝ := (b₀ + b₁) / 2
  set C : ℝ := 2 * Real.exp 1 * besselK (b₀ - b₁) 1 * (2 : ℝ) ^ (-2 * c)
  have hsqrt : Tendsto (fun x : ℝ ↦ 2 * Real.sqrt x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop two_pos (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      |>.congr fun x ↦ (Real.sqrt_eq_rpow x).symm)
  have hlim : Tendsto
      (fun x : ℝ ↦ C * ((2 * Real.sqrt x) ^ (2 * c) * Real.exp (-(2 * Real.sqrt x))))
      atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * c) (1 : ℝ) one_pos).comp hsqrt
    simpa using h0.const_mul C
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (meijerG_zero_two_pos b₀ b₁ hx).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h2sq : 1 ≤ 2 * Real.sqrt x := by
      have : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
      linarith
    rw [meijerG_zero_two_eq_besselK b₀ b₁ hx_pos]
    have hK := besselK_le_exp_neg_sub_one_mul (b₀ - b₁) h2sq
    have hpow : (2 : ℝ) ^ (-2 * c) * (2 * Real.sqrt x) ^ (2 * c) = x ^ c := by
      rw [Real.mul_rpow zero_le_two (Real.sqrt_nonneg x), ← mul_assoc, ← Real.rpow_add two_pos,
        show -2 * c + 2 * c = 0 by ring, Real.rpow_zero, one_mul, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hx_pos.le, show (1 / 2 : ℝ) * (2 * c) = c by ring]
    have hexp : Real.exp (-(2 * Real.sqrt x - 1)) = Real.exp 1 * Real.exp (-(2 * Real.sqrt x)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 2 * x ^ c * besselK (b₀ - b₁) (2 * Real.sqrt x)
        ≤ 2 * x ^ c * (Real.exp (-(2 * Real.sqrt x - 1)) * besselK (b₀ - b₁) 1) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = C * ((2 * Real.sqrt x) ^ (2 * c) * Real.exp (-(2 * Real.sqrt x))) := by
          dsimp only [C]; rw [hexp, ← hpow]; ring

/-- Integrability of the Mellin integrand $x \mapsto x^{s - 1} G^{2,0}_{0,2}(x \mid - ; b_0, b_1)$
on $(0, \infty)$ for $\max(-b_0, -b_1) < s$. -/
theorem integrableOn_rpow_mul_meijerG_zero_two {b₀ b₁ s : ℝ} (hs : max (-b₀) (-b₁) < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * meijerG 2 0 ![] ![b₀, b₁] x) (Ioi 0) := by
  have hm := (hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt b₀ b₁ (u := (s : ℂ))
    (by simpa using hs)).1
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hm)
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  simp only [Complex.reCLM_apply, smul_eq_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_mul, Complex.ofReal_re, meijerG_zero_two_eq_besselK b₀ b₁ hx]

/-- Mellin moment of $G^{2,0}_{0,2}$: for $\max(-b_0, -b_1) < s$,
$\int_0^\infty x^{s - 1} G^{2,0}_{0,2}(x \mid - ; b_0, b_1)\,\mathrm{d}x =
\Gamma(b_0 + s)\,\Gamma(b_1 + s)$. -/
theorem integral_rpow_mul_meijerG_zero_two {b₀ b₁ s : ℝ} (hs : max (-b₀) (-b₁) < s) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) * meijerG 2 0 ![] ![b₀, b₁] x =
      Real.Gamma (b₀ + s) * Real.Gamma (b₁ + s) := by
  have hm := (hasMellin_two_mul_rpow_mul_besselK_two_mul_sqrt b₀ b₁ (u := (s : ℂ))
    (by simpa using hs)).2
  have hre := congrArg Complex.re hm
  rw [mellin] at hre
  have hlhs : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s : ℂ) - 1) •
        ((2 * x ^ ((b₀ + b₁) / 2) * besselK (b₀ - b₁) (2 * Real.sqrt x) : ℝ) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), x ^ (s - 1) * meijerG 2 0 ![] ![b₀, b₁] x : ℝ) : ℂ) := by
    rw [← integral_ofReal_complex]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.le,
      ← Complex.ofReal_mul, meijerG_zero_two_eq_besselK b₀ b₁ hx]
  rw [hlhs, Complex.ofReal_re, ← Complex.ofReal_add, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-! ### Part 3: Lower incomplete Gamma reduction (Prudnikov 8.4.16.1 / DLMF 8.14.4) -/

private lemma lowerConeIndicator_slice_y {g : ℝ × ℝ → ℂ} {y : ℝ} (hy : 0 < y) :
    (fun x : ℝ ↦ ({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}).indicator g (x, y)) =
      (Ioi y).indicator (fun x : ℝ ↦ g (x, y)) := by
  ext x; by_cases hx : y < x
  · rw [indicator_of_mem (show (x, y) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from ⟨hy, hx⟩),
      indicator_of_mem hx]
  · rw [indicator_of_notMem (show (x, y) ∉ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from fun h ↦ hx h.2),
      indicator_of_notMem hx]

private lemma integral_Ioi_cpow_of_re_lt_zero {y : ℝ} (hy : 0 < y) {u : ℂ} (hu : u.re < 0) :
    ∫ x in Ioi y, (x : ℂ) ^ (u - 1) = (-u)⁻¹ * (y : ℂ) ^ u := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hd : ∀ x ∈ Ici y, HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ u / u) ((x : ℂ) ^ (u - 1)) x := by
    intro x (hx : y ≤ x)
    have hxp : 0 < x := hy.trans_le hx
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ u) (u * (x : ℂ) ^ (u - 1)) x := by
      have hc := ((hasDerivAt_id (x : ℂ)).cpow_const (c := u)
        (Or.inl (by simpa using hxp))).comp_ofReal
      simpa using hc
    exact (h1.div_const u).congr_deriv (by field_simp [hu_ne])
  have hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1)) (Ioi y) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (show u.re - 1 < -1 by linarith) hy).mono'
      (measurable_cpow_const_ofReal (u - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : y < x)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re, Complex.one_re]
  have htop : Tendsto (fun x : ℝ ↦ (x : ℂ) ^ u / u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ x ^ u.re / ‖u‖) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < -u.re by linarith)).div_const ‖u‖
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htop
  rw [zero_sub] at hftc
  rw [hftc]; field_simp [hu_ne]

private lemma integrable_cone_lowerIncompleteGamma {α : ℝ} {u : ℂ}
    (hu₁ : -α < u.re) (hu₂ : u.re < 0) :
    Integrable (({q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}).indicator fun q ↦
      (q.1 : ℂ) ^ (u - 1) * ((q.2 ^ (α - 1) * Real.exp (-q.2) : ℝ) : ℂ))
      (volume.prod volume) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_fst)).measurableSet
  let F : ℝ × ℝ → ℂ := S.indicator fun q ↦
    (q.1 : ℂ) ^ (u - 1) * ((q.2 ^ (α - 1) * Real.exp (-q.2) : ℝ) : ℂ)
  have hmeas : Measurable F := Measurable.indicator
    (((measurable_cpow_const_ofReal (u - 1)).comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_snd.pow_const (α - 1)).mul (Real.measurable_exp.comp measurable_snd.neg)))) hS
  rw [MeasureTheory.integrable_prod_iff' hmeas.aestronglyMeasurable]
  have hslice : ∀ y : ℝ, Integrable (fun x : ℝ ↦ F (x, y)) volume ∧
      (∫ x : ℝ, ‖F (x, y)‖) = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (-u.re)⁻¹ * (t ^ (α + u.re - 1) * Real.exp (-t))) y := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · have hzero : ∀ x : ℝ, F (x, y) = 0 := fun x ↦
        indicator_of_notMem (fun h : 0 < y ∧ y < x ↦ not_lt.mpr hy h.1) _
      exact ⟨by simp [hzero], by
        simp only [hzero, norm_zero, integral_zero]
        exact (indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy) _).symm⟩
    · have hF_eq : (fun x : ℝ ↦ F (x, y)) = (Ioi y).indicator (fun x : ℝ ↦
          (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) :=
        lowerConeIndicator_slice_y hy
      have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (u.re - 1)) (Ioi y) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hy
      have hnonneg_y : 0 ≤ y ^ (α - 1) * Real.exp (-y) :=
        mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _)
      have hint_x : IntegrableOn (fun x : ℝ ↦
          (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) (Ioi y) volume := by
        refine (hint_rpow.mul_const (y ^ (α - 1) * Real.exp (-y))).mono'
          ((measurable_cpow_const_ofReal (u - 1)).mul measurable_const).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : y < x)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re,
          Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hnonneg_y]
      refine ⟨by rw [hF_eq, integrable_indicator_iff measurableSet_Ioi]; exact hint_x, ?_⟩
      have hnorm_eq : (fun x : ℝ ↦ ‖F (x, y)‖) = (Ioi y).indicator (fun x : ℝ ↦
          x ^ (u.re - 1) * (y ^ (α - 1) * Real.exp (-y))) := by
        ext x; rw [congrFun hF_eq x]; by_cases hx : x ∈ Ioi y
        · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (hy.trans hx), Complex.sub_re, Complex.one_re,
            Complex.norm_real, Real.norm_of_nonneg hnonneg_y]
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
      rw [hnorm_eq, integral_indicator measurableSet_Ioi, indicator_of_mem hy, integral_mul_const,
        integral_Ioi_rpow_of_lt (by linarith) hy, sub_add_cancel,
        show -y ^ u.re / u.re = (-u.re)⁻¹ * y ^ u.re by field_simp [hu₂.ne],
        mul_assoc, ← mul_assoc (y ^ u.re), ← Real.rpow_add hy]
      congr 3; ring
  refine ⟨Eventually.of_forall fun y ↦ (hslice y).1, ?_⟩
  simp_rw [fun y ↦ (hslice y).2]; rw [integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_rpow_mul_exp_neg_Ioi_of_pos (by linarith) le_rfl).const_mul (-u.re)⁻¹

/-- Mellin transform of the lower incomplete Gamma function (`HasMellin` form, DLMF 8.14.4):
for $-\alpha < \mathrm{Re}(u) < 0$ (which in particular implies $\alpha > 0$),
$\mathcal{M}[\gamma(\alpha, \cdot)](u) = \Gamma(\alpha + u) / (-u)$. -/
theorem hasMellin_lowerIncompleteGamma {α : ℝ} {u : ℂ} (hu₁ : -α < u.re) (hu₂ : u.re < 0) :
    HasMellin (fun x : ℝ ↦ (TauCeti.lowerIncompleteGamma α x : ℂ)) u
      (Complex.Gamma ((α : ℂ) + u) / (-u)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
  let f : ℝ → ℝ → ℂ := fun x y ↦
    S.indicator (fun q ↦ (q.1 : ℂ) ^ (u - 1) * ((q.2 ^ (α - 1) * Real.exp (-q.2) : ℝ) : ℂ)) (x, y)
  have hint : Integrable (Function.uncurry f) (volume.prod volume) :=
    integrable_cone_lowerIncompleteGamma hu₁ hu₂
  have hslice_x : ∀ x : ℝ, ∫ y : ℝ, f x y = (Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) • (TauCeti.lowerIncompleteGamma α t : ℂ)) x := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · have h0 : ∀ y : ℝ, f x y = 0 := fun y ↦
        indicator_of_notMem (fun h : 0 < y ∧ y < x ↦ not_lt.mpr hx (h.1.trans h.2)) _
      simp only [h0, integral_zero]
      exact (indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _).symm
    · have h1 : (fun y : ℝ ↦ f x y) = (Ioo (0 : ℝ) x).indicator (fun y : ℝ ↦
          (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) := by
        ext y; dsimp only [f]; by_cases hy : y ∈ Ioo (0 : ℝ) x
        · rw [indicator_of_mem (show (x, y) ∈ S from hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ S from hy), indicator_of_notMem hy]
      rw [h1, integral_indicator measurableSet_Ioo, indicator_of_mem hx, smul_eq_mul,
        integral_const_mul, integral_ofReal_complex, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hx.le,
        TauCeti.lowerIncompleteGamma_eq_integral hx.le]
  refine ⟨?_, ?_⟩
  · have hint_left := hint.integral_prod_left
    change Integrable (fun x : ℝ ↦ ∫ y : ℝ, f x y) volume at hint_left
    rwa [funext hslice_x, integrable_indicator_iff measurableSet_Ioi] at hint_left
  · rw [mellin, ← integral_indicator measurableSet_Ioi, ← funext hslice_x,
      MeasureTheory.integral_integral_swap hint]
    have hslice_y : ∀ y : ℝ, ∫ x : ℝ, f x y = (Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ (-u)⁻¹ * ((t : ℂ) ^ (((α : ℂ) + u) - 1) * Complex.exp (-t))) y := fun y ↦ by
      rcases le_or_gt y 0 with hy | hy
      · have h0 : ∀ x : ℝ, f x y = 0 := fun x ↦
          indicator_of_notMem (fun h : 0 < y ∧ y < x ↦ not_lt.mpr hy h.1) _
        simp only [h0, integral_zero]
        exact (indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from not_lt.mpr hy) _).symm
      · have h1 : (fun x : ℝ ↦ f x y) = (Ioi y).indicator (fun x : ℝ ↦
            (x : ℂ) ^ (u - 1) * ((y ^ (α - 1) * Real.exp (-y) : ℝ) : ℂ)) :=
          lowerConeIndicator_slice_y hy
        rw [h1, integral_indicator measurableSet_Ioi, indicator_of_mem hy, integral_mul_const,
          integral_Ioi_cpow_of_re_lt_zero hy hu₂, mul_assoc, Complex.ofReal_mul,
          Complex.ofReal_cpow hy.le, Complex.ofReal_exp, Complex.ofReal_neg,
          ← mul_assoc ((y : ℂ) ^ u),
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
        congr 3; push_cast; ring
    rw [funext hslice_y, integral_indicator measurableSet_Ioi, integral_const_mul, div_eq_inv_mul]
    congr 1; rw [Complex.Gamma_eq_integral (by simp; linarith), Complex.GammaIntegral]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Lower incomplete Gamma reduction $G^{1,1}_{1,2}(z \mid 1 ; \alpha, 0) = \gamma(\alpha, z)$ for
$\alpha > 0$ and $z > 0$ (Prudnikov 8.4.16.1). -/
theorem meijerG_lowerIncompleteGamma {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    meijerG 1 1 ![1] ![α, 0] z = TauCeti.lowerIncompleteGamma α z := by
  have hsep : MeijerGSeparated 1 1 ![1] ![α, 0] := by
    rw [meijerGSeparated_iff]
    refine ⟨by decide, le_rfl, fun j k hj hk ↦ ?_⟩
    fin_cases j; fin_cases k
    · simp [hα]
    · exact absurd hk (by decide)
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
  set σ : ℝ := meijerGAbscissa 1 1 ![1] ![α, 0]
  have hσ1 : -α < σ := by simpa using hvalid.2.2.1 0 (by decide)
  have hσ2 : σ < 0 := by simpa using hvalid.2.2.2 0 (by decide)
  have hK : ∀ u : ℂ, u.re < 0 →
      Complex.meijerGKernel 1 1 (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![α, 0] k : ℝ) : ℂ)) u =
      Complex.Gamma ((α : ℂ) + u) / (-u) := fun u hu ↦ by
    have hnu : 0 < (-u).re := by simp [hu]
    have hnu_ne : -u ≠ 0 := fun h ↦ by simp [h] at hnu
    have hΓnu : Complex.Gamma (-u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hnu
    rw [Complex.meijerGKernel_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Nat.zero_lt_one, Nat.lt_irrefl,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      Complex.ofReal_one, sub_zero, sub_self, zero_sub]
    rw [show (1 : ℂ) - u = (-u) + 1 by ring, Complex.Gamma_add_one (-u) hnu_ne]
    field_simp [hnu_ne, hΓnu]
  have hmellin : ∀ t : ℝ,
      mellin (fun x ↦ (TauCeti.lowerIncompleteGamma α x : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.meijerGKernel 1 1 (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![α, 0] k : ℝ) : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hu1 : -α < ((σ : ℂ) + (t : ℂ) * Complex.I).re := by simp [hσ1]
    have hu2 : ((σ : ℂ) + (t : ℂ) * Complex.I).re < 0 := by simp [hσ2]
    rw [(hasMellin_lowerIncompleteGamma hu1 hu2).2, hK _ hu2]
  have hvert : Complex.VerticalIntegrable
      (Complex.meijerGKernel 1 1 (fun j : Fin 1 ↦ ((![1] j : ℝ) : ℂ))
        (fun k : Fin 2 ↦ ((![α, 0] k : ℝ) : ℂ))) σ := by
    have hΓ_int : Integrable (fun t : ℝ ↦
        Complex.Gamma (((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume :=
      Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdenom : Continuous (fun t : ℝ ↦ -((σ : ℂ) + (t : ℂ) * Complex.I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.Gamma ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          (-((σ : ℂ) + (t : ℂ) * Complex.I))) volume := by
      simp_rw [div_eq_mul_inv]
      refine AEStronglyMeasurable.mul ?_ hdenom.measurable.inv.aestronglyMeasurable
      simpa [Complex.ofReal_add, add_assoc] using hΓ_int.aestronglyMeasurable
    have hdiv_int : Complex.VerticalIntegrable
        (fun u : ℂ ↦ Complex.Gamma ((α : ℂ) + u) / (-u)) σ := by
      refine (hΓ_int.norm.const_mul (-σ)⁻¹).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
      have hnorm_u : -σ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        calc -σ = |(-((σ : ℂ) + (t : ℂ) * Complex.I)).re| := by
              simp [abs_of_pos (neg_pos.mpr hσ2)]
          _ ≤ ‖-((σ : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
      rw [norm_div, show ((α : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          ((α + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (neg_pos.mpr hσ2) hnorm_u) (norm_nonneg _)
    exact hdiv_int.congr (Eventually.of_forall fun _ ↦ (hK _ (by simp [hσ2])).symm)
  exact meijerG_eq_of_mellin hz hsep (TauCeti.continuous_lowerIncompleteGamma α).continuousAt
    (hasMellin_lowerIncompleteGamma (u := (σ : ℂ)) (by simpa using hσ1) (by simpa using hσ2)).1
    hmellin hvert

/-! ### Part 4: Concrete closed-form witnesses -/

/-- Half-integer Bessel witness:
$G^{2,0}_{0,2}(z \mid - ; 1/2, 0) = \sqrt{\pi}\,e^{-2\sqrt{z}}$ for $z > 0$. -/
theorem meijerG_zero_two_half_zero {z : ℝ} (hz : 0 < z) :
    meijerG 2 0 ![] ![1 / 2, 0] z = Real.sqrt Real.pi * Real.exp (-2 * Real.sqrt z) := by
  rw [meijerG_zero_two_eq_besselK (1 / 2) 0 hz, add_zero, sub_zero,
    show (1 / 2 : ℝ) / 2 = 1 / 4 by ring, besselK_one_half (by positivity), ← mul_assoc,
    show -(2 * Real.sqrt z) = -2 * Real.sqrt z by ring]
  congr 1
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  have hsqz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le,
    ← Real.rpow_natCast (z ^ (1 / 4 : ℝ)), ← Real.rpow_mul hz.le,
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  field_simp [hsqz.ne']

/-- Lower incomplete Gamma witness at $\alpha = 1$:
$G^{1,1}_{1,2}(z \mid 1 ; 1, 0) = 1 - e^{-z}$ for $z > 0$. -/
theorem meijerG_lowerIncompleteGamma_one {z : ℝ} (hz : 0 < z) :
    meijerG 1 1 ![1] ![1, 0] z = 1 - Real.exp (-z) := by
  rw [meijerG_lowerIncompleteGamma zero_lt_one hz, TauCeti.lowerIncompleteGamma_one hz.le]

end Real

end
