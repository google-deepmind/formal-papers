module

public import PaperLib.NumberTheory.ExponentialSum.KusminLandau
public import PaperLib.NumberTheory.ExponentialSum.VanDerCorput

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Weyl--van der Corput Differencing and Dyadic Logarithmic Exponential Sums

This module establishes the $r$-fold Weyl--van der Corput differencing inequality for
`CircleMethod.stdExp` and Weyl's classical dyadic exponential sum bound
$$\sum_{M < n \le N} n^{-i t} =
O_\ell\bigl(M^{1 - 2^{-\ell}} |t|^{1 / ((\ell + 2) 2^\ell)} (\log(M + 2))^\ell\bigr)$$
for $1 \le M \le N \le 2 M$, $|t| \ge 1$, and $M \le |t|^{1 + 1 / (\ell + 2)}$ ($\ell \ge 1$),
proved unconditionally under standard Lean axioms via iterated Weyl--van der Corput differencing
(`CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput`) and van der Corput's $(1/2, 1/2)$
second-derivative bound (`CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale`).

For the resulting Weyl--Hardy--Littlewood vertical-strip subconvexity bound for `riemannZeta`, see
`PaperLib.NumberTheory.LFunctions.HardyLittlewoodZeta`.

## Main declarations

* `RiemannZeta.weylIterDiff`, `RiemannZeta.weylIterDiffFn`: iterated forward difference operators
  along shift lists and `Fin r` shift tuples.
* `RiemannZeta.norm_sum_Ioc_stdExp_pow_two_pow_le_weylVanDerCorput`: $r$-fold Weyl--van der
  Corput differencing inequality for `CircleMethod.stdExp`.
* `RiemannZeta.exists_norm_sum_Ioc_cpow_neg_I_weyl_le`: Weyl's exponential sum bound
  $\|\sum_{M < n \le N} n^{-i t}\| \le C_\ell M^{1 - 2^{-\ell}} |t|^{1/((\ell + 2) 2^\ell)}
  (\log(M + 2))^\ell$ for $1 \le M \le N \le 2 M$ and $M \le |t|^{1 + 1 / (\ell + 2)}$.

## References

* Janos Pintz, *A remark on density theorems for Riemann's zeta-function*, arXiv:2310.04544
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Finset MeasureTheory Set
open scoped Topology ComplexConjugate

namespace RiemannZeta

/-! ### Section 1: Iterated Forward Differences and Weyl--van der Corput Differencing -/

/-- Iterated forward difference $\Delta_{h_1} \cdots \Delta_{h_r} \varphi(n)$ of a sequence
$\varphi : \mathbb{N} \to \mathbb{R}$ along a list of integer shifts. -/
def weylIterDiff : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], φ, n => φ n
  | h :: hs, φ, n => weylIterDiff hs (fun m ↦ φ (m + h) - φ m) n

/-- `weylIterDiff` along the empty list is the original sequence. -/
@[simp]
theorem weylIterDiff_nil (φ : ℕ → ℝ) (n : ℕ) : weylIterDiff [] φ n = φ n := by rfl

/-- `weylIterDiff` along `h :: hs` applies one forward difference with step `h` and recurses on
`hs`. -/
@[simp]
theorem weylIterDiff_cons (h : ℕ) (hs : List ℕ) (φ : ℕ → ℝ) (n : ℕ) :
    weylIterDiff (h :: hs) φ n = weylIterDiff hs (fun m ↦ φ (m + h) - φ m) n := by rfl

/-- Iterated forward difference indexed by a `Fin r` shift tuple. -/
def weylIterDiffFn {r : ℕ} (h : Fin r → ℕ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  weylIterDiff (List.ofFn h) φ n

/-- Definitional expansion of `weylIterDiffFn`. -/
theorem weylIterDiffFn_def {r : ℕ} (h : Fin r → ℕ) (φ : ℕ → ℝ) (n : ℕ) :
    weylIterDiffFn h φ n = weylIterDiff (List.ofFn h) φ n := by rfl

/-- Zero-shift tuple specialization of `weylIterDiffFn`. -/
@[simp]
theorem weylIterDiffFn_zero (h : Fin 0 → ℕ) (φ : ℕ → ℝ) (n : ℕ) :
    weylIterDiffFn h φ n = φ n := by rfl

/-- Successor-shift tuple recurrence for `weylIterDiffFn`. -/
theorem weylIterDiffFn_succ {r : ℕ} (h : Fin (r + 1) → ℕ) (φ : ℕ → ℝ) (n : ℕ) :
    weylIterDiffFn h φ n =
      weylIterDiffFn (Fin.tail h) (fun m ↦ φ (m + h 0) - φ m) n := by
  simp only [weylIterDiffFn, List.ofFn_succ, weylIterDiff_cons]
  rfl

private lemma stdExp_mul_star_stdExp (a b : ℝ) :
    CircleMethod.stdExp a * star (CircleMethod.stdExp b) = CircleMethod.stdExp (a - b) := by
  rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, sub_eq_add_neg]

private lemma norm_sum_Ioc_stdExp_sq_le_step {M₁ M₂ H L : ℕ} (hH1 : 1 ≤ H)
    (hML : M₂ - M₁ ≤ L) (hHL : H ≤ L) (φ : ℕ → ℝ) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (φ m)‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 / (H : ℝ) +
        (4 * (L : ℝ) / (H : ℝ)) *
          ∑ h ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ := by
  have hbase := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput
    (M₁ := M₁) (M₂ := M₂) (ξ := fun m ↦ CircleMethod.stdExp (φ m)) hH1
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hMLr : ((M₂ - M₁ : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hML
  have hHLr : (H : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hHL
  have hLH : (((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ) ≤ 2 * (L : ℝ) / (H : ℝ) := by
    have hle : (((M₂ - M₁) + H : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast (by omega : (M₂ - M₁) + H ≤ 2 * L)
    exact div_le_div_of_nonneg_right hle hHpos.le
  have hsq_sum : ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (φ m)‖ ^ 2 =
      ((M₂ - M₁ : ℕ) : ℝ) := by
    simp [Nat.card_Ioc]
  have hterm1 :
      ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) *
        ∑ m ∈ Finset.Ioc M₁ M₂, ‖CircleMethod.stdExp (φ m)‖ ^ 2 ≤
      4 * (L : ℝ) ^ 2 / (H : ℝ) := by
    rw [hsq_sum]
    have h1 : ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) * ((M₂ - M₁ : ℕ) : ℝ) ≤
        (2 * (L : ℝ) / (H : ℝ)) * (L : ℝ) :=
      mul_le_mul hLH hMLr (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 * (L : ℝ) / (H : ℝ)) * (L : ℝ) ≤ 4 * (L : ℝ) ^ 2 / (H : ℝ) := by
      have hsq : 0 ≤ (L : ℝ) ^ 2 / (H : ℝ) := by positivity
      linarith [show (2 * (L : ℝ) / (H : ℝ)) * (L : ℝ) = 2 * ((L : ℝ) ^ 2 / (H : ℝ)) by ring,
        show 4 * (L : ℝ) ^ 2 / (H : ℝ) = 4 * ((L : ℝ) ^ 2 / (H : ℝ)) by ring]
    exact h1.trans h2
  have hre_bound : ∀ h ∈ Finset.Ico 1 H,
      (1 - (h : ℝ) / (H : ℝ)) *
        (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
          CircleMethod.stdExp (φ (m + h)) * star (CircleMethod.stdExp (φ m))).re ≤
      ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ := by
    intro h hh
    have hwt_nonneg : 0 ≤ 1 - (h : ℝ) / (H : ℝ) := by
      have : (h : ℝ) / (H : ℝ) ≤ 1 := div_le_one_of_le₀
        (Nat.cast_le.mpr (Finset.mem_Ico.mp hh).2.le) hHpos.le
      linarith
    have hwt_le1 : 1 - (h : ℝ) / (H : ℝ) ≤ 1 := by
      have : 0 ≤ (h : ℝ) / (H : ℝ) := by positivity
      linarith
    have hre_le :
        (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
          CircleMethod.stdExp (φ (m + h)) * star (CircleMethod.stdExp (φ m))).re ≤
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ := by
      simp_rw [stdExp_mul_star_stdExp]
      exact Complex.re_le_norm _
    calc (1 - (h : ℝ) / (H : ℝ)) *
          (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
            CircleMethod.stdExp (φ (m + h)) * star (CircleMethod.stdExp (φ m))).re
        ≤ (1 - (h : ℝ) / (H : ℝ)) *
            ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ :=
          mul_le_mul_of_nonneg_left hre_le hwt_nonneg
      _ ≤ 1 * ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ :=
          mul_le_mul_of_nonneg_right hwt_le1 (norm_nonneg _)
      _ = ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ := one_mul _
  have hsum_h :
      ∑ h ∈ Finset.Ico 1 H,
        (1 - (h : ℝ) / (H : ℝ)) *
          (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
            CircleMethod.stdExp (φ (m + h)) * star (CircleMethod.stdExp (φ m))).re ≤
      ∑ h ∈ Finset.Ico 1 H,
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ :=
    Finset.sum_le_sum hre_bound
  have hpref_nonneg : 0 ≤ 2 * ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) := by positivity
  have hpref_le : 2 * ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) ≤ 4 * (L : ℝ) / (H : ℝ) := by
    have : 2 * ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) ≤ 2 * (2 * (L : ℝ) / (H : ℝ)) :=
      mul_le_mul_of_nonneg_left hLH two_pos.le
    linarith [show 2 * (2 * (L : ℝ) / (H : ℝ)) = 4 * (L : ℝ) / (H : ℝ) by ring]
  have hsum_rhs_nonneg : 0 ≤ ∑ h ∈ Finset.Ico 1 H,
      ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hterm2 :
      (2 * (((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) *
        ∑ h ∈ Finset.Ico 1 H,
          (1 - (h : ℝ) / (H : ℝ)) *
            (∑ m ∈ Finset.Ioc M₁ (M₂ - h),
              CircleMethod.stdExp (φ (m + h)) * star (CircleMethod.stdExp (φ m))).re ≤
      (4 * (L : ℝ) / (H : ℝ)) *
        ∑ h ∈ Finset.Ico 1 H,
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ := by
    rw [show 2 * (((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ) =
      2 * ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ)) by ring]
    calc (2 * ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ))) * _
        ≤ (2 * ((((M₂ - M₁) + H : ℕ) : ℝ) / (H : ℝ))) *
            ∑ h ∈ Finset.Ico 1 H,
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ :=
          mul_le_mul_of_nonneg_left hsum_h hpref_nonneg
      _ ≤ (4 * (L : ℝ) / (H : ℝ)) *
            ∑ h ∈ Finset.Ico 1 H,
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - h), CircleMethod.stdExp (φ (m + h) - φ m)‖ :=
          mul_le_mul_of_nonneg_right hpref_le hsum_rhs_nonneg
  push_cast at hterm1 hterm2
  exact hbase.trans (add_le_add hterm1 hterm2)

private lemma weylIterDiff_sub_shift (ds : List ℕ) (φ : ℕ → ℝ) (h₀ m : ℕ) :
    weylIterDiff ds φ (m + h₀) - weylIterDiff ds φ m =
      weylIterDiff ds (fun k ↦ φ (k + h₀) - φ k) m := by
  induction ds generalizing φ m with
  | nil => rfl
  | cons d ds ih =>
    simp only [weylIterDiff_cons]
    rw [ih (fun k ↦ φ (k + d) - φ k)]
    congr 1; ext k
    rw [show k + d + h₀ = k + h₀ + d by omega]
    ring

/-- **$r$-fold Weyl--van der Corput differencing inequality**: for $1 \le H \le M_2 - M_1$ and any
real phase $\varphi : \mathbb{N} \to \mathbb{R}$,
$$\left\|\sum_{m \in (M_1, M_2]} e(\varphi(m))\right\|^{2^r} \le
(10 (M_2 - M_1))^{2^r} \left(\frac{1}{H} + \frac{1}{H^r (M_2 - M_1)}
\sum_{\mathbf{h} \in [1, H)^r} \left\|\sum_{m \in (M_1, M_2 - \sum_i h_i]}
e(\Delta_{\mathbf{h}}\varphi(m))\right\|\right).$$ -/
theorem norm_sum_Ioc_stdExp_pow_two_pow_le_weylVanDerCorput (r : ℕ) {M₁ M₂ H : ℕ}
    (hH1 : 1 ≤ H) (hHL : H ≤ M₂ - M₁) (φ : ℕ → ℝ) :
    ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (φ m)‖ ^ (2 ^ r) ≤
      (10 * ((M₂ - M₁ : ℕ) : ℝ)) ^ (2 ^ r) *
        (1 / (H : ℝ) +
          (1 / ((H : ℝ) ^ r * ((M₂ - M₁ : ℕ) : ℝ))) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin r ↦ Finset.Ico 1 H),
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
                CircleMethod.stdExp (weylIterDiffFn h φ m)‖) := by
  set L : ℕ := M₂ - M₁
  have hL1 : 1 ≤ L := hH1.trans hHL
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  let A : ℕ → ℝ := fun k ↦
    (1 / ((H : ℝ) ^ k * (L : ℝ))) *
      ∑ h ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico 1 H),
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i), CircleMethod.stdExp (weylIterDiffFn h φ m)‖
  have hA0 : A 0 = ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (φ m)‖ / (L : ℝ) := by
    simp [A, div_eq_inv_mul]
  have hstep : ∀ k : ℕ, (A k) ^ 2 ≤ 4 / (H : ℝ) + 4 * A (k + 1) := by
    intro k
    let S : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k ↦ Finset.Ico 1 H)
    have hScard : (S.card : ℝ) ≤ (H : ℝ) ^ k := by
      have hcard : S.card = (Finset.Ico 1 H).card ^ k := by
        simp [S, Fintype.card_piFinset]
      rw [hcard, Nat.card_Ico, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : H - 1 ≤ H)) k
    have hcs :
        (∑ h ∈ S, ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
          CircleMethod.stdExp (weylIterDiffFn h φ m)‖) ^ 2 ≤
        (H : ℝ) ^ k * ∑ h ∈ S, ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
          CircleMethod.stdExp (weylIterDiffFn h φ m)‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
        (fun h ↦ ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
          CircleMethod.stdExp (weylIterDiffFn h φ m)‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hScard
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hinner : ∀ h ∈ S,
        ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
          CircleMethod.stdExp (weylIterDiffFn h φ m)‖ ^ 2 ≤
        4 * (L : ℝ) ^ 2 / (H : ℝ) +
          (4 * (L : ℝ) / (H : ℝ)) *
            ∑ h₀ ∈ Finset.Ico 1 H,
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - (h₀ + ∑ i, h i)),
                CircleMethod.stdExp (weylIterDiffFn (Fin.cons h₀ h) φ m)‖ := by
      intro h _
      set M₂' : ℕ := M₂ - ∑ i, h i
      have hdiff_eq : ∀ h₀ m : ℕ,
          weylIterDiffFn h φ (m + h₀) - weylIterDiffFn h φ m =
            weylIterDiffFn (Fin.cons h₀ h) φ m := fun h₀ m ↦ by
        rw [weylIterDiffFn_succ]
        exact weylIterDiff_sub_shift (List.ofFn h) φ h₀ m
      have hs := norm_sum_Ioc_stdExp_sq_le_step hH1
        (by omega : M₂' - M₁ ≤ L) hHL (weylIterDiffFn h φ)
      refine hs.trans (add_le_add_right ?_ _)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₀ _ ↦ ?_) (by positivity)
      simp_rw [hdiff_eq h₀]
      rw [show M₂' - h₀ = M₂ - (h₀ + ∑ i, h i) by omega]
    have hsum_split :
        ∑ h' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.Ico 1 H),
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h' i),
            CircleMethod.stdExp (weylIterDiffFn h' φ m)‖ =
        ∑ h ∈ S, ∑ h₀ ∈ Finset.Ico 1 H,
          ‖∑ m ∈ Finset.Ioc M₁ (M₂ - (h₀ + ∑ i, h i)),
            CircleMethod.stdExp (weylIterDiffFn (Fin.cons h₀ h) φ m)‖ := by
      rw [← Finset.sum_product']
      refine (Finset.sum_bij (fun (p : (Fin k → ℕ) × ℕ) _ ↦ Fin.cons p.2 p.1)
        ?_ ?_ ?_ ?_).symm
      · intro ⟨h, h₀⟩ hp
        simp only [Finset.mem_product, S, Fintype.mem_piFinset, Finset.mem_Ico] at hp ⊢
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using hp.2
        · intro j; simpa using hp.1 j
      · intro ⟨h₁, a₁⟩ _ ⟨h₂, a₂⟩ _ heq
        have ha : a₁ = a₂ := by simpa using congr_fun heq 0
        have hh : h₁ = h₂ := by
          ext j; simpa using congr_fun heq j.succ
        exact Prod.ext hh ha
      · intro h' hh'
        simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hh'
        refine ⟨(Fin.tail h', h' 0), ?_, Fin.cons_self_tail h'⟩
        simp only [Finset.mem_product, S, Fintype.mem_piFinset, Finset.mem_Ico]
        exact ⟨fun j ↦ hh' j.succ, hh' 0⟩
      · intro ⟨h, h₀⟩ _
        simp [Fin.sum_univ_succ]
    change ((1 / ((H : ℝ) ^ k * (L : ℝ))) *
      ∑ h ∈ S, ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
        CircleMethod.stdExp (weylIterDiffFn h φ m)‖) ^ 2 ≤
      4 / (H : ℝ) + 4 * A (k + 1)
    rw [mul_pow, one_div, inv_pow]
    have hpow_eq : ((H : ℝ) ^ k * (L : ℝ)) ^ 2 = (H : ℝ) ^ (2 * k) * (L : ℝ) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [hpow_eq]
    have hinner_sum :
        ∑ h ∈ S,
          (4 * (L : ℝ) ^ 2 / (H : ℝ) +
            (4 * (L : ℝ) / (H : ℝ)) *
              ∑ h₀ ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.Ioc M₁ (M₂ - (h₀ + ∑ i, h i)),
                  CircleMethod.stdExp (weylIterDiffFn (Fin.cons h₀ h) φ m)‖) ≤
        (H : ℝ) ^ k * (4 * (L : ℝ) ^ 2 / (H : ℝ)) +
          (4 * (L : ℝ) / (H : ℝ)) *
            ∑ h' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.Ico 1 H),
              ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h' i),
                CircleMethod.stdExp (weylIterDiffFn h' φ m)‖ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← hsum_split]
      gcongr
    have h1 :
        ((H : ℝ) ^ (2 * k) * (L : ℝ) ^ 2)⁻¹ *
          (∑ h ∈ S, ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h i),
            CircleMethod.stdExp (weylIterDiffFn h φ m)‖) ^ 2 ≤
        ((H : ℝ) ^ (2 * k) * (L : ℝ) ^ 2)⁻¹ *
          ((H : ℝ) ^ k * ((H : ℝ) ^ k * (4 * (L : ℝ) ^ 2 / (H : ℝ)) +
            (4 * (L : ℝ) / (H : ℝ)) *
              ∑ h' ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Finset.Ico 1 H),
                ‖∑ m ∈ Finset.Ioc M₁ (M₂ - ∑ i, h' i),
                  CircleMethod.stdExp (weylIterDiffFn h' φ m)‖)) := by
      refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.sum_le_sum fun h hh ↦ hinner h hh).trans hinner_sum
    refine h1.trans_eq ?_
    dsimp only [A]
    rw [pow_succ']
    field_simp [hHpos.ne', hLpos.ne']
    ring
  have hind : ∀ k : ℕ, (A 0) ^ (2 ^ k) ≤ 10 ^ (2 ^ k - 1) * (1 / (H : ℝ) + A k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Nat.sub_self, pow_one, one_mul, one_div]
      have hnonneg : 0 ≤ (H : ℝ)⁻¹ := by positivity
      linarith
    | succ k ih =>
      have hAk_nonneg : 0 ≤ A k := by positivity
      have hAk1_nonneg : 0 ≤ A (k + 1) := by positivity
      have hsq1 : (A 0) ^ (2 ^ (k + 1)) ≤ (10 ^ (2 ^ k - 1) * (1 / (H : ℝ) + A k)) ^ 2 := by
        rw [pow_succ, pow_mul]
        exact pow_le_pow_left₀ (by positivity) ih 2
      have hsq2 : (1 / (H : ℝ) + A k) ^ 2 ≤ 2 / (H : ℝ) + 2 * (A k) ^ 2 := by
        have hHinv_nn : 0 ≤ 1 / (H : ℝ) := by positivity
        have hHinv_le1 : 1 / (H : ℝ) ≤ 1 := div_le_one_of_le₀
          (by exact_mod_cast hH1) hHpos.le
        have hHinv_sq : (1 / (H : ℝ)) ^ 2 ≤ 1 / (H : ℝ) := by nlinarith
        have hquad : (1 / (H : ℝ) + A k) ^ 2 ≤ 2 * (1 / (H : ℝ)) ^ 2 + 2 * (A k) ^ 2 := by
          linarith [sq_nonneg (1 / (H : ℝ) - A k)]
        linarith [show 2 / (H : ℝ) = 2 * (1 / (H : ℝ)) by ring]
      have hstep_k := hstep k
      have hpow_idx : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have h10 : ((10 : ℝ) ^ (2 ^ k - 1)) ^ 2 * 10 = (10 : ℝ) ^ (2 ^ (k + 1) - 1) := by
        rw [← pow_mul (10 : ℝ), ← pow_succ, hpow_idx]
      calc (A 0) ^ (2 ^ (k + 1))
          ≤ ((10 : ℝ) ^ (2 ^ k - 1)) ^ 2 * (1 / (H : ℝ) + A k) ^ 2 := by
              rw [← mul_pow]; exact hsq1
        _ ≤ ((10 : ℝ) ^ (2 ^ k - 1)) ^ 2 * (2 / (H : ℝ) + 2 * (4 / (H : ℝ) + 4 * A (k + 1))) := by
              refine mul_le_mul_of_nonneg_left (hsq2.trans ?_) (by positivity)
              linarith
        _ = ((10 : ℝ) ^ (2 ^ k - 1)) ^ 2 * (10 / (H : ℝ) + 8 * A (k + 1)) := by ring
        _ ≤ ((10 : ℝ) ^ (2 ^ k - 1)) ^ 2 * (10 * (1 / (H : ℝ) + A (k + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : 0 ≤ 1 / (H : ℝ) := by positivity
              linarith [show 10 / (H : ℝ) = 10 * (1 / (H : ℝ)) by ring]
        _ = (10 : ℝ) ^ (2 ^ (k + 1) - 1) * (1 / (H : ℝ) + A (k + 1)) := by
              rw [← mul_assoc, h10]
  have hr_bound := hind r
  rw [hA0, div_pow] at hr_bound
  have h10_le : (10 : ℝ) ^ (2 ^ r - 1) ≤ (10 : ℝ) ^ (2 ^ r) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hLpow_pos : 0 < (L : ℝ) ^ (2 ^ r) := pow_pos hLpos _
  rw [div_le_iff₀ hLpow_pos] at hr_bound
  calc ‖∑ m ∈ Finset.Ioc M₁ M₂, CircleMethod.stdExp (φ m)‖ ^ (2 ^ r)
      ≤ (10 : ℝ) ^ (2 ^ r - 1) * (1 / (H : ℝ) + A r) * (L : ℝ) ^ (2 ^ r) := hr_bound
    _ ≤ (10 : ℝ) ^ (2 ^ r) * (1 / (H : ℝ) + A r) * (L : ℝ) ^ (2 ^ r) := by gcongr
    _ = (10 * (L : ℝ)) ^ (2 ^ r) * (1 / (H : ℝ) + A r) := by rw [mul_pow]; ring

/-! ### Section 2: Smooth Derivative Scale for Iterated Logarithmic Differences -/

private def weylIterDiffReal : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | d :: ds, f, x => weylIterDiffReal ds (fun y ↦ f (y + (d : ℝ)) - f y) x

private lemma weylIterDiffReal_natCast (ds : List ℕ) (f : ℝ → ℝ) (n : ℕ) :
    weylIterDiff ds (fun m ↦ f (m : ℝ)) n = weylIterDiffReal ds f (n : ℝ) := by
  induction ds generalizing f n with
  | nil => rfl
  | cons d ds ih =>
    simp only [weylIterDiff_cons, weylIterDiffReal, Nat.cast_add]
    exact ih (fun y ↦ f (y + (d : ℝ)) - f y) n

private lemma contDiffOn_weylIterDiffReal (ds : List ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) :
    ContDiffOn ℝ ⊤ (weylIterDiffReal ds f) (Set.Ioi 0) := by
  induction ds generalizing f with
  | nil => exact hf
  | cons d ds ih =>
    refine ih ((hf.comp (contDiff_id.add contDiff_const).contDiffOn ?_).sub hf)
    intro y hy
    change 0 < y at hy
    change 0 < y + (d : ℝ)
    positivity

private lemma differentiableAt_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (iteratedDeriv j f) y := by
  have hlt : ((j : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) := WithTop.coe_lt_top _
  have hd := (hf.differentiableOn_iteratedDerivWithin (m := j) hlt
    isOpen_Ioi.uniqueDiffOn y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
  exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hz).symm

private lemma iteratedDeriv_sub_shift_eq_integral {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) (d : ℕ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y ↦ f (y + (d : ℝ)) - f y) x =
      ∫ u in (0 : ℝ)..(d : ℝ), iteratedDeriv (j + 1) f (x + u) := by
  have hsub_diff : ∀ y ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv j (fun z ↦ f (z + (d : ℝ)) - f z) y =
        iteratedDeriv j f (y + (d : ℝ)) - iteratedDeriv j f y := by
    intro y hy
    have hy_open : Set.Ioi (0 : ℝ) ∈ 𝓝 y := isOpen_Ioi.mem_nhds hy
    have hyd_open : Set.Ioi (0 : ℝ) ∈ 𝓝 (y + (d : ℝ)) :=
      isOpen_Ioi.mem_nhds (by change 0 < y at hy; change 0 < y + (d : ℝ); positivity)
    have hf1 : ContDiffAt ℝ ⊤ f (y + (d : ℝ)) := hf.contDiffAt hyd_open
    have hf2 : ContDiffAt ℝ ⊤ f y := hf.contDiffAt hy_open
    have hcomp : ContDiffAt ℝ ⊤ (fun z ↦ f (z + (d : ℝ))) y :=
      hf1.comp y (contDiffAt_id.add contDiffAt_const)
    have hsub_fn : (fun z ↦ f (z + (d : ℝ)) - f z) = (fun z ↦ f (z + (d : ℝ))) - f := rfl
    rw [hsub_fn, iteratedDeriv_sub (hcomp.of_le le_top) (hf2.of_le le_top),
      iteratedDeriv_comp_add_const]
  rw [hsub_diff x hx]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (d : ℝ),
      HasDerivAt (fun v ↦ iteratedDeriv j f (x + v)) (iteratedDeriv (j + 1) f (x + u)) u := by
    intro u hu
    rw [Set.uIcc_of_le (Nat.cast_nonneg d)] at hu
    have hxu : 0 < x + u := by linarith [hu.1]
    have hdat : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f (x + u)) (x + u) := by
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hf j hxu).hasDerivAt
    have hc := hdat.comp u ((hasDerivAt_id u).const_add x)
    rw [mul_one] at hc
    exact hc
  have hint : IntervalIntegrable (fun u ↦ iteratedDeriv (j + 1) f (x + u)) volume 0 (d : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    rw [Set.uIcc_of_le (Nat.cast_nonneg d)] at hu
    have hxu : 0 < x + u := by linarith [hu.1]
    have hcont := (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hf (j + 1) hxu).continuousAt
    exact (hcont.comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa using hftc.symm

private lemma iteratedDeriv_log_scaled (t : ℝ) {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv m (fun y ↦ -(t / (2 * π)) * Real.log y) x =
      (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) * (-(t / (2 * π))) * x ^ (-(m : ℤ)) := by
  rw [iteratedDeriv_const_mul_field]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have h1 : iteratedDeriv (k + 1) Real.log x = iteratedDeriv k (fun y ↦ y⁻¹) x := by
    rw [iteratedDeriv_succ']
    have hev : deriv Real.log =ᶠ[𝓝 x] fun y ↦ y⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hx.ne'] with y hy
      exact Real.deriv_log y
    exact Filter.EventuallyEq.iteratedDeriv_eq k hev
  rw [h1]
  have hinv : ∀ (n : ℕ) {z : ℝ}, 0 < z →
      iteratedDeriv n (fun y ↦ y⁻¹) z =
        (-1 : ℝ) ^ n * (n.factorial : ℝ) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
    intro n
    induction n with
    | zero =>
      intro z _
      simp
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hev : deriv (iteratedDeriv n (fun y ↦ y⁻¹)) =ᶠ[𝓝 z]
          fun y ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (-((n + 1 : ℕ) : ℝ)) *
            y ^ (-((n + 2 : ℕ) : ℤ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
        change 0 < y at hy
        have hev_eq : iteratedDeriv n (fun w ↦ w⁻¹) =ᶠ[𝓝 y]
            fun w ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * w ^ (-((n + 1 : ℕ) : ℤ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hy] with w hw using ih hw
        rw [Filter.EventuallyEq.deriv_eq hev_eq]
        have hd := (hasDerivAt_zpow (-((n + 1 : ℕ) : ℤ)) y (Or.inl hy.ne')).const_mul
          ((-1 : ℝ) ^ n * (n.factorial : ℝ))
        refine hd.deriv.trans ?_
        have hexp : -((n + 1 : ℕ) : ℤ) - 1 = -((n + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hexp]
        push_cast
        ring
      rw [hev.self_of_nhds, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  rw [hinv k hx]
  ring

private noncomputable def logPhaseSign (m : ℕ) (t : ℝ) : ℝ :=
  if 0 ≤ (-1 : ℝ) ^ (m - 1) * (-(t / (2 * π))) then 1 else -1

private def realProd : List ℕ → ℝ
  | [] => 1
  | d :: ds => (d : ℝ) * realProd ds

private lemma realProd_ofFn {r : ℕ} (h : Fin r → ℕ) :
    realProd (List.ofFn h) = ∏ i, (h i : ℝ) := by
  induction r with
  | zero => simp [realProd]
  | succ r ih =>
    rw [List.ofFn_succ, realProd, Fin.prod_univ_succ, ih]

private lemma weylIterDiffReal_sub_shift (ds : List ℕ) (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    weylIterDiffReal ds (fun y ↦ f (y + (d : ℝ)) - f y) x =
      weylIterDiffReal ds f (x + (d : ℝ)) - weylIterDiffReal ds f x := by
  induction ds generalizing f x with
  | nil => rfl
  | cons e ds ih =>
    dsimp only [weylIterDiffReal]
    rw [← ih (fun y ↦ f (y + (e : ℝ)) - f y)]
    congr 1; ext y
    have harg : y + (e : ℝ) + (d : ℝ) = y + (d : ℝ) + (e : ℝ) := by ring
    rw [harg]; ring

private lemma weylIterDiffReal_log_hasSmoothDerivScale {r : ℕ} (h : Fin r → ℕ)
    {M N : ℕ} (hM1 : 1 ≤ M) (hMN : N ≤ 2 * M)
    (hsum_lt : ∑ i, h i < N - M) (t : ℝ) :
    let L' : ℕ := N - M - ∑ i, h i
    let A : ℝ := |t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ))
    CircleMethod.HasSmoothDerivScale
      (weylIterDiffReal (List.ofFn h) (fun y ↦ -(t / (2 * π)) * Real.log y))
      (M : ℝ) (L' : ℝ) A
      (fun j ↦ ((j + r - 1).factorial : ℝ) / (2 * π * (2 : ℝ) ^ (j + r)))
      (fun j ↦ ((j + r - 1).factorial : ℝ) / (2 * π)) := by
  intro L' A
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have h2pi_pos : 0 < 2 * π := by positivity
  have hf_cd : ContDiffOn ℝ ⊤ (fun y ↦ -(t / (2 * π)) * Real.log y) (Set.Ioi 0) :=
    contDiffOn_const.mul fun y hy ↦ (Real.contDiffAt_log.mpr (ne_of_gt hy)).contDiffWithinAt
  have h_bound : ∀ (ds : List ℕ) (j : ℕ) (x : ℝ),
      1 ≤ j → M ≤ x → x + (ds.sum : ℝ) ≤ 2 * (M : ℝ) →
      (((j + ds.length - 1).factorial : ℝ) / (2 * π * (2 : ℝ) ^ (j + ds.length))) *
          (|t| * realProd ds * (M : ℝ) ^ (-((j + ds.length : ℕ) : ℤ))) ≤
        |iteratedDeriv j (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) x| ∧
      |iteratedDeriv j (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) x| ≤
        (((j + ds.length - 1).factorial : ℝ) / (2 * π)) *
          (|t| * realProd ds * (M : ℝ) ^ (-((j + ds.length : ℕ) : ℤ))) ∧
      iteratedDeriv j (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) x =
        logPhaseSign (j + ds.length) t *
          |iteratedDeriv j (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) x| := by
    intro ds
    induction ds with
    | nil =>
      intro j x hj hxM hx2M
      simp only [weylIterDiffReal, List.length_nil, List.sum_nil, Nat.cast_zero, add_zero,
        realProd, mul_one] at hx2M ⊢
      have hxpos : 0 < x := lt_of_lt_of_le hMpos hxM
      rw [iteratedDeriv_log_scaled t hj hxpos]
      have hfac_pos : (0 : ℝ) < ((j - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpow_pos : 0 < x ^ (-(j : ℤ)) := zpow_pos hxpos _
      have habs :
          |(-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) * (-(t / (2 * π))) * x ^ (-(j : ℤ))| =
            (((j - 1).factorial : ℝ) / (2 * π)) * (|t| * x ^ (-(j : ℤ))) := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos hfac_pos, abs_neg, abs_div, abs_of_pos h2pi_pos, abs_of_pos hpow_pos]
        ring
      have hzpow_le : x ^ (-(j : ℤ)) ≤ (M : ℝ) ^ (-(j : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hMpos j) (pow_le_pow_left₀ hMpos.le hxM j)
      have hzpow_ge : (2 : ℝ) ^ (-(j : ℤ)) * (M : ℝ) ^ (-(j : ℤ)) ≤ x ^ (-(j : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast,
          ← mul_inv, ← mul_pow]
        exact inv_anti₀ (pow_pos hxpos j) (pow_le_pow_left₀ (by positivity) hx2M j)
      refine ⟨?_, ?_, ?_⟩
      · rw [habs]
        have h1 : (((j - 1).factorial : ℝ) / (2 * π * (2 : ℝ) ^ j)) *
            (|t| * (M : ℝ) ^ (-(j : ℤ))) =
            (((j - 1).factorial : ℝ) / (2 * π)) *
              (|t| * ((2 : ℝ) ^ (-(j : ℤ)) * (M : ℝ) ^ (-(j : ℤ)))) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_inv]
          ring
        rw [h1]
        gcongr
      · rw [habs]
        gcongr
      · dsimp only [logPhaseSign]
        have hfac_prod :
            (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) * (-(t / (2 * π))) * x ^ (-(j : ℤ)) =
            ((-1 : ℝ) ^ (j - 1) * (-(t / (2 * π)))) *
              (((j - 1).factorial : ℝ) * x ^ (-(j : ℤ))) := by ring
        rw [hfac_prod]
        split_ifs with hnonneg
        · rw [one_mul, abs_of_nonneg (mul_nonneg hnonneg (mul_nonneg hfac_pos.le hpow_pos.le))]
        · push Not at hnonneg
          rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnonneg.le
            (mul_nonneg hfac_pos.le hpow_pos.le))]
          ring
    | cons d ds ih =>
      intro j x hj hxM hx2M
      have hxpos : 0 < x := lt_of_lt_of_le hMpos hxM
      have hcd_ds := contDiffOn_weylIterDiffReal ds hf_cd
      have heq_int :
          iteratedDeriv j (weylIterDiffReal (d :: ds) (fun y ↦ -(t / (2 * π)) * Real.log y)) x =
            ∫ u in (0 : ℝ)..(d : ℝ),
              iteratedDeriv (j + 1) (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y))
                (x + u) := by
        dsimp only [weylIterDiffReal]
        have hfn :
            (fun y ↦ weylIterDiffReal ds
              (fun z ↦ -(t / (2 * π)) * Real.log (z + (d : ℝ)) - -(t / (2 * π)) * Real.log z) y) =
            (fun y ↦ weylIterDiffReal ds (fun z ↦ -(t / (2 * π)) * Real.log z) (y + (d : ℝ)) -
              weylIterDiffReal ds (fun z ↦ -(t / (2 * π)) * Real.log z) y) :=
          funext fun y ↦ weylIterDiffReal_sub_shift ds (fun z ↦ -(t / (2 * π)) * Real.log z) d y
        rw [hfn]
        exact iteratedDeriv_sub_shift_eq_integral hcd_ds d j hxpos
      have hcont_int : ContinuousOn
          (fun u ↦ iteratedDeriv (j + 1)
            (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u))
          (Set.Icc 0 (d : ℝ)) := by
        intro u hu
        have hxu : 0 < x + u := by linarith [hu.1]
        have hcont :=
          (differentiableAt_iteratedDeriv_of_contDiffOn_Ioi hcd_ds (j + 1) hxu).continuousAt
        exact (hcont.comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt
      have hidx_eq : j + (d :: ds).length = j + 1 + ds.length := by
        simp only [List.length_cons]; omega
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) (d : ℝ),
          (((j + 1 + ds.length - 1).factorial : ℝ) / (2 * π * (2 : ℝ) ^ (j + 1 + ds.length))) *
              (|t| * realProd ds * (M : ℝ) ^ (-((j + 1 + ds.length : ℕ) : ℤ))) ≤
            |iteratedDeriv (j + 1) (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y))
              (x + u)| ∧
          |iteratedDeriv (j + 1) (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y))
              (x + u)| ≤
            (((j + 1 + ds.length - 1).factorial : ℝ) / (2 * π)) *
              (|t| * realProd ds * (M : ℝ) ^ (-((j + 1 + ds.length : ℕ) : ℤ))) ∧
          iteratedDeriv (j + 1) (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y))
              (x + u) =
            logPhaseSign (j + 1 + ds.length) t *
              |iteratedDeriv (j + 1) (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y))
                (x + u)| := by
        intro u hu
        exact ih (j + 1) (x + u) (by omega) (by linarith [hu.1])
          (by simp only [List.sum_cons, Nat.cast_add] at hx2M; linarith [hu.2])
      have hint_pull :
          iteratedDeriv j (weylIterDiffReal (d :: ds) (fun y ↦ -(t / (2 * π)) * Real.log y)) x =
            logPhaseSign (j + 1 + ds.length) t *
              ∫ u in (0 : ℝ)..(d : ℝ),
                |iteratedDeriv (j + 1)
                  (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u)| := by
        rw [heq_int, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (Nat.cast_nonneg d)] at hu
        exact (hpt u hu).2.2
      have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..(d : ℝ),
          |iteratedDeriv (j + 1)
            (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u)| :=
        intervalIntegral.integral_nonneg (Nat.cast_nonneg d) fun _ _ ↦ abs_nonneg _
      have hsgn_abs : |logPhaseSign (j + 1 + ds.length) t| = 1 := by
        dsimp only [logPhaseSign]; split_ifs <;> simp
      have habs_int :
          |iteratedDeriv j (weylIterDiffReal (d :: ds) (fun y ↦ -(t / (2 * π)) * Real.log y)) x| =
            ∫ u in (0 : ℝ)..(d : ℝ),
              |iteratedDeriv (j + 1)
                (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u)| := by
        rw [hint_pull, abs_mul, hsgn_abs, one_mul, abs_of_nonneg hint_nonneg]
      have hint_abs : IntervalIntegrable (fun u ↦
          |iteratedDeriv (j + 1)
            (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u)|)
          volume 0 (d : ℝ) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (Nat.cast_nonneg d)]
        exact hcont_int.abs
      have hlo_int :
          (((j + 1 + ds.length - 1).factorial : ℝ) / (2 * π * (2 : ℝ) ^ (j + 1 + ds.length))) *
              (|t| * realProd (d :: ds) * (M : ℝ) ^ (-((j + 1 + ds.length : ℕ) : ℤ))) ≤
            ∫ u in (0 : ℝ)..(d : ℝ),
              |iteratedDeriv (j + 1)
                (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u)| := by
        have h1 := intervalIntegral.integral_mono_on (Nat.cast_nonneg d)
          intervalIntegrable_const hint_abs (fun u hu ↦ (hpt u hu).1)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        refine h1.trans_eq' ?_
        dsimp only [realProd]
        ring
      have hhi_int :
          ∫ u in (0 : ℝ)..(d : ℝ),
              |iteratedDeriv (j + 1)
                (weylIterDiffReal ds (fun y ↦ -(t / (2 * π)) * Real.log y)) (x + u)| ≤
            (((j + 1 + ds.length - 1).factorial : ℝ) / (2 * π)) *
              (|t| * realProd (d :: ds) * (M : ℝ) ^ (-((j + 1 + ds.length : ℕ) : ℤ))) := by
        have h1 := intervalIntegral.integral_mono_on (Nat.cast_nonneg d)
          hint_abs intervalIntegrable_const (fun u hu ↦ (hpt u hu).2.1)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
        refine h1.trans_eq ?_
        dsimp only [realProd]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [habs_int, hidx_eq]; exact hlo_int
      · rw [habs_int, hidx_eq]; exact hhi_int
      · conv_lhs => rw [hint_pull]
        rw [habs_int, hidx_eq]
  rw [CircleMethod.hasSmoothDerivScale_iff]
  refine ⟨(contDiffOn_weylIterDiffReal (List.ofFn h) hf_cd).mono fun x hx ↦ ?_,
    fun j hj ↦ ?_⟩
  · change (M : ℝ) ≤ x ∧ x ≤ (M : ℝ) + (L' : ℝ) at hx
    change 0 < x
    linarith [hx.1]
  · have hfac_pos : (0 : ℝ) < ((j + r - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + r) := one_le_pow₀ (by norm_num)
    refine ⟨by positivity, ?_, fun x hx ↦ ?_⟩
    · refine div_le_div_of_nonneg_left hfac_pos.le h2pi_pos ?_
      nlinarith
    · change (M : ℝ) ≤ x ∧ x ≤ (M : ℝ) + (L' : ℝ) at hx
      have hsum_fn : ((List.ofFn h).sum : ℝ) = ((∑ i, h i : ℕ) : ℝ) := by
        rw [List.sum_ofFn]
      have hlen_fn : (List.ofFn h).length = r := List.length_ofFn
      have hx2M : x + ((List.ofFn h).sum : ℝ) ≤ 2 * (M : ℝ) := by
        rw [hsum_fn]
        have hle : M + L' + ∑ i, h i ≤ 2 * M := by dsimp only [L']; omega
        have hle' : (M : ℝ) + (L' : ℝ) + ((∑ i, h i : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hle
        linarith [hx.2]
      obtain ⟨hlo, hhi, _⟩ := h_bound (List.ofFn h) j x hj hx.1 hx2M
      rw [hlen_fn, realProd_ofFn] at hlo hhi
      have hexp_eq : -((j + r : ℕ) : ℤ) = -(r + 1 : ℤ) + (1 - (j : ℤ)) := by push_cast; ring
      have hzpow_eq :
          (M : ℝ) ^ (-((j + r : ℕ) : ℤ)) =
            (M : ℝ) ^ (-(r + 1 : ℤ)) * (M : ℝ) ^ (1 - (j : ℤ)) := by
        rw [hexp_eq, zpow_add₀ hMpos.ne']
      dsimp only [A]
      rw [hzpow_eq] at hlo hhi
      exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Weyl's Exponential Sum and Subconvexity Theorems -/

private lemma cpow_neg_I_eq_stdExp (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (-(t : ℂ) * I) = CircleMethod.stdExp (-(t / (2 * π)) * Real.log n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [CircleMethod.stdExp_def, Complex.cpow_def_of_ne_zero hnne,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le]
  congr 1; push_cast; field_simp

private lemma weyl_r_step_algebra (r L H M : ℕ) (t C_vdc K S_norm sumVal : ℝ)
    (hM1 : 1 ≤ M) (ht : 1 ≤ |t|) (hM_le : (M : ℝ) ≤ |t| ^ ((3 : ℝ) / ((r : ℝ) + 2)))
    (hlogM_ge1 : 1 ≤ Real.log ((M : ℝ) + 2)) (hLM : L ≤ M)
    (hL_small : (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
      |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) < (L : ℝ))
    (hH1 : 1 ≤ H) (hHL : H ≤ L)
    (hH_le_M : (H : ℝ) ≤ (M : ℝ) * |t| ^ (-(1 / ((r : ℝ) + 2))))
    (hH_cases : H = L ∨ (M : ℝ) * |t| ^ (-(1 / ((r : ℝ) + 2))) / 2 ≤ (H : ℝ))
    (hCvdc1 : 1 ≤ C_vdc) (hK_def : K = 10 * (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)))
    (hS_norm : 0 ≤ S_norm)
    (hvdc : S_norm ^ (2 ^ r) ≤ (10 * (L : ℝ)) ^ (2 ^ r) *
      (1 / (H : ℝ) + 1 / ((H : ℝ) ^ r * (L : ℝ)) * sumVal))
    (hsum_nonneg : 0 ≤ sumVal)
    (hsum_all : sumVal ≤ C_vdc * (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) *
        (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) +
      (2 : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * (Real.log ((M : ℝ) + 2)) ^ r) +
      (H : ℝ) ^ r * (r : ℝ)) :
    S_norm ≤ K * (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
      |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) * (Real.log ((M : ℝ) + 2)) ^ r := by
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have htpos : 0 < |t| := by linarith
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hL_le_M : (L : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hLM
  set α : ℝ := 1 / ((r : ℝ) + 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set T₀ : ℝ := (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
    |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r))
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_pow : T₀ ^ (2 ^ r) = (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α := by
    have hm1 : ((M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ)))) ^ (2 ^ r) =
        (M : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * ((2 ^ r : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    have ht1 : (|t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r))) ^ (2 ^ r) =
        |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r) * ((2 ^ r : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
    have he1 : (1 - (2 : ℝ) ^ (-(r : ℤ))) * (2 : ℝ) ^ r = ((2 ^ r - 1 : ℕ) : ℝ) := by
      rw [sub_mul, one_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity),
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have he2 : 1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r) * (2 : ℝ) ^ r = α := by
      dsimp [α]; field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
    dsimp only [T₀]
    rw [mul_pow, hm1, ht1, Nat.cast_pow, Nat.cast_ofNat, he1, he2, Real.rpow_natCast]
  have h10T₀ : (10 * T₀) ^ (2 ^ r) = (10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by
    rw [mul_pow, hT₀_pow]
  have hterm1_bound : ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / (H : ℝ)) ≤ 3 * (10 * T₀) ^ (2 ^ r) := by
    rcases hH_cases with hH_eq_L | hH_gt
    · rw [hH_eq_L]
      have hLpow : ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / (L : ℝ)) =
          (10 : ℝ) ^ (2 ^ r) * (L : ℝ) ^ (2 ^ r - 1) := by
        rw [mul_pow, mul_assoc]; congr 1
        have hLsplit : (L : ℝ) ^ (2 ^ r) = (L : ℝ) ^ (2 ^ r - 1) * (L : ℝ) := by
          have : 2 ^ r = (2 ^ r - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
          conv_lhs => rw [this, pow_succ]
        rw [hLsplit]; field_simp [hLpos.ne']
      rw [hLpow, h10T₀]
      have hM_le_T₀ : (M : ℝ) ^ (2 ^ r - 1) ≤ (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α :=
        le_mul_of_one_le_right (pow_nonneg hMpos.le _) (Real.one_le_rpow ht hα_pos.le)
      calc (10 : ℝ) ^ (2 ^ r) * (L : ℝ) ^ (2 ^ r - 1)
          ≤ (10 : ℝ) ^ (2 ^ r) * (M : ℝ) ^ (2 ^ r - 1) := by gcongr
        _ ≤ (10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by gcongr
        _ ≤ 3 * ((10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α)) := by
            have hnn : 0 ≤ (10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by positivity
            linarith
    · have hLpow_le : (10 * (L : ℝ)) ^ (2 ^ r) ≤ (10 : ℝ) ^ (2 ^ r) * (M : ℝ) ^ (2 ^ r) := by
        rw [mul_pow]; gcongr
      have hM_split : (M : ℝ) ^ (2 ^ r) = (M : ℝ) ^ (2 ^ r - 1) * (M : ℝ) := by
        have : 2 ^ r = (2 ^ r - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
        conv_lhs => rw [this, pow_succ]
      rw [h10T₀]
      calc ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / (H : ℝ))
          ≤ ((10 : ℝ) ^ (2 ^ r) * (M : ℝ) ^ (2 ^ r)) *
              (1 / ((M : ℝ) * |t| ^ (-α) / 2)) := by gcongr
        _ = 2 * ((10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α)) := by
            rw [hM_split, Real.rpow_neg htpos.le]
            field_simp [hMpos.ne', (Real.rpow_pos_of_pos htpos α).ne']
        _ ≤ 3 * ((10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α)) := by
            have hnn : 0 ≤ (10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by positivity
            linarith
  have hpref :
      ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / ((H : ℝ) ^ r * (L : ℝ))) ≤
        (10 : ℝ) ^ (2 ^ r) * (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r := by
    have hLpow : ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / ((H : ℝ) ^ r * (L : ℝ))) =
        (10 : ℝ) ^ (2 ^ r) * (L : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r := by
      rw [mul_pow]
      have hLsplit : (L : ℝ) ^ (2 ^ r) = (L : ℝ) ^ (2 ^ r - 1) * (L : ℝ) := by
        have : 2 ^ r = (2 ^ r - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
        conv_lhs => rw [this, pow_succ]
      rw [hLsplit]; field_simp [hLpos.ne', (pow_pos hHpos r).ne']
    rw [hLpow]; gcongr
  have hlog_pow_ge1 : 1 ≤ ((Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r) :=
    one_le_pow₀ (one_le_pow₀ hlogM_ge1)
  have hlog_r_le : (Real.log ((M : ℝ) + 2)) ^ r ≤ ((Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r) :=
    le_self_pow₀ (one_le_pow₀ hlogM_ge1) (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))
  have hpieceA : (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r *
      (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) * (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2)) ≤
      (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α := by
    have hH_comb : (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) / (H : ℝ) ^ r = (H : ℝ) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast (H : ℝ) r, ← Real.rpow_sub hHpos]; congr 1; ring
    have hH_rpow : (H : ℝ) ^ ((r : ℝ) / 2) ≤ ((M : ℝ) * |t| ^ (-α)) ^ ((r : ℝ) / 2) :=
      Real.rpow_le_rpow hHpos.le hH_le_M (by positivity)
    have hcalc : (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r *
        (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) * (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2)) =
        (M : ℝ) ^ (2 ^ r - 1) * (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) *
          ((H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) / (H : ℝ) ^ r)) := by ring
    rw [hcalc, hH_comb]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hMpos.le _)
    calc |t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) * (H : ℝ) ^ ((r : ℝ) / 2)
        ≤ |t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) *
            ((M : ℝ) * |t| ^ (-α)) ^ ((r : ℝ) / 2) := by gcongr
      _ = |t| ^ α := by
          rw [Real.mul_rpow hMpos.le (by positivity), ← Real.rpow_mul htpos.le,
            mul_comm (|t| ^ (1 / 2 : ℝ)), mul_mul_mul_comm,
            ← Real.rpow_add hMpos, ← Real.rpow_add htpos]
          have h0 : -((r : ℝ) / 2) + (r : ℝ) / 2 = 0 := by ring
          have ha : 1 / 2 + -α * ((r : ℝ) / 2) = α := by
            dsimp [α]; field_simp [(by positivity : (r : ℝ) + 2 ≠ 0)]; ring
          rw [h0, Real.rpow_zero, one_mul, ha]
  have hpieceB : (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1)) ≤
      (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by
    rcases hH_cases with hH_eq_L | hH_gt
    · have hT₀_lt_H : T₀ ≤ (H : ℝ) := by rw [hH_eq_L]; exact hL_small.le
      have hHr_ge : T₀ ^ r ≤ (H : ℝ) ^ r := pow_le_pow_left₀ hT₀_pos.le hT₀_lt_H r
      have hT₀r_eq : T₀ ^ r = (M : ℝ) ^ ((r : ℝ) * (1 - (2 : ℝ) ^ (-(r : ℤ)))) *
          |t| ^ ((r : ℝ) / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) := by
        dsimp only [T₀]
        rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ)))) r,
          ← Real.rpow_mul hMpos.le,
          ← Real.rpow_natCast (|t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r))) r,
          ← Real.rpow_mul htpos.le]
        congr 2 <;> ring
      have hdiv_le : |t|⁻¹ * (M : ℝ) ^ (r + 1) / (H : ℝ) ^ r ≤ |t| ^ α := by
        rw [div_le_iff₀ (pow_pos hHpos r)]
        have hM_step : |t|⁻¹ * (M : ℝ) ^ (r + 1) ≤
            |t| ^ α * ((M : ℝ) ^ ((r : ℝ) * (1 - (2 : ℝ) ^ (-(r : ℤ)))) *
              |t| ^ ((r : ℝ) / (((r : ℝ) + 2) * (2 : ℝ) ^ r))) := by
          have hM_diff : (M : ℝ) ^ (((r + 1 : ℕ) : ℝ)) =
              (M : ℝ) ^ ((r : ℝ) * (1 - (2 : ℝ) ^ (-(r : ℤ)))) *
                (M : ℝ) ^ (1 + (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) := by
            rw [← Real.rpow_add hMpos]; congr 1; push_cast; ring
          have ht_diff : |t| ^ (-1 : ℝ) = |t| ^ α * |t| ^ (-1 - α) := by
            rw [← Real.rpow_add htpos]; congr 1; ring
          have hlhs : |t|⁻¹ * (M : ℝ) ^ (r + 1) =
              (M : ℝ) ^ ((r : ℝ) * (1 - (2 : ℝ) ^ (-(r : ℤ)))) *
                (|t| ^ α *
                  ((M : ℝ) ^ (1 + (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) * |t| ^ (-1 - α))) := by
            rw [← Real.rpow_neg_one |t|, ← Real.rpow_natCast (M : ℝ) (r + 1), hM_diff, ht_diff]
            ring
          have hrhs : |t| ^ α * ((M : ℝ) ^ ((r : ℝ) * (1 - (2 : ℝ) ^ (-(r : ℤ)))) *
              |t| ^ ((r : ℝ) / (((r : ℝ) + 2) * (2 : ℝ) ^ r))) =
              (M : ℝ) ^ ((r : ℝ) * (1 - (2 : ℝ) ^ (-(r : ℤ)))) *
                (|t| ^ α * |t| ^ ((r : ℝ) / (((r : ℝ) + 2) * (2 : ℝ) ^ r))) := by ring
          rw [hlhs, hrhs]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Real.rpow_nonneg hMpos.le _)
          have hM_pow := Real.rpow_le_rpow hMpos.le hM_le
            (show (0 : ℝ) ≤ 1 + (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) by positivity)
          rw [← Real.rpow_mul htpos.le] at hM_pow
          calc (M : ℝ) ^ (1 + (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) * |t| ^ (-1 - α)
              ≤ |t| ^ ((3 : ℝ) / ((r : ℝ) + 2) * (1 + (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))) *
                  |t| ^ (-1 - α) := by gcongr
            _ = |t| ^ ((3 : ℝ) / ((r : ℝ) + 2) *
                  (1 + (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) + (-1 - α)) := by
                  rw [← Real.rpow_add htpos]
            _ ≤ |t| ^ ((r : ℝ) / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) := by
                  refine Real.rpow_le_rpow_of_exponent_le ht ?_
                  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
                  have hr2_pos : (0 : ℝ) < (r : ℝ) + 2 := by positivity
                  dsimp [α]; rw [zpow_neg, zpow_natCast]
                  have hdiff2 : (r : ℝ) / (((r : ℝ) + 2) * (2 : ℝ) ^ r) -
                      ((3 : ℝ) / ((r : ℝ) + 2) * (1 + (r : ℝ) * ((2 : ℝ) ^ r)⁻¹) +
                        (-1 - 1 / ((r : ℝ) + 2))) =
                      (r : ℝ) * ((2 : ℝ) ^ r - 2) / (((r : ℝ) + 2) * (2 : ℝ) ^ r) := by
                    field_simp [hr2_pos.ne', h2r_pos.ne']; ring
                  rw [← sub_nonneg, hdiff2]
                  rcases eq_or_ne r 0 with rfl | hr0
                  · simp
                  · have h2r2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
                      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
                      exact_mod_cast this
                    positivity
        exact hM_step.trans (mul_le_mul_of_nonneg_left (hT₀r_eq ▸ hHr_ge) (by positivity))
      calc (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1))
          = (M : ℝ) ^ (2 ^ r - 1) * (|t|⁻¹ * (M : ℝ) ^ (r + 1) / (H : ℝ) ^ r) := by ring
        _ ≤ (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α := by gcongr
        _ ≤ (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    · have hHr_gt : ((M : ℝ) * |t| ^ (-α) / 2) ^ r ≤ (H : ℝ) ^ r :=
        pow_le_pow_left₀ (by positivity) hH_gt r
      calc (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1))
          ≤ (M : ℝ) ^ (2 ^ r - 1) / ((M : ℝ) * |t| ^ (-α) / 2) ^ r *
              (|t|⁻¹ * (M : ℝ) ^ (r + 1)) := by gcongr
        _ = (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) * ((M : ℝ) * |t| ^ (-1 + (r : ℝ) * α))) := by
            rw [div_pow, mul_pow, ← Real.rpow_natCast (|t| ^ (-α)) r,
              ← Real.rpow_mul htpos.le, ← Real.rpow_neg_one |t|,
              ← Real.rpow_natCast (M : ℝ) (r + 1), ← Real.rpow_natCast (M : ℝ) r]
            have hM_sub : (M : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (M : ℝ) ^ (r : ℝ) = (M : ℝ) := by
              rw [← Real.rpow_sub hMpos]; push_cast; simp
            have ht_div : |t| ^ (-1 : ℝ) / |t| ^ (-α * (r : ℝ)) = |t| ^ (-1 + (r : ℝ) * α) := by
              rw [← Real.rpow_sub htpos]; congr 1; ring
            have hr1 : (M : ℝ) ^ (r : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hMpos r).ne'
            have hr2 : |t| ^ (-α * (r : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos htpos (-α * r)).ne'
            have h2r : ((2 : ℝ) ^ r) ≠ 0 := by positivity
            calc (M : ℝ) ^ (2 ^ r - 1) / ((M : ℝ) ^ (r : ℝ) * |t| ^ (-α * (r : ℝ)) / (2 : ℝ) ^ r) *
                  (|t| ^ (-1 : ℝ) * (M : ℝ) ^ ((r + 1 : ℕ) : ℝ))
                = (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) *
                    (((M : ℝ) ^ ((r + 1 : ℕ) : ℝ) / (M : ℝ) ^ (r : ℝ)) *
                      (|t| ^ (-1 : ℝ) / |t| ^ (-α * (r : ℝ))))) := by
                  field_simp [hr1, hr2, h2r]
              _ = (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) * ((M : ℝ) * |t| ^ (-1 + (r : ℝ) * α))) := by
                  rw [hM_sub, ht_div]
        _ ≤ (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by
            gcongr
            calc (M : ℝ) * |t| ^ (-1 + (r : ℝ) * α)
                ≤ |t| ^ ((3 : ℝ) / ((r : ℝ) + 2)) * |t| ^ (-1 + (r : ℝ) * α) := by gcongr
              _ = |t| ^ ((1 + (r : ℝ) - (r : ℝ)) / ((r : ℝ) + 2)) := by
                  rw [← Real.rpow_add htpos]; congr 1; dsimp [α]
                  field_simp [(by positivity : (r : ℝ) + 2 ≠ 0)]; ring
              _ ≤ |t| ^ α := by
                  refine Real.rpow_le_rpow_of_exponent_le ht ?_
                  dsimp [α]
                  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r])
                    (by positivity)
  have hpieceC : (M : ℝ) ^ (2 ^ r - 1) * (r : ℝ) ≤ (r : ℝ) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) := by
    have : (M : ℝ) ^ (2 ^ r - 1) ≤ (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α :=
      le_mul_of_one_le_right (pow_nonneg hMpos.le _) (Real.one_le_rpow ht hα_pos.le)
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  set B : ℝ := (10 : ℝ) ^ (2 ^ r) * ((M : ℝ) ^ (2 ^ r - 1) * |t| ^ α) *
    ((Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hterm1' : ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / (H : ℝ)) ≤ 3 * B := by
    refine hterm1_bound.trans ?_
    rw [h10T₀]; dsimp only [B]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) hlog_pow_ge1) (by norm_num)
  have hterm2' : ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / ((H : ℝ) ^ r * (L : ℝ)) * sumVal) ≤
      (C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) * B := by
    have h4r_eq : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    set U : ℝ := (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α
    set W : ℝ := ((Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r)
    calc ((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / ((H : ℝ) ^ r * (L : ℝ)) * sumVal)
        = (((10 * (L : ℝ)) ^ (2 ^ r)) * (1 / ((H : ℝ) ^ r * (L : ℝ)))) * sumVal := by ring
      _ ≤ ((10 : ℝ) ^ (2 ^ r) * (M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r) *
            (C_vdc * (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) *
              (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) +
            (2 : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * (Real.log ((M : ℝ) + 2)) ^ r) +
            (H : ℝ) ^ r * (r : ℝ)) := mul_le_mul hpref hsum_all hsum_nonneg (by positivity)
      _ = (10 : ℝ) ^ (2 ^ r) * (C_vdc * ((M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r *
              (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) * (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2)) +
            (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1))) *
              (Real.log ((M : ℝ) + 2)) ^ r) + (M : ℝ) ^ (2 ^ r - 1) * (r : ℝ)) := by
            field_simp [(pow_pos hHpos r).ne']
      _ ≤ (10 : ℝ) ^ (2 ^ r) *
            (C_vdc * (U * W + ((4 : ℝ) ^ r * U) * W) + ((r : ℝ) * U) * W) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by linarith)
              · exact hpieceA.trans (le_mul_of_one_le_right (by positivity) hlog_pow_ge1)
              · calc (2 : ℝ) ^ r * ((M : ℝ) ^ (2 ^ r - 1) / (H : ℝ) ^ r *
                      (|t|⁻¹ * (M : ℝ) ^ (r + 1))) * (Real.log ((M : ℝ) + 2)) ^ r
                    ≤ (2 : ℝ) ^ r * ((2 : ℝ) ^ r * U) * W := by gcongr
                  _ = ((4 : ℝ) ^ r * U) * W := by rw [← mul_assoc ((2 : ℝ) ^ r), h4r_eq]
            · exact hpieceC.trans (le_mul_of_one_le_right (by positivity) hlog_pow_ge1)
      _ ≤ (C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) * B := by
            have hrX : (r : ℝ) * B ≤ C_vdc * (r : ℝ) * B := by
              calc (r : ℝ) * B = 1 * ((r : ℝ) * B) := (one_mul _).symm
                _ ≤ C_vdc * ((r : ℝ) * B) :=
                    mul_le_mul_of_nonneg_right (by linarith)
                      (mul_nonneg (Nat.cast_nonneg r) hB_pos.le)
                _ = C_vdc * (r : ℝ) * B := by ring
            have hB_eq : (10 : ℝ) ^ (2 ^ r) * (C_vdc * (U * W + ((4 : ℝ) ^ r * U) * W) +
                ((r : ℝ) * U) * W) = (C_vdc * ((4 : ℝ) ^ r + 1)) * B + (r : ℝ) * B := by
              dsimp only [B, U, W]; ring
            linarith
  have hK_ge1 : 1 ≤ 3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1) := by
    have h4r : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
    have hrr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hK_pow : (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) * (10 : ℝ) ^ (2 ^ r) ≤ K ^ (2 ^ r) := by
    have hbase_le : 3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1) ≤
        (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) ^ (2 ^ r) :=
      le_self_pow₀ hK_ge1 (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))
    calc (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) * (10 : ℝ) ^ (2 ^ r)
        ≤ (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) ^ (2 ^ r) * (10 : ℝ) ^ (2 ^ r) := by gcongr
      _ = K ^ (2 ^ r) := by rw [← mul_pow, hK_def]; ring
  have htotal : S_norm ^ (2 ^ r) ≤ (K * T₀ * (Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r) := by
    calc S_norm ^ (2 ^ r)
        ≤ (10 * (L : ℝ)) ^ (2 ^ r) * (1 / (H : ℝ)) +
            (10 * (L : ℝ)) ^ (2 ^ r) * (1 / ((H : ℝ) ^ r * (L : ℝ)) * sumVal) := by
            linarith [hvdc]
      _ ≤ (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) * B := by linarith [hterm1', hterm2']
      _ = ((3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1)) * (10 : ℝ) ^ (2 ^ r)) *
            (T₀ * (Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r) := by
            dsimp only [B]; rw [mul_pow, ← hT₀_pow]; ring
      _ ≤ K ^ (2 ^ r) * (T₀ * (Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r) := by gcongr
      _ = (K * T₀ * (Real.log ((M : ℝ) + 2)) ^ r) ^ (2 ^ r) := by rw [← mul_pow]; ring
  have hK_pos : 0 < K := by rw [hK_def]; linarith
  have hroot := (pow_le_pow_iff_left₀ (n := 2 ^ r) hS_norm (by positivity)
    (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))).mp htotal
  refine hroot.trans_eq ?_
  dsimp only [T₀]
  ring

private lemma weyl_r_step_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (t : ℝ),
      1 ≤ M → M ≤ N → N ≤ 2 * M → 1 ≤ |t| →
      (M : ℝ) ≤ |t| ^ ((3 : ℝ) / ((r : ℝ) + 2)) →
      ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤
        C * (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
          |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) *
          (Real.log ((M : ℝ) + 2)) ^ r := by
  set c₁ : ℕ → ℝ := fun j ↦ ((j + r - 1).factorial : ℝ) / (2 * π * (2 : ℝ) ^ (j + r))
  set c₂ : ℕ → ℝ := fun j ↦ ((j + r - 1).factorial : ℝ) / (2 * π)
  set C_vdc : ℝ := (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) + 1 / c₁ 1 + 3
  have hc₁1 : 0 < c₁ 1 := by dsimp [c₁]; positivity
  have hc₁2 : 0 < c₁ 2 := by dsimp [c₁]; positivity
  have hCvdc_pos : 0 < C_vdc := by dsimp [C_vdc]; positivity
  set K : ℝ := 10 * (3 + C_vdc * ((4 : ℝ) ^ r + (r : ℝ) + 1))
  refine ⟨K, by positivity, fun M N t hM1 hMN hN2M ht hM_le ↦ ?_⟩
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have htpos : 0 < |t| := by linarith
  have hlogM_ge1 : 1 ≤ Real.log ((M : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (M : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  set L : ℕ := N - M
  have hLM : L ≤ M := by omega
  set α : ℝ := 1 / ((r : ℝ) + 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set T₀ : ℝ := (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
    |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r))
  have hT₀_pos : 0 < T₀ := by positivity
  by_cases hL_small : (L : ℝ) ≤ T₀
  · have htriv : ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ (L : ℝ) := by
      calc _ ≤ ∑ _n ∈ Finset.Ioc M N, (1 : ℝ) := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [cpow_neg_I_eq_stdExp t hn1, CircleMethod.norm_stdExp]
        _ = (L : ℝ) := by simp [Nat.card_Ioc, L]
    have hK1 : 1 ≤ K := by
      dsimp [K]
      have h4r : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
      have hrr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    have hlogpow : 1 ≤ (Real.log ((M : ℝ) + 2)) ^ r := one_le_pow₀ hlogM_ge1
    calc ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖
        ≤ (L : ℝ) := htriv
      _ ≤ T₀ := hL_small
      _ = 1 * T₀ * 1 := by ring
      _ ≤ K * T₀ * (Real.log ((M : ℝ) + 2)) ^ r := by gcongr
      _ = K * (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
            |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) *
            (Real.log ((M : ℝ) + 2)) ^ r := by dsimp only [T₀]; ring
  · push Not at hL_small
    have hL1 : 1 ≤ L := by
      by_contra h0; push Not at h0; interval_cases L; simp at hL_small; linarith
    have hM_ge : |t| ^ α ≤ (M : ℝ) := by
      have hL_leM : (L : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hLM
      have hpow_le : T₀ ^ (2 ^ r) ≤ (M : ℝ) ^ (2 ^ r) :=
        pow_le_pow_left₀ hT₀_pos.le (hL_small.le.trans hL_leM) (2 ^ r)
      have hT₀_pow : T₀ ^ (2 ^ r) = (M : ℝ) ^ (2 ^ r - 1) * |t| ^ α := by
        have hm1 : ((M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ)))) ^ (2 ^ r) =
            (M : ℝ) ^ ((1 - (2 : ℝ) ^ (-(r : ℤ))) * ((2 ^ r : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
        have ht1 : (|t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r))) ^ (2 ^ r) =
            |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r) * ((2 ^ r : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
        have he1 : (1 - (2 : ℝ) ^ (-(r : ℤ))) * (2 : ℝ) ^ r = ((2 ^ r - 1 : ℕ) : ℝ) := by
          rw [sub_mul, one_mul, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity),
            Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        have he2 : 1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r) * (2 : ℝ) ^ r = α := by
          dsimp [α]; field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
        dsimp only [T₀]
        rw [mul_pow, hm1, ht1, Nat.cast_pow, Nat.cast_ofNat, he1, he2, Real.rpow_natCast]
      have hM_split : (M : ℝ) ^ (2 ^ r) = (M : ℝ) ^ (2 ^ r - 1) * (M : ℝ) := by
        have : 2 ^ r = (2 ^ r - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
        conv_lhs => rw [this, pow_succ]
      rw [hT₀_pow, hM_split] at hpow_le
      exact le_of_mul_le_mul_left hpow_le (pow_pos hMpos _)
    have hH_real_ge1 : 1 ≤ (M : ℝ) * |t| ^ (-α) := by
      rw [Real.rpow_neg htpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos htpos α)]
      exact hM_ge
    set H₀ : ℕ := ⌊(M : ℝ) * |t| ^ (-α)⌋₊
    have hH₀1 : 1 ≤ H₀ := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hH_real_ge1)
    set H : ℕ := min L H₀
    have hH1 : 1 ≤ H := le_min hL1 hH₀1
    have hHL : H ≤ L := min_le_left L H₀
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
    have hH_le_M : (H : ℝ) ≤ (M : ℝ) * |t| ^ (-α) :=
      (Nat.cast_le.mpr (min_le_right L H₀)).trans (Nat.floor_le (by positivity))
    have hsum_eq :
        ∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I) =
          ∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (-(t / (2 * π)) * Real.log n) :=
      Finset.sum_congr rfl fun n hn ↦
        cpow_neg_I_eq_stdExp t (by have := (Finset.mem_Ioc.mp hn).1; omega)
    rw [hsum_eq]
    have hvdc := norm_sum_Ioc_stdExp_pow_two_pow_le_weylVanDerCorput r hH1 hHL
      (fun n ↦ -(t / (2 * π)) * Real.log n)
    set S : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r ↦ Finset.Ico 1 H)
    have hinner_vdc : ∀ h ∈ S,
        ‖∑ m ∈ Finset.Ioc M (N - ∑ i, h i),
          CircleMethod.stdExp (weylIterDiffFn h (fun n ↦ -(t / (2 * π)) * Real.log n) m)‖ ≤
        C_vdc * ((|t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / 2 : ℝ) *
          (M : ℝ) ^ (1 / 2 : ℝ) +
          (|t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ)))⁻¹) + (r : ℝ) := by
      intro h hh
      set L' : ℕ := N - M - ∑ i, h i
      by_cases hL'1 : 1 ≤ L'
      · have hsum_lt : ∑ i, h i < N - M := by dsimp only [L'] at hL'1; omega
        have hL'M : L' ≤ M := by dsimp only [L']; omega
        have hscale := weylIterDiffReal_log_hasSmoothDerivScale h hM1 hN2M hsum_lt t
        have hh_pos : ∀ i, 1 ≤ h i := fun i ↦
          (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hh i)).1
        have hA_pos : 0 < |t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ)) := by
          have : 0 < ∏ i, (h i : ℝ) := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hh_pos i)
          positivity
        have hfl1 : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
        have hfl2 : ⌊(M : ℝ) + (L' : ℝ)⌋₊ = N - ∑ i, h i := by
          rw [← Nat.cast_add, Nat.floor_natCast]; dsimp only [L']; omega
        have hsum_cast :
            ∑ m ∈ Finset.Ioc M (N - ∑ i, h i),
              CircleMethod.stdExp (weylIterDiffFn h (fun n ↦ -(t / (2 * π)) * Real.log n) m) =
            ∑ m ∈ Finset.Ioc ⌊(M : ℝ)⌋₊ ⌊(M : ℝ) + (L' : ℝ)⌋₊,
              CircleMethod.stdExp (weylIterDiffReal (List.ofFn h)
                (fun y ↦ -(t / (2 * π)) * Real.log y) (m : ℝ)) := by
          rw [hfl1, hfl2]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [weylIterDiffFn_def]
          exact congrArg CircleMethod.stdExp
            (weylIterDiffReal_natCast (List.ofFn h) (fun y ↦ -(t / (2 * π)) * Real.log y) m)
        rw [hsum_cast]
        have hvdc1 := CircleMethod.norm_sum_stdExp_le_half_half_of_hasSmoothDerivScale
          (by exact_mod_cast hM1) (by exact_mod_cast hL'1) (by exact_mod_cast hL'M)
          hA_pos hscale
        change ‖_‖ ≤ C_vdc * _ at hvdc1
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith
      · push Not at hL'1
        have hL'0 : L' = 0 := by omega
        have hIoc_empty : Finset.Ioc M (N - ∑ i, h i) = ∅ := by
          ext m
          simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
          dsimp only [L'] at hL'0; omega
        rw [hIoc_empty, Finset.sum_empty, norm_zero]
        have hA_nonneg : 0 ≤ |t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ)) := by
          have : 0 ≤ ∏ i, (h i : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
          positivity
        positivity
    -- Bound the sum over `h ∈ S` of the two terms in `hinner_vdc`:
    have hprod_rpow : ∀ (f : Fin r → ℝ), (∀ i, 0 ≤ f i) →
        (∏ i, f i) ^ (1 / 2 : ℝ) = ∏ i, (f i) ^ (1 / 2 : ℝ) := by
      intro f hf
      induction Finset.univ (α := Fin r) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a) (Finset.prod_nonneg fun i _ ↦ hf i), ih]
    have hsum_prod_rpow :
        ∑ h ∈ S, (∏ i, (h i : ℝ)) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) := by
      have hcongr : ∑ h ∈ S, (∏ i, (h i : ℝ)) ^ (1 / 2 : ℝ) =
          ∑ h ∈ S, ∏ i, (h i : ℝ) ^ (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun h _ ↦ hprod_rpow _ fun _ ↦ Nat.cast_nonneg _
      rw [hcongr]
      dsimp only [S]
      rw [← Finset.sum_pow' (Finset.Ico 1 H) (fun x : ℕ ↦ (x : ℝ) ^ (1 / 2 : ℝ)) r]
      have h1d : ∑ x ∈ Finset.Ico 1 H, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ (3 / 2 : ℝ) := by
        calc ∑ x ∈ Finset.Ico 1 H, (x : ℝ) ^ (1 / 2 : ℝ)
            ≤ ∑ _x ∈ Finset.Ico 1 H, (H : ℝ) ^ (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun x hx ↦ Real.rpow_le_rpow (Nat.cast_nonneg _)
                (Nat.cast_le.mpr (Finset.mem_Ico.mp hx).2.le) (by norm_num)
          _ = ((H - 1 : ℕ) : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by simp [Nat.card_Ico]
          _ ≤ (H : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by gcongr; exact_mod_cast Nat.sub_le H 1
          _ = (H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (H : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hHpos]; congr 1; norm_num
      calc (∑ x ∈ Finset.Ico 1 H, (x : ℝ) ^ (1 / 2 : ℝ)) ^ r
          ≤ ((H : ℝ) ^ (3 / 2 : ℝ)) ^ r := pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) h1d r
        _ = (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; congr 1; ring
    have hsum_prod_inv :
        ∑ h ∈ S, (∏ i, (h i : ℝ))⁻¹ ≤ (2 * Real.log ((M : ℝ) + 2)) ^ r := by
      have hcongr : ∑ h ∈ S, (∏ i, (h i : ℝ))⁻¹ = ∑ h ∈ S, ∏ i, (h i : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_inv_distrib _).symm
      rw [hcongr]
      dsimp only [S]
      rw [← Finset.sum_pow' (Finset.Ico 1 H) (fun x : ℕ ↦ (x : ℝ)⁻¹) r]
      have h1d : ∑ x ∈ Finset.Ico 1 H, (x : ℝ)⁻¹ ≤ 2 * Real.log ((M : ℝ) + 2) := by
        have hsub : Finset.Ico 1 H ⊆ Finset.Icc 1 M := fun x hx ↦ by
          simp only [Finset.mem_Ico] at hx
          simp only [Finset.mem_Icc]
          exact ⟨hx.1, hx.2.le.trans (hHL.trans hLM)⟩
        have hharm := harmonic_le_one_add_log M
        rw [harmonic_eq_sum_Icc] at hharm
        push_cast at hharm
        have h1 : ∑ x ∈ Finset.Ico 1 H, (x : ℝ)⁻¹ ≤ ∑ x ∈ Finset.Icc 1 M, (x : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        have hharm' : ∑ x ∈ Finset.Ico 1 H, (x : ℝ)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
          simpa only [one_div] using h1.trans hharm
        have hlog_le : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 2) :=
          Real.log_le_log hMpos (by linarith)
        linarith
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h1d r
    have hScard : (S.card : ℝ) ≤ (H : ℝ) ^ r := by
      have hcard : S.card = (Finset.Ico 1 H).card ^ r := by simp [S, Fintype.card_piFinset]
      rw [hcard, Nat.card_Ico, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : H - 1 ≤ H)) r
    have hsum_all :
        ∑ h ∈ S, ‖∑ m ∈ Finset.Ioc M (N - ∑ i, h i),
          CircleMethod.stdExp (weylIterDiffFn h (fun n ↦ -(t / (2 * π)) * Real.log n) m)‖ ≤
        C_vdc *
          (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) * (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) +
            (2 : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * (Real.log ((M : ℝ) + 2)) ^ r) +
        (H : ℝ) ^ r * (r : ℝ) := by
      calc ∑ h ∈ S, _
          ≤ ∑ h ∈ S, (C_vdc * ((|t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / 2 : ℝ) *
              (M : ℝ) ^ (1 / 2 : ℝ) +
              (|t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ)))⁻¹) + (r : ℝ)) :=
            Finset.sum_le_sum hinner_vdc
        _ = C_vdc * ((|t| * (M : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) *
              ∑ h ∈ S, (∏ i, (h i : ℝ)) ^ (1 / 2 : ℝ) +
            (|t| * (M : ℝ) ^ (-(r + 1 : ℤ)))⁻¹ * ∑ h ∈ S, (∏ i, (h i : ℝ))⁻¹) +
            (S.card : ℝ) * (r : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul]
            congr 2
            · congr 1
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
                have hprod_nn : 0 ≤ ∏ i, (h i : ℝ) := Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
                rw [show |t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ)) =
                    (|t| * (M : ℝ) ^ (-(r + 1 : ℤ))) * (∏ i, (h i : ℝ)) by ring,
                  Real.mul_rpow (by positivity) hprod_nn]
                ring
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ ↦ ?_
                rw [show |t| * (∏ i, (h i : ℝ)) * (M : ℝ) ^ (-(r + 1 : ℤ)) =
                    (|t| * (M : ℝ) ^ (-(r + 1 : ℤ))) * (∏ i, (h i : ℝ)) by ring,
                  mul_inv]
        _ ≤ C_vdc *
              (|t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) *
                (H : ℝ) ^ ((3 : ℝ) * (r : ℝ) / 2) +
              (2 : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * (Real.log ((M : ℝ) + 2)) ^ r) +
            (H : ℝ) ^ r * (r : ℝ) := by
            have hfac1 :
                (|t| * (M : ℝ) ^ (-(r + 1 : ℤ))) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) =
                  |t| ^ (1 / 2 : ℝ) * (M : ℝ) ^ (-((r : ℝ) / 2)) := by
              rw [Real.mul_rpow htpos.le (by positivity), ← Real.rpow_intCast (M : ℝ),
                ← Real.rpow_mul hMpos.le, mul_assoc, ← Real.rpow_add hMpos]
              congr 2; push_cast; ring
            have hfac2 : (|t| * (M : ℝ) ^ (-(r + 1 : ℤ)))⁻¹ = |t|⁻¹ * (M : ℝ) ^ (r + 1) := by
              rw [mul_inv, zpow_neg, inv_inv]; norm_cast
            have h2log : (2 * Real.log ((M : ℝ) + 2)) ^ r =
                (2 : ℝ) ^ r * (Real.log ((M : ℝ) + 2)) ^ r := mul_pow _ _ _
            rw [hfac1, hfac2]
            refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCvdc_pos.le) ?_
            · exact mul_le_mul_of_nonneg_left hsum_prod_rpow (by positivity)
            · calc (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * ∑ h ∈ S, (∏ i, (h i : ℝ))⁻¹
                  ≤ (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * ((2 * Real.log ((M : ℝ) + 2)) ^ r) := by gcongr
                _ = (2 : ℝ) ^ r * (|t|⁻¹ * (M : ℝ) ^ (r + 1)) * (Real.log ((M : ℝ) + 2)) ^ r := by
                    rw [h2log]; ring
            · gcongr
    have hH_cases : H = L ∨ (M : ℝ) * |t| ^ (-(1 / ((r : ℝ) + 2))) / 2 ≤ (H : ℝ) := by
      by_cases hH_eq_L : H = L
      · exact Or.inl hH_eq_L
      · right
        have hH_eq_H₀ : H = H₀ := by dsimp only [H] at hH_eq_L ⊢; omega
        rw [hH_eq_H₀]
        have hlt : (M : ℝ) * |t| ^ (-α) < (H₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1H₀ : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀1
        dsimp only [α] at hlt
        linarith
    have hCvdc1 : 1 ≤ C_vdc := by
      have h1 : 0 < (18 * c₂ 2 + 112 * c₂ 1) / Real.sqrt (c₁ 2) := by
        have : 0 < c₂ 1 := by dsimp [c₂]; positivity
        have : 0 < c₂ 2 := by dsimp [c₂]; positivity
        positivity
      have h2 : 0 < 1 / c₁ 1 := by positivity
      dsimp only [C_vdc]; linarith
    exact weyl_r_step_algebra r L H M t C_vdc K
      ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (-(t / (2 * π)) * Real.log n)‖
      (∑ h ∈ S, ‖∑ m ∈ Finset.Ioc M (N - ∑ i, h i),
        CircleMethod.stdExp (weylIterDiffFn h (fun n ↦ -(t / (2 * π)) * Real.log n) m)‖)
      hM1 ht hM_le hlogM_ge1 hLM hL_small hH1 hHL hH_le_M hH_cases hCvdc1 rfl
      (norm_nonneg _) hvdc (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_all

/-- **Weyl's dyadic exponential sum bound** (Titchmarsh §5.13): for every $\ell \ge 1$, there exists
$C_\ell > 0$ such that for all integers $1 \le M \le N \le 2 M$ and all $t \in \mathbb{R}$ with
$|t| \ge 1$ and $M \le |t|^{1 + 1 / (\ell + 2)}$,
$$\left\|\sum_{n \in (M, N]} n^{-i t}\right\| \le
C_\ell M^{1 - 2^{-\ell}} |t|^{1 / ((\ell + 2) 2^\ell)} (\log(M + 2))^\ell.$$ -/
theorem exists_norm_sum_Ioc_cpow_neg_I_weyl_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (t : ℝ),
      1 ≤ M → M ≤ N → N ≤ 2 * M → 1 ≤ |t| →
      (M : ℝ) ≤ |t| ^ (1 + 1 / ((ℓ : ℝ) + 2)) →
      ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤
        C * (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) *
          |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
          (Real.log ((M : ℝ) + 2)) ^ ℓ := by
  choose C_step hC_step_pos hw_step using weyl_r_step_bound
  set C_max : ℝ := ∑ r ∈ Finset.range (ℓ + 1), C_step r
  have hC_max_pos : 0 < C_max :=
    Finset.sum_pos (fun r _ ↦ hC_step_pos r) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨C_max, hC_max_pos, fun M N t hM1 hMN hN2M ht hM_top ↦ ?_⟩
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have htpos : 0 < |t| := by linarith
  have hlogM_ge1 : 1 ≤ Real.log ((M : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (M : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hM_le0 : (M : ℝ) ≤ |t| ^ ((3 : ℝ) / (((0 : ℕ) : ℝ) + 2)) := by
    refine hM_top.trans (Real.rpow_le_rpow_of_exponent_le ht ?_)
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) + 2 := by positivity
    rw [Nat.cast_zero, zero_add]
    have : 1 / ((ℓ : ℝ) + 2) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
    linarith
  by_cases hM_le_ℓ : (M : ℝ) ≤ |t| ^ ((3 : ℝ) / ((ℓ : ℝ) + 2))
  · have hb := hw_step ℓ M N t hM1 hMN hN2M ht hM_le_ℓ
    have hC_le : C_step ℓ ≤ C_max :=
      Finset.single_le_sum (fun r _ ↦ (hC_step_pos r).le) (Finset.mem_range.mpr (by omega))
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (by positivity)) (by positivity))
      (by positivity))
  · -- Find `r < ℓ` such that `|t|^(3/(r+3)) < M ≤ |t|^(3/(r+2))`:
    have hex_r : ∀ k : ℕ, k ≤ ℓ → ¬ ((M : ℝ) ≤ |t| ^ ((3 : ℝ) / ((k : ℝ) + 2))) →
        ∃ r : ℕ, r < k ∧ (M : ℝ) ≤ |t| ^ ((3 : ℝ) / ((r : ℝ) + 2)) ∧
          |t| ^ ((3 : ℝ) / (((r + 1 : ℕ) : ℝ) + 2)) < (M : ℝ) := by
      intro k
      induction k with
      | zero => intro _ h0; exact False.elim (h0 hM_le0)
      | succ k ih =>
        intro hk hnot
        by_cases hk_le : (M : ℝ) ≤ |t| ^ ((3 : ℝ) / ((k : ℝ) + 2))
        · push Not at hnot
          exact ⟨k, Nat.lt_succ_self k, hk_le, hnot⟩
        · obtain ⟨r, hrk, h1, h2⟩ := ih (by omega) hk_le
          exact ⟨r, Nat.lt_succ_of_lt hrk, h1, h2⟩
    obtain ⟨r, hr_lt, hM_le_r, hM_gt_r1⟩ := hex_r ℓ le_rfl hM_le_ℓ
    have hb := hw_step r M N t hM1 hMN hN2M ht hM_le_r
    have hC_le : C_step r ≤ C_max :=
      Finset.single_le_sum (fun j _ ↦ (hC_step_pos j).le) (Finset.mem_range.mpr (by omega))
    have hlog_le : (Real.log ((M : ℝ) + 2)) ^ r ≤ (Real.log ((M : ℝ) + 2)) ^ ℓ :=
      pow_le_pow_right₀ hlogM_ge1 hr_lt.le
    have h2_gap : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast]
      have h2r1 : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
      have h2r1_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ ℓ :=
        pow_le_pow_right₀ (by norm_num) hr_lt
      have hinv_le : ((2 : ℝ) ^ ℓ)⁻¹ ≤ ((2 : ℝ) ^ (r + 1))⁻¹ :=
        inv_anti₀ (by positivity) h2r1_le
      have hhalf : ((2 : ℝ) ^ r)⁻¹ = 2 * ((2 : ℝ) ^ (r + 1))⁻¹ := by
        rw [h2r1]; field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)]
      linarith
    have hMt :
        (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
          |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r)) ≤
        (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) *
          |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) := by
      have hM_split :
          (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) =
            (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
              (M : ℝ) ^ ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) := by
        rw [← Real.rpow_add hMpos]; congr 1; ring
      rw [hM_split, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hMpos.le _)
      have hM_pow1 :
          (M : ℝ) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) ≤
            (M : ℝ) ^ ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) :=
        Real.rpow_le_rpow_of_exponent_le hM1r h2_gap
      have hM_pow2 := Real.rpow_le_rpow (by positivity) hM_gt_r1.le
        (show (0 : ℝ) ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) by positivity)
      rw [← Real.rpow_mul htpos.le] at hM_pow2
      have hexp_cmp :
          1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r) ≤
            (3 : ℝ) / (((r + 1 : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
        have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hr3 : (0 : ℝ) < (r : ℝ) + 3 := by positivity
        have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        rw [Nat.cast_add, Nat.cast_one, zpow_neg, zpow_natCast, pow_succ]
        have hdiff :
            (3 : ℝ) / ((r : ℝ) + 1 + 2) * ((2 : ℝ) ^ r * 2)⁻¹ -
              1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r) =
            (r : ℝ) / (((r : ℝ) + 3) * ((r : ℝ) + 2) * ((2 : ℝ) ^ r * 2)) := by
          have : (r : ℝ) + 1 + 2 = (r : ℝ) + 3 := by ring
          rw [this]
          field_simp [hr2.ne', hr3.ne', h2r.ne']; ring
        rw [← sub_nonneg, hdiff]
        positivity
      calc |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r))
          ≤ |t| ^ ((3 : ℝ) / (((r + 1 : ℕ) : ℝ) + 2) * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) :=
            Real.rpow_le_rpow_of_exponent_le ht hexp_cmp
        _ ≤ (M : ℝ) ^ ((2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ))) := hM_pow2
        _ ≤ (M : ℝ) ^ ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) := hM_pow1
        _ ≤ (M : ℝ) ^ ((2 : ℝ) ^ (-(r : ℤ)) - (2 : ℝ) ^ (-(ℓ : ℤ))) *
              |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_rpow ht (by positivity))
    calc ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖
        ≤ (C_step r * ((M : ℝ) ^ (1 - (2 : ℝ) ^ (-(r : ℤ))) *
            |t| ^ (1 / (((r : ℝ) + 2) * (2 : ℝ) ^ r)))) *
          (Real.log ((M : ℝ) + 2)) ^ r := by
            simpa only [mul_assoc] using hb
      _ ≤ (C_max * ((M : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) *
            |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)))) *
          (Real.log ((M : ℝ) + 2)) ^ ℓ :=
            mul_le_mul (mul_le_mul hC_le hMt (by positivity) hC_max_pos.le)
              hlog_le (by positivity) (by positivity)
      _ = C_max * (M : ℝ) ^ (1 - (2 : ℝ) ^ (-(ℓ : ℤ))) *
            |t| ^ (1 / (((ℓ : ℝ) + 2) * (2 : ℝ) ^ ℓ)) *
            (Real.log ((M : ℝ) + 2)) ^ ℓ := by ring

end RiemannZeta
