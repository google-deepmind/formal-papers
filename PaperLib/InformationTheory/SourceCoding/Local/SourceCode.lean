module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.SourceCoding.Local.Expander

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Typical-Set Tail Bounds and Strongly Local Block Source Coding

I.i.d. typical-set exponential tail bounds via tilted moment-generating estimates, single-source
strongly local block source coding at any rate strictly above the base-$2$ Shannon entropy
$H_2(p)$ with constant query locality $r = O(1)$ and exponentially decaying per-symbol and block
error probabilities $2^{-c n}$ ($c > 0$) (Mazumdar, Chandar, and Wornell, 2015), and concrete
non-vacuity and sub-one-bit compression witnesses.

## Main results

- `PaperLib.InformationTheory.exists_strongly_local_source_code`: existence of strongly local
  source codes at any rate $R > H_2(p)$ with constant bit-probe locality $r \in \mathbb{N}$ and
  error exponent $c > 0$.
- `PaperLib.InformationTheory.exists_bipartite_expander_three_one`,
  `PaperLib.InformationTheory.exists_bool_sparse_vector_compressor`,
  `PaperLib.InformationTheory.exists_biased_bool_strongly_local_source_code`: concrete benchmark
  witnesses for bipartite expansion, sparse-vector compression, and sub-one-bit strongly local
  source coding on a biased binary source.

## References

- A. Mazumdar, V. Chandar, and G. W. Wornell, *Local recovery in data compression for general
  sources*, IEEE International Symposium on Information Theory (ISIT 2015), 2984–2988,
  DOI `10.1109/ISIT.2015.7283004`.
- H. Buhrman, P. B. Miltersen, J. Radhakrishnan, and S. Venkatesh, *Are Bitvectors Optimal?*,
  SIAM Journal on Computing 31 (2002), 1723–1744, DOI `10.1137/s0097539702405292`.
- C. E. Shannon, *A Mathematical Theory of Communication*, The Bell System Technical Journal 27
  (1948), 379–423, DOI `10.1002/j.1538-7305.1948.tb01338.x`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience
  (2006), DOI `10.1002/047174882x`, ISBN `978-0-471-24195-9`.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press (2011), ISBN `978-0-521-19681-9`.
* Shashank Vatedka, Venkat Chandar, Aslan Tchamkerten, *Local Decoding in Distributed
  Compression*, arXiv:2204.07518 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Typical-set exponential tail bound and strongly local source coding -/

section StronglyLocalSourceCoding

private def atypicalSet {α : Type*} [Fintype α] (p : PMF α) (b : ℕ) (δ : ℝ) :
    Finset (Fin b → α) := by
  classical
  exact Finset.univ.filter (fun y : Fin b → α ↦
    (PMF.pi (fun _ : Fin b ↦ p) y).toReal <
      (2 : ℝ) ^ (-(b : ℝ) * (pmfEntropyBase 2 p + δ)))

private lemma card_typical_compl_le_rpow {α : Type*} [Fintype α] (p : PMF α) (b : ℕ) (δ : ℝ) :
    ((Finset.univ.filter (fun y : Fin b → α ↦
      (2 : ℝ) ^ (-(b : ℝ) * (pmfEntropyBase 2 p + δ)) ≤
        (PMF.pi (fun _ : Fin b ↦ p) y).toReal)).card : ℝ) ≤
      (2 : ℝ) ^ ((b : ℝ) * (pmfEntropyBase 2 p + δ)) := by
  classical
  let T := Finset.univ.filter (fun y : Fin b → α ↦
    (2 : ℝ) ^ (-(b : ℝ) * (pmfEntropyBase 2 p + δ)) ≤
      (PMF.pi (fun _ : Fin b ↦ p) y).toReal)
  let thresh : ℝ := (2 : ℝ) ^ (-(b : ℝ) * (pmfEntropyBase 2 p + δ))
  have hthresh_pos : 0 < thresh := Real.rpow_pos_of_pos (by norm_num) _
  have hsum_le1 : ∑ y ∈ T, (PMF.pi (fun _ : Fin b ↦ p) y).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
      (PMF.pi (fun _ : Fin b ↦ p)).sum_toReal_eq_one
  have hcard_mul : (T.card : ℝ) * thresh ≤ 1 :=
    (by simp [nsmul_eq_mul] : (T.card : ℝ) * thresh = ∑ _y ∈ T, thresh).trans_le
      ((Finset.sum_le_sum fun y hy ↦ (Finset.mem_filter.mp hy).2).trans hsum_le1)
  have hinv : thresh⁻¹ = (2 : ℝ) ^ ((b : ℝ) * (pmfEntropyBase 2 p + δ)) := by
    dsimp only [thresh]; rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
  calc
    (T.card : ℝ) = ((T.card : ℝ) * thresh) * thresh⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hthresh_pos.ne', mul_one]
    _ ≤ 1 * thresh⁻¹ := mul_le_mul_of_nonneg_right hcard_mul (inv_nonneg.mpr hthresh_pos.le)
    _ = (2 : ℝ) ^ ((b : ℝ) * (pmfEntropyBase 2 p + δ)) := by rw [one_mul, hinv]

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_typical_error_exponent {α : Type*} [Fintype α] (p : PMF α)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 0 < E ∧ E ≤ 1 ∧ ∀ b : ℕ,
      (∑ y ∈ atypicalSet p b δ, (PMF.pi (fun _ : Fin b ↦ p) y).toReal) ≤
        (2 : ℝ) ^ (-E * (b : ℝ)) := by
  classical
  let S : Finset α := Finset.univ.filter (fun x : α ↦ p x ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := p.support_nonempty
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, (p.mem_support_iff x₀).mp hx₀⟩⟩
  have hpx_pos : ∀ x ∈ S, 0 < (p x).toReal := fun x hx ↦
    ENNReal.toReal_pos (Finset.mem_filter.mp hx).2 (p.apply_ne_top x)
  have hpx_le1 : ∀ x ∈ S, (p x).toReal ≤ 1 := fun x _ ↦
    ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
  let L : α → ℝ := fun x ↦ -Real.log (p x).toReal
  have hL_nn : ∀ x ∈ S, 0 ≤ L x := fun x hx ↦
    neg_nonneg.mpr (Real.log_nonpos (hpx_pos x hx).le (hpx_le1 x hx))
  have hsum_p : ∑ x ∈ S, (p x).toReal = 1 := by
    rw [← p.sum_toReal_eq_one]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hpx0 : p x = 0 := by simpa [S] using hx
      simp [hpx0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_L : ∑ x ∈ S, (p x).toReal * L x = Real.log 2 * pmfEntropyBase 2 p := by
    rw [pmfEntropyBase_def, show Real.log (2 : ℕ) = Real.log 2 by norm_num,
      mul_div_cancel₀ _ hlog2_pos.ne']
    have hcongr : ∀ x ∈ S, (p x).toReal * L x = Real.negMulLog (p x).toReal := fun x _ ↦ by
      rw [Real.negMulLog_def]; dsimp only [L]; ring
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hpx0 : p x = 0 := by simpa [S] using hx
      simp [hpx0]
  let Lmax : ℝ := S.sup' hS_ne L + 1
  have hLmax_ge1 : 1 ≤ Lmax := by
    obtain ⟨x₀, hx₀⟩ := id hS_ne
    have : 0 ≤ S.sup' hS_ne L := (hL_nn x₀ hx₀).trans (Finset.le_sup' L hx₀)
    linarith
  let C : ℝ := ∑ x ∈ S, (p x).toReal * L x ^ 2
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun x hx ↦ mul_nonneg (hpx_pos x hx).le (sq_nonneg _)
  let lam : ℝ := min (1 / (2 * Lmax)) (δ * Real.log 2 / (2 * (C + 1)))
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlamL_le1 : ∀ x ∈ S, |lam * L x| ≤ 1 := fun x hx ↦ by
    rw [abs_of_nonneg (mul_nonneg hlam_pos.le (hL_nn x hx))]
    calc
      lam * L x ≤ (1 / (2 * Lmax)) * Lmax :=
        mul_le_mul (min_le_left _ _) ((Finset.le_sup' L hx).trans (by linarith))
          (hL_nn x hx) (by positivity)
      _ = 1 / 2 := by field_simp [show Lmax ≠ 0 by linarith]
      _ ≤ 1 := by norm_num
  have hmgf_le : ∑ x ∈ S, (p x).toReal ^ (1 - lam) ≤
      Real.exp (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C) := by
    have hterm : ∀ x ∈ S, (p x).toReal ^ (1 - lam) ≤
        (p x).toReal + lam * ((p x).toReal * L x) + lam ^ 2 * ((p x).toReal * L x ^ 2) := by
      intro x hx
      have hpos := hpx_pos x hx
      have hrpow : (p x).toReal ^ (1 - lam) = (p x).toReal * Real.exp (lam * L x) := by
        rw [Real.rpow_def_of_pos hpos,
          show Real.log (p x).toReal * (1 - lam) = Real.log (p x).toReal + lam * L x by
            dsimp only [L]; ring, Real.exp_add, Real.exp_log hpos]
      have hexp_b := (abs_sub_le_iff.mp (Real.abs_exp_sub_one_sub_id_le (hlamL_le1 x hx))).1
      rw [hrpow]
      calc
        (p x).toReal * Real.exp (lam * L x)
          ≤ (p x).toReal * (1 + lam * L x + (lam * L x) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos.le
        _ = (p x).toReal + lam * ((p x).toReal * L x) + lam ^ 2 * ((p x).toReal * L x ^ 2) := by
            ring
    calc
      ∑ x ∈ S, (p x).toReal ^ (1 - lam)
        ≤ ∑ x ∈ S, ((p x).toReal + lam * ((p x).toReal * L x) +
            lam ^ 2 * ((p x).toReal * L x ^ 2)) := Finset.sum_le_sum hterm
      _ = (∑ x ∈ S, (p x).toReal) + lam * (∑ x ∈ S, (p x).toReal * L x) +
            lam ^ 2 * (∑ x ∈ S, (p x).toReal * L x ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 1 + (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C) := by
          rw [hsum_p, hsum_L]; dsimp only [C]; ring
      _ ≤ Real.exp (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C) := by
          linarith [Real.add_one_le_exp (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C)]
  let E₀ : ℝ := lam * δ / 2
  have hE₀_pos : 0 < E₀ := by positivity
  let E : ℝ := min E₀ 1
  have hE_pos : 0 < E := lt_min hE₀_pos zero_lt_one
  have hE_le1 : E ≤ 1 := min_le_right _ _
  have hbase_le : (2 : ℝ) ^ (-lam * (pmfEntropyBase 2 p + δ)) *
      (∑ x ∈ S, (p x).toReal ^ (1 - lam)) ≤ (2 : ℝ) ^ (-E) := by
    have hlamC : lam * C ≤ δ * Real.log 2 / 2 := by
      calc
        lam * C ≤ lam * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hlam_pos.le
        _ ≤ (δ * Real.log 2 / (2 * (C + 1))) * (C + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = δ * Real.log 2 / 2 := by field_simp [show C + 1 ≠ 0 by linarith]
    have h2pow : (2 : ℝ) ^ (-lam * (pmfEntropyBase 2 p + δ)) =
        Real.exp (Real.log 2 * (-lam * (pmfEntropyBase 2 p + δ))) :=
      Real.rpow_def_of_pos (by norm_num) _
    have hexp_arg : Real.log 2 * (-lam * (pmfEntropyBase 2 p + δ)) +
        (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C) ≤ Real.log 2 * (-E) := by
      have h1 : Real.log 2 * (-lam * (pmfEntropyBase 2 p + δ)) +
          (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C) =
          -lam * (δ * Real.log 2 - lam * C) := by ring
      have h2 : -lam * (δ * Real.log 2 - lam * C) ≤ -lam * (δ * Real.log 2 / 2) := by nlinarith
      have h3 : -lam * (δ * Real.log 2 / 2) = Real.log 2 * (-E₀) := by dsimp only [E₀]; ring
      have h4 : Real.log 2 * (-E₀) ≤ Real.log 2 * (-E) :=
        mul_le_mul_of_nonneg_left (neg_le_neg (min_le_left _ _)) hlog2_pos.le
      linarith
    calc
      (2 : ℝ) ^ (-lam * (pmfEntropyBase 2 p + δ)) * (∑ x ∈ S, (p x).toReal ^ (1 - lam))
        ≤ Real.exp (Real.log 2 * (-lam * (pmfEntropyBase 2 p + δ))) *
            Real.exp (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C) := by
          rw [h2pow]; exact mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
      _ = Real.exp (Real.log 2 * (-lam * (pmfEntropyBase 2 p + δ)) +
            (lam * (Real.log 2 * pmfEntropyBase 2 p) + lam ^ 2 * C)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log 2 * (-E)) := Real.exp_le_exp.mpr hexp_arg
      _ = (2 : ℝ) ^ (-E) := (Real.rpow_def_of_pos (by norm_num) (-E)).symm
  refine ⟨E, hE_pos, hE_le1, fun b ↦ ?_⟩
  let Q := PMF.pi (fun _ : Fin b ↦ p)
  have hterm_le : ∀ y ∈ atypicalSet p b δ,
      (Q y).toReal ≤ (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) *
        if ∀ u : Fin b, y u ∈ S then ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) else 0 := by
    intro y hy
    rcases eq_or_ne (Q y) 0 with hQy0 | hQy_ne
    · simp only [hQy0, ENNReal.toReal_zero]
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      · rw [mul_zero]
    · have hyS : ∀ u : Fin b, y u ∈ S := fun u ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hpu0 ↦ hQy_ne ?_⟩
        rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ u) hpu0
      have hite : (if ∀ u : Fin b, y u ∈ S then ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam)
          else 0) = ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) := by
        split_ifs; rfl
      rw [hite]
      have hqy_pos : 0 < (Q y).toReal := ENNReal.toReal_pos hQy_ne (Q.apply_ne_top y)
      have hqy_lt : (Q y).toReal < (2 : ℝ) ^ (-(b : ℝ) * (pmfEntropyBase 2 p + δ)) :=
        (Finset.mem_filter.mp hy).2
      have hqy_lam :
          (Q y).toReal ^ lam ≤ (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) := by
        calc
          (Q y).toReal ^ lam
            ≤ ((2 : ℝ) ^ (-(b : ℝ) * (pmfEntropyBase 2 p + δ))) ^ lam :=
              Real.rpow_le_rpow hqy_pos.le hqy_lt.le hlam_pos.le
          _ = (2 : ℝ) ^ ((-(b : ℝ) * (pmfEntropyBase 2 p + δ)) * lam) :=
              (Real.rpow_mul (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) := by ring_nf
      have hqy_1lam : (Q y).toReal ^ (1 - lam) = ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) := by
        have hprod : (Q y).toReal = ∏ u : Fin b, (p (y u)).toReal := by
          rw [PMF.pi_apply, ENNReal.toReal_prod]
        rw [hprod]
        exact finset_prod_rpow Finset.univ (fun u ↦ (p (y u)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (1 - lam)
      calc
        (Q y).toReal = (Q y).toReal ^ ((1 - lam) + lam) := by
          rw [sub_add_cancel, Real.rpow_one]
        _ = (Q y).toReal ^ (1 - lam) * (Q y).toReal ^ lam := Real.rpow_add hqy_pos _ _
        _ ≤ (∏ u : Fin b, (p (y u)).toReal ^ (1 - lam)) *
              (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) := by
            rw [hqy_1lam]
            exact mul_le_mul_of_nonneg_left hqy_lam
              (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ = (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) *
              ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) := mul_comm _ _
  have hsum_all :
      (∑ y : Fin b → α,
        if ∀ u : Fin b, y u ∈ S then ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) else 0) =
        (∑ x ∈ S, (p x).toReal ^ (1 - lam)) ^ b := by
    have hpi : (∑ y ∈ Fintype.piFinset (fun _ : Fin b ↦ S),
        ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam)) =
        (∑ x ∈ S, (p x).toReal ^ (1 - lam)) ^ b := by
      rw [Finset.sum_pow']
    rw [← hpi, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext y
    simp [Fintype.mem_piFinset]
  have hpow2 : (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) =
      ((2 : ℝ) ^ (-lam * (pmfEntropyBase 2 p + δ))) ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hpowE : ((2 : ℝ) ^ (-E)) ^ b = (2 : ℝ) ^ (-E * (b : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc
    ∑ y ∈ atypicalSet p b δ, (Q y).toReal
      ≤ ∑ y ∈ atypicalSet p b δ,
          ((2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) *
            if ∀ u : Fin b, y u ∈ S then ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) else 0) :=
          Finset.sum_le_sum hterm_le
    _ ≤ ∑ y : Fin b → α,
          ((2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) *
            if ∀ u : Fin b, y u ∈ S then ∏ u : Fin b, (p (y u)).toReal ^ (1 - lam) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
            refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
            split_ifs
            · exact Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
            · exact le_rfl
    _ = (2 : ℝ) ^ (-lam * (b : ℝ) * (pmfEntropyBase 2 p + δ)) *
          (∑ x ∈ S, (p x).toReal ^ (1 - lam)) ^ b := by
          rw [← Finset.mul_sum, hsum_all]
    _ = ((2 : ℝ) ^ (-lam * (pmfEntropyBase 2 p + δ)) *
          (∑ x ∈ S, (p x).toReal ^ (1 - lam))) ^ b := by
          rw [hpow2, mul_pow]
    _ ≤ ((2 : ℝ) ^ (-E)) ^ b :=
          pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)) hbase_le b
    _ = (2 : ℝ) ^ (-E * (b : ℝ)) := hpowE

private lemma prod_bernoulli_tail_bound {Y : Type*} [Fintype Y] (Q : PMF Y) (T : Finset Y)
    [DecidablePred (· ∈ T)] {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγT : (∑ y : Y, if y ∉ T then (Q y).toReal else 0) ≤ γ)
    (m k : ℕ) (hk : 3 * γ * (m : ℝ) ≤ (k : ℝ)) :
    (∑ B : Fin m → Y,
      if k < (Finset.univ.filter (fun j : Fin m ↦ B j ∉ T)).card then
        (PMF.pi (fun _ : Fin m ↦ Q) B).toReal
      else 0) ≤ (2 : ℝ) ^ (-γ * (m : ℝ)) := by
  let Z : Y → ℕ := fun y ↦ if y ∈ T then 0 else 1
  have hEZ : ∑ y : Y, (Q y).toReal * (2 : ℝ) ^ Z y ≤ (2 : ℝ) ^ (2 * γ) := by
    have hpow2 : ∀ y : Y, (2 : ℝ) ^ Z y = 1 + (if y ∉ T then (1 : ℝ) else 0) := fun y ↦ by
      dsimp only [Z]
      by_cases hy : y ∈ T
      · simp [hy]
      · simp [hy]; norm_num
    have hsum_eq : ∑ y : Y, (Q y).toReal * (2 : ℝ) ^ Z y =
        1 + ∑ y : Y, if y ∉ T then (Q y).toReal else 0 := by
      have hterm : ∀ y : Y, (Q y).toReal * (2 : ℝ) ^ Z y =
          (Q y).toReal + (if y ∉ T then (Q y).toReal else 0) := fun y ↦ by
        rw [hpow2 y]; by_cases hy : y ∉ T <;> simp [hy]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Q.sum_toReal_eq_one]
    have hlog2_gt : 1 / 2 < Real.log 2 := by
      have hlog4 : 1 < Real.log 4 := by
        simpa [Real.log_exp] using
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      linarith
    have hexp_le : Real.exp γ ≤ (2 : ℝ) ^ (2 * γ) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      ∑ y : Y, (Q y).toReal * (2 : ℝ) ^ Z y ≤ 1 + γ := by linarith
      _ ≤ Real.exp γ := by linarith [Real.add_one_le_exp γ]
      _ ≤ (2 : ℝ) ^ (2 * γ) := hexp_le
  have hEprod :
      ∑ B : Fin m → Y,
        (PMF.pi (fun _ : Fin m ↦ Q) B).toReal *
          (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m ↦ B j ∉ T)).card ≤
        (2 : ℝ) ^ (2 * γ * (m : ℝ)) := by
    have hcard_sum : ∀ B : Fin m → Y,
        (Finset.univ.filter (fun j : Fin m ↦ B j ∉ T)).card = ∑ j : Fin m, Z (B j) := fun B ↦ by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [Z]; by_cases hj : B j ∈ T <;> simp [hj]
    have hprod_eq :
        (∑ B : Fin m → Y,
          (PMF.pi (fun _ : Fin m ↦ Q) B).toReal *
            (2 : ℝ) ^ (Finset.univ.filter (fun j : Fin m ↦ B j ∉ T)).card) =
        ∏ _j : Fin m, (∑ y : Y, (Q y).toReal * (2 : ℝ) ^ Z y) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [PMF.pi_apply, ENNReal.toReal_prod, hcard_sum B, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
    rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      (∑ y : Y, (Q y).toReal * (2 : ℝ) ^ Z y) ^ m ≤ ((2 : ℝ) ^ (2 * γ)) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hEZ m
      _ = (2 : ℝ) ^ (2 * γ * (m : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hmarkov :
      (∑ B : Fin m → Y,
        if k < (Finset.univ.filter (fun j : Fin m ↦ B j ∉ T)).card then
          (PMF.pi (fun _ : Fin m ↦ Q) B).toReal
        else 0) * (2 : ℝ) ^ (3 * γ * (m : ℝ)) ≤
        (2 : ℝ) ^ (2 * γ * (m : ℝ)) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun B _ ↦ ?_).trans hEprod
    split_ifs with hgt
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hk.trans (by exact_mod_cast hgt.le))
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by norm_num) _)
  have hpow3_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * γ * (m : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc
    (∑ B : Fin m → Y,
      if k < (Finset.univ.filter (fun j : Fin m ↦ B j ∉ T)).card then
        (PMF.pi (fun _ : Fin m ↦ Q) B).toReal
      else 0)
      ≤ (2 : ℝ) ^ (2 * γ * (m : ℝ)) / (2 : ℝ) ^ (3 * γ * (m : ℝ)) :=
        (le_div_iff₀ hpow3_pos).mpr hmarkov
    _ = (2 : ℝ) ^ (-γ * (m : ℝ)) := by rw [← Real.rpow_sub (by norm_num)]; congr 1; ring

private lemma block_coord_lt {n b : ℕ} (j : Fin (n / b)) (u : Fin b) :
    j.val * b + u.val < n := by
  have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
  have h2 : b * (j.val + 1) ≤ b * (n / b) := Nat.mul_le_mul_left b j.isLt
  have h3 : j.val * b + u.val < b * (j.val + 1) := by have := u.isLt; linarith
  omega

private lemma div_lt_div_of_lt_mul {i n b : ℕ} (hi : i < (n / b) * b) : i / b < n / b :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)

private lemma sub_mul_lt_mod {i n b : ℕ} (hin : i < n) (hi : ¬ i < (n / b) * b) :
    i - (n / b) * b < n % b := by
  have h1 : b * (n / b) + n % b = n := Nat.div_add_mod n b
  have h2 : (n / b) * b = b * (n / b) := mul_comm _ _
  omega

private lemma sum_pi_block_rem_indicator {α : Type*} [Fintype α] (p : PMF α) (b n : ℕ)
    (P : (Fin (n / b) → (Fin b → α)) → Prop) [DecidablePred P] :
    (∑ x : Fin n → α,
      if P (fun j u ↦ x ⟨j.val * b + u.val, block_coord_lt j u⟩) then
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal
      else 0) =
    (∑ B : Fin (n / b) → (Fin b → α),
      if P B then
        (PMF.pi (fun _ : Fin (n / b) ↦ PMF.pi (fun _ : Fin b ↦ p)) B).toReal
      else 0) := by
  classical
  let m := n / b
  let q := n % b
  have hnq : m * b + q = n := by
    have := Nat.div_add_mod n b; dsimp only [m, q]; linarith
  let splitFin : Fin (m * b) ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr hnq)
  let blockFin : Fin m × Fin b ≃ Fin (m * b) := finProdFinEquiv
  let e : ((Fin m → (Fin b → α)) × (Fin q → α)) ≃ (Fin n → α) :=
    { toFun := fun pair i ↦
        match splitFin.symm i with
        | Sum.inl pmb => let (j, u) := blockFin.symm pmb; pair.1 j u
        | Sum.inr s => pair.2 s
      invFun := fun x ↦
        (fun j u ↦ x (splitFin (Sum.inl (blockFin (j, u)))),
         fun s ↦ x (splitFin (Sum.inr s)))
      left_inv := fun ⟨B, R⟩ ↦ by ext j u <;> simp [splitFin, blockFin]
      right_inv := fun x ↦ by
        ext i
        rcases h : splitFin.symm i with pmb | s
        · have hi : i = splitFin (Sum.inl pmb) := (Equiv.symm_apply_eq splitFin).mp h
          subst hi; simp
        · have hi : i = splitFin (Sum.inr s) := (Equiv.symm_apply_eq splitFin).mp h
          subst hi; simp }
  have hblock_idx : ∀ (j : Fin m) (u : Fin b),
      (splitFin (Sum.inl (blockFin (j, u)))).val = j.val * b + u.val := fun j u ↦ by
    simp [splitFin, blockFin, finSumFinEquiv, finProdFinEquiv]; ring
  have hpi_factor : ∀ (B : Fin m → (Fin b → α)) (R : Fin q → α),
      (PMF.pi (fun _ : Fin n ↦ p) (e (B, R))).toReal =
        (PMF.pi (fun _ : Fin m ↦ PMF.pi (fun _ : Fin b ↦ p)) B).toReal *
          (PMF.pi (fun _ : Fin q ↦ p) R).toReal := fun B R ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ENNReal.toReal_prod, ← splitFin.prod_comp, Fintype.prod_sum_type, ← blockFin.prod_comp,
      Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [PMF.pi_apply, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun u _ ↦ by simp [e]
    · exact Finset.prod_congr rfl fun s _ ↦ by simp [e]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hPB : ∀ R : Fin q → α,
      (fun j u ↦ e (B, R) ⟨j.val * b + u.val, block_coord_lt j u⟩) = B := fun R ↦ by
    ext j u
    have hidx : (⟨j.val * b + u.val, block_coord_lt j u⟩ : Fin n) =
        splitFin (Sum.inl (blockFin (j, u))) := by ext; exact (hblock_idx j u).symm
    rw [hidx]; simp [e]
  have hinner : ∀ R : Fin q → α,
      (if P (fun j u ↦ e (B, R) ⟨j.val * b + u.val, block_coord_lt j u⟩) then
        (PMF.pi (fun _ : Fin n ↦ p) (e (B, R))).toReal
      else 0) =
      (if P B then (PMF.pi (fun _ : Fin m ↦ PMF.pi (fun _ : Fin b ↦ p)) B).toReal else 0) *
        (PMF.pi (fun _ : Fin q ↦ p) R).toReal := fun R ↦ by
    rw [hPB R, hpi_factor B R]; split_ifs <;> ring
  simp_rw [hinner, ← Finset.mul_sum, (PMF.pi (fun _ : Fin q ↦ p)).sum_toReal_eq_one, mul_one]
  split_ifs <;> rfl

private lemma four_pow_ge_sq (K : ℕ) : K ^ 2 ≤ 4 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases eq_or_ne K 0 with rfl | hK
    · norm_num
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
      calc
        (K + 1) ^ 2 ≤ 4 * K ^ 2 := by nlinarith
        _ ≤ 4 * 4 ^ K := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (K + 1) := by ring

private lemma exists_block_params {α : Type*} [Fintype α] (p : PMF α)
    {R : ℝ} (hR : pmfEntropyBase 2 p < R) :
    let H := pmfEntropyBase 2 p
    let ε := R - H
    let δ := ε / 4
    let bSym := bitWidth (Fintype.card α)
    ∃ (E : ℝ) (b ℓTyp : ℕ), 0 < E ∧ 1 ≤ b ∧
      (2 : ℝ) ^ (-E * (b : ℝ)) ≤ 1 / 12 ∧
      (ℓTyp : ℝ) ≤ (b : ℝ) * (H + δ) + 2 ∧
      (2 : ℝ) / (b : ℝ) ≤ ε / 8 ∧
      120000 * (2 : ℝ) ^ (-E * (b : ℝ)) * (E * (b : ℝ) + 4) * (bSym : ℝ) ≤ ε / 4 ∧
      (Finset.univ.filter (fun y : Fin b → α ↦
        (2 : ℝ) ^ (-(b : ℝ) * (H + δ)) ≤ (PMF.pi (fun _ : Fin b ↦ p) y).toReal)).card + 1 ≤
        2 ^ ℓTyp ∧
      (∑ y ∈ atypicalSet p b δ, (PMF.pi (fun _ : Fin b ↦ p) y).toReal) ≤
        (2 : ℝ) ^ (-E * (b : ℝ)) := by
  classical
  intro H ε δ bSym
  have hH_nn : 0 ≤ H := pmfEntropyBase_nonneg 2 p
  have hε_pos : 0 < ε := sub_pos.mpr hR
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨E, hE_pos, hE_le1, htail⟩ := exists_typical_error_exponent p hδ_pos
  let K : ℕ := max 1 (max ⌈16 / ε⌉₊ ⌈4320000 * (bSym : ℝ) / ε⌉₊)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_ge1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK1
  have hK_eps : 16 / ε ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right 1 _)))
  have hK_sp : 4320000 * (bSym : ℝ) / ε ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 1 _)))
  let b : ℕ := ⌈4 * (K : ℝ) / E⌉₊
  have hb4 : 4 ≤ b := by
    have h4 : (4 : ℝ) ≤ 4 * (K : ℝ) / E := by rw [le_div_iff₀ hE_pos]; nlinarith
    exact Nat.cast_le.mp (h4.trans (Nat.le_ceil _))
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  have h4K_le_Eb : 4 * (K : ℝ) ≤ E * (b : ℝ) := by
    have := (div_le_iff₀ hE_pos).mp (Nat.le_ceil (4 * (K : ℝ) / E)); linarith
  have hEb_lt : E * (b : ℝ) < 4 * (K : ℝ) + 1 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (K : ℝ) / E by positivity)
    have hmul : (b : ℝ) * E < (4 * (K : ℝ) / E + 1) * E := mul_lt_mul_of_pos_right hlt hE_pos
    rw [add_mul, div_mul_cancel₀ _ hE_pos.ne', one_mul] at hmul; linarith
  have h4K_le_b : 4 * (K : ℝ) ≤ (b : ℝ) :=
    h4K_le_Eb.trans ((mul_le_mul_of_nonneg_right hE_le1 hb_pos.le).trans_eq (one_mul _))
  have h2b_le_eps : (2 : ℝ) / (b : ℝ) ≤ ε / 8 := by
    have h1 : (2 : ℝ) / (b : ℝ) ≤ 2 / (4 * (K : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h4K_le_b
    have h2 : 2 / (4 * (K : ℝ)) ≤ ε / 8 := by
      have : 16 ≤ (K : ℝ) * ε := (div_le_iff₀ hε_pos).mp hK_eps
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact h1.trans h2
  let γ : ℝ := (2 : ℝ) ^ (-E * (b : ℝ))
  have hγ_le_12 : γ ≤ 1 / 12 := by
    have h4_le : (4 : ℝ) ≤ E * (b : ℝ) := by linarith
    calc
      γ ≤ (2 : ℝ) ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 16 := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]; norm_num
      _ ≤ 1 / 12 := by norm_num
  have hγ_exp_bound : 120000 * γ * (E * (b : ℝ) + 4) * (bSym : ℝ) ≤ ε / 4 := by
    have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
    have hnum : E * (b : ℝ) + 4 ≤ 9 * (K : ℝ) := by linarith
    have hden : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ (E * (b : ℝ)) := by
      have h1 : (K : ℝ) ^ 2 ≤ (4 : ℝ) ^ K := by exact_mod_cast four_pow_ge_sq K
      have h2 : (4 : ℝ) ^ K = (2 : ℝ) ^ (2 * (K : ℝ)) := by
        conv_lhs =>
          rw [← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
      exact h1.trans (h2 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have hγ_inv : γ = ((2 : ℝ) ^ (E * (b : ℝ)))⁻¹ := by
      dsimp only [γ]; rw [← Real.rpow_neg (by norm_num), neg_mul]
    have hprod_le : γ * (E * (b : ℝ) + 4) ≤ 9 / (K : ℝ) := by
      rw [hγ_inv, inv_mul_eq_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hK_real_pos]
      calc
        (E * (b : ℝ) + 4) * (K : ℝ) ≤ (9 * (K : ℝ)) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right hnum hK_real_pos.le
        _ = 9 * (K : ℝ) ^ 2 := by ring
        _ ≤ 9 * (2 : ℝ) ^ (E * (b : ℝ)) := mul_le_mul_of_nonneg_left hden (by norm_num)
    have hK_eps' : 4320000 * (bSym : ℝ) ≤ (K : ℝ) * ε := (div_le_iff₀ hε_pos).mp hK_sp
    calc
      120000 * γ * (E * (b : ℝ) + 4) * (bSym : ℝ)
        = 120000 * (bSym : ℝ) * (γ * (E * (b : ℝ) + 4)) := by ring
      _ ≤ 120000 * (bSym : ℝ) * (9 / (K : ℝ)) := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = 1080000 * (bSym : ℝ) / (K : ℝ) := by ring
      _ ≤ ε / 4 := by rw [div_le_div_iff₀ hK_real_pos (by norm_num)]; linarith
  let Tb : Finset (Fin b → α) :=
    Finset.univ.filter (fun y : Fin b → α ↦
      (2 : ℝ) ^ (-(b : ℝ) * (H + δ)) ≤ (PMF.pi (fun _ : Fin b ↦ p) y).toReal)
  let ℓTyp : ℕ := bitWidth (Tb.card + 1)
  have hℓTyp_bound : (ℓTyp : ℝ) ≤ (b : ℝ) * (H + δ) + 2 := by
    let L₀ : ℕ := ⌈(b : ℝ) * (H + δ)⌉₊
    have hTb_card_real : (Tb.card : ℝ) ≤ (2 : ℝ) ^ (L₀ : ℝ) :=
      (card_typical_compl_le_rpow p b δ).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
    have hTb_card_nat : Tb.card ≤ 2 ^ L₀ := by
      rw [Real.rpow_natCast] at hTb_card_real; exact_mod_cast hTb_card_real
    have hTb1_nat : Tb.card + 1 ≤ 2 ^ (L₀ + 1) := by
      have h2L₀ : 1 ≤ 2 ^ L₀ := Nat.one_le_pow L₀ 2 (by norm_num)
      rw [pow_succ']; omega
    have hℓ_nat : ℓTyp ≤ L₀ + 1 := bitWidth_le (by omega) hTb1_nat
    have hL₀_lt : (L₀ : ℝ) < (b : ℝ) * (H + δ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [(by exact_mod_cast hℓ_nat : (ℓTyp : ℝ) ≤ (L₀ : ℝ) + 1)]
  exact ⟨E, b, ℓTyp, hE_pos, hb1, hγ_le_12, hℓTyp_bound, h2b_le_eps, hγ_exp_bound,
    le_two_pow_bitWidth (Tb.card + 1), htail b⟩

/-- **Strongly local source coding theorem** (Mazumdar–Chandar–Wornell 2015): for any finite
nonempty alphabet `α` with `[DecidableEq α]`, memoryless source `p : PMF α`, and rate
`R > pmfEntropyBase 2 p`, there exist a constant query locality `r : ℕ`, an error exponent `c > 0`,
and a block-length threshold `N₀ : ℕ` such that for all `n ≥ N₀`, there exists a block code of
length `k ≤ n * R` whose local decoders query at most `r` bits per symbol and achieve
exponentially small per-symbol and block decoding error probabilities. -/
theorem exists_strongly_local_source_code {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (p : PMF α) {R : ℝ} (hR : pmfEntropyBase 2 p < R) :
    ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ k : ℕ, ∃ enc : (Fin n → α) → (Fin k → Bool),
        ∃ I : Fin n → Finset (Fin k),
        ∃ dec : ∀ i : Fin n, (I i → Bool) → α,
        ∃ decAll : (Fin k → Bool) → (Fin n → α),
          (k : ℝ) ≤ (n : ℝ) * R ∧
          (∀ i : Fin n, (I i).card ≤ r) ∧
          (∀ i : Fin n,
            (∑ x : Fin n → α,
              if dec i (fun j ↦ enc x j.val) ≠ x i then (PMF.pi (fun _ ↦ p) x).toReal else 0) ≤
              (2 : ℝ) ^ (-c * (n : ℝ))) ∧
          (∑ x : Fin n → α,
            if decAll (enc x) ≠ x then (PMF.pi (fun _ ↦ p) x).toReal else 0) ≤
            (2 : ℝ) ^ (-c * (n : ℝ)) := by
  classical
  let H : ℝ := pmfEntropyBase 2 p
  let ε : ℝ := R - H
  have hε_pos : 0 < ε := sub_pos.mpr hR
  let δ : ℝ := ε / 4
  let bSym : ℕ := bitWidth (Fintype.card α)
  have hbSym1 : 1 ≤ bSym := one_le_bitWidth (Fintype.card α)
  obtain ⟨E, b, ℓTyp, hE_pos, hb1, hγ_le_12, hℓTyp_bound, h2b_le_eps, hγ_exp_bound,
    hTb_bits, htail⟩ := exists_block_params p hR
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  let γ : ℝ := (2 : ℝ) ^ (-E * (b : ℝ))
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by norm_num) _
  let Tb : Finset (Fin b → α) :=
    Finset.univ.filter (fun y : Fin b → α ↦
      (2 : ℝ) ^ (-(b : ℝ) * (H + δ)) ≤ (PMF.pi (fun _ : Fin b ↦ p) y).toReal)
  let r : ℕ := ℓTyp + 6 * (⌈E * (b : ℝ)⌉₊ + 3) * (2 * b * bSym) + bSym
  let c : ℝ := γ / (2 * (b : ℝ))
  have hc_pos : 0 < c := by positivity
  let N₀ : ℕ := max (b * ⌈1 / γ⌉₊) ⌈8 * ((b * bSym : ℕ) : ℝ) / ε⌉₊
  refine ⟨r, c, hc_pos, N₀, fun n hn ↦ ?_⟩
  have hn_b : b * ⌈1 / γ⌉₊ ≤ n := (le_max_left _ _).trans hn
  have hn_rem : ⌈8 * ((b * bSym : ℕ) : ℝ) / ε⌉₊ ≤ n := (le_max_right _ _).trans hn
  let m : ℕ := n / b
  let q : ℕ := n % b
  have hm_ge_ceil : ⌈1 / γ⌉₊ ≤ m :=
    (Nat.le_div_iff_mul_le hb1).mpr (by simpa [mul_comm] using hn_b)
  have hγm_ge1 : 1 ≤ γ * (m : ℝ) := by
    have h1 : 1 / γ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_ge_ceil)
    linarith [(div_le_iff₀ hγ_pos).mp h1]
  have hm1 : 1 ≤ m := Nat.cast_pos.mp (pos_of_mul_pos_right (by linarith) hγ_pos.le)
  have hmb_le_n : m * b ≤ n := Nat.div_mul_le_self n b
  let kSp : ℕ := ⌈3 * γ * (m : ℝ)⌉₊
  have hkSp_ge1 : 1 ≤ kSp := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hkSp_bounds : 3 * γ * (m : ℝ) ≤ (kSp : ℝ) ∧ (kSp : ℝ) ≤ 4 * γ * (m : ℝ) :=
    ⟨Nat.le_ceil _,
      by linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * γ * (m : ℝ) by positivity)]⟩
  have h3kSp_le_m : 3 * kSp ≤ m := by
    have hreal : (3 * kSp : ℝ) ≤ (m : ℝ) := by
      calc
        (3 * kSp : ℝ) = 3 * (kSp : ℝ) := by ring
        _ ≤ (12 * γ) * (m : ℝ) := by linarith [hkSp_bounds.2]
        _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
        _ = (m : ℝ) := one_mul _
    exact_mod_cast hreal
  obtain ⟨M, encSp, ISp, decSp, hM_bound, hISp_bound, hdecSp⟩ :=
    exists_sparse_vector_compressor hkSp_ge1 h3kSp_le_m (none : Option (Fin b → α))
  have hclog_4mk : Nat.clog 2 (4 * m / kSp) ≤ ⌈E * (b : ℝ)⌉₊ + 1 := by
    refine Nat.clog_le_of_le_pow (Nat.div_le_of_le_mul ?_)
    have hreal : (4 * m : ℝ) ≤ (kSp * 2 ^ (⌈E * (b : ℝ)⌉₊ + 1) : ℕ) := by
      have h2pow : (2 : ℝ) ^ (E * (b : ℝ)) ≤ (2 : ℝ) ^ (⌈E * (b : ℝ)⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hγ_inv : γ⁻¹ = (2 : ℝ) ^ (E * (b : ℝ)) := by
        dsimp only [γ]; rw [← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
      calc
        (4 * m : ℝ) = (4 * m : ℝ) * (γ * γ⁻¹) := by rw [mul_inv_cancel₀ hγ_pos.ne', mul_one]
        _ = 2 * (2 * γ * (m : ℝ)) * γ⁻¹ := by ring
        _ ≤ 2 * (kSp : ℝ) * (2 : ℝ) ^ (⌈E * (b : ℝ)⌉₊ : ℝ) := by
          rw [hγ_inv]
          exact mul_le_mul (by linarith [hkSp_bounds.1]) h2pow
            (Real.rpow_nonneg (by norm_num) _) (by positivity)
        _ = (kSp * 2 ^ (⌈E * (b : ℝ)⌉₊ + 1) : ℕ) := by
          rw [pow_succ']; push_cast; rw [Real.rpow_natCast]; ring
    exact_mod_cast hreal
  have hopt_card : max 1 (Nat.clog 2 (Fintype.card (Option (Fin b → α)))) ≤ 2 * b * bSym := by
    have hcard_opt : Fintype.card (Option (Fin b → α)) ≤ 2 ^ (2 * b * bSym) := by
      rw [Fintype.card_option, Fintype.card_fun, Fintype.card_fin]
      have hα_le : Fintype.card α ≤ 2 ^ bSym := le_two_pow_bitWidth (Fintype.card α)
      have hpow_le : (Fintype.card α) ^ b ≤ 2 ^ (b * bSym) := by
        calc
          (Fintype.card α) ^ b ≤ (2 ^ bSym) ^ b := Nat.pow_le_pow_left hα_le b
          _ = 2 ^ (b * bSym) := (pow_mul 2 bSym b).symm.trans (by ring_nf)
      have h2_ge1 : 1 ≤ 2 ^ (b * bSym) := Nat.one_le_pow _ 2 (by norm_num)
      have hbb : 1 ≤ b * bSym := Nat.mul_pos hb1 hbSym1
      have hmul_eq : 2 * b * bSym = 2 * (b * bSym) := by ring
      have h2_mul : b * bSym + 1 ≤ 2 * b * bSym := by omega
      calc
        (Fintype.card α) ^ b + 1 ≤ 2 ^ (b * bSym) + 2 ^ (b * bSym) := by omega
        _ = 2 ^ (b * bSym + 1) := by rw [pow_succ']; ring
        _ ≤ 2 ^ (2 * b * bSym) := Nat.pow_le_pow_right (by norm_num) h2_mul
    have hclog_opt : Nat.clog 2 (Fintype.card (Option (Fin b → α))) ≤ 2 * b * bSym :=
      Nat.clog_le_of_le_pow hcard_opt
    have hbb : 1 ≤ b * bSym := Nat.mul_pos hb1 hbSym1
    have hmul_eq : 2 * b * bSym = 2 * (b * bSym) := by ring
    exact max_le (by omega) hclog_opt
  let eT : ↥Tb ≃ Fin Tb.card := Tb.equivFin
  let typIdx : (Fin b → α) → Fin (Tb.card + 1) := fun y ↦
    if hy : y ∈ Tb then (eT ⟨y, hy⟩).succ else 0
  let idxToBlock : Fin (Tb.card + 1) → (Fin b → α) :=
    Fin.cases (fun _ ↦ Classical.arbitrary α) (fun j ↦ (eT.symm j).val)
  have hidx_inv : ∀ y ∈ Tb, idxToBlock (typIdx y) = y := fun y hy ↦ by
    simp [typIdx, hy, idxToBlock]
  let blockOf : (Fin n → α) → Fin m → (Fin b → α) := fun x j u ↦
    x ⟨j.val * b + u.val, block_coord_lt j u⟩
  let remOf : (Fin n → α) → Fin q → α := fun x s ↦
    x ⟨m * b + s.val, by
      have h1 := Nat.div_add_mod n b
      have h2 : m * b = b * (n / b) := mul_comm _ _
      have h3 := s.isLt; dsimp only [q] at h3; omega⟩
  let atypVec : (Fin n → α) → Fin m → Option (Fin b → α) := fun x j ↦
    if blockOf x j ∈ Tb then none else some (blockOf x j)
  let k₁ : ℕ := m * ℓTyp
  let k₃ : ℕ := q * bSym
  let k : ℕ := (k₁ + M) + k₃
  let idx1 : Fin m → Fin ℓTyp → Fin k := fun j l ↦
    finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, l)))))
  let idx2 : Fin M → Fin k := fun u ↦
    finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr u)))
  let idx3 : Fin q → Fin bSym → Fin k := fun s l ↦
    finSumFinEquiv (Sum.inr (finProdFinEquiv (s, l)))
  let enc : (Fin n → α) → (Fin k → Bool) := fun x bit ↦
    match finSumFinEquiv.symm bit with
    | Sum.inl bit₁₂ =>
        match finSumFinEquiv.symm bit₁₂ with
        | Sum.inl p₁ =>
            let (j, l) := finProdFinEquiv.symm p₁
            finToBits ℓTyp (typIdx (blockOf x j)) l
        | Sum.inr u => encSp (atypVec x) u
    | Sum.inr p₃ =>
        let (s, l) := finProdFinEquiv.symm p₃
        symToBits bSym (remOf x s) l
  have henc1 : ∀ x j l, enc x (idx1 j l) = finToBits ℓTyp (typIdx (blockOf x j)) l :=
    fun x j l ↦ by dsimp only [enc, idx1]; simp only [Equiv.symm_apply_apply]
  have henc2 : ∀ x u, enc x (idx2 u) = encSp (atypVec x) u := fun x u ↦ by
    dsimp only [enc, idx2]; simp only [Equiv.symm_apply_apply]
  have henc3 : ∀ x s l, enc x (idx3 s l) = symToBits bSym (remOf x s) l := fun x s l ↦ by
    dsimp only [enc, idx3]; simp only [Equiv.symm_apply_apply]
  let I : Fin n → Finset (Fin k) := fun i ↦
    if hi : i.val < m * b then
      let j : Fin m := ⟨i.val / b, div_lt_div_of_lt_mul hi⟩
      (Finset.univ.image (fun l : Fin ℓTyp ↦ idx1 j l)) ∪ ((ISp j).image idx2)
    else
      let s : Fin q := ⟨i.val - m * b, sub_mul_lt_mod i.isLt hi⟩
      Finset.univ.image (fun l : Fin bSym ↦ idx3 s l)
  have hmem1 : ∀ (i : Fin n) (hi : i.val < m * b) (l : Fin ℓTyp),
      idx1 ⟨i.val / b, div_lt_div_of_lt_mul hi⟩ l ∈ I i := fun i hi l ↦ by
    dsimp only [I]; split_ifs
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hmem2 : ∀ (i : Fin n) (hi : i.val < m * b) (z : ISp ⟨i.val / b, div_lt_div_of_lt_mul hi⟩),
      idx2 z.val ∈ I i := fun i hi z ↦ by
    dsimp only [I]; split_ifs
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem idx2 z.property)
  have hmem3 : ∀ (i : Fin n) (hi : ¬ i.val < m * b) (l : Fin bSym),
      idx3 ⟨i.val - m * b, sub_mul_lt_mod i.isLt hi⟩ l ∈ I i := fun i hi l ↦ by
    dsimp only [I]; split_ifs
    exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
  let dec : ∀ i : Fin n, (I i → Bool) → α := fun i w ↦
    if hi : i.val < m * b then
      let j : Fin m := ⟨i.val / b, div_lt_div_of_lt_mul hi⟩
      let u : Fin b := ⟨i.val % b, Nat.mod_lt i.val hb1⟩
      match decSp j (fun z ↦ w ⟨idx2 z.val, hmem2 i hi z⟩) with
      | some y => y u
      | none =>
          idxToBlock (bitsToFin ℓTyp (Nat.succ_pos Tb.card)
            (fun l ↦ w ⟨idx1 j l, hmem1 i hi l⟩)) u
    else
      let s : Fin q := ⟨i.val - m * b, sub_mul_lt_mod i.isLt hi⟩
      bitsToSym bSym (fun l ↦ w ⟨idx3 s l, hmem3 i hi l⟩)
  let decAll : (Fin k → Bool) → (Fin n → α) := fun w i ↦ dec i (fun z ↦ w z.val)
  have hgood_exact : ∀ x : Fin n → α,
      (Finset.univ.filter (fun j : Fin m ↦ blockOf x j ∉ Tb)).card ≤ kSp →
        ∀ i : Fin n, dec i (fun z ↦ enc x z.val) = x i := by
    intro x hsp_x i
    have hatyp_card : (Finset.univ.filter (fun j : Fin m ↦ atypVec x j ≠ none)).card ≤ kSp := by
      refine (Finset.card_le_card fun j hj ↦ ?_).trans hsp_x
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ j, fun hmem ↦ hj.2 (by simp [atypVec, hmem])⟩
    dsimp only [dec]
    split_ifs with hi
    · let j : Fin m := ⟨i.val / b, div_lt_div_of_lt_mul hi⟩
      let u : Fin b := ⟨i.val % b, Nat.mod_lt i.val hb1⟩
      have hwSp_eq : (fun z : ISp j ↦ enc x (⟨idx2 z.val, hmem2 i hi z⟩ : ↥(I i)).val) =
          fun z : ISp j ↦ encSp (atypVec x) z.val := by ext z; exact henc2 x z.val
      have hdecSp_j := hdecSp (atypVec x) hatyp_card j
      have hiju : (⟨j.val * b + u.val, block_coord_lt j u⟩ : Fin n) = i := by
        ext; have := Nat.div_add_mod i.val b; dsimp only [j, u]; linarith
      rw [hwSp_eq, hdecSp_j]
      by_cases hmem : blockOf x j ∈ Tb
      · rw [(by dsimp only [atypVec]; split_ifs; rfl : atypVec x j = none)]
        have hwTyp_eq : (fun l : Fin ℓTyp ↦ enc x (⟨idx1 j l, hmem1 i hi l⟩ : ↥(I i)).val) =
            finToBits ℓTyp (typIdx (blockOf x j)) := by ext l; exact henc1 x j l
        rw [hwTyp_eq, bitsToFin_finToBits ℓTyp (Nat.succ_pos Tb.card) hTb_bits,
          hidx_inv _ hmem]
        exact congrArg x hiju
      · rw [(by dsimp only [atypVec]; split_ifs; rfl : atypVec x j = some (blockOf x j))]
        exact congrArg x hiju
    · let s : Fin q := ⟨i.val - m * b, sub_mul_lt_mod i.isLt hi⟩
      have hwRem_eq : (fun l : Fin bSym ↦ enc x (⟨idx3 s l, hmem3 i hi l⟩ : ↥(I i)).val) =
          symToBits bSym (remOf x s) := by ext l; exact henc3 x s l
      rw [hwRem_eq, bitsToSym_symToBits (le_two_pow_bitWidth (Fintype.card α))]
      dsimp only [remOf]; congr 1; ext; dsimp only [s]; omega
  have htail_block :
      (∑ x : Fin n → α,
        if kSp < (Finset.univ.filter (fun j : Fin m ↦ blockOf x j ∉ Tb)).card then
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal
        else 0) ≤ (2 : ℝ) ^ (-c * (n : ℝ)) := by
    let Q := PMF.pi (fun _ : Fin b ↦ p)
    have hγTb : (∑ y : Fin b → α, if y ∉ Tb then (Q y).toReal else 0) ≤ γ := by
      have hfilt : Finset.univ.filter (fun y : Fin b → α ↦ y ∉ Tb) = atypicalSet p b δ := by
        ext y; simp [Tb, atypicalSet, H]
      rw [← Finset.sum_filter, hfilt]; exact htail
    have hber := prod_bernoulli_tail_bound Q Tb hγ_pos.le hγTb m kSp hkSp_bounds.1
    have hsplit := sum_pi_block_rem_indicator p b n
      (fun B : Fin m → (Fin b → α) ↦ kSp < (Finset.univ.filter (fun j : Fin m ↦ B j ∉ Tb)).card)
    have hexp_le : -γ * (m : ℝ) ≤ -c * (n : ℝ) := by
      have hnat : n ≤ m * (2 * b) := by
        have h1 : n ≤ b * m + b := by
          have := Nat.mod_lt n hb1; have := Nat.div_add_mod n b; dsimp only [m]; omega
        have h2 : b * (m + 1) ≤ b * (2 * m) := Nat.mul_le_mul_left b (by omega)
        linarith
      have hdiv : (n : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_left hdiv hγ_pos.le
      have heq1 : γ * ((n : ℝ) / (2 * (b : ℝ))) = c * (n : ℝ) := by dsimp only [c]; ring
      linarith
    exact (hsplit.le.trans hber).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
  refine ⟨k, enc, I, dec, decAll, ?_, ?_, ?_, ?_⟩
  · have hm_le : (m : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmb_le_n
    have hk₁_le : (k₁ : ℝ) ≤ (n : ℝ) * (H + δ + 2 / (b : ℝ)) := by
      calc
        (k₁ : ℝ) = (m : ℝ) * (ℓTyp : ℝ) := by simp [k₁]
        _ ≤ (m : ℝ) * ((b : ℝ) * (H + δ) + 2) :=
            mul_le_mul_of_nonneg_left hℓTyp_bound (Nat.cast_nonneg m)
        _ = ((m : ℝ) * (b : ℝ)) * (H + δ + 2 / (b : ℝ)) := by field_simp [hb_pos.ne']
        _ ≤ (n : ℝ) * (H + δ + 2 / (b : ℝ)) :=
            mul_le_mul_of_nonneg_right hm_le (by have := pmfEntropyBase_nonneg 2 p; positivity)
    have hM_le : (M : ℝ) ≤ (n : ℝ) * (ε / 4) := by
      have hclog_real : ((Nat.clog 2 (4 * m / kSp) + 2 : ℕ) : ℝ) ≤ E * (b : ℝ) + 4 := by
        have h1 : (Nat.clog 2 (4 * m / kSp) + 2 : ℝ) ≤ (⌈E * (b : ℝ)⌉₊ : ℝ) + 3 := by
          exact_mod_cast Nat.add_le_add_right hclog_4mk 2
        have h2 : (⌈E * (b : ℝ)⌉₊ : ℝ) < E * (b : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        push_cast at h1 ⊢; linarith
      have hopt_real : (max 1 (Nat.clog 2 (Fintype.card (Option (Fin b → α)))) : ℝ) ≤
          2 * (b : ℝ) * (bSym : ℝ) := by exact_mod_cast hopt_card
      have hM_cast : (M : ℝ) ≤ 15000 * (kSp : ℝ) *
          ((Nat.clog 2 (4 * m / kSp) + 2 : ℕ) : ℝ) *
          (max 1 (Nat.clog 2 (Fintype.card (Option (Fin b → α)))) : ℝ) := by exact_mod_cast hM_bound
      calc
        (M : ℝ) ≤ 15000 * (4 * γ * (m : ℝ)) * (E * (b : ℝ) + 4) * (2 * (b : ℝ) * (bSym : ℝ)) := by
          refine hM_cast.trans ?_
          have h1 : 15000 * (kSp : ℝ) ≤ 15000 * (4 * γ * (m : ℝ)) := by linarith [hkSp_bounds.2]
          exact mul_le_mul (mul_le_mul h1 hclog_real (by positivity) (by positivity))
            hopt_real (by positivity) (by positivity)
        _ = ((m : ℝ) * (b : ℝ)) * (120000 * γ * (E * (b : ℝ) + 4) * (bSym : ℝ)) := by ring
        _ ≤ (n : ℝ) * (ε / 4) :=
            mul_le_mul hm_le hγ_exp_bound (by positivity) (Nat.cast_nonneg n)
    have hk₃_le : (k₃ : ℝ) ≤ (n : ℝ) * (ε / 8) := by
      have hk₃_nat : k₃ ≤ b * bSym := Nat.mul_le_mul_right bSym (Nat.mod_lt n hb1).le
      have hn_ceil : 8 * ((b * bSym : ℕ) : ℝ) / ε ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn_rem)
      have hbSym_n : ((b * bSym : ℕ) : ℝ) ≤ (n : ℝ) * (ε / 8) := by
        have := (div_le_iff₀ hε_pos).mp hn_ceil; linarith
      exact (by exact_mod_cast hk₃_nat : (k₃ : ℝ) ≤ ((b * bSym : ℕ) : ℝ)).trans hbSym_n
    rw [(by simp [k] : (k : ℝ) = (k₁ : ℝ) + (M : ℝ) + (k₃ : ℝ)),
      (by simp [ε] : R = H + ε)]
    have hinner : H + δ + 2 / (b : ℝ) + ε / 4 + ε / 8 ≤ H + ε := by
      have : δ = ε / 4 := rfl; linarith [h2b_le_eps]
    have hrate_sum : (n : ℝ) * (H + δ + 2 / (b : ℝ)) + (n : ℝ) * (ε / 4) +
        (n : ℝ) * (ε / 8) ≤ (n : ℝ) * (H + ε) := by
      calc
        (n : ℝ) * (H + δ + 2 / (b : ℝ)) + (n : ℝ) * (ε / 4) + (n : ℝ) * (ε / 8)
          = (n : ℝ) * (H + δ + 2 / (b : ℝ) + ε / 4 + ε / 8) := by ring
        _ ≤ (n : ℝ) * (H + ε) := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)
    linarith
  · intro i
    dsimp only [I]
    split_ifs with hi
    · let j : Fin m := ⟨i.val / b, div_lt_div_of_lt_mul hi⟩
      have h1 : (Finset.univ.image (fun l : Fin ℓTyp ↦ idx1 j l)).card ≤ ℓTyp :=
        Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
      have h2 : ((ISp j).image idx2).card ≤ 6 * (⌈E * (b : ℝ)⌉₊ + 3) * (2 * b * bSym) :=
        Finset.card_image_le.trans ((hISp_bound j).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (by omega)) hopt_card))
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans (Nat.le_add_right _ _))
    · let s : Fin q := ⟨i.val - m * b, sub_mul_lt_mod i.isLt hi⟩
      have hcard3 : (Finset.univ.image (fun l : Fin bSym ↦ idx3 s l)).card ≤ bSym :=
        Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
      exact hcard3.trans (Nat.le_add_left _ _)
  · intro i
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans htail_block
    split_ifs with hne hgt
    · exact le_rfl
    · exfalso; push Not at hgt; exact hne (hgood_exact x hgt i)
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · refine (Finset.sum_le_sum fun x _ ↦ ?_).trans htail_block
    split_ifs with hne hgt
    · exact le_rfl
    · exfalso; push Not at hgt; exact hne (funext fun i ↦ hgood_exact x hgt i)
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

end StronglyLocalSourceCoding

/-! ### Concrete benchmark witnesses -/

section Witnesses

/-- Concrete bipartite expander witness for `m = 3, k = 1`, where `t = 6`, `d = 36`, `B = 2500`,
and every nonempty subset `U : Finset (Fin 3)` has right neighborhood strictly larger than
`30 * U.card`. -/
theorem exists_bipartite_expander_three_one :
    ∃ f : Fin 36 → Fin 3 → Fin 2500,
      ∀ U : Finset (Fin 3), 1 ≤ U.card → U.card ≤ 3 →
        30 * U.card < (bipartiteNeighborhood f U).card := by
  obtain ⟨f, hf⟩ := exists_bipartite_expander (m := 3) (k := 1) le_rfl (by omega)
  have hclog : Nat.clog 2 (4 * 3 / 1) + 2 = 6 := by decide
  have hd : 6 * (Nat.clog 2 (4 * 3 / 1) + 2) = 36 := by omega
  let e : Fin 36 × Fin 2500 ≃ Fin (6 * (Nat.clog 2 (4 * 3 / 1) + 2)) × Fin (2500 * 1) :=
    (finCongr hd.symm).prodCongr (finCongr rfl)
  refine ⟨fun r i ↦ Fin.cast rfl (f (Fin.cast hd.symm r) i), fun U hU1 hU3 ↦ ?_⟩
  have hcard_eq :
      (bipartiteNeighborhood (fun r i ↦ Fin.cast rfl (f (Fin.cast hd.symm r) i)) U).card =
      (bipartiteNeighborhood f U).card :=
    Finset.card_bij (fun p _ ↦ e p)
      (fun p hp ↦ by
        obtain ⟨i, hi, hfi⟩ := (mem_bipartiteNeighborhood _ U p).mp hp
        exact (mem_bipartiteNeighborhood f U (e p)).mpr ⟨i, hi, Fin.ext (congrArg Fin.val hfi)⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun q hq ↦ by
        obtain ⟨i, hi, hfi⟩ := (mem_bipartiteNeighborhood f U q).mp hq
        exact ⟨e.symm q, (mem_bipartiteNeighborhood _ U (e.symm q)).mpr
          ⟨i, hi, by ext; simpa [e] using congrArg Fin.val hfi⟩, e.apply_symm_apply q⟩)
  rw [hcard_eq, show (30 : ℕ) = 5 * (Nat.clog 2 (4 * 3 / 1) + 2) by omega]
  exact hf U hU1 hU3

/-- Concrete sparse-vector compressor witness on `Fin 6 → Bool` for sparsity `k = 2` over default
symbol `false`, achieving zero-error local recovery within `M ≤ 180000` bits and `36` bit probes. -/
theorem exists_bool_sparse_vector_compressor :
    ∃ M : ℕ, ∃ enc : (Fin 6 → Bool) → (Fin M → Bool),
      ∃ I : Fin 6 → Finset (Fin M), ∃ dec : ∀ i : Fin 6, (I i → Bool) → Bool,
        M ≤ 180000 ∧ (∀ i : Fin 6, (I i).card ≤ 36) ∧
        ∀ v : Fin 6 → Bool, (Finset.univ.filter (fun i ↦ v i ≠ false)).card ≤ 2 →
          ∀ i : Fin 6, dec i (fun j ↦ enc v j.val) = v i := by
  obtain ⟨M, enc, I, dec, hM, hI, hdec⟩ :=
    exists_sparse_vector_compressor (m := 6) (k := 2) (by omega) (by omega) false
  rw [(by decide : Nat.clog 2 (4 * 6 / 2) + 2 = 6),
    (by decide : max 1 (Nat.clog 2 (Fintype.card Bool)) = 1)] at hM hI
  exact ⟨M, enc, I, dec, by omega, fun i ↦ by have := hI i; omega, hdec⟩

/-- Concrete strongly local source coding witness on a biased binary source `(1/4, 3/4)` at
sub-1-bit rate `R = 9 / 10 < 1`, where `0 < pmfEntropyBase 2 p < 9 / 10`. -/
theorem exists_biased_bool_strongly_local_source_code :
    ∃ p : PMF Bool, 0 < pmfEntropyBase 2 p ∧ pmfEntropyBase 2 p < 9 / 10 ∧
      ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ k : ℕ, ∃ enc : (Fin n → Bool) → (Fin k → Bool),
          ∃ I : Fin n → Finset (Fin k),
          ∃ dec : ∀ i : Fin n, (I i → Bool) → Bool,
          ∃ decAll : (Fin k → Bool) → (Fin n → Bool),
            (k : ℝ) ≤ (n : ℝ) * (9 / 10) ∧
            (∀ i : Fin n, (I i).card ≤ r) ∧
            (∀ i : Fin n,
              (∑ x : Fin n → Bool,
                if dec i (fun j ↦ enc x j.val) ≠ x i then (PMF.pi (fun _ ↦ p) x).toReal else 0) ≤
                (2 : ℝ) ^ (-c * (n : ℝ))) ∧
            (∑ x : Fin n → Bool,
              if decAll (enc x) ≠ x then (PMF.pi (fun _ ↦ p) x).toReal else 0) ≤
              (2 : ℝ) ^ (-c * (n : ℝ)) := by
  let w : Bool → ℝ≥0∞ := fun b ↦ if b then 1 / 4 else 3 / 4
  have hw_sum : ∑ b : Bool, w b = 1 := by
    rw [Fintype.sum_bool]; dsimp [w]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  let p : PMF Bool := PMF.ofFintype w hw_sum
  have hp_true : (p true).toReal = 1 / 4 := by change ((1 : ℝ≥0∞) / 4).toReal = 1 / 4; norm_num
  have hp_false : (p false).toReal = 3 / 4 := by change ((3 : ℝ≥0∞) / 4).toReal = 3 / 4; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_nat : Real.log (2 : ℕ) = Real.log 2 := by norm_num
  have hH_pos : 0 < pmfEntropyBase 2 p := by
    rw [pmfEntropyBase_def, Fintype.sum_bool, hp_true, hp_false, hlog2_nat]
    have hneg : ∀ q : ℝ, 0 < q → q < 1 → 0 < Real.negMulLog q := fun q hq0 hq1 ↦ by
      rw [Real.negMulLog_eq_neg, neg_pos]; exact Real.mul_log_neg hq0 hq1
    exact div_pos (add_pos (hneg _ (by norm_num) (by norm_num))
      (hneg _ (by norm_num) (by norm_num))) hlog2_pos
  have hH_lt : pmfEntropyBase 2 p < 9 / 10 := by
    rw [pmfEntropyBase_def, Fintype.sum_bool, hp_true, hp_false, hlog2_nat, div_lt_iff₀ hlog2_pos]
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; ring
    have hlog_cmp : 6 * Real.log 2 < 4 * Real.log 3 := by
      simpa [Real.log_pow] using
        Real.log_lt_log (by positivity) (show (2 : ℝ) ^ 6 < (3 : ℝ) ^ 4 by norm_num)
    simp only [Real.negMulLog_def, hlog4, hlog34]; linarith
  obtain ⟨r, c, hc_pos, N₀, hcode⟩ := exists_strongly_local_source_code p hH_lt
  exact ⟨p, hH_pos, hH_lt, r, c, hc_pos, N₀, hcode⟩
end Witnesses
end PaperLib.InformationTheory
end
