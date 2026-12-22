/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.InvPowSeq

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cantor Realization, Polynomial Sequences, and Countable Cubes in Fractal Dimension

Constructive realizations of prescribed Hausdorff and box-counting dimensions across compact
subsets of $[0, 1]$, inverse-power sequences, and countable subsets of $[0, 1]^k \subseteq
\mathbb{R}^k$, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Symmetric homogeneous Cantor sets** (`Metric.symmetricCantorSet`): compact nonempty subsets
   of $[0, 1]$ realizing every dimension $s \in (0, 1]$ with exact Hausdorff dimension
   $\dim_{\mathrm{H}}(E) = s$ and uniform $(2, s)$-box scaling (`Metric.HasBoxScaling`).
2. **Exact lower box-counting dimension of polynomial sequences** (`Metric.lowerBoxDim_invPowSeq`):
   $\underline{\dim}_{\mathrm{B}}(\{(n + 1)^{-p} \mid n \in \mathbb{N}\}) = \frac{1}{1 + p}$ for
   all $p > 0$.
3. **Countable unit-cube subsets with unique accumulation point `0`**: for every $k \ge 1$, a
   countably infinite sequence in $[0, 1]^k \subseteq \mathbb{R}^k$ converging to $0$ whose
   lower and upper box-counting dimensions both equal $k$
   (`Metric.exists_countable_subset_unitCube_tendsto_zero_boxDim_eq`).
4. **Full countable dimension realization in $[0, 1]^k$**: for every $k \ge 1$ and $\alpha \in
   (0, k]$, a countably infinite sequence in $[0, 1]^k \subseteq \mathbb{R}^k$ with
   $\underline{\dim}_{\mathrm{B}} = \overline{\dim}_{\mathrm{B}} = \alpha$
   (`Metric.exists_countable_subset_unitCube_boxDim_eq`).

## Main definitions

- `Metric.symmetricCantorSet`: the symmetric homogeneous Cantor set on $[0, 1]$ with contraction
  factor $\lambda$.

## Main results

- `Metric.isCompact_symmetricCantorSet`, `Metric.symmetricCantorSet_subset_Icc`,
  `Metric.zero_mem_symmetricCantorSet`, `Metric.nonempty_symmetricCantorSet`,
  `Metric.hasBoxScaling_symmetricCantorSet`, `Metric.dimH_symmetricCantorSet`,
  `Metric.exists_compact_subset_Icc_dimH_and_hasBoxScaling`: symmetric Cantor sets and compact
  realization of every $s \in (0, 1]$.
- `Metric.lowerBoxDim_invPowSeq`: exact lower box-counting dimension $1 / (1 + p)$ of
  `Metric.invPowSeq p`.
- `Metric.exists_countable_subset_unitCube_tendsto_zero_boxDim_eq`: countable subset of $[0, 1]^k$
  converging to $0$ with lower and upper box-counting dimensions $k$.
- `Metric.exists_countable_subset_unitCube_boxDim_eq`: countable subset of $[0, 1]^k$ realizing
  every box-counting dimension $\alpha \in (0, k]$.

## References

- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed.,
  Wiley (2003), `doi:10.1002/0470013850`.
- K. J. Falconer, *The Geometry of Fractal Sets*, Cambridge Univ. Press (1985),
  `doi:10.1017/cbo9780511623738`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press (1995),
  `doi:10.1017/CBO9780511623813`, ISBN `0-521-46576-1`.
- C. Tricot, *Two definitions of fractional dimension*, Math. Proc. Cambridge Philos. Soc. **91**
  (1982), 57–74, `doi:10.1017/s0305004100059119`.
- Companion blueprint:.
* Jonathan M. Fraser, *On variants of the Furstenberg set problem*, arXiv:2409.03678 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric

/-! ### Part 1: Symmetric Homogeneous Cantor Sets on `[0, 1]` -/

section SymmetricCantorSet

private noncomputable def cantorTerm (lam : ℝ) (ω : ℕ → Bool) (k : ℕ) : ℝ :=
  (if ω k then 1 - lam else 0) * lam ^ k

private noncomputable def cantorSeries (lam : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, cantorTerm lam ω k

private noncomputable def cantorPrefix (lam : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, cantorTerm lam ω k

private lemma cantorTerm_bounds {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ω : ℕ → Bool) (k : ℕ) : 0 ≤ cantorTerm lam ω k ∧ cantorTerm lam ω k ≤ (1 - lam) * lam ^ k :=
  ⟨mul_nonneg (by split_ifs <;> linarith) (pow_nonneg h0 k),
    mul_le_mul_of_nonneg_right (by split_ifs <;> linarith) (pow_nonneg h0 k)⟩

private lemma summable_cantorTerm {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (ω : ℕ → Bool) :
    Summable (cantorTerm lam ω) :=
  Summable.of_nonneg_of_le (fun k ↦ (cantorTerm_bounds h0 h1.le ω k).1)
    (fun k ↦ (cantorTerm_bounds h0 h1.le ω k).2)
    ((summable_geometric_of_lt_one h0 h1).mul_left (1 - lam))

private lemma continuous_cantorSeries {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Continuous (cantorSeries lam) :=
  continuous_tsum (fun k ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦
      (if b then 1 - lam else 0) * lam ^ k)).comp (continuous_apply k))
    ((summable_geometric_of_lt_one h0 h1).mul_left (1 - lam))
    (fun k ω ↦ (Real.norm_of_nonneg (cantorTerm_bounds h0 h1.le ω k).1).trans_le
      (cantorTerm_bounds h0 h1.le ω k).2)

private lemma cantorSeries_mem_Icc {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (ω : ℕ → Bool) :
    cantorSeries lam ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun k ↦ (cantorTerm_bounds h0 h1.le ω k).1, ?_⟩
  have hs := (summable_geometric_of_lt_one h0 h1).mul_left (1 - lam)
  calc cantorSeries lam ω ≤ ∑' k : ℕ, (1 - lam) * lam ^ k :=
        (summable_cantorTerm h0 h1 ω).tsum_le_tsum (fun k ↦ (cantorTerm_bounds h0 h1.le ω k).2) hs
    _ = 1 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, mul_inv_cancel₀ (sub_ne_zero.mpr h1.ne')]

private lemma cantorSeries_prefix_split {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    (n : ℕ) (ω : ℕ → Bool) :
    cantorSeries lam ω =
      cantorPrefix lam n ω + lam ^ n * cantorSeries lam (fun k ↦ ω (k + n)) := by
  rw [cantorSeries, ← (summable_cantorTerm h0 h1 ω).sum_add_tsum_nat_add n]
  congr 1
  have hfac : (fun k : ℕ ↦ cantorTerm lam ω (k + n)) =
      fun k ↦ lam ^ n * cantorTerm lam (fun j ↦ ω (j + n)) k := by
    ext k; simp only [cantorTerm, pow_add]; ring
  rw [hfac, tsum_mul_left, cantorSeries]

private lemma cantorSeries_dist_le_of_agree {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    {n : ℕ} {ω ω' : ℕ → Bool} (h : ∀ k < n, ω k = ω' k) :
    dist (cantorSeries lam ω) (cantorSeries lam ω') ≤ lam ^ n := by
  have hpref : cantorPrefix lam n ω = cantorPrefix lam n ω' :=
    Finset.sum_congr rfl fun k hk ↦ by simp [cantorTerm, h k (Finset.mem_range.mp hk)]
  rw [cantorSeries_prefix_split h0 h1 n ω, cantorSeries_prefix_split h0 h1 n ω', hpref,
    Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
  have h1' := cantorSeries_mem_Icc h0 h1 (fun k ↦ ω (k + n))
  have h2' := cantorSeries_mem_Icc h0 h1 (fun k ↦ ω' (k + n))
  simpa using mul_le_of_le_one_right (pow_nonneg h0 n)
    (abs_le.mpr ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩)

/-- The symmetric homogeneous Cantor set on $[0, 1]$ with contraction factor $\lambda$, defined as
the set of power series $\sum_{k=0}^\infty \varepsilon_k (1 - \lambda)\lambda^k$ with
$\varepsilon_k \in \{0, 1\}$. -/
@[expose] noncomputable def symmetricCantorSet (lam : ℝ) : Set ℝ :=
  Set.range fun ω : ℕ → Bool ↦ ∑' k : ℕ, (if ω k then 1 - lam else 0) * lam ^ k

/-- Definitional unfolding of `Metric.symmetricCantorSet`. -/
theorem symmetricCantorSet_def (lam : ℝ) :
    symmetricCantorSet lam =
      Set.range fun ω : ℕ → Bool ↦ ∑' k : ℕ, (if ω k then 1 - lam else 0) * lam ^ k := rfl

/-- For $\lambda \in [0, 1)$, `Metric.symmetricCantorSet lam` is compact. -/
theorem isCompact_symmetricCantorSet {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    IsCompact (symmetricCantorSet lam) :=
  (isCompact_range (continuous_cantorSeries hlam0 hlam1) : IsCompact (Set.range (cantorSeries lam)))

/-- For $\lambda \in [0, 1)$, `Metric.symmetricCantorSet lam` is contained in $[0, 1]$. -/
theorem symmetricCantorSet_subset_Icc {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    symmetricCantorSet lam ⊆ Icc (0 : ℝ) 1 := by
  rintro _ ⟨ω, rfl⟩; exact cantorSeries_mem_Icc hlam0 hlam1 ω

/-- The point $0$ belongs to `Metric.symmetricCantorSet lam` for every $\lambda$. -/
@[simp]
theorem zero_mem_symmetricCantorSet (lam : ℝ) : (0 : ℝ) ∈ symmetricCantorSet lam :=
  ⟨fun _ ↦ false, by simp⟩

/-- `Metric.symmetricCantorSet lam` is always nonempty. -/
theorem nonempty_symmetricCantorSet (lam : ℝ) : (symmetricCantorSet lam).Nonempty :=
  ⟨0, zero_mem_symmetricCantorSet lam⟩

private lemma rpow_log_two_div_log_inv {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    0 < Real.log 2 / Real.log lam⁻¹ ∧ (lam⁻¹) ^ (Real.log 2 / Real.log lam⁻¹) = 2 := by
  have h2_lt : (2 : ℝ) < lam⁻¹ := (lt_inv_comm₀ hlam0 zero_lt_two).mp (by linarith)
  have hloginv_pos : 0 < Real.log lam⁻¹ := Real.log_pos (one_lt_two.trans h2_lt)
  refine ⟨div_pos (Real.log_pos one_lt_two) hloginv_pos, ?_⟩
  rw [Real.rpow_def_of_pos (inv_pos.mpr hlam0), mul_div_cancel₀ _ hloginv_pos.ne',
    Real.exp_log zero_lt_two]

/-- For $0 < \lambda < 1/2$, `Metric.symmetricCantorSet lam` satisfies $(2, s)$-box scaling with
$s = \log 2 / \log \lambda^{-1}$. -/
theorem hasBoxScaling_symmetricCantorSet {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    HasBoxScaling 2
      ⟨Real.log 2 / Real.log lam⁻¹,
        div_nonneg (Real.log_nonneg one_le_two)
          (Real.log_nonneg ((one_le_inv₀ hlam0).mpr (by linarith)))⟩
      (symmetricCantorSet lam) := by
  have hlam1' : lam < 1 := hlam1.trans (by norm_num)
  obtain ⟨hs_pos, hs_pow⟩ := rpow_log_two_div_log_inv hlam0 hlam1
  let s : ℝ≥0 := ⟨Real.log 2 / Real.log lam⁻¹, hs_pos.le⟩
  refine hasBoxScaling_iff.mpr ⟨(isCompact_symmetricCantorSet hlam0.le hlam1').isBounded, ?_⟩
  intro ε hε0 hε1
  have hε_pos : (0 : ℝ) < ε := hε0
  have hex : ∃ n : ℕ, lam ^ n ≤ (ε : ℝ) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1').eventually
      (gt_mem_nhds hε_pos)).exists.imp fun _ h ↦ h.le
  classical
  set n : ℕ := Nat.find hex
  let ext : (Fin n → Bool) → (ℕ → Bool) := fun w k ↦ if hk : k < n then w ⟨k, hk⟩ else false
  let f : (Fin n → Bool) → ℝ := fun w ↦ cantorSeries lam (ext w)
  have hD_cov : IsCover ε (symmetricCantorSet lam) (Set.range f) := by
    rw [isCover_iff_subset_iUnion_closedBall]; rintro _ ⟨ω, rfl⟩
    refine mem_iUnion₂.mpr ⟨f fun i ↦ ω i.val, ⟨fun i ↦ ω i.val, rfl⟩, mem_closedBall.mpr ?_⟩
    refine (cantorSeries_dist_le_of_agree hlam0.le hlam1' fun k hk ↦ ?_).trans (Nat.find_spec hex)
    simp only [ext, show k < n from hk, ↓reduceDIte]
  have hD_card : (Set.range f).encard ≤ ((2 ^ n : ℕ) : ℕ∞) :=
    (Set.image_univ ▸ encard_image_le f univ).trans_eq <| by
      rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
  have hcov_le : (coveringNumber ε (symmetricCantorSet lam) : ℝ≥0∞) ≤ ((2 ^ n : ℕ) : ℝ≥0∞) := by
    simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono
      ((hD_cov.coveringNumber_le_encard (by rintro _ ⟨w, rfl⟩; exact ⟨ext w, rfl⟩)).trans hD_card)
  refine hcov_le.trans ?_
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]; push_cast
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · rw [hn0, pow_zero]; linarith [Real.one_le_rpow ((one_le_inv₀ hε_pos).mpr hε1) s.coe_nonneg]
  · have hlt_prev : (ε : ℝ) < lam ^ (n - 1) :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt hn_pos Nat.zero_lt_one))
    have hinv_le : (lam⁻¹) ^ (n - 1) ≤ (ε : ℝ)⁻¹ := by
      rw [inv_pow]; exact ((inv_lt_inv₀ (pow_pos hlam0 _) hε_pos).mpr hlt_prev).le
    have h2_eq : (2 : ℝ) ^ (n - 1) = ((lam⁻¹) ^ (n - 1)) ^ (s : ℝ) := by
      have hs_coe : (s : ℝ) = Real.log 2 / Real.log lam⁻¹ := rfl
      rw [hs_coe]; conv_lhs => rw [← hs_pow]
      rw [← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul (inv_nonneg.mpr hlam0.le),
        mul_comm (Real.log 2 / Real.log lam⁻¹) _, Real.rpow_mul (inv_nonneg.mpr hlam0.le),
        Real.rpow_natCast]
    have hrpow_le := h2_eq ▸ Real.rpow_le_rpow
      (pow_nonneg (inv_nonneg.mpr hlam0.le) _) hinv_le s.coe_nonneg
    calc (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      _ ≤ 2 * (ε : ℝ)⁻¹ ^ (s : ℝ) := mul_le_mul_of_nonneg_left hrpow_le zero_le_two

private lemma cantorPrefix_succ_shift (lam : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    cantorPrefix lam (n + 1) ω =
      (if ω 0 then 1 - lam else 0) + lam * cantorPrefix lam n (fun k ↦ ω (k + 1)) := by
  dsimp [cantorPrefix]
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [cantorTerm, pow_zero, mul_one, pow_succ']
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- For $0 < \lambda < 1/2$, the Hausdorff dimension of `Metric.symmetricCantorSet lam` equals
$\log 2 / \log \lambda^{-1}$. -/
theorem dimH_symmetricCantorSet {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2) :
    dimH (symmetricCantorSet lam) = ENNReal.ofReal (Real.log 2 / Real.log lam⁻¹) := by
  set s : ℝ := Real.log 2 / Real.log lam⁻¹
  obtain ⟨hs_pos, _⟩ := rpow_log_two_div_log_inv hlam0 hlam1
  have hle : dimH (symmetricCantorSet lam) ≤ ENNReal.ofReal s :=
    (dimH_le_lowerBoxDim _).trans ((lowerBoxDim_le_upperBoxDim _).trans
      ((upperBoxDim_le_of_hasBoxScaling (hasBoxScaling_symmetricCantorSet hlam0 hlam1)).trans_eq
        (ENNReal.ofReal_eq_coe_nnreal hs_pos.le).symm))
  refine le_antisymm hle ?_
  have hlam1' : lam < 1 := hlam1.trans (by norm_num)
  let T : Fin 2 → ℝ → ℝ := fun i u ↦ if i.val = 0 then lam * u else lam * u + (1 - lam)
  have hifs_eq : ∀ (n : ℕ) (α : ℕ → Fin 2) (u : ℝ),
      Dynamics.ifsEval T n α u =
        cantorPrefix lam n (fun k ↦ decide (α k = 1)) + lam ^ n * u := fun n ↦ by
    induction n with
    | zero => intro α u; simp [cantorPrefix]
    | succ n ih =>
      intro α u; rw [Dynamics.ifsEval_succ_left, ih _ u, cantorPrefix_succ_shift]; dsimp [T]
      rcases (by omega : (α 0).val = 0 ∨ (α 0).val = 1) with h0 | h1
      · have heq : α 0 = 0 := Fin.ext h0; simp [heq, pow_succ']; ring
      · have heq : α 0 = 1 := Fin.ext h1; simp [heq, pow_succ']; ring
  rw [← (by rw [Nat.cast_ofNat, neg_div, ← div_neg, ← Real.log_inv] :
    -Real.log (2 : ℕ) / Real.log lam = s)]
  refine Dynamics.le_dimH_of_affine_ifs (N := 2) le_rfl hlam0 hlam1' (T := T)
    (fun i u v ↦ by fin_cases i <;> dsimp [T] <;> ring)
    (fun i ↦ by fin_cases i <;> dsimp [T] <;> linarith)
    (fun i ↦ by fin_cases i <;> dsimp [T] <;> linarith)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Or.inl (by dsimp [T]; linarith)
      · exact Or.inr (by dsimp [T]; linarith)
      · exact absurd rfl hij)
    fun α x hx ↦ ?_
  let ω : ℕ → Bool := fun k ↦ decide (α k = 1)
  have hdist : ∀ n : ℕ, |x - cantorSeries lam ω| ≤ lam ^ n := fun n ↦ by
    have h1 := hx n
    rw [hifs_eq n α 0, hifs_eq n α 1, mul_zero, add_zero, mul_one] at h1
    have hmem := cantorSeries_mem_Icc hlam0.le hlam1' (fun k ↦ ω (k + n))
    rw [cantorSeries_prefix_split hlam0.le hlam1' n ω]
    have hnn := mul_nonneg (pow_nonneg hlam0.le n) hmem.1
    have hle1 := mul_le_of_le_one_right (pow_nonneg hlam0.le n) hmem.2
    exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have heq : x = cantorSeries lam ω := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1')
      (Eventually.of_forall hdist)) (abs_nonneg _)
  exact heq ▸ ⟨ω, rfl⟩

private lemma hasBoxScaling_two_one_Icc_zero_one : HasBoxScaling 2 1 (Icc (0 : ℝ) 1) := by
  refine hasBoxScaling_iff.mpr ⟨isBounded_Icc (0 : ℝ) 1, fun ε hε0 hε1 ↦ ?_⟩
  let n : ℕ := ⌊(1 : ℝ) / ε⌋₊
  let g : ℕ → ℝ := fun j ↦ min 1 ((2 * (j : ℝ) + 1) * ε)
  let S : Finset ℝ := (Finset.range (n + 1)).image g
  have hS_sub : (S : Set ℝ) ⊆ Icc (0 : ℝ) 1 := fun _ hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
    exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hcov : IsCover ε (Icc (0 : ℝ) 1) (S : Set ℝ) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro y hy
    have h2ε_pos : (0 : ℝ) < 2 * ε := by linarith [show (0 : ℝ) < ε from hε0]
    let j : ℕ := min ⌊y / (2 * ε)⌋₊ n
    refine mem_iUnion₂.mpr ⟨g j, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))), ?_⟩
    rw [Real.closedBall_eq_Icc]
    have hleft : (2 * (j : ℝ) + 1) * ε - ε ≤ y := by
      have hj_le := (by exact_mod_cast min_le_left _ _ :
        (j : ℝ) ≤ (⌊y / (2 * ε)⌋₊ : ℝ)).trans (Nat.floor_le (div_nonneg hy.1 h2ε_pos.le))
      linarith [(le_div_iff₀ h2ε_pos).mp hj_le]
    have hub : y ≤ (2 * (j : ℝ) + 1) * ε + ε := by
      rcases le_total ⌊y / (2 * ε)⌋₊ n with hle | hge
      · have hlt := (div_lt_iff₀ h2ε_pos).mp (min_eq_left hle ▸ Nat.lt_floor_add_one _)
        linarith
      · have h1_lt : (1 : ℝ) < ((n : ℝ) + 1) * ε :=
          (div_lt_iff₀ (show (0 : ℝ) < ε from hε0)).mp (Nat.lt_floor_add_one _)
        have hj_eq : j = n := min_eq_right hge
        rw [hj_eq]; linarith [hy.2]
    dsimp only [g]
    refine ⟨by linarith [min_le_right 1 ((2 * (j : ℝ) + 1) * ε)], ?_⟩
    by_cases h1 : 1 ≤ (2 * (j : ℝ) + 1) * ε
    · rw [min_eq_left h1]; linarith [hy.2, ε.coe_nonneg]
    · rw [min_eq_right (not_le.mp h1).le]; exact hub
  have hcov_le : coveringNumber ε (Icc (0 : ℝ) 1) ≤ (n + 1 : ℕ) :=
    (hcov.coveringNumber_le_encard hS_sub).trans <| (Set.encard_coe_eq_coe_finsetCard S).trans_le
      (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range (n + 1))))
  have hreal_le : ((n + 1 : ℕ) : ℝ≥0) ≤ 2 * ε⁻¹ ^ (1 : ℝ) := by
    rw [NNReal.rpow_one, ← NNReal.coe_le_coe]; push_cast
    linarith [(Nat.floor_le (one_div_nonneg.mpr ε.coe_nonneg)).trans_eq (one_div (ε : ℝ)),
      ((one_le_div (NNReal.coe_pos.mpr hε0)).mpr hε1).trans_eq (one_div (ε : ℝ))]
  exact (ENat.toENNReal_mono hcov_le).trans
    ((by simp : (((n + 1 : ℕ) : ℕ∞) : ℝ≥0∞) = ↑((n + 1 : ℕ) : ℝ≥0)).trans_le
      (ENNReal.coe_le_coe.mpr hreal_le))

/-- For every $s \in (0, 1]$, there exists a compact nonempty subset $E \subseteq [0, 1]$ with
$\dim_{\mathrm{H}}(E) = s$ and `Metric.HasBoxScaling 2 ⟨s, hs0.le⟩ E`. -/
theorem exists_compact_subset_Icc_dimH_and_hasBoxScaling {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ E : Set ℝ, IsCompact E ∧ E.Nonempty ∧ E ⊆ Icc (0 : ℝ) 1 ∧
      dimH E = ENNReal.ofReal s ∧ HasBoxScaling 2 ⟨s, hs0.le⟩ E := by
  rcases eq_or_lt_of_le hs1 with rfl | hlt
  · refine ⟨Icc (0 : ℝ) 1, isCompact_Icc, ⟨0, left_mem_Icc.mpr zero_le_one⟩, Subset.rfl, ?_,
      hasBoxScaling_two_one_Icc_zero_one⟩
    have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
      rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one
    rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one, ENNReal.ofReal_one]
  · let lam : ℝ := (2 : ℝ) ^ (-1 / s)
    have hlam0 : 0 < lam := Real.rpow_pos_of_pos zero_lt_two _
    have hlam_lt : lam < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by rw [neg_div]; linarith [one_lt_one_div hs0 hlt])
    have hlam1 : lam < 1 / 2 := hlam_lt.trans_eq (by rw [Real.rpow_neg_one, one_div])
    have hlog_eq : Real.log 2 / Real.log lam⁻¹ = s := by
      have hloginv : Real.log lam⁻¹ = (1 / s) * Real.log 2 := by
        dsimp [lam]; rw [Real.log_inv, Real.log_rpow zero_lt_two]; ring
      rw [hloginv]; field_simp [hs0.ne', (Real.log_pos one_lt_two).ne']
    have hlam1' : lam < 1 := hlam1.trans (by norm_num)
    refine ⟨symmetricCantorSet lam, isCompact_symmetricCantorSet hlam0.le hlam1',
      nonempty_symmetricCantorSet lam, symmetricCantorSet_subset_Icc hlam0.le hlam1', ?_, ?_⟩
    · rw [dimH_symmetricCantorSet hlam0 hlam1, hlog_eq]
    · have hnn : (⟨Real.log 2 / Real.log lam⁻¹,
          div_nonneg (Real.log_nonneg one_le_two)
            (Real.log_nonneg ((one_le_inv₀ hlam0).mpr (by linarith)))⟩ : ℝ≥0) =
          ⟨s, hs0.le⟩ := Nonneg.ext hlog_eq
      exact hnn ▸ hasBoxScaling_symmetricCantorSet hlam0 hlam1

end SymmetricCantorSet

/-! ### Part 2: Lower Box Dimension of `invPowSeq` and Product Bounds -/

section InvPowAndProduct

private lemma invPowSeq_lower_gap {p : ℝ} (hp : 0 < p) (n : ℕ) :
    p * ((n + 2 : ℕ) : ℝ) ^ (-p - 1) ≤
      ((n + 1 : ℕ) : ℝ) ^ (-p) - ((n + 2 : ℕ) : ℝ) ^ (-p) := by
  have ha : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hab : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (n + 1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-p)) _ hab
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha.trans_le hx.1).ne')
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne'))
  have heq : ((n + 1 : ℕ) : ℝ) ^ (-p) - ((n + 2 : ℕ) : ℝ) ^ (-p) = p * c ^ (-p - 1) := by
    rw [show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, div_one] at hslope
    linarith
  exact heq ▸ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith)) hp.le

private lemma natCast_le_packingNumber_invPowSeq {p : ℝ} (hp : 0 < p) {ε : ℝ≥0} (hε : 0 < ε) :
    (⌊(p / (3 * (ε : ℝ))) ^ (1 / (1 + p))⌋₊ : ℕ∞) ≤ packingNumber (2 * ε) (invPowSeq p) := by
  have hε_pos : (0 : ℝ) < ε := hε
  let M : ℕ := ⌊(p / (3 * (ε : ℝ))) ^ (1 / (1 + p))⌋₊
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-p)
  let S : Set ℝ := a '' {n : ℕ | n < M}
  have ha_anti : StrictAnti a := fun m n hmn ↦ Real.rpow_lt_rpow_of_neg
    (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.succ_lt_succ hmn) (by linarith)
  have hS_card : S.encard = M := by
    rw [ha_anti.injective.injOn.encard_image,
      show {n : ℕ | n < M} = (Finset.range M : Set ℕ) by ext; simp,
      encard_coe_eq_coe_finsetCard, Finset.card_range]
  have hS_sep : IsSeparated (2 * ε) S := by
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg a h)
    wlog hlt : m < n generalizing m n
    · rw [edist_comm]
      exact this n hn m hm hne.symm hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
    have hm_lt : m < M := hm; have hn_lt : n < M := hn
    have hM_le := ((by exact_mod_cast (by omega : m + 2 ≤ M) : ((m + 2 : ℕ) : ℝ) ≤ M)).trans
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
    have hrpow : (3 * (ε : ℝ)) / p ≤ ((m + 2 : ℕ) : ℝ) ^ (-p - 1) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.succ_pos (m + 1)))
        hM_le (by linarith : -p - 1 ≤ 0)
      rwa [← Real.rpow_mul (by positivity), show 1 / (1 + p) * (-p - 1) = -1 by field_simp; ring,
        Real.rpow_neg_one, inv_div] at h1
    have hgap : 3 * (ε : ℝ) ≤ a m - a (m + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hrpow hp.le
      rw [mul_div_cancel₀ _ hp.ne'] at hmul; exact hmul.trans (invPowSeq_lower_gap hp m)
    have hdist : 2 * (ε : ℝ) < dist (a m) (a n) := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (ha_anti hlt))]
      linarith [ha_anti.antitone (Nat.succ_le_of_lt hlt)]
    rw [edist_dist, show (2 : ℝ≥0∞) * (ε : ℝ≥0∞) = ENNReal.ofReal (2 * (ε : ℝ)) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hdist)).mpr hdist
  refine hS_card ▸ hS_sep.encard_le_packingNumber ?_
  rintro _ ⟨n, _, rfl⟩; exact mem_invPowSeq.mpr ⟨n, rfl⟩

private lemma tendsto_nat_add_one_inv_rpow {e : ℝ} (he : 0 < e) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ ^ e) atTop (𝓝 0) :=
  by simpa only [Function.comp_def, Real.zero_rpow he.ne', one_div, Nat.cast_add, Nat.cast_one]
    using (Real.continuous_rpow_const he.le).continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma false_of_forall_delta_packingNumber_invPowSeq_le {p C₀ t : ℝ}
    (hp : 0 < p) (hC₀ : 0 ≤ C₀) (ht : t < 1 / (1 + p))
    (hbound : ∀ δ : ℝ≥0, 0 < δ → ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ δ ∧
      (packingNumber (2 * ε) (invPowSeq p) : ℝ≥0∞) ≤ ENNReal.ofReal (C₀ * (ε : ℝ)⁻¹ ^ t)) :
    False := by
  let e₁ : ℝ := 1 / (1 + p); let e₂ : ℝ := e₁ - t
  have he₁ : 0 < e₁ := by positivity
  have he₂ : 0 < e₂ := sub_pos.mpr ht
  let c₀ : ℝ := (p / 3) ^ e₁
  have hg_tend : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ ^ e₁ + C₀ * ((k + 1 : ℕ) : ℝ)⁻¹ ^ e₂)
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (tendsto_nat_add_one_inv_rpow he₁).add ((tendsto_nat_add_one_inv_rpow he₂).const_mul C₀)
  obtain ⟨k, hk⟩ := (hg_tend.eventually (gt_mem_nhds (Real.rpow_pos_of_pos (by positivity) e₁ :
    0 < c₀))).exists
  obtain ⟨ε, hε0, hεδ, hpack⟩ := hbound ((k + 1 : ℕ) : ℝ≥0)⁻¹
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k)))
  have hε_pos : (0 : ℝ) < ε := hε0
  have hε_le : (ε : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by simpa using NNReal.coe_le_coe.mpr hεδ
  let M : ℕ := ⌊(p / (3 * (ε : ℝ))) ^ e₁⌋₊
  have hM_le : (M : ℝ≥0∞) ≤ ENNReal.ofReal (C₀ * (ε : ℝ) ^ (-t)) := by
    have hinv_eq : (ε : ℝ)⁻¹ ^ t = (ε : ℝ) ^ (-t) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hε_pos.le, neg_one_mul]
    exact hinv_eq ▸ (ENat.toENNReal_mono (natCast_le_packingNumber_invPowSeq hp hε0)).trans hpack
  have hM_real : (M : ℝ) ≤ C₀ * (ε : ℝ) ^ (-t) := by
    rw [← ENNReal.ofReal_natCast] at hM_le
    by_cases hCε : C₀ * (ε : ℝ) ^ (-t) ≤ 0
    · have hM0 : (M : ℝ) ≤ 0 := by simpa [ENNReal.ofReal_of_nonpos hCε] using hM_le
      linarith [le_antisymm hM0 (Nat.cast_nonneg M),
        le_antisymm hCε (mul_nonneg hC₀ (Real.rpow_nonneg hε_pos.le _))]
    · exact (ENNReal.ofReal_le_ofReal_iff (not_le.mp hCε).le).mp hM_le
  have hM_gt : c₀ * (ε : ℝ) ^ (-e₁) - 1 < (M : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((p / (3 * (ε : ℝ))) ^ e₁)
    change _ < (M : ℝ) + 1 at hfl
    rw [show p / (3 * (ε : ℝ)) = (p / 3) * (ε : ℝ)⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hε_pos.le),
      Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le] at hfl
    linarith
  have hmul := mul_lt_mul_of_pos_right
    (by linarith : c₀ * (ε : ℝ) ^ (-e₁) < 1 + C₀ * (ε : ℝ) ^ (-t))
    (Real.rpow_pos_of_pos hε_pos e₁)
  rw [mul_assoc, ← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero, mul_one, add_mul,
    one_mul, mul_assoc, ← Real.rpow_add hε_pos, show -t + e₁ = e₂ by dsimp [e₂]; ring] at hmul
  have hge : (ε : ℝ) ^ e₁ + C₀ * (ε : ℝ) ^ e₂ ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ ^ e₁ + C₀ * ((k + 1 : ℕ) : ℝ)⁻¹ ^ e₂ :=
    add_le_add (Real.rpow_le_rpow hε_pos.le hε_le he₁.le)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε_pos.le hε_le he₂.le) hC₀)
  linarith

/-- Exact lower box-counting dimension of `Metric.invPowSeq p` for $p > 0$:
$\underline{\dim}_{\mathrm{B}}(F_p) = \frac{1}{1 + p}$. -/
theorem lowerBoxDim_invPowSeq {p : ℝ} (hp : 0 < p) :
    lowerBoxDim (invPowSeq p) = ENNReal.ofReal (1 / (1 + p)) := by
  refine le_antisymm ((lowerBoxDim_le_upperBoxDim _).trans_eq (upperBoxDim_invPowSeq hp)) ?_
  by_contra! hlt
  obtain ⟨s, hs_lt, C, hC⟩ := exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt
  have hs_real : (s : ℝ) < 1 / (1 + p) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hs_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs_lt
  refine false_of_forall_delta_packingNumber_invPowSeq_le hp C.coe_nonneg hs_real fun δ hδ ↦ ?_
  obtain ⟨ε, hε0, hεδ, hcov⟩ := (hasLowerBoxScaling_iff.mp hC).2 hδ
  refine ⟨ε, hε0, hεδ, (ENat.toENNReal_mono ((packingNumber_two_mul_le_externalCoveringNumber ε
    _).trans (externalCoveringNumber_le_coveringNumber ε _))).trans ?_⟩
  exact hcov.trans_eq (by rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl)

private lemma coveringNumber_pi_le (k : ℕ) (ε : ℝ≥0) (S : Set ℝ) :
    coveringNumber ε (Set.univ.pi fun _ : Fin k ↦ S) ≤ (coveringNumber ε S) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (coveringNumber_le_one_of_ediam_le (ediam_le fun x _ y _ ↦ by
      simp [Subsingleton.elim x y])).trans_eq (pow_zero _).symm
  rcases S.eq_empty_or_nonempty with rfl | _
  · have hem : (Set.univ.pi fun _ : Fin k ↦ (∅ : Set ℝ)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx ⟨0, Nat.pos_of_ne_zero hk0⟩ (mem_univ _)
    rw [hem, coveringNumber_empty, coveringNumber_empty, zero_pow hk0]
  by_cases htop : coveringNumber ε S = ⊤
  · rw [htop, ENat.top_pow hk0]; exact le_top
  obtain ⟨D, hDS, _, hD_cov, hD_card⟩ := exists_set_encard_eq_coveringNumber htop
  let Dk : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ D
  have hDk_sub : Dk ⊆ Set.univ.pi fun _ : Fin k ↦ S := fun _ hx i _ ↦ hDS (hx i (mem_univ i))
  have hDk_cov : IsCover ε (Set.univ.pi fun _ : Fin k ↦ S) Dk := by
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
    intro x hx
    choose d hdD hxd using fun i : Fin k ↦ by
      simpa only [exists_prop] using mem_iUnion₂.mp (hD_cov (hx i (mem_univ i)))
    refine mem_iUnion₂.mpr ⟨d, fun i _ ↦ hdD i, ?_⟩
    rw [mem_closedBall, dist_pi_le_iff ε.coe_nonneg]
    exact fun i ↦ mem_closedBall.mp (hxd i)
  have hDk_card : Dk.encard = (coveringNumber ε S) ^ k := by
    dsimp [Dk]
    rw [Set.encard_pi_eq_prod_encard, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hD_card]
  exact (hDk_cov.coveringNumber_le_encard hDk_sub).trans_eq hDk_card

private lemma pow_packingNumber_le_pi (k : ℕ) (r : ℝ≥0) {S : Set ℝ}
    (hfin : packingNumber r S ≠ ⊤) :
    (packingNumber r S) ^ k ≤ packingNumber r (Set.univ.pi fun _ : Fin k ↦ S) := by
  rcases S.eq_empty_or_nonempty with rfl | _
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [pow_zero] using Order.one_le_iff_pos.mpr
        (packingNumber_pos_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩)
    · rw [packingNumber_empty, zero_pow hk.ne']; exact zero_le
  obtain ⟨P, hPS, _, hP_sep, hP_card⟩ := exists_set_encard_eq_packingNumber hfin
  let Pk : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ P
  have hPk_sep : IsSeparated r Pk := fun x hx y hy hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin k, x i ≠ y i := by
      by_contra h; push Not at h; exact hxy (funext h)
    exact (hP_sep (hx i (mem_univ i)) (hy i (mem_univ i)) hi).trans_le (edist_le_pi_edist x y i)
  have hPk_card : Pk.encard = (packingNumber r S) ^ k := by
    dsimp [Pk]
    rw [Set.encard_pi_eq_prod_encard, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hP_card]
  exact hPk_card ▸ hPk_sep.encard_le_packingNumber fun _ hx i _ ↦ by
    dsimp [Pk] at hx; exact hPS (hx i (mem_univ i))

private lemma biLipschitz_toLp_fin (k : ℕ) :
    BiLipschitzWith 1 ((k : ℝ≥0) ^ (1 / 2 : ℝ))
      (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  ⟨PiLp.antilipschitzWith_toLp 2 _, by
    simpa only [Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] using PiLp.lipschitzWith_toLp 2 (fun _ : Fin k ↦ ℝ)⟩

private lemma upperBoxDim_pi_le_of_hasBoxScaling (k : ℕ) {S : Set ℝ} {C s : ℝ≥0}
    (h : HasBoxScaling C s S) :
    upperBoxDim (Set.univ.pi fun _ : Fin k ↦ S) ≤ ((k : ℝ≥0) * s : ℝ≥0) := by
  obtain ⟨hbdd, hcov⟩ := hasBoxScaling_iff.mp h
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hbdd
  have hpi_bdd : Bornology.IsBounded (Set.univ.pi fun _ : Fin k ↦ S) :=
    Metric.isBounded_iff.mpr ⟨max D 0, fun x hx y hy ↦ (dist_pi_le_iff (le_max_right D 0)).mpr
      fun i ↦ (hD (hx i (mem_univ i)) (hy i (mem_univ i))).trans (le_max_left D 0)⟩
  refine upperBoxDim_le_of_hasBoxScaling (C := C ^ k) (s := (k : ℝ≥0) * s)
    (hasBoxScaling_iff.mpr ⟨hpi_bdd, fun ε hε0 hε1 ↦ ?_⟩)
  have h1 : (coveringNumber ε (Set.univ.pi fun _ : Fin k ↦ S) : ℝ≥0∞) ≤
      ((coveringNumber ε S : ℝ≥0∞)) ^ k := by
    simpa only [ENat.toENNReal_pow] using ENat.toENNReal_mono (coveringNumber_pi_le k ε S)
  refine h1.trans ((pow_left_mono k (hcov hε0 hε1)).trans_eq ?_)
  dsimp only; rw [← ENNReal.coe_pow]; congr 1; ext; push_cast
  rw [mul_pow, ← Real.rpow_natCast ((ε⁻¹ : ℝ) ^ (s : ℝ)),
    ← Real.rpow_mul (inv_nonneg.mpr ε.coe_nonneg), mul_comm (s : ℝ) (k : ℝ)]

end InvPowAndProduct

/-! ### Part 3: Countable Subset of `[0, 1]^k` Converging to `0` with Box Dimension `k` -/

section AccumZeroCube

private noncomputable def dyadicGridStep (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((m + 1) + (m + 1) ^ 2)

private noncomputable def dyadicGridWidth (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (m + 1)

private noncomputable def dyadicGrid1D (m : ℕ) : Set ℝ :=
  (fun j : ℕ ↦ (j : ℝ) * dyadicGridStep m) '' {j : ℕ | j ≤ 2 ^ ((m + 1) ^ 2)}

private noncomputable def accumCubeSet (k : ℕ) : Set (Fin k → ℝ) :=
  ⋃ m : ℕ, Set.univ.pi fun _ : Fin k ↦ dyadicGrid1D m

private lemma dyadicGridStep_pos (m : ℕ) : 0 < dyadicGridStep m := by
  dsimp [dyadicGridStep]; positivity

private lemma dyadicGridStep_strictAnti : StrictAnti dyadicGridStep := fun m n hmn ↦
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
    (by have := Nat.succ_lt_succ hmn; nlinarith)

private lemma dyadicGrid1D_subset_Icc (m : ℕ) :
    dyadicGrid1D m ⊆ Icc (0 : ℝ) (dyadicGridWidth m) := by
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨mul_nonneg (Nat.cast_nonneg j) (dyadicGridStep_pos m).le, ?_⟩
  calc (j : ℝ) * dyadicGridStep m ≤ (2 : ℝ) ^ ((m + 1) ^ 2) * dyadicGridStep m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (dyadicGridStep_pos m).le
    _ = dyadicGridWidth m := by
        dsimp [dyadicGridStep, dyadicGridWidth]; simp only [one_div, inv_pow, pow_add]; field_simp

private lemma dyadicGrid1D_finite (m : ℕ) : (dyadicGrid1D m).Finite := (Set.finite_le_nat _).image _

private lemma accumCubeSet_subset_unitCube (k : ℕ) :
    accumCubeSet k ⊆ Set.univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1 :=
  iUnion_subset fun m _ hx i _ ↦
    ⟨(dyadicGrid1D_subset_Icc m (hx i (mem_univ i))).1,
      (dyadicGrid1D_subset_Icc m (hx i (mem_univ i))).2.trans
        (pow_le_one₀ (by norm_num) (by norm_num))⟩

private lemma accumCubeSet_sdiff_ball_finite (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (accumCubeSet k \ Metric.ball 0 ε).Finite := by
  have htend : Tendsto dyadicGridWidth atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  have hsub : accumCubeSet k \ Metric.ball 0 ε ⊆
      ⋃ m ∈ Finset.range M, Set.univ.pi fun _ : Fin k ↦ dyadicGrid1D m := by
    rintro x ⟨hx, hnot⟩; rcases mem_iUnion.mp hx with ⟨m, hm⟩
    by_cases hmM : m < M
    · exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmM, hm⟩
    · have hdist_le : dist x 0 ≤ dyadicGridWidth m :=
        (dist_pi_le_iff (by dsimp [dyadicGridWidth]; positivity)).mpr fun i ↦ by
          have hmem := dyadicGrid1D_subset_Icc m (hm i (mem_univ i))
          simpa [Real.dist_eq, abs_of_nonneg hmem.1] using hmem.2
      exact absurd (mem_ball.mpr ((hdist_le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.add_le_add_right (not_lt.mp hmM) 1))).trans_lt hM)) hnot
  exact ((Finset.finite_toSet _).biUnion fun m _ ↦
    Set.Finite.pi fun _ ↦ dyadicGrid1D_finite m).subset hsub

private lemma enum_countable_infinite {X : Type*} {S : Set X}
    (hcnt : S.Countable) (hinf : S.Infinite) :
    ∃ v : ℕ → X, Function.Injective v ∧ Set.range v = S := by
  have := hcnt.to_subtype; have := hinf.to_subtype
  obtain ⟨d⟩ := _root_.nonempty_denumerable S; let e : ℕ ≃ S := (Denumerable.eqv S).symm
  exact ⟨fun n ↦ (e n : X), Subtype.val_injective.comp e.injective,
    Set.ext fun x ↦ ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩

private lemma exists_bracket_dyadicGridStep {r : ℝ} (hr0 : 0 < r) (hr_lt : r < dyadicGridStep 0) :
    ∃ m : ℕ, dyadicGridStep (m + 1) ≤ r ∧ r < dyadicGridStep m := by
  classical
  have htend : Tendsto dyadicGridStep atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ (dyadicGridStep_pos m).le)
      (fun m ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hex : ∃ n : ℕ, dyadicGridStep n ≤ r :=
    (htend.eventually (gt_mem_nhds hr0)).exists.imp fun _ h ↦ h.le
  set n := Nat.find hex
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hle := Nat.find_spec hex; change dyadicGridStep n ≤ r at hle
    rw [Nat.le_zero.mp hn0] at hle; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hle := Nat.find_spec hex; change dyadicGridStep n ≤ r at hle
  have hm' : m + 1 = n := hm.symm
  exact ⟨m, hm' ▸ hle, not_le.mp (Nat.find_min hex (by omega))⟩

private lemma nat_abs_sub_ge_one {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with h12 | h21
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h12
    rw [abs_sub_comm, abs_of_nonneg] <;> linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h21
    rw [abs_of_nonneg] <;> linarith

private lemma toLp_range_boxDim_eq {k : ℕ} {S : Set (Fin k → ℝ)} {v : ℕ → Fin k → ℝ} {d : ℝ≥0∞}
    (hv_range : Set.range v = S) (hlo : d ≤ lowerBoxDim S) (hup : upperBoxDim S ≤ d) :
    lowerBoxDim (Set.range fun n ↦ WithLp.toLp 2 (v n)) = d ∧
      upperBoxDim (Set.range fun n ↦ WithLp.toLp 2 (v n)) = d := by
  have hbi := (biLipschitz_toLp_fin k).biLipschitzOnWith (s := S)
  have hrange_eq : Set.range (fun n ↦ WithLp.toLp 2 (v n)) = WithLp.toLp 2 '' S := by
    change Set.range (WithLp.toLp 2 ∘ v) = WithLp.toLp 2 '' S
    rw [Set.range_comp, hv_range]
  exact ⟨hrange_eq ▸ hbi.lowerBoxDim_image ▸
      le_antisymm ((lowerBoxDim_le_upperBoxDim _).trans hup) hlo,
    hrange_eq ▸ hbi.upperBoxDim_image ▸
      le_antisymm hup (hlo.trans (lowerBoxDim_le_upperBoxDim _))⟩

private lemma dyadicGrid_coveringNumber_lower_bound {k m : ℕ} {r : ℝ≥0}
    (hm_le : dyadicGridStep (m + 1) ≤ 4 * (r : ℝ)) :
    let q : ℕ := ⌊4 * (r : ℝ) / dyadicGridStep (m + 1)⌋₊ + 1
    let M : ℕ := ⌊dyadicGridWidth (m + 1) / ((q : ℝ) * dyadicGridStep (m + 1))⌋₊ + 1
    (q : ℝ) * dyadicGridStep (m + 1) ≤ 8 * (r : ℝ) ∧
      ((M ^ k : ℕ) : ℕ∞) ≤ coveringNumber r (accumCubeSet k) := by
  intro q M
  have hds_pos : 0 < dyadicGridStep (m + 1) := dyadicGridStep_pos (m + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hqh_pos : 0 < (q : ℝ) * dyadicGridStep (m + 1) := mul_pos hq_pos hds_pos
  have hqh_le : (q : ℝ) * dyadicGridStep (m + 1) ≤ 8 * (r : ℝ) := by
    have h1_le : 1 ≤ 4 * (r : ℝ) / dyadicGridStep (m + 1) := (one_le_div hds_pos).mpr hm_le
    have hfl := Nat.floor_le (div_nonneg (mul_nonneg zero_le_four r.coe_nonneg) hds_pos.le)
    have hfl_le : (q : ℝ) ≤ 2 * (4 * (r : ℝ) / dyadicGridStep (m + 1)) := by
      dsimp [q]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_right hfl_le hds_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hds_pos.ne'] at hmul; linarith
  refine ⟨hqh_le, ?_⟩
  have hW_pos : 0 < dyadicGridWidth (m + 1) := by dsimp [dyadicGridWidth]; positivity
  let coord : Fin M → ℝ := fun t ↦ ((q * (t : ℕ) : ℕ) : ℝ) * dyadicGridStep (m + 1)
  let G : Set (Fin k → ℝ) := Set.range fun t : Fin k → Fin M ↦ fun i ↦ coord (t i)
  have hG_sub : G ⊆ accumCubeSet k := by
    rintro _ ⟨t, rfl⟩
    refine mem_iUnion.mpr ⟨m + 1, fun i _ ↦ ⟨q * (t i : ℕ), ?_, rfl⟩⟩
    have ht_le := (by exact_mod_cast Nat.le_pred_of_lt (t i).isLt :
      ((t i : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ)).trans
      (by simpa [M] using Nat.floor_le (div_nonneg hW_pos.le hqh_pos.le))
    have hle_real : ((q * (t i : ℕ) : ℕ) : ℝ) * dyadicGridStep (m + 1) ≤
        ((2 ^ ((m + 1 + 1) ^ 2) : ℕ) : ℝ) * dyadicGridStep (m + 1) :=
      calc ((q * (t i : ℕ) : ℕ) : ℝ) * dyadicGridStep (m + 1)
          = ((t i : ℕ) : ℝ) * ((q : ℝ) * dyadicGridStep (m + 1)) := by push_cast; ring
        _ ≤ dyadicGridWidth (m + 1) :=
            (mul_le_mul_of_nonneg_right ht_le hqh_pos.le).trans_eq (div_mul_cancel₀ _ hqh_pos.ne')
        _ = ((2 ^ ((m + 1 + 1) ^ 2) : ℕ) : ℝ) * dyadicGridStep (m + 1) := by
            dsimp [dyadicGridWidth, dyadicGridStep]; push_cast
            simp only [one_div, inv_pow, pow_add]; field_simp
    exact_mod_cast le_of_mul_le_mul_right hle_real hds_pos
  have hcoord_inj : Function.Injective coord := fun t₁ t₂ h ↦ Fin.ext <| Nat.cast_injective <|
    mul_left_cancel₀ hq_pos.ne'
      (by have h1 := mul_right_cancel₀ hds_pos.ne' h; push_cast at h1; exact h1)
  have hG_card : G.encard = ((M ^ k : ℕ) : ℕ∞) := by
    have hmap_inj : Function.Injective (fun t : Fin k → Fin M ↦ fun i ↦ coord (t i)) :=
      fun t₁ t₂ heq ↦ funext fun i ↦ hcoord_inj (congrFun heq i)
    simp only [G, hmap_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fun,
      Fintype.card_fin]
  have hG_sep : IsSeparated (2 * r) G := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
    obtain ⟨i, hi⟩ : ∃ i : Fin k, t₁ i ≠ t₂ i := by
      by_contra h; push Not at h; exact hne (funext fun i ↦ congrArg coord (h i))
    have hqh_gt : 4 * (r : ℝ) < (q : ℝ) * dyadicGridStep (m + 1) :=
      (show (q : ℝ) = ↑⌊4 * (r : ℝ) / dyadicGridStep (m + 1)⌋₊ + 1 by dsimp [q]; push_cast; rfl) ▸
        (div_lt_iff₀ hds_pos).mp (Nat.lt_floor_add_one _)
    have hdist_i : 2 * (r : ℝ) < dist (coord (t₁ i)) (coord (t₂ i)) := by
      have hcalc : dist (coord (t₁ i)) (coord (t₂ i)) =
          ((q : ℝ) * dyadicGridStep (m + 1)) * |((t₁ i : ℕ) : ℝ) - ((t₂ i : ℕ) : ℝ)| := by
        dsimp [coord]; rw [Real.dist_eq]; push_cast
        rw [show (q : ℝ) * (t₁ i : ℝ) * dyadicGridStep (m + 1) -
            (q : ℝ) * (t₂ i : ℝ) * dyadicGridStep (m + 1) =
            ((q : ℝ) * dyadicGridStep (m + 1)) * ((t₁ i : ℝ) - (t₂ i : ℝ)) by ring,
          abs_mul, abs_of_pos hqh_pos]
      rw [hcalc]; linarith [mul_le_mul_of_nonneg_left
        (nat_abs_sub_ge_one (fun h ↦ hi (Fin.ext h))) hqh_pos.le]
    have h2r_lt : ((2 * r : ℝ≥0) : ℝ≥0∞) < edist (coord (t₁ i)) (coord (t₂ i)) := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hdist_i)).mpr hdist_i
    exact h2r_lt.trans_le (edist_le_pi_edist (fun j ↦ coord (t₁ j)) (fun j ↦ coord (t₂ j)) i)
  exact hG_card ▸ (hG_sep.encard_le_packingNumber hG_sub).trans
    ((packingNumber_two_mul_le_externalCoveringNumber r _).trans
      (externalCoveringNumber_le_coveringNumber r _))

private lemma k_le_lowerBoxDim_accumCubeSet {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ≥0∞) ≤ lowerBoxDim (accumCubeSet k) := by
  -- Step 1: Assume lower box scaling with exponent `s < k` and pick a sufficiently small scale `r`.
  by_contra! hlt
  obtain ⟨s, hs_lt, C, hC⟩ := exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt
  have hs_real : (s : ℝ) < (k : ℝ) := by exact_mod_cast hs_lt
  let ε₀ : ℝ := ((k : ℝ) - (s : ℝ)) / (2 * (k : ℝ))
  have hε₀_pos : 0 < ε₀ := div_pos (sub_pos.mpr hs_real) (by positivity)
  let M₀ : ℕ := ⌈2 / ε₀⌉₊
  let A₀ : ℝ := ((4 : ℝ) ^ ε₀ / 8) ^ k
  let e_rem : ℝ := ((k : ℝ) - (s : ℝ)) / 2
  have he_rem_pos : 0 < e_rem := by dsimp [e_rem]; linarith
  have hpow_tend : Tendsto (fun j : ℕ ↦ (C : ℝ) * ((j + 1 : ℕ) : ℝ)⁻¹ ^ e_rem) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nat_add_one_inv_rpow he_rem_pos).const_mul (C : ℝ)
  obtain ⟨j, hj⟩ := (hpow_tend.eventually (gt_mem_nhds (by positivity : 0 < A₀))).exists
  let δ_real : ℝ := min (dyadicGridStep M₀ / 8) (((j + 1 : ℕ) : ℝ)⁻¹)
  have hδ_pos : 0 < δ_real := lt_min (by positivity [dyadicGridStep_pos M₀]) (by positivity)
  obtain ⟨r, hr0, hrδ, hcov⟩ := (hasLowerBoxScaling_iff.mp hC).2
    (show (0 : ℝ≥0) < ⟨δ_real, hδ_pos.le⟩ from hδ_pos)
  have hr_pos : (0 : ℝ) < r := hr0
  -- Step 2: Bracket `4 * r` between consecutive dyadic steps and build a separated subgrid.
  have h4r_lt_M₀ : 4 * (r : ℝ) < dyadicGridStep M₀ := by
    linarith [(NNReal.coe_le_coe.mpr hrδ).trans (min_le_left _ _), dyadicGridStep_pos M₀]
  have h4r_lt_0 : 4 * (r : ℝ) < dyadicGridStep 0 :=
    if h0 : M₀ = 0 then h0 ▸ h4r_lt_M₀
    else h4r_lt_M₀.trans (dyadicGridStep_strictAnti (Nat.pos_of_ne_zero h0))
  obtain ⟨m, hm_le, hm_lt⟩ := exists_bracket_dyadicGridStep (by positivity) h4r_lt_0
  have hM₀_le_m : M₀ ≤ m := by
    by_contra! hm_lt_M₀; linarith [dyadicGridStep_strictAnti.antitone hm_lt_M₀]
  obtain ⟨hqh_le, hcov_ge⟩ := dyadicGrid_coveringNumber_lower_bound (k := k) hm_le
  set q : ℕ := ⌊4 * (r : ℝ) / dyadicGridStep (m + 1)⌋₊ + 1
  set M : ℕ := ⌊dyadicGridWidth (m + 1) / ((q : ℝ) * dyadicGridStep (m + 1))⌋₊ + 1
  have hMk_le : ((M ^ k : ℕ) : ℝ≥0∞) ≤ ↑(C * r⁻¹ ^ (s : ℝ)) :=
    (by simpa using ENat.toENNReal_mono hcov_ge : ((M ^ k : ℕ) : ℝ≥0∞) ≤ _).trans hcov
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hMk_le; push_cast at hMk_le
  -- Step 3: Compare the subgrid lower bound `A₀ * r^(k(ε₀ - 1))` against `C * r^(-s)`.
  have hW_pos : 0 < dyadicGridWidth (m + 1) := by dsimp [dyadicGridWidth]; positivity
  have hqh_pos : 0 < (q : ℝ) * dyadicGridStep (m + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (dyadicGridStep_pos (m + 1))
  have hW_ge : (4 * (r : ℝ)) ^ ε₀ ≤ dyadicGridWidth (m + 1) := by
    refine (Real.rpow_le_rpow (by positivity) hm_lt.le hε₀_pos.le).trans ?_
    dsimp [dyadicGridStep, dyadicGridWidth]
    rw [← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_natCast (1 / 2 : ℝ),
      ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    have h2ε : 2 ≤ ε₀ * (m + 1 : ℝ) := (div_le_iff₀' hε₀_pos).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast hM₀_le_m.trans (Nat.le_succ m)))
    have hmul := mul_le_mul_of_nonneg_right h2ε (show (0 : ℝ) ≤ m + 1 by positivity)
    push_cast; nlinarith
  have hM_lb : ((4 : ℝ) ^ ε₀ / 8) * (r : ℝ) ^ (ε₀ - 1) ≤ (M : ℝ) := by
    have hfl : dyadicGridWidth (m + 1) / ((q : ℝ) * dyadicGridStep (m + 1)) < (M : ℝ) := by
      dsimp [M]; push_cast; exact Nat.lt_floor_add_one _
    calc ((4 : ℝ) ^ ε₀ / 8) * (r : ℝ) ^ (ε₀ - 1)
        = (4 * (r : ℝ)) ^ ε₀ / (8 * (r : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, Real.rpow_sub hr_pos, Real.rpow_one]; ring
      _ ≤ dyadicGridWidth (m + 1) / (8 * (r : ℝ)) :=
          div_le_div_of_nonneg_right hW_ge (by positivity)
      _ ≤ dyadicGridWidth (m + 1) / ((q : ℝ) * dyadicGridStep (m + 1)) :=
          div_le_div_of_nonneg_left hW_pos.le hqh_pos hqh_le
      _ ≤ (M : ℝ) := hfl.le
  have hMk_lb : A₀ * (r : ℝ) ^ ((k : ℝ) * (ε₀ - 1)) ≤ (M : ℝ) ^ k := by
    have hpow := pow_le_pow_left₀ (by positivity) hM_lb k
    rwa [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (ε₀ - 1)),
      ← Real.rpow_mul hr_pos.le, mul_comm (ε₀ - 1) (k : ℝ)] at hpow
  have hcomb : A₀ * (r : ℝ) ^ ((k : ℝ) * (ε₀ - 1)) ≤ (C : ℝ) * (r : ℝ) ^ (-(s : ℝ)) :=
    hMk_lb.trans (hMk_le.trans_eq (by rw [Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]))
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (Real.rpow_pos_of_pos hr_pos ((k : ℝ) * (1 - ε₀))).le
  rw [mul_assoc, ← Real.rpow_add hr_pos,
    show (k : ℝ) * (ε₀ - 1) + (k : ℝ) * (1 - ε₀) = 0 by ring, Real.rpow_zero, mul_one,
    mul_assoc, ← Real.rpow_add hr_pos,
    show -(s : ℝ) + (k : ℝ) * (1 - ε₀) = e_rem by dsimp [ε₀, e_rem]; field_simp; ring] at hmul
  linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le
    ((NNReal.coe_le_coe.mpr hrδ).trans (min_le_right _ _)) he_rem_pos.le) C.coe_nonneg]

/-- For every $k \ge 1$, there exists an injective sequence $u : \mathbb{N} \to
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;k)$ in $[0, 1]^k$ converging to $0$ whose
lower and upper box-counting dimensions both equal $k$. -/
theorem exists_countable_subset_unitCube_tendsto_zero_boxDim_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin k),
      Function.Injective u ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ n i, u n i ∈ Icc (0 : ℝ) 1) ∧
      lowerBoxDim (Set.range u) = k ∧ upperBoxDim (Set.range u) = k := by
  have hcnt : (accumCubeSet k).Countable :=
    Set.countable_iUnion fun m ↦ (Set.Finite.pi fun _ ↦ dyadicGrid1D_finite m).countable
  have hinf : (accumCubeSet k).Infinite := by
    let f : ℕ → Fin k → ℝ := fun m _ ↦ dyadicGridStep m
    refine Set.infinite_of_injective_forall_mem (f := f) (fun m n h ↦
        dyadicGridStep_strictAnti.injective (congrFun h ⟨0, hk⟩)) fun m ↦
      mem_iUnion.mpr ⟨m, fun i _ ↦ ⟨1, Nat.one_le_pow _ _ (by norm_num), by simp [f]⟩⟩
  obtain ⟨v, hv_inj, hv_range⟩ := enum_countable_infinite hcnt hinf
  have hv_tendsto : Tendsto v atTop (𝓝 (0 : Fin k → ℝ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := ((accumCubeSet_sdiff_ball_finite k hε).preimage hv_inj.injOn).bddAbove
    refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
    by_contra hnot; exact absurd (hN₀ ⟨hv_range ▸ mem_range_self n, hnot⟩) (by omega)
  have hupper : upperBoxDim (accumCubeSet k) ≤ (k : ℝ≥0∞) := by
    simpa only [mul_one, ENNReal.coe_natCast] using
      (upperBoxDim_mono (accumCubeSet_subset_unitCube k)).trans
        (upperBoxDim_pi_le_of_hasBoxScaling k hasBoxScaling_two_one_Icc_zero_one)
  have hdim := toLp_range_boxDim_eq hv_range (k_le_lowerBoxDim_accumCubeSet hk) hupper
  have hc : Continuous (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
    PiLp.continuous_toLp 2 _
  refine ⟨fun n ↦ WithLp.toLp 2 (v n), (WithLp.equiv 2 (Fin k → ℝ)).symm.injective.comp hv_inj,
    (hc.tendsto 0).comp hv_tendsto,
    fun n i ↦ accumCubeSet_subset_unitCube k (hv_range ▸ mem_range_self n) i (mem_univ i),
    hdim.1, hdim.2⟩

end AccumZeroCube

/-! ### Part 4: Countable Subsets of `[0, 1]^k` Realizing Every Dimension `α ∈ (0, k]` -/

section FullRealization

private lemma packingNumber_invPowSeq_ne_top {p : ℝ} (hp : 0 < p) {ε : ℝ≥0} (hε0 : 0 < ε) :
    packingNumber (2 * ε) (invPowSeq p) ≠ ⊤ := by
  have h1 : packingNumber (2 * ε) (invPowSeq p) ≤ coveringNumber ε (Icc (0 : ℝ) 1) :=
    (packingNumber_two_mul_le_externalCoveringNumber ε _).trans
      ((externalCoveringNumber_mono_set (invPowSeq_subset_Icc_zero_one hp)).trans
        (externalCoveringNumber_le_coveringNumber ε _))
  by_cases hε1 : ε ≤ 1
  · have hc := (hasBoxScaling_iff.mp hasBoxScaling_two_one_Icc_zero_one).2 hε0 hε1
    have ht : coveringNumber ε (Icc (0 : ℝ) 1) ≠ ⊤ := fun htop ↦ by
      rw [htop, ENat.toENNReal_top] at hc; exact ENNReal.coe_ne_top (top_le_iff.mp hc)
    exact (h1.trans_lt ht.lt_top).ne
  · have hed : ediam (Icc (0 : ℝ) 1) ≤ ε := by
      rw [Real.ediam_Icc, sub_zero, ENNReal.ofReal_one]
      exact le_of_lt (by simpa using not_le.mp hε1)
    exact (h1.trans_lt ((coveringNumber_le_one_of_ediam_le hed).trans_lt (by simp))).ne

/-- For every $k \ge 1$ and $\alpha \in (0, k]$, there exists an injective sequence
$u : \mathbb{N} \to \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;k)$ in $[0, 1]^k$ whose
lower and upper box-counting dimensions both equal $\alpha$. -/
theorem exists_countable_subset_unitCube_boxDim_eq {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hαk : α ≤ k) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin k),
      Function.Injective u ∧ (∀ n i, u n i ∈ Icc (0 : ℝ) 1) ∧
      lowerBoxDim (Set.range u) = ENNReal.ofReal α ∧
      upperBoxDim (Set.range u) = ENNReal.ofReal α := by
  rcases eq_or_lt_of_le hαk with rfl | hlt
  · obtain ⟨u, hinj, _, hmem, hlo, hup⟩ :=
      exists_countable_subset_unitCube_tendsto_zero_boxDim_eq k hk
    exact ⟨u, hinj, hmem, by simpa using hlo, by simpa using hup⟩
  · -- Step 1: Enumerate the `k`-fold product `Sk = (invPowSeq p)^k` with `1 / (1 + p) = α / k`.
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    let p : ℝ := (k : ℝ) / α - 1
    have hp : 0 < p := sub_pos.mpr ((one_lt_div hα0).mpr hlt)
    have hinv_p : 1 / (1 + p) = α / (k : ℝ) := by
      rw [show 1 + p = (k : ℝ) / α by dsimp [p]; ring, one_div_div]
    let Sk : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ invPowSeq p
    have hSk_cnt : Sk.Countable := by
      have : Countable (invPowSeq p) := (Set.countable_range _).to_subtype
      let g : (Fin k → invPowSeq p) → (Fin k → ℝ) := fun f i ↦ (f i : ℝ)
      exact (Set.ext fun x ↦ ⟨fun hx ↦ ⟨fun i ↦ ⟨x i, hx i (mem_univ i)⟩, rfl⟩,
        fun ⟨f, hf⟩ i _ ↦ hf ▸ (f i).property⟩ : Sk = Set.range g) ▸ Set.countable_range g
    have hSk_inf : Sk.Infinite := by
      have ha : StrictAnti fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-p) := fun a b hab ↦
        Real.rpow_lt_rpow_of_neg (Nat.cast_pos.mpr (Nat.succ_pos a))
          (by exact_mod_cast Nat.succ_lt_succ hab) (by linarith)
      exact Set.infinite_of_injective_forall_mem (fun m n h ↦ ha.injective (congrFun h ⟨0, hk⟩))
        fun n _ _ ↦ mem_invPowSeq.mpr ⟨n, rfl⟩
    obtain ⟨v, hv_inj, hv_range⟩ := enum_countable_infinite hSk_cnt hSk_inf
    -- Step 2: Prove `upperBoxDim Sk ≤ α` via product box scaling.
    have hupper_Sk : upperBoxDim Sk ≤ ENNReal.ofReal α := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hlt_inv : upperBoxDim (invPowSeq p) < ENNReal.ofReal (α / k + (ε : ℝ) / k) := by
        rw [upperBoxDim_invPowSeq hp, hinv_p]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (lt_add_of_pos_right _ (div_pos hε hk_pos))
      obtain ⟨s, hs_lt, C, hC⟩ := exists_hasBoxScaling_of_upperBoxDim_lt hlt_inv
      have hs_real : (s : ℝ) < α / (k : ℝ) + (ε : ℝ) / (k : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal] at hs_lt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hs_lt
      have hmul := mul_lt_mul_of_pos_left hs_real hk_pos
      rw [mul_add, mul_div_cancel₀ _ hk_pos.ne', mul_div_cancel₀ _ hk_pos.ne'] at hmul
      refine (upperBoxDim_pi_le_of_hasBoxScaling k hC).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_natCast,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hα0.le ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hmul.le
    -- Step 3: Prove `α ≤ lowerBoxDim Sk` by reducing to the 1D packing lower bound.
    have hlower_Sk : ENNReal.ofReal α ≤ lowerBoxDim Sk := by
      by_contra! hlt_lo
      obtain ⟨s, hs_lt, C, hC⟩ := exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt_lo
      have hs_real : (s : ℝ) < α := by
        rw [← ENNReal.ofReal_coe_nnreal] at hs_lt; exact (ENNReal.ofReal_lt_ofReal_iff hα0).mp hs_lt
      refine false_of_forall_delta_packingNumber_invPowSeq_le hp (by positivity :
          0 ≤ (C : ℝ) ^ (1 / (k : ℝ))) (hinv_p ▸ div_lt_div_of_pos_right hs_real hk_pos)
        fun δ hδ ↦ ?_
      obtain ⟨ε, hε0, hεδ, hcov⟩ := (hasLowerBoxScaling_iff.mp hC).2 hδ
      have hpack_fin : packingNumber (2 * ε) (invPowSeq p) ≠ ⊤ :=
        packingNumber_invPowSeq_ne_top hp hε0
      have hpow_le : ((packingNumber (2 * ε) (invPowSeq p) : ℕ∞) : ℝ≥0∞) ^ k ≤
          ↑(C * ε⁻¹ ^ (s : ℝ)) :=
        ((ENat.toENNReal_pow _ k).symm.trans_le (ENat.toENNReal_mono
          ((pow_packingNumber_le_pi k (2 * ε) hpack_fin).trans
            ((packingNumber_two_mul_le_externalCoveringNumber ε Sk).trans
              (externalCoveringNumber_le_coveringNumber ε Sk))))).trans hcov
      refine ⟨ε, hε0, hεδ, ?_⟩
      obtain ⟨N, hN_eq⟩ := ENat.ne_top_iff_exists.mp hpack_fin
      rw [← hN_eq] at hpow_le ⊢
      have hpow_real : ((N : ℝ) ^ k) ≤ (C : ℝ) * (ε : ℝ)⁻¹ ^ (s : ℝ) := by
        rw [ENat.toENNReal_coe, ← ENNReal.coe_natCast, ← ENNReal.coe_pow,
          ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hpow_le
        simpa using hpow_le
      have hroot := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg N) k) hpow_real
        (by positivity : 0 ≤ 1 / (k : ℝ))
      rw [← Real.rpow_natCast (N : ℝ), ← Real.rpow_mul (Nat.cast_nonneg N),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one,
        Real.mul_rpow C.coe_nonneg (Real.rpow_nonneg (inv_nonneg.mpr ε.coe_nonneg) _),
        ← Real.rpow_mul (inv_nonneg.mpr ε.coe_nonneg), mul_one_div] at hroot
      simpa only [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hroot
    have hdim := toLp_range_boxDim_eq hv_range hlower_Sk hupper_Sk
    refine ⟨fun n ↦ WithLp.toLp 2 (v n), (WithLp.equiv 2 (Fin k → ℝ)).symm.injective.comp hv_inj,
      fun n i ↦ invPowSeq_subset_Icc_zero_one hp ((hv_range ▸ mem_range_self n) i (mem_univ i)),
      hdim.1, hdim.2⟩

end FullRealization

end Metric

end
