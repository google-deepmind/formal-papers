module

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Gaussian Multiple Access Channel Polymatroid Capacity Region

This module develops the polymatroid capacity region of a $K$-user additive white Gaussian noise
multiple access channel (AWGN-MAC) over a finite user index type `ι` with signal-to-noise ratio
weights $w_i = P_i h_i / \sigma_0^2 \ge 0$:

- **Polymatroid capacity set function**: `macCapacity w J = Real.log (1 + ∑ i ∈ J, w i)` and its
  symmetric specialization `symmMacCapacity m snr J = Real.log (1 + J.card * snr)`, establishing
  nonnegativity, `IsPolymatroidRank`, strict submodularity under positive weights, and antitonicity
  of normalized per-user capacities `symmMacCapacity m snr J / J.card`.
- **Capacity region geometry**: `macCapacityRegion w` (nonnegativity plus all subset sum bounds),
  downward closure, nonemptiness, convexity, closedness, coordinate upper bounds, and compactness in
  both `ι → ℝ` and `PiLp 2 (fun _ : ι ↦ ℝ)`.
- **Maximal face and interference-as-noise rate bounds**: `macMaximalFace w`,
  `macInterferenceRate w Ω i`, and `symmMacInterferenceRate m snr`, proving that every point on the
  maximal face satisfies $\alpha_i \ge r_{i, \Omega}$, that the interference-rate lower-bound
  simplex coincides with `macMaximalFace w` when $|\iota| \le 2$, and that for $|\iota| \ge 3$ with
  positive weights it strictly overshoots `macCapacityRegion w`.
- **Polymatroid tight-set union closure and greedy completion**: tight-set closure under
  finite unions (`sum_union_eq_macCapacity_of_tight`), strict unilateral rate-increase slack
  whenever $\sum_i \alpha_i < C(\Omega)$
  (`exists_update_add_mem_macCapacityRegion_of_sum_lt`), coordinatewise monotone completion to
  the maximal face (`exists_le_mem_macMaximalFace`), and exact slice upper bounds
  (`macSliceUpper`) characterizing unilateral feasibility.
- **Three-user matrix representation**: explicit $7 \times 3$ constraint matrix
  `threeUserMacMatrix`, equivalence with `macCapacityRegion`, and computation of the $-2$
  determinant of rows $\{3, 4, 5\}$ showing failure of total unimodularity for $m = 3$.

## Main definitions

- `PaperLib.InformationTheory.macCapacity`, `PaperLib.InformationTheory.symmMacCapacity`:
  Gaussian MAC coalition sum-rate capacity set functions.
- `PaperLib.InformationTheory.macCapacityRegion`, `PaperLib.InformationTheory.macMaximalFace`:
  polymatroid capacity region and its maximal sum-rate face.
- `PaperLib.InformationTheory.macInterferenceRate`,
  `PaperLib.InformationTheory.symmMacInterferenceRate`, `PaperLib.InformationTheory.macSliceUpper`:
  interference-as-noise guaranteed rates and unilateral feasibility upper bounds.
- `PaperLib.InformationTheory.threeUserMacMatrix`, `PaperLib.InformationTheory.threeUserMacRhs`:
  three-user constraint matrix and right-hand side vector.

## Main results

- `PaperLib.InformationTheory.isPolymatroidRank_macCapacity`,
  `PaperLib.InformationTheory.macCapacity_union_add_inter_lt`,
  `PaperLib.InformationTheory.symmMacCapacity_div_card_anti`: polymatroid rank property, strict
  submodularity, and per-user capacity antitonicity.
- `PaperLib.InformationTheory.convex_macCapacityRegion`,
  `PaperLib.InformationTheory.isClosed_macCapacityRegion`,
  `PaperLib.InformationTheory.isCompact_macCapacityRegion`,
  `PaperLib.InformationTheory.isCompact_piLp_macCapacityRegion`,
  `PaperLib.InformationTheory.isCompact_macMaximalFace`: convexity, closedness, and compactness of
  the capacity region and maximal face.
- `PaperLib.InformationTheory.macMaximalFace_eq_box_of_card_le_two`,
  `PaperLib.InformationTheory.exists_not_mem_macCapacityRegion_of_interferenceRate`:
  interference-rate characterization for $|\iota| \le 2$ and overshoot for $|\iota| \ge 3$.
- `PaperLib.InformationTheory.sum_union_eq_macCapacity_of_tight`,
  `PaperLib.InformationTheory.exists_update_add_mem_macCapacityRegion_of_sum_lt`,
  `PaperLib.InformationTheory.update_mem_macCapacityRegion_iff`,
  `PaperLib.InformationTheory.exists_le_mem_macMaximalFace`: tight-set union closure, unilateral
  slack and slice bounds, and greedy completion to the maximal face.
- `PaperLib.InformationTheory.mem_macCapacityRegion_fin_three_iff`,
  `PaperLib.InformationTheory.threeUserMacMatrix_submatrix_det_eq_neg_two`: three-user constraint
  matrix equivalence and $-2$ minor witness.

## References

- D. N. C. Tse and S. V. Hanly, *Multiaccess fading channels. I: Polymatroid structure, optimal
  resource allocation and throughput capacities*, IEEE Trans. Inform. Theory 44(7):2796–2815,
  1998, doi:10.1109/18.737513.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011,
  doi:10.1017/cbo9781139030687.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x.
* Quanyan Zhu, Hamidou Tembine, Tamer Basar, *A Constrained Evolutionary Gaussian Multiple
  Access Channel Game*, arXiv:1103.2493 (2011) (source licensed under CC BY 3.0).
-/

public section

open scoped BigOperators
open InformationTheory

namespace PaperLib.InformationTheory

section CapacityFunction

variable {ι : Type*}

/-- Gaussian multiple access channel sum-rate capacity
$C_J = \log\bigl(1 + \sum_{i \in J} w_i\bigr)$ for a finite subset `J : Finset ι` and
signal-to-noise weights `w : ι → ℝ`. -/
noncomputable def macCapacity (w : ι → ℝ) (J : Finset ι) : ℝ :=
  Real.log (1 + ∑ i ∈ J, w i)

/-- Definitional equality for `PaperLib.InformationTheory.macCapacity`. -/
theorem macCapacity_def (w : ι → ℝ) (J : Finset ι) :
    macCapacity w J = Real.log (1 + ∑ i ∈ J, w i) := by
  rfl

/-- Evaluation lemma for `PaperLib.InformationTheory.macCapacity`. -/
@[grind =]
theorem macCapacity_apply (w : ι → ℝ) (J : Finset ι) :
    macCapacity w J = Real.log (1 + ∑ i ∈ J, w i) := by
  rfl

/-- Empty-coalition capacity vanishes: $C_\emptyset = 0$. -/
theorem macCapacity_empty (w : ι → ℝ) : macCapacity w ∅ = 0 := by
  simp only [macCapacity_apply, Finset.sum_empty, add_zero, Real.log_one]

/-- Singleton-user capacity $C_{\{i\}} = \log(1 + w_i)$. -/
theorem macCapacity_singleton (w : ι → ℝ) (i : ι) :
    macCapacity w {i} = Real.log (1 + w i) := by
  simp only [macCapacity_apply, Finset.sum_singleton]

/-- Nonnegativity of `macCapacity w J` whenever all SNR weights `w i` are nonnegative. -/
theorem macCapacity_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (J : Finset ι) :
    0 ≤ macCapacity w J := by
  rw [macCapacity_apply]
  exact Real.log_nonneg (by linarith [Finset.sum_nonneg (s := J) fun i _ ↦ hw i])

/-- Strict positivity of `macCapacity w J` for nonempty `J` under strictly positive weights. -/
theorem macCapacity_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) {J : Finset ι} (hJ : J.Nonempty) :
    0 < macCapacity w J := by
  rw [macCapacity_apply]
  exact Real.log_pos (by linarith [Finset.sum_pos (fun i _ ↦ hw i) hJ])

/-- Monotonicity of `macCapacity w` under subset inclusion when `∀ i, 0 ≤ w i`. -/
theorem macCapacity_mono {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : Monotone (macCapacity w) := by
  intro S T hST
  rw [macCapacity_apply, macCapacity_apply]
  have h1S : 0 < 1 + ∑ i ∈ S, w i := by
    linarith [Finset.sum_nonneg (s := S) fun i _ ↦ hw i]
  exact Real.log_le_log h1S
    (by linarith [Finset.sum_le_sum_of_subset_of_nonneg hST fun i _ _ ↦ hw i])

/-- Submodularity of `macCapacity w` when `∀ i, 0 ≤ w i`:
$C_{S \cup T} + C_{S \cap T} \le C_S + C_T$. -/
theorem macCapacity_submodular [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S T : Finset ι) :
    macCapacity w (S ∪ T) + macCapacity w (S ∩ T) ≤ macCapacity w S + macCapacity w T := by
  simp only [macCapacity_apply]
  set a : ℝ := ∑ i ∈ S ∩ T, w i
  set b : ℝ := ∑ i ∈ S \ T, w i
  set c : ℝ := ∑ i ∈ T \ S, w i
  have ha : 0 ≤ a := Finset.sum_nonneg (s := S ∩ T) fun i _ ↦ hw i
  have hb : 0 ≤ b := Finset.sum_nonneg (s := S \ T) fun i _ ↦ hw i
  have hc : 0 ≤ c := Finset.sum_nonneg (s := T \ S) fun i _ ↦ hw i
  have hS : ∑ i ∈ S, w i = a + b := by
    conv_lhs =>
      rw [← Finset.sdiff_union_inter S T, Finset.sum_union (Finset.disjoint_sdiff_inter S T)]
    ring
  have hT : ∑ i ∈ T, w i = a + c := by
    conv_lhs =>
      rw [← Finset.sdiff_union_inter T S, Finset.sum_union (Finset.disjoint_sdiff_inter T S)]
    rw [Finset.inter_comm]
    ring
  have hU : ∑ i ∈ S ∪ T, w i = a + b + c := by
    have hunion := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
    linarith
  rw [hU, hS, hT]
  have h1a : (0 : ℝ) < 1 + a := by linarith
  have h1ab : (0 : ℝ) < 1 + (a + b) := by linarith
  have h1ac : (0 : ℝ) < 1 + (a + c) := by linarith
  have h1abc : (0 : ℝ) < 1 + (a + b + c) := by linarith
  rw [← Real.log_mul h1abc.ne' h1a.ne', ← Real.log_mul h1ab.ne' h1ac.ne']
  exact Real.log_le_log (mul_pos h1abc h1a) (by nlinarith [mul_nonneg hb hc])

/-- Strict submodularity of `macCapacity w` on incomparable subsets when `∀ i, 0 < w i`. -/
theorem macCapacity_union_add_inter_lt [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {S T : Finset ι} (hST : ¬ (S ⊆ T)) (hTS : ¬ (T ⊆ S)) :
    macCapacity w (S ∪ T) + macCapacity w (S ∩ T) < macCapacity w S + macCapacity w T := by
  simp only [macCapacity_apply]
  set a : ℝ := ∑ i ∈ S ∩ T, w i
  set b : ℝ := ∑ i ∈ S \ T, w i
  set c : ℝ := ∑ i ∈ T \ S, w i
  have ha : 0 ≤ a := Finset.sum_nonneg (s := S ∩ T) fun i _ ↦ (hw i).le
  have hb : 0 < b := Finset.sum_pos (fun i _ ↦ hw i) (Finset.sdiff_nonempty.mpr hST)
  have hc : 0 < c := Finset.sum_pos (fun i _ ↦ hw i) (Finset.sdiff_nonempty.mpr hTS)
  have hS : ∑ i ∈ S, w i = a + b := by
    conv_lhs =>
      rw [← Finset.sdiff_union_inter S T, Finset.sum_union (Finset.disjoint_sdiff_inter S T)]
    ring
  have hT : ∑ i ∈ T, w i = a + c := by
    conv_lhs =>
      rw [← Finset.sdiff_union_inter T S, Finset.sum_union (Finset.disjoint_sdiff_inter T S)]
    rw [Finset.inter_comm]
    ring
  have hU : ∑ i ∈ S ∪ T, w i = a + b + c := by
    have hunion := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
    linarith
  rw [hU, hS, hT]
  have h1a : (0 : ℝ) < 1 + a := by linarith
  have h1ab : (0 : ℝ) < 1 + (a + b) := by linarith
  have h1ac : (0 : ℝ) < 1 + (a + c) := by linarith
  have h1abc : (0 : ℝ) < 1 + (a + b + c) := by linarith
  rw [← Real.log_mul h1abc.ne' h1a.ne', ← Real.log_mul h1ab.ne' h1ac.ne']
  exact Real.log_lt_log (mul_pos h1abc h1a) (by nlinarith [mul_pos hb hc])

/-- `macCapacity w` is a polymatroid rank function whenever `∀ i, 0 ≤ w i`. -/
theorem isPolymatroidRank_macCapacity [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsPolymatroidRank (macCapacity w) :=
  ⟨macCapacity_empty w, macCapacity_mono hw, macCapacity_submodular hw⟩

/-- Subadditivity of `macCapacity w`: $C_J \le \sum_{i \in J} C_{\{i\}}$. -/
theorem macCapacity_le_sum_singleton {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (J : Finset ι) :
    macCapacity w J ≤ ∑ i ∈ J, macCapacity w {i} := by
  classical
  induction J using Finset.induction with
  | empty => simp only [macCapacity_empty, Finset.sum_empty, le_rfl]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have hsub := macCapacity_submodular hw {i} S
    have hinter : ({i} : Finset ι) ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Finset.disjoint_singleton_left.mpr hi)
    have hunion : ({i} : Finset ι) ∪ S = insert i S := Finset.singleton_union i S
    rw [hunion, hinter, macCapacity_empty, add_zero] at hsub
    linarith

/-- Symmetric Gaussian MAC capacity $C_J = \log(1 + |J| \cdot \mathrm{snr})$ for
`J : Finset (Fin m)`. -/
noncomputable def symmMacCapacity (m : ℕ) (snr : ℝ) (J : Finset (Fin m)) : ℝ :=
  Real.log (1 + (J.card : ℝ) * snr)

/-- Definitional equality for `PaperLib.InformationTheory.symmMacCapacity`. -/
theorem symmMacCapacity_def (m : ℕ) (snr : ℝ) (J : Finset (Fin m)) :
    symmMacCapacity m snr J = Real.log (1 + (J.card : ℝ) * snr) := by
  rfl

/-- Evaluation lemma for `PaperLib.InformationTheory.symmMacCapacity`. -/
@[grind =]
theorem symmMacCapacity_apply (m : ℕ) (snr : ℝ) (J : Finset (Fin m)) :
    symmMacCapacity m snr J = Real.log (1 + (J.card : ℝ) * snr) := by
  rfl

/-- `macCapacity` with constant weight `fun _ ↦ snr` coincides with `symmMacCapacity`. -/
theorem macCapacity_const_eq_symmMacCapacity (m : ℕ) (snr : ℝ) (J : Finset (Fin m)) :
    macCapacity (fun _ : Fin m ↦ snr) J = symmMacCapacity m snr J := by
  simp only [macCapacity_apply, symmMacCapacity_apply, Finset.sum_const, nsmul_eq_mul]

/-- Per-user normalized symmetric capacity `symmMacCapacity m snr J / J.card` is antitone in
nonempty coalition size $|J|$. -/
theorem symmMacCapacity_div_card_anti {m : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr)
    {S T : Finset (Fin m)} (hS : S.Nonempty) (hST : S.card ≤ T.card) :
    symmMacCapacity m snr T / (T.card : ℝ) ≤ symmMacCapacity m snr S / (S.card : ℝ) := by
  have ha : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hab : (S.card : ℝ) ≤ T.card := Nat.cast_le.mpr hST
  have hb : (0 : ℝ) < T.card := lt_of_lt_of_le ha hab
  set t : ℝ := (S.card : ℝ) / (T.card : ℝ)
  have ht0 : 0 ≤ t := div_nonneg ha.le hb.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hab hb.le
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hconv := strictConcaveOn_log_Ioi.concaveOn.2
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by change (0 : ℝ) < 1 + (T.card : ℝ) * snr; positivity) h1t ht0 (sub_add_cancel 1 t)
  have harg : (1 - t) • (1 : ℝ) + t • (1 + (T.card : ℝ) * snr) = 1 + (S.card : ℝ) * snr := by
    simp only [smul_eq_mul, t]
    field_simp [hb.ne']
    ring
  rw [harg, smul_eq_mul, Real.log_one, mul_zero, zero_add, smul_eq_mul] at hconv
  simp only [symmMacCapacity_apply, t] at hconv ⊢
  rw [div_le_div_iff₀ hb ha]
  calc
    Real.log (1 + (T.card : ℝ) * snr) * (S.card : ℝ)
      = ((S.card : ℝ) / (T.card : ℝ) * Real.log (1 + (T.card : ℝ) * snr)) * (T.card : ℝ) := by
          field_simp [hb.ne']
    _ ≤ Real.log (1 + (S.card : ℝ) * snr) * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_right hconv hb.le

end CapacityFunction

section CapacityRegion

variable {ι : Type*}

/-- Gaussian MAC polymatroid capacity region
$\mathcal{C}(w) =
\{\alpha \in \mathbb{R}_+^\iota \mid \forall J, \sum_{i \in J} \alpha_i \le C_J(w)\}$. -/
def macCapacityRegion (w : ι → ℝ) : Set (ι → ℝ) :=
  {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∀ J : Finset ι, ∑ i ∈ J, α i ≤ macCapacity w J}

/-- Definitional equality for `PaperLib.InformationTheory.macCapacityRegion`. -/
theorem macCapacityRegion_def (w : ι → ℝ) :
    macCapacityRegion w =
      {α : ι → ℝ | (∀ i, 0 ≤ α i) ∧ ∀ J : Finset ι, ∑ i ∈ J, α i ≤ macCapacity w J} := by
  rfl

/-- Membership characterization for `PaperLib.InformationTheory.macCapacityRegion`. -/
@[grind =]
theorem mem_macCapacityRegion_iff {w : ι → ℝ} {α : ι → ℝ} :
    α ∈ macCapacityRegion w ↔
      (∀ i, 0 ≤ α i) ∧ ∀ J : Finset ι, ∑ i ∈ J, α i ≤ macCapacity w J :=
  Iff.rfl

/-- Membership in `macCapacityRegion w` reduces to quantifying over nonempty subsets `J`. -/
theorem mem_macCapacityRegion_iff_nonempty {w : ι → ℝ} {α : ι → ℝ} :
    α ∈ macCapacityRegion w ↔
      (∀ i, 0 ≤ α i) ∧ ∀ J : Finset ι, J.Nonempty → ∑ i ∈ J, α i ≤ macCapacity w J := by
  rw [mem_macCapacityRegion_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J _ ↦ h J, fun h J ↦ ?_⟩
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [Finset.sum_empty, macCapacity_empty, le_rfl]
  · exact h J hJ

/-- Downward closure of `macCapacityRegion w` on nonnegative rate vectors. -/
theorem mem_macCapacityRegion_of_le {w : ι → ℝ} {α β : ι → ℝ}
    (hα : α ∈ macCapacityRegion w) (hβ0 : ∀ i, 0 ≤ β i) (hβα : ∀ i, β i ≤ α i) :
    β ∈ macCapacityRegion w :=
  ⟨hβ0, fun J ↦ (Finset.sum_le_sum fun i _ ↦ hβα i).trans (hα.2 J)⟩

/-- The zero rate vector lies in `macCapacityRegion w` whenever `∀ i, 0 ≤ w i`. -/
theorem zero_mem_macCapacityRegion {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (0 : ι → ℝ) ∈ macCapacityRegion w :=
  ⟨fun _ ↦ le_rfl, fun J ↦ by
    simp only [Pi.zero_apply, Finset.sum_const_zero, macCapacity_nonneg hw J]⟩

/-- Nonemptiness of `macCapacityRegion w` whenever `∀ i, 0 ≤ w i`. -/
theorem nonempty_macCapacityRegion {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (macCapacityRegion w).Nonempty :=
  ⟨0, zero_mem_macCapacityRegion hw⟩

/-- Convexity of `macCapacityRegion w`. -/
theorem convex_macCapacityRegion (w : ι → ℝ) :
    Convex ℝ (macCapacityRegion w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), fun J ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * (∑ i ∈ J, x i) + b * (∑ i ∈ J, y i)
      ≤ a * macCapacity w J + b * macCapacity w J :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 J) ha)
            (mul_le_mul_of_nonneg_left (hy.2 J) hb)
    _ = macCapacity w J := by rw [← add_mul, hab, one_mul]

/-- Closedness of `macCapacityRegion w` in the product topology on `ι → ℝ`. -/
theorem isClosed_macCapacityRegion (w : ι → ℝ) :
    IsClosed (macCapacityRegion w) := by
  have heq : macCapacityRegion w =
      (⋂ i : ι, {α : ι → ℝ | 0 ≤ α i}) ∩
        (⋂ J : Finset ι, {α : ι → ℝ | ∑ i ∈ J, α i ≤ macCapacity w J}) := by
    ext α
    simp only [mem_macCapacityRegion_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_iInter fun J ↦ isClosed_le (by fun_prop) continuous_const)

/-- Every coordinate of `α ∈ macCapacityRegion w` is bounded above by `macCapacity w {i}`. -/
theorem apply_le_macCapacity_singleton {w : ι → ℝ} {α : ι → ℝ}
    (hα : α ∈ macCapacityRegion w) (i : ι) :
    α i ≤ macCapacity w {i} := by
  simpa only [Finset.sum_singleton] using hα.2 {i}

/-- Compactness of `macCapacityRegion w` in the product topology on `ι → ℝ`. -/
theorem isCompact_macCapacityRegion (w : ι → ℝ) :
    IsCompact (macCapacityRegion w) := by
  have hsub : macCapacityRegion w ⊆
      Set.pi Set.univ (fun i : ι ↦ Set.Icc (0 : ℝ) (macCapacity w {i})) :=
    fun α hα i _ ↦ ⟨hα.1 i, apply_le_macCapacity_singleton hα i⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_macCapacityRegion w) hsub

/-- Compactness of `macCapacityRegion w` inside `PiLp 2 (fun _ : ι ↦ ℝ)`. -/
theorem isCompact_piLp_macCapacityRegion (w : ι → ℝ) :
    IsCompact {x : PiLp 2 (fun _ : ι ↦ ℝ) | WithLp.ofLp x ∈ macCapacityRegion w} := by
  have himg : WithLp.toLp 2 '' macCapacityRegion w =
      {x : PiLp 2 (fun _ : ι ↦ ℝ) | WithLp.ofLp x ∈ macCapacityRegion w} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩⟩
  rw [← himg]
  exact (isCompact_macCapacityRegion w).image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))

end CapacityRegion

section InterferenceAndTightness

variable {ι : Type*} [DecidableEq ι]

/-- Interference-as-noise guaranteed rate for user `i` in coalition `Ω`:
$r_{i, \Omega}(w) = C_\Omega(w) - C_{\Omega \setminus \{i\}}(w)$. -/
noncomputable def macInterferenceRate (w : ι → ℝ) (Ω : Finset ι) (i : ι) : ℝ :=
  macCapacity w Ω - macCapacity w (Ω.erase i)

/-- Definitional equality for `PaperLib.InformationTheory.macInterferenceRate`. -/
theorem macInterferenceRate_def (w : ι → ℝ) (Ω : Finset ι) (i : ι) :
    macInterferenceRate w Ω i = macCapacity w Ω - macCapacity w (Ω.erase i) := by
  rfl

/-- Evaluation lemma for `PaperLib.InformationTheory.macInterferenceRate`. -/
@[grind =]
theorem macInterferenceRate_apply (w : ι → ℝ) (Ω : Finset ι) (i : ι) :
    macInterferenceRate w Ω i = macCapacity w Ω - macCapacity w (Ω.erase i) := by
  rfl

/-- Logarithmic SNR formula for `macInterferenceRate w Ω i` when `i ∈ Ω` and `∀ k, 0 ≤ w k`. -/
theorem macInterferenceRate_eq_log {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {Ω : Finset ι} {i : ι}
    (hi : i ∈ Ω) :
    macInterferenceRate w Ω i = Real.log (1 + w i / (1 + ∑ k ∈ Ω.erase i, w k)) := by
  rw [macInterferenceRate_apply, macCapacity_apply, macCapacity_apply]
  have hsum : ∑ k ∈ Ω, w k = w i + ∑ k ∈ Ω.erase i, w k :=
    (Finset.add_sum_erase Ω w hi).symm
  have hden : 0 < 1 + ∑ k ∈ Ω.erase i, w k := by
    linarith [Finset.sum_nonneg (s := Ω.erase i) fun k _ ↦ hw k]
  have hnum : 0 < 1 + ∑ k ∈ Ω, w k := by linarith [hw i]
  rw [← Real.log_div hnum.ne' hden.ne', hsum]
  congr 1
  field_simp [hden.ne']
  ring

/-- Nonnegativity of `macInterferenceRate w Ω i` when `∀ k, 0 ≤ w k`. -/
theorem macInterferenceRate_nonneg {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (Ω : Finset ι) (i : ι) :
    0 ≤ macInterferenceRate w Ω i :=
  sub_nonneg.mpr (macCapacity_mono hw (Finset.erase_subset i Ω))

/-- Strict positivity of `macInterferenceRate w Ω i` when `i ∈ Ω` and `∀ k, 0 < w k`. -/
theorem macInterferenceRate_pos {w : ι → ℝ} (hw : ∀ k, 0 < w k) {Ω : Finset ι} {i : ι}
    (hi : i ∈ Ω) :
    0 < macInterferenceRate w Ω i := by
  rw [macInterferenceRate_eq_log (fun k ↦ (hw k).le) hi]
  have hden : 0 < 1 + ∑ k ∈ Ω.erase i, w k := by
    linarith [Finset.sum_nonneg (s := Ω.erase i) fun k _ ↦ (hw k).le]
  exact Real.log_pos (by linarith [div_pos (hw i) hden])

/-- Finite union closure of tight coalitions for `α ∈ macCapacityRegion w` when
`∀ i, 0 ≤ w i`. -/
theorem sum_union_eq_macCapacity_of_tight {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {α : ι → ℝ}
    (hα : α ∈ macCapacityRegion w) {S T : Finset ι}
    (hS : ∑ i ∈ S, α i = macCapacity w S) (hT : ∑ i ∈ T, α i = macCapacity w T) :
    ∑ i ∈ S ∪ T, α i = macCapacity w (S ∪ T) := by
  have hunion_sum : ∑ i ∈ S ∪ T, α i + ∑ i ∈ S ∩ T, α i = ∑ i ∈ S, α i + ∑ i ∈ T, α i :=
    Finset.sum_union_inter
  have hle_union : ∑ i ∈ S ∪ T, α i ≤ macCapacity w (S ∪ T) := hα.2 (S ∪ T)
  have hle_inter : ∑ i ∈ S ∩ T, α i ≤ macCapacity w (S ∩ T) := hα.2 (S ∩ T)
  have hsub : macCapacity w (S ∪ T) + macCapacity w (S ∩ T) ≤ macCapacity w S + macCapacity w T :=
    macCapacity_submodular hw S T
  linarith

/-- If `Function.update α i 0 ∉ macCapacityRegion w`, then
`Function.update α i y ∉ macCapacityRegion w` for every `y ≥ 0`. -/
theorem not_update_mem_macCapacityRegion_of_not_zero_mem (w : ι → ℝ) (i : ι) {α : ι → ℝ}
    (hnot : Function.update α i 0 ∉ macCapacityRegion w) {y : ℝ} (hy0 : 0 ≤ y) :
    Function.update α i y ∉ macCapacityRegion w := by
  intro hy
  apply hnot
  refine mem_macCapacityRegion_of_le hy (fun k ↦ ?_) (fun k ↦ ?_)
  · rcases eq_or_ne k i with rfl | hki
    · simp only [Function.update_self, le_rfl]
    · simpa only [Function.update_of_ne hki] using hy.1 k
  · rcases eq_or_ne k i with rfl | hki
    · simpa only [Function.update_self] using hy0
    · simp only [Function.update_of_ne hki, le_rfl]

end InterferenceAndTightness

section MaximalFaceBasic

variable {ι : Type*} [Fintype ι]

/-- The maximal sum-rate face of `macCapacityRegion w`:
$\mathrm{Face}_{\max}(\mathcal{C}) =
\{\alpha \in \mathcal{C}(w) \mid \sum_i \alpha_i = C_\Omega(w)\}$. -/
def macMaximalFace (w : ι → ℝ) : Set (ι → ℝ) :=
  {α ∈ macCapacityRegion w | ∑ i, α i = macCapacity w Finset.univ}

/-- Definitional equality for `PaperLib.InformationTheory.macMaximalFace`. -/
theorem macMaximalFace_def (w : ι → ℝ) :
    macMaximalFace w = {α ∈ macCapacityRegion w | ∑ i, α i = macCapacity w Finset.univ} := by
  rfl

/-- Membership characterization for `PaperLib.InformationTheory.macMaximalFace`. -/
@[grind =]
theorem mem_macMaximalFace_iff {w : ι → ℝ} {α : ι → ℝ} :
    α ∈ macMaximalFace w ↔ α ∈ macCapacityRegion w ∧ ∑ i, α i = macCapacity w Finset.univ :=
  Iff.rfl

/-- Convexity of `macMaximalFace w`. -/
theorem convex_macMaximalFace (w : ι → ℝ) : Convex ℝ (macMaximalFace w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_macCapacityRegion w hx.1 hy.1 ha hb hab, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2]
  rw [← add_mul, hab, one_mul]

/-- Compactness of `macMaximalFace w`. -/
theorem isCompact_macMaximalFace (w : ι → ℝ) :
    IsCompact (macMaximalFace w) := by
  have heq : macMaximalFace w =
      macCapacityRegion w ∩ {α : ι → ℝ | ∑ i, α i = macCapacity w Finset.univ} := rfl
  rw [heq]
  exact (isCompact_macCapacityRegion w).inter_right
    (isClosed_eq (by fun_prop) continuous_const)

end MaximalFaceBasic

section MaximalFaceAndTightness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every profile on the maximal face satisfies `macInterferenceRate w Finset.univ i ≤ α i`. -/
theorem macInterferenceRate_le_of_mem_macMaximalFace {w : ι → ℝ} {α : ι → ℝ}
    (hα : α ∈ macMaximalFace w) (i : ι) :
    macInterferenceRate w Finset.univ i ≤ α i := by
  rw [macInterferenceRate_apply]
  have hsub : ∑ k ∈ Finset.univ.erase i, α k ≤ macCapacity w (Finset.univ.erase i) :=
    hα.1.2 (Finset.univ.erase i)
  have htot : α i + ∑ k ∈ Finset.univ.erase i, α k = macCapacity w Finset.univ := by
    rw [Finset.add_sum_erase Finset.univ α (Finset.mem_univ i), hα.2]
  linarith

/-- Symmetric interference-as-noise rate
$r_m(\mathrm{snr}) = \log\bigl(1 + \frac{\mathrm{snr}}{1 + (m-1)\mathrm{snr}}\bigr)$. -/
noncomputable def symmMacInterferenceRate (m : ℕ) (snr : ℝ) : ℝ :=
  Real.log (1 + snr / (1 + ((m - 1 : ℕ) : ℝ) * snr))

/-- Definitional equality for `PaperLib.InformationTheory.symmMacInterferenceRate`. -/
theorem symmMacInterferenceRate_def (m : ℕ) (snr : ℝ) :
    symmMacInterferenceRate m snr = Real.log (1 + snr / (1 + ((m - 1 : ℕ) : ℝ) * snr)) := by
  rfl

/-- Evaluation lemma for `PaperLib.InformationTheory.symmMacInterferenceRate`. -/
@[grind =]
theorem symmMacInterferenceRate_apply (m : ℕ) (snr : ℝ) :
    symmMacInterferenceRate m snr = Real.log (1 + snr / (1 + ((m - 1 : ℕ) : ℝ) * snr)) := by
  rfl

/-- On `Fin m` with constant SNR `snr ≥ 0`, `macInterferenceRate` equals
`symmMacInterferenceRate m snr`. -/
theorem symmMacInterferenceRate_eq {m : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr) (i : Fin m) :
    macInterferenceRate (fun _ : Fin m ↦ snr) Finset.univ i = symmMacInterferenceRate m snr := by
  rw [macInterferenceRate_eq_log (fun _ ↦ hsnr) (Finset.mem_univ i), symmMacInterferenceRate_apply]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Difference identity $r_m(\mathrm{snr}) = C_m(\mathrm{snr}) - C_{m-1}(\mathrm{snr})$ for
`1 ≤ m`. -/
theorem symmMacInterferenceRate_eq_sub {m : ℕ} (hm : 1 ≤ m) {snr : ℝ} (hsnr : 0 ≤ snr) :
    symmMacInterferenceRate m snr =
      Real.log (1 + (m : ℝ) * snr) - Real.log (1 + ((m - 1 : ℕ) : ℝ) * snr) := by
  let i0 : Fin m := ⟨0, hm⟩
  rw [← symmMacInterferenceRate_eq hsnr i0, macInterferenceRate_apply]
  simp only [macCapacity_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ i0), nsmul_eq_mul]

/-- Bound $r_m(\mathrm{snr}) \le C_\Omega(\mathrm{snr}) / m$ for `1 ≤ m` and `snr ≥ 0`. -/
theorem symmMacInterferenceRate_le_div_card {m : ℕ} (hm : 1 ≤ m) {snr : ℝ} (hsnr : 0 ≤ snr) :
    symmMacInterferenceRate m snr ≤ Real.log (1 + (m : ℝ) * snr) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog_nn : 0 ≤ Real.log (1 + (m : ℝ) * snr) :=
    Real.log_nonneg (by linarith [mul_nonneg hmpos.le hsnr])
  have heq : (fun _ : Fin m ↦ (Real.log (1 + (m : ℝ) * snr) / (m : ℝ))) ∈
      macMaximalFace (fun _ : Fin m ↦ snr) := by
    refine ⟨⟨fun _ ↦ div_nonneg hlog_nn hmpos.le, fun J ↦ ?_⟩, ?_⟩
    · simp only [Finset.sum_const, nsmul_eq_mul, macCapacity_const_eq_symmMacCapacity]
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · simp [symmMacCapacity_apply]
      · have hJle : J.card ≤ (Finset.univ : Finset (Fin m)).card := J.card_le_univ
        have hanti := symmMacCapacity_div_card_anti hsnr hJ hJle
        simp only [symmMacCapacity_apply, Finset.card_univ, Fintype.card_fin] at hanti
        have hJpos : (0 : ℝ) < J.card := Nat.cast_pos.mpr hJ.card_pos
        rw [div_le_div_iff₀ hmpos hJpos] at hanti
        calc
          (J.card : ℝ) * (Real.log (1 + (m : ℝ) * snr) / (m : ℝ))
            = (Real.log (1 + (m : ℝ) * snr) * (J.card : ℝ)) / (m : ℝ) := by ring
          _ ≤ (Real.log (1 + (J.card : ℝ) * snr) * (m : ℝ)) / (m : ℝ) :=
                div_le_div_of_nonneg_right hanti hmpos.le
          _ = symmMacCapacity m snr J := by
                rw [symmMacCapacity_apply]
                field_simp [hmpos.ne']
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hmpos.ne']
      simp only [macCapacity_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  let i0 : Fin m := ⟨0, hm⟩
  simpa only [symmMacInterferenceRate_eq hsnr i0] using
    macInterferenceRate_le_of_mem_macMaximalFace heq i0

/-- For `Fintype.card ι ≤ 2` and `∀ i, 0 ≤ w i`, `macMaximalFace w` coincides with
`{α | (∀ i, macInterferenceRate w Finset.univ i ≤ α i) ∧ ∑ i, α i = macCapacity w Finset.univ}`. -/
theorem macMaximalFace_eq_box_of_card_le_two (hcard : Fintype.card ι ≤ 2)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    macMaximalFace w =
      {α : ι → ℝ | (∀ i, macInterferenceRate w Finset.univ i ≤ α i) ∧
        ∑ i, α i = macCapacity w Finset.univ} := by
  ext α
  simp only [mem_macMaximalFace_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hC, hsum⟩ ↦
    ⟨fun i ↦ macInterferenceRate_le_of_mem_macMaximalFace ⟨hC, hsum⟩ i, hsum⟩,
    fun ⟨hr, hsum⟩ ↦ ⟨⟨fun i ↦ (macInterferenceRate_nonneg hw Finset.univ i).trans (hr i),
      fun J ↦ ?_⟩, hsum⟩⟩
  have hJc : J.card ≤ 2 := (Finset.card_le_univ J).trans hcard
  interval_cases hc : J.card
  · rw [Finset.card_eq_zero.mp hc]
    simp only [Finset.sum_empty, macCapacity_empty, le_rfl]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.sum_singleton]
    have hcomp : (Finset.univ.erase i).card ≤ 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcomp with h0 | h1e
    · have huniv : Finset.univ = ({i} : Finset ι) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        by_contra hji
        have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact Finset.notMem_empty j hmem
      rw [← Finset.sum_singleton α i, ← huniv, hsum, huniv]
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1e
      have hki : k ≠ i := (Finset.mem_erase.mp (hk ▸ Finset.mem_singleton_self k)).1
      have huniv : (Finset.univ : Finset ι) = {i, k} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr
            (Finset.mem_singleton.mp (hk ▸ Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      have hsum2 : α i + α k = macCapacity w {i, k} := by
        rw [← Finset.sum_pair hki.symm, ← huniv, hsum, huniv]
      have hrk : macCapacity w {i, k} - macCapacity w {i} ≤ α k := by
        have h := hr k
        have herase : ({i, k} : Finset ι).erase k = {i} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxk, rfl | rfl⟩
            · rfl
            · exact absurd rfl hxk
          · rintro rfl
            exact ⟨hki.symm, Or.inl rfl⟩
        rwa [macInterferenceRate_apply, huniv, herase] at h
      linarith
  · have huniv : J = Finset.univ :=
      Finset.eq_univ_of_card J (le_antisymm J.card_le_univ (hcard.trans hc.symm.le))
    rw [huniv, hsum]

/-- For `3 ≤ Fintype.card ι` and strictly positive SNR weights `∀ i, 0 < w i`, the interference-rate
box strictly overshoots `macCapacityRegion w`: setting `α i₀ = C_Ω - ∑ j ≠ i₀, r_{j, Ω}` and
`α j = r_{j, Ω}` for `j ≠ i₀` yields `∀ i, r_{i, Ω} ≤ α i` and `∑ i, α i = C_Ω`, yet
`α i₀ > C_{i₀}` so `α ∉ macCapacityRegion w`. -/
theorem exists_not_mem_macCapacityRegion_of_interferenceRate (hcard : 3 ≤ Fintype.card ι)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ α : ι → ℝ, (∀ i, macInterferenceRate w Finset.univ i ≤ α i) ∧
      ∑ i, α i = macCapacity w Finset.univ ∧ α ∉ macCapacityRegion w := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let i0 : ι := e.symm ⟨0, by omega⟩
  let i1 : ι := e.symm ⟨1, by omega⟩
  let i2 : ι := e.symm ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg (Fin.val ∘ e) h
    simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h ↦ by
    have := congrArg (Fin.val ∘ e) h
    simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h ↦ by
    have := congrArg (Fin.val ∘ e) h
    simp [i1, i2] at this
  let r : ι → ℝ := fun i ↦ macInterferenceRate w Finset.univ i
  let α : ι → ℝ := fun i ↦
    if i = i0 then macCapacity w Finset.univ - ∑ j ∈ Finset.univ.erase i0, r j else r i
  have hsum_α : ∑ i, α i = macCapacity w Finset.univ := by
    rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ i0)]
    simp only [α, ite_true]
    have hcong : ∑ j ∈ Finset.univ.erase i0,
        (if j = i0 then macCapacity w Finset.univ - ∑ k ∈ Finset.univ.erase i0, r k else r j) =
        ∑ j ∈ Finset.univ.erase i0, r j :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1
    rw [hcong, sub_add_cancel]
  have hpoly : IsPolymatroidRank (macCapacity w) :=
    isPolymatroidRank_macCapacity fun i ↦ (hw i).le
  have hstrict_i1 : r i1 < macCapacity w {i0, i1} - macCapacity w {i0} := by
    have hsub := macCapacity_union_add_inter_lt hw (S := {i0, i1}) (T := Finset.univ.erase i1)
      (fun h ↦ (Finset.mem_erase.mp
        (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self i1)))).1 rfl)
      (fun h ↦ by
        have hmem : i2 ∈ Finset.univ.erase i1 :=
          Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ i2⟩
        rcases Finset.mem_insert.mp (h hmem) with h20 | h21
        · exact h02 h20.symm
        · exact h12 (Finset.mem_singleton.mp h21).symm)
    have hunion : ({i0, i1} : Finset ι) ∪ Finset.univ.erase i1 = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true, iff_true]
      tauto
    have hinter : ({i0, i1} : Finset ι) ∩ Finset.univ.erase i1 = {i0} := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl
        exact ⟨Or.inl rfl, h01⟩
    rw [hunion, hinter] at hsub
    simp only [r, macInterferenceRate_apply]
    linarith
  have hrest_lt :
      ∑ j ∈ Finset.univ.erase i0, r j < macCapacity w Finset.univ - macCapacity w {i0} := by
    have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i0) r hi1_mem]
    have hsum_tail : ∑ j ∈ (Finset.univ.erase i0).erase i1, r j ≤
        macCapacity w Finset.univ - macCapacity w {i0, i1} := by
      have hind : ∀ (U : Finset ι), i0 ∉ U → i1 ∉ U →
          ∑ j ∈ U, r j ≤ macCapacity w ({i0, i1} ∪ U) - macCapacity w {i0, i1} := by
        intro U
        induction U using Finset.induction with
        | empty => simp
        | @insert j U hj ih =>
          intro hj0 hj1
          have hU0 : i0 ∉ U := fun h ↦ hj0 (Finset.mem_insert_of_mem h)
          have hU1 : i1 ∉ U := fun h ↦ hj1 (Finset.mem_insert_of_mem h)
          rw [Finset.sum_insert hj]
          have hj_step : r j ≤ macCapacity w (insert j ({i0, i1} ∪ U)) -
              macCapacity w ({i0, i1} ∪ U) := by
            simp only [r, macInterferenceRate_apply]
            have hsub_erase : {i0, i1} ∪ U ⊆ Finset.univ.erase j := by
              intro k hk
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
              rintro rfl
              rcases Finset.mem_union.mp hk with hk01 | hkU
              · rcases Finset.mem_insert.mp hk01 with hkj | hk1
                · exact hj0 (hkj ▸ Finset.mem_insert_self _ _)
                · exact hj1 (Finset.mem_singleton.mp hk1 ▸ Finset.mem_insert_self _ _)
              · exact hj hkU
            have hdim := hpoly.insert_sub_le_insert_sub hsub_erase j
            rwa [Finset.insert_erase (Finset.mem_univ j)] at hdim
          have hunion_eq : ({i0, i1} : Finset ι) ∪ insert j U = insert j ({i0, i1} ∪ U) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [hunion_eq]
          linarith [ih hU0 hU1]
      have hU0 : i0 ∉ (Finset.univ.erase i0).erase i1 := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hU1 : i1 ∉ (Finset.univ.erase i0).erase i1 := fun h ↦
        (Finset.mem_erase.mp h).1 rfl
      have hbound := hind ((Finset.univ.erase i0).erase i1) hU0 hU1
      have hunion_all :
          ({i0, i1} : Finset ι) ∪ ((Finset.univ.erase i0).erase i1) = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase,
          Finset.mem_univ, and_true, iff_true]
        tauto
      rwa [hunion_all] at hbound
    linarith
  have hri0 : r i0 ≤ macCapacity w {i0} := by
    have hdim := hpoly.insert_sub_le_insert_sub (Finset.empty_subset (Finset.univ.erase i0)) i0
    rw [Finset.insert_erase (Finset.mem_univ i0)] at hdim
    change macCapacity w Finset.univ - macCapacity w (Finset.univ.erase i0) ≤
      macCapacity w {i0} - macCapacity w ∅ at hdim
    rw [macCapacity_empty, sub_zero] at hdim
    exact hdim
  refine ⟨α, fun i ↦ ?_, hsum_α, fun hmem ↦ ?_⟩
  · rcases eq_or_ne i i0 with rfl | hi
    · simp only [α, ite_true]
      linarith
    · simp only [α, ite_eq_right hi]
      exact le_rfl
  · have hi0_le : α i0 ≤ macCapacity w {i0} := apply_le_macCapacity_singleton hmem i0
    simp only [α, ite_true] at hi0_le
    linarith

/-- **Polymatroid Tightness Lemma**: if `α ∈ macCapacityRegion w` (with `∀ i, 0 ≤ w i`) satisfies
$\sum_i \alpha_i < C_\Omega(w)$, then at least one user `i` can strictly increase its rate within
`macCapacityRegion w`. -/
theorem exists_update_add_mem_macCapacityRegion_of_sum_lt {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {α : ι → ℝ} (hα : α ∈ macCapacityRegion w) (hlt : ∑ i, α i < macCapacity w Finset.univ) :
    ∃ (i : ι) (δ : ℝ), 0 < δ ∧ Function.update α i (α i + δ) ∈ macCapacityRegion w := by
  have hex_untight : ∃ i : ι, ∀ J : Finset ι, i ∈ J → ∑ k ∈ J, α k < macCapacity w J := by
    by_contra hall
    push Not at hall
    choose J hJi hJeq using hall
    have htight_biUnion : ∀ U : Finset ι,
        ∑ k ∈ U.biUnion J, α k = macCapacity w (U.biUnion J) := by
      intro U
      induction U using Finset.induction with
      | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, macCapacity_empty]
      | @insert u U _ ih =>
        rw [Finset.biUnion_insert]
        exact sum_union_eq_macCapacity_of_tight hw hα (le_antisymm (hα.2 (J u)) (hJeq u)) ih
    have huniv_eq : Finset.univ.biUnion J = Finset.univ := by
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨k, hJi k⟩
    have htot := htight_biUnion Finset.univ
    rw [huniv_eq] at htot
    linarith
  obtain ⟨i, hi⟩ := hex_untight
  let Γi : Finset (Finset ι) := Finset.univ.filter (fun J : Finset ι ↦ i ∈ J)
  have hΓi_ne : Γi.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩⟩
  let δ : ℝ := Γi.inf' hΓi_ne fun J ↦ macCapacity w J - ∑ k ∈ J, α k
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro J hJ
    exact sub_pos.mpr (hi J (Finset.mem_filter.mp hJ).2)
  refine ⟨i, δ, hδ_pos, ⟨fun k ↦ ?_, fun J ↦ ?_⟩⟩
  · rcases eq_or_ne k i with rfl | hki
    · rw [Function.update_self]
      linarith [hα.1 k]
    · rw [Function.update_of_ne hki]
      exact hα.1 k
  · by_cases hiJ : i ∈ J
    · have hsum : ∑ k ∈ J, Function.update α i (α i + δ) k = (∑ k ∈ J, α k) + δ := by
        rw [← Finset.add_sum_erase J (Function.update α i (α i + δ)) hiJ,
          ← Finset.add_sum_erase J α hiJ, Function.update_self]
        have hcong : ∑ k ∈ J.erase i, Function.update α i (α i + δ) k = ∑ k ∈ J.erase i, α k :=
          Finset.sum_congr rfl fun k hk ↦
            Function.update_of_ne (Finset.mem_erase.mp hk).1 (α i + δ) α
        rw [hcong]
        ring
      have hδ_le : δ ≤ macCapacity w J - ∑ k ∈ J, α k :=
        Finset.inf'_le (fun K ↦ macCapacity w K - ∑ k ∈ K, α k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ⟩)
      linarith
    · have hcong : ∑ k ∈ J, Function.update α i (α i + δ) k = ∑ k ∈ J, α k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hiJ (h ▸ hk)
          rw [Function.update_of_ne hki]
      rw [hcong]
      exact hα.2 J

/-- Unilateral upper bound for player `i` given opponents' rates `α`:
$\min_{J \ni i} \bigl(C_J(w) - \sum_{k \in J \setminus \{i\}} \alpha_k\bigr)$. -/
noncomputable def macSliceUpper (w : ι → ℝ) (i : ι) (α : ι → ℝ) : ℝ :=
  (Finset.univ.filter (fun J : Finset ι ↦ i ∈ J)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩⟩
    fun J ↦ macCapacity w J - ∑ k ∈ J.erase i, α k

/-- Definitional equality for `PaperLib.InformationTheory.macSliceUpper`. -/
theorem macSliceUpper_def (w : ι → ℝ) (i : ι) (α : ι → ℝ) :
    macSliceUpper w i α =
      (Finset.univ.filter (fun J : Finset ι ↦ i ∈ J)).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩⟩
        fun J ↦ macCapacity w J - ∑ k ∈ J.erase i, α k := by
  rfl

/-- `macSliceUpper w i α ≤ macCapacity w {i}` for every profile `α`. -/
theorem macSliceUpper_le_singleton (w : ι → ℝ) (i : ι) (α : ι → ℝ) :
    macSliceUpper w i α ≤ macCapacity w {i} := by
  have hmem : ({i} : Finset ι) ∈ Finset.univ.filter (fun J : Finset ι ↦ i ∈ J) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩
  have hle := Finset.inf'_le (fun J : Finset ι ↦ macCapacity w J - ∑ k ∈ J.erase i, α k) hmem
  exact le_trans hle (by simp)

/-- Whenever opponents' rates satisfy `Function.update α i 0 ∈ macCapacityRegion w` and
`∀ k, 0 ≤ w k`, we have `macInterferenceRate w Finset.univ i ≤ macSliceUpper w i α`. -/
theorem macInterferenceRate_le_macSliceUpper {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (i : ι)
    {α : ι → ℝ} (h0 : Function.update α i 0 ∈ macCapacityRegion w) :
    macInterferenceRate w Finset.univ i ≤ macSliceUpper w i α := by
  rw [macInterferenceRate_apply, macSliceUpper_def]
  refine Finset.le_inf' _ _ fun J hJ ↦ ?_
  have hiJ : i ∈ J := (Finset.mem_filter.mp hJ).2
  have hopp : ∑ k ∈ J.erase i, α k ≤ macCapacity w (J.erase i) := by
    have hle := h0.2 (J.erase i)
    have hcong : ∑ k ∈ J.erase i, Function.update α i 0 k = ∑ k ∈ J.erase i, α k :=
      Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (Finset.mem_erase.mp hk).1 0 α
    rwa [hcong] at hle
  have hdim := (isPolymatroidRank_macCapacity hw).insert_sub_le_insert_sub
    (S := J.erase i) (T := Finset.univ.erase i)
    (Finset.erase_subset_erase i (Finset.subset_univ J)) i
  rw [Finset.insert_erase hiJ, Finset.insert_erase (Finset.mem_univ i)] at hdim
  linarith

/-- When `Function.update α i 0 ∈ macCapacityRegion w`, unilateral feasibility
`Function.update α i y ∈ macCapacityRegion w` holds if and only if
`y ∈ Set.Icc 0 (macSliceUpper w i α)`. -/
theorem update_mem_macCapacityRegion_iff (w : ι → ℝ) (i : ι) {α : ι → ℝ}
    (h0 : Function.update α i 0 ∈ macCapacityRegion w) (y : ℝ) :
    Function.update α i y ∈ macCapacityRegion w ↔ y ∈ Set.Icc 0 (macSliceUpper w i α) := by
  rw [mem_macCapacityRegion_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hnn, hsum⟩
    refine ⟨by simpa only [Function.update_self] using hnn i, ?_⟩
    rw [macSliceUpper_def]
    refine Finset.le_inf' _ _ fun J hJ ↦ ?_
    have hiJ : i ∈ J := (Finset.mem_filter.mp hJ).2
    have hle := hsum J
    rw [← Finset.add_sum_erase J (Function.update α i y) hiJ, Function.update_self] at hle
    have hcong : ∑ k ∈ J.erase i, Function.update α i y k = ∑ k ∈ J.erase i, α k :=
      Finset.sum_congr rfl fun k hk ↦
        Function.update_of_ne (Finset.mem_erase.mp hk).1 y α
    rw [hcong] at hle
    linarith
  · rintro ⟨hy0, hy_up⟩
    refine ⟨fun k ↦ ?_, fun J ↦ ?_⟩
    · rcases eq_or_ne k i with rfl | hki
      · simpa only [Function.update_self] using hy0
      · simpa only [Function.update_of_ne hki] using h0.1 k
    · by_cases hiJ : i ∈ J
      · rw [← Finset.add_sum_erase J (Function.update α i y) hiJ, Function.update_self]
        have hcong : ∑ k ∈ J.erase i, Function.update α i y k = ∑ k ∈ J.erase i, α k :=
          Finset.sum_congr rfl fun k hk ↦
            Function.update_of_ne (Finset.mem_erase.mp hk).1 y α
        rw [hcong]
        have hmem : J ∈ Finset.univ.filter (fun K : Finset ι ↦ i ∈ K) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiJ⟩
        have hle := hy_up.trans
          (Finset.inf'_le (fun K : Finset ι ↦ macCapacity w K - ∑ k ∈ K.erase i, α k) hmem)
        linarith
      · have hcong : ∑ k ∈ J, Function.update α i y k = ∑ k ∈ J, Function.update α i 0 k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hki : k ≠ i := fun h ↦ hiJ (h ▸ hk)
            rw [Function.update_of_ne hki, Function.update_of_ne hki]
        rw [hcong]
        exact h0.2 J

omit [DecidableEq ι] in
/-- **Greedy Basis Completion**: every rate profile `α ∈ macCapacityRegion w` (with
`∀ i, 0 ≤ w i`) is coordinatewise dominated by some profile `β ∈ macMaximalFace w`. -/
theorem exists_le_mem_macMaximalFace {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {α : ι → ℝ}
    (hα : α ∈ macCapacityRegion w) :
    ∃ β ∈ macMaximalFace w, α ≤ β := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m := Fintype.card ι
  let step : ℕ → (ι → ℝ) → (ι → ℝ) := fun k γ ↦
    if hk : k < m then
      let i := e.symm ⟨k, hk⟩
      Function.update γ i (macSliceUpper w i γ)
    else γ
  let seq : ℕ → (ι → ℝ) := fun k ↦ Nat.rec α step k
  have hstep_mem : ∀ k γ, γ ∈ macCapacityRegion w → step k γ ∈ macCapacityRegion w := by
    intro k γ hγ
    by_cases hk : k < m
    · simp only [step, hk, ↓reduceDIte]
      set i := e.symm ⟨k, hk⟩
      have h0 : Function.update γ i 0 ∈ macCapacityRegion w :=
        mem_macCapacityRegion_of_le hγ (fun j ↦ by
          rcases eq_or_ne j i with rfl | hji
          · simp
          · simpa [Function.update_of_ne hji] using hγ.1 j)
          (fun j ↦ by
            rcases eq_or_ne j i with rfl | hji
            · simpa using hγ.1 i
            · simp [Function.update_of_ne hji])
      have hslice_nn : 0 ≤ macSliceUpper w i γ :=
        (macInterferenceRate_nonneg hw Finset.univ i).trans
          (macInterferenceRate_le_macSliceUpper hw i h0)
      exact (update_mem_macCapacityRegion_iff w i h0 (macSliceUpper w i γ)).mpr
        ⟨hslice_nn, le_rfl⟩
    · simp only [step, hk, ↓reduceDIte]
      exact hγ
  have hstep_le : ∀ k γ, γ ∈ macCapacityRegion w → γ ≤ step k γ := by
    intro k γ hγ j
    by_cases hk : k < m
    · simp only [step, hk, ↓reduceDIte]
      set i := e.symm ⟨k, hk⟩
      rcases eq_or_ne j i with rfl | hji
      · rw [Function.update_self]
        have h0 : Function.update γ i 0 ∈ macCapacityRegion w :=
          mem_macCapacityRegion_of_le hγ (fun l ↦ by
            rcases eq_or_ne l i with rfl | hli
            · simp
            · simpa [Function.update_of_ne hli] using hγ.1 l)
            (fun l ↦ by
              rcases eq_or_ne l i with rfl | hli
              · simpa using hγ.1 i
              · simp [Function.update_of_ne hli])
        have hupd : Function.update γ i (γ i) ∈ macCapacityRegion w := by
          rwa [Function.update_eq_self]
        exact ((update_mem_macCapacityRegion_iff w i h0 (γ i)).mp hupd).2
      · rw [Function.update_of_ne hji]
    · simp only [step, hk, ↓reduceDIte, le_rfl]
  have hseq_mem : ∀ k, seq k ∈ macCapacityRegion w := by
    intro k
    induction k with
    | zero => exact hα
    | succ k ih => exact hstep_mem k (seq k) ih
  have hseq_mono : Monotone seq :=
    monotone_nat_of_le_succ fun k ↦ hstep_le k (seq k) (hseq_mem k)
  refine ⟨seq m, ⟨hseq_mem m, ?_⟩, hseq_mono (Nat.zero_le m)⟩
  by_contra hlt_tot
  have hex_tight : ∀ k : Fin m, ∃ J : Finset ι, e.symm k ∈ J ∧
      ∑ j ∈ J, seq (k.val + 1) j = macCapacity w J := by
    intro k
    set i := e.symm k
    have hk : k.val < m := k.isLt
    have hseq_eq : seq (k.val + 1) =
        Function.update (seq k.val) i (macSliceUpper w i (seq k.val)) := by
      change step k.val (seq k.val) = _
      simp only [step, hk, ↓reduceDIte, i]
      rfl
    let Γi : Finset (Finset ι) := Finset.univ.filter (fun J : Finset ι ↦ i ∈ J)
    have hΓi_ne : Γi.Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩⟩
    obtain ⟨J, hJ_mem, hJ_eq⟩ := Finset.exists_mem_eq_inf' hΓi_ne
      (fun K : Finset ι ↦ macCapacity w K - ∑ j ∈ K.erase i, seq k.val j)
    have hiJ : i ∈ J := (Finset.mem_filter.mp hJ_mem).2
    refine ⟨J, hiJ, ?_⟩
    rw [hseq_eq, ← Finset.add_sum_erase J _ hiJ, Function.update_self]
    have hcong : ∑ j ∈ J.erase i,
        Function.update (seq k.val) i (macSliceUpper w i (seq k.val)) j =
        ∑ j ∈ J.erase i, seq k.val j :=
      Finset.sum_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.mem_erase.mp hj).1 (macSliceUpper w i (seq k.val)) (seq k.val)
    rw [hcong]
    have hslice_eq : macSliceUpper w i (seq k.val) =
        macCapacity w J - ∑ j ∈ J.erase i, seq k.val j := hJ_eq
    linarith
  choose J hJi hJeq using hex_tight
  have hJ_tight_m : ∀ k : Fin m, ∑ j ∈ J k, seq m j = macCapacity w (J k) := by
    intro k
    refine le_antisymm ((hseq_mem m).2 (J k)) ?_
    rw [← hJeq k]
    exact Finset.sum_le_sum fun j _ ↦ hseq_mono (Nat.succ_le_of_lt k.isLt) j
  have htight_biUnion : ∀ U : Finset (Fin m),
      ∑ j ∈ U.biUnion J, seq m j = macCapacity w (U.biUnion J) := by
    intro U
    induction U using Finset.induction with
    | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, macCapacity_empty]
    | @insert u U _ ih =>
      rw [Finset.biUnion_insert]
      exact sum_union_eq_macCapacity_of_tight hw (hseq_mem m) (hJ_tight_m u) ih
  have huniv_eq : Finset.univ.biUnion J = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨e j, by simpa only [Equiv.symm_apply_apply] using hJi (e j)⟩
  have htot := htight_biUnion Finset.univ
  rw [huniv_eq] at htot
  exact hlt_tot htot

end MaximalFaceAndTightness

section ThreeUserExample

/-- Three-user AWGN-MAC constraint matrix $M_3 \in \mathbb{R}^{7 \times 3}$ corresponding to the
seven nonempty subsets $\{1\}, \{2\}, \{3\}, \{1,2\}, \{1,3\}, \{2,3\}, \{1,2,3\}$. -/
def threeUserMacMatrix : Matrix (Fin 7) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 | 1, 1 | 2, 2 => 1
    | 3, 0 | 3, 1 => 1
    | 4, 0 | 4, 2 => 1
    | 5, 1 | 5, 2 => 1
    | 6, _ => 1
    | _, _ => 0

/-- Definitional equality for `PaperLib.InformationTheory.threeUserMacMatrix`. -/
theorem threeUserMacMatrix_def :
    threeUserMacMatrix = Matrix.of (fun (r : Fin 7) (c : Fin 3) ↦
      match r, c with
      | 0, 0 | 1, 1 | 2, 2 => (1 : ℝ)
      | 3, 0 | 3, 1 => 1
      | 4, 0 | 4, 2 => 1
      | 5, 1 | 5, 2 => 1
      | 6, _ => 1
      | _, _ => 0) := by
  rfl

/-- Three-user capacity right-hand side vector $\zeta_3 \in \mathbb{R}^7$. -/
noncomputable def threeUserMacRhs (w : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![macCapacity w {0}, macCapacity w {1}, macCapacity w {2},
    macCapacity w {0, 1}, macCapacity w {0, 2}, macCapacity w {1, 2},
    macCapacity w {0, 1, 2}]

/-- Definitional equality for `PaperLib.InformationTheory.threeUserMacRhs`. -/
theorem threeUserMacRhs_def (w : Fin 3 → ℝ) :
    threeUserMacRhs w =
      ![macCapacity w {0}, macCapacity w {1}, macCapacity w {2},
        macCapacity w {0, 1}, macCapacity w {0, 2}, macCapacity w {1, 2},
        macCapacity w {0, 1, 2}] := by
  rfl

/-- Equivalence between membership in `macCapacityRegion w` on `Fin 3` and the linear matrix
inequality `(∀ i, 0 ≤ α i) ∧ Matrix.mulVec threeUserMacMatrix α ≤ threeUserMacRhs w`. -/
theorem mem_macCapacityRegion_fin_three_iff (w : Fin 3 → ℝ) (α : Fin 3 → ℝ) :
    α ∈ macCapacityRegion w ↔
      (∀ i, 0 ≤ α i) ∧ Matrix.mulVec threeUserMacMatrix α ≤ threeUserMacRhs w := by
  rw [mem_macCapacityRegion_iff_nonempty]
  refine and_congr_right fun _ ↦ ?_
  rw [Pi.le_def]
  have hvec : (∀ r : Fin 7, Matrix.mulVec threeUserMacMatrix α r ≤ threeUserMacRhs w r) ↔
      α 0 ≤ macCapacity w {0} ∧ α 1 ≤ macCapacity w {1} ∧ α 2 ≤ macCapacity w {2} ∧
        α 0 + α 1 ≤ macCapacity w {0, 1} ∧ α 0 + α 2 ≤ macCapacity w {0, 2} ∧
        α 1 + α 2 ≤ macCapacity w {1, 2} ∧ α 0 + α 1 + α 2 ≤ macCapacity w {0, 1, 2} := by
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, threeUserMacMatrix_def, Matrix.of_apply, threeUserMacRhs,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num
  rw [hvec]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h {0} ⟨0, Finset.mem_singleton_self 0⟩
    · simpa using h {1} ⟨1, Finset.mem_singleton_self 1⟩
    · simpa using h {2} ⟨2, Finset.mem_singleton_self 2⟩
    · have h01 := h {0, 1} ⟨0, by simp⟩
      rw [Finset.sum_pair (by decide)] at h01
      exact h01
    · have h02 := h {0, 2} ⟨0, by simp⟩
      rw [Finset.sum_pair (by decide)] at h02
      exact h02
    · have h12 := h {1, 2} ⟨1, by simp⟩
      rw [Finset.sum_pair (by decide)] at h12
      exact h12
    · have h012 := h {0, 1, 2} ⟨0, by simp⟩
      have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      rw [huniv, Fin.sum_univ_three] at h012
      rw [huniv]
      linarith
  · rintro ⟨h0, h1, h2, h01, h02, h12, h012⟩ J hJ
    have hcases : J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} ∨
        J = {0, 1, 2} := by
      have hne : J ≠ ∅ := hJ.ne_empty
      revert J hne
      decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · rw [Finset.sum_pair (by decide)]; linarith
    · rw [Finset.sum_pair (by decide)]; linarith
    · rw [Finset.sum_pair (by decide)]; linarith
    · have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
      rw [huniv, Fin.sum_univ_three]
      rw [huniv] at h012
      linarith

/-- The $3 \times 3$ submatrix of `threeUserMacMatrix` formed by rows `![3, 4, 5]` (the three
two-user subsets) has determinant `-2`, witnessing that `threeUserMacMatrix` is not totally
unimodular. -/
theorem threeUserMacMatrix_submatrix_det_eq_neg_two :
    (threeUserMacMatrix.submatrix (![3, 4, 5] : Fin 3 → Fin 7) id).det = -2 := by
  rw [Matrix.det_fin_three]
  norm_num [threeUserMacMatrix]

end ThreeUserExample

end PaperLib.InformationTheory
