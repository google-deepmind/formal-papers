module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Olsen's Multifractal Hausdorff and Packing Measures

This module develops Olsen's multifractal generalization of Hausdorff and packing measures on
pseudometric and metric measurable spaces (L. Olsen, *Advances in Mathematics* 116 (1995), 82–196;
K. J. Falconer, *Techniques in Fractal Geometry*, 1997): ball weights
$\mu(\overline{B}(x, r))^q (2 r)^t \in [0, \infty]$, packing and centered Hausdorff pre-measures,
outer measures, and Borel measures $P_\mu^{q,t}, \mathcal{P}_\mu^{q,t},
\overline{\mathcal{H}}_\mu^{q,t}, \mathcal{H}_\mu^{q,t}$, Besicovitch comparison, and $q = 0$
bridges.

## References

* Bilel Selmi, *Multifractal dimensions for projections of measures*, arXiv:1806.04636 (2018)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric
section CenteredFamilies
variable {X : Type*} [PseudoMetricSpace X]

/-- Centered $\delta$-packing of $E \subseteq X$ by pairwise disjoint $\overline{B}(x_i, r_i)$. -/
def IsCenteredBallPacking (δ : ℝ) (E : Set X) (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) : Prop :=
  (∀ i ∈ I, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧ I.PairwiseDisjoint (fun i ↦ closedBall (x i) (r i))

/-- Definitional unfolding of `Metric.IsCenteredBallPacking`. -/
theorem isCenteredBallPacking_def (δ : ℝ) (E : Set X) (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) :
    IsCenteredBallPacking δ E I x r = ((∀ i ∈ I, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧
      I.PairwiseDisjoint (fun i ↦ closedBall (x i) (r i))) := by rfl

/-- Characterization of `Metric.IsCenteredBallPacking`. -/
@[simp, grind =] theorem isCenteredBallPacking_iff {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X}
    {r : ℕ → ℝ} : IsCenteredBallPacking δ E I x r ↔ (∀ i ∈ I, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧
      I.PairwiseDisjoint (fun i ↦ closedBall (x i) (r i)) := by rfl

/-- Empty centered $\delta$-packing of any set. -/
theorem isCenteredBallPacking_empty (δ : ℝ) (E : Set X) (x : ℕ → X) (r : ℕ → ℝ) :
    IsCenteredBallPacking δ E ∅ x r := ⟨fun _ h ↦ h.elim, pairwiseDisjoint_empty⟩

/-- Centers of a centered $\delta$-packing lie in $E$. -/
theorem IsCenteredBallPacking.center_mem {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallPacking δ E I x r) {i : ℕ} (hi : i ∈ I) : x i ∈ E := (h.1 i hi).1

/-- Radii of a centered $\delta$-packing are positive. -/
theorem IsCenteredBallPacking.radius_pos {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallPacking δ E I x r) {i : ℕ} (hi : i ∈ I) : 0 < r i := (h.1 i hi).2.1

/-- Radii of a centered $\delta$-packing are strictly below $\delta$. -/
theorem IsCenteredBallPacking.radius_lt {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallPacking δ E I x r) {i : ℕ} (hi : i ∈ I) : r i < δ := (h.1 i hi).2.2

/-- Closed balls of a centered $\delta$-packing are pairwise disjoint. -/
theorem IsCenteredBallPacking.pairwise_disjoint {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X}
    {r : ℕ → ℝ} (h : IsCenteredBallPacking δ E I x r) :
    I.PairwiseDisjoint (fun i ↦ closedBall (x i) (r i)) := h.2

/-- Monotonicity of `Metric.IsCenteredBallPacking` in $\delta$ and $E$. -/
theorem IsCenteredBallPacking.mono {δ₁ δ₂ : ℝ} {E F : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallPacking δ₁ E I x r) (hδ : δ₁ ≤ δ₂) (hEF : E ⊆ F) :
    IsCenteredBallPacking δ₂ F I x r :=
  ⟨fun _ hi ↦ ⟨hEF (h.center_mem hi), h.radius_pos hi, (h.radius_lt hi).trans_le hδ⟩, h.2⟩

/-- Restricting a centered $\delta$-packing to a subindex with centers in $A$. -/
theorem IsCenteredBallPacking.subset {δ : ℝ} {E A : Set X} {I J : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallPacking δ E I x r) (hJI : J ⊆ I) (hA : ∀ i ∈ J, x i ∈ A) :
    IsCenteredBallPacking δ A J x r :=
  ⟨fun i hi ↦ ⟨hA i hi, h.radius_pos (hJI hi), h.radius_lt (hJI hi)⟩, h.2.subset hJI⟩

/-- Centered $\delta$-covering of $E \subseteq X$ by $\overline{B}(x_i, r_i)$. -/
def IsCenteredBallCover (δ : ℝ) (E : Set X) (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) : Prop :=
  (∀ i ∈ I, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧ E ⊆ ⋃ i ∈ I, closedBall (x i) (r i)

/-- Definitional unfolding of `Metric.IsCenteredBallCover`. -/
theorem isCenteredBallCover_def (δ : ℝ) (E : Set X) (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) :
    IsCenteredBallCover δ E I x r = ((∀ i ∈ I, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧
      E ⊆ ⋃ i ∈ I, closedBall (x i) (r i)) := by rfl

/-- Characterization of `Metric.IsCenteredBallCover`. -/
@[simp, grind =] theorem isCenteredBallCover_iff {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X}
    {r : ℕ → ℝ} : IsCenteredBallCover δ E I x r ↔ (∀ i ∈ I, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧
      E ⊆ ⋃ i ∈ I, closedBall (x i) (r i) := by rfl

/-- Empty centered $\delta$-covering of $\emptyset$. -/
theorem isCenteredBallCover_empty (δ : ℝ) (x : ℕ → X) (r : ℕ → ℝ) :
    IsCenteredBallCover δ (∅ : Set X) ∅ x r := ⟨fun _ h ↦ h.elim, empty_subset _⟩

/-- Centers of a centered $\delta$-covering lie in $E$. -/
theorem IsCenteredBallCover.center_mem {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallCover δ E I x r) {i : ℕ} (hi : i ∈ I) : x i ∈ E := (h.1 i hi).1

/-- Radii of a centered $\delta$-covering are positive. -/
theorem IsCenteredBallCover.radius_pos {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallCover δ E I x r) {i : ℕ} (hi : i ∈ I) : 0 < r i := (h.1 i hi).2.1

/-- Radii of a centered $\delta$-covering are strictly below $\delta$. -/
theorem IsCenteredBallCover.radius_lt {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallCover δ E I x r) {i : ℕ} (hi : i ∈ I) : r i < δ := (h.1 i hi).2.2

/-- A centered $\delta$-covering covers $E$. -/
theorem IsCenteredBallCover.subset_iUnion {δ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallCover δ E I x r) : E ⊆ ⋃ i ∈ I, closedBall (x i) (r i) := h.2

/-- Monotonicity of `Metric.IsCenteredBallCover` in $\delta$. -/
theorem IsCenteredBallCover.mono_scale {δ₁ δ₂ : ℝ} {E : Set X} {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ}
    (h : IsCenteredBallCover δ₁ E I x r) (hδ : δ₁ ≤ δ₂) : IsCenteredBallCover δ₂ E I x r :=
  ⟨fun _ hi ↦ ⟨h.center_mem hi, h.radius_pos hi, (h.radius_lt hi).trans_le hδ⟩, h.2⟩

end CenteredFamilies
end Metric

namespace MeasureTheory
section Weight
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Olsen's multifractal weight $\mu(\overline{B}(x, r))^q (2 r)^t \in [0, \infty]$. -/
noncomputable def multifractalWeight (μ : Measure X) (q t : ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (closedBall x r) ^ q * ENNReal.ofReal (2 * r) ^ t

/-- Definitional unfolding of `MeasureTheory.multifractalWeight`. -/
theorem multifractalWeight_def (μ : Measure X) (q t : ℝ) (x : X) (r : ℝ) :
    multifractalWeight μ q t x r = μ (closedBall x r) ^ q * ENNReal.ofReal (2 * r) ^ t := by rfl

/-- At $q = 0$, `MeasureTheory.multifractalWeight` equals $(2 r)^t$. -/
@[simp] theorem multifractalWeight_zero_left (μ : Measure X) (t : ℝ) (x : X) (r : ℝ) :
    multifractalWeight μ 0 t x r = ENNReal.ofReal (2 * r) ^ t := by simp [multifractalWeight_def]

/-- For $q > 0$, a ball of $\mu$-measure zero has weight $0$. -/
theorem multifractalWeight_of_measure_eq_zero_of_pos {μ : Measure X} {q : ℝ} (hq : 0 < q) (t : ℝ)
    {x : X} {r : ℝ} (hμ : μ (closedBall x r) = 0) : multifractalWeight μ q t x r = 0 := by
  simp [multifractalWeight_def, hμ, ENNReal.zero_rpow_of_pos hq]

/-- For $q < 0$ and $r > 0$, a ball of $\mu$-measure zero has weight $\infty$. -/
theorem multifractalWeight_of_measure_eq_zero_of_neg {μ : Measure X} {q : ℝ} (hq : q < 0) (t : ℝ)
    {x : X} {r : ℝ} (hr : 0 < r) (hμ : μ (closedBall x r) = 0) :
    multifractalWeight μ q t x r = ⊤ := by
  have hpos : ENNReal.ofReal (2 * r) ^ t ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  rw [multifractalWeight_def, hμ, ENNReal.zero_rpow_of_neg hq, ENNReal.top_mul hpos]

/-- Scale comparison in $t$ for `MeasureTheory.multifractalWeight` when $s \le t$ and
$0 < r \le \delta$. -/
theorem multifractalWeight_le_mul_of_le (μ : Measure X) (q : ℝ) {s t : ℝ} (hst : s ≤ t)
    {x : X} {r δ : ℝ} (hr : 0 < r) (hrδ : r ≤ δ) :
    multifractalWeight μ q t x r ≤
      ENNReal.ofReal (2 * δ) ^ (t - s) * multifractalWeight μ q s x r := by
  have h2r : 0 < 2 * r := by positivity
  have hmul : ENNReal.ofReal (2 * r) ^ t ≤
      ENNReal.ofReal (2 * δ) ^ (t - s) * ENNReal.ofReal (2 * r) ^ s := by
    conv_lhs => rw [show t = (t - s) + s from (sub_add_cancel t s).symm]
    rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr h2r).ne' ENNReal.ofReal_ne_top]; gcongr
  calc
    multifractalWeight μ q t x r = μ (closedBall x r) ^ q * ENNReal.ofReal (2 * r) ^ t :=
      multifractalWeight_def ..
    _ ≤ μ (closedBall x r) ^ q *
        (ENNReal.ofReal (2 * δ) ^ (t - s) * ENNReal.ofReal (2 * r) ^ s) := by gcongr
    _ = ENNReal.ofReal (2 * δ) ^ (t - s) * multifractalWeight μ q s x r := by
      rw [multifractalWeight_def, mul_left_comm]

/-- Antitonicity of `MeasureTheory.multifractalWeight` in $t$ for radii $0 < r \le 1 / 2$. -/
theorem multifractalWeight_anti_exp (μ : Measure X) (q : ℝ) {s t : ℝ} (hst : s ≤ t)
    {x : X} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) :
    multifractalWeight μ q t x r ≤ multifractalWeight μ q s x r := by
  simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
    multifractalWeight_le_mul_of_le μ q hst hr hr1

end Weight

private lemma tsum_set_eq {A B : Set ℕ} (h : A = B) (f : ℕ → ℝ≥0∞) :
    (∑' i : A, f i.val) = ∑' i : B, f i.val := by subst h; rfl

private lemma tsum_iUnion_natPair_eq {ι : Type*} (k : ι → ℕ) (hk : Injective k)
    (I : ι → Set ℕ) (f : ι → ℕ → ℝ≥0∞) (g : ℕ → ℝ≥0∞)
    (hg : ∀ a i, i ∈ I a → g (Nat.pair (k a) i) = f a i) :
    (∑' m : ↥(⋃ a, Nat.pair (k a) '' I a), g m.val) = ∑' a, ∑' i : I a, f a i.val := by
  have hdisj : Set.univ.PairwiseDisjoint (fun a ↦ Nat.pair (k a) '' I a) :=
    fun _ _ _ _ hab ↦ disjoint_left.mpr fun _ ⟨_, _, ha⟩ ⟨_, _, hb⟩ ↦ hab (hk (by
      have := congrArg (Prod.fst ∘ Nat.unpair) (ha.trans hb.symm); simpa using this))
  rw [tsum_iUnion (f := g) hdisj]; refine tsum_congr fun a ↦ ?_
  let e : ↥(I a) ≃ ↥(Nat.pair (k a) '' I a) :=
    { toFun := fun i ↦ ⟨Nat.pair (k a) i.val, i.val, i.property, rfl⟩
      invFun := fun m ↦ ⟨(Nat.unpair m.val).2, by
        obtain ⟨x, hx, hm⟩ := m.property; rw [← hm, Nat.unpair_pair]; exact hx⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext (by obtain ⟨x, _, rfl⟩ := hm; simp) }
  rw [← e.tsum_eq]; exact tsum_congr fun i ↦ hg a i.val i.property

private lemma exists_scale_mul_rpow_le {s t : ℝ} (hst : s < t) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ c → ENNReal.ofReal (2 * δ) ^ (t - s) * M ≤ ε := by
  have hMp1 : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hM, ENNReal.one_ne_top⟩
  let Mr : ℝ := (M + 1).toReal
  have hMr_pos : 0 < Mr := ENNReal.toReal_pos (by simp) hMp1
  have hts : 0 < t - s := sub_pos.mpr hst
  let c : ℝ := ((ε : ℝ) / Mr) ^ (t - s)⁻¹ / 2
  have hdiv : 0 < (ε : ℝ) / Mr := div_pos hε hMr_pos
  refine ⟨c, div_pos (Real.rpow_pos_of_pos hdiv _) zero_lt_two, fun δ _ hδc ↦ ?_⟩
  have h2c : 2 * c = ((ε : ℝ) / Mr) ^ (t - s)⁻¹ := by dsimp [c]; ring
  refine (mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hts.le)
    (le_self_add (b := 1))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hdiv _), ← Real.rpow_mul hdiv.le,
    inv_mul_cancel₀ hts.ne', Real.rpow_one, (ENNReal.ofReal_toReal hMp1).symm,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hMr_pos.ne', ENNReal.ofReal_coe_nnreal]

private lemma exists_pos_dist_of_areSeparated {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (hAB : AreSeparated A B) : ∃ η : ℝ, 0 < η ∧ ∀ a ∈ A, ∀ b ∈ B, η ≤ dist a b := by
  rcases hAB with ⟨r₀, hr₀_ne, hr₀⟩
  have hpos : 0 < min r₀ 1 := lt_min (pos_iff_ne_zero.mpr hr₀_ne) zero_lt_one
  have htop : min r₀ 1 ≠ ⊤ := ((min_le_right r₀ 1).trans_lt ENNReal.one_lt_top).ne
  refine ⟨(min r₀ 1).toReal, ENNReal.toReal_pos hpos.ne' htop, fun a ha b hb ↦ ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((min_le_left r₀ 1).trans ((hr₀ a ha b hb).trans_eq (edist_dist a b)))).trans_eq
    (ENNReal.toReal_ofReal dist_nonneg)

private lemma add_iSup_le_of_le {ι : Sort*} {c M : ℝ≥0∞} {g : ι → ℝ≥0∞}
    (hc : c ≤ M) (h : ∀ i, c + g i ≤ M) : c + (⨆ i, g i) ≤ M := by
  rcases isEmpty_or_nonempty ι with _ | _; · simpa using hc
  rw [ENNReal.add_iSup]; exact iSup_le h

private lemma iSup_add_le_of_le {ι : Sort*} {c M : ℝ≥0∞} {f : ι → ℝ≥0∞}
    (hc : c ≤ M) (h : ∀ i, f i + c ≤ M) : (⨆ i, f i) + c ≤ M := by
  rcases isEmpty_or_nonempty ι with _ | _; · simpa using hc
  rw [ENNReal.iSup_add]; exact iSup_le h

private lemma toMeasure_mono_of_outer {X : Type*} [MeasurableSpace X]
    {m₁ m₂ : OuterMeasure X} (h₁ : ‹MeasurableSpace X› ≤ m₁.caratheodory)
    (h₂ : ‹MeasurableSpace X› ≤ m₂.caratheodory) (hle : ∀ B, m₁ B ≤ m₂ B) (E : Set X) :
    m₁.toMeasure h₁ E ≤ m₂.toMeasure h₂ E := by
  rw [← Measure.coe_toOuterMeasure, ← Measure.coe_toOuterMeasure, toMeasure_toOuterMeasure,
    toMeasure_toOuterMeasure, OuterMeasure.trim_eq_iInf, OuterMeasure.trim_eq_iInf]
  exact iInf_mono fun B ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ hle B

private lemma toMeasure_zero_or_top_of_outer {X : Type*} [MeasurableSpace X]
    {m_t m_s : OuterMeasure X} (ht : ‹MeasurableSpace X› ≤ m_t.caratheodory)
    (hs : ‹MeasurableSpace X› ≤ m_s.caratheodory)
    (h0 : ∀ B, m_t B = 0 ∨ m_s B = ⊤) (E : Set X) :
    m_t.toMeasure ht E = 0 ∨ m_s.toMeasure hs E = ⊤ := by
  rw [or_iff_not_imp_right]; intro hs_ne
  obtain ⟨B, hEB, hBm, hBs⟩ := exists_measurable_superset (m_s.toMeasure hs) E
  have hB_out : m_s B ≠ ⊤ := by rwa [← toMeasure_apply m_s hs hBm, hBs]
  exact le_antisymm ((measure_mono hEB).trans_eq
    ((toMeasure_apply m_t ht hBm).trans ((h0 B).resolve_right hB_out))) zero_le

section MultifractalPacking
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- $\delta$-approximating $(q, t)$-multifractal packing pre-measure of $E \subseteq X$. -/
noncomputable def multifractalPackingPreMeasureAux (μ : Measure X) (q t δ : ℝ)
    (E : Set X) : ℝ≥0∞ :=
  ⨆ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) (_ : IsCenteredBallPacking δ E I x r),
    ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)

/-- Olsen's $(q, t)$-multifractal packing pre-measure $P_\mu^{q,t}(E)$. -/
noncomputable def multifractalPackingPreMeasure (μ : Measure X) (q t : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (δ : ℝ) (_ : 0 < δ), multifractalPackingPreMeasureAux μ q t δ E

/-- Definitional unfolding of `MeasureTheory.multifractalPackingPreMeasureAux`. -/
theorem multifractalPackingPreMeasureAux_def (μ : Measure X) (q t δ : ℝ) (E : Set X) :
    multifractalPackingPreMeasureAux μ q t δ E =
      ⨆ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) (_ : IsCenteredBallPacking δ E I x r),
        ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val) := by rfl

/-- Definitional unfolding of `MeasureTheory.multifractalPackingPreMeasure`. -/
theorem multifractalPackingPreMeasure_def (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalPackingPreMeasure μ q t E =
      ⨅ δ > 0, multifractalPackingPreMeasureAux μ q t δ E := by rfl

/-- Any centered $\delta$-packing bounds `multifractalPackingPreMeasureAux` from below. -/
theorem le_multifractalPackingPreMeasureAux {μ : Measure X} {q t δ : ℝ} {E : Set X}
    {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ} (hp : IsCenteredBallPacking δ E I x r) :
    (∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)) ≤
      multifractalPackingPreMeasureAux μ q t δ E := by
  rw [multifractalPackingPreMeasureAux_def]; exact le_iSup₂_of_le I x <| le_iSup₂_of_le r hp le_rfl

/-- Upper bound criterion for `multifractalPackingPreMeasureAux`. -/
theorem multifractalPackingPreMeasureAux_le {μ : Measure X} {q t δ : ℝ} {E : Set X} {B : ℝ≥0∞}
    (h : ∀ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ), IsCenteredBallPacking δ E I x r →
      (∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)) ≤ B) :
    multifractalPackingPreMeasureAux μ q t δ E ≤ B := by
  rw [multifractalPackingPreMeasureAux_def]; exact iSup₂_le fun I x ↦ iSup₂_le fun r hp ↦ h I x r hp

/-- For every $\delta > 0$, $P_\mu^{q,t}(E) \le P_{\mu,\delta}^{q,t}(E)$. -/
theorem multifractalPackingPreMeasure_le_aux (μ : Measure X) (q t : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (E : Set X) :
    multifractalPackingPreMeasure μ q t E ≤ multifractalPackingPreMeasureAux μ q t δ E := by
  rw [multifractalPackingPreMeasure_def]; exact iInf₂_le δ hδ

/-- Characterization of `multifractalPackingPreMeasureAux` via finite centered $\delta$-packings.
-/
theorem multifractalPackingPreMeasureAux_eq_iSup_fin (μ : Measure X) (q t δ : ℝ) (E : Set X) :
    multifractalPackingPreMeasureAux μ q t δ E =
      ⨆ (n : ℕ) (x : Fin n → X) (r : Fin n → ℝ)
        (_ : (∀ i, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧
          Pairwise (Function.onFun Disjoint fun i ↦ closedBall (x i) (r i))),
        ∑ i : Fin n, multifractalWeight μ q t (x i) (r i) := by
  refine le_antisymm (multifractalPackingPreMeasureAux_le fun I x r hp ↦ ?_)
    (iSup₂_le fun n x ↦ iSup₂_le fun r hfin ↦ ?_)
  · rw [tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    let e : Fin s.card ≃ s := (Finset.equivFin s).symm
    have hfin : (∀ k : Fin s.card, x (e k).val.val ∈ E ∧ 0 < r (e k).val.val ∧
        r (e k).val.val < δ) ∧
        Pairwise (Function.onFun Disjoint fun k ↦ closedBall (x (e k).val.val) (r (e k).val.val)) :=
      ⟨fun k ↦ hp.1 _ (e k).val.property, fun _ _ hk ↦ hp.pairwise_disjoint (e _).val.property
          (e _).val.property
        (Subtype.coe_injective.ne (Subtype.coe_injective.ne (e.injective.ne hk)))⟩
    refine le_iSup₂_of_le s.card (fun k ↦ x (e k).val.val) <|
      le_iSup₂_of_le (fun k ↦ r (e k).val.val) hfin ?_
    rw [← Finset.sum_coe_sort s]
    exact (e.sum_comp fun i : s ↦ multifractalWeight μ q t (x i.val.val) (r i.val.val)).ge
  · cases n with
    | zero => simp
    | succ m =>
      let x' : ℕ → X := fun i ↦ x ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      let r' : ℕ → ℝ := fun i ↦ r ⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hidx (i : ℕ) (hi : i ∈ Set.Iio (m + 1)) :
          (⟨min i m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) = ⟨i, hi⟩ :=
        Fin.ext (min_eq_left (Nat.lt_succ_iff.mp hi))
      have hp' : IsCenteredBallPacking δ E (Set.Iio (m + 1)) x' r' :=
        ⟨fun i hi ↦ by simpa [x', r', hidx i hi] using hfin.1 ⟨i, hi⟩, fun i hi j hj hij ↦ by
          simpa [Function.onFun, x', r', hidx i hi, hidx j hj] using hfin.2 (Fin.ne_of_val_ne hij)⟩
      let e : Fin (m + 1) ≃ Set.Iio (m + 1) :=
        ⟨fun k ↦ ⟨k.val, k.isLt⟩, fun i ↦ ⟨i.val, i.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsum : (∑ k : Fin (m + 1), multifractalWeight μ q t (x k) (r k)) =
          ∑' i : Set.Iio (m + 1), multifractalWeight μ q t (x' i.val) (r' i.val) := by
        rw [Fintype.sum_equiv e _ (fun i ↦ multifractalWeight μ q t (x' i.val) (r' i.val))
          (fun k ↦ by simp [e, x', r', hidx k.val k.isLt])]
        exact (tsum_eq_sum fun i hi ↦ (hi (Finset.mem_univ i)).elim).symm
      exact hsum ▸ le_multifractalPackingPreMeasureAux hp'

/-- At $E = \emptyset$, `multifractalPackingPreMeasureAux` vanishes. -/
@[simp] theorem multifractalPackingPreMeasureAux_empty (μ : Measure X) (q t δ : ℝ) :
    multifractalPackingPreMeasureAux μ q t δ (∅ : Set X) = 0 := by
  refine le_antisymm (multifractalPackingPreMeasureAux_le fun I _ _ hp ↦ ?_) zero_le
  have hI : I = ∅ := eq_empty_of_forall_notMem fun _ hi ↦ hp.center_mem hi; subst hI; simp

/-- At $E = \emptyset$, `multifractalPackingPreMeasure` vanishes. -/
@[simp] theorem multifractalPackingPreMeasure_empty (μ : Measure X) (q t : ℝ) :
    multifractalPackingPreMeasure μ q t (∅ : Set X) = 0 :=
  le_antisymm ((multifractalPackingPreMeasure_le_aux μ q t zero_lt_one _).trans_eq
    (multifractalPackingPreMeasureAux_empty μ q t 1)) zero_le

/-- Set monotonicity of `multifractalPackingPreMeasureAux`. -/
@[gcongr] theorem multifractalPackingPreMeasureAux_mono_set {μ : Measure X} {q t δ : ℝ}
    {E F : Set X} (hEF : E ⊆ F) :
    multifractalPackingPreMeasureAux μ q t δ E ≤ multifractalPackingPreMeasureAux μ q t δ F :=
  multifractalPackingPreMeasureAux_le fun _ _ _ hp ↦
    le_multifractalPackingPreMeasureAux (hp.mono le_rfl hEF)

/-- Set monotonicity of `multifractalPackingPreMeasure`. -/
@[gcongr] theorem multifractalPackingPreMeasure_mono {μ : Measure X} {q t : ℝ} {E F : Set X}
    (hEF : E ⊆ F) :
    multifractalPackingPreMeasure μ q t E ≤ multifractalPackingPreMeasure μ q t F := by
  rw [multifractalPackingPreMeasure_def, multifractalPackingPreMeasure_def]
  exact iInf₂_mono fun _ _ ↦ multifractalPackingPreMeasureAux_mono_set hEF

/-- Scale monotonicity of `multifractalPackingPreMeasureAux`. -/
@[gcongr] theorem multifractalPackingPreMeasureAux_mono_scale {μ : Measure X} {q t δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (E : Set X) :
    multifractalPackingPreMeasureAux μ q t δ₁ E ≤ multifractalPackingPreMeasureAux μ q t δ₂ E :=
  multifractalPackingPreMeasureAux_le fun _ _ _ hp ↦
    le_multifractalPackingPreMeasureAux (hp.mono hδ Subset.rfl)

/-- Binary subadditivity of `multifractalPackingPreMeasureAux`. -/
theorem multifractalPackingPreMeasureAux_union_le (μ : Measure X) (q t δ : ℝ) (E F : Set X) :
    multifractalPackingPreMeasureAux μ q t δ (E ∪ F) ≤
      multifractalPackingPreMeasureAux μ q t δ E + multifractalPackingPreMeasureAux μ q t δ F := by
  refine multifractalPackingPreMeasureAux_le fun I x r hp ↦ ?_
  let IE : Set ℕ := {i ∈ I | x i ∈ E}; let IF : Set ℕ := {i ∈ I | x i ∉ E}
  have hpart : I = IE ∪ IF := by
    ext i; exact ⟨fun hi ↦ by by_cases hE : x i ∈ E <;> simp [IE, IF, hi, hE],
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint IE IF := disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hpE : IsCenteredBallPacking δ E IE x r := hp.subset (fun _ h ↦ h.1) fun _ h ↦ h.2
  have hpF : IsCenteredBallPacking δ F IF x r :=
    hp.subset (fun _ h ↦ h.1) fun _ h ↦ (hp.center_mem h.1).resolve_left h.2
  calc
    (∑' i : I, multifractalWeight μ q t (x i.val) (r i.val))
      = ∑' i : ↑(IE ∪ IF), multifractalWeight μ q t (x i.val) (r i.val) :=
        tsum_set_eq hpart fun i ↦ multifractalWeight μ q t (x i) (r i)
    _ = (∑' i : IE, multifractalWeight μ q t (x i.val) (r i.val)) +
        ∑' i : IF, multifractalWeight μ q t (x i.val) (r i.val) :=
        tsum_union_of_disjoint (f := fun i ↦ multifractalWeight μ q t (x i) (r i)) hdisj
    _ ≤ multifractalPackingPreMeasureAux μ q t δ E +
        multifractalPackingPreMeasureAux μ q t δ F :=
      add_le_add (le_multifractalPackingPreMeasureAux hpE) (le_multifractalPackingPreMeasureAux hpF)

/-- Binary subadditivity of `multifractalPackingPreMeasure`. -/
theorem multifractalPackingPreMeasure_union_le (μ : Measure X) (q t : ℝ) (E F : Set X) :
    multifractalPackingPreMeasure μ q t (E ∪ F) ≤
      multifractalPackingPreMeasure μ q t E + multifractalPackingPreMeasure μ q t F := by
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  rw [multifractalPackingPreMeasure_def μ q t E, multifractalPackingPreMeasure_def μ q t F,
    iInf_subtype', iInf_subtype', ENNReal.iInf_add]
  refine le_iInf fun ⟨δ₁, hδ₁⟩ ↦ ?_; rw [ENNReal.add_iInf]
  refine le_iInf fun ⟨δ₂, hδ₂⟩ ↦
    ((multifractalPackingPreMeasure_le_aux μ q t (lt_min hδ₁ hδ₂) _).trans
      (multifractalPackingPreMeasureAux_union_le μ q t _ E F)).trans
      (add_le_add (multifractalPackingPreMeasureAux_mono_scale (min_le_left _ _) E)
        (multifractalPackingPreMeasureAux_mono_scale (min_le_right _ _) F))

/-- Exponent antitonicity of `multifractalPackingPreMeasure`. -/
theorem multifractalPackingPreMeasure_anti_exp (μ : Measure X) (q : ℝ) {s t : ℝ} (hs : s ≤ t)
    (E : Set X) :
    multifractalPackingPreMeasure μ q t E ≤ multifractalPackingPreMeasure μ q s E := by
  rw [multifractalPackingPreMeasure_def μ q s E]; refine le_iInf₂ fun δ hδ ↦ ?_
  refine (multifractalPackingPreMeasure_le_aux μ q t (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))
    E).trans (multifractalPackingPreMeasureAux_le fun I x r hp ↦ ?_)
  exact (tsum_le_tsum fun i ↦ multifractalWeight_anti_exp μ q hs (hp.radius_pos i.property)
    ((hp.radius_lt i.property).le.trans (min_le_right _ _))).trans
    ((le_multifractalPackingPreMeasureAux hp).trans
      (multifractalPackingPreMeasureAux_mono_scale (min_le_left _ _) E))

/-- Critical-exponent vanishing for `multifractalPackingPreMeasure`. -/
theorem multifractalPackingPreMeasure_eq_zero_of_lt {μ : Measure X} {q s t : ℝ} (hst : s < t)
    {E : Set X} (h : multifractalPackingPreMeasure μ q s E ≠ ⊤) :
    multifractalPackingPreMeasure μ q t E = 0 := by
  have hlt : multifractalPackingPreMeasure μ q s E < ⊤ := lt_top_iff_ne_top.mpr h
  simp only [multifractalPackingPreMeasure_def, iInf_lt_iff, exists_prop] at hlt
  rcases hlt with ⟨δ₀, hδ₀_pos, hδ₀_lt⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le; rw [zero_add]
  obtain ⟨c, hc_pos, hbd⟩ := exists_scale_mul_rpow_le hst hδ₀_lt.ne hε
  let δ : ℝ := min δ₀ c; have hδ_pos : 0 < δ := lt_min hδ₀_pos hc_pos
  refine (multifractalPackingPreMeasure_le_aux μ q t hδ_pos E).trans ?_
  refine (multifractalPackingPreMeasureAux_le fun I x r hp ↦ ?_).trans
    (hbd δ hδ_pos (min_le_right _ _))
  have hsum_le : (∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)) ≤
      ENNReal.ofReal (2 * δ) ^ (t - s) *
        ∑' i : I, multifractalWeight μ q s (x i.val) (r i.val) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ multifractalWeight_le_mul_of_le μ q hst.le
      (hp.radius_pos i.property) (hp.radius_lt i.property).le
  exact hsum_le.trans (mul_le_mul' le_rfl
    (le_multifractalPackingPreMeasureAux (hp.mono (min_le_left _ _) Subset.rfl)))

/-- Zero-or-infinity dichotomy across exponents for `multifractalPackingPreMeasure`. -/
theorem multifractalPackingPreMeasure_zero_or_top {μ : Measure X} {q s t : ℝ} (hst : s < t)
    (E : Set X) :
    multifractalPackingPreMeasure μ q t E = 0 ∨ multifractalPackingPreMeasure μ q s E = ⊤ :=
  or_iff_not_imp_right.mpr (multifractalPackingPreMeasure_eq_zero_of_lt hst)

/-- Superadditivity of `multifractalPackingPreMeasure` across metrically separated sets. -/
theorem multifractalPackingPreMeasure_inter_add_inter_le_of_areSeparated (μ : Measure X)
    (q t : ℝ) {A B : Set X} (hAB : AreSeparated A B) (S : Set X) :
    multifractalPackingPreMeasure μ q t (S ∩ A) + multifractalPackingPreMeasure μ q t (S ∩ B) ≤
      multifractalPackingPreMeasure μ q t S := by
  obtain ⟨η, hη_pos, hsep⟩ := exists_pos_dist_of_areSeparated hAB
  have haux : ∀ δ > 0, 2 * δ < η →
      multifractalPackingPreMeasureAux μ q t δ (S ∩ A) +
        multifractalPackingPreMeasureAux μ q t δ (S ∩ B) ≤
        multifractalPackingPreMeasureAux μ q t δ S := by
    intro δ _ h2δ
    have hA_le := multifractalPackingPreMeasureAux_mono_set (μ := μ) (q := q) (t := t) (δ := δ)
      (inter_subset_left (s := S) (t := A))
    have hB_le := multifractalPackingPreMeasureAux_mono_set (μ := μ) (q := q) (t := t) (δ := δ)
      (inter_subset_left (s := S) (t := B))
    rw [multifractalPackingPreMeasureAux_def μ q t δ (S ∩ A),
      multifractalPackingPreMeasureAux_def μ q t δ (S ∩ B)]
    refine iSup_add_le_of_le hB_le fun I₁ ↦ iSup_add_le_of_le hB_le fun x₁ ↦
      iSup_add_le_of_le hB_le fun r₁ ↦ iSup_add_le_of_le hB_le fun hp₁ ↦ ?_
    have hsum₁_le := (le_multifractalPackingPreMeasureAux hp₁).trans hA_le
    refine add_iSup_le_of_le hsum₁_le fun I₂ ↦ add_iSup_le_of_le hsum₁_le fun x₂ ↦
      add_iSup_le_of_le hsum₁_le fun r₂ ↦ add_iSup_le_of_le hsum₁_le fun hp₂ ↦ ?_
    let Ib : Bool → Set ℕ := fun b ↦ cond b I₂ I₁
    let x' : ℕ → X := fun m ↦ if (Nat.unpair m).1 = 0 then x₁ (Nat.unpair m).2
      else x₂ (Nat.unpair m).2
    let r' : ℕ → ℝ := fun m ↦ if (Nat.unpair m).1 = 0 then r₁ (Nat.unpair m).2
      else r₂ (Nat.unpair m).2
    have hcross : ∀ i ∈ I₁, ∀ j ∈ I₂,
        Disjoint (closedBall (x₁ i) (r₁ i)) (closedBall (x₂ j) (r₂ j)) := fun i hi j hj ↦
      disjoint_left.mpr fun z hzi hzj ↦ by
        rw [mem_closedBall] at hzi hzj
        have htri := dist_triangle (x₁ i) z (x₂ j); rw [dist_comm (x₁ i) z] at htri
        linarith [hsep (x₁ i) (hp₁.center_mem hi).2 (x₂ j) (hp₂.center_mem hj).2,
          hp₁.radius_lt hi, hp₂.radius_lt hj]
    have hp : IsCenteredBallPacking δ S (⋃ b : Bool, Nat.pair (cond b 1 0) '' Ib b) x' r' := by
      refine ⟨fun m hm ↦ ?_, fun m hm n hn hmn ↦ ?_⟩
      · obtain ⟨b, i, hi, rfl⟩ := mem_iUnion.mp hm
        cases b
        · simpa [Ib, x', r'] using ⟨(hp₁.center_mem hi).1, hp₁.radius_pos hi, hp₁.radius_lt hi⟩
        · simpa [Ib, x', r'] using ⟨(hp₂.center_mem hi).1, hp₂.radius_pos hi, hp₂.radius_lt hi⟩
      · obtain ⟨b₁, i, hi, rfl⟩ := mem_iUnion.mp hm
        obtain ⟨b₂, j, hj, rfl⟩ := mem_iUnion.mp hn
        cases b₁ <;> cases b₂
        · simpa [Function.onFun, x', r'] using
            hp₁.pairwise_disjoint hi hj fun h ↦ hmn (congrArg (Nat.pair 0) h)
        · simpa [Function.onFun, x', r'] using hcross i hi j hj
        · simpa [Function.onFun, x', r'] using (hcross j hj i hi).symm
        · simpa [Function.onFun, x', r'] using
            hp₂.pairwise_disjoint hi hj fun h ↦ hmn (congrArg (Nat.pair 1) h)
    have hsum_eq : (∑' m : ↥(⋃ b : Bool, Nat.pair (cond b 1 0) '' Ib b),
          multifractalWeight μ q t (x' m.val) (r' m.val)) =
        (∑' i : I₁, multifractalWeight μ q t (x₁ i.val) (r₁ i.val)) +
          ∑' j : I₂, multifractalWeight μ q t (x₂ j.val) (r₂ j.val) := by
      rw [tsum_iUnion_natPair_eq (fun b : Bool ↦ cond b 1 0)
          (fun a b h ↦ by cases a <;> cases b <;> simp_all) Ib
          (fun b i ↦ multifractalWeight μ q t (cond b (x₂ i) (x₁ i)) (cond b (r₂ i) (r₁ i)))
          (fun m ↦ multifractalWeight μ q t (x' m) (r' m))
          (fun b i _ ↦ by cases b <;> simp [x', r']),
        tsum_eq_sum (s := Finset.univ) (fun b hb ↦ (hb (Finset.mem_univ b)).elim),
        Fintype.sum_bool, add_comm]
      rfl
    exact hsum_eq ▸ le_multifractalPackingPreMeasureAux hp
  rw [multifractalPackingPreMeasure_def μ q t S]; refine le_iInf₂ fun δ' hδ' ↦ ?_
  let δ : ℝ := min δ' (η / 4); have hδ_pos : 0 < δ := lt_min hδ' (by linarith)
  exact ((add_le_add (multifractalPackingPreMeasure_le_aux μ q t hδ_pos _)
      (multifractalPackingPreMeasure_le_aux μ q t hδ_pos _)).trans
    (haux δ hδ_pos (by linarith [min_le_right δ' (η / 4)]))).trans
    (multifractalPackingPreMeasureAux_mono_scale (min_le_left _ _) S)

/-- Olsen's $(q, t)$-multifractal packing outer measure $\mathcal{P}_\mu^{q,t}$ on $X$. -/
noncomputable def multifractalPackingOuterMeasure (μ : Measure X) (q t : ℝ) : OuterMeasure X :=
  OuterMeasure.ofFunction (multifractalPackingPreMeasure μ q t)
    (multifractalPackingPreMeasure_empty μ q t)

/-- Definitional unfolding of `MeasureTheory.multifractalPackingOuterMeasure`. -/
theorem multifractalPackingOuterMeasure_def (μ : Measure X) (q t : ℝ) :
    (multifractalPackingOuterMeasure μ q t : OuterMeasure X) =
      OuterMeasure.ofFunction (multifractalPackingPreMeasure μ q t)
        (multifractalPackingPreMeasure_empty μ q t) := by rfl

/-- Evaluation of `multifractalPackingOuterMeasure` via countable coverings. -/
@[grind =] theorem multifractalPackingOuterMeasure_apply (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalPackingOuterMeasure μ q t E =
      ⨅ (u : ℕ → Set X) (_ : E ⊆ ⋃ n, u n),
        ∑' n, multifractalPackingPreMeasure μ q t (u n) := by
  rw [multifractalPackingOuterMeasure_def, OuterMeasure.ofFunction_apply]

/-- Upper bound: $\mathcal{P}_\mu^{q,t}(E) \le P_\mu^{q,t}(E)$. -/
theorem multifractalPackingOuterMeasure_le_preMeasure (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalPackingOuterMeasure μ q t E ≤ multifractalPackingPreMeasure μ q t E := by
  rw [multifractalPackingOuterMeasure_def]; exact OuterMeasure.ofFunction_le E

/-- Exponent antitonicity of `multifractalPackingOuterMeasure`. -/
theorem multifractalPackingOuterMeasure_anti_exp (μ : Measure X) (q : ℝ) {s t : ℝ} (hs : s ≤ t)
    (E : Set X) :
    multifractalPackingOuterMeasure μ q t E ≤ multifractalPackingOuterMeasure μ q s E := by
  rw [multifractalPackingOuterMeasure_apply, multifractalPackingOuterMeasure_apply]
  exact iInf₂_mono fun u _ ↦ tsum_le_tsum fun n ↦
    multifractalPackingPreMeasure_anti_exp μ q hs (u n)

/-- Zero-or-infinity dichotomy across exponents for `multifractalPackingOuterMeasure`. -/
theorem multifractalPackingOuterMeasure_zero_or_top {μ : Measure X} {q s t : ℝ} (hst : s < t)
    (E : Set X) :
    multifractalPackingOuterMeasure μ q t E = 0 ∨ multifractalPackingOuterMeasure μ q s E = ⊤ := by
  rw [or_iff_not_imp_right]; intro hs_ne
  obtain ⟨u, hEu, hsum_lt⟩ : ∃ u : ℕ → Set X,
      E ⊆ ⋃ n, u n ∧ (∑' n, multifractalPackingPreMeasure μ q s (u n)) < ⊤ := by
    simpa only [multifractalPackingOuterMeasure_apply, iInf_lt_top, exists_prop] using
      lt_top_iff_ne_top.mpr hs_ne
  refine le_antisymm (((measure_mono hEu).trans (measure_iUnion_le u)).trans ?_) zero_le
  refine (tsum_le_tsum fun n ↦ multifractalPackingOuterMeasure_le_preMeasure μ q t (u n)).trans_eq
    (tsum_eq_zero_iff.mpr fun n ↦ multifractalPackingPreMeasure_eq_zero_of_lt hst ?_)
  exact ((le_tsum (fun k ↦ multifractalPackingPreMeasure μ q s (u k)) n).trans_lt hsum_lt).ne

/-- Metric additivity of `multifractalPackingOuterMeasure` on separated sets. -/
theorem multifractalPackingOuterMeasure_union_of_areSeparated (μ : Measure X) (q t : ℝ)
    {A B : Set X} (hAB : AreSeparated A B) :
    multifractalPackingOuterMeasure μ q t (A ∪ B) =
      multifractalPackingOuterMeasure μ q t A + multifractalPackingOuterMeasure μ q t B := by
  refine le_antisymm (measure_union_le A B) ?_
  rw [multifractalPackingOuterMeasure_apply μ q t (A ∪ B)]; refine le_iInf₂ fun u hu ↦ ?_
  have huA : A ⊆ ⋃ n, u n ∩ A := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hu (Or.inl hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  have huB : B ⊆ ⋃ n, u n ∩ B := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hu (Or.inr hx)); mem_iUnion.mpr ⟨n, hn, hx⟩
  rw [multifractalPackingOuterMeasure_apply μ q t A, multifractalPackingOuterMeasure_apply μ q t B]
  exact ((add_le_add (iInf₂_le (fun n ↦ u n ∩ A) huA)
    (iInf₂_le (fun n ↦ u n ∩ B) huB)).trans_eq tsum_add.symm).trans
    (tsum_le_tsum fun n ↦
      multifractalPackingPreMeasure_inter_add_inter_le_of_areSeparated μ q t hAB (u n))

end MultifractalPacking

section MultifractalPackingMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- On any metric space, `multifractalPackingOuterMeasure` is a metric outer measure. -/
theorem isMetric_multifractalPackingOuterMeasure (μ : Measure X) (q t : ℝ) :
    (multifractalPackingOuterMeasure μ q t : OuterMeasure X).IsMetric :=
  fun _ _ ↦ multifractalPackingOuterMeasure_union_of_areSeparated μ q t

/-- Every Borel subset is Carathéodory measurable for `multifractalPackingOuterMeasure`. -/
theorem borel_le_caratheodory_multifractalPackingOuterMeasure (μ : Measure X) (q t : ℝ) :
    borel X ≤ (multifractalPackingOuterMeasure μ q t : OuterMeasure X).caratheodory :=
  (isMetric_multifractalPackingOuterMeasure μ q t).borel_le_caratheodory

/-- Every measurable set of a Borel metric space is Carathéodory measurable for
`multifractalPackingOuterMeasure`. -/
theorem le_caratheodory_multifractalPackingOuterMeasure [BorelSpace X] (μ : Measure X) (q t : ℝ) :
    ‹MeasurableSpace X› ≤ (multifractalPackingOuterMeasure μ q t : OuterMeasure X).caratheodory :=
  (isMetric_multifractalPackingOuterMeasure μ q t).le_caratheodory

/-- Olsen's $(q, t)$-multifractal packing Borel measure on a Borel metric space. -/
noncomputable def multifractalPackingMeasure [BorelSpace X] (μ : Measure X) (q t : ℝ) :
    Measure X :=
  (multifractalPackingOuterMeasure μ q t).toMeasure
    (le_caratheodory_multifractalPackingOuterMeasure μ q t)

/-- Definitional unfolding of `MeasureTheory.multifractalPackingMeasure`. -/
theorem multifractalPackingMeasure_def [BorelSpace X] (μ : Measure X) (q t : ℝ) :
    (multifractalPackingMeasure μ q t : Measure X) =
      (multifractalPackingOuterMeasure μ q t).toMeasure
        (le_caratheodory_multifractalPackingOuterMeasure μ q t) := by rfl

/-- The outer measure is always bounded above by `multifractalPackingMeasure`. -/
theorem multifractalPackingOuterMeasure_le_multifractalPackingMeasure [BorelSpace X]
    (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalPackingOuterMeasure μ q t E ≤ multifractalPackingMeasure μ q t E := by
  rw [multifractalPackingMeasure_def]; exact le_toMeasure_apply _ _ E

/-- Evaluation of `multifractalPackingMeasure` on measurable sets. -/
theorem multifractalPackingMeasure_apply [BorelSpace X] (μ : Measure X) (q t : ℝ) {E : Set X}
    (hE : MeasurableSet E) :
    multifractalPackingMeasure μ q t E = multifractalPackingOuterMeasure μ q t E := by
  rw [multifractalPackingMeasure_def, toMeasure_apply _ _ hE]

/-- On measurable sets, `multifractalPackingMeasure` is bounded by `multifractalPackingPreMeasure`.
-/
theorem multifractalPackingMeasure_le_preMeasure [BorelSpace X] (μ : Measure X) (q t : ℝ)
    {E : Set X} (hE : MeasurableSet E) :
    multifractalPackingMeasure μ q t E ≤ multifractalPackingPreMeasure μ q t E :=
  (multifractalPackingMeasure_apply μ q t hE).trans_le
    (multifractalPackingOuterMeasure_le_preMeasure μ q t E)

/-- Exponent antitonicity of `multifractalPackingMeasure`. -/
theorem multifractalPackingMeasure_anti_exp [BorelSpace X] (μ : Measure X) (q : ℝ) {s t : ℝ}
    (hs : s ≤ t) (E : Set X) :
    multifractalPackingMeasure μ q t E ≤ multifractalPackingMeasure μ q s E :=
  toMeasure_mono_of_outer _ _ (multifractalPackingOuterMeasure_anti_exp μ q hs) E

/-- Zero-or-infinity dichotomy across exponents for `multifractalPackingMeasure`. -/
theorem multifractalPackingMeasure_zero_or_top [BorelSpace X] {μ : Measure X} {q s t : ℝ}
    (hst : s < t) (E : Set X) :
    multifractalPackingMeasure μ q t E = 0 ∨ multifractalPackingMeasure μ q s E = ⊤ :=
  toMeasure_zero_or_top_of_outer _ _ (multifractalPackingOuterMeasure_zero_or_top hst) E

end MultifractalPackingMeasure

section MultifractalHausdorff
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- $\delta$-approximating centered $(q, t)$-multifractal Hausdorff pre-measure of $E$. -/
noncomputable def multifractalHausdorffPreMeasureAux (μ : Measure X) (q t δ : ℝ)
    (E : Set X) : ℝ≥0∞ :=
  ⨆ (_ : E.Nonempty), ⨅ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) (_ : IsCenteredBallCover δ E I x r),
    ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)

/-- Olsen's centered $(q, t)$-multifractal Hausdorff pre-measure $\overline{\mathcal{H}}_\mu^{q,t}$.
-/
noncomputable def multifractalHausdorffPreMeasure (μ : Measure X) (q t : ℝ) (E : Set X) :
    ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), multifractalHausdorffPreMeasureAux μ q t δ E

/-- Definitional unfolding of `MeasureTheory.multifractalHausdorffPreMeasureAux`. -/
theorem multifractalHausdorffPreMeasureAux_def (μ : Measure X) (q t δ : ℝ) (E : Set X) :
    multifractalHausdorffPreMeasureAux μ q t δ E = ⨆ (_ : E.Nonempty),
      ⨅ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) (_ : IsCenteredBallCover δ E I x r),
        ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val) := by rfl

/-- Definitional unfolding of `MeasureTheory.multifractalHausdorffPreMeasure`. -/
theorem multifractalHausdorffPreMeasure_def (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalHausdorffPreMeasure μ q t E =
      ⨆ δ > 0, multifractalHausdorffPreMeasureAux μ q t δ E := by rfl

/-- Unfolding `multifractalHausdorffPreMeasureAux` as an infimum on nonempty spaces. -/
theorem multifractalHausdorffPreMeasureAux_eq_iInf [Nonempty X] (μ : Measure X) (q t δ : ℝ)
    (E : Set X) :
    multifractalHausdorffPreMeasureAux μ q t δ E =
      ⨅ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ) (_ : IsCenteredBallCover δ E I x r),
        ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · refine le_antisymm (by simp [multifractalHausdorffPreMeasureAux_def]) ?_
    exact iInf_le_of_le (∅ : Set ℕ) <| iInf_le_of_le (fun _ ↦ Classical.arbitrary X) <|
      iInf_le_of_le (fun _ ↦ 1) <| iInf_le_of_le (isCenteredBallCover_empty δ _ _) (by simp)
  · simp [multifractalHausdorffPreMeasureAux_def, hE]

/-- Any centered $\delta$-covering bounds `multifractalHausdorffPreMeasureAux` above. -/
theorem multifractalHausdorffPreMeasureAux_le {μ : Measure X} {q t δ : ℝ} {E : Set X}
    {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ} (hc : IsCenteredBallCover δ E I x r) :
    multifractalHausdorffPreMeasureAux μ q t δ E ≤
      ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val) := by
  rw [multifractalHausdorffPreMeasureAux_def]
  exact iSup_le fun _ ↦ iInf_le_of_le I <| iInf_le_of_le x <| iInf_le_of_le r <|
    iInf_le_of_le hc le_rfl

/-- For every $\delta > 0$,
$\overline{\mathcal{H}}_{\mu,\delta}^{q,t}(E) \le \overline{\mathcal{H}}_\mu^{q,t}(E)$. -/
theorem multifractalHausdorffPreMeasureAux_le_preMeasure (μ : Measure X) (q t : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (E : Set X) :
    multifractalHausdorffPreMeasureAux μ q t δ E ≤ multifractalHausdorffPreMeasure μ q t E := by
  rw [multifractalHausdorffPreMeasure_def]; exact le_iSup₂_of_le δ hδ le_rfl

/-- At $E = \emptyset$, `multifractalHausdorffPreMeasureAux` vanishes. -/
@[simp] theorem multifractalHausdorffPreMeasureAux_empty (μ : Measure X) (q t δ : ℝ) :
    multifractalHausdorffPreMeasureAux μ q t δ (∅ : Set X) = 0 := by
  simp [multifractalHausdorffPreMeasureAux_def]

/-- At $E = \emptyset$, `multifractalHausdorffPreMeasure` vanishes. -/
@[simp] theorem multifractalHausdorffPreMeasure_empty (μ : Measure X) (q t : ℝ) :
    multifractalHausdorffPreMeasure μ q t (∅ : Set X) = 0 := by
  simp [multifractalHausdorffPreMeasure_def]

/-- Scale antitonicity of `multifractalHausdorffPreMeasureAux`. -/
@[gcongr] theorem multifractalHausdorffPreMeasureAux_anti_scale {μ : Measure X} {q t δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (E : Set X) :
    multifractalHausdorffPreMeasureAux μ q t δ₂ E ≤
      multifractalHausdorffPreMeasureAux μ q t δ₁ E := by
  rw [multifractalHausdorffPreMeasureAux_def, multifractalHausdorffPreMeasureAux_def]
  exact iSup_mono fun _ ↦ iInf_mono fun I ↦ iInf_mono fun x ↦ iInf_mono fun r ↦
    le_iInf fun hc ↦ iInf_le_of_le (hc.mono_scale hδ) le_rfl

private lemma multifractalHausdorffPreMeasureAux_iUnion_le (μ : Measure X) (q t δ : ℝ)
    (E : ℕ → Set X) :
    multifractalHausdorffPreMeasureAux μ q t δ (⋃ n, E n) ≤
      ∑' n, multifractalHausdorffPreMeasureAux μ q t δ (E n) := by
  rcases (⋃ n, E n).eq_empty_or_nonempty with hU | ⟨x₀, _⟩
  · rw [hU, multifractalHausdorffPreMeasureAux_empty]; exact zero_le
  by_cases htop : ∃ n, multifractalHausdorffPreMeasureAux μ q t δ (E n) = ⊤
  · obtain ⟨n, hn⟩ := htop; exact le_top.trans_eq (tsum_eq_top_of_eq_top ⟨n, hn⟩).symm
  push Not at htop
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ℕ
  have hex : ∀ n : ℕ, ∃ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ),
      IsCenteredBallCover δ (E n) I x r ∧
        (∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)) <
          multifractalHausdorffPreMeasureAux μ q t δ (E n) + ε' n := fun n ↦ by
    rcases (E n).eq_empty_or_nonempty with hEn | hEn
    · rw [hEn]; exact ⟨∅, fun _ ↦ x₀, fun _ ↦ 1, isCenteredBallCover_empty δ _ _, by simp [hε'0 n]⟩
    · have hlt := ENNReal.lt_add_right (htop n) (ENNReal.coe_pos.mpr (hε'0 n)).ne'
      have hlt' := hlt
      rw [multifractalHausdorffPreMeasureAux_def, iSup_pos hEn] at hlt'
      obtain ⟨I, x, r, hc, hsum⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt'
      exact ⟨I, x, r, hc, by
        rwa [multifractalHausdorffPreMeasureAux_def, iSup_pos hEn]⟩
  choose I x r hcov hsum using hex
  let x' : ℕ → X := fun k ↦ x (Nat.unpair k).1 (Nat.unpair k).2
  let r' : ℕ → ℝ := fun k ↦ r (Nat.unpair k).1 (Nat.unpair k).2
  have hcov' : IsCenteredBallCover δ (⋃ n, E n) (⋃ n, Nat.pair n '' I n) x' r' := by
    refine ⟨fun k hk ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨n, i, hi, rfl⟩ := by simpa using hk
      have hmem := (hcov n).1 i hi; dsimp [x', r']; rw [Nat.unpair_pair]
      exact ⟨mem_iUnion.mpr ⟨n, hmem.1⟩, hmem.2⟩
    · obtain ⟨n, hzn⟩ := mem_iUnion.mp hz
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp ((hcov n).subset_iUnion hzn)
      exact mem_iUnion₂.mpr ⟨Nat.pair n i, mem_iUnion.mpr ⟨n, i, hi, rfl⟩,
        by simpa [x', r'] using hzi⟩
  calc
    multifractalHausdorffPreMeasureAux μ q t δ (⋃ n, E n)
      ≤ ∑' k : ↥(⋃ n, Nat.pair n '' I n), multifractalWeight μ q t (x' k.val) (r' k.val) :=
        multifractalHausdorffPreMeasureAux_le hcov'
    _ = ∑' n : ℕ, ∑' i : I n, multifractalWeight μ q t (x n i.val) (r n i.val) :=
        tsum_iUnion_natPair_eq id injective_id I
          (fun n i ↦ multifractalWeight μ q t (x n i) (r n i))
          (fun k ↦ multifractalWeight μ q t (x' k) (r' k))
          (fun n i _ ↦ by simp [x', r'])
    _ ≤ ∑' n : ℕ, (multifractalHausdorffPreMeasureAux μ q t δ (E n) + ε' n) :=
        tsum_le_tsum fun n ↦ (hsum n).le
    _ = (∑' n, multifractalHausdorffPreMeasureAux μ q t δ (E n)) + ∑' n, (ε' n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n, multifractalHausdorffPreMeasureAux μ q t δ (E n)) + ε := add_le_add le_rfl hε'.le

/-- Olsen's $(q, t)$-multifractal Hausdorff outer measure
$\mathcal{H}_\mu^{q,t}(E) = \sup_{F \subseteq E} \overline{\mathcal{H}}_\mu^{q,t}(F)$. -/
noncomputable def multifractalHausdorffOuterMeasure (μ : Measure X) (q t : ℝ) : OuterMeasure X where
  measureOf E := ⨆ (F : Set X) (_ : F ⊆ E), multifractalHausdorffPreMeasure μ q t F
  empty := le_antisymm (iSup₂_le fun F hF ↦ by
    rw [subset_empty_iff.mp hF, multifractalHausdorffPreMeasure_empty]) zero_le
  mono hEF := iSup₂_le fun F hF ↦ le_iSup₂_of_le F (hF.trans hEF) le_rfl
  iUnion_nat E _ := by
    refine iSup₂_le fun F hF ↦ iSup₂_le fun δ hδ ↦ ?_
    have hFE : F = ⋃ n, F ∩ E n := by rw [← inter_iUnion]; exact (inter_eq_left.mpr hF).symm
    calc
      multifractalHausdorffPreMeasureAux μ q t δ F
        = multifractalHausdorffPreMeasureAux μ q t δ (⋃ n, F ∩ E n) := by rw [← hFE]
      _ ≤ ∑' n, multifractalHausdorffPreMeasureAux μ q t δ (F ∩ E n) :=
          multifractalHausdorffPreMeasureAux_iUnion_le μ q t δ _
      _ ≤ ∑' n, multifractalHausdorffPreMeasure μ q t (F ∩ E n) :=
          tsum_le_tsum fun n ↦ multifractalHausdorffPreMeasureAux_le_preMeasure μ q t hδ _
      _ ≤ ∑' n, ⨆ (G : Set X) (_ : G ⊆ E n), multifractalHausdorffPreMeasure μ q t G :=
          tsum_le_tsum fun n ↦ le_iSup₂_of_le (F ∩ E n) inter_subset_right le_rfl

/-- Evaluation of `multifractalHausdorffOuterMeasure` matching Olsen's supremum formula. -/
@[simp, grind =] theorem multifractalHausdorffOuterMeasure_apply (μ : Measure X) (q t : ℝ)
    (E : Set X) : multifractalHausdorffOuterMeasure μ q t E =
      ⨆ (F : Set X) (_ : F ⊆ E), multifractalHausdorffPreMeasure μ q t F := by rfl

/-- The centered pre-measure is bounded above by `multifractalHausdorffOuterMeasure`. -/
theorem multifractalHausdorffPreMeasure_le_outerMeasure (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalHausdorffPreMeasure μ q t E ≤ multifractalHausdorffOuterMeasure μ q t E := by
  rw [multifractalHausdorffOuterMeasure_apply]; exact le_iSup₂_of_le E Subset.rfl le_rfl

/-- Exponent antitonicity of `multifractalHausdorffOuterMeasure`. -/
theorem multifractalHausdorffOuterMeasure_anti_exp (μ : Measure X) (q : ℝ) {s t : ℝ} (hs : s ≤ t)
    (E : Set X) :
    multifractalHausdorffOuterMeasure μ q t E ≤ multifractalHausdorffOuterMeasure μ q s E := by
  rw [multifractalHausdorffOuterMeasure_apply, multifractalHausdorffOuterMeasure_apply]
  refine iSup₂_le fun F hF ↦ ?_; rw [multifractalHausdorffPreMeasure_def μ q t F]
  refine iSup₂_le fun δ hδ ↦ ?_
  let δ' : ℝ := min δ (1 / 2); have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  refine (multifractalHausdorffPreMeasureAux_anti_scale (min_le_left δ (1 / 2)) F).trans ?_
  have hle : multifractalHausdorffPreMeasureAux μ q t δ' F ≤
      multifractalHausdorffPreMeasureAux μ q s δ' F := by
    rw [multifractalHausdorffPreMeasureAux_def, multifractalHausdorffPreMeasureAux_def]
    exact iSup_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
      iInf_mono fun hc ↦ tsum_le_tsum fun i ↦ multifractalWeight_anti_exp μ q hs
        (hc.radius_pos i.property) ((hc.radius_lt i.property).le.trans (min_le_right _ _))
  exact hle.trans ((multifractalHausdorffPreMeasureAux_le_preMeasure μ q s hδ' F).trans
    (le_iSup₂_of_le F hF le_rfl))

/-- Zero-or-infinity dichotomy across exponents for `multifractalHausdorffOuterMeasure`. -/
theorem multifractalHausdorffOuterMeasure_zero_or_top {μ : Measure X} {q s t : ℝ} (hst : s < t)
    (E : Set X) :
    multifractalHausdorffOuterMeasure μ q t E = 0 ∨
      multifractalHausdorffOuterMeasure μ q s E = ⊤ := by
  rw [or_iff_not_imp_right]; intro hs_ne
  set M := multifractalHausdorffOuterMeasure μ q s E
  have hMp1 : M + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hs_ne, ENNReal.one_ne_top⟩
  rw [multifractalHausdorffOuterMeasure_apply μ q t E]
  refine le_antisymm (iSup₂_le fun F hFE ↦ ?_) zero_le; rw [multifractalHausdorffPreMeasure_def]
  refine iSup₂_le fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  rcases F.eq_empty_or_nonempty with rfl | hF; · simp
  obtain ⟨c, hc_pos, hbd⟩ := exists_scale_mul_rpow_le hst hMp1 hε
  let δ' : ℝ := min δ c; have hδ'_pos : 0 < δ' := lt_min hδ hc_pos
  have hFM : multifractalHausdorffPreMeasure μ q s F ≤ M := by
    dsimp [M]; rw [multifractalHausdorffOuterMeasure_apply]; exact le_iSup₂_of_le F hFE le_rfl
  have hlt : multifractalHausdorffPreMeasureAux μ q s δ' F < M + 1 :=
    ((multifractalHausdorffPreMeasureAux_le_preMeasure μ q s hδ'_pos F).trans hFM).trans_lt
      (ENNReal.lt_add_right hs_ne one_ne_zero)
  rw [multifractalHausdorffPreMeasureAux_def, iSup_pos hF] at hlt
  obtain ⟨I, x, r, hc, hsum⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt
  have hsum_t : (∑' i : I, multifractalWeight μ q t (x i.val) (r i.val)) ≤
      ENNReal.ofReal (2 * δ') ^ (t - s) *
        ∑' i : I, multifractalWeight μ q s (x i.val) (r i.val) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ multifractalWeight_le_mul_of_le μ q hst.le
      (hc.radius_pos i.property) (hc.radius_lt i.property).le
  exact ((multifractalHausdorffPreMeasureAux_le (hc.mono_scale (min_le_left δ c))).trans
    hsum_t).trans ((mul_le_mul' le_rfl hsum.le).trans (hbd δ' hδ'_pos (min_le_right _ _)))

omit [MeasurableSpace X] in
private lemma isCenteredBallCover_inter_of_areSeparated {A B F : Set X} {η δ : ℝ}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, η ≤ dist a b) (hF : F ⊆ A ∪ B) (hδη : δ < η)
    {I : Set ℕ} {x : ℕ → X} {r : ℕ → ℝ} (hc : IsCenteredBallCover δ F I x r) :
    IsCenteredBallCover δ (F ∩ A) {i ∈ I | x i ∈ A} x r := by
  refine ⟨fun _ hi ↦ ⟨⟨hc.center_mem hi.1, hi.2⟩, hc.radius_pos hi.1, hc.radius_lt hi.1⟩,
    fun z ⟨hzF, hzA⟩ ↦ ?_⟩
  obtain ⟨i, hiI, hzi⟩ := mem_iUnion₂.mp (hc.subset_iUnion hzF)
  refine mem_iUnion₂.mpr ⟨i, ⟨hiI, ?_⟩, hzi⟩
  by_contra hiA; have hiB : x i ∈ B := (hF (hc.center_mem hiI)).resolve_left hiA
  rw [mem_closedBall] at hzi; linarith [hsep z hzA (x i) hiB, hc.radius_lt hiI]

/-- Metric additivity of `multifractalHausdorffOuterMeasure` on separated sets. -/
theorem multifractalHausdorffOuterMeasure_union_of_areSeparated (μ : Measure X) (q t : ℝ)
    {A B : Set X} (hAB : AreSeparated A B) :
    multifractalHausdorffOuterMeasure μ q t (A ∪ B) =
      multifractalHausdorffOuterMeasure μ q t A + multifractalHausdorffOuterMeasure μ q t B := by
  refine le_antisymm (measure_union_le A B) ?_
  obtain ⟨η, hη_pos, hsep⟩ := exists_pos_dist_of_areSeparated hAB
  have hsep_symm : ∀ b ∈ B, ∀ a ∈ A, η ≤ dist b a := fun b hb a ha ↦ dist_comm b a ▸ hsep a ha b hb
  have hdisjAB : Disjoint A B := hAB.disjoint
  have hpre : ∀ {F : Set X}, F ⊆ A ∪ B →
      multifractalHausdorffPreMeasure μ q t (F ∩ A) +
        multifractalHausdorffPreMeasure μ q t (F ∩ B) ≤
        multifractalHausdorffPreMeasure μ q t F := fun {F} hF ↦ by
    have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
    rw [multifractalHausdorffPreMeasure_def μ q t (F ∩ A),
      multifractalHausdorffPreMeasure_def μ q t (F ∩ B),
      iSup_subtype', iSup_subtype', ENNReal.iSup_add]
    refine iSup_le fun ⟨δ₁, hδ₁⟩ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun ⟨δ₂, hδ₂⟩ ↦ ?_
    let δ : ℝ := min (min δ₁ δ₂) (η / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hη_pos)
    have haux : multifractalHausdorffPreMeasureAux μ q t δ (F ∩ A) +
        multifractalHausdorffPreMeasureAux μ q t δ (F ∩ B) ≤
        multifractalHausdorffPreMeasureAux μ q t δ F := by
      rcases F.eq_empty_or_nonempty with rfl | hFne; · simp
      rw [multifractalHausdorffPreMeasureAux_def μ q t δ F, iSup_pos hFne]
      refine le_iInf₂ fun I x ↦ le_iInf₂ fun r hc ↦ ?_
      let IA : Set ℕ := {i ∈ I | x i ∈ A}; let IB : Set ℕ := {i ∈ I | x i ∉ A}
      have hpart : IA ∪ IB = I := by
        ext i; exact ⟨fun h ↦ h.elim And.left And.left,
          fun hi ↦ by by_cases hA : x i ∈ A <;> simp [IA, IB, hi, hA]⟩
      have hdisjI : Disjoint IA IB := disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hIB_eq : IB = {i ∈ I | x i ∈ B} := by
        ext i; exact ⟨fun ⟨hi, hiA⟩ ↦ ⟨hi, (hF (hc.center_mem hi)).resolve_left hiA⟩,
          fun ⟨hi, hiB⟩ ↦ ⟨hi, fun hiA ↦ hdisjAB.notMem_of_mem_left hiA hiB⟩⟩
      have hcA := isCenteredBallCover_inter_of_areSeparated hsep hF
        ((min_le_right _ _).trans_lt (half_lt_self hη_pos)) hc
      have hcB : IsCenteredBallCover δ (F ∩ B) IB x r := hIB_eq ▸
        isCenteredBallCover_inter_of_areSeparated hsep_symm (union_comm A B ▸ hF)
          ((min_le_right _ _).trans_lt (half_lt_self hη_pos)) hc
      calc
        multifractalHausdorffPreMeasureAux μ q t δ (F ∩ A) +
            multifractalHausdorffPreMeasureAux μ q t δ (F ∩ B)
          ≤ (∑' i : IA, multifractalWeight μ q t (x i.val) (r i.val)) +
              ∑' i : IB, multifractalWeight μ q t (x i.val) (r i.val) :=
            add_le_add (multifractalHausdorffPreMeasureAux_le hcA)
              (multifractalHausdorffPreMeasureAux_le hcB)
        _ = ∑' i : ↑(IA ∪ IB), multifractalWeight μ q t (x i.val) (r i.val) :=
            (tsum_union_of_disjoint (f := fun i ↦ multifractalWeight μ q t (x i) (r i))
              hdisjI).symm
        _ = ∑' i : I, multifractalWeight μ q t (x i.val) (r i.val) :=
            tsum_set_eq hpart fun i ↦ multifractalWeight μ q t (x i) (r i)
    exact (add_le_add
      (multifractalHausdorffPreMeasureAux_anti_scale ((min_le_left _ _).trans (min_le_left _ _)) _)
      (multifractalHausdorffPreMeasureAux_anti_scale
        ((min_le_left _ _).trans (min_le_right _ _)) _)).trans
      (haux.trans (multifractalHausdorffPreMeasureAux_le_preMeasure μ q t hδ F))
  have : Nonempty {F : Set X // F ⊆ A} := ⟨⟨∅, empty_subset A⟩⟩
  have : Nonempty {F : Set X // F ⊆ B} := ⟨⟨∅, empty_subset B⟩⟩
  rw [multifractalHausdorffOuterMeasure_apply μ q t A,
    multifractalHausdorffOuterMeasure_apply μ q t B, iSup_subtype', iSup_subtype', ENNReal.iSup_add]
  refine iSup_le fun ⟨F₁, hF₁⟩ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun ⟨F₂, hF₂⟩ ↦ ?_
  have hF1 : (F₁ ∪ F₂) ∩ A = F₁ := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hF₁,
      disjoint_iff_inter_eq_empty.mp (hdisjAB.symm.mono_left hF₂), union_empty]
  have hF2 : (F₁ ∪ F₂) ∩ B = F₂ := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (hdisjAB.mono_left hF₁),
      empty_union, inter_eq_left.mpr hF₂]
  refine (hF1 ▸ hF2 ▸ hpre (union_subset_union hF₁ hF₂)).trans ?_
  rw [multifractalHausdorffOuterMeasure_apply]
  exact le_iSup₂_of_le (F₁ ∪ F₂) (union_subset_union hF₁ hF₂) le_rfl

end MultifractalHausdorff

section MultifractalHausdorffMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- On any metric space, `multifractalHausdorffOuterMeasure` is a metric outer measure. -/
theorem isMetric_multifractalHausdorffOuterMeasure (μ : Measure X) (q t : ℝ) :
    (multifractalHausdorffOuterMeasure μ q t : OuterMeasure X).IsMetric :=
  fun _ _ ↦ multifractalHausdorffOuterMeasure_union_of_areSeparated μ q t

/-- Every Borel subset is Carathéodory measurable for `multifractalHausdorffOuterMeasure`. -/
theorem borel_le_caratheodory_multifractalHausdorffOuterMeasure (μ : Measure X) (q t : ℝ) :
    borel X ≤ (multifractalHausdorffOuterMeasure μ q t : OuterMeasure X).caratheodory :=
  (isMetric_multifractalHausdorffOuterMeasure μ q t).borel_le_caratheodory

/-- Every measurable set of a Borel metric space is Carathéodory measurable for
`multifractalHausdorffOuterMeasure`. -/
theorem le_caratheodory_multifractalHausdorffOuterMeasure [BorelSpace X] (μ : Measure X) (q t : ℝ) :
    ‹MeasurableSpace X› ≤ (multifractalHausdorffOuterMeasure μ q t : OuterMeasure X).caratheodory :=
  (isMetric_multifractalHausdorffOuterMeasure μ q t).le_caratheodory

/-- Olsen's centered $(q, t)$-multifractal Hausdorff Borel measure on a Borel metric space. -/
noncomputable def multifractalHausdorffMeasure [BorelSpace X] (μ : Measure X) (q t : ℝ) :
    Measure X :=
  (multifractalHausdorffOuterMeasure μ q t).toMeasure
    (le_caratheodory_multifractalHausdorffOuterMeasure μ q t)

/-- Definitional unfolding of `MeasureTheory.multifractalHausdorffMeasure`. -/
theorem multifractalHausdorffMeasure_def [BorelSpace X] (μ : Measure X) (q t : ℝ) :
    (multifractalHausdorffMeasure μ q t : Measure X) =
      (multifractalHausdorffOuterMeasure μ q t).toMeasure
        (le_caratheodory_multifractalHausdorffOuterMeasure μ q t) := by rfl

/-- The outer measure is always bounded above by `multifractalHausdorffMeasure`. -/
theorem multifractalHausdorffOuterMeasure_le_multifractalHausdorffMeasure [BorelSpace X]
    (μ : Measure X) (q t : ℝ) (E : Set X) :
    multifractalHausdorffOuterMeasure μ q t E ≤ multifractalHausdorffMeasure μ q t E := by
  rw [multifractalHausdorffMeasure_def]; exact le_toMeasure_apply _ _ E

/-- Evaluation of `multifractalHausdorffMeasure` on measurable sets. -/
theorem multifractalHausdorffMeasure_apply [BorelSpace X] (μ : Measure X) (q t : ℝ) {E : Set X}
    (hE : MeasurableSet E) :
    multifractalHausdorffMeasure μ q t E = multifractalHausdorffOuterMeasure μ q t E := by
  rw [multifractalHausdorffMeasure_def, toMeasure_apply _ _ hE]

/-- Exponent antitonicity of `multifractalHausdorffMeasure`. -/
theorem multifractalHausdorffMeasure_anti_exp [BorelSpace X] (μ : Measure X) (q : ℝ) {s t : ℝ}
    (hs : s ≤ t) (E : Set X) :
    multifractalHausdorffMeasure μ q t E ≤ multifractalHausdorffMeasure μ q s E :=
  toMeasure_mono_of_outer _ _ (multifractalHausdorffOuterMeasure_anti_exp μ q hs) E

/-- Zero-or-infinity dichotomy across exponents for `multifractalHausdorffMeasure`. -/
theorem multifractalHausdorffMeasure_zero_or_top [BorelSpace X] {μ : Measure X} {q s t : ℝ}
    (hst : s < t) (E : Set X) :
    multifractalHausdorffMeasure μ q t E = 0 ∨ multifractalHausdorffMeasure μ q s E = ⊤ :=
  toMeasure_zero_or_top_of_outer _ _ (multifractalHausdorffOuterMeasure_zero_or_top hst) E

end MultifractalHausdorffMeasure

section BesicovitchAndZero

/-- Besicovitch comparison: on any second-countable metric space with the Besicovitch covering
property, $\exists \xi \in \mathbb{N}$ with $0 < \xi$ and
$\mathcal{H}_\mu^{q,t}(E) \le \xi \mathcal{P}_\mu^{q,t}(E)$. -/
theorem exists_nat_multifractalHausdorff_le_mul_packing {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] :
    ∃ ξ : ℕ, 0 < ξ ∧ ∀ (μ : Measure X) (q t : ℝ) (E : Set X),
      multifractalHausdorffOuterMeasure μ q t E ≤
        (ξ : ℝ≥0∞) * multifractalPackingOuterMeasure μ q t E := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := X)
  let ξ : ℕ := max N 1
  refine ⟨ξ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun μ q t E ↦ ?_⟩
  have hξ_ne0 : (ξ : ℝ≥0∞) ≠ 0 := by positivity
  have hξ_ne_top : (ξ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top ξ
  have haux : ∀ (F : Set X) {δ : ℝ}, 0 < δ →
      multifractalHausdorffPreMeasureAux μ q t δ F ≤
        (ξ : ℝ≥0∞) * multifractalPackingPreMeasureAux μ q t δ F := fun F {δ} hδ ↦ by
    rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
    let pkg : Besicovitch.BallPackage F X :=
      { c := Subtype.val, r := fun _ ↦ δ / 2, rpos := fun _ ↦ half_pos hδ,
        r_bound := δ / 2, r_le := fun _ ↦ le_rfl }
    obtain ⟨s, hs_disj, hs_cov⟩ := Besicovitch.exist_disjoint_covering_families hτ hN pkg
    have hs_cnt : ∀ i : Fin N, (s i).Countable := fun i ↦
      (hs_disj i).countable_of_nonempty_interior fun j _ ↦
        (nonempty_ball.2 (pkg.rpos j)).mono ball_subset_interior_closedBall
    let enc : ∀ i : Fin N, Encodable ↥(s i) := fun i ↦ (hs_cnt i).toEncodable
    let Ii : Fin N → Set ℕ := fun i ↦ Set.range (@Encodable.encode _ (enc i))
    let xi : Fin N → ℕ → X := fun i k ↦
      match (@Encodable.decode _ (enc i) k) with | some y => y.val.val | none => x₀
    let ri : ℕ → ℝ := fun _ ↦ δ / 2
    have hxi_enc (i : Fin N) (y : ↥(s i)) : xi i (@Encodable.encode _ (enc i) y) = y.val.val := by
      dsimp [xi]; rw [@Encodable.encodek _ (enc i) y]
    have hpack : ∀ i : Fin N, IsCenteredBallPacking δ F (Ii i) (xi i) ri := fun i ↦ by
      refine ⟨fun _ ⟨y, hy⟩ ↦ ?_, fun _ ⟨y, hy⟩ _ ⟨z, hz⟩ hne ↦ ?_⟩
      · subst hy; rw [hxi_enc]; exact ⟨y.val.property, half_pos hδ, half_lt_self hδ⟩
      · subst hy; subst hz
        have hyz : y.val ≠ z.val :=
          fun h ↦ hne (congrArg (@Encodable.encode _ (enc i)) (Subtype.ext h))
        change Disjoint (closedBall (xi i (@Encodable.encode _ (enc i) y)) (δ / 2))
          (closedBall (xi i (@Encodable.encode _ (enc i) z)) (δ / 2))
        rw [hxi_enc, hxi_enc]; exact hs_disj i y.property z.property hyz
    let x : ℕ → X := fun m ↦ if hi : (Nat.unpair m).1 < N then
      xi ⟨(Nat.unpair m).1, hi⟩ (Nat.unpair m).2 else x₀
    have hcov : IsCenteredBallCover δ F (⋃ i : Fin N, Nat.pair i.val '' Ii i) x ri := by
      refine ⟨fun m hm ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨i, k, hk, rfl⟩ := by simpa using hm
        simpa [x, i.isLt] using (hpack i).1 k hk
      · have hz_rng : z ∈ Set.range pkg.c := by simpa [pkg] using hz
        obtain ⟨i, y, hys, hzy⟩ := by simpa only [mem_iUnion, exists_prop] using hs_cov hz_rng
        let k : ℕ := @Encodable.encode _ (enc i) ⟨y, hys⟩
        refine mem_iUnion₂.mpr ⟨Nat.pair i.val k, mem_iUnion.mpr ⟨i, k, Set.mem_range_self _, rfl⟩,
          ?_⟩
        have hx_eq : x (Nat.pair i.val k) = y.val := by
          dsimp [x]; rw [Nat.unpair_pair, dite_eq_left_of_eq_true (eq_true i.isLt)]
          exact hxi_enc i _
        exact hx_eq ▸ ball_subset_closedBall hzy
    calc
      multifractalHausdorffPreMeasureAux μ q t δ F
        ≤ ∑' m : ↥(⋃ i : Fin N, Nat.pair i.val '' Ii i),
            multifractalWeight μ q t (x m.val) (ri m.val) :=
                multifractalHausdorffPreMeasureAux_le hcov
      _ = ∑' i : Fin N, ∑' k : Ii i, multifractalWeight μ q t (xi i k.val) (ri k.val) :=
          tsum_iUnion_natPair_eq Fin.val Fin.val_injective Ii
            (fun i k ↦ multifractalWeight μ q t (xi i k) (ri k))
            (fun m ↦ multifractalWeight μ q t (x m) (ri m)) (fun i k _ ↦ by simp [x, ri, i.isLt])
      _ ≤ ∑ _i : Fin N, multifractalPackingPreMeasureAux μ q t δ F :=
          (tsum_eq_sum fun i hi ↦ (hi (Finset.mem_univ i)).elim).trans_le
            (Finset.sum_le_sum fun i _ ↦ le_multifractalPackingPreMeasureAux (hpack i))
      _ ≤ (ξ : ℝ≥0∞) * multifractalPackingPreMeasureAux μ q t δ F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul' (Nat.cast_le.mpr (le_max_left N 1)) le_rfl
  have hpre : ∀ F : Set X, multifractalHausdorffPreMeasure μ q t F ≤
      (ξ : ℝ≥0∞) * multifractalPackingPreMeasure μ q t F := fun F ↦ by
    have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
    rw [multifractalPackingPreMeasure_def, iInf_subtype', ENNReal.mul_iInf_of_ne hξ_ne0 hξ_ne_top,
      multifractalHausdorffPreMeasure_def]
    refine iSup₂_le fun δ₁ hδ₁ ↦ le_iInf fun ⟨δ₂, hδ₂⟩ ↦ ?_
    exact (multifractalHausdorffPreMeasureAux_anti_scale (min_le_left _ _) F).trans
      ((haux F (lt_min hδ₁ hδ₂)).trans (mul_le_mul' le_rfl
        (multifractalPackingPreMeasureAux_mono_scale (min_le_right _ _) F)))
  have : Nonempty {u : ℕ → Set X // E ⊆ ⋃ n, u n} :=
    ⟨⟨fun _ ↦ E, subset_iUnion (fun _ : ℕ ↦ E) 0⟩⟩
  rw [multifractalPackingOuterMeasure_apply, iInf_subtype',
    ENNReal.mul_iInf_of_ne hξ_ne0 hξ_ne_top]
  refine le_iInf fun ⟨u, hu⟩ ↦ ?_
  calc
    multifractalHausdorffOuterMeasure μ q t E
      ≤ ∑' n, multifractalHausdorffOuterMeasure μ q t (u n) :=
        (measure_mono hu).trans (measure_iUnion_le u)
    _ ≤ ∑' n, (ξ : ℝ≥0∞) * multifractalPackingPreMeasure μ q t (u n) := by
        refine tsum_le_tsum fun n ↦ ?_; rw [multifractalHausdorffOuterMeasure_apply]
        exact iSup₂_le fun F hFu ↦
          (hpre F).trans (mul_le_mul' le_rfl (multifractalPackingPreMeasure_mono hFu))
    _ = (ξ : ℝ≥0∞) * ∑' n, multifractalPackingPreMeasure μ q t (u n) := ENNReal.tsum_mul_left

/-- Besicovitch comparison for Borel multifractal Hausdorff and packing measures. -/
theorem exists_nat_multifractalHausdorffMeasure_le_mul_packing {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X] :
    ∃ ξ : ℕ, 0 < ξ ∧ ∀ (μ : Measure X) (q t : ℝ) (E : Set X),
      multifractalHausdorffMeasure μ q t E ≤ (ξ : ℝ≥0∞) * multifractalPackingMeasure μ q t E := by
  obtain ⟨ξ, hξ_pos, hle⟩ := exists_nat_multifractalHausdorff_le_mul_packing (X := X)
  refine ⟨ξ, hξ_pos, fun μ q t E ↦ ?_⟩
  obtain ⟨B, hEB, hBm, hBE⟩ := exists_measurable_superset (multifractalPackingMeasure μ q t) E
  calc
    multifractalHausdorffMeasure μ q t E ≤ multifractalHausdorffMeasure μ q t B := measure_mono hEB
    _ = multifractalHausdorffOuterMeasure μ q t B := multifractalHausdorffMeasure_apply μ q t hBm
    _ ≤ (ξ : ℝ≥0∞) * multifractalPackingOuterMeasure μ q t B := hle μ q t B
    _ = (ξ : ℝ≥0∞) * multifractalPackingMeasure μ q t B := by
        rw [multifractalPackingMeasure_apply μ q t hBm]
    _ = (ξ : ℝ≥0∞) * multifractalPackingMeasure μ q t E := by rw [hBE]

/-- At $q = 0$, `multifractalPackingPreMeasure` coincides with `MeasureTheory.packingPreMeasure`.
-/
theorem multifractalPackingPreMeasure_zero_eq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (t : ℝ) (E : Set X) :
    multifractalPackingPreMeasure μ 0 t E = packingPreMeasure t E := by
  refine le_antisymm ?_ ?_
  · rw [packingPreMeasure_def]
    refine le_iInf₂ fun δ hδ ↦ (multifractalPackingPreMeasure_le_aux μ 0 t hδ E).trans ?_
    rw [multifractalPackingPreMeasureAux_eq_iSup_fin]
    refine iSup₂_le fun n x ↦ iSup₂_le fun r hfin ↦ ?_
    have hp : IsClosedBallPacking δ E x r :=
      ⟨fun i ↦ (hfin.1 i).1, fun i ↦ ⟨(hfin.1 i).2.1, (hfin.1 i).2.2.le⟩, hfin.2⟩
    simp_rw [multifractalWeight_zero_left]
    exact le_packingPreMeasureAux_of_isClosedBallPacking hp
  · rw [multifractalPackingPreMeasure_def]
    refine le_iInf₂ fun δ hδ ↦ (packingPreMeasure_le_packingPreMeasureAux (half_pos hδ) E).trans ?_
    refine packingPreMeasureAux_le fun n x r hp ↦ ?_
    rw [multifractalPackingPreMeasureAux_eq_iSup_fin]
    have hfin : (∀ i : Fin n, x i ∈ E ∧ 0 < r i ∧ r i < δ) ∧
        Pairwise (Function.onFun Disjoint fun i ↦ closedBall (x i) (r i)) :=
      ⟨fun i ↦ ⟨hp.center_mem i, hp.radius_pos i, (hp.radius_le i).trans_lt (half_lt_self hδ)⟩,
        hp.pairwise_disjoint⟩
    simp_rw [multifractalWeight_zero_left]
    exact le_iSup₂_of_le n x <| le_iSup₂_of_le r hfin le_rfl

/-- At $q = 0$, `multifractalPackingOuterMeasure` coincides with
`MeasureTheory.packingOuterMeasure`. -/
theorem multifractalPackingOuterMeasure_zero_eq {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (t : ℝ) (E : Set X) :
    multifractalPackingOuterMeasure μ 0 t E = packingOuterMeasure t E := by
  simp only [multifractalPackingOuterMeasure_apply, packingOuterMeasure_apply,
    multifractalPackingPreMeasure_zero_eq]

/-- At $q = 0$, `multifractalPackingMeasure` coincides with `MeasureTheory.packingMeasure`. -/
theorem multifractalPackingMeasure_zero_eq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (t : ℝ) (E : Set X) :
    multifractalPackingMeasure μ 0 t E = packingMeasure t E := by
  have hmeas : (multifractalPackingMeasure μ 0 t : Measure X) = packingMeasure t := by
    ext A hA; rw [multifractalPackingMeasure_apply μ 0 t hA, packingMeasure_apply,
      multifractalPackingOuterMeasure_zero_eq]
  rw [hmeas]

/-- Independence of `multifractalHausdorffOuterMeasure` at $q = 0$ from $\mu$ and the
measurable space structure. -/
theorem multifractalHausdorffOuterMeasure_zero_congr {X : Type*} [PseudoMetricSpace X]
    {m₁ m₂ : MeasurableSpace X} (μ₁ : @Measure X m₁) (μ₂ : @Measure X m₂) (t : ℝ) (E : Set X) :
    @multifractalHausdorffOuterMeasure X _ m₁ μ₁ 0 t E =
      @multifractalHausdorffOuterMeasure X _ m₂ μ₂ 0 t E := by
  simp only [multifractalHausdorffOuterMeasure_apply, multifractalHausdorffPreMeasure_def,
    multifractalHausdorffPreMeasureAux_def, multifractalWeight_zero_left]

section QZeroHausdorff
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma exists_radius_of_ediam {A : Set X} {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hAdiam : ediam A ≤ min (ENNReal.ofReal (δ / 2)) 1) {η : ℝ≥0} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < δ / 2 ∧
      ENNReal.ofReal (2 * ((ediam A).toReal + ρ)) ^ t ≤
        ENNReal.ofReal (2 ^ t) * ediam A ^ t + η := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact ⟨δ / 4, by linarith, by linarith, by simp⟩
  let d := (ediam A).toReal
  have hd_ne_top : ediam A ≠ ⊤ :=
    (hAdiam.trans_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)).ne
  have h0 : ENNReal.ofReal (2 * (d + 0)) ^ t = ENNReal.ofReal (2 ^ t) * ediam A ^ t := by
    rw [add_zero, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hd_ne_top, ENNReal.mul_rpow_of_nonneg _ _ ht, ← ENNReal.ofReal_ofNat,
      ENNReal.ofReal_rpow_of_pos zero_lt_two]
  have hcont : Continuous fun y : ℝ ↦ ENNReal.ofReal (2 * (d + y)) ^ t :=
    ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hlt : ENNReal.ofReal (2 * (d + 0)) ^ t < ENNReal.ofReal (2 ^ t) * ediam A ^ t + η := by
    rw [h0]; exact ENNReal.lt_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg ht hd_ne_top))
      (ENNReal.coe_pos.mpr hη).ne'
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (2 * (d + y)) ^ t < ENNReal.ofReal (2 ^ t) * ediam A ^ t + η ∧ y < δ / 2 :=
    ((hcont.continuousAt.tendsto.eventually (gt_mem_nhds hlt)).and
      (gt_mem_nhds (half_pos hδ))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨hρ_lt, hρ_δ⟩, hρ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ρ, hρ_pos, hρ_δ, hρ_lt.le⟩

/-- Upper comparison at $q = 0$ and $t \ge 0$:
$2^{-t} \mathcal{H}_\mu^{0,t}(E) \le \mu\mathrm{H}[t](E)$. -/
theorem mul_multifractalHausdorffOuterMeasure_zero_le_hausdorffMeasure (μ : Measure X) {t : ℝ}
    (ht : 0 ≤ t) (E : Set X) :
    ENNReal.ofReal (2 ^ (-t)) * multifractalHausdorffOuterMeasure μ 0 t E ≤ μH[t] E := by
  have h2t_ne0 : ENNReal.ofReal (2 ^ t) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos zero_lt_two t)).ne'
  have h2t_top : ENNReal.ofReal (2 ^ t) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : ENNReal.ofReal (2 ^ (-t)) = (ENNReal.ofReal (2 ^ t))⁻¹ := by
    rw [← ENNReal.ofReal_rpow_of_pos zero_lt_two, ← ENNReal.ofReal_rpow_of_pos zero_lt_two,
      ENNReal.rpow_neg]
  rw [multifractalHausdorffOuterMeasure_apply, ENNReal.mul_iSup]; refine iSup_le fun F ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hFE ↦ ?_
  rw [multifractalHausdorffPreMeasure_def, ENNReal.mul_iSup]; refine iSup_le fun δ ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hδ ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩; · simp
  let r₀ : ℝ≥0∞ := min (ENNReal.ofReal (δ / 2)) 1
  have hr₀_pos : 0 < r₀ := lt_min (ENNReal.ofReal_pos.mpr (half_pos hδ)) zero_lt_one
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup₂_of_le r₀ hr₀_pos (le_iInf fun A ↦ le_iInf fun hEA ↦ le_iInf fun hAdiam ↦ ?_)
  rw [hinv, ENNReal.inv_mul_le_iff h2t_ne0 h2t_top, ← ENNReal.tsum_mul_left]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  classical
  obtain ⟨η, hη_pos, hη_sum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hε).ne' ℕ
  choose ρ hρ_pos hρ_δ hρ_bd using fun n ↦ exists_radius_of_ediam ht hδ (hAdiam n) (hη_pos n)
  let I : Set ℕ := {n : ℕ | (F ∩ A n).Nonempty}
  let x : ℕ → X := fun n ↦ if h : (F ∩ A n).Nonempty then h.some else x₀
  let r : ℕ → ℝ := fun n ↦ (ediam (A n)).toReal + ρ n
  have hcov : IsCenteredBallCover δ F I x r := by
    refine ⟨fun n hn ↦ ?_, fun z hzF ↦ ?_⟩
    · have hne : (F ∩ A n).Nonempty := hn
      have hx : x n ∈ F ∩ A n := by
        dsimp [x]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact hne.some_mem
      have hd_le : (ediam (A n)).toReal ≤ δ / 2 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hAdiam n).trans (min_le_left _ _))).trans_eq
          (ENNReal.toReal_ofReal (half_pos hδ).le)
      exact ⟨hx.1, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (hρ_pos n), by linarith [hρ_δ n]⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (hEA (hFE hzF))
      have hne : (F ∩ A n).Nonempty := ⟨z, hzF, hn⟩
      have hx : x n ∈ F ∩ A n := by
        dsimp [x]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact hne.some_mem
      have hd_ne_top : ediam (A n) ≠ ⊤ :=
        ((hAdiam n).trans_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)).ne
      have hdist : dist (x n) z ≤ r n := by
        have hed : dist (x n) z ≤ (ediam (A n)).toReal := by
          rw [dist_edist (x n) z]
          exact ENNReal.toReal_mono hd_ne_top (edist_le_ediam_of_mem hx.2 hn)
        linarith [hρ_pos n]
      exact mem_iUnion₂.mpr ⟨n, hne, mem_closedBall_comm.mp hdist⟩
  refine (multifractalHausdorffPreMeasureAux_le hcov).trans ?_
  simp only [multifractalWeight_zero_left]
  let g : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (2 ^ t) * (⨆ _ : (A n).Nonempty, ediam (A n) ^ t) + η n
  have hsub_le : (∑' n : I, ENNReal.ofReal (2 * r n.val) ^ t) ≤ ∑' n : ℕ, g n := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    calc
      ∑ i ∈ s, ENNReal.ofReal (2 * r i.val) ^ t
        ≤ ∑ i ∈ s, g i.val := Finset.sum_le_sum fun i _ ↦ by
          have hAne : (A i.val).Nonempty := i.property.mono inter_subset_right
          simpa [g, hAne] using hρ_bd i.val
      _ = ∑ n ∈ s.image Subtype.val, g n := (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ ∑' n : ℕ, g n := sum_le_tsum _
  calc
    ∑' n : I, ENNReal.ofReal (2 * r n.val) ^ t ≤ ∑' n : ℕ, g n := hsub_le
    _ = (∑' n : ℕ, ENNReal.ofReal (2 ^ t) * (⨆ _ : (A n).Nonempty, ediam (A n) ^ t)) +
          ∑' n : ℕ, (η n : ℝ≥0∞) := tsum_add
    _ ≤ (∑' n : ℕ, ENNReal.ofReal (2 ^ t) * (⨆ _ : (A n).Nonempty, ediam (A n) ^ t)) + ε :=
        add_le_add le_rfl hη_sum.le

/-- Lower comparison at $q = 0$ and $t \ge 0$:
$\mu\mathrm{H}[t](E) \le \mathcal{H}_\mu^{0,t}(E)$. -/
theorem hausdorffMeasure_le_multifractalHausdorffOuterMeasure_zero (μ : Measure X) {t : ℝ}
    (ht : 0 ≤ t) (E : Set X) :
    μH[t] E ≤ multifractalHausdorffOuterMeasure μ 0 t E := by
  rcases E.eq_empty_or_nonempty with rfl | hE; · simp
  set M := multifractalHausdorffOuterMeasure μ 0 t E
  rcases eq_or_ne M ⊤ with hM | hM; · simp [hM]
  have hex : ∀ n : ℕ, ∃ (I : Set ℕ) (x : ℕ → X) (r : ℕ → ℝ),
      IsCenteredBallCover (1 / (n + 1 : ℝ)) E I x r ∧
        (∑' i : I, ENNReal.ofReal (2 * r i.val) ^ t) ≤ M + ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
    have hlt : multifractalHausdorffPreMeasureAux μ 0 t (1 / (n + 1 : ℝ)) E <
        M + ((n : ℝ≥0∞) + 1)⁻¹ :=
      ((multifractalHausdorffPreMeasureAux_le_preMeasure μ 0 t Nat.one_div_pos_of_nat E).trans
        (multifractalHausdorffPreMeasure_le_outerMeasure μ 0 t E)).trans_lt
        (ENNReal.lt_add_right hM (ENNReal.inv_pos.2 (by simp)).ne')
    rw [multifractalHausdorffPreMeasureAux_def, iSup_pos hE] at hlt
    obtain ⟨I, x, r, hc, hsum⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt
    exact ⟨I, x, r, hc, by simpa [multifractalWeight_zero_left] using hsum.le⟩
  choose I x r hc hsum using hex
  have hδ : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  have hlim : Tendsto (fun n : ℕ ↦ M + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 M) := by
    simpa using tendsto_const_nhds.add (ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_add_atTop_nat 1))
  have hediam : ∀ n (i : I n), ediam (closedBall (x n i.val) (r n i.val)) ≤
      ENNReal.ofReal (2 * r n i.val) := fun n i ↦ by
    simpa [ENNReal.ofReal_mul zero_le_two] using
      (ediam_closedBall_le (x := x n i.val) (r := r n i.val))
  calc
    μH[t] E
      ≤ liminf (fun n ↦ ∑' i : I n, ediam (closedBall (x n i.val) (r n i.val)) ^ t) atTop :=
        Measure.hausdorffMeasure_le_liminf_tsum t E _ hδ
          (fun n (i : I n) ↦ closedBall (x n i.val) (r n i.val))
          (Eventually.of_forall fun n i ↦ (hediam n i).trans
            (ENNReal.ofReal_le_ofReal (by linarith [(hc n).radius_lt i.property])))
          (Eventually.of_forall fun n z hz ↦ by
            obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp ((hc n).subset_iUnion hz)
            exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzi⟩)
    _ ≤ liminf (fun n : ℕ ↦ M + ((n : ℝ≥0∞) + 1)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦
          (tsum_le_tsum fun i ↦ ENNReal.rpow_le_rpow (hediam n i) ht).trans (hsum n))
    _ = M := hlim.liminf_eq

/-- Upper comparison at $q = 0$ and $t \ge 0$ for Borel multifractal Hausdorff measure. -/
theorem mul_multifractalHausdorffMeasure_zero_le_hausdorffMeasure (μ : Measure X) {t : ℝ}
    (ht : 0 ≤ t) (E : Set X) :
    ENNReal.ofReal (2 ^ (-t)) * multifractalHausdorffMeasure μ 0 t E ≤ μH[t] E := by
  obtain ⟨B, hEB, hBm, hBE⟩ := exists_measurable_superset (μH[t] : Measure X) E
  calc
    ENNReal.ofReal (2 ^ (-t)) * multifractalHausdorffMeasure μ 0 t E
      ≤ ENNReal.ofReal (2 ^ (-t)) * multifractalHausdorffMeasure μ 0 t B :=
        mul_le_mul' le_rfl (measure_mono hEB)
    _ = ENNReal.ofReal (2 ^ (-t)) * multifractalHausdorffOuterMeasure μ 0 t B := by
        rw [multifractalHausdorffMeasure_apply μ 0 t hBm]
    _ ≤ μH[t] B := mul_multifractalHausdorffOuterMeasure_zero_le_hausdorffMeasure μ ht B
    _ = μH[t] E := hBE

/-- Lower comparison at $q = 0$ and $t \ge 0$ for Borel multifractal Hausdorff measure. -/
theorem hausdorffMeasure_le_multifractalHausdorffMeasure_zero (μ : Measure X) {t : ℝ}
    (ht : 0 ≤ t) (E : Set X) :
    μH[t] E ≤ multifractalHausdorffMeasure μ 0 t E :=
  (hausdorffMeasure_le_multifractalHausdorffOuterMeasure_zero μ ht E).trans
    (multifractalHausdorffOuterMeasure_le_multifractalHausdorffMeasure μ 0 t E)

end QZeroHausdorff
end BesicovitchAndZero
end MeasureTheory

end
