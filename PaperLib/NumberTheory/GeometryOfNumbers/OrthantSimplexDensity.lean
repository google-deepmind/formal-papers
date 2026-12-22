module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Convex.CoordinateSimplex

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Orthant Simplices and Periodic Lattice-Point Density

Euclidean volume, stars-and-bars lattice-point enumeration, and asymptotic density of
coordinatewise periodic subsets of `ℕ` in dilated orthant simplices
`P_x = {z ∈ ℝ_{\ge 0}^d | ∑ i, z i ≤ x}` for all `d : ℕ` (including `d = 0`) and `x : ℝ`.

## Main declarations

- `MeasureTheory.orthantSimplex`, `MeasureTheory.volume_orthantSimplex`,
  `MeasureTheory.volume_real_orthantSimplex`,
  `MeasureTheory.orthantSimplex_one_eq_coordinateSimplex`.
- `MeasureTheory.orthantSimplexLattice`, `MeasureTheory.posOrthantSimplexLattice`,
  `MeasureTheory.card_orthantSimplexLattice_eq_choose`,
  `MeasureTheory.tendsto_card_orthantSimplexLattice_div_volume`,
  `MeasureTheory.tendsto_card_posOrthantSimplexLattice_div_card_orthantSimplexLattice`.
- `MeasureTheory.IsNatPeriodic`, `MeasureTheory.natPeriodCount`, `MeasureTheory.orthantBox`,
  `MeasureTheory.coordProdCount`, `MeasureTheory.innerBoxGrid`, `MeasureTheory.outerBoxGrid`,
  `MeasureTheory.innerBoxUnion`, `MeasureTheory.outerBoxUnion`.
- `MeasureTheory.tendsto_coordProdCount_orthantSimplex_div_volume`,
  `MeasureTheory.tendsto_coordProdCount_orthantSimplex_div_card`,
  `MeasureTheory.tendsto_card_posOrthantSimplexLattice_filter_div_card_pos`, and 1D corollaries on
  `Finset.Iic ⌊x⌋₊` and `Finset.Icc 1 ⌊x⌋₊`.

## References

* Boris Bukh, Ting-Wei Chao, *Sharp density bounds on the finite field Kakeya problem*,
  arXiv:2108.00074 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Orthant Simplices and Their Volume -/

section OrthantSimplex

/-- The dilated orthant simplex `{z : Fin d → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ x}`. -/
def orthantSimplex (d : ℕ) (x : ℝ) : Set (Fin d → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ x}

theorem orthantSimplex_def (d : ℕ) (x : ℝ) :
    orthantSimplex d x = {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ x} := rfl

@[simp, grind =] theorem mem_orthantSimplex_iff {d : ℕ} {x : ℝ} {z : Fin d → ℝ} :
    z ∈ orthantSimplex d x ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ x := Iff.rfl

/-- At dilation `x = 1`, `orthantSimplex d 1` equals `TauCeti.coordinateSimplex (Fin d)`. -/
theorem orthantSimplex_one_eq_coordinateSimplex (d : ℕ) :
    orthantSimplex d 1 = TauCeti.coordinateSimplex (Fin d) := by
  ext z; simp [TauCeti.mem_coordinateSimplex]

/-- For negative dilation `x < 0`, `orthantSimplex d x` is empty. -/
theorem orthantSimplex_eq_empty_of_lt_zero {d : ℕ} {x : ℝ} (hx : x < 0) :
    orthantSimplex d x = ∅ := by
  ext z; simp only [mem_orthantSimplex_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun hz ↦ hx.trans_le (Finset.sum_nonneg fun i _ ↦ hz i)

/-- `orthantSimplex d` is monotone in the dilation parameter `x`. -/
theorem orthantSimplex_mono {d : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    orthantSimplex d x ⊆ orthantSimplex d y := fun _ hz ↦ ⟨hz.1, hz.2.trans hxy⟩

/-- In dimension `d = 0`, `orthantSimplex 0 x` is the entire space whenever `0 ≤ x`. -/
theorem orthantSimplex_zero_dim {x : ℝ} (hx : 0 ≤ x) : orthantSimplex 0 x = Set.univ := by
  ext; simp [hx]

/-- Every dilated orthant simplex `orthantSimplex d x` is closed. -/
theorem isClosed_orthantSimplex (d : ℕ) (x : ℝ) : IsClosed (orthantSimplex d x) := by
  rw [orthantSimplex_def, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

/-- Every dilated orthant simplex `orthantSimplex d x` is measurable. -/
theorem measurableSet_orthantSimplex (d : ℕ) (x : ℝ) : MeasurableSet (orthantSimplex d x) :=
  (isClosed_orthantSimplex d x).measurableSet

/-- Every dilated orthant simplex `orthantSimplex d x` is compact. -/
theorem isCompact_orthantSimplex (d : ℕ) (x : ℝ) : IsCompact (orthantSimplex d x) :=
  (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := fun _ ↦ max x 0)).of_isClosed_subset
    (isClosed_orthantSimplex d x) fun _ hz ↦ ⟨hz.1, fun i ↦
      ((Finset.single_le_sum (fun j _ ↦ hz.1 j) (Finset.mem_univ i)).trans hz.2).trans
        (le_max_left x 0)⟩

/-- Exact Lebesgue measure of the dilated orthant simplex `orthantSimplex d x` for `0 ≤ x`. -/
theorem volume_orthantSimplex (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    volume (orthantSimplex d x) = ENNReal.ofReal (x ^ d / (Nat.factorial d : ℝ)) := by
  induction d generalizing x with
  | zero =>
    rw [orthantSimplex_zero_dim hx, show (Set.univ : Set (Fin 0 → ℝ)) =
      Set.pi Set.univ fun _ : Fin 0 ↦ Set.univ by ext; simp, volume_pi_pi]; simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let A : Set (ℝ × (Fin d → ℝ)) := {p | p.1 ∈ Icc 0 x ∧ p.2 ∈ orthantSimplex d (x - p.1)}
    have hpre : orthantSimplex (d + 1) x = e ⁻¹' A := by
      ext z
      have he2 : (e z).2 = fun j : Fin d ↦ z j.succ :=
        funext fun j ↦ congrArg z (congrFun Fin.succAbove_zero j)
      simp only [mem_orthantSimplex_iff, Set.mem_preimage, A, mem_ofPred_eq, Set.mem_Icc,
        show (e z).1 = z 0 from rfl, he2, Fin.sum_univ_succ, Fin.forall_fin_succ]
      refine ⟨fun ⟨⟨hz0, hzs⟩, hsum⟩ ↦ ⟨⟨hz0, ?_⟩, hzs, by linarith⟩,
        fun ⟨⟨hz0, _⟩, hzs, hsum⟩ ↦ ⟨⟨hz0, hzs⟩, by linarith⟩⟩
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hzs i]
    have hmeas : MeasurableSet A := by
      rw [show A = {p : ℝ × (Fin d → ℝ) | p.1 ∈ Icc 0 x} ∩
          ((⋂ i : Fin d, {p : ℝ × (Fin d → ℝ) | 0 ≤ p.2 i}) ∩
            {p : ℝ × (Fin d → ℝ) | ∑ i, p.2 i ≤ x - p.1}) by ext p; simp [A]]
      exact (measurableSet_Icc.preimage measurable_fst).inter <|
        (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
          ((measurable_pi_apply i).comp measurable_snd)).inter
        (measurableSet_le (Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply i).comp measurable_snd) (measurable_const.sub measurable_fst))
    rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply hmeas]
    have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹' A) =
        (Icc 0 x).indicator (fun t ↦ ENNReal.ofReal ((x - t) ^ d / (Nat.factorial d : ℝ))) t := by
      intro t; by_cases ht : t ∈ Icc 0 x
      · rw [indicator_of_mem ht, show Prod.mk t ⁻¹' A = orthantSimplex d (x - t) by
          ext y; simp only [Set.mem_preimage, A, mem_ofPred_eq, ht, true_and],
          ih (sub_nonneg.mpr ht.2)]
      · rw [indicator_of_notMem ht, show Prod.mk t ⁻¹' A = ∅ by
          ext y; simp only [Set.mem_preimage, A, mem_ofPred_eq, ht, false_and, mem_empty_iff_false],
          measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous
        fun t : ℝ ↦ (x - t) ^ d / (Nat.factorial d : ℝ)).integrableOn_Ioc (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) d) (Nat.cast_nonneg _)),
      ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ d) x]
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero d)]
    rw [div_div]; congr 2; push_cast [Nat.factorial_succ]; ring

/-- Real-valued Lebesgue volume `x ^ d / d!` of `orthantSimplex d x` for `0 ≤ x`. -/
theorem volume_real_orthantSimplex (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    volume.real (orthantSimplex d x) = x ^ d / (Nat.factorial d : ℝ) := by
  rw [Measure.real, volume_orthantSimplex d hx,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hx d) (Nat.cast_nonneg _))]

end OrthantSimplex

/-! ### 2. Lattice Points in Orthant Simplices and Stars-and-Bars Asymptotics -/

section OrthantSimplexLattice

/-- The finite set of nonnegative integer tuples `k : Fin d → ℕ` lying in `orthantSimplex d x`. -/
noncomputable def orthantSimplexLattice (d : ℕ) (x : ℝ) : Finset (Fin d → ℕ) :=
  if 0 ≤ x then
    (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic ⌊x⌋₊).filter fun k ↦ ∑ i, k i ≤ ⌊x⌋₊
  else ∅

theorem orthantSimplexLattice_def (d : ℕ) (x : ℝ) :
    orthantSimplexLattice d x = if 0 ≤ x then
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic ⌊x⌋₊).filter fun k ↦ ∑ i, k i ≤ ⌊x⌋₊
    else ∅ := rfl

@[simp, grind =] theorem mem_orthantSimplexLattice_iff {d : ℕ} {x : ℝ} {k : Fin d → ℕ} :
    k ∈ orthantSimplexLattice d x ↔ ∑ i, (k i : ℝ) ≤ x := by
  rw [orthantSimplexLattice_def]; split_ifs with hx
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic, ← Nat.cast_sum,
      Nat.le_floor_iff hx]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ (Nat.cast_le (α := ℝ)).mpr
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) |>.trans h, h⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_le]
    exact (lt_of_not_ge hx).trans_le (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)

theorem mem_orthantSimplexLattice_iff_mem_orthantSimplex {d : ℕ} {x : ℝ} {k : Fin d → ℕ} :
    k ∈ orthantSimplexLattice d x ↔ (fun i ↦ (k i : ℝ)) ∈ orthantSimplex d x := by
  simp [Nat.cast_nonneg]

/-- For negative dilation `x < 0`, `orthantSimplexLattice d x` is empty. -/
theorem orthantSimplexLattice_eq_empty_of_lt_zero {d : ℕ} {x : ℝ} (hx : x < 0) :
    orthantSimplexLattice d x = ∅ := by
  rw [orthantSimplexLattice_def, ite_eq_right_iff]; exact fun h ↦ absurd h hx.not_ge

/-- The finite set of strictly positive integer tuples `k : Fin d → ℕ` in `orthantSimplex d x`. -/
noncomputable def posOrthantSimplexLattice (d : ℕ) (x : ℝ) : Finset (Fin d → ℕ) :=
  (orthantSimplexLattice d x).filter fun k ↦ ∀ i, 1 ≤ k i

theorem posOrthantSimplexLattice_def (d : ℕ) (x : ℝ) :
    posOrthantSimplexLattice d x = (orthantSimplexLattice d x).filter fun k ↦ ∀ i, 1 ≤ k i := rfl

@[simp, grind =] theorem mem_posOrthantSimplexLattice_iff {d : ℕ} {x : ℝ} {k : Fin d → ℕ} :
    k ∈ posOrthantSimplexLattice d x ↔ ∑ i, (k i : ℝ) ≤ x ∧ ∀ i, 1 ≤ k i := by
  rw [posOrthantSimplexLattice_def, Finset.mem_filter, mem_orthantSimplexLattice_iff]

/-- Every strictly positive lattice tuple in `orthantSimplex d x` lies in
`orthantSimplexLattice d x`. -/
theorem posOrthantSimplexLattice_subset (d : ℕ) (x : ℝ) :
    posOrthantSimplexLattice d x ⊆ orthantSimplexLattice d x := Finset.filter_subset _ _

private theorem card_orthantSimplexLattice_nat (d n : ℕ) :
    #((Fintype.piFinset fun _ : Fin d ↦ Finset.Iic n).filter fun k ↦ ∑ i, k i ≤ n) =
      Nat.choose (n + d) d := by
  induction d generalizing n with
  | zero =>
    rw [Nat.choose_zero_right]
    exact Finset.card_eq_one.mpr ⟨Fin.elim0, by
      ext k; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
        Finset.mem_singleton, IsEmpty.forall_iff]
      exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0, fun _ ↦ ⟨trivial, by simp⟩⟩⟩
  | succ d ih =>
    let T (k m : ℕ) : Finset (Fin k → ℕ) :=
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic m).filter fun f ↦ ∑ i, f i ≤ m
    let cons (a : ℕ) (g : Fin d → ℕ) : Fin (d + 1) → ℕ := Fin.cons a g
    have hbi : T (d + 1) n =
        (Finset.range (n + 1)).biUnion fun a ↦ (T d (n - a)).image (cons a) := by
      ext f; simp only [T, cons, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Fin.sum_univ_succ]
      constructor
      · intro hf
        refine ⟨f 0, Nat.lt_succ_of_le (hf.1 0), Fin.tail f, ⟨fun i ↦ ?_, ?_⟩, Fin.cons_self_tail f⟩
        · have := Finset.single_le_sum (f := fun j : Fin d ↦ f j.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          change f i.succ ≤ n - f 0; omega
        · change ∑ i : Fin d, f i.succ ≤ n - f 0; omega
      · rintro ⟨a, ha, g, ⟨hg1, hg2⟩, rfl⟩
        exact ⟨fun i ↦ Fin.cases (Nat.lt_succ_iff.mp ha)
          (fun j ↦ (hg1 j).trans (Nat.sub_le _ _)) i,
          by simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩
    have hdisj : ((Finset.range (n + 1) : Set ℕ)).PairwiseDisjoint
        fun a ↦ (T d (n - a)).image (cons a) := by
      intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]
      intro f hfa hfb; simp only [Finset.mem_image] at hfa hfb
      obtain ⟨_, _, rfl⟩ := hfa; obtain ⟨_, _, heq⟩ := hfb
      have h0 : b = a := by simpa [cons] using congrFun heq 0
      exact hab h0.symm
    change #(T (d + 1) n) = _
    rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
          ext i; simpa [cons] using congrFun h i.succ), ih (n - a)],
      show ∑ a ∈ Finset.range (n + 1), (n - a + d).choose d =
          ∑ a ∈ Finset.range (n + 1), (n + 1 - 1 - a + d).choose d from rfl,
      Finset.sum_range_reflect (fun i ↦ Nat.choose (i + d) d) (n + 1)]
    simpa [add_assoc, add_comm, add_left_comm] using Nat.sum_range_add_choose n d

/-- Exact stars-and-bars cardinality `#(orthantSimplexLattice d x) = (⌊x⌋₊ + d).choose d`. -/
theorem card_orthantSimplexLattice_eq_choose (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    #(orthantSimplexLattice d x) = Nat.choose (⌊x⌋₊ + d) d := by
  rw [orthantSimplexLattice_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
    card_orthantSimplexLattice_nat]

/-- Coordinate shift `k ↦ fun i ↦ k i - 1` identifies `posOrthantSimplexLattice d x` with
`orthantSimplexLattice d (x - d)` for all `d : ℕ` and `x : ℝ`. -/
theorem card_posOrthantSimplexLattice_eq (d : ℕ) (x : ℝ) :
    #(posOrthantSimplexLattice d x) = #(orthantSimplexLattice d (x - (d : ℝ))) :=
  Finset.card_bij (fun k _ i ↦ k i - 1)
    (fun k hk ↦ by
      rw [mem_posOrthantSimplexLattice_iff] at hk; rw [mem_orthantSimplexLattice_iff]
      have hsub : ∑ i : Fin d, ((k i - 1 : ℕ) : ℝ) = (∑ i : Fin d, (k i : ℝ)) - (d : ℝ) := by
        simp [Nat.cast_sub (hk.2 _), Finset.sum_sub_distrib]
      linarith [hk.1])
    (fun _ hk₁ _ hk₂ heq ↦ by
      rw [mem_posOrthantSimplexLattice_iff] at hk₁ hk₂
      ext i; have := hk₁.2 i; have := hk₂.2 i; have := congrFun heq i; omega)
    (fun k hk ↦ by
      rw [mem_orthantSimplexLattice_iff] at hk
      refine ⟨fun i ↦ k i + 1, ?_, by ext i; simp⟩
      rw [mem_posOrthantSimplexLattice_iff]
      have hadd : ∑ i : Fin d, ((k i + 1 : ℕ) : ℝ) = (∑ i : Fin d, (k i : ℝ)) + (d : ℝ) := by
        simp [Nat.cast_add, Finset.sum_add_distrib]
      exact ⟨by linarith, fun i ↦ Nat.succ_le_succ (Nat.zero_le _)⟩)

private theorem tendsto_natFloor_div_self :
    Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
  have hlow : Tendsto (fun x : ℝ ↦ (1 : ℝ) - 1 / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [sub_div' hx.ne', one_mul]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one x]) hx.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

private theorem tendsto_add_div_pow (c : ℝ) (d : ℕ) :
    Tendsto (fun x : ℝ ↦ ((x + c) / x) ^ d) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + c / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
  have hbase : Tendsto (fun x : ℝ ↦ (x + c) / x) atTop (𝓝 1) := h1.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [add_div, div_self hx.ne']
  simpa using hbase.pow d

private theorem tendsto_div_of_div_volume {d : ℕ} {f g : ℝ → ℝ} {L : ℝ}
    (hf : Tendsto (fun x : ℝ ↦ f x / (x ^ d / (Nat.factorial d : ℝ))) atTop (𝓝 L))
    (hg : Tendsto (fun x : ℝ ↦ g x / (x ^ d / (Nat.factorial d : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ f x / g x) atTop (𝓝 L) := by
  have hdiv := hf.div hg one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_div_div_cancel_right₀
    (div_ne_zero (pow_ne_zero d hx.ne') (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))) _ _

/-- For every `d : ℕ` (including `d = 0`), `#(orthantSimplexLattice d x) / (x ^ d / d!) → 1`. -/
theorem tendsto_card_orthantSimplexLattice_div_volume (d : ℕ) :
    Tendsto (fun x : ℝ ↦ (#(orthantSimplexLattice d x) : ℝ) / (x ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun x : ℝ ↦ ∏ i ∈ Finset.range d, (((⌊x⌋₊ : ℝ) + ((d - i : ℕ) : ℝ)) / x))
      atTop (𝓝 1) := by
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range d) fun i _ ↦
      (by simpa using tendsto_natFloor_div_self.add (tendsto_const_nhds.div_atTop tendsto_id) :
        Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x + ((d - i : ℕ) : ℝ) / x) atTop (𝓝 1)).congr
        fun x ↦ (add_div _ _ _).symm
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [card_orthantSimplexLattice_eq_choose d hx.le, div_div_eq_mul_div, ← Nat.cast_mul,
    mul_comm (Nat.choose _ _), ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range]
  congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
    rw [Nat.add_sub_assoc (Finset.mem_range.mp hi).le ⌊x⌋₊, Nat.cast_add]

/-- The ratio `#(posOrthantSimplexLattice d x) / (x ^ d / d!)` converges to `1` as `x → ∞`. -/
theorem tendsto_card_posOrthantSimplexLattice_div_volume (d : ℕ) :
    Tendsto (fun x : ℝ ↦ (#(posOrthantSimplexLattice d x) : ℝ) / (x ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 1) := by
  have hmul : Tendsto (fun x : ℝ ↦ ((#(orthantSimplexLattice d (x + -(d : ℝ))) : ℝ) /
      ((x + -(d : ℝ)) ^ d / (Nat.factorial d : ℝ))) * ((x + -(d : ℝ)) / x) ^ d)
      atTop (𝓝 1) := by
    simpa using ((tendsto_card_orthantSimplexLattice_div_volume d).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -(d : ℝ))))).mul
      (tendsto_add_div_pow (-(d : ℝ)) d)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (d : ℝ)] with x hx
  have hx0 : x ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg d) hx).ne'
  have hxd : x - (d : ℝ) ≠ 0 := (sub_pos.mpr hx).ne'
  rw [card_posOrthantSimplexLattice_eq, ← sub_eq_add_neg, div_pow]; field_simp [hx0, hxd]

/-- The ratio `#(posOrthantSimplexLattice d x) / #(orthantSimplexLattice d x)` tends to `1`. -/
theorem tendsto_card_posOrthantSimplexLattice_div_card_orthantSimplexLattice (d : ℕ) :
    Tendsto (fun x : ℝ ↦ (#(posOrthantSimplexLattice d x) : ℝ) / (#(orthantSimplexLattice d x) : ℝ))
      atTop (𝓝 1) :=
  tendsto_div_of_div_volume (tendsto_card_posOrthantSimplexLattice_div_volume d)
    (tendsto_card_orthantSimplexLattice_div_volume d)

end OrthantSimplexLattice

/-! ### 3. Periodic Subsets of `ℕ`, Half-Open Boxes, and Product Counts -/

section NatPeriodic

/-- A subset `S : Set ℕ` is `m`-periodic if `0 < m` and `n + m ∈ S ↔ n ∈ S` for all `n : ℕ`. -/
def IsNatPeriodic (m : ℕ) (S : Set ℕ) : Prop := 0 < m ∧ ∀ n, n + m ∈ S ↔ n ∈ S

@[simp, grind =] theorem isNatPeriodic_iff {m : ℕ} {S : Set ℕ} :
    IsNatPeriodic m S ↔ 0 < m ∧ ∀ n, n + m ∈ S ↔ n ∈ S := Iff.rfl

/-- The period `m` of an `m`-periodic subset of `ℕ` is strictly positive. -/
theorem IsNatPeriodic.pos {m : ℕ} {S : Set ℕ} (h : IsNatPeriodic m S) : 0 < m := h.1

/-- Shifting by any natural multiple `q * m` preserves membership in an `m`-periodic set. -/
theorem IsNatPeriodic.add_mul_mem_iff {m : ℕ} {S : Set ℕ} (h : IsNatPeriodic m S) (n q : ℕ) :
    n + q * m ∈ S ↔ n ∈ S := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← add_assoc, h.2, ih]

/-- Membership in an `m`-periodic subset of `ℕ` depends only on the residue modulo `m`. -/
theorem IsNatPeriodic.mod_mem_iff {m : ℕ} {S : Set ℕ} (h : IsNatPeriodic m S) (n : ℕ) :
    n % m ∈ S ↔ n ∈ S := by
  have hdiv : n % m + (n / m) * m = n := by rw [mul_comm, Nat.mod_add_div]
  simpa [hdiv] using (h.add_mul_mem_iff (n % m) (n / m)).symm

/-- `Set.univ` is `m`-periodic for every positive `m`. -/
theorem IsNatPeriodic.univ {m : ℕ} (hm : 0 < m) : IsNatPeriodic m Set.univ := ⟨hm, fun _ ↦ Iff.rfl⟩

/-- `∅` is `m`-periodic for every positive `m`. -/
theorem IsNatPeriodic.empty {m : ℕ} (hm : 0 < m) : IsNatPeriodic m ∅ := ⟨hm, fun _ ↦ Iff.rfl⟩

/-- The complement of an `m`-periodic subset of `ℕ` is `m`-periodic. -/
theorem IsNatPeriodic.compl {m : ℕ} {S : Set ℕ} (h : IsNatPeriodic m S) : IsNatPeriodic m Sᶜ :=
  ⟨h.1, fun n ↦ (h.2 n).not⟩

/-- The intersection of two `m`-periodic subsets of `ℕ` is `m`-periodic. -/
theorem IsNatPeriodic.inter {m : ℕ} {S T : Set ℕ} (hS : IsNatPeriodic m S)
    (hT : IsNatPeriodic m T) : IsNatPeriodic m (S ∩ T) :=
  ⟨hS.1, fun n ↦ and_congr (hS.2 n) (hT.2 n)⟩

/-- The union of two `m`-periodic subsets of `ℕ` is `m`-periodic. -/
theorem IsNatPeriodic.union {m : ℕ} {S T : Set ℕ} (hS : IsNatPeriodic m S)
    (hT : IsNatPeriodic m T) : IsNatPeriodic m (S ∪ T) :=
  ⟨hS.1, fun n ↦ or_congr (hS.2 n) (hT.2 n)⟩

/-- Non-vacuity witness: the set of even natural numbers is `2`-periodic. -/
theorem isNatPeriodic_even : IsNatPeriodic 2 {n : ℕ | Even n} :=
  ⟨by decide, fun n ↦ by simp [Nat.even_add]⟩

/-- Non-tautology witness: the singleton `{0}` is not `m`-periodic for any `m : ℕ`. -/
theorem not_isNatPeriodic_singleton_zero (m : ℕ) : ¬ IsNatPeriodic m ({0} : Set ℕ) := by
  rintro ⟨hm, hper⟩; have h0 : 0 + m ∈ ({0} : Set ℕ) := (hper 0).mpr rfl
  simp only [zero_add, mem_singleton_iff] at h0; exact hm.ne' h0

/-- The number of residues `r ∈ Finset.range m` belonging to `S : Set ℕ`. -/
noncomputable def natPeriodCount (m : ℕ) (S : Set ℕ) : ℕ := by
  classical exact #((Finset.range m).filter (· ∈ S))

theorem natPeriodCount_def (m : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    natPeriodCount m S = #((Finset.range m).filter (· ∈ S)) := by
  classical simp only [natPeriodCount]; congr 1; ext r; simp

/-- The residue count `natPeriodCount m S` is at most the period `m`. -/
theorem natPeriodCount_le (m : ℕ) (S : Set ℕ) : natPeriodCount m S ≤ m := by
  classical
  rw [natPeriodCount_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

@[simp] theorem natPeriodCount_univ (m : ℕ) : natPeriodCount m Set.univ = m := by
  classical rw [natPeriodCount_def]; simp

@[simp] theorem natPeriodCount_empty (m : ℕ) : natPeriodCount m ∅ = 0 := by
  classical rw [natPeriodCount_def]; simp

/-- Every block `[a, a + m)` contains `natPeriodCount m S` elements of an `m`-periodic `S`. -/
theorem IsNatPeriodic.card_Ico_filter_eq {m : ℕ} {S : Set ℕ} (h : IsNatPeriodic m S) (a : ℕ)
    [DecidablePred (· ∈ S)] : #((Finset.Ico a (a + m)).filter (· ∈ S)) = natPeriodCount m S := by
  rw [natPeriodCount_def]
  refine Finset.card_bij (fun n _ ↦ n % m) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ hmod ↦ ?_)
    (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
    exact ⟨Nat.mod_lt n h.1, (h.mod_mem_iff n).mpr hn.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
    have h1 := Nat.div_add_mod n₁ m; have h2 := Nat.div_add_mod n₂ m
    have hq : n₁ / m = n₂ / m := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
    rw [hq] at h1; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hr
    let n : ℕ := a + (r + m - a % m) % m
    have hmod_lt : a % m < m := Nat.mod_lt a h.1
    have hn_mod : n % m = r := by
      simp only [n]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, show a % m + (r + m - a % m) = r + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ h.1) a⟩,
      (h.mod_mem_iff n).mp (hn_mod.symm ▸ hr.2)⟩, hn_mod⟩

end NatPeriodic

section BoxesAndProductCount

variable {d : ℕ}

/-- The half-open axis-aligned coordinate box `∏ i, [z i, z i + m i)` in `Fin d → ℝ`. -/
def orthantBox (m z : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {y | ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + (m i : ℝ)}

theorem orthantBox_def (m z : Fin d → ℕ) :
    orthantBox m z = {y | ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + (m i : ℝ)} := rfl

@[simp, grind =] theorem mem_orthantBox_iff {m z : Fin d → ℕ} {y : Fin d → ℝ} :
    y ∈ orthantBox m z ↔ ∀ i, (z i : ℝ) ≤ y i ∧ y i < (z i : ℝ) + (m i : ℝ) := Iff.rfl

/-- `orthantBox m z` is the coordinatewise product of half-open intervals `[z i, z i + m i)`. -/
theorem orthantBox_eq_pi_Ico (m z : Fin d → ℕ) :
    orthantBox m z = Set.pi Set.univ fun i ↦ Set.Ico (z i : ℝ) ((z i : ℝ) + (m i : ℝ)) := by
  ext y; simp

/-- Every half-open coordinate box `orthantBox m z` is measurable. -/
theorem measurableSet_orthantBox (m z : Fin d → ℕ) : MeasurableSet (orthantBox m z) := by
  rw [orthantBox_eq_pi_Ico]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Every half-open coordinate box `orthantBox m z` is bounded. -/
theorem isBounded_orthantBox (m z : Fin d → ℕ) : Bornology.IsBounded (orthantBox m z) :=
  (isCompact_Icc (a := fun i ↦ (z i : ℝ)) (b := fun i ↦ (z i : ℝ) + (m i : ℝ))).isBounded.subset
    fun _ hy ↦ ⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2.le⟩

/-- Exact Lebesgue measure of `orthantBox m z`. -/
theorem volume_orthantBox (m z : Fin d → ℕ) :
    volume (orthantBox m z) = ∏ i, ENNReal.ofReal (m i : ℝ) := by
  rw [orthantBox_eq_pi_Ico, volume_pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Real.volume_Ico, add_sub_cancel_left]

/-- Exact real-valued Lebesgue volume `∏ i, (m i : ℝ)` of `orthantBox m z`. -/
theorem volume_real_orthantBox (m z : Fin d → ℕ) :
    volume.real (orthantBox m z) = ∏ i, (m i : ℝ) := by
  rw [Measure.real, volume_orthantBox, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (Nat.cast_nonneg _)

/-- The number of lattice points `k : Fin d → ℕ` in `D` with `k i ∈ S i` for every `i`. -/
noncomputable def coordProdCount (S : Fin d → Set ℕ) (D : Set (Fin d → ℝ)) : ℕ :=
  Set.ncard {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ D ∧ ∀ i, k i ∈ S i}

theorem coordProdCount_def (S : Fin d → Set ℕ) (D : Set (Fin d → ℝ)) :
    coordProdCount S D =
      Set.ncard {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ D ∧ ∀ i, k i ∈ S i} := rfl

@[simp] theorem coordProdCount_empty (S : Fin d → Set ℕ) : coordProdCount S ∅ = 0 := by
  rw [coordProdCount_def]; simp

/-- Any bounded subset of `Fin d → ℝ` contains only finitely many nonnegative integer points. -/
theorem finite_natCast_preimage_of_isBounded {D : Set (Fin d → ℝ)}
    (hD : Bornology.IsBounded D) : {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ D}.Finite := by
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : Fin d → ℝ)
  refine ((Fintype.piFinset fun _ : Fin d ↦ Finset.Iic ⌊max R 0⌋₊).finite_toSet).subset
    fun k hk ↦ ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Iic]; intro i
  have hle := (norm_le_pi_norm (fun j ↦ (k j : ℝ)) i).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hk)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k i))] at hle
  exact (Nat.le_floor_iff (le_max_right R 0)).mpr (hle.trans (le_max_left R 0))

/-- Monotonicity of `coordProdCount S` on subsets with finitely many qualifying lattice points. -/
theorem coordProdCount_mono (S : Fin d → Set ℕ) {D₁ D₂ : Set (Fin d → ℝ)} (hsub : D₁ ⊆ D₂)
    (hfin : {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ D₂ ∧ ∀ i, k i ∈ S i}.Finite) :
    coordProdCount S D₁ ≤ coordProdCount S D₂ :=
  Set.ncard_le_ncard (fun _ hk ↦ ⟨hsub hk.1, hk.2⟩) hfin

/-- Finite additivity of `coordProdCount S` over pairwise disjoint families indexed by a
`Finset`. -/
theorem coordProdCount_biUnion_finset {ι : Type*} (S : Fin d → Set ℕ) (s : Finset ι)
    (D : ι → Set (Fin d → ℝ)) (hdisj : (s : Set ι).PairwiseDisjoint D)
    (hfin : ∀ a ∈ s, {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ D a ∧ ∀ i, k i ∈ S i}.Finite) :
    coordProdCount S (⋃ a ∈ s, D a) = ∑ a ∈ s, coordProdCount S (D a) := by
  classical
  let g (a : ι) : Finset (Fin d → ℕ) := if ha : a ∈ s then (hfin a ha).toFinset else ∅
  have hmem : ∀ a ∈ s, ∀ k, k ∈ g a ↔ (fun i ↦ (k i : ℝ)) ∈ D a ∧ ∀ i, k i ∈ S i := fun a ha k ↦ by
    simp [g, ha]
  have hset : {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ ⋃ a ∈ s, D a ∧ ∀ i, k i ∈ S i} =
      ((s.biUnion g : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) := by
    ext k; simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨a, ha, hka⟩, hkS⟩ ↦ ⟨a, ha, (hmem a ha k).mpr ⟨hka, hkS⟩⟩,
      fun ⟨a, ha, hkg⟩ ↦ let ⟨hka, hkS⟩ := (hmem a ha k).mp hkg; ⟨⟨a, ha, hka⟩, hkS⟩⟩
  rw [coordProdCount_def, hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [coordProdCount_def, ← Set.ncard_coe_finset]; congr 1; ext k; simpa using hmem a ha k
  · intro a ha b hb hab; rw [Function.onFun, Finset.disjoint_left]; intro k hka hkb
    exact Set.disjoint_left.mp (hdisj ha hb hab) ((hmem a ha k).mp hka).1 ((hmem b hb k).mp hkb).1

/-- Exact periodic lattice count `∏ i, natPeriodCount (m i) (S i)` on `orthantBox m z`. -/
theorem coordProdCount_orthantBox {m z : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    coordProdCount S (orthantBox m z) = ∏ i, natPeriodCount (m i) (S i) := by
  classical
  rw [coordProdCount_def, show {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ orthantBox m z ∧
      ∀ i, k i ∈ S i} = ((Fintype.piFinset fun i ↦ (Finset.Ico (z i) (z i + m i)).filter
      (· ∈ S i)) : Set (Fin d → ℕ)) by
    ext k; simp only [mem_ofPred_eq, mem_orthantBox_iff, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨hbox, hkS⟩ i ↦ ⟨⟨Nat.cast_le.mp (hbox i).1,
        Nat.cast_lt.mp (by simpa [Nat.cast_add] using (hbox i).2)⟩, hkS i⟩,
      fun h ↦ ⟨fun i ↦ ⟨Nat.cast_le.mpr (h i).1.1, by exact_mod_cast (h i).1.2⟩, fun i ↦ (h i).2⟩⟩,
    Set.ncard_coe_finset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ (hS i).card_Ico_filter_eq (z i)

/-- Real-valued form: periodic count on `orthantBox m z` equals its volume times product density. -/
theorem coordProdCount_orthantBox_eq_volume_real_mul {m z : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    (coordProdCount S (orthantBox m z) : ℝ) =
      volume.real (orthantBox m z) * ∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)) := by
  rw [coordProdCount_orthantBox hS, volume_real_orthantBox, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hS i).pos.ne')).symm

end BoxesAndProductCount

/-! ### 4. Inner and Outer Period-Box Tilings of Orthant Simplices -/

section BoxTiling

variable {d : ℕ}

private theorem mem_boxGrid_aux {f : (Fin d → ℕ) → ℝ} {x : ℝ} {q : Fin d → ℕ}
    (hnn : ∀ q', 0 ≤ f q') (hle : ∀ q' i, (q' i : ℝ) ≤ f q') :
    q ∈ (if 0 ≤ x then
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic ⌊x⌋₊).filter fun q' ↦ f q' ≤ x
    else ∅) ↔ f q ≤ x := by
  split_ifs with hx
  · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ (Nat.le_floor_iff hx).mpr ((hle q i).trans h), h⟩⟩
  · simp only [Finset.notMem_empty, false_iff, not_le]
    exact (lt_of_not_ge hx).trans_le (hnn q)

/-- Grid indices `q : Fin d → ℕ` whose period boxes lie completely inside `orthantSimplex d x`. -/
noncomputable def innerBoxGrid (m : Fin d → ℕ) (x : ℝ) : Finset (Fin d → ℕ) :=
  if 0 ≤ x then (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic ⌊x⌋₊).filter fun q ↦
    ∑ i, ((q i : ℝ) * (m i : ℝ) + (m i : ℝ)) ≤ x else ∅

theorem mem_innerBoxGrid_iff {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) {x : ℝ} {q : Fin d → ℕ} :
    q ∈ innerBoxGrid m x ↔ ∑ i, ((q i : ℝ) * (m i : ℝ) + (m i : ℝ)) ≤ x :=
  mem_boxGrid_aux (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun q' i ↦ by
    have hmi : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
    exact (by nlinarith [Nat.cast_nonneg (α := ℝ) (q' i)] :
      (q' i : ℝ) ≤ (q' i : ℝ) * (m i : ℝ) + (m i : ℝ)).trans
      (Finset.single_le_sum (f := fun j ↦ (q' j : ℝ) * (m j : ℝ) + (m j : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))

/-- Grid indices `q : Fin d → ℕ` whose period boxes intersect `orthantSimplex d x`. -/
noncomputable def outerBoxGrid (m : Fin d → ℕ) (x : ℝ) : Finset (Fin d → ℕ) :=
  if 0 ≤ x then (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic ⌊x⌋₊).filter fun q ↦
    ∑ i, ((q i : ℝ) * (m i : ℝ)) ≤ x else ∅

theorem mem_outerBoxGrid_iff {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) {x : ℝ} {q : Fin d → ℕ} :
    q ∈ outerBoxGrid m x ↔ ∑ i, ((q i : ℝ) * (m i : ℝ)) ≤ x :=
  mem_boxGrid_aux (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun q' i ↦ by
    have hmi : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm i
    exact (by nlinarith [Nat.cast_nonneg (α := ℝ) (q' i)] :
      (q' i : ℝ) ≤ (q' i : ℝ) * (m i : ℝ)).trans
      (Finset.single_le_sum (f := fun j ↦ (q' j : ℝ) * (m j : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ i))

/-- The inner tiling union of period boxes indexed by `innerBoxGrid m x`. -/
noncomputable def innerBoxUnion (m : Fin d → ℕ) (x : ℝ) : Set (Fin d → ℝ) :=
  ⋃ q ∈ innerBoxGrid m x, orthantBox m (fun i ↦ q i * m i)

theorem innerBoxUnion_def (m : Fin d → ℕ) (x : ℝ) :
    innerBoxUnion m x = ⋃ q ∈ innerBoxGrid m x, orthantBox m (fun i ↦ q i * m i) := rfl

/-- The outer tiling union of period boxes indexed by `outerBoxGrid m x`. -/
noncomputable def outerBoxUnion (m : Fin d → ℕ) (x : ℝ) : Set (Fin d → ℝ) :=
  ⋃ q ∈ outerBoxGrid m x, orthantBox m (fun i ↦ q i * m i)

theorem outerBoxUnion_def (m : Fin d → ℕ) (x : ℝ) :
    outerBoxUnion m x = ⋃ q ∈ outerBoxGrid m x, orthantBox m (fun i ↦ q i * m i) := rfl

/-- Period boxes centered at distinct grid multiples `fun i ↦ q i * m i` are pairwise disjoint. -/
theorem orthantBox_pairwiseDisjoint_mul (m : Fin d → ℕ) :
    (Set.univ : Set (Fin d → ℕ)).PairwiseDisjoint (fun q ↦ orthantBox m (fun i ↦ q i * m i)) := by
  intro q₁ _ q₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro y hy₁ hy₂; apply hne; ext i
  have h1 := hy₁ i; have h2 := hy₂ i; dsimp only at h1 h2; push_cast at h1 h2
  have hlt1 : q₁ i * m i < (q₂ i + 1) * m i :=
    Nat.cast_lt (α := ℝ).mp <| by push_cast; nlinarith [h1.1, h2.2]
  have hlt2 : q₂ i * m i < (q₁ i + 1) * m i :=
    Nat.cast_lt (α := ℝ).mp <| by push_cast; nlinarith [h2.1, h1.2]
  exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt1))
    (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt2))

private theorem exists_grid_box_mem {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) {y : Fin d → ℝ}
    (hy : ∀ i, 0 ≤ y i) : ∃ q : Fin d → ℕ, y ∈ orthantBox m (fun i ↦ q i * m i) := by
  refine ⟨fun i ↦ ⌊y i⌋₊ / m i, fun i ↦ ?_⟩
  have hlt : ⌊y i⌋₊ < (⌊y i⌋₊ / m i) * m i + m i := by
    have := Nat.mod_lt (⌊y i⌋₊) (hm i)
    have hdiv := Nat.div_add_mod (⌊y i⌋₊) (m i); rw [mul_comm] at hdiv; omega
  exact ⟨(Nat.cast_le.mpr (Nat.div_mul_le_self _ _)).trans (Nat.floor_le (hy i)),
    (Nat.lt_floor_add_one (y i)).trans_le (by exact_mod_cast Nat.succ_le_of_lt hlt)⟩

/-- The shrunken simplex `orthantSimplex d (x - ∑ i, m i)` lies inside `innerBoxUnion m x`. -/
theorem orthantSimplex_sub_sum_subset_innerBoxUnion {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) (x : ℝ) :
    orthantSimplex d (x - ∑ i, (m i : ℝ)) ⊆ innerBoxUnion m x := by
  intro y hy; obtain ⟨q, hq⟩ := exists_grid_box_mem hm hy.1
  refine Set.mem_iUnion₂.mpr ⟨q, (mem_innerBoxGrid_iff hm).mpr ?_, hq⟩
  rw [Finset.sum_add_distrib]
  have hsum : ∑ i, (q i : ℝ) * (m i : ℝ) ≤ ∑ i, y i :=
    Finset.sum_le_sum fun i _ ↦ by simpa [Nat.cast_mul] using (hq i).1
  linarith [hy.2]

/-- Every box in the inner tiling `innerBoxUnion m x` lies inside `orthantSimplex d x`. -/
theorem innerBoxUnion_subset_orthantSimplex {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) (x : ℝ) :
    innerBoxUnion m x ⊆ orthantSimplex d x := by
  rintro y hy; obtain ⟨q, hq_grid, hq_box⟩ := Set.mem_iUnion₂.mp hy
  exact ⟨fun i ↦ (Nat.cast_nonneg _).trans (hq_box i).1,
    (Finset.sum_le_sum fun i _ ↦ by simpa [Nat.cast_mul] using (hq_box i).2.le).trans
      ((mem_innerBoxGrid_iff hm).mp hq_grid)⟩

/-- The orthant simplex `orthantSimplex d x` is covered by the outer tiling `outerBoxUnion m x`. -/
theorem orthantSimplex_subset_outerBoxUnion {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) (x : ℝ) :
    orthantSimplex d x ⊆ outerBoxUnion m x := by
  intro y hy; obtain ⟨q, hq⟩ := exists_grid_box_mem hm hy.1
  refine Set.mem_iUnion₂.mpr ⟨q, (mem_outerBoxGrid_iff hm).mpr ?_, hq⟩
  exact (Finset.sum_le_sum fun i _ ↦ by simpa [Nat.cast_mul] using (hq i).1).trans hy.2

/-- The outer tiling `outerBoxUnion m x` lies inside `orthantSimplex d (x + ∑ i, m i)`. -/
theorem outerBoxUnion_subset_orthantSimplex_add_sum {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) (x : ℝ) :
    outerBoxUnion m x ⊆ orthantSimplex d (x + ∑ i, (m i : ℝ)) := by
  rintro y hy; obtain ⟨q, hq_grid, hq_box⟩ := Set.mem_iUnion₂.mp hy
  refine ⟨fun i ↦ (Nat.cast_nonneg _).trans (hq_box i).1, ?_⟩
  have hsum : ∑ i, y i ≤ ∑ i, ((q i : ℝ) * (m i : ℝ) + (m i : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ by simpa [Nat.cast_mul] using (hq_box i).2.le
  rw [Finset.sum_add_distrib] at hsum; linarith [(mem_outerBoxGrid_iff hm).mp hq_grid]

/-- The shell `outerBoxUnion m x \ innerBoxUnion m x` lies inside
`orthantSimplex d (x + ∑ i, m i) \ orthantSimplex d (x - ∑ i, m i)`. -/
theorem outerBoxUnion_sdiff_innerBoxUnion_subset {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) (x : ℝ) :
    outerBoxUnion m x \ innerBoxUnion m x ⊆
      orthantSimplex d (x + ∑ i, (m i : ℝ)) \ orthantSimplex d (x - ∑ i, (m i : ℝ)) :=
  fun _ hy ↦ ⟨outerBoxUnion_subset_orthantSimplex_add_sum hm x hy.1,
    fun hsub ↦ hy.2 (orthantSimplex_sub_sum_subset_innerBoxUnion hm x hsub)⟩

private theorem coordProdCount_gridBoxUnion {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) (G : Finset (Fin d → ℕ)) :
    (coordProdCount S (⋃ q ∈ G, orthantBox m (fun i ↦ q i * m i)) : ℝ) =
      volume.real (⋃ q ∈ G, orthantBox m (fun i ↦ q i * m i)) *
        ∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)) := by
  have hvol : volume.real (⋃ q ∈ G, orthantBox m (fun i ↦ q i * m i)) =
      ∑ q ∈ G, volume.real (orthantBox m (fun i ↦ q i * m i)) := by
    rw [Measure.real, measure_biUnion_finset
      ((orthantBox_pairwiseDisjoint_mul m).subset (Set.subset_univ _))
      (fun _ _ ↦ measurableSet_orthantBox m _), ENNReal.toReal_sum]
    · rfl
    · intro q _; rw [volume_orthantBox]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [coordProdCount_biUnion_finset S G (fun q ↦ orthantBox m (fun i ↦ q i * m i))
      ((orthantBox_pairwiseDisjoint_mul m).subset (Set.subset_univ _))
      (fun q _ ↦ (finite_natCast_preimage_of_isBounded (isBounded_orthantBox m _)).subset
        fun _ hk ↦ hk.1),
    Nat.cast_sum, hvol, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ coordProdCount_orthantBox_eq_volume_real_mul hS

private theorem tendsto_volume_real_div_of_sandwich {E : ℝ → Set (Fin d → ℝ)} (c₁ c₂ : ℝ)
    (hlow : ∀ x, orthantSimplex d (x + c₁) ⊆ E x) (hhigh : ∀ x, E x ⊆ orthantSimplex d (x + c₂)) :
    Tendsto (fun x : ℝ ↦ volume.real (E x) / (x ^ d / (Nat.factorial d : ℝ))) atTop (𝓝 1) := by
  have hfac : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hratio : ∀ c {x : ℝ}, x ≠ 0 →
      (x + c) ^ d / (Nat.factorial d : ℝ) / (x ^ d / (Nat.factorial d : ℝ)) = ((x + c) / x) ^ d :=
    fun c _ hx ↦ by rw [div_pow]; field_simp [hx, hfac]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun x : ℝ ↦ ((x + c₁) / x) ^ d)
    (h := fun x : ℝ ↦ ((x + c₂) / x) ^ d) (tendsto_add_div_pow c₁ d) (tendsto_add_div_pow c₂ d)
    ((eventually_gt_atTop (max (-c₁) 0)).mono fun x hx ↦ ?_)
    ((eventually_gt_atTop (max (-c₂) 0)).mono fun x hx ↦ ?_)
  · have hx0 : 0 < x := (le_max_right (-c₁) 0).trans_lt hx
    have hle := measureReal_mono (hlow x) (ne_top_of_le_ne_top
      ((isCompact_orthantSimplex d (x + c₂)).isBounded.measure_lt_top (μ := volume)).ne
      (measure_mono (hhigh x)))
    rw [volume_real_orthantSimplex d (by linarith [(le_max_left (-c₁) 0).trans hx.le])] at hle
    exact (hratio c₁ hx0.ne').symm.le.trans (div_le_div_of_nonneg_right hle
      (div_nonneg (pow_nonneg hx0.le d) (Nat.cast_nonneg _)))
  · have hx0 : 0 < x := (le_max_right (-c₂) 0).trans_lt hx
    have hle := measureReal_mono (hhigh x)
      ((isCompact_orthantSimplex d (x + c₂)).isBounded.measure_lt_top (μ := volume)).ne
    rw [volume_real_orthantSimplex d (by linarith [(le_max_left (-c₂) 0).trans hx.le])] at hle
    exact (div_le_div_of_nonneg_right hle
      (div_nonneg (pow_nonneg hx0.le d) (Nat.cast_nonneg _))).trans_eq (hratio c₂ hx0.ne')

/-- `volume.real (innerBoxUnion m x) / (x ^ d / d!) → 1` as `x → ∞`. -/
theorem tendsto_volume_real_innerBoxUnion_div_volume {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) :
    Tendsto (fun x : ℝ ↦ volume.real (innerBoxUnion m x) / (x ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 1) :=
  tendsto_volume_real_div_of_sandwich (-(∑ i, (m i : ℝ))) 0
    (fun x ↦ by simpa [sub_eq_add_neg] using orthantSimplex_sub_sum_subset_innerBoxUnion hm x)
    (fun x ↦ by simpa using innerBoxUnion_subset_orthantSimplex hm x)

/-- `volume.real (outerBoxUnion m x) / (x ^ d / d!) → 1` as `x → ∞`. -/
theorem tendsto_volume_real_outerBoxUnion_div_volume {m : Fin d → ℕ} (hm : ∀ i, 0 < m i) :
    Tendsto (fun x : ℝ ↦ volume.real (outerBoxUnion m x) / (x ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 1) :=
  tendsto_volume_real_div_of_sandwich 0 (∑ i, (m i : ℝ))
    (fun x ↦ by simpa using orthantSimplex_subset_outerBoxUnion hm x)
    (fun x ↦ outerBoxUnion_subset_orthantSimplex_add_sum hm x)

/-- Exact periodic lattice-point count on `innerBoxUnion m x` in terms of its volume. -/
theorem coordProdCount_innerBoxUnion {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) (x : ℝ) :
    (coordProdCount S (innerBoxUnion m x) : ℝ) =
      volume.real (innerBoxUnion m x) * ∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)) :=
  coordProdCount_gridBoxUnion hS (innerBoxGrid m x)

/-- Exact periodic lattice-point count on `outerBoxUnion m x` in terms of its volume. -/
theorem coordProdCount_outerBoxUnion {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) (x : ℝ) :
    (coordProdCount S (outerBoxUnion m x) : ℝ) =
      volume.real (outerBoxUnion m x) * ∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)) :=
  coordProdCount_gridBoxUnion hS (outerBoxGrid m x)

end BoxTiling

/-! ### 5. Main Product Lattice Density Theorems and 1D Corollaries -/

section ProductDensity

variable {d : ℕ}

/-- `coordProdCount S (orthantSimplex d x)` equals the cardinality of the filtered lattice finset
`(orthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i`. -/
theorem coordProdCount_orthantSimplex_eq_card_filter (S : Fin d → Set ℕ)
    [∀ i, DecidablePred (· ∈ S i)] (x : ℝ) :
    coordProdCount S (orthantSimplex d x) =
      #((orthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) := by
  rw [coordProdCount_def, show {k : Fin d → ℕ | (fun i ↦ (k i : ℝ)) ∈ orthantSimplex d x ∧
      ∀ i, k i ∈ S i} = (((orthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) :
      Set (Fin d → ℕ)) by ext k; simp, Set.ncard_coe_finset]

/-- When `0 ∉ S i` for every `i`, `coordProdCount S (orthantSimplex d x)` equals the cardinality
of `(posOrthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i`. -/
theorem coordProdCount_orthantSimplex_eq_card_pos_filter {S : Fin d → Set ℕ}
    [∀ i, DecidablePred (· ∈ S i)] (h0 : ∀ i, 0 ∉ S i) (x : ℝ) :
    coordProdCount S (orthantSimplex d x) =
      #((posOrthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) := by
  rw [coordProdCount_orthantSimplex_eq_card_filter]; congr 1; ext k
  simp only [Finset.mem_filter, mem_orthantSimplexLattice_iff, mem_posOrthantSimplexLattice_iff]
  exact ⟨fun ⟨hsum, hkS⟩ ↦ ⟨⟨hsum, fun i ↦ Nat.pos_of_ne_zero fun hki ↦ h0 i (hki ▸ hkS i)⟩, hkS⟩,
    fun ⟨⟨hsum, _⟩, hkS⟩ ↦ ⟨hsum, hkS⟩⟩

/-- Main volume-normalized periodic product density theorem in `orthantSimplex d x`. -/
theorem tendsto_coordProdCount_orthantSimplex_div_volume {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    Tendsto
      (fun x : ℝ ↦ (coordProdCount S (orthantSimplex d x) : ℝ) / (x ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 (∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)))) := by
  have hm : ∀ i, 0 < m i := fun i ↦ (hS i).pos
  let ρ : ℝ := ∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [one_mul] using (tendsto_volume_real_innerBoxUnion_div_volume hm).mul_const ρ)
    (by simpa only [one_mul] using (tendsto_volume_real_outerBoxUnion_div_volume hm).mul_const ρ)
    ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmono : (coordProdCount S (innerBoxUnion m x) : ℝ) ≤
        (coordProdCount S (orthantSimplex d x) : ℝ) := Nat.cast_le.mpr <| coordProdCount_mono S
      (innerBoxUnion_subset_orthantSimplex hm x) ((finite_natCast_preimage_of_isBounded
        (isCompact_orthantSimplex d x).isBounded).subset fun _ hk ↦ hk.1)
    rw [coordProdCount_innerBoxUnion hS x] at hmono; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmono (div_nonneg (pow_nonneg hx.le d) (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hmono : (coordProdCount S (orthantSimplex d x) : ℝ) ≤
        (coordProdCount S (outerBoxUnion m x) : ℝ) := Nat.cast_le.mpr <| coordProdCount_mono S
      (orthantSimplex_subset_outerBoxUnion hm x) ((finite_natCast_preimage_of_isBounded
        ((isCompact_orthantSimplex d (x + ∑ i, (m i : ℝ))).isBounded.subset
          (outerBoxUnion_subset_orthantSimplex_add_sum hm x))).subset fun _ hk ↦ hk.1)
    rw [coordProdCount_outerBoxUnion hS x] at hmono; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hmono (div_nonneg (pow_nonneg hx.le d) (Nat.cast_nonneg _))

/-- Main lattice-normalized periodic product density theorem in `orthantSimplex d x`. -/
theorem tendsto_coordProdCount_orthantSimplex_div_card {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    Tendsto
      (fun x : ℝ ↦ (coordProdCount S (orthantSimplex d x) : ℝ) / (#(orthantSimplexLattice d x) : ℝ))
      atTop (𝓝 (∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)))) :=
  tendsto_div_of_div_volume (tendsto_coordProdCount_orthantSimplex_div_volume hS)
    (tendsto_card_orthantSimplexLattice_div_volume d)

/-- Periodic product density normalized by `#(posOrthantSimplexLattice d x)`. -/
theorem tendsto_coordProdCount_orthantSimplex_div_card_pos {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    Tendsto
      (fun x : ℝ ↦
        (coordProdCount S (orthantSimplex d x) : ℝ) / (#(posOrthantSimplexLattice d x) : ℝ))
      atTop (𝓝 (∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)))) :=
  tendsto_div_of_div_volume (tendsto_coordProdCount_orthantSimplex_div_volume hS)
    (tendsto_card_posOrthantSimplexLattice_div_volume d)

/-- Volume-normalized periodic product density restricted to strictly positive integer tuples
`posOrthantSimplexLattice d x` (unconditional, without assuming `0 ∉ S i`). -/
theorem tendsto_card_posOrthantSimplexLattice_filter_div_volume {m : Fin d → ℕ} {S : Fin d → Set ℕ}
    [∀ i, DecidablePred (· ∈ S i)] (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    Tendsto
      (fun x : ℝ ↦
        (#((posOrthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) : ℝ) /
          (x ^ d / (Nat.factorial d : ℝ)))
      atTop (𝓝 (∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)))) := by
  have hhigh := tendsto_coordProdCount_orthantSimplex_div_volume hS
  have hlow := hhigh.sub ((tendsto_card_orthantSimplexLattice_div_volume d).sub
    (tendsto_card_posOrthantSimplexLattice_div_volume d))
  simp only [sub_self, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [coordProdCount_orthantSimplex_eq_card_filter, ← sub_div, ← sub_div]
    have hsub := Finset.filter_subset_filter (fun k ↦ ∀ i, k i ∈ S i)
      (posOrthantSimplexLattice_subset d x)
    have hcard_le : #((orthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) -
        #((posOrthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) ≤
        #(orthantSimplexLattice d x) - #(posOrthantSimplexLattice d x) := by
      rw [← Finset.card_sdiff_of_subset hsub,
        ← Finset.card_sdiff_of_subset (posOrthantSimplexLattice_subset d x)]
      exact Finset.card_le_card fun k hk ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hk ⊢
        exact ⟨hk.1.1, fun hpos ↦ hk.2 ⟨hpos, hk.1.2⟩⟩
    have hreal : ((#((orthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) -
        #((posOrthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) : ℕ) : ℝ) ≤
        ((#(orthantSimplexLattice d x) - #(posOrthantSimplexLattice d x) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    rw [Nat.cast_sub (Finset.card_le_card hsub),
      Nat.cast_sub (Finset.card_le_card (posOrthantSimplexLattice_subset d x))] at hreal
    exact div_le_div_of_nonneg_right (by linarith)
      (div_nonneg (pow_nonneg hx.le d) (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [coordProdCount_orthantSimplex_eq_card_filter]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (posOrthantSimplexLattice_subset d x))))
      (div_nonneg (pow_nonneg hx.le d) (Nat.cast_nonneg _))

/-- Lattice-normalized periodic product density on strictly positive integer tuples
`posOrthantSimplexLattice d x`. -/
theorem tendsto_card_posOrthantSimplexLattice_filter_div_card_pos {m : Fin d → ℕ}
    {S : Fin d → Set ℕ} [∀ i, DecidablePred (· ∈ S i)] (hS : ∀ i, IsNatPeriodic (m i) (S i)) :
    Tendsto
      (fun x : ℝ ↦
        (#((posOrthantSimplexLattice d x).filter fun k ↦ ∀ i, k i ∈ S i) : ℝ) /
          (#(posOrthantSimplexLattice d x) : ℝ))
      atTop (𝓝 (∏ i, ((natPeriodCount (m i) (S i) : ℝ) / (m i : ℝ)))) :=
  tendsto_div_of_div_volume (tendsto_card_posOrthantSimplexLattice_filter_div_volume hS)
    (tendsto_card_posOrthantSimplexLattice_div_volume d)

private theorem card_one_filter {A : Finset (Fin 1 → ℕ)} (B : Finset ℕ)
    (h : ∀ k : Fin 1 → ℕ, k ∈ A ↔ k 0 ∈ B) : #A = #B :=
  Finset.card_bij (fun k _ ↦ k 0) (fun k hk ↦ (h k).mp hk)
    (fun _ _ _ _ heq ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact heq)
    (fun n hn ↦ ⟨fun _ ↦ n, (h _).mpr hn, rfl⟩)

/-- 1D asymptotic density of an `m`-periodic `S ⊆ ℕ` on `Finset.Iic ⌊x⌋₊` normalized by `x`. -/
theorem tendsto_card_Iic_floor_filter_div {m : ℕ} {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS : IsNatPeriodic m S) :
    Tendsto (fun x : ℝ ↦ (#((Finset.Iic ⌊x⌋₊).filter (· ∈ S)) : ℝ) / x)
      atTop (𝓝 ((natPeriodCount m S : ℝ) / (m : ℝ))) := by
  have h1 := tendsto_coordProdCount_orthantSimplex_div_volume
    (m := fun _ : Fin 1 ↦ m) (S := fun _ : Fin 1 ↦ S) (fun _ ↦ hS)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Fin.prod_univ_one] at h1
  refine h1.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_
  dsimp only
  rw [coordProdCount_orthantSimplex_eq_card_filter,
    card_one_filter ((Finset.Iic ⌊x⌋₊).filter (· ∈ S)) fun k ↦ by
      simp [Fin.forall_fin_one, Nat.le_floor_iff hx]]

/-- 1D asymptotic density of an `m`-periodic `S ⊆ ℕ` on `Finset.Iic ⌊x⌋₊` normalized by its card. -/
theorem tendsto_card_Iic_floor_filter_div_card {m : ℕ} {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS : IsNatPeriodic m S) :
    Tendsto (fun x : ℝ ↦ (#((Finset.Iic ⌊x⌋₊).filter (· ∈ S)) : ℝ) / (#(Finset.Iic ⌊x⌋₊) : ℝ))
      atTop (𝓝 ((natPeriodCount m S : ℝ) / (m : ℝ))) := by
  have h1 := tendsto_coordProdCount_orthantSimplex_div_card
    (m := fun _ : Fin 1 ↦ m) (S := fun _ : Fin 1 ↦ S) (fun _ ↦ hS)
  simp only [Fin.prod_univ_one] at h1
  refine h1.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_
  dsimp only
  rw [coordProdCount_orthantSimplex_eq_card_filter,
    card_one_filter ((Finset.Iic ⌊x⌋₊).filter (· ∈ S)) fun k ↦ by
      simp [Fin.forall_fin_one, Nat.le_floor_iff hx],
    card_orthantSimplexLattice_eq_choose 1 hx, Nat.choose_one_right, Nat.card_Iic]

/-- 1D asymptotic density of an `m`-periodic `S ⊆ ℕ` on `Finset.Icc 1 ⌊x⌋₊` normalized by `x`. -/
theorem tendsto_card_Icc_one_floor_filter_div {m : ℕ} {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS : IsNatPeriodic m S) :
    Tendsto (fun x : ℝ ↦ (#((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)) : ℝ) / x)
      atTop (𝓝 ((natPeriodCount m S : ℝ) / (m : ℝ))) := by
  have h1 := tendsto_card_posOrthantSimplexLattice_filter_div_volume
    (m := fun _ : Fin 1 ↦ m) (S := fun _ : Fin 1 ↦ S) (fun _ ↦ hS)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Fin.prod_univ_one] at h1
  refine h1.congr' <| (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ ?_
  dsimp only
  rw [card_one_filter ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)) fun k ↦ by
    simp only [Finset.mem_filter, mem_posOrthantSimplexLattice_iff, Fin.sum_univ_one,
      Fin.forall_fin_one, Finset.mem_Icc, Nat.le_floor_iff hx]; tauto]

/-- 1D asymptotic density of an `m`-periodic `S ⊆ ℕ` on `Finset.Icc 1 ⌊x⌋₊` normalized by card. -/
theorem tendsto_card_Icc_one_floor_filter_div_card {m : ℕ} {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS : IsNatPeriodic m S) :
    Tendsto
      (fun x : ℝ ↦ (#((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)) : ℝ) / (#(Finset.Icc 1 ⌊x⌋₊) : ℝ))
      atTop (𝓝 ((natPeriodCount m S : ℝ) / (m : ℝ))) := by
  have hdiv := (tendsto_card_Icc_one_floor_filter_div hS).div tendsto_natFloor_div_self one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_
  change (#((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)) : ℝ) / x / ((⌊x⌋₊ : ℝ) / x) =
    (#((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)) : ℝ) / (#(Finset.Icc 1 ⌊x⌋₊) : ℝ)
  rw [div_div_div_cancel_right₀ hx.ne', Nat.card_Icc, Nat.add_sub_cancel]

end ProductDensity

end MeasureTheory
