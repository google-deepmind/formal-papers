module

public import PaperLib.NumberTheory.Discrepancy.HardyKrauseVariation
public import PaperLib.NumberTheory.BracketingCover.Discrepancy

/-!
# The Koksma--Hlawka Inequality and Exact Sharpness

Lebesgue integrability of functions of finite Hardy--Krause variation on $[0, 1]^d$, the
multidimensional Koksma--Hlawka quadrature error bound against
`NumberTheory.BracketingCover.starDiscrepancy`, its classical one-dimensional Koksma
specialization against Mathlib's `eVariationOn`, exact Hardy--Krause variation of anchored-box
indicators, and exact sharpness of the constant $d_\infty^*(x)$, proved under standard Lean
axioms.

## Main declarations

* `NumberTheory.Discrepancy.integrableOn_closedUnitCube_of_hardyKrauseVariation_ne_top`:
  every function $f \colon [0, 1]^d \to \mathbb{R}$ of finite Hardy--Krause variation is
  Lebesgue integrable on $[0, 1]^d$.
* `NumberTheory.Discrepancy.koksma_hlawka`, `NumberTheory.Discrepancy.koksma_one_dim`:
  the multidimensional Koksma--Hlawka inequality and its one-dimensional Koksma specialization.
* `NumberTheory.Discrepancy.hardyKrauseVariation_indicator_anchoredBox`,
  `NumberTheory.Discrepancy.hardyKrauseVariation_indicator_anchoredBox_le_one`,
  `NumberTheory.Discrepancy.hardyKrauseVariation_indicator_anchoredBox_eq_one`,
  `NumberTheory.Discrepancy.koksma_hlawka_sharp`,
  `NumberTheory.Discrepancy.starDiscrepancy_le_of_koksma_hlawka`:
  exact Hardy--Krause variation of anchored-box indicators and sharpness of the Koksma--Hlawka
  inequality.

## References

* Jasmin Fiedler, Michael Gnewuch, Christian Weiß, *New Bounds for the Extreme and the Star
  Discrepancy of Double-Infinite Matrices*, arXiv:2305.04686 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Step Functions and the Exact Abel--Hlawka Identity -/

section StepFunctions

private lemma unitCube_ae_eq_closedUnitCube (d : ℕ) :
    unitCube d =ᵐ[volume] BracketingCover.closedUnitCube d := by
  have hsub : unitCube d ⊆ BracketingCover.closedUnitCube d := fun z hz ↦
    BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
      ⟨(mem_unitCube.mp hz i).1, (mem_unitCube.mp hz i).2.le⟩
  refine ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub], ?_⟩
  rw [measure_sdiff hsub (measurableSet_unitCube d).nullMeasurableSet
    (by rw [volume_unitCube]; exact ENNReal.one_ne_top),
    BracketingCover.volume_closedUnitCube, volume_unitCube, tsub_self]

private def cellBox {d : ℕ} (G : Fin d → UnitGrid) (c : ∀ i : Fin d, Fin (G i).len) :
    Set (Fin d → ℝ) := axisBox (gridLo G c) (gridHi G c)

private lemma closedBox_gridCell_subset_closedUnitCube {d : ℕ} (G : Fin d → UnitGrid)
    (c : ∀ i : Fin d, Fin (G i).len) {w : Fin d → ℝ}
    (hw : w ∈ BracketingCover.closedBox (gridLo G c) (gridHi G c)) :
    w ∈ BracketingCover.closedUnitCube d :=
  BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ by
    have h1 := hw.1 i; have h2 := hw.2 i
    rw [gridLo_apply] at h1; rw [gridHi_apply] at h2
    exact ⟨((G i).pts_mem_Icc _).1.trans h1, h2.trans ((G i).pts_mem_Icc _).2⟩

private lemma gridLo_mem_closedUnitCube {d : ℕ} (G : Fin d → UnitGrid)
    (c : ∀ i : Fin d, Fin (G i).len) :
    gridLo G c ∈ BracketingCover.closedUnitCube d :=
  BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ by
    rw [gridLo_apply]; exact (G i).pts_mem_Icc _

private lemma cellBox_subset_unitCube {d : ℕ} (G : Fin d → UnitGrid)
    (c : ∀ i : Fin d, Fin (G i).len) : cellBox G c ⊆ unitCube d := fun _ hz ↦
  mem_unitCube.mpr fun i ↦ by
    have hi := mem_axisBox.mp hz i
    rw [gridLo_apply, gridHi_apply] at hi
    exact ⟨((G i).pts_mem_Icc _).1.trans hi.1, hi.2.trans_le ((G i).pts_mem_Icc _).2⟩

private lemma cellBox_subset_closedUnitCube {d : ℕ} (G : Fin d → UnitGrid)
    (c : ∀ i : Fin d, Fin (G i).len) : cellBox G c ⊆ BracketingCover.closedUnitCube d :=
  fun _ hz ↦ BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
    ⟨(mem_unitCube.mp (cellBox_subset_unitCube G c hz) i).1,
     (mem_unitCube.mp (cellBox_subset_unitCube G c hz) i).2.le⟩

private lemma volume_real_cellBox {d : ℕ} (G : Fin d → UnitGrid)
    (c : ∀ i : Fin d, Fin (G i).len) :
    volume.real (cellBox G c) =
      ∏ i : Fin d, ((G i).pts (c i).succ - (G i).pts (c i).castSucc) := by
  rw [cellBox, volume_real_axisBox fun i ↦ by
    rw [gridLo_apply, gridHi_apply]; exact ((G i).castSucc_lt_succ (c i)).le]
  simp only [gridLo_apply, gridHi_apply]

private lemma sum_volume_real_cellBox {d : ℕ} (G : Fin d → UnitGrid) :
    ∑ c : ∀ i : Fin d, Fin (G i).len, volume.real (cellBox G c) = 1 := by
  simp_rw [volume_real_cellBox]
  rw [← Fintype.prod_sum (fun i (k : Fin (G i).len) ↦ (G i).pts k.succ - (G i).pts k.castSucc)]
  exact Finset.prod_eq_one fun i _ ↦ (G i).sum_sub_eq_one

private lemma existsUnique_mem_cellBox {d : ℕ} (G : Fin d → UnitGrid) {z : Fin d → ℝ}
    (hz : z ∈ unitCube d) : ∃! c : ∀ i : Fin d, Fin (G i).len, z ∈ cellBox G c := by
  have hex : ∀ i : Fin d, ∃ k : Fin (G i).len,
      z i ∈ Set.Ico ((G i).pts k.castSucc) ((G i).pts k.succ) := fun i ↦ by
    have hzi := mem_unitCube.mp hz i
    let S : Finset (Fin ((G i).len + 1)) := Finset.univ.filter fun j ↦ (G i).pts j ≤ z i
    have h0S : (0 : Fin ((G i).len + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(G i).zero_eq]; exact hzi.1⟩
    let j₀ := S.max' ⟨0, h0S⟩
    have hj₀le : (G i).pts j₀ ≤ z i := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
    have hj₀lt : j₀.val < (G i).len := by
      by_contra hge
      have heq : j₀ = Fin.last (G i).len :=
        Fin.ext (by simp only [Fin.val_last]; have := j₀.isLt; omega)
      rw [heq, (G i).last_eq] at hj₀le; linarith [hzi.2]
    refine ⟨⟨j₀.val, hj₀lt⟩, hj₀le, ?_⟩
    by_contra hnot; push Not at hnot
    have hmem : (⟨j₀.val, hj₀lt⟩ : Fin (G i).len).succ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle := S.le_max' _ hmem
    change j₀.val + 1 ≤ j₀.val at hle; omega
  choose c hc using hex
  refine ⟨c, mem_axisBox.mpr fun i ↦ by rw [gridLo_apply, gridHi_apply]; exact hc i,
    fun c' hc' ↦ funext fun i ↦ Fin.ext ?_⟩
  have h1 := mem_axisBox.mp hc' i; rw [gridLo_apply, gridHi_apply] at h1; have h2 := hc i
  have hlt1 : (c' i).val < (c i).val + 1 := (G i).strictMono.lt_iff_lt.mp (h1.1.trans_lt h2.2)
  have hlt2 : (c i).val < (c' i).val + 1 := (G i).strictMono.lt_iff_lt.mp (h2.1.trans_lt h1.2)
  omega

private noncomputable def gridStep {d : ℕ} (G : Fin d → UnitGrid)
    (val : (∀ i : Fin d, Fin (G i).len) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ c : ∀ i : Fin d, Fin (G i).len, (cellBox G c).indicator (fun _ ↦ val c) z

private lemma gridStep_of_mem_cellBox {d : ℕ} (G : Fin d → UnitGrid)
    (val : (∀ i : Fin d, Fin (G i).len) → ℝ) {c : ∀ i : Fin d, Fin (G i).len} {z : Fin d → ℝ}
    (hz : z ∈ cellBox G c) : gridStep G val z = val c := by
  rw [gridStep, Finset.sum_eq_single c]
  · exact Set.indicator_of_mem hz _
  · intro c' _ hne
    refine Set.indicator_of_notMem (fun hz' ↦ hne ?_) _
    have ⟨_, _, huniq⟩ := existsUnique_mem_cellBox G (cellBox_subset_unitCube G c hz)
    exact (huniq c' hz').trans (huniq c hz).symm
  · intro h; exact (h (Finset.mem_univ c)).elim

private lemma gridStep_of_notMem_unitCube {d : ℕ} (G : Fin d → UnitGrid)
    (val : (∀ i : Fin d, Fin (G i).len) → ℝ) {z : Fin d → ℝ} (hz : z ∉ unitCube d) :
    gridStep G val z = 0 :=
  Finset.sum_eq_zero fun c _ ↦
    Set.indicator_of_notMem (fun hc ↦ hz (cellBox_subset_unitCube G c hc)) _

private lemma measurable_gridStep {d : ℕ} (G : Fin d → UnitGrid)
    (val : (∀ i : Fin d, Fin (G i).len) → ℝ) : Measurable (gridStep G val) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator (measurableSet_axisBox _ _)

private lemma integrableOn_const_closedUnitCube (d : ℕ) (c : ℝ) :
    IntegrableOn (fun _ : Fin d → ℝ ↦ c) (BracketingCover.closedUnitCube d) volume :=
  integrableOn_const (by rw [BracketingCover.volume_closedUnitCube]; exact ENNReal.one_ne_top)

private lemma integrableOn_gridStep {d : ℕ} (G : Fin d → UnitGrid)
    (val : (∀ i : Fin d, Fin (G i).len) → ℝ) :
    IntegrableOn (gridStep G val) (BracketingCover.closedUnitCube d) volume :=
  integrable_finsetSum _ fun c _ ↦
    (integrableOn_const_closedUnitCube d (val c)).indicator (measurableSet_axisBox _ _)

private lemma setIntegral_gridStep {d : ℕ} (G : Fin d → UnitGrid)
    (val : (∀ i : Fin d, Fin (G i).len) → ℝ) :
    ∫ z in BracketingCover.closedUnitCube d, gridStep G val z =
      ∑ c : ∀ i : Fin d, Fin (G i).len, val c * volume.real (cellBox G c) := by
  dsimp only [gridStep]
  have hmeas : ∀ c, MeasurableSet (cellBox G c) := fun c ↦ measurableSet_axisBox _ _
  have hint : ∀ c ∈ (Finset.univ : Finset (∀ i : Fin d, Fin (G i).len)),
      IntegrableOn ((cellBox G c).indicator (fun _ ↦ val c))
        (BracketingCover.closedUnitCube d) volume := fun c _ ↦
    (integrableOn_const_closedUnitCube d (val c)).indicator (hmeas c)
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [setIntegral_indicator (hmeas c),
    Set.inter_eq_right.mpr (cellBox_subset_closedUnitCube G c),
    setIntegral_const, smul_eq_mul, mul_comm]

private lemma stepLower_eq_abel_hlawka {d : ℕ} (G : Fin d → UnitGrid) (f : (Fin d → ℝ) → ℝ)
    {z : Fin d → ℝ} (hz : z ∈ unitCube d) :
    gridStep G (fun c ↦ f (gridLo G c)) z =
      f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
        (-1 : ℝ) ^ u.card *
          ∑ c : (i : u) → Fin (G i.val).len,
            alternatingDiff (faceRestrict f u)
              (gridLo (fun i : u ↦ G i.val) c) (gridHi (fun i : u ↦ G i.val) c) *
              (BracketingCover.anchoredBox
                (fun i : Fin d ↦ if h : i ∈ u then (G i).pts (c ⟨i, h⟩).succ else 1)).indicator
                (1 : (Fin d → ℝ) → ℝ) z := by
  obtain ⟨c₀, hc₀, _⟩ := existsUnique_mem_cellBox G hz
  rw [gridStep_of_mem_cellBox G (fun c ↦ f (gridLo G c)) hc₀,
    eq_one_add_sum_alternatingDiff_faceRestrict f (gridLo G c₀)]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ congrArg _ ?_
  let p : ∀ i : u, Fin (((G i.val).len - (c₀ i.val).val) + 1) → ℝ := fun i r ↦
    (G i.val).pts ⟨(c₀ i.val).val + r.val, by have := (c₀ i.val).isLt; have := r.isLt; omega⟩
  have h0 : ∀ i : u, p i 0 = gridLo G c₀ i.val := fun i ↦ by rw [gridLo_apply]; rfl
  have h1 : ∀ i : u, p i (Fin.last ((G i.val).len - (c₀ i.val).val)) = 1 := fun i ↦ by
    rw [← (G i.val).last_eq]; dsimp only [p]; congr 1
    exact Fin.ext (Nat.add_sub_cancel' (c₀ i.val).isLt.le)
  rw [alternatingDiff_eq_sum_subgrid (faceRestrict f u) (fun i : u ↦ gridLo G c₀ i.val)
    (fun _ : u ↦ 1) (fun i : u ↦ (G i.val).len - (c₀ i.val).val) p h0 h1]
  have hmem : ∀ c : (i : u) → Fin (G i.val).len,
      z ∈ BracketingCover.anchoredBox
        (fun i : Fin d ↦ if h : i ∈ u then (G i).pts (c ⟨i, h⟩).succ else 1) ↔
      ∀ i : u, (c₀ i.val).val ≤ (c i).val := fun c ↦ by
    rw [BracketingCover.mem_anchoredBox_iff]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := (h i.val).2; simp only [i.property, ↓reduceDIte] at hi
      have hlo := (mem_axisBox.mp hc₀ i.val).1; rw [gridLo_apply] at hlo
      have hlt : (c₀ i.val).val < (c i).val + 1 :=
          (G i.val).strictMono.lt_iff_lt.mp (hlo.trans_lt hi)
      omega
    · refine ⟨(mem_unitCube.mp hz i).1, ?_⟩
      by_cases hiu : i ∈ u
      · simp only [hiu, ↓reduceDIte]
        have hhi := (mem_axisBox.mp hc₀ i).2; rw [gridHi_apply] at hhi
        exact hhi.trans_le ((G i).strictMono.monotone (Nat.succ_le_succ (h ⟨i, hiu⟩)))
      · simp only [hiu, ↓reduceDIte]; exact (mem_unitCube.mp hz i).2
  have hfilt : ∑ c : (i : u) → Fin (G i.val).len,
      alternatingDiff (faceRestrict f u)
        (gridLo (fun i : u ↦ G i.val) c) (gridHi (fun i : u ↦ G i.val) c) *
        (BracketingCover.anchoredBox
          (fun i : Fin d ↦ if h : i ∈ u then (G i).pts (c ⟨i, h⟩).succ else 1)).indicator
          (1 : (Fin d → ℝ) → ℝ) z =
      ∑ c ∈ Finset.univ.filter (fun c : (i : u) →
          Fin (G i.val).len ↦ ∀ i : u, (c₀ i.val).val ≤ (c i).val),
        alternatingDiff (faceRestrict f u)
          (gridLo (fun i : u ↦ G i.val) c) (gridHi (fun i : u ↦ G i.val) c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : ∀ i : u, (c₀ i.val).val ≤ (c i).val
    · rw [Set.indicator_of_mem ((hmem c).mpr h), Pi.one_apply, mul_one,
        ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
    · rw [Set.indicator_of_notMem (mt (hmem c).mp h), mul_zero,
        ite_eq_right_iff.mpr fun hy ↦ (h hy).elim]
  rw [hfilt]
  refine Finset.sum_bij (fun c _ i ↦ ⟨(c₀ i.val).val + (c i).val, by
      have := (c₀ i.val).isLt; have := (c i).isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by dsimp only; omega⟩
  · intro c₁ _ c₂ _ heq
    ext i; have hv := congrArg Fin.val (congrFun heq i); dsimp only at hv; omega
  · intro c hc
    have hle := (Finset.mem_filter.mp hc).2
    refine ⟨fun i ↦ ⟨(c i).val - (c₀ i.val).val, by have := (c i).isLt; have := hle i; omega⟩,
      Finset.mem_univ _, funext fun i ↦ Fin.ext (Nat.add_sub_cancel' (hle i))⟩
  · intro c _; simp only [gridLo_def, gridHi_def]; rfl

private lemma abs_avg_sub_integral_stepLower_le {d n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : hardyKrauseVariation f ≠ ⊤) {x : Fin n → Fin d → ℝ} (hx : ∀ k, x k ∈ unitCube d)
    {G : Fin d → UnitGrid} (hGx : ∀ k i, ∃ j, (G i).pts j = x k i) :
    |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
        ∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z| ≤
      (hardyKrauseVariation f).toReal * BracketingCover.starDiscrepancy x := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep_x : ∀ k : Fin n, gridStep G (fun c ↦ f (gridLo G c)) (x k) = f (x k) := fun k ↦ by
    choose j hj using hGx k
    have hjlt : ∀ i, (j i).val < (G i).len := fun i ↦ by
      by_contra hge
      have heq : j i = Fin.last (G i).len :=
        Fin.ext (by simp only [Fin.val_last]; have := (j i).isLt; omega)
      have h1 := hj i; rw [heq, (G i).last_eq] at h1
      linarith [(mem_unitCube.mp (hx k) i).2]
    let c : ∀ i : Fin d, Fin (G i).len := fun i ↦ ⟨(j i).val, hjlt i⟩
    have hc : x k ∈ cellBox G c := mem_axisBox.mpr fun i ↦ by
      have hlo : (G i).pts (c i).castSucc = x k i := by rw [← hj i]; rfl
      rw [gridLo_apply, gridHi_apply, hlo]
      exact ⟨le_rfl, hlo ▸ (G i).castSucc_lt_succ (c i)⟩
    rw [gridStep_of_mem_cellBox G _ hc]
    congr 1; ext i; rw [gridLo_apply, ← hj i]; rfl
  let B (u : Finset (Fin d)) (c : (i : u) → Fin (G i.val).len) : Set (Fin d → ℝ) :=
    BracketingCover.anchoredBox
      (fun i : Fin d ↦ if h : i ∈ u then (G i).pts (c ⟨i, h⟩).succ else 1)
  have hB_mem : ∀ u c, B u c ∈ BracketingCover.anchoredBoxes d := fun u c ↦
    BracketingCover.mem_anchoredBoxes_iff.mpr ⟨_, BracketingCover.mem_closedUnitCube_iff.mpr
      fun i ↦ by
        split_ifs with h
        · exact (G i).pts_mem_Icc _
        · exact ⟨zero_le_one, le_rfl⟩, rfl⟩
  let Δ (u : Finset (Fin d)) (c : (i : u) → Fin (G i.val).len) : ℝ :=
    alternatingDiff (faceRestrict f u)
      (gridLo (fun i : u ↦ G i.val) c) (gridHi (fun i : u ↦ G i.val) c)
  have havg : (1 / (n : ℝ)) * ∑ k : Fin n, f (x k) =
      f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
        (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
          Δ u c * ((pointCount x (B u c) : ℝ) / (n : ℝ)) := by
    have hsum : ∑ k : Fin n, f (x k) =
        (n : ℝ) * f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
          (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
            Δ u c * (pointCount x (B u c) : ℝ) := by
      calc ∑ k : Fin n, f (x k)
          = ∑ k : Fin n,
              (f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
              (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
                Δ u c * (B u c).indicator (1 : (Fin d → ℝ) → ℝ) (x k)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [← hstep_x k, stepLower_eq_abel_hlawka G f (hx k)]
        _ = (n : ℝ) * f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
              (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
                Δ u c * (pointCount x (B u c) : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.mul_sum, cast_pointCount_eq_sum_indicator]
    rw [hsum, mul_add, ← mul_assoc, one_div_mul_cancel hnr, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hint : ∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z =
      f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
        (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
          Δ u c * volume.real (B u c) := by
    have hcongr : ∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z =
        ∫ z in BracketingCover.closedUnitCube d,
          (f 1 + ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
            (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
              Δ u c * (B u c).indicator (1 : (Fin d → ℝ) → ℝ) z) := by
      rw [← setIntegral_congr_set (unitCube_ae_eq_closedUnitCube d),
        ← setIntegral_congr_set (unitCube_ae_eq_closedUnitCube d)]
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun z hz ↦
        stepLower_eq_abel_hlawka G f hz
    have hIntB : ∀ u c, IntegrableOn ((B u c).indicator (1 : (Fin d → ℝ) → ℝ))
        (BracketingCover.closedUnitCube d) volume := fun u c ↦
      (integrableOn_const_closedUnitCube d 1).indicator
        (BracketingCover.measurableSet_of_mem_anchoredBoxes (hB_mem u c))
    rw [hcongr, integral_add (integrableOn_const_closedUnitCube d (f 1))
      (integrable_finsetSum _ fun u _ ↦ (integrable_finsetSum _ fun c _ ↦
        (hIntB u c).const_mul (Δ u c)).const_mul _),
      setIntegral_const, BracketingCover.volume_real_closedUnitCube, one_smul,
      integral_finsetSum _ fun u _ ↦ (integrable_finsetSum _ fun c _ ↦
        (hIntB u c).const_mul (Δ u c)).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ fun c _ ↦ (hIntB u c).const_mul (Δ u c)]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_const_mul, ← BracketingCover.unitCubeMeasure_def,
      BracketingCover.integral_indicator_one_unitCubeMeasure
        (BracketingCover.measurableSet_of_mem_anchoredBoxes (hB_mem u c))
        (BracketingCover.subset_closedUnitCube_of_mem_anchoredBoxes (hB_mem u c))]
  have hdiff : (1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
      ∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
        (-1 : ℝ) ^ u.card * ∑ c : (i : u) → Fin (G i.val).len,
          Δ u c * (-BracketingCover.normLocalDiscrepancy x (B u c)) := by
    rw [havg, hint, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [BracketingCover.neg_normLocalDiscrepancy_eq_sub x (B u c) (by omega)]; ring
  rw [hdiff, hardyKrauseVariation_toReal hf, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c : (i : u) → Fin (G i.val).len,
        |Δ u c * -BracketingCover.normLocalDiscrepancy x (B u c)|
      ≤ ∑ c : (i : u) → Fin (G i.val).len, |Δ u c| * BracketingCover.starDiscrepancy x := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left
          ((BracketingCover.abs_normLocalDiscrepancy_le_discrepancy x (hB_mem u c)
            (BracketingCover.bddAbove_image_anchoredBoxes x)).trans_eq
            (BracketingCover.starDiscrepancy_def x).symm) (abs_nonneg _)
    _ = gridVariation (faceRestrict f u) (fun i : u ↦ G i.val) *
          BracketingCover.starDiscrepancy x := by rw [← Finset.sum_mul, gridVariation_def]
    _ ≤ (vitaliVariation (faceRestrict f u)).toReal * BracketingCover.starDiscrepancy x :=
        mul_le_mul_of_nonneg_right
          (gridVariation_le_vitaliVariation_toReal
            (vitaliVariation_faceRestrict_ne_top hf (Finset.mem_filter.mp hu).2) _)
          (BracketingCover.starDiscrepancy_nonneg x)

end StepFunctions

/-! ### 2. Oscillation Bound, Lebesgue Integrability, and Koksma--Hlawka Inequality -/

section KoksmaHlawka

private lemma sum_abs_sub_gridLo_mul_vol_le {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : hardyKrauseVariation f ≠ ⊤) (G : Fin d → UnitGrid)
    (z : (∀ i : Fin d, Fin (G i).len) → (Fin d → ℝ))
    (hz : ∀ c, z c ∈ BracketingCover.closedBox (gridLo G c) (gridHi G c)) :
    ∑ c : ∀ i : Fin d, Fin (G i).len, |f (z c) - f (gridLo G c)| * volume.real (cellBox G c) ≤
      (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal := by
  classical
  have hzIcc : ∀ c i, z c i ∈ Set.Icc (0 : ℝ) 1 := fun c ↦
    BracketingCover.mem_closedUnitCube_iff.mp (closedBox_gridCell_subset_closedUnitCube G c (hz c))
  have hpoint : ∀ c, |f (z c) - f (gridLo G c)| ≤
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
        ∑ w ∈ (Finset.univ \ u).powerset,
          |alternatingDiff (faceRestrict f (u ∪ w))
            (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G c i.val)
            (fun i : (u ∪ w : Finset (Fin d)) ↦ if i.val ∈ u then z c i.val else 1)| := fun c ↦ by
    rw [sub_eq_sum_alternatingDiff_faceRestrict f (gridLo G c) (z c)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hper_u : ∀ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
      ∑ c : ∀ i : Fin d, Fin (G i).len,
        (∑ w ∈ (Finset.univ \ u).powerset,
          |alternatingDiff (faceRestrict f (u ∪ w))
            (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G c i.val)
            (fun i : (u ∪ w : Finset (Fin d)) ↦ if i.val ∈ u then z c i.val else 1)|) *
          volume.real (cellBox G c) ≤ gridMesh G * (hardyKrauseVariation f).toReal := by
    intro u hu
    have hu_ne : u.Nonempty := (Finset.mem_filter.mp hu).2
    let eU : ((i : u) → Fin (G i.val).len) ×
        ((i : (Finset.univ \ u : Finset (Fin d))) → Fin (G i.val).len)
        ≃ (∀ i : Fin d, Fin (G i).len) :=
      { toFun := fun ⟨cu, cv⟩ i ↦
          if h : i ∈ u then cu ⟨i, h⟩ else cv ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩⟩
        invFun := fun c ↦ (fun i ↦ c i.val, fun i ↦ c i.val)
        left_inv := fun ⟨cu, cv⟩ ↦ by
          ext i
          · simp [i.property]
          · have hni : i.val ∉ u := (Finset.mem_sdiff.mp i.property).2
            simp [hni]
        right_inv := fun c ↦ by ext i; by_cases h : i ∈ u <;> simp [h] }
    have hvol_split : ∀ cu cv, volume.real (cellBox G (eU (cu, cv))) =
        (∏ i : u, ((G i.val).pts (cu i).succ - (G i.val).pts (cu i).castSucc)) *
        (∏ j : (Finset.univ \ u : Finset (Fin d)),
          ((G j.val).pts (cv j).succ - (G j.val).pts (cv j).castSucc)) := fun cu cv ↦ by
      rw [volume_real_cellBox, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ u)]
      congr 1
      · rw [show Finset.univ.filter (· ∈ u) = u by ext i; simp, ← Finset.prod_coe_sort u]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [eU, i.property]
      · rw [show Finset.univ.filter (· ∉ u) = Finset.univ \ u by ext i; simp,
          ← Finset.prod_coe_sort (Finset.univ \ u)]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [eU, (Finset.mem_sdiff.mp j.property).2]
    have hvol_u_le : ∀ cu : (i : u) → Fin (G i.val).len,
        ∏ i : u, ((G i.val).pts (cu i).succ - (G i.val).pts (cu i).castSucc) ≤ gridMesh G :=
            fun cu ↦ by
      rcases hu_ne with ⟨i₀, hi₀⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨i₀, hi₀⟩ : u))]
      have h1 : (G i₀).pts (cu ⟨i₀, hi₀⟩).succ - (G i₀).pts (cu ⟨i₀, hi₀⟩).castSucc ≤ gridMesh G :=
        sub_le_gridMesh G i₀ _
      have h2 : ∏ i ∈ Finset.univ.erase (⟨i₀, hi₀⟩ : u),
          ((G i.val).pts (cu i).succ - (G i.val).pts (cu i).castSucc) ≤ 1 := by
        refine Finset.induction_on (Finset.univ.erase (⟨i₀, hi₀⟩ : u)) (by simp) fun a s ha ih ↦ ?_
        rw [Finset.prod_insert ha]
        exact (mul_le_mul ((G a.val).sub_le_one _) ih
          (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ((G i.val).castSucc_lt_succ _).le)
          zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h1 h2
        (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ((G i.val).castSucc_lt_succ _).le)
        (gridMesh_nonneg G)).trans_eq (mul_one _)
    have hcv_bound : ∀ (cv : (i : (Finset.univ \ u : Finset (Fin d))) → Fin (G i.val).len)
        (w : Finset (Fin d)), w ∈ (Finset.univ \ u).powerset →
        ∑ cu : (i : u) → Fin (G i.val).len,
          |alternatingDiff (faceRestrict f (u ∪ w))
            (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G (eU (cu, cv)) i.val)
            (fun i : (u ∪ w : Finset (Fin d)) ↦ if i.val ∈ u then z (eU (cu, cv)) i.val else 1)| ≤
          (vitaliVariation (faceRestrict f (u ∪ w))).toReal := fun cv w _ ↦ by
      let S (i : (u ∪ w : Finset (Fin d))) : Finset ℝ :=
        (Finset.univ.image (G i.val).pts) ∪
          (Finset.univ.image fun cu : (j : u) → Fin (G j.val).len ↦ z (eU (cu, cv)) i.val)
      have hS : ∀ i, ∀ t ∈ S i, t ∈ Set.Icc (0 : ℝ) 1 := fun i t ht ↦ by
        rcases Finset.mem_union.mp ht with ht1 | ht2
        · rcases Finset.mem_image.mp ht1 with ⟨j, _, rfl⟩; exact (G i.val).pts_mem_Icc j
        · rcases Finset.mem_image.mp ht2 with ⟨cu, _, rfl⟩; exact hzIcc _ _
      let H : (u ∪ w : Finset (Fin d)) → UnitGrid := fun i ↦ UnitGrid.ofFinset (S i) (hS i)
      have hle := sum_abs_alternatingDiff_subboxes_le_gridVariation (faceRestrict f (u ∪ w)) H
        Finset.univ
        (fun cu i ↦ gridLo G (eU (cu, cv)) i.val)
        (fun cu i ↦ if i.val ∈ u then z (eU (cu, cv)) i.val else 1)
        (fun cu _ i ↦ by
          split_ifs with hi
          · exact (hz (eU (cu, cv))).1 i.val
          · rw [gridLo_apply]; exact ((G i.val).pts_mem_Icc _).2)
        (fun cu _ i ↦ by
          rw [gridLo_apply]
          exact UnitGrid.exists_pts_ofFinset_eq (hS i)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
        (fun cu _ i ↦ by
          split_ifs with hi
          · exact UnitGrid.exists_pts_ofFinset_eq (hS i)
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ cu)))
          · exact ⟨Fin.last (H i).len, (H i).last_eq⟩)
        (fun cu₁ _ cu₂ _ hne cell ⟨h₁, h₂⟩ ↦ by
          have hex : ∃ i : u, cu₁ i ≠ cu₂ i := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          rcases hex with ⟨i, hi⟩
          let i' : (u ∪ w : Finset (Fin d)) := ⟨i.val, Finset.mem_union_left w i.property⟩
          have ha₁ := (h₁ i').1; have hb₁ := (h₁ i').2
          have ha₂ := (h₂ i').1; have hb₂ := (h₂ i').2
          simp only [i', i.property, ↓reduceIte, gridLo_apply, gridHi_apply, eU, Equiv.coe_fn_mk,
            ↓reduceDIte] at ha₁ hb₁ ha₂ hb₂
          have hltH := (H i').castSucc_lt_succ (cell i')
          have hz₁ : z (eU (cu₁, cv)) i.val ≤ (G i.val).pts (cu₁ i).succ := by
            simpa [eU, i.property] using (hz (eU (cu₁, cv))).2 i.val
          have hz₂ : z (eU (cu₂, cv)) i.val ≤ (G i.val).pts (cu₂ i).succ := by
            simpa [eU, i.property] using (hz (eU (cu₂, cv))).2 i.val
          have h12 : (cu₁ i).val < (cu₂ i).val + 1 :=
            (G i.val).strictMono.lt_iff_lt.mp (ha₁.trans_lt (hltH.trans_le (hb₂.trans hz₂)))
          have h21 : (cu₂ i).val < (cu₁ i).val + 1 :=
            (G i.val).strictMono.lt_iff_lt.mp (ha₂.trans_lt (hltH.trans_le (hb₁.trans hz₁)))
          exact hi (Fin.ext (by omega)))
      exact hle.trans (gridVariation_le_vitaliVariation_toReal
        (vitaliVariation_faceRestrict_ne_top hf (hu_ne.mono Finset.subset_union_left)) H)
    have hsum_w : ∑ w ∈ (Finset.univ \ u).powerset,
        (vitaliVariation (faceRestrict f (u ∪ w))).toReal ≤ (hardyKrauseVariation f).toReal := by
      rw [hardyKrauseVariation_toReal hf]
      have hinj : Set.InjOn (fun w ↦ u ∪ w)
          ((Finset.univ \ u).powerset : Set (Finset (Fin d))) := by
        intro w₁ hw₁ w₂ hw₂ heq
        dsimp only at heq
        have hd₁ : Disjoint u w₁ :=
          disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hw₁)
        have hd₂ : Disjoint u w₂ :=
          disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hw₂)
        calc w₁ = (u ∪ w₁) \ u := (Finset.union_sdiff_cancel_left hd₁).symm
          _ = (u ∪ w₂) \ u := by rw [heq]
          _ = w₂ := Finset.union_sdiff_cancel_left hd₂
      rw [← Finset.sum_image (f := fun v ↦ (vitaliVariation (faceRestrict f v)).toReal) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_)
        (fun _ _ _ ↦ ENNReal.toReal_nonneg)
      rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne.mono Finset.subset_union_left⟩
    rw [← eU.sum_comp, Fintype.sum_prod_type_right]
    let pcv (cv : (i : (Finset.univ \ u : Finset (Fin d))) → Fin (G i.val).len) : ℝ :=
      ∏ j : (Finset.univ \ u : Finset (Fin d)),
        ((G j.val).pts (cv j).succ - (G j.val).pts (cv j).castSucc)
    have hpcv_nonneg : ∀ cv, 0 ≤ pcv cv := fun cv ↦
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr ((G j.val).castSucc_lt_succ _).le
    have hvol_cv : ∑ cv, pcv cv = 1 := by
      dsimp only [pcv]
      rw [← Fintype.prod_sum
        (fun (j : (Finset.univ \ u : Finset (Fin d))) (k : Fin (G j.val).len) ↦
          (G j.val).pts k.succ - (G j.val).pts k.castSucc)]
      exact Finset.prod_eq_one fun j _ ↦ (G j.val).sum_sub_eq_one
    calc ∑ cv : (i : (Finset.univ \ u : Finset (Fin d))) → Fin (G i.val).len,
            ∑ cu : (i : u) → Fin (G i.val).len,
              (∑ w ∈ (Finset.univ \ u).powerset,
                |alternatingDiff (faceRestrict f (u ∪ w))
                  (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G (eU (cu, cv)) i.val)
                  (fun i : (u ∪ w : Finset (Fin d)) ↦
                    if i.val ∈ u then z (eU (cu, cv)) i.val else 1)|) *
                volume.real (cellBox G (eU (cu, cv)))
        ≤ ∑ cv, (gridMesh G * pcv cv) * (hardyKrauseVariation f).toReal := by
          refine Finset.sum_le_sum fun cv _ ↦ ?_
          have hstep1 : ∑ cu : (i : u) → Fin (G i.val).len,
                (∑ w ∈ (Finset.univ \ u).powerset,
                  |alternatingDiff (faceRestrict f (u ∪ w))
                    (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G (eU (cu, cv)) i.val)
                    (fun i : (u ∪ w : Finset (Fin d)) ↦
                      if i.val ∈ u then z (eU (cu, cv)) i.val else 1)|) *
                  volume.real (cellBox G (eU (cu, cv))) ≤
              (gridMesh G * pcv cv) *
                ∑ w ∈ (Finset.univ \ u).powerset, ∑ cu : (i : u) → Fin (G i.val).len,
                  |alternatingDiff (faceRestrict f (u ∪ w))
                    (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G (eU (cu, cv)) i.val)
                    (fun i : (u ∪ w : Finset (Fin d)) ↦
                      if i.val ∈ u then z (eU (cu, cv)) i.val else 1)| := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_le_sum fun cu _ ↦ ?_
            rw [hvol_split cu cv, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hvol_u_le cu) (hpcv_nonneg cv))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          refine hstep1.trans (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (gridMesh_nonneg G) (hpcv_nonneg cv)))
          exact (Finset.sum_le_sum fun w hw ↦ hcv_bound cv w hw).trans hsum_w
      _ = gridMesh G * (hardyKrauseVariation f).toReal := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hvol_cv, mul_one]
  calc ∑ c : ∀ i : Fin d, Fin (G i).len, |f (z c) - f (gridLo G c)| * volume.real (cellBox G c)
      ≤ ∑ c, (∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
          ∑ w ∈ (Finset.univ \ u).powerset,
            |alternatingDiff (faceRestrict f (u ∪ w))
              (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G c i.val)
              (fun i : (u ∪ w : Finset (Fin d)) ↦ if i.val ∈ u then z c i.val else 1)|) *
          volume.real (cellBox G c) :=
        Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hpoint c) measureReal_nonneg
    _ = ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
          ∑ c, (∑ w ∈ (Finset.univ \ u).powerset,
            |alternatingDiff (faceRestrict f (u ∪ w))
              (fun i : (u ∪ w : Finset (Fin d)) ↦ gridLo G c i.val)
              (fun i : (u ∪ w : Finset (Fin d)) ↦ if i.val ∈ u then z c i.val else 1)|) *
            volume.real (cellBox G c) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    _ ≤ ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty,
          gridMesh G * (hardyKrauseVariation f).toReal := Finset.sum_le_sum hper_u
    _ = (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        congr 1; congr 1
        have hEq : (Finset.univ : Finset (Finset (Fin d))).filter Finset.Nonempty =
            Finset.univ.erase ∅ := by ext u; simp
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_finset, Fintype.card_fin]

private lemma exists_grid_mesh_le {d : ℕ} (m : ℕ) (S : Fin d → Finset ℝ)
    (hS : ∀ i, ∀ t ∈ S i, t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ G : Fin d → UnitGrid,
      gridMesh G ≤ 1 / ((m : ℝ) + 1) ∧ ∀ i, ∀ t ∈ S i, ∃ j, (G i).pts j = t := by
  classical
  let U : Finset ℝ := (Finset.range (m + 2)).image fun k : ℕ ↦ (k : ℝ) / ((m : ℝ) + 1)
  have hU : ∀ t ∈ U, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨k, hk, rfl⟩
    have hkm : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hkm⟩
  let G : Fin d → UnitGrid := fun i ↦
    UnitGrid.ofFinset (S i ∪ U) fun t ht ↦
      (Finset.mem_union.mp ht).elim (hS i t) (hU t)
  refine ⟨G, gridMesh_le (by positivity) fun i k ↦ ?_,
    fun i t ht ↦ UnitGrid.exists_pts_ofFinset_eq _ (Finset.mem_union_left U ht)⟩
  have ha := (G i).castSucc_mem_Ico k
  let q : ℕ := Nat.floor ((G i).pts k.castSucc * ((m : ℝ) + 1))
  have hqm : q < m + 1 := by
    rw [Nat.floor_lt (mul_nonneg ha.1 (by positivity))]
    calc (G i).pts k.castSucc * ((m : ℝ) + 1) < 1 * ((m : ℝ) + 1) :=
          mul_lt_mul_of_pos_right ha.2 (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hq_le : (q : ℝ) / ((m : ℝ) + 1) ≤ (G i).pts k.castSucc :=
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg ha.1 (by positivity)))
  have hlt_q1 : (G i).pts k.castSucc < ((q + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    simpa [Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one ((G i).pts k.castSucc * ((m : ℝ) + 1))
  have hmemU : ((q + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) ∈ U :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  obtain ⟨j, hj⟩ := UnitGrid.exists_pts_ofFinset_eq (S := S i ∪ U)
    (fun t ht ↦ (Finset.mem_union.mp ht).elim (hS i t) (hU t)) (Finset.mem_union_right (S i) hmemU)
  have hkj : k.castSucc < j := (G i).strictMono.lt_iff_lt.mp (hj.symm ▸ hlt_q1)
  have hsucc_le : k.succ ≤ j := by
    change k.val + 1 ≤ j.val; change k.val < j.val at hkj; omega
  have hhi_le : (G i).pts k.succ ≤ ((q + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) :=
    ((G i).strictMono.monotone hsucc_le).trans_eq hj
  have hsub : ((q + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) - (q : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
    push_cast; ring
  linarith

private lemma setIntegral_stepErr_le {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : hardyKrauseVariation f ≠ ⊤) (G : Fin d → UnitGrid) :
    let err (c : ∀ i : Fin d, Fin (G i).len) : ℝ :=
      sSup ((fun w ↦ |f w - f (gridLo G c)|) ''
        BracketingCover.closedBox (gridLo G c) (gridHi G c))
    ∫ z in BracketingCover.closedUnitCube d, gridStep G err z ≤
      (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal := by
  intro err
  rw [setIntegral_gridStep]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hbdd : ∀ c, BddAbove ((fun w ↦ |f w - f (gridLo G c)|) ''
      BracketingCover.closedBox (gridLo G c) (gridHi G c)) := fun c ↦ by
    refine ⟨2 * (hardyKrauseVariation f).toReal, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hwIcc : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 :=
      BracketingCover.mem_closedUnitCube_iff.mp (closedBox_gridCell_subset_closedUnitCube G c hw)
    have hloIcc : ∀ i, gridLo G c i ∈ Set.Icc (0 : ℝ) 1 :=
      BracketingCover.mem_closedUnitCube_iff.mp (gridLo_mem_closedUnitCube G c)
    calc |f w - f (gridLo G c)|
        = |(f w - f 1) - (f (gridLo G c) - f 1)| := by ring_nf
      _ ≤ |f w - f 1| + |f (gridLo G c) - f 1| := abs_sub _ _
      _ ≤ (hardyKrauseVariation f).toReal + (hardyKrauseVariation f).toReal :=
          add_le_add (abs_sub_one_le_hardyKrauseVariation hf hwIcc)
            (abs_sub_one_le_hardyKrauseVariation hf hloIcc)
      _ = 2 * (hardyKrauseVariation f).toReal := by ring
  have hex : ∀ c, ∃ w ∈ BracketingCover.closedBox (gridLo G c) (gridHi G c),
      err c - ε < |f w - f (gridLo G c)| := fun c ↦ by
    have hne : ((fun w ↦ |f w - f (gridLo G c)|) ''
        BracketingCover.closedBox (gridLo G c) (gridHi G c)).Nonempty :=
      ⟨|f (gridLo G c) - f (gridLo G c)|, gridLo G c,
        ⟨le_rfl, fun i ↦ by
          rw [gridLo_apply, gridHi_apply]; exact ((G i).castSucc_lt_succ (c i)).le⟩, rfl⟩
    rcases exists_lt_of_lt_csSup hne (sub_lt_self (err c) hε) with ⟨_, ⟨w, hw, rfl⟩, hlt⟩
    exact ⟨w, hw, hlt⟩
  choose z hz hlt using hex
  calc ∑ c, err c * volume.real (cellBox G c)
      ≤ ∑ c, (|f (z c) - f (gridLo G c)| + ε) * volume.real (cellBox G c) :=
        Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_right (by linarith [hlt c]) measureReal_nonneg
    _ = (∑ c, |f (z c) - f (gridLo G c)| * volume.real (cellBox G c)) +
          ε * ∑ c, volume.real (cellBox G c) := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal + ε := by
        rw [sum_volume_real_cellBox, mul_one]
        exact add_le_add (sum_abs_sub_gridLo_mul_vol_le hf G z hz) le_rfl

/-- Every function $f \colon [0, 1]^d \to \mathbb{R}$ of finite Hardy--Krause variation is
Lebesgue integrable on the closed unit cube $[0, 1]^d$. -/
theorem integrableOn_closedUnitCube_of_hardyKrauseVariation_ne_top {d : ℕ}
    {f : (Fin d → ℝ) → ℝ} (hf : hardyKrauseVariation f ≠ ⊤) :
    IntegrableOn f (BracketingCover.closedUnitCube d) volume := by
  let B : ℝ := |f 1| + (hardyKrauseVariation f).toReal
  have hB_nonneg : 0 ≤ B := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
  have hf_bdd : ∀ z ∈ BracketingCover.closedUnitCube d, |f z| ≤ B := fun z hz ↦ by
    have h1 := abs_sub_one_le_hardyKrauseVariation hf fun i ↦
      BracketingCover.mem_closedUnitCube_iff.mp hz i
    have h2 : |f z| - |f 1| ≤ |f z - f 1| := abs_sub_abs_le_abs_sub (f z) (f 1)
    linarith
  choose G hGmesh _ using fun m : ℕ ↦
    exists_grid_mesh_le (d := d) m (fun _ ↦ ∅) (fun _ _ h ↦ (Finset.notMem_empty _ h).elim)
  let err (m : ℕ) (c : ∀ i : Fin d, Fin (G m i).len) : ℝ :=
    sSup ((fun w ↦ |f w - f (gridLo (G m) c)|) ''
      BracketingCover.closedBox (gridLo (G m) c) (gridHi (G m) c))
  have herr_nonneg : ∀ m c, 0 ≤ err m c := fun m c ↦
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  have herr_le : ∀ m c, err m c ≤ 2 * B := fun m c ↦
    Real.sSup_le (fun _ ⟨w, hw, h⟩ ↦ h ▸ by
      have hwIcc := closedBox_gridCell_subset_closedUnitCube (G m) c hw
      have hloIcc := gridLo_mem_closedUnitCube (G m) c
      linarith [abs_sub (f w) (f (gridLo (G m) c)), hf_bdd w hwIcc, hf_bdd _ hloIcc]) (by linarith)
  have hcell_err : ∀ m c, ∀ z ∈ cellBox (G m) c, |f z - f (gridLo (G m) c)| ≤ err m c :=
    fun m c z hz ↦ by
      refine le_csSup ?_ ⟨z, BracketingCover.axisBox_subset_closedBox _ _ hz, rfl⟩
      refine ⟨2 * B, ?_⟩; rintro _ ⟨w, hw, rfl⟩
      have hwIcc := closedBox_gridCell_subset_closedUnitCube (G m) c hw
      have hloIcc := gridLo_mem_closedUnitCube (G m) c
      linarith [abs_sub (f w) (f (gridLo (G m) c)), hf_bdd w hwIcc, hf_bdd _ hloIcc]
  let l (m : ℕ) (z : Fin d → ℝ) : ℝ :=
    max 0 (gridStep (G m) (fun c ↦ f (gridLo (G m) c) - err m c + B) z)
  let u (m : ℕ) (z : Fin d → ℝ) : ℝ :=
    gridStep (G m) (fun c ↦ f (gridLo (G m) c) + err m c + B) z
  have hl_meas : ∀ m, Measurable (l m) := fun m ↦ measurable_const.max (measurable_gridStep _ _)
  have hu_meas : ∀ m, Measurable (u m) := fun m ↦ measurable_gridStep _ _
  have hu_le : ∀ m z, u m z ≤ 4 * B := fun m z ↦ by
    by_cases hz : z ∈ unitCube d
    · obtain ⟨c, hc, _⟩ := existsUnique_mem_cellBox (G m) hz
      rw [show u m z = f (gridLo (G m) c) + err m c + B from gridStep_of_mem_cellBox _ _ hc]
      have hloIcc := gridLo_mem_closedUnitCube (G m) c
      linarith [le_abs_self (f (gridLo (G m) c)), hf_bdd _ hloIcc, herr_le m c]
    · rw [show u m z = 0 from gridStep_of_notMem_unitCube _ _ hz]; linarith
  have hlu_cube : ∀ m, ∀ z ∈ unitCube d,
      l m z ≤ f z + B ∧ f z + B ≤ u m z ∧ u m z - l m z ≤ 2 * gridStep (G m) (err m) z := by
    intro m z hz
    obtain ⟨c, hc, _⟩ := existsUnique_mem_cellBox (G m) hz
    have hce := hcell_err m c z hc
    have hlo : gridStep (G m) (fun c ↦ f (gridLo (G m) c) - err m c + B) z =
        f (gridLo (G m) c) - err m c + B := gridStep_of_mem_cellBox _ _ hc
    have hhi : gridStep (G m) (fun c ↦ f (gridLo (G m) c) + err m c + B) z =
        f (gridLo (G m) c) + err m c + B := gridStep_of_mem_cellBox _ _ hc
    have her : gridStep (G m) (err m) z = err m c := gridStep_of_mem_cellBox _ _ hc
    have hzB : 0 ≤ f z + B := by
      have hzIcc : z ∈ BracketingCover.closedUnitCube d :=
        BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
          ⟨(mem_unitCube.mp hz i).1, (mem_unitCube.mp hz i).2.le⟩
      linarith [neg_le_abs (f z), hf_bdd z hzIcc]
    have hsub_le : f (gridLo (G m) c) - err m c + B ≤ f z + B := by
      linarith [neg_le_abs (f z - f (gridLo (G m) c))]
    have hadd_ge : f z + B ≤ f (gridLo (G m) c) + err m c + B := by
      linarith [le_abs_self (f z - f (gridLo (G m) c))]
    refine ⟨by dsimp only [l]; rw [hlo]; exact max_le hzB hsub_le,
      by dsimp only [u]; rw [hhi]; exact hadd_ge, ?_⟩
    dsimp only [l, u]; rw [hlo, hhi, her]
    linarith [le_max_right (0 : ℝ) (f (gridLo (G m) c) - err m c + B)]
  let Le (z : Fin d → ℝ) : ℝ≥0∞ := ⨆ m : ℕ, ENNReal.ofReal (l m z)
  let Ue (z : Fin d → ℝ) : ℝ≥0∞ := ⨅ m : ℕ, ENNReal.ofReal (u m z)
  let L (z : Fin d → ℝ) : ℝ := (Le z).toReal - B
  let U (z : Fin d → ℝ) : ℝ := (Ue z).toReal - B
  have hLe_ne : ∀ z, Le z ≠ ⊤ := fun z ↦ by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 4 * B)) (iSup_le fun m ↦ ?_)
    by_cases hz : z ∈ unitCube d
    · exact ENNReal.ofReal_le_ofReal
        (((hlu_cube m z hz).1.trans (hlu_cube m z hz).2.1).trans (hu_le m z))
    · have hl0 : l m z = 0 := by
        dsimp only [l]; rw [gridStep_of_notMem_unitCube _ _ hz, max_self]
      rw [hl0]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hUe_ne : ∀ z, Ue z ≠ ⊤ := fun z ↦
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 4 * B))
      ((iInf_le _ 0).trans (ENNReal.ofReal_le_ofReal (hu_le 0 z)))
  have hL_meas : Measurable L :=
    (Measurable.iSup fun m ↦ (hl_meas m).ennreal_ofReal).ennreal_toReal.sub measurable_const
  have hU_meas : Measurable U :=
    (Measurable.iInf fun m ↦ (hu_meas m).ennreal_ofReal).ennreal_toReal.sub measurable_const
  have hsand : ∀ z ∈ unitCube d, L z ≤ f z ∧ f z ≤ U z ∧
      ∀ m, U z - L z ≤ 2 * gridStep (G m) (err m) z := fun z hz ↦ by
    have hzB : 0 ≤ f z + B := by
      have hzIcc : z ∈ BracketingCover.closedUnitCube d :=
        BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
          ⟨(mem_unitCube.mp hz i).1, (mem_unitCube.mp hz i).2.le⟩
      linarith [neg_le_abs (f z), hf_bdd z hzIcc]
    have hLle : Le z ≤ ENNReal.ofReal (f z + B) :=
      iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hlu_cube m z hz).1
    have hUge : ENNReal.ofReal (f z + B) ≤ Ue z :=
      le_iInf fun m ↦ ENNReal.ofReal_le_ofReal (hlu_cube m z hz).2.1
    have hL_real : (Le z).toReal ≤ f z + B := by
      rw [← ENNReal.toReal_ofReal hzB]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hLle
    have hU_real : f z + B ≤ (Ue z).toReal := by
      rw [← ENNReal.toReal_ofReal hzB]; exact ENNReal.toReal_mono (hUe_ne z) hUge
    refine ⟨by dsimp only [L]; linarith, by dsimp only [U]; linarith, fun m ↦ ?_⟩
    have hl_le : l m z ≤ (Le z).toReal := by
      have hl0 : 0 ≤ l m z := le_max_left 0 _
      rw [← ENNReal.toReal_ofReal hl0]
      exact ENNReal.toReal_mono (hLe_ne z) (le_iSup (fun k ↦ ENNReal.ofReal (l k z)) m)
    have hu_ge : (Ue z).toReal ≤ u m z := by
      have hu0 : 0 ≤ u m z := hzB.trans (hlu_cube m z hz).2.1
      rw [← ENNReal.toReal_ofReal hu0]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf_le (fun k ↦ ENNReal.ofReal (u k z)) m)
    dsimp only [L, U]; linarith [(hlu_cube m z hz).2.2]
  have hL_int : IntegrableOn L (BracketingCover.closedUnitCube d) volume := by
    refine IntegrableOn.of_bound
      (by rw [BracketingCover.volume_closedUnitCube]; exact ENNReal.one_lt_top)
      hL_meas.aestronglyMeasurable (5 * B) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hle4 : (Le z).toReal ≤ 4 * B := by
      rw [← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 4 * B)]
      refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun m ↦ ?_)
      by_cases hz : z ∈ unitCube d
      · exact ENNReal.ofReal_le_ofReal
          (((hlu_cube m z hz).1.trans (hlu_cube m z hz).2.1).trans (hu_le m z))
      · have hl0 : l m z = 0 := by dsimp only [l]; rw [gridStep_of_notMem_unitCube _ _ hz, max_self]
        rw [hl0]; exact ENNReal.ofReal_le_ofReal (by linarith)
    dsimp only [L]; constructor <;> linarith [ENNReal.toReal_nonneg (a := Le z)]
  have hU_int : IntegrableOn U (BracketingCover.closedUnitCube d) volume := by
    refine IntegrableOn.of_bound
      (by rw [BracketingCover.volume_closedUnitCube]; exact ENNReal.one_lt_top)
      hU_meas.aestronglyMeasurable (5 * B) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hle4 : (Ue z).toReal ≤ 4 * B := by
      rw [← ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 4 * B)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((iInf_le _ 0).trans (ENNReal.ofReal_le_ofReal (hu_le 0 z)))
    dsimp only [U]; constructor <;> linarith [ENNReal.toReal_nonneg (a := Ue z)]
  have hmem_ae : ∀ᵐ z ∂volume.restrict (BracketingCover.closedUnitCube d), z ∈ unitCube d := by
    rw [Measure.restrict_congr_set (unitCube_ae_eq_closedUnitCube d).symm]
    exact ae_restrict_mem (measurableSet_unitCube d)
  have hUL_nonneg : ∀ᵐ z ∂volume.restrict (BracketingCover.closedUnitCube d), 0 ≤ U z - L z :=
    hmem_ae.mono fun z hz ↦ by linarith [(hsand z hz).1, (hsand z hz).2.1]
  have hUL_int_zero : ∫ z in BracketingCover.closedUnitCube d, (U z - L z) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hUL_nonneg)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set C : ℝ := 2 * (((2 ^ d - 1 : ℕ) : ℝ)) * (hardyKrauseVariation f).toReal
    have hC_nonneg : 0 ≤ C := by positivity
    obtain ⟨m, hm⟩ : ∃ m : ℕ, C * (1 / ((m : ℝ) + 1)) ≤ ε := by
      obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
      refine ⟨m, ?_⟩
      have hm1 : C / ε < (m : ℝ) + 1 := hm.trans (lt_add_one _)
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hm1
      linarith
    have hbound : ∫ z in BracketingCover.closedUnitCube d, (U z - L z) ≤
        ∫ z in BracketingCover.closedUnitCube d, 2 * gridStep (G m) (err m) z :=
      integral_mono_ae (hU_int.sub hL_int) ((integrableOn_gridStep (G m) (err m)).const_mul 2)
        (hmem_ae.mono fun z hz ↦ (hsand z hz).2.2 m)
    have hmesh := setIntegral_stepErr_le hf (G m)
    rw [integral_const_mul] at hbound
    calc ∫ z in BracketingCover.closedUnitCube d, (U z - L z)
        ≤ 2 * ((((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh (G m) * (hardyKrauseVariation f).toReal) :=
          hbound.trans (mul_le_mul_of_nonneg_left hmesh zero_le_two)
      _ ≤ 2 * ((((2 ^ d - 1 : ℕ) : ℝ)) * (1 / ((m : ℝ) + 1)) * (hardyKrauseVariation f).toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hGmesh m) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
            zero_le_two
      _ = C * (1 / ((m : ℝ) + 1)) := by dsimp only [C]; ring
      _ ≤ 0 + ε := by linarith
  have hUL_ae_zero : U - L =ᵐ[volume.restrict (BracketingCover.closedUnitCube d)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hUL_nonneg (hU_int.sub hL_int)).mp hUL_int_zero
  have hf_ae_L : L =ᵐ[volume.restrict (BracketingCover.closedUnitCube d)] f := by
    filter_upwards [hmem_ae, hUL_ae_zero] with z hz h0
    have h0' : U z - L z = 0 := h0
    linarith [(hsand z hz).1, (hsand z hz).2.1]
  exact hL_int.congr_fun_ae hf_ae_L

private lemma abs_setIntegral_stepLower_sub_le {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : hardyKrauseVariation f ≠ ⊤) (G : Fin d → UnitGrid) :
    |(∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z) -
        ∫ z in BracketingCover.closedUnitCube d, f z| ≤
      (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal := by
  let err (c : ∀ i : Fin d, Fin (G i).len) : ℝ :=
    sSup ((fun w ↦ |f w - f (gridLo G c)|) ''
      BracketingCover.closedBox (gridLo G c) (gridHi G c))
  have hf_int := integrableOn_closedUnitCube_of_hardyKrauseVariation_ne_top hf
  have hstep_int := integrableOn_gridStep G (fun c ↦ f (gridLo G c))
  have herr_int := integrableOn_gridStep G err
  have hmem_ae : ∀ᵐ z ∂volume.restrict (BracketingCover.closedUnitCube d), z ∈ unitCube d := by
    rw [Measure.restrict_congr_set (unitCube_ae_eq_closedUnitCube d).symm]
    exact ae_restrict_mem (measurableSet_unitCube d)
  have hB : ∀ z ∈ BracketingCover.closedUnitCube d,
      |f z| ≤ |f 1| + (hardyKrauseVariation f).toReal := fun z hz ↦ by
    have h1 := abs_sub_one_le_hardyKrauseVariation hf fun i ↦
      BracketingCover.mem_closedUnitCube_iff.mp hz i
    linarith [abs_sub_abs_le_abs_sub (f z) (f 1)]
  have hae : ∀ᵐ z ∂volume.restrict (BracketingCover.closedUnitCube d),
      |gridStep G (fun c ↦ f (gridLo G c)) z - f z| ≤ gridStep G err z :=
    hmem_ae.mono fun z hz ↦ by
      obtain ⟨c, hc, _⟩ := existsUnique_mem_cellBox G hz
      rw [gridStep_of_mem_cellBox G (fun c ↦ f (gridLo G c)) hc,
        gridStep_of_mem_cellBox G err hc, abs_sub_comm]
      refine le_csSup ?_ ⟨z, BracketingCover.axisBox_subset_closedBox _ _ hc, rfl⟩
      refine ⟨2 * (|f 1| + (hardyKrauseVariation f).toReal), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hwIcc := closedBox_gridCell_subset_closedUnitCube G c hw
      have hloIcc := gridLo_mem_closedUnitCube G c
      linarith [abs_sub (f w) (f (gridLo G c)), hB w hwIcc, hB _ hloIcc]
  calc |(∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z) -
          ∫ z in BracketingCover.closedUnitCube d, f z|
      = |∫ z in BracketingCover.closedUnitCube d,
          (gridStep G (fun c ↦ f (gridLo G c)) z - f z)| := by
        rw [integral_sub hstep_int hf_int]
    _ ≤ ∫ z in BracketingCover.closedUnitCube d,
          |gridStep G (fun c ↦ f (gridLo G c)) z - f z| := abs_integral_le_integral_abs
    _ ≤ ∫ z in BracketingCover.closedUnitCube d, gridStep G err z :=
        integral_mono_ae (hstep_int.sub hf_int).abs herr_int hae
    _ ≤ (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal :=
        setIntegral_stepErr_le hf G

/-- **Multidimensional Koksma--Hlawka inequality**: for every $n \ge 1$, every point
configuration $x \colon \mathrm{Fin}\,n \to [0, 1)^d$, and every $f \colon \mathbb{R}^d \to
\mathbb{R}$ of finite Hardy--Krause variation on $[0, 1]^d$,
$$\left|\frac{1}{n}\sum_{k=1}^n f(x_k) - \int_{[0, 1]^d} f(z)\,dz\right|
  \le V_{\mathrm{HK}}(f)\, d_\infty^*(x).$$ -/
theorem koksma_hlawka {d n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : hardyKrauseVariation f ≠ ⊤) {x : Fin n → Fin d → ℝ}
    (hx : ∀ k, x k ∈ unitCube d) :
    |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
        ∫ z in BracketingCover.closedUnitCube d, f z| ≤
      (hardyKrauseVariation f).toReal * BracketingCover.starDiscrepancy x := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set C : ℝ := (((2 ^ d - 1 : ℕ) : ℝ)) * (hardyKrauseVariation f).toReal
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C * (1 / ((m : ℝ) + 1)) ≤ ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
    refine ⟨m, ?_⟩
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp (hm.trans (lt_add_one _))
    linarith
  let S : Fin d → Finset ℝ := fun i ↦ Finset.univ.image fun k : Fin n ↦ x k i
  have hS : ∀ i, ∀ t ∈ S i, t ∈ Set.Icc (0 : ℝ) 1 := fun i t ht ↦ by
    rcases Finset.mem_image.mp ht with ⟨k, _, rfl⟩
    exact ⟨(mem_unitCube.mp (hx k) i).1, (mem_unitCube.mp (hx k) i).2.le⟩
  obtain ⟨G, hGmesh, hGS⟩ := exists_grid_mesh_le m S hS
  have hGx : ∀ k i, ∃ j, (G i).pts j = x k i := fun k i ↦
    hGS i (x k i) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have h1 := abs_avg_sub_integral_stepLower_le hn hf hx hGx
  have h2 := abs_setIntegral_stepLower_sub_le hf G
  calc |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
          ∫ z in BracketingCover.closedUnitCube d, f z|
      = |((1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
            ∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z) +
          ((∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z) -
            ∫ z in BracketingCover.closedUnitCube d, f z)| := by ring_nf
    _ ≤ |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
            ∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z| +
        |(∫ z in BracketingCover.closedUnitCube d, gridStep G (fun c ↦ f (gridLo G c)) z) -
            ∫ z in BracketingCover.closedUnitCube d, f z| := abs_add_le _ _
    _ ≤ (hardyKrauseVariation f).toReal * BracketingCover.starDiscrepancy x +
          (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal :=
        add_le_add h1 h2
    _ ≤ (hardyKrauseVariation f).toReal * BracketingCover.starDiscrepancy x +
          C * (1 / ((m : ℝ) + 1)) := by
        refine add_le_add le_rfl ?_
        calc (((2 ^ d - 1 : ℕ) : ℝ)) * gridMesh G * (hardyKrauseVariation f).toReal
            ≤ (((2 ^ d - 1 : ℕ) : ℝ)) * (1 / ((m : ℝ) + 1)) * (hardyKrauseVariation f).toReal :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hGmesh (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
          _ = C * (1 / ((m : ℝ) + 1)) := by dsimp only [C]; ring
    _ ≤ (hardyKrauseVariation f).toReal * BracketingCover.starDiscrepancy x + ε :=
        add_le_add le_rfl hm

/-- **Classical one-dimensional Koksma inequality**: for every $n \ge 1$, points
$x_1, \dots, x_n \in [0, 1)$, and $g \colon \mathbb{R} \to \mathbb{R}$ of bounded variation on
$[0, 1]$,
$$\left|\frac{1}{n}\sum_{k=1}^n g(x_k) - \int_0^1 g(t)\,dt\right|
  \le V_{[0, 1]}(g)\, d_\infty^*(x).$$ -/
theorem koksma_one_dim {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : eVariationOn g (Set.Icc (0 : ℝ) 1) ≠ ⊤) {x : Fin n → ℝ}
    (hx : ∀ k, x k ∈ Set.Ico (0 : ℝ) 1) :
    |(1 / (n : ℝ)) * ∑ k : Fin n, g (x k) - ∫ t in Set.Icc (0 : ℝ) 1, g t| ≤
      (eVariationOn g (Set.Icc (0 : ℝ) 1)).toReal *
        BracketingCover.starDiscrepancy (fun k (_ : Fin 1) ↦ x k) := by
  let f : (Fin 1 → ℝ) → ℝ := fun z ↦ g (z 0)
  have hf : hardyKrauseVariation f ≠ ⊤ := by
    rwa [hardyKrauseVariation_fin_one_eq_eVariationOn]
  have hint : ∫ z in BracketingCover.closedUnitCube 1, f z = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc (0 : ℝ) 1 =
        BracketingCover.closedUnitCube 1 := by
      ext z; simp only [Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_Icc,
        BracketingCover.mem_closedUnitCube_iff]
      exact ⟨fun h i ↦ by rwa [Subsingleton.elim i 0], fun h ↦ h 0⟩
    rw [← hpre, ← hmp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
    rfl
  have hkh := koksma_hlawka hn hf (x := fun k (_ : Fin 1) ↦ x k)
    (fun k ↦ mem_unitCube.mpr fun _ ↦ hx k)
  simpa only [f, hint, hardyKrauseVariation_fin_one_eq_eVariationOn] using hkh

end KoksmaHlawka

/-! ### 3. Sharpness of the Koksma--Hlawka Inequality -/

section Sharpness

private lemma indicator_anchoredBox_eq_prod {d : ℕ} (y z : Fin d → ℝ) :
    (BracketingCover.anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ) z =
      ∏ i : Fin d, (Set.Ico 0 (y i)).indicator (1 : ℝ → ℝ) (z i) := by
  by_cases h : z ∈ BracketingCover.anchoredBox y
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Set.indicator_of_mem (BracketingCover.mem_anchoredBox_iff.mp h i), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem h]
    have hex : ∃ i, z i ∉ Set.Ico 0 (y i) := by
      by_contra hall; push Not at hall
      exact h (BracketingCover.mem_anchoredBox_iff.mpr hall)
    rcases hex with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm

/-- Exact Hardy--Krause variation of the indicator $\mathbf{1}_{[0, y)}$ of an anchored box
for any $y \in [0, 1]^d$: it equals $1$ when $d \ge 1$ and every $y_i > 0$, and $0$ otherwise. -/
theorem hardyKrauseVariation_indicator_anchoredBox {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ BracketingCover.closedUnitCube d) :
    hardyKrauseVariation ((BracketingCover.anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ)) =
      if 1 ≤ d ∧ ∀ i, 0 < y i then 1 else 0 := by
  let f : (Fin d → ℝ) → ℝ := (BracketingCover.anchoredBox y).indicator 1
  have hproper : ∀ u : Finset (Fin d), u ≠ Finset.univ →
      vitaliVariation (faceRestrict f u) = 0 := fun u hne ↦ by
    have hex : ∃ i : Fin d, i ∉ u := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_of_forall hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hzero : faceRestrict f u = 0 := by
      ext z; rw [faceRestrict_apply, Pi.zero_apply]
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) 1
      have hi := (BracketingCover.mem_anchoredBox_iff.mp hmem i₀).2
      simp only [hi₀, ↓reduceDIte] at hi
      linarith [(BracketingCover.mem_closedUnitCube_iff.mp hy i₀).2]
    rw [hzero, vitaliVariation_zero_fun]
  have huniv : vitaliVariation f = if ∀ i, 0 < y i then 1 else 0 := by
    have hgrid : ∀ G : Fin d → UnitGrid,
        gridVariation f G = ∏ i : Fin d, if 0 < y i then (1 : ℝ) else 0 := fun G ↦ by
      have hfun : f = fun z ↦ ∏ i : Fin d, (Set.Ico 0 (y i)).indicator (1 : ℝ → ℝ) (z i) :=
        funext fun z ↦ indicator_anchoredBox_eq_prod y z
      rw [hfun, gridVariation_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      let g : ℝ → ℝ := (Set.Ico 0 (y i)).indicator 1
      have hanti : ∀ k : Fin (G i).len,
          g ((G i).pts k.succ) ≤ g ((G i).pts k.castSucc) := fun k ↦ by
        dsimp only [g]
        by_cases hhi : (G i).pts k.succ ∈ Set.Ico 0 (y i)
        · have hlo : (G i).pts k.castSucc ∈ Set.Ico 0 (y i) :=
            ⟨((G i).pts_mem_Icc _).1, ((G i).castSucc_lt_succ k).trans hhi.2⟩
          rw [Set.indicator_of_mem hhi, Set.indicator_of_mem hlo]
          exact le_rfl
        · rw [Set.indicator_of_notMem hhi]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have habs : ∀ k : Fin (G i).len,
          |g ((G i).pts k.succ) - g ((G i).pts k.castSucc)| =
          g ((G i).pts k.castSucc) - g ((G i).pts k.succ) := fun k ↦ by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti k))]
      have htel : ∀ (m : ℕ) (p : Fin (m + 1) → ℝ),
          ∑ k : Fin m, (g (p k.castSucc) - g (p k.succ)) =
            g (p 0) - g (p (Fin.last m)) := fun m ↦ by
        induction m with
        | zero => intro p; simp
        | succ m ih =>
          intro p; rw [Fin.sum_univ_castSucc]
          simp_rw [← Fin.castSucc_succ]
          rw [ih (fun j ↦ p j.castSucc)]
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [hlast]; simp only [Fin.castSucc_zero]; ring
      have h1 : g 1 = 0 := by
        dsimp only [g]
        exact Set.indicator_of_notMem
          (fun (h : (1 : ℝ) ∈ Set.Ico 0 (y i)) ↦
            ((BracketingCover.mem_closedUnitCube_iff.mp hy i).2).not_gt h.2) 1
      have h0 : g 0 = if 0 < y i then 1 else 0 := by
        dsimp only [g]
        by_cases hy0 : 0 < y i
        · rw [Set.indicator_of_mem (Set.mem_Ico.mpr ⟨le_rfl, hy0⟩), Pi.one_apply,
            ite_eq_left_iff.mpr fun h ↦ (h hy0).elim]
        · rw [Set.indicator_of_notMem (fun (h : (0 : ℝ) ∈ Set.Ico 0 (y i)) ↦ hy0 h.2),
            ite_eq_right_iff.mpr fun h ↦ (hy0 h).elim]
      change ∑ k : Fin (G i).len, |g ((G i).pts k.succ) - g ((G i).pts k.castSucc)| = _
      simp_rw [habs]; rw [htel (G i).len (G i).pts, (G i).zero_eq, (G i).last_eq, h1, sub_zero, h0]
    rw [vitaliVariation_def]; simp_rw [hgrid, ciSup_const]
    by_cases hall : ∀ i, 0 < y i
    · have hp : (∏ i : Fin d, if 0 < y i then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hall i)).elim
      rw [hp, ENNReal.ofReal_one, ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
    · push Not at hall; rcases hall with ⟨i₀, hi₀⟩
      have hp : (∏ i : Fin d, if 0 < y i then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀)
          (ite_eq_right_iff.mpr fun h ↦ (hi₀.not_gt h).elim)
      rw [hp, ENNReal.ofReal_zero, ite_eq_right_iff.mpr fun h ↦ (hi₀.not_gt (h i₀)).elim]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hardyKrauseVariation_zero]
  · rw [hardyKrauseVariation_def, Finset.sum_eq_single Finset.univ]
    · rw [vitaliVariation_faceRestrict_univ, huniv]
      have hd1 : 1 ≤ d := hd
      by_cases hall : ∀ i, 0 < y i <;> simp [hd1, hall]
    · intro u _ hne; exact hproper u hne
    · intro h; exfalso; apply h
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩

/-- For every $y \in [0, 1]^d$, the indicator of $[0, y)$ has Hardy--Krause variation $\le 1$. -/
theorem hardyKrauseVariation_indicator_anchoredBox_le_one {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ BracketingCover.closedUnitCube d) :
    hardyKrauseVariation ((BracketingCover.anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ)) ≤ 1 := by
  rw [hardyKrauseVariation_indicator_anchoredBox hy]; split_ifs <;> simp

/-- For $d \ge 1$ and $y \in (0, 1]^d$, the indicator of $[0, y)$ has Hardy--Krause variation $1$.
-/
theorem hardyKrauseVariation_indicator_anchoredBox_eq_one {d : ℕ} (hd : 1 ≤ d) {y : Fin d → ℝ}
    (hy : y ∈ BracketingCover.closedUnitCube d) (hy_pos : ∀ i, 0 < y i) :
    hardyKrauseVariation ((BracketingCover.anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ)) = 1 := by
  rw [hardyKrauseVariation_indicator_anchoredBox hy,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨hd, hy_pos⟩).elim]

/-- **Sharpness of the Koksma--Hlawka inequality**: for every $n \ge 1$, $d \ge 1$,
configuration $x \colon \mathrm{Fin}\,n \to \mathbb{R}^d$, and $\varepsilon > 0$, there exists
$f \colon \mathbb{R}^d \to \mathbb{R}$ with $V_{\mathrm{HK}}(f) = 1$ achieving quadrature error
strictly exceeding $d_\infty^*(x) - \varepsilon$. -/
theorem koksma_hlawka_sharp {d n : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (x : Fin n → Fin d → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (Fin d → ℝ) → ℝ, hardyKrauseVariation f = 1 ∧
      BracketingCover.starDiscrepancy x - ε <
        |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
          ∫ z in BracketingCover.closedUnitCube d, f z| := by
  have hne : ((fun B ↦ |BracketingCover.normLocalDiscrepancy x B|) ''
      BracketingCover.anchoredBoxes d).Nonempty :=
    (BracketingCover.anchoredBoxes_nonempty d).image _
  rcases exists_lt_of_lt_csSup hne (by
    rw [← BracketingCover.discrepancy_def, ← BracketingCover.starDiscrepancy_def]
    exact sub_lt_self (BracketingCover.starDiscrepancy x) hε) with
    ⟨_, ⟨B, hB, rfl⟩, hlt⟩
  rcases BracketingCover.mem_anchoredBoxes_iff.mp hB with ⟨y, hy, rfl⟩
  by_cases hy_pos : ∀ i, 0 < y i
  · refine ⟨(BracketingCover.anchoredBox y).indicator 1,
      hardyKrauseVariation_indicator_anchoredBox_eq_one hd hy hy_pos, ?_⟩
    have hsum : (1 / (n : ℝ)) * ∑ k : Fin n,
          (BracketingCover.anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ) (x k) =
        (pointCount x (BracketingCover.anchoredBox y) : ℝ) / (n : ℝ) := by
      rw [← cast_pointCount_eq_sum_indicator, one_div_mul_eq_div]
    have hint : ∫ z in BracketingCover.closedUnitCube d,
          (BracketingCover.anchoredBox y).indicator (1 : (Fin d → ℝ) → ℝ) z =
        volume.real (BracketingCover.anchoredBox y) := by
      rw [← BracketingCover.unitCubeMeasure_def,
        BracketingCover.integral_indicator_one_unitCubeMeasure
          (BracketingCover.measurableSet_anchoredBox y)
          (BracketingCover.anchoredBox_subset_closedUnitCube hy)]
    rw [hsum, hint, ← BracketingCover.neg_normLocalDiscrepancy_eq_sub x _ (by omega), abs_neg]
    exact hlt
  · push Not at hy_pos; rcases hy_pos with ⟨i₀, hi₀⟩
    have hemp : BracketingCover.anchoredBox y = ∅ :=
      BracketingCover.axisBox_eq_empty_iff.mpr ⟨i₀, hi₀⟩
    dsimp only at hlt
    rw [hemp, BracketingCover.normLocalDiscrepancy_empty, abs_zero] at hlt
    refine ⟨(BracketingCover.anchoredBox (1 : Fin d → ℝ)).indicator 1,
      hardyKrauseVariation_indicator_anchoredBox_eq_one hd
        (BracketingCover.one_mem_closedUnitCube d) (fun _ ↦ zero_lt_one),
      hlt.trans_le (abs_nonneg _)⟩

/-- **Exact-constant sharpness**: any real constant $C$ valid in the Koksma--Hlawka bound for all
functions of finite Hardy--Krause variation on $[0, 1]^d$ ($d \ge 1, n \ge 1$) satisfies
$d_\infty^*(x) \le C$. -/
theorem starDiscrepancy_le_of_koksma_hlawka {d n : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (x : Fin n → Fin d → ℝ) {C : ℝ}
    (hC : ∀ f : (Fin d → ℝ) → ℝ, hardyKrauseVariation f ≠ ⊤ →
      |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) -
          ∫ z in BracketingCover.closedUnitCube d, f z| ≤
        C * (hardyKrauseVariation f).toReal) :
    BracketingCover.starDiscrepancy x ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, hf, hlt⟩ := koksma_hlawka_sharp hn hd x hε
  have hbound := hC f (by rw [hf]; exact ENNReal.one_ne_top)
  rw [hf, ENNReal.toReal_one, mul_one] at hbound
  linarith

end Sharpness

end NumberTheory.Discrepancy
