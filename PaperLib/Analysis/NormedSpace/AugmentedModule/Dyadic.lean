module

public import PaperLib.Analysis.NormedSpace.AugmentedModule.Juxtaposition
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Dyadic Subdivision Cubes and Density of Step Functions in `Lp`

This module constructs the multi-scale dyadic subdivision hierarchy on `I.Cube n` for a
`SubdivisionMeasureSpace` `I`, defines the recursive step-function submodules
$E_u \subseteq L^p(\mu^n; \mathbb{K})$ and elementary simple submodule
$\mathbf{S}(\mathbb{I}^n) = \bigcup_{u \in \mathbb{N}} E_u$, and proves that
$\mathbf{S}(\mathbb{I}^n)$ is dense in $L^p(\mu^n; \mathbb{K})$ for any
nontrivially normed field `𝕜` and any `1 ≤ p < ∞`.

## Main declarations

* `MeasureTheory.SubdivisionMeasureSpace.dyadicIntervalMap`,
  `MeasureTheory.SubdivisionMeasureSpace.dyadicCubeMap`,
  `MeasureTheory.SubdivisionMeasureSpace.dyadicCubeSet`: recursive dyadic subdivision maps and
  subcubes of depth `u` on `I.Cube n`.
* `MeasureTheory.SubdivisionMeasureSpace.stepSubmodule`,
  `MeasureTheory.SubdivisionMeasureSpace.elemSimpleSubmodule`: the increasing tower of step
  function submodules $E_u \subseteq E_{u+1}$ and their union $\mathbf{S}(\mathbb{I}^n)$.
* `MeasureTheory.SubdivisionMeasureSpace.denseRange_elemSimpleSubmodule`: density of
  `elemSimpleSubmodule` in `Lp 𝕜 p (I.cubeMeasure n)` for any `NontriviallyNormedField 𝕜`
  and `1 ≤ p < ∞`.

## References

* Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, Yucheng Wang, *Normed modules and The Stieltjes
  integrations of functions defined on finite-dimensional algebras*, arXiv:2406.00161 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

namespace SubdivisionMeasureSpace

section DyadicMaps

/-- One-dimensional half-interval map: `leftSelfMap` for `false` and `rightSelfMap` for `true`. -/
@[expose] def halfSelfMap (I : SubdivisionMeasureSpace) (b : Bool) :
    Icc I.leftEnd I.rightEnd → Icc I.leftEnd I.rightEnd :=
  if b then I.rightSelfMap else I.leftSelfMap

@[simp]
theorem halfSelfMap_false (I : SubdivisionMeasureSpace) :
    I.halfSelfMap false = I.leftSelfMap := rfl

@[simp]
theorem halfSelfMap_true (I : SubdivisionMeasureSpace) :
    I.halfSelfMap true = I.rightSelfMap := rfl

theorem continuous_halfSelfMap (I : SubdivisionMeasureSpace) (b : Bool) :
    Continuous (I.halfSelfMap b) := by
  cases b
  · exact I.continuous_leftSelfMap
  · exact I.continuous_rightSelfMap

theorem injective_halfSelfMap (I : SubdivisionMeasureSpace) (b : Bool) :
    Function.Injective (I.halfSelfMap b) := by
  cases b
  · exact I.injective_leftSelfMap
  · exact I.injective_rightSelfMap

theorem measurableEmbedding_halfSelfMap (I : SubdivisionMeasureSpace) (b : Bool) :
    MeasurableEmbedding (I.halfSelfMap b) := by
  cases b
  · exact I.measurableEmbedding_leftSelfMap
  · exact I.measurableEmbedding_rightSelfMap

theorem monotone_halfSelfMap (I : SubdivisionMeasureSpace) (b : Bool) :
    Monotone (I.halfSelfMap b) := by
  intro x y hxy
  cases b
  · exact I.κLeft.monotone hxy
  · exact I.κRight.monotone hxy

theorem comap_halfSelfMap (I : SubdivisionMeasureSpace) (b : Bool) :
    Measure.comap (I.halfSelfMap b) I.measure = ENNReal.ofReal (I.subWeight b) • I.measure := by
  cases b
  · exact I.comap_leftSelfMap
  · exact I.comap_rightSelfMap

/-- Recursive depth-`u` dyadic interval map `[c, d] → [c, d]` indexed by `σ : Fin u → Bool`. -/
@[expose] def dyadicIntervalMap (I : SubdivisionMeasureSpace) :
    ∀ {u : ℕ}, (Fin u → Bool) → Icc I.leftEnd I.rightEnd → Icc I.leftEnd I.rightEnd
  | 0, _ => id
  | _ + 1, σ => fun x ↦ I.halfSelfMap (σ 0) (I.dyadicIntervalMap (Fin.tail σ) x)

@[simp]
theorem dyadicIntervalMap_zero (I : SubdivisionMeasureSpace) (σ : Fin 0 → Bool) :
    I.dyadicIntervalMap σ = id := rfl

@[simp]
theorem dyadicIntervalMap_succ (I : SubdivisionMeasureSpace) {u : ℕ} (σ : Fin (u + 1) → Bool)
    (x : Icc I.leftEnd I.rightEnd) :
    I.dyadicIntervalMap σ x = I.halfSelfMap (σ 0) (I.dyadicIntervalMap (Fin.tail σ) x) := rfl

theorem dyadicIntervalMap_cons (I : SubdivisionMeasureSpace) {u : ℕ} (b : Bool)
    (σ : Fin u → Bool) (x : Icc I.leftEnd I.rightEnd) :
    I.dyadicIntervalMap (Fin.cons b σ) x = I.halfSelfMap b (I.dyadicIntervalMap σ x) := by
  simp

theorem dyadicIntervalMap_snoc (I : SubdivisionMeasureSpace) {u : ℕ} (σ : Fin u → Bool)
    (b : Bool) (x : Icc I.leftEnd I.rightEnd) :
    I.dyadicIntervalMap (Fin.snoc σ b) x = I.dyadicIntervalMap σ (I.halfSelfMap b x) := by
  induction u with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ Bool) σ b 0 = b := by
      simp [Fin.snoc]
    simp [h0]
  | succ u ih =>
    have h0 : Fin.snoc (α := fun _ ↦ Bool) σ b 0 = σ 0 := by
      simp [Fin.snoc]
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Bool) σ b) =
        Fin.snoc (α := fun _ ↦ Bool) (Fin.tail σ) b := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [Fin.tail]
      | cast k =>
        dsimp only [Fin.tail]
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [dyadicIntervalMap_succ, h0, htail, ih, dyadicIntervalMap_succ]

theorem continuous_dyadicIntervalMap (I : SubdivisionMeasureSpace) {u : ℕ} (σ : Fin u → Bool) :
    Continuous (I.dyadicIntervalMap σ) := by
  induction u with
  | zero => exact continuous_id
  | succ u ih => exact (I.continuous_halfSelfMap (σ 0)).comp (ih (Fin.tail σ))

theorem monotone_dyadicIntervalMap (I : SubdivisionMeasureSpace) {u : ℕ} (σ : Fin u → Bool) :
    Monotone (I.dyadicIntervalMap σ) := by
  induction u with
  | zero => exact monotone_id
  | succ u ih => exact (I.monotone_halfSelfMap (σ 0)).comp (ih (Fin.tail σ))

theorem measurableEmbedding_dyadicIntervalMap (I : SubdivisionMeasureSpace) {u : ℕ}
    (σ : Fin u → Bool) :
    MeasurableEmbedding (I.dyadicIntervalMap σ) := by
  induction u with
  | zero => exact MeasurableEmbedding.id
  | succ u ih => exact (I.measurableEmbedding_halfSelfMap (σ 0)).comp (ih (Fin.tail σ))

theorem range_dyadicIntervalMap_eq_Icc (I : SubdivisionMeasureSpace) {u : ℕ}
    (σ : Fin u → Bool) :
    range (I.dyadicIntervalMap σ) =
      Icc (I.dyadicIntervalMap σ ⟨I.leftEnd, le_rfl, I.left_lt_right.le⟩)
        (I.dyadicIntervalMap σ ⟨I.rightEnd, I.left_lt_right.le, le_rfl⟩) := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    have hmono := I.monotone_dyadicIntervalMap σ
    exact ⟨hmono x.property.1, hmono x.property.2⟩
  · rintro y ⟨hyL, hyR⟩
    let g : ℝ → ℝ := fun t ↦
      (I.dyadicIntervalMap σ (Set.projIcc I.leftEnd I.rightEnd I.left_lt_right.le t) : ℝ)
    have hg_cont : Continuous g :=
      continuous_subtypeVal.comp
        ((I.continuous_dyadicIntervalMap σ).comp continuous_projIcc)
    have hy_mem : (y : ℝ) ∈ Icc (g I.leftEnd) (g I.rightEnd) := by
      simp only [g, Set.projIcc_left, Set.projIcc_right]
      exact ⟨hyL, hyR⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc I.left_lt_right.le hg_cont.continuousOn hy_mem
    exact ⟨Set.projIcc I.leftEnd I.rightEnd I.left_lt_right.le t, Subtype.ext ht⟩

theorem measure_range_dyadicIntervalMap (I : SubdivisionMeasureSpace) {u : ℕ}
    (σ : Fin u → Bool) :
    I.measure (range (I.dyadicIntervalMap σ)) =
      (∏ k : Fin u, ENNReal.ofReal (I.subWeight (σ k))) * I.measure univ := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hrange : range (I.dyadicIntervalMap σ) =
        I.halfSelfMap (σ 0) '' range (I.dyadicIntervalMap (Fin.tail σ)) :=
      Set.range_comp (I.halfSelfMap (σ 0)) (I.dyadicIntervalMap (Fin.tail σ))
    rw [hrange, ← (I.measurableEmbedding_halfSelfMap (σ 0)).comap_apply I.measure _,
      I.comap_halfSelfMap, smul_apply, smul_eq_mul, ih (Fin.tail σ), Fin.prod_univ_succ, mul_assoc]
    rfl

theorem exists_dyadicInterval_seq (I : SubdivisionMeasureSpace)
    (x : Icc I.leftEnd I.rightEnd) :
    ∃ s : ℕ → Bool,
      (∀ u : ℕ, x ∈ range (I.dyadicIntervalMap (fun k : Fin u ↦ s k))) ∧
      (∀ {V : Set (Icc I.leftEnd I.rightEnd)}, IsOpen V → x ∈ V →
        ∃ u₀ : ℕ, range (I.dyadicIntervalMap (fun k : Fin u₀ ↦ s k)) ⊆ V) := by
  have hstep : ∀ (u : ℕ) (σ : Fin u → Bool),
      x ∈ range (I.dyadicIntervalMap σ) →
      ∃ b : Bool, x ∈ range (I.dyadicIntervalMap (Fin.snoc σ b)) := by
    rintro u σ ⟨y, rfl⟩
    by_cases hy : y ≤ I.splitPtMem
    · have hyL : y ∈ range I.leftSelfMap := by
        rw [I.range_leftSelfMap]
        exact hy
      rcases hyL with ⟨z, hz⟩
      refine ⟨false, z, ?_⟩
      rw [I.dyadicIntervalMap_snoc, halfSelfMap_false, hz]
    · have hyR : y ∈ range I.rightSelfMap := by
        rw [I.range_rightSelfMap]
        exact (not_le.mp hy).le
      rcases hyR with ⟨z, hz⟩
      refine ⟨true, z, ?_⟩
      rw [I.dyadicIntervalMap_snoc, halfSelfMap_true, hz]
  let chooseStep : ∀ {u : ℕ}, {σ : Fin u → Bool // x ∈ range (I.dyadicIntervalMap σ)} →
      {σ : Fin (u + 1) → Bool // x ∈ range (I.dyadicIntervalMap σ)} :=
    fun {u} ⟨σ, hx⟩ ↦
      ⟨Fin.snoc σ (Classical.choose (hstep u σ hx)), Classical.choose_spec (hstep u σ hx)⟩
  let dyadicSeq : ∀ u : ℕ, {σ : Fin u → Bool // x ∈ range (I.dyadicIntervalMap σ)} :=
    @Nat.rec (fun u ↦ {σ : Fin u → Bool // x ∈ range (I.dyadicIntervalMap σ)})
      ⟨fun i ↦ i.elim0, ⟨x, rfl⟩⟩
      fun _ p ↦ chooseStep p
  let s : ℕ → Bool := fun u ↦ (dyadicSeq (u + 1)).val ⟨u, Nat.lt_succ_self u⟩
  have hseq : ∀ u : ℕ, (fun k : Fin u ↦ s k) = (dyadicSeq u).val := by
    intro u
    induction u with
    | zero =>
      ext i
      exact i.elim0
    | succ u ih =>
      have hsnoc : (dyadicSeq (u + 1)).val =
          Fin.snoc (α := fun _ ↦ Bool) (dyadicSeq u).val (s u) := by
        ext k
        simp only [dyadicSeq, chooseStep, s, Fin.snoc]
        split_ifs <;> first | rfl | omega
      rw [hsnoc]
      ext k
      cases k using Fin.lastCases with
      | last => simp [s]
      | cast j => simp [Fin.snoc_castSucc, ← ih]
  have hx_mem : ∀ u : ℕ, x ∈ range (I.dyadicIntervalMap (fun k : Fin u ↦ s k)) := fun u ↦ by
    rw [hseq u]
    exact (dyadicSeq u).property
  let a : ℕ → Icc I.leftEnd I.rightEnd := fun u ↦
    I.dyadicIntervalMap (fun k : Fin u ↦ s k) ⟨I.leftEnd, le_rfl, I.left_lt_right.le⟩
  let b : ℕ → Icc I.leftEnd I.rightEnd := fun u ↦
    I.dyadicIntervalMap (fun k : Fin u ↦ s k) ⟨I.rightEnd, I.left_lt_right.le, le_rfl⟩
  have hrange_eq : ∀ u : ℕ,
      range (I.dyadicIntervalMap (fun k : Fin u ↦ s k)) = Icc (a u) (b u) :=
    fun u ↦ I.range_dyadicIntervalMap_eq_Icc (fun k : Fin u ↦ s k)
  have hsub_succ : ∀ u : ℕ,
      range (I.dyadicIntervalMap (fun k : Fin (u + 1) ↦ s k)) ⊆
        range (I.dyadicIntervalMap (fun k : Fin u ↦ s k)) := by
    intro u
    have hsnoc : (fun k : Fin (u + 1) ↦ s k) = Fin.snoc (fun k : Fin u ↦ s k) (s u) := by
      ext k
      cases k using Fin.lastCases with
      | last => simp
      | cast j => simp [Fin.snoc_castSucc]
    rw [hsnoc]
    rintro _ ⟨y, rfl⟩
    rw [I.dyadicIntervalMap_snoc]
    exact mem_range_self _
  have ha_mono : Monotone (fun u ↦ (a u : ℝ)) := by
    refine monotone_nat_of_le_succ fun u ↦ ?_
    have ha_mem : a (u + 1) ∈ Icc (a u) (b u) := by
      rw [← hrange_eq u]
      exact hsub_succ u (mem_range_self _)
    exact ha_mem.1
  have hb_anti : Antitone (fun u ↦ (b u : ℝ)) := by
    refine antitone_nat_of_succ_le fun u ↦ ?_
    have hb_mem : b (u + 1) ∈ Icc (a u) (b u) := by
      rw [← hrange_eq u]
      exact hsub_succ u (mem_range_self _)
    exact hb_mem.2
  have ha_le_x : ∀ u : ℕ, (a u : ℝ) ≤ (x : ℝ) := fun u ↦ by
    have hxIcc : x ∈ Icc (a u) (b u) := by
      rw [← hrange_eq u]
      exact hx_mem u
    exact hxIcc.1
  have hx_le_b : ∀ u : ℕ, (x : ℝ) ≤ (b u : ℝ) := fun u ↦ by
    have hxIcc : x ∈ Icc (a u) (b u) := by
      rw [← hrange_eq u]
      exact hx_mem u
    exact hxIcc.2
  let a_lim : ℝ := ⨆ u : ℕ, (a u : ℝ)
  let b_lim : ℝ := ⨅ u : ℕ, (b u : ℝ)
  have ha_bdd : BddAbove (range fun u ↦ (a u : ℝ)) :=
    ⟨(x : ℝ), by rintro _ ⟨u, rfl⟩; exact ha_le_x u⟩
  have hb_bdd : BddBelow (range fun u ↦ (b u : ℝ)) :=
    ⟨(x : ℝ), by rintro _ ⟨u, rfl⟩; exact hx_le_b u⟩
  have ha_lim_le : a_lim ≤ (x : ℝ) := ciSup_le ha_le_x
  have hx_le_b_lim : (x : ℝ) ≤ b_lim := le_ciInf hx_le_b
  have hab_lim : a_lim = b_lim := by
    by_contra hne
    have hlt : a_lim < b_lim := lt_of_le_of_ne (ha_lim_le.trans hx_le_b_lim) hne
    let W : Set (Icc I.leftEnd I.rightEnd) := Subtype.val ⁻¹' Ioo a_lim b_lim
    have hW_open : IsOpen W := isOpen_Ioo.preimage continuous_subtypeVal
    have ha0 : I.leftEnd ≤ a_lim := le_trans (a 0).property.1 (le_ciSup ha_bdd 0)
    have hb0 : b_lim ≤ I.rightEnd := le_trans (ciInf_le hb_bdd 0) (b 0).property.2
    let mid : Icc I.leftEnd I.rightEnd :=
      ⟨(a_lim + b_lim) / 2, by linarith, by linarith⟩
    have hmid : mid ∈ W := by
      dsimp only [mid]
      simp only [W, mem_preimage, mem_Ioo]
      constructor <;> linarith
    have hW_pos : 0 < I.measure W := hW_open.measure_pos I.measure ⟨mid, hmid⟩
    have hW_sub : ∀ u : ℕ, W ⊆ range (I.dyadicIntervalMap (fun k : Fin u ↦ s k)) := by
      intro u z hz
      rw [hrange_eq u]
      simp only [W, mem_preimage, mem_Ioo] at hz
      exact ⟨(le_ciSup ha_bdd u).trans hz.1.le, hz.2.le.trans (ciInf_le hb_bdd u)⟩
    let q : ℝ := max I.weightLeft I.weightRight
    have hq_lt_one : q < 1 := by
      rw [max_lt_iff]
      exact ⟨I.subWeight_lt_one false, I.subWeight_lt_one true⟩
    have hmeas_le : ∀ u : ℕ,
        I.measure W ≤ (ENNReal.ofReal q) ^ u * I.measure univ := by
      intro u
      refine (measure_mono (hW_sub u)).trans ?_
      rw [I.measure_range_dyadicIntervalMap (fun k : Fin u ↦ s k)]
      gcongr
      calc
        ∏ k : Fin u, ENNReal.ofReal (I.subWeight (s k))
            ≤ ∏ _k : Fin u, ENNReal.ofReal q := by
              refine Finset.prod_le_prod fun k _ ↦ ENNReal.ofReal_le_ofReal ?_
              cases s k
              · exact le_max_left _ _
              · exact le_max_right _ _
        _ = (ENNReal.ofReal q) ^ u := by simp
    have htend : Tendsto (fun u : ℕ ↦ (ENNReal.ofReal q) ^ u * I.measure univ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℕ ↦ (ENNReal.ofReal q) ^ u) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hq_lt_one)
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top I.measure univ))
    have hW_le_zero : I.measure W ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall hmeas_le)
    exact hW_pos.not_ge hW_le_zero
  refine ⟨s, hx_mem, fun {V} hV hxV ↦ ?_⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  have ha_tend : Tendsto (fun u : ℕ ↦ (a u : ℝ)) atTop (𝓝 (x : ℝ)) := by
    have hx_eq : (x : ℝ) = a_lim := le_antisymm (hab_lim ▸ hx_le_b_lim) ha_lim_le
    rw [hx_eq]
    exact tendsto_atTop_ciSup ha_mono ha_bdd
  have hb_tend : Tendsto (fun u : ℕ ↦ (b u : ℝ)) atTop (𝓝 (x : ℝ)) := by
    have hx_eq : (x : ℝ) = b_lim := le_antisymm hx_le_b_lim (hab_lim ▸ ha_lim_le)
    rw [hx_eq]
    exact tendsto_atTop_ciInf hb_anti hb_bdd
  obtain ⟨u₁, hu₁⟩ := Metric.tendsto_atTop.mp ha_tend ε hε_pos
  obtain ⟨u₂, hu₂⟩ := Metric.tendsto_atTop.mp hb_tend ε hε_pos
  let u₀ := max u₁ u₂
  refine ⟨u₀, fun z hz ↦ hball ?_⟩
  rw [hrange_eq u₀] at hz
  have hz1 : (a u₀ : ℝ) ≤ (z : ℝ) := hz.1
  have hz2 : (z : ℝ) ≤ (b u₀ : ℝ) := hz.2
  have ha_dist : dist ((a u₀ : ℝ)) (x : ℝ) < ε := hu₁ u₀ (le_max_left u₁ u₂)
  have hb_dist : dist ((b u₀ : ℝ)) (x : ℝ) < ε := hu₂ u₀ (le_max_right u₁ u₂)
  rw [Real.dist_eq, abs_sub_lt_iff] at ha_dist hb_dist
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Depth-`u` dyadic subcube map `I.Cube n → I.Cube n` indexed by
`α : Fin u → (Fin n → Bool)`. -/
@[expose] def dyadicCubeMap (I : SubdivisionMeasureSpace) {n : ℕ} :
    ∀ {u : ℕ}, (Fin u → (Fin n → Bool)) → I.Cube n → I.Cube n
  | 0, _ => id
  | _ + 1, α => fun x ↦ I.subcubeMap (α 0) (I.dyadicCubeMap (Fin.tail α) x)

/-- Depth-`u` dyadic subcube of `I.Cube n` indexed by `α : Fin u → (Fin n → Bool)`. -/
@[expose] def dyadicCubeSet (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin u → (Fin n → Bool)) : Set (I.Cube n) :=
  range (I.dyadicCubeMap α)

@[simp]
theorem dyadicCubeMap_zero (I : SubdivisionMeasureSpace) {n : ℕ}
    (α : Fin 0 → (Fin n → Bool)) :
    I.dyadicCubeMap α = id := rfl

@[simp]
theorem dyadicCubeMap_succ (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin (u + 1) → (Fin n → Bool)) (x : I.Cube n) :
    I.dyadicCubeMap α x = I.subcubeMap (α 0) (I.dyadicCubeMap (Fin.tail α) x) := rfl

theorem dyadicCubeMap_cons (I : SubdivisionMeasureSpace) {n u : ℕ} (δ : Fin n → Bool)
    (α : Fin u → (Fin n → Bool)) (x : I.Cube n) :
    I.dyadicCubeMap (Fin.cons δ α) x = I.subcubeMap δ (I.dyadicCubeMap α x) := by
  simp

theorem dyadicCubeMap_snoc (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin u → (Fin n → Bool)) (δ : Fin n → Bool) (x : I.Cube n) :
    I.dyadicCubeMap (Fin.snoc α δ) x = I.dyadicCubeMap α (I.subcubeMap δ x) := by
  induction u with
  | zero =>
    have h0 : Fin.snoc (α := fun _ ↦ Fin n → Bool) α δ 0 = δ := by
      simp [Fin.snoc]
    simp [h0]
  | succ u ih =>
    have h0 : Fin.snoc (α := fun _ ↦ Fin n → Bool) α δ 0 = α 0 := by
      simp [Fin.snoc]
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin n → Bool) α δ) =
        Fin.snoc (α := fun _ ↦ Fin n → Bool) (Fin.tail α) δ := by
      ext j i
      cases j using Fin.lastCases with
      | last => simp [Fin.tail]
      | cast k =>
        dsimp only [Fin.tail]
        rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    rw [dyadicCubeMap_succ, h0, htail, ih, dyadicCubeMap_succ]

theorem dyadicCubeSet_succ (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin (u + 1) → (Fin n → Bool)) :
    I.dyadicCubeSet α = I.subcubeMap (α 0) '' I.dyadicCubeSet (Fin.tail α) :=
  Set.range_comp (I.subcubeMap (α 0)) (I.dyadicCubeMap (Fin.tail α))

theorem dyadicCubeSet_subset_subcubeSet (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin (u + 1) → (Fin n → Bool)) :
    I.dyadicCubeSet α ⊆ I.subcubeSet (α 0) := by
  rw [dyadicCubeSet_succ, ← I.range_subcubeMap (α 0)]
  exact image_subset_range _ _

theorem dyadicCubeMap_apply_coord (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin u → (Fin n → Bool)) (x : I.Cube n) (i : Fin n) :
    I.dyadicCubeMap α x i = I.dyadicIntervalMap (fun k ↦ α k i) (x i) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have htail : (fun k ↦ Fin.tail α k i) = Fin.tail (fun k ↦ α k i) := rfl
    rw [dyadicCubeMap_succ, dyadicIntervalMap_succ, ← htail, ← ih (Fin.tail α)]
    cases h : α 0 i <;> simp [subcubeMap_apply, halfSelfMap, h]

theorem dyadicCubeSet_eq_pi (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin u → (Fin n → Bool)) :
    I.dyadicCubeSet α =
      Set.univ.pi fun i : Fin n ↦ range (I.dyadicIntervalMap fun k ↦ α k i) := by
  ext y
  simp only [dyadicCubeSet, mem_range, mem_univ_pi]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, (I.dyadicCubeMap_apply_coord α x i).symm⟩
  · intro hy
    choose x hx using hy
    refine ⟨x, funext fun i ↦ ?_⟩
    rw [I.dyadicCubeMap_apply_coord α x i, hx i]

theorem measurableEmbedding_dyadicCubeMap (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin u → (Fin n → Bool)) :
    MeasurableEmbedding (I.dyadicCubeMap α) := by
  induction u with
  | zero => exact MeasurableEmbedding.id
  | succ u ih => exact (I.measurableEmbedding_subcubeMap (α 0)).comp (ih (Fin.tail α))

@[simp]
theorem measurableSet_dyadicCubeSet (I : SubdivisionMeasureSpace) {n u : ℕ}
    (α : Fin u → (Fin n → Bool)) :
    MeasurableSet (I.dyadicCubeSet α) :=
  (I.measurableEmbedding_dyadicCubeMap α).measurableSet_range

theorem cubeMeasure_dyadicCubeSet_inter_eq_zero (I : SubdivisionMeasureSpace) {n u : ℕ}
    {α₁ α₂ : Fin u → (Fin n → Bool)} (hne : α₁ ≠ α₂) :
    I.cubeMeasure n (I.dyadicCubeSet α₁ ∩ I.dyadicCubeSet α₂) = 0 := by
  induction u with
  | zero =>
    exact False.elim (hne (Subsingleton.elim α₁ α₂))
  | succ u ih =>
    by_cases h0 : α₁ 0 = α₂ 0
    · have htail : Fin.tail α₁ ≠ Fin.tail α₂ := by
        intro heq
        apply hne
        ext k i
        cases k using Fin.cases with
        | zero => exact congrFun h0 i
        | succ j => exact congrFun (congrFun heq j) i
      have hinter : I.dyadicCubeSet α₁ ∩ I.dyadicCubeSet α₂ =
          I.subcubeMap (α₁ 0) ''
            (I.dyadicCubeSet (Fin.tail α₁) ∩ I.dyadicCubeSet (Fin.tail α₂)) := by
        ext y
        simp only [dyadicCubeSet, mem_inter_iff, mem_range, mem_image, dyadicCubeMap_succ]
        constructor
        · rintro ⟨⟨x₁, rfl⟩, ⟨x₂, hx₂⟩⟩
          rw [← h0] at hx₂
          have heq := I.injective_subcubeMap (α₁ 0) hx₂.symm
          exact ⟨I.dyadicCubeMap (Fin.tail α₁) x₁, ⟨⟨x₁, rfl⟩, ⟨x₂, heq.symm⟩⟩, rfl⟩
        · rintro ⟨z, ⟨⟨x₁, rfl⟩, ⟨x₂, hx₂⟩⟩, rfl⟩
          exact ⟨⟨x₁, rfl⟩, ⟨x₂, by rw [← h0, hx₂]⟩⟩
      rw [hinter, ← (I.measurableEmbedding_subcubeMap (α₁ 0)).comap_apply (I.cubeMeasure n) _,
        I.comap_subcubeMap, smul_apply, smul_eq_mul, ih htail, mul_zero]
    · have hsub : I.dyadicCubeSet α₁ ∩ I.dyadicCubeSet α₂ ⊆ (I.interiorCube n)ᶜ := by
        rintro y ⟨hy1, hy2⟩ hyInt
        exact Set.disjoint_left.mp (I.disjoint_subcubeSet_inter_interiorCube h0)
          ⟨I.dyadicCubeSet_subset_subcubeSet α₁ hy1, hyInt⟩
          ⟨I.dyadicCubeSet_subset_subcubeSet α₂ hy2, hyInt⟩
      exact measure_mono_null hsub (I.cubeMeasure_compl_interiorCube n)

/-- All depth-`v` dyadic indices extending a given depth-`u` index `α` (`u ≤ v`). -/
def extendCubeIndex {n u v : ℕ} (huv : u ≤ v) (α : Fin u → (Fin n → Bool)) :
    Finset (Fin v → (Fin n → Bool)) :=
  Finset.univ.filter fun β ↦ (fun k : Fin u ↦ β (Fin.castLE huv k)) = α

theorem dyadicCubeSet_eq_biUnion_extendCubeIndex (I : SubdivisionMeasureSpace)
    {n u v : ℕ} (huv : u ≤ v) (α : Fin u → (Fin n → Bool)) :
    I.dyadicCubeSet α =
      ⋃ β ∈ extendCubeIndex huv α, I.dyadicCubeSet β := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := Nat.le_zero.mp huv
    ext y
    simp [extendCubeIndex, Subsingleton.elim _ α]
  | succ v ih =>
    rcases Nat.eq_or_lt_of_le huv with rfl | hlt
    · ext y
      simp only [extendCubeIndex, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion,
        exists_prop]
      constructor
      · intro hy
        exact ⟨α, by ext k; rfl, hy⟩
      · rintro ⟨β, hβ, hy⟩
        obtain rfl : β = α := by
          ext k i
          exact congrFun (congrFun hβ k) i
        exact hy
    · have huv' : u ≤ v := Nat.lt_succ_iff.mp hlt
      have ihv := ih huv'
      have hstep : ∀ γ : Fin v → (Fin n → Bool),
          I.dyadicCubeSet γ = ⋃ δ : Fin n → Bool, I.dyadicCubeSet (Fin.snoc γ δ) := by
        intro γ
        ext y
        simp only [dyadicCubeSet, mem_range, mem_iUnion, dyadicCubeMap_snoc]
        constructor
        · rintro ⟨x, rfl⟩
          have hx : x ∈ ⋃ δ : Fin n → Bool, I.subcubeSet δ := by
            rw [I.union_subcubeSet n]
            exact mem_univ x
          rcases mem_iUnion.mp hx with ⟨δ, hδ⟩
          rw [← I.range_subcubeMap δ] at hδ
          rcases hδ with ⟨z, rfl⟩
          exact ⟨δ, z, rfl⟩
        · rintro ⟨δ, z, rfl⟩
          exact ⟨I.subcubeMap δ z, rfl⟩
      rw [ihv]
      ext y
      simp only [mem_iUnion, exists_prop, extendCubeIndex, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨γ, hγ, hy⟩
        rw [hstep γ, mem_iUnion] at hy
        rcases hy with ⟨δ, hyδ⟩
        refine ⟨Fin.snoc γ δ, ?_, hyδ⟩
        ext k i
        have hk : (Fin.castLE huv k : Fin (v + 1)) = (Fin.castLE huv' k).castSucc := rfl
        rw [hk, Fin.snoc_castSucc]
        exact congrFun (congrFun hγ k) i
      · rintro ⟨β, hβ, hy⟩
        refine ⟨Fin.init β, ?_, ?_⟩
        · ext k i
          have hk : (Fin.castLE huv k : Fin (v + 1)) = (Fin.castLE huv' k).castSucc := rfl
          change β (Fin.castLE huv' k).castSucc i = α k i
          rw [← hk]
          exact congrFun (congrFun hβ k) i
        · rw [hstep (Fin.init β), mem_iUnion]
          refine ⟨β ⟨v, Nat.lt_succ_self v⟩, ?_⟩
          have hsnoc : Fin.snoc (Fin.init β) (β ⟨v, Nat.lt_succ_self v⟩) = β :=
            Fin.snoc_init_self β
          rwa [hsnoc]

theorem exists_dyadicCube_subset_open (I : SubdivisionMeasureSpace) {n : ℕ}
    (y : I.Cube n) {U : Set (I.Cube n)} (hU : IsOpen U) (hyU : y ∈ U) :
    ∃ (u : ℕ) (α : Fin u → (Fin n → Bool)),
      y ∈ I.dyadicCubeSet α ∧ I.dyadicCubeSet α ⊆ U := by
  have hy_nhds : U ∈ 𝓝 y := hU.mem_nhds hyU
  rw [nhds_pi, Filter.mem_pi] at hy_nhds
  obtain ⟨S, _, V, hV_nhds, hVU⟩ := hy_nhds
  choose W hW_sub hW_open hyW using fun i : Fin n ↦ _root_.mem_nhds_iff.mp (hV_nhds i)
  choose s hs_mem hs_sub using fun i : Fin n ↦ I.exists_dyadicInterval_seq (y i)
  choose u_coord hu_coord using fun i : Fin n ↦ hs_sub i (hW_open i) (hyW i)
  let u : ℕ := Finset.univ.sup u_coord
  let α : Fin u → (Fin n → Bool) := fun k i ↦ s i k.val
  refine ⟨u, α, ?_, ?_⟩
  · rw [I.dyadicCubeSet_eq_pi α, mem_univ_pi]
    intro i
    exact hs_mem i u
  · intro z hz
    rw [I.dyadicCubeSet_eq_pi α, mem_univ_pi] at hz
    refine hVU fun i _ ↦ ?_
    have hui : u_coord i ≤ u := Finset.le_sup (Finset.mem_univ i)
    obtain ⟨w, hw⟩ := hz i
    have hsub : ∀ {a b : ℕ} (hab : a ≤ b) (w : Icc I.leftEnd I.rightEnd),
        I.dyadicIntervalMap (fun k : Fin b ↦ s i k.val) w ∈
          range (I.dyadicIntervalMap (fun k : Fin a ↦ s i k.val)) := by
      intro a b hab
      induction hab with
      | refl => intro w; exact mem_range_self w
      | @step m hm ih =>
        intro w
        have hsnoc : (fun k : Fin (m + 1) ↦ s i k.val) =
            Fin.snoc (fun k : Fin m ↦ s i k.val) (s i m) := by
          ext k
          cases k using Fin.lastCases with
          | last => simp
          | cast j => simp [Fin.snoc_castSucc]
        rw [hsnoc, I.dyadicIntervalMap_snoc]
        exact ih (I.halfSelfMap (s i m) w)
    exact hW_sub i (hu_coord i (hw ▸ hsub hui w))

theorem open_nonempty_eq_countable_iUnion_dyadicCube (I : SubdivisionMeasureSpace) {n : ℕ}
    {U : Set (I.Cube n)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (u : ℕ → ℕ) (α : ∀ m : ℕ, Fin (u m) → (Fin n → Bool)),
      (∀ m : ℕ, I.dyadicCubeSet (α m) ⊆ U) ∧
      (U = ⋃ m : ℕ, I.dyadicCubeSet (α m)) := by
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨u₀, α₀, _, hsub₀⟩ := I.exists_dyadicCube_subset_open y₀ hU hy₀
  let P : Type := {p : Σ u : ℕ, (Fin u → (Fin n → Bool)) // I.dyadicCubeSet p.2 ⊆ U}
  have : Nonempty P := ⟨⟨⟨u₀, α₀⟩, hsub₀⟩⟩
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable P)
  refine ⟨fun m ↦ (f m).val.1, fun m ↦ (f m).val.2, fun m ↦ (f m).property, ?_⟩
  apply Subset.antisymm
  · intro y hyU
    obtain ⟨u, α, hyα, hsub⟩ := I.exists_dyadicCube_subset_open y hU hyU
    obtain ⟨m, hm⟩ := hf ⟨⟨u, α⟩, hsub⟩
    rw [mem_iUnion]
    refine ⟨m, ?_⟩
    have hm1 : (f m).val = ⟨u, α⟩ := congrArg Subtype.val hm
    have hset : I.dyadicCubeSet (f m).val.2 = I.dyadicCubeSet α := by
      rw [hm1]
    rwa [hset]
  · exact iUnion_subset fun m ↦ (f m).property

end DyadicMaps

section StepSubmodules

/-- Level-`u` step function submodule $E_u \subseteq L^p(\mu^n; \mathbb{K})$, defined recursively
by $E_0 = \mathrm{span}_{\mathbb{K}}\{\mathbf{1}_{\mathbb{I}^n}\}$ and $E_{u+1}$ as the image of
$E_u^{2^n}$ under `I.juxtaposeLp`. -/
@[expose] noncomputable def stepSubmodule (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ℕ → Submodule 𝕜 (Lp 𝕜 p (I.cubeMeasure n))
  | 0 => Submodule.span 𝕜 {Lp.const p (I.cubeMeasure n) (1 : 𝕜)}
  | u + 1 =>
    Submodule.map
      (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp).toLinearMap
      (Submodule.pi (univ : Set (Fin n → Bool)) fun _ : Fin n → Bool ↦
        I.stepSubmodule n 𝕜 p hp u)

@[simp]
theorem stepSubmodule_zero (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    I.stepSubmodule n 𝕜 p hp 0 =
      Submodule.span 𝕜 {Lp.const p (I.cubeMeasure n) (1 : 𝕜)} := rfl

@[simp]
theorem stepSubmodule_succ (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : ℕ) :
    I.stepSubmodule n 𝕜 p hp (u + 1) =
      Submodule.map
        (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp).toLinearMap
        (Submodule.pi (univ : Set (Fin n → Bool)) fun _ : Fin n → Bool ↦
          I.stepSubmodule n 𝕜 p hp u) := rfl

theorem mem_stepSubmodule_succ (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℕ}
    {f : Lp 𝕜 p (I.cubeMeasure n)} :
    f ∈ I.stepSubmodule n 𝕜 p hp (u + 1) ↔
      ∃ x : (Fin n → Bool) → Lp 𝕜 p (I.cubeMeasure n),
        (∀ δ : Fin n → Bool, x δ ∈ I.stepSubmodule n 𝕜 p hp u) ∧
          I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp x = f := by
  simp [stepSubmodule_succ, Submodule.mem_map, Submodule.mem_pi]

theorem stepSubmodule_mono (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Monotone (I.stepSubmodule n 𝕜 p hp) := by
  refine monotone_nat_of_le_succ fun u ↦ ?_
  induction u with
  | zero =>
    intro f hf
    rw [stepSubmodule_zero, Submodule.mem_span_singleton] at hf
    rcases hf with ⟨c, rfl⟩
    rw [I.mem_stepSubmodule_succ n 𝕜 p hp]
    refine ⟨fun _ ↦ c • Lp.const p (I.cubeMeasure n) (1 : 𝕜),
      fun _ ↦ Submodule.smul_mem _ c (Submodule.subset_span (mem_singleton _)), ?_⟩
    have hconst : (fun _ : Fin n → Bool ↦ c • Lp.const p (I.cubeMeasure n) (1 : 𝕜)) =
        c • (fun _ : Fin n → Bool ↦ Lp.const p (I.cubeMeasure n) (1 : 𝕜)) := rfl
    rw [hconst, map_smul, I.juxtaposeLp_const (𝕜 := 𝕜)]
  | succ u ih =>
    intro f hf
    rw [I.mem_stepSubmodule_succ n 𝕜 p hp] at hf ⊢
    rcases hf with ⟨x, hx, rfl⟩
    exact ⟨x, fun δ ↦ ih (hx δ), rfl⟩

/-- Elementary simple function submodule
$\mathbf{S}(\mathbb{I}^n) = \bigcup_{u \in \mathbb{N}} E_u \subseteq L^p(\mu^n; \mathbb{K})$. -/
@[expose] noncomputable def elemSimpleSubmodule (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Submodule 𝕜 (Lp 𝕜 p (I.cubeMeasure n)) :=
  ⨆ u : ℕ, I.stepSubmodule n 𝕜 p hp u

theorem mem_elemSimpleSubmodule (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : Lp 𝕜 p (I.cubeMeasure n)} :
    f ∈ I.elemSimpleSubmodule n 𝕜 p hp ↔
      ∃ u : ℕ, f ∈ I.stepSubmodule n 𝕜 p hp u :=
  Submodule.mem_iSup_of_directed (I.stepSubmodule n 𝕜 p hp)
    (I.stepSubmodule_mono n 𝕜 p hp).directed_le

theorem stepSubmodule_le_elemSimpleSubmodule (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : ℕ) :
    I.stepSubmodule n 𝕜 p hp u ≤ I.elemSimpleSubmodule n 𝕜 p hp :=
  le_iSup (I.stepSubmodule n 𝕜 p hp) u

/-- Canonical `Lp` representative of the indicator function of the depth-`u` dyadic subcube
`I.dyadicCubeSet α`. -/
@[expose] noncomputable def dyadicIndicatorLp (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∀ {u : ℕ}, (Fin u → (Fin n → Bool)) → Lp 𝕜 p (I.cubeMeasure n)
  | 0, _ => Lp.const p (I.cubeMeasure n) (1 : 𝕜)
  | _ + 1, α =>
    I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦
      if δ = α 0 then I.dyadicIndicatorLp n 𝕜 p hp (Fin.tail α) else 0

@[simp]
theorem dyadicIndicatorLp_zero (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (α : Fin 0 → (Fin n → Bool)) :
    I.dyadicIndicatorLp n 𝕜 p hp α = Lp.const p (I.cubeMeasure n) (1 : 𝕜) := rfl

@[simp]
theorem dyadicIndicatorLp_succ (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℕ}
    (α : Fin (u + 1) → (Fin n → Bool)) :
    I.dyadicIndicatorLp n 𝕜 p hp α =
      I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦
        if δ = α 0 then I.dyadicIndicatorLp n 𝕜 p hp (Fin.tail α) else 0 := rfl

theorem dyadicIndicatorLp_mem_stepSubmodule (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℕ}
    (α : Fin u → (Fin n → Bool)) :
    I.dyadicIndicatorLp n 𝕜 p hp α ∈ I.stepSubmodule n 𝕜 p hp u := by
  induction u with
  | zero =>
    exact Submodule.subset_span (mem_singleton _)
  | succ u ih =>
    rw [dyadicIndicatorLp, I.mem_stepSubmodule_succ n 𝕜 p hp]
    refine ⟨fun δ ↦ if δ = α 0 then I.dyadicIndicatorLp n 𝕜 p hp (Fin.tail α) else 0,
      fun δ ↦ ?_, rfl⟩
    dsimp only
    split_ifs
    · exact ih (Fin.tail α)
    · exact Submodule.zero_mem _

theorem coeFn_dyadicIndicatorLp (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {u : ℕ}
    (α : Fin u → (Fin n → Bool)) :
    (I.dyadicIndicatorLp n 𝕜 p hp α : I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n]
      (I.dyadicCubeSet α).indicator (fun _ ↦ (1 : 𝕜)) := by
  induction u with
  | zero =>
    have huniv : I.dyadicCubeSet α = univ := by
      ext y
      simp [dyadicCubeSet]
    rw [dyadicIndicatorLp, huniv, indicator_univ]
    exact Lp.coeFn_const (p := p) (μ := I.cubeMeasure n) (c := (1 : 𝕜))
  | succ u ih =>
    rw [dyadicIndicatorLp]
    refine (I.coeFn_juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp _).trans ?_
    have hcoord : ∀ δ : Fin n → Bool,
        ((if δ = α 0 then I.dyadicIndicatorLp n 𝕜 p hp (Fin.tail α) else 0 :
            Lp 𝕜 p (I.cubeMeasure n)) : I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n]
          fun z ↦ if δ = α 0 then
            (I.dyadicCubeSet (Fin.tail α)).indicator (fun _ ↦ (1 : 𝕜)) z else 0 := by
      intro δ
      by_cases hδ : δ = α 0
      · subst hδ
        simpa using ih (Fin.tail α)
      · simp only [hδ, ↓reduceIte]
        exact Lp.coeFn_zero 𝕜 p (I.cubeMeasure n)
    refine (I.juxtaposeFun_ae_eq hcoord).trans ?_
    filter_upwards [I.ae_mem_interiorCube n] with y hyInt
    obtain ⟨δ₀, hyδ₀, huniq⟩ := I.existsUnique_subcubeSet_of_mem_interiorCube hyInt
    rw [I.juxtaposeFun_eq_of_mem_interiorCube _ hyInt hyδ₀]
    by_cases hδ : δ₀ = α 0
    · subst hδ
      have hiff : I.subcubeInv (α 0) y ∈ I.dyadicCubeSet (Fin.tail α) ↔
          y ∈ I.dyadicCubeSet α := by
        rw [dyadicCubeSet_succ]
        constructor
        · intro hy'
          exact ⟨I.subcubeInv (α 0) y, hy', I.subcubeMap_subcubeInv_of_mem (α 0) hyδ₀⟩
        · rintro ⟨z, hz, rfl⟩
          simpa [I.subcubeInv_subcubeMap] using hz
      by_cases hyα : y ∈ I.dyadicCubeSet α
      · have hy' : I.subcubeInv (α 0) y ∈ I.dyadicCubeSet (Fin.tail α) := hiff.mpr hyα
        simp [hyα, hy']
      · have hy' : I.subcubeInv (α 0) y ∉ I.dyadicCubeSet (Fin.tail α) :=
          fun h ↦ hyα (hiff.mp h)
        simp [hyα, hy']
    · have hyα : y ∉ I.dyadicCubeSet α := by
        intro hyα
        have hsub : y ∈ I.subcubeSet (α 0) := I.dyadicCubeSet_subset_subcubeSet α hyα
        exact hδ (huniq (α 0) hsub).symm
      simp [hδ, hyα]

theorem exists_stepSubmodule_ae_eq_biUnion (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) {v : ℕ}
    (S : Finset (Fin v → (Fin n → Bool))) (c : 𝕜) :
    ∃ f ∈ I.stepSubmodule n 𝕜 p hp v,
      (f : I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n]
        (⋃ β ∈ S, I.dyadicCubeSet β).indicator (fun _ ↦ c) := by
  classical
  let f : Lp 𝕜 p (I.cubeMeasure n) := ∑ β ∈ S, c • I.dyadicIndicatorLp n 𝕜 p hp β
  refine ⟨f, Submodule.sum_mem _ fun β _ ↦
    Submodule.smul_mem _ c (I.dyadicIndicatorLp_mem_stepSubmodule n 𝕜 p hp β), ?_⟩
  have hsum_ae : (f : I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n]
      fun y ↦ ∑ β ∈ S, c * (I.dyadicCubeSet β).indicator (fun _ ↦ (1 : 𝕜)) y := by
    have hterm : ∀ β ∈ S,
        ((c • I.dyadicIndicatorLp n 𝕜 p hp β : Lp 𝕜 p (I.cubeMeasure n)) : I.Cube n → 𝕜) =ᵐ[
          I.cubeMeasure n]
          fun y ↦ c * (I.dyadicCubeSet β).indicator (fun _ ↦ (1 : 𝕜)) y := by
      intro β _
      filter_upwards [Lp.coeFn_smul c (I.dyadicIndicatorLp n 𝕜 p hp β),
        I.coeFn_dyadicIndicatorLp n 𝕜 p hp β] with y hy1 hy2
      rw [hy1, Pi.smul_apply, hy2, smul_eq_mul]
    have hcoe_sum : ∀ (T : Finset (Fin v → (Fin n → Bool))),
        ((∑ β ∈ T, c • I.dyadicIndicatorLp n 𝕜 p hp β : Lp 𝕜 p (I.cubeMeasure n)) :
          I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n]
          fun y ↦ ∑ β ∈ T,
            ((c • I.dyadicIndicatorLp n 𝕜 p hp β : Lp 𝕜 p (I.cubeMeasure n)) : I.Cube n → 𝕜) y := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero 𝕜 p (I.cubeMeasure n)] with y hy
        simp only [Finset.sum_empty, hy, Pi.zero_apply]
      | @insert a T ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c • I.dyadicIndicatorLp n 𝕜 p hp a)
          (∑ β ∈ T, c • I.dyadicIndicatorLp n 𝕜 p hp β), ih] with y hy1 hy2
        rw [hy1, Pi.add_apply, hy2, Finset.sum_insert ha]
    filter_upwards [hcoe_sum S, (ae_ball_iff S.countable_toSet).mpr hterm] with y hy1 hy2
    rw [hy1]
    exact Finset.sum_congr rfl fun β hβ ↦ hy2 β hβ
  let N : Set (I.Cube n) :=
    ⋃ β₁ ∈ S, ⋃ β₂ ∈ S, ⋃ (_ : β₁ ≠ β₂), I.dyadicCubeSet β₁ ∩ I.dyadicCubeSet β₂
  have hN_null : I.cubeMeasure n N = 0 := by
    refine (measure_biUnion_null_iff S.countable_toSet).mpr fun β₁ _ ↦ ?_
    refine (measure_biUnion_null_iff S.countable_toSet).mpr fun β₂ _ ↦ ?_
    refine measure_iUnion_null fun hne ↦ ?_
    exact I.cubeMeasure_dyadicCubeSet_inter_eq_zero hne
  have hN_ae : ∀ᵐ y : I.Cube n ∂(I.cubeMeasure n), y ∉ N := ae_iff.mpr (by simpa using hN_null)
  filter_upwards [hsum_ae, hN_ae] with y hy_sum hyN
  rw [hy_sum]
  by_cases hyU : y ∈ ⋃ β ∈ S, I.dyadicCubeSet β
  · rw [indicator_of_mem hyU]
    simp only [mem_iUnion, exists_prop] at hyU
    rcases hyU with ⟨β₀, hβ₀, hyβ₀⟩
    rw [Finset.sum_eq_single β₀]
    · simp [hyβ₀]
    · intro β₁ hβ₁ hne
      have hyβ₁ : y ∉ I.dyadicCubeSet β₁ := by
        intro hy1
        apply hyN
        simp only [N, mem_iUnion, mem_inter_iff, exists_prop]
        exact ⟨β₀, hβ₀, β₁, hβ₁, hne.symm, hyβ₀, hy1⟩
      simp [hyβ₁]
    · intro hnot
      exact False.elim (hnot hβ₀)
  · rw [indicator_of_notMem hyU]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hyβ : y ∉ I.dyadicCubeSet β := fun h ↦ hyU (mem_biUnion hβ h)
    simp [hyβ]

theorem exists_elemSimple_ae_eq_finite_biUnion (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (M : ℕ) (u : ℕ → ℕ) (α : ∀ m : ℕ, Fin (u m) → (Fin n → Bool)) (c : 𝕜) :
    ∃ f ∈ I.elemSimpleSubmodule n 𝕜 p hp,
      (f : I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n]
        (⋃ m ∈ Finset.range M, I.dyadicCubeSet (α m)).indicator (fun _ ↦ c) := by
  let v : ℕ := (Finset.range M).sup u
  let S : Finset (Fin v → (Fin n → Bool)) :=
    (Finset.range M).attach.biUnion fun m ↦
      extendCubeIndex (Finset.le_sup m.property : u m.val ≤ v) (α m.val)
  obtain ⟨f, hf_step, hf_ae⟩ := I.exists_stepSubmodule_ae_eq_biUnion n 𝕜 p hp S c
  refine ⟨f, I.stepSubmodule_le_elemSimpleSubmodule n 𝕜 p hp v hf_step, ?_⟩
  have hset : (⋃ m ∈ Finset.range M, I.dyadicCubeSet (α m)) =
      ⋃ β ∈ S, I.dyadicCubeSet β := by
    ext y
    simp only [S, mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨m, hm, hy⟩
      have hle : u m ≤ v := Finset.le_sup hm
      rw [I.dyadicCubeSet_eq_biUnion_extendCubeIndex hle (α m), mem_iUnion] at hy
      rcases hy with ⟨β, hyβ⟩
      rw [mem_iUnion] at hyβ
      rcases hyβ with ⟨hβ, hy⟩
      exact ⟨β, ⟨⟨m, hm⟩, hβ⟩, hy⟩
    · rintro ⟨β, ⟨⟨m, hm⟩, hβ⟩, hy⟩
      refine ⟨m, hm, ?_⟩
      have hle : u m ≤ v := Finset.le_sup hm
      rw [I.dyadicCubeSet_eq_biUnion_extendCubeIndex hle (α m), mem_iUnion]
      exact ⟨β, mem_iUnion.mpr ⟨hβ, hy⟩⟩
  rwa [hset]

/-- The elementary simple function submodule $\mathbf{S}(\mathbb{I}^n)$ is dense in
$L^p(\mu^n; \mathbb{K})$ for any `NontriviallyNormedField 𝕜` and any `1 ≤ p < ∞`. -/
theorem denseRange_elemSimpleSubmodule (I : SubdivisionMeasureSpace) (n : ℕ) (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (I.elemSimpleSubmodule n 𝕜 p hp).subtype := by
  rw [denseRange_iff_closure_range, Submodule.coe_subtype, Subtype.range_coe_subtype,
    ← dense_iff_closure_eq, Metric.dense_iff]
  intro f ε hε
  let P : (I.Cube n → 𝕜) → Prop := fun g ↦
    ∃ h ∈ I.elemSimpleSubmodule n 𝕜 p hp, (h : I.Cube n → 𝕜) =ᵐ[I.cubeMeasure n] g
  have h0P : ∀ (c : 𝕜) ⦃s : Set (I.Cube n)⦄, MeasurableSet s → I.cubeMeasure n s < ∞ →
      ∀ {δ : ℝ≥0∞}, δ ≠ 0 →
        ∃ g : I.Cube n → 𝕜,
          eLpNorm (g - s.indicator fun _ ↦ c) p (I.cubeMeasure n) ≤ δ ∧ P g := by
    intro c s hs hμs δ hδ
    obtain ⟨η, hη_pos, hη⟩ :=
      exists_eLpNorm_indicator_le (μ := I.cubeMeasure n) hp c hδ
    have hη_half : (η : ℝ≥0∞) / 2 ≠ 0 := by
      simp [hη_pos.ne']
    obtain ⟨V, hsV, hV_open, _, hVs⟩ := hs.exists_isOpen_sdiff_lt hμs.ne hη_half
    by_cases hV_ne : V.Nonempty
    · obtain ⟨u, α, _, hV_eq⟩ :=
        I.open_nonempty_eq_countable_iUnion_dyadicCube hV_open hV_ne
      let W : ℕ → Set (I.Cube n) := fun M ↦ ⋃ m ∈ Finset.range M, I.dyadicCubeSet (α m)
      have hW_mono : Monotone W := by
        intro M₁ M₂ hM
        exact biUnion_subset_biUnion_left fun m hm ↦
          Finset.mem_range.mpr ((Finset.mem_range.mp hm).trans_le hM)
      have hW_union : (⋃ M : ℕ, W M) = V := by
        rw [hV_eq]
        ext y
        simp only [W, mem_iUnion, Finset.mem_range, exists_prop]
        constructor
        · rintro ⟨_, m, _, hy⟩
          exact ⟨m, hy⟩
        · rintro ⟨m, hy⟩
          exact ⟨m + 1, m, Nat.lt_succ_self m, hy⟩
      have htend : Tendsto (fun M : ℕ ↦ I.cubeMeasure n (W M)) atTop
          (𝓝 (I.cubeMeasure n V)) := by
        rw [← hW_union]
        exact tendsto_measure_iUnion_atTop hW_mono
      have hV_lt_top : I.cubeMeasure n V < ∞ := measure_lt_top _ _
      have hsub_tend : Tendsto (fun M : ℕ ↦ I.cubeMeasure n (V \ W M)) atTop (𝓝 0) := by
        have hdiff : ∀ M : ℕ,
            I.cubeMeasure n (V \ W M) = I.cubeMeasure n V - I.cubeMeasure n (W M) := by
          intro M
          have hWM_sub : W M ⊆ V := by
            intro y hy
            rw [← hW_union]
            exact mem_iUnion.mpr ⟨M, hy⟩
          exact measure_sdiff hWM_sub
            (Finset.measurableSet_biUnion (Finset.range M) fun m _ ↦
              I.measurableSet_dyadicCubeSet (α m)).nullMeasurableSet
            (measure_ne_top _ _)
        simp_rw [hdiff]
        have htend' := ENNReal.Tendsto.sub (tendsto_const_nhds (x := I.cubeMeasure n V))
          htend (Or.inl hV_lt_top.ne)
        simpa [tsub_self] using htend'
      have hnhds : Iio ((η : ℝ≥0∞) / 2) ∈ 𝓝 (0 : ℝ≥0∞) :=
        Iio_mem_nhds (ENNReal.half_pos (ENNReal.coe_pos.mpr hη_pos).ne')
      obtain ⟨M, hM⟩ := (hsub_tend.eventually hnhds).exists
      obtain ⟨h, hh_mem, hh_ae⟩ := I.exists_elemSimple_ae_eq_finite_biUnion n 𝕜 p hp M u α c
      refine ⟨(W M).indicator (fun _ ↦ c), ?_, ⟨h, hh_mem, hh_ae⟩⟩
      let D : Set (I.Cube n) := (V \ s) ∪ (V \ W M)
      have hD_meas : MeasurableSet D :=
        (hV_open.measurableSet.diff hs).union
          (hV_open.measurableSet.diff
            (Finset.measurableSet_biUnion (Finset.range M) fun m _ ↦
              I.measurableSet_dyadicCubeSet (α m)))
      have hD_le : I.cubeMeasure n D ≤ η := by
        calc
          I.cubeMeasure n D
              ≤ I.cubeMeasure n (V \ s) + I.cubeMeasure n (V \ W M) := measure_union_le _ _
          _ ≤ (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := add_le_add hVs.le hM.le
          _ = η := ENNReal.add_halves η
      have hpw : ∀ y : I.Cube n,
          ‖(W M).indicator (fun _ ↦ c) y - s.indicator (fun _ ↦ c) y‖ ≤
            ‖D.indicator (fun _ ↦ c) y‖ := by
        intro y
        have hWM_sub : W M ⊆ V := by
          intro z hz
          rw [← hW_union]
          exact mem_iUnion.mpr ⟨M, hz⟩
        by_cases hyW : y ∈ W M <;> by_cases hys : y ∈ s
        · simp [hyW, hys]
        · have hyD : y ∈ D := Or.inl ⟨hWM_sub hyW, hys⟩
          simp [hyW, hys, hyD]
        · have hyD : y ∈ D := Or.inr ⟨hsV hys, hyW⟩
          simp [hyW, hys, hyD]
        · simp [hyW, hys]
      have hW_meas : MeasurableSet (W M) :=
        Finset.measurableSet_biUnion (Finset.range M) fun m _ ↦
          I.measurableSet_dyadicCubeSet (α m)
      have hf_meas :
          AEStronglyMeasurable ((W M).indicator (fun _ ↦ c) - s.indicator (fun _ ↦ c))
            (I.cubeMeasure n) :=
        (aestronglyMeasurable_const.indicator hW_meas).sub (aestronglyMeasurable_const.indicator hs)
      exact (eLpNorm_mono_ae hf_meas (ae_of_all _ hpw)).trans
        (hη D hD_le hD_meas.nullMeasurableSet)
    · rw [not_nonempty_iff_eq_empty] at hV_ne
      subst hV_ne
      have hs_empty : s = ∅ := eq_empty_of_subset hsV rfl
      subst hs_empty
      refine ⟨0, by simp, ⟨0, Submodule.zero_mem _, Lp.coeFn_zero 𝕜 p (I.cubeMeasure n)⟩⟩
  have h1P : ∀ g₁ g₂ : I.Cube n → 𝕜, P g₁ → P g₂ → P (g₁ + g₂) := by
    rintro g₁ g₂ ⟨h₁, hh₁, hae₁⟩ ⟨h₂, hh₂, hae₂⟩
    refine ⟨h₁ + h₂, Submodule.add_mem _ hh₁ hh₂, ?_⟩
    filter_upwards [Lp.coeFn_add h₁ h₂, hae₁, hae₂] with y hy hy1 hy2
    rw [hy, Pi.add_apply, Pi.add_apply, hy1, hy2]
  have hε_enn : ENNReal.ofReal (ε / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨g, hg_norm, ⟨h, hh_mem, hh_ae⟩⟩ :=
    MemLp.induction_dense hp P h0P h1P (Lp.memLp f) hε_enn
  refine ⟨h, ?_, hh_mem⟩
  rw [Metric.mem_ball, dist_comm, Lp.dist_def]
  have hae_sub : ((f : I.Cube n → 𝕜) - (h : I.Cube n → 𝕜)) =ᵐ[I.cubeMeasure n]
      ((f : I.Cube n → 𝕜) - g) := by
    filter_upwards [hh_ae] with y hy
    simp [hy]
  rw [eLpNorm_congr_ae hae_sub]
  calc
    (eLpNorm ((f : I.Cube n → 𝕜) - g) p (I.cubeMeasure n)).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_norm
    _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
    _ < ε := by linarith

end StepSubmodules

end SubdivisionMeasureSpace

end MeasureTheory
