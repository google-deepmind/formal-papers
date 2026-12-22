module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.CentralQuotient

/-!
# Haar Volume Doubling on Connected Nilpotent Lie Groups

This module proves the sharp Brunn–Minkowski / Haar doubling bound for connected locally compact
Hausdorff first-countable nilpotent groups equipped with a `Group.GleasonFrame`:

* `Group.LieSpace.mapHom`: continuous group homomorphisms induce `ℝ`-linear maps between Lie spaces.
* `Group.volume_add_le_volume_sub`: 1D Lebesgue doubling `vol(A) + vol(B) ≤ vol(B - A)` for
  nonempty compact sets `A, B ⊆ ℝ`.
* `Group.exists_compact_central_quot_doubling`: every connected nilpotent Lie group `L` of step `s`
  admits a compact central subgroup `T ≤ center L` such that `L ⧸ T` has a `GleasonFrame` of
  dimension `m` and every left-invariant locally finite Borel measure `ν` on `L` satisfies
  `2 ^ m * ν U ≤ ν (U⁻¹ * U)` for every compact `U ⊆ L`.
-/

@[expose] public section

open Filter Topology Set Subgroup MeasureTheory
open scoped Pointwise BigOperators ENNReal NNReal

namespace Group

/-! ### Functorial Lie Differential for Continuous Group Homomorphisms -/

section LieMapHom

private lemma oneParam_map_natMul' {G : Type*} [Group G] [TopologicalSpace G]
    (γ : OneParam G) (n : ℕ) (s : ℝ) : γ ((n : ℝ) * s) = γ s ^ n := by
  induction n with
  | zero => simp [γ.map_zero]
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, γ.map_add, ih, pow_succ]

/-- Continuous group homomorphisms induce `ℝ`-linear maps between `LieSpace`s. -/
noncomputable def LieSpace.mapHom
    {L₁ L₂ : Type*} [Group L₁] [TopologicalSpace L₁] [IsTopologicalGroup L₁] [T2Space L₁]
    [Group L₂] [TopologicalSpace L₂] [IsTopologicalGroup L₂] [T2Space L₂]
    (D₁ : GleasonFrame L₁) (D₂ : GleasonFrame L₂)
    (f : L₁ →* L₂) (hf : Continuous f) :
    LieSpace D₁ →ₗ[ℝ] LieSpace D₂ where
  toFun x :=
    ⟨{ toFun := fun t ↦ f (x.val t)
       continuous' := hf.comp x.val.continuous
       map_add' := fun s t ↦ by simp [x.val.map_add] }⟩
  map_add' x y := by
    let df : LieSpace D₁ → LieSpace D₂ := fun z ↦
      ⟨{ toFun := fun t ↦ f (z.val t)
         continuous' := hf.comp z.val.continuous
         map_add' := fun s t ↦ by simp [z.val.map_add] }⟩
    let M : ℝ := ‖x‖ + ‖y‖ + ‖df x‖ + ‖df y‖ + 1
    have hMpos : 0 < M := by positivity
    let δ₀ : ℝ := min (D₁.δ / 2) (D₂.δ / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos D₁.δ_pos) (half_pos D₂.δ_pos)
    have hsmall : ∀ t : ℝ, M * |t| < δ₀ → (df (x + y)).val t = (df x + df y).val t := by
      intro t ht
      have ht1 : (‖x‖ + ‖y‖) * |t| < D₁.δ / 2 := by
        have hM1 : ‖x‖ + ‖y‖ ≤ M := by
          dsimp only [M]; linarith [norm_nonneg (df x), norm_nonneg (df y)]
        have h1 : (‖x‖ + ‖y‖) * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hM1 (abs_nonneg t)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le ht (min_le_left _ _))
      have ht2 : (‖df x‖ + ‖df y‖) * |t| < D₂.δ / 2 := by
        have hM2 : ‖df x‖ + ‖df y‖ ≤ M := by
          dsimp only [M]; linarith [norm_nonneg x, norm_nonneg y]
        have h1 : (‖df x‖ + ‖df y‖) * |t| ≤ M * |t| := mul_le_mul_of_nonneg_right hM2 (abs_nonneg t)
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le ht (min_le_right _ _))
      have hlim1 := (hf.continuousAt.tendsto).comp (LieSpace.tendsto_trotter_pow_small D₁ x y ht1)
      have hlim2 := LieSpace.tendsto_trotter_pow_small D₂ (df x) (df y) ht2
      have hfun : (fun n : ℕ ↦ f ((x.val (t / ((n + 1 : ℕ) : ℝ)) *
          y.val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))) =
          fun n : ℕ ↦ ((df x).val (t / ((n + 1 : ℕ) : ℝ)) *
            (df y).val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := by
        ext n; simp only [map_pow, map_mul]; rfl
      change (df (x + y)).val t = (df x + df y).val t
      have hlim1' : Tendsto (fun n : ℕ ↦ ((df x).val (t / ((n + 1 : ℕ) : ℝ)) *
          (df y).val (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) atTop (𝓝 ((df (x + y)).val t)) := by
        change Tendsto _ atTop (𝓝 (f ((x + y).val t)))
        simpa only [Function.comp_def, hfun] using hlim1
      exact tendsto_nhds_unique hlim1' hlim2
    apply LieSpace.ext
    ext t
    obtain ⟨m, hm⟩ := exists_nat_gt (M * |t| / δ₀)
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have htm : M * |t / ((m + 1 : ℕ) : ℝ)| < δ₀ := by
      rw [abs_div, abs_of_pos hmpos, mul_div_assoc', div_lt_iff₀ hmpos]
      have h1 := (div_lt_iff₀ hδ₀_pos).mp hm
      have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      nlinarith
    have hst := hsmall (t / ((m + 1 : ℕ) : ℝ)) htm
    have hmul_t : ((m + 1 : ℕ) : ℝ) * (t / ((m + 1 : ℕ) : ℝ)) = t := by
      field_simp [ne_of_gt hmpos]
    change (df (x + y)).val t = (df x + df y).val t
    have hpow1 : (df (x + y)).val t = ((df (x + y)).val (t / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by
      rw [← oneParam_map_natMul', hmul_t]
    have hpow2 : (df x + df y).val t = ((df x + df y).val (t / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by
      rw [← oneParam_map_natMul', hmul_t]
    rw [hpow1, hpow2, hst]
  map_smul' c x := by
    apply LieSpace.ext
    ext t
    rfl

@[simp] theorem LieSpace.mapHom_val_apply
    {L₁ L₂ : Type*} [Group L₁] [TopologicalSpace L₁] [IsTopologicalGroup L₁] [T2Space L₁]
    [Group L₂] [TopologicalSpace L₂] [IsTopologicalGroup L₂] [T2Space L₂]
    (D₁ : GleasonFrame L₁) (D₂ : GleasonFrame L₂)
    (f : L₁ →* L₂) (hf : Continuous f) (x : LieSpace D₁) (t : ℝ) :
    (LieSpace.mapHom D₁ D₂ f hf x).val t = f (x.val t) := rfl

theorem LieSpace.finrank_eq_of_continuous_mulEquiv
    {L₁ L₂ : Type*} [Group L₁] [TopologicalSpace L₁] [IsTopologicalGroup L₁] [T2Space L₁]
    [Group L₂] [TopologicalSpace L₂] [IsTopologicalGroup L₂] [T2Space L₂]
    (D₁ : GleasonFrame L₁) (D₂ : GleasonFrame L₂)
    (e : L₁ ≃* L₂) (he : Continuous e) (hes : Continuous e.symm) :
    Module.finrank ℝ (LieSpace D₁) = Module.finrank ℝ (LieSpace D₂) := by
  let φ : LieSpace D₁ ≃ₗ[ℝ] LieSpace D₂ :=
    LinearEquiv.ofLinearMap
      (LieSpace.mapHom D₁ D₂ e.toMonoidHom he)
      (LieSpace.mapHom D₂ D₁ e.symm.toMonoidHom hes)
      (by ext x t; simp)
      (by ext x t; simp)
  exact φ.finrank_eq

theorem hasNoSmallSubgroups_of_continuous_mulEquiv
    {L₁ L₂ : Type*} [Group L₁] [TopologicalSpace L₁] [Group L₂] [TopologicalSpace L₂]
    (e : L₁ ≃* L₂) (_he : Continuous e) (hes : Continuous e.symm)
    (hnss : TopologicalGroup.HasNoSmallSubgroups L₁) :
    TopologicalGroup.HasNoSmallSubgroups L₂ := by
  obtain ⟨U, hU_nhds, hU_nss⟩ := hnss
  refine ⟨e.symm ⁻¹' U, ?_, fun H hH ↦ ?_⟩
  · have h1 : e.symm (1 : L₂) = 1 := map_one e.symm
    exact hes.continuousAt.preimage_mem_nhds (h1.symm ▸ hU_nhds)
  · have hcomap : (H.comap e.toMonoidHom : Set L₁) ⊆ U := by
      intro x hx
      have hxH : e x ∈ H := hx
      have hmem : e.symm (e x) ∈ U := hH hxH
      simpa using hmem
    have hbot : H.comap e.toMonoidHom = ⊥ := hU_nss _ hcomap
    ext y
    simp only [Subgroup.mem_bot]
    constructor
    · intro hy
      have hmem : e.symm y ∈ H.comap e.toMonoidHom := by
        change e (e.symm y) ∈ H
        simpa using hy
      rw [hbot, Subgroup.mem_bot] at hmem
      exact (map_eq_one_iff e.symm e.symm.injective).mp hmem
    · rintro rfl; exact H.one_mem

end LieMapHom

/-! ### 1D Lebesgue Doubling, Layer-Cake Rescaling, and Reverse Fatou -/

section MeasureHelpers

/-- 1D Brunn–Minkowski / Kemperman doubling on `ℝ`: for compact nonempty `A, B ⊆ ℝ`,
`volume A + volume B ≤ volume (B - A)`. -/
theorem volume_add_le_volume_sub {A B : Set ℝ}
    (hAc : IsCompact A) (hAne : A.Nonempty) (hBc : IsCompact B) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (B - A) := by
  obtain ⟨a₀, ha₀A, ha₀le⟩ := hAc.exists_isLeast hAne
  obtain ⟨b₀, hb₀B, hb₀le⟩ := hBc.exists_isLeast hBne
  let E₁ : Set ℝ := ((fun a ↦ b₀ - a) '' A) \ {b₀ - a₀}
  let E₂ : Set ℝ := (fun b ↦ b - a₀) '' B
  have hE₁_sub : E₁ ⊆ B - A := by
    rintro _ ⟨⟨a, ha, rfl⟩, -⟩
    exact Set.sub_mem_sub hb₀B ha
  have hE₂_sub : E₂ ⊆ B - A := by
    rintro _ ⟨b, hb, rfl⟩
    exact Set.sub_mem_sub hb ha₀A
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨a, ha, rfl⟩, hne⟩ ⟨b, hb, hba⟩
    have h1 : a₀ ≤ a := ha₀le ha
    have h2 : b₀ ≤ b := hb₀le hb
    have hneq : b₀ - a ≠ b₀ - a₀ := hne
    dsimp only at hba
    exact hneq (by linarith)
  have hE₂_meas : MeasurableSet E₂ :=
    (hBc.image (continuous_id.sub continuous_const)).isClosed.measurableSet
  have hvol1 : volume E₁ = volume A := by
    dsimp only [E₁]
    rw [measure_sdiff_null (measure_singleton _)]
    have himg : (fun a : ℝ ↦ b₀ - a) '' A = (fun x : ℝ ↦ b₀ - x) ⁻¹' A := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by convert ha using 1; linarith,
        fun hx ↦ ⟨b₀ - x, hx, by ring⟩⟩
    rw [himg]
    have hcomp : (fun x : ℝ ↦ b₀ - x) ⁻¹' A =
        (fun x : ℝ ↦ -x) ⁻¹' ((fun x : ℝ ↦ x + b₀) ⁻¹' A) := by
      ext x; simp [sub_eq_add_neg, add_comm]
    rw [hcomp, Measure.measure_preimage_neg, measure_preimage_add_right]
  have hvol2 : volume E₂ = volume B := by
    dsimp only [E₂]
    have himg : (fun b : ℝ ↦ b - a₀) '' B = (fun x : ℝ ↦ x + a₀) ⁻¹' B := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨b, hb, hbx⟩ ↦ by convert hb using 1; linarith,
        fun hx ↦ ⟨x + a₀, hx, by ring⟩⟩
    rw [himg, measure_preimage_add_right]
  calc volume A + volume B = volume E₁ + volume E₂ := by rw [hvol1, hvol2]
    _ = volume (E₁ ∪ E₂) := (measure_union hdisj hE₂_meas).symm
    _ ≤ volume (B - A) := measure_mono (Set.union_subset hE₁_sub hE₂_sub)

/-- Rescaling identity on `(0, ∞)` for layer-cake integrals:
`2 * ∫⁻ t in Ioi 0, g (2 * t) = ∫⁻ s in Ioi 0, g s`. -/
theorem lintegral_comp_two_mul_Ioi {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    2 * ∫⁻ t in Set.Ioi (0 : ℝ), g (2 * t) = ∫⁻ s in Set.Ioi (0 : ℝ), g s := by
  have hind_eq : ∀ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u ↦ g (2 * u)) t =
      (Set.Ioi (0 : ℝ)).indicator g (2 * t) := fun t ↦ by
    by_cases ht : 0 < t
    · have h2t : 0 < 2 * t := by linarith
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), Set.indicator_of_mem (Set.mem_Ioi.mpr h2t)]
    · have h2t : ¬ 0 < 2 * t := by linarith
      have ht' : t ∉ Set.Ioi (0 : ℝ) := ht
      have h2t' : 2 * t ∉ Set.Ioi (0 : ℝ) := h2t
      simp [Set.indicator_of_notMem ht', Set.indicator_of_notMem h2t']
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  simp_rw [hind_eq]
  have hmeas_ind : Measurable ((Set.Ioi (0 : ℝ)).indicator g) := hg.indicator measurableSet_Ioi
  have hmap := lintegral_map hmeas_ind (measurable_const_mul (2 : ℝ)) (μ := (volume : Measure ℝ))
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal |(2 : ℝ)| := by norm_num
  rw [← hmap, h2, ← smul_eq_mul, ← lintegral_smul_measure,
    Real.smul_map_volume_mul_left two_ne_zero]

/-- Reverse Fatou for measurable subsets inside a finite-measure bounding set `B₀`. -/
private lemma measure_le_of_limsup_subset {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {B₀ E_lim : Set α} {E : ℕ → Set α} (hB₀ : μ B₀ ≠ ⊤)
    (hE_meas : ∀ n, MeasurableSet (E n)) (hE_sub : ∀ n, E n ⊆ B₀)
    (hlim_sub : (⋂ m : ℕ, ⋃ n ≥ m, E n) ⊆ E_lim)
    {c : ℝ≥0∞} (hc : ∀ n, c ≤ μ (E n)) :
    c ≤ μ E_lim := by
  let U : ℕ → Set α := fun m ↦ ⋃ n ≥ m, E n
  have hU_anti : Antitone U := fun m₁ m₂ hm x hx ↦ by
    simp only [U, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, le_trans hm hn, hxn⟩
  have hU_meas : ∀ m, NullMeasurableSet (U m) μ := fun m ↦
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE_meas n).nullMeasurableSet
  have hU0_fin : μ (U 0) ≠ ⊤ := by
    have hsub : U 0 ⊆ B₀ := by
      intro x hx
      simp only [U, Set.mem_iUnion, exists_prop] at hx
      obtain ⟨n, -, hxn⟩ := hx
      exact hE_sub n hxn
    exact ne_top_of_le_ne_top hB₀ (measure_mono hsub)
  have hinter : μ (⋂ m : ℕ, U m) = ⨅ m : ℕ, μ (U m) :=
    hU_anti.measure_iInter hU_meas ⟨0, hU0_fin⟩
  have hc_le_iInf : c ≤ ⨅ m : ℕ, μ (U m) := le_iInf fun m ↦
    le_trans (hc m) (measure_mono fun x hx ↦
      Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨le_rfl, hx⟩⟩)
  exact le_trans hc_le_iInf (hinter ▸ measure_mono hlim_sub)

/-- Existence of a countable compact covering of a locally compact second-countable space. -/
private lemma exists_compact_covering_of_locallyCompact_secondCountable (X : Type*)
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ s : ℕ → Set X, (∀ n, IsCompact (s n)) ∧ (∀ n, IsOpen (interior (s n))) ∧
      ⋃ n, s n = Set.univ := by
  by_cases hne : Nonempty X
  · obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
    let 𝒞 : Set (Set X) := {U ∈ ℬ | IsCompact (closure U)}
    have h𝒞_count : 𝒞.Countable := hℬ_count.mono fun _ h ↦ h.1
    have h𝒞_cov : ⋃ U ∈ 𝒞, U = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
      obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x
      obtain ⟨U, hUℬ, hxU, hUK⟩ := hℬ_basis.mem_nhds_iff.mp hKnhds
      have hU_cl : IsCompact (closure U) :=
        hKc.of_isClosed_subset isClosed_closure (closure_minimal hUK hKc.isClosed)
      exact ⟨U, ⟨hUℬ, hU_cl⟩, hxU⟩
    have h𝒞_ne : 𝒞.Nonempty := by
      obtain ⟨x⟩ := hne
      have hx : x ∈ ⋃ U ∈ 𝒞, U := by rw [h𝒞_cov]; trivial
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨U, hU𝒞, -⟩ := hx
      exact ⟨U, hU𝒞⟩
    obtain ⟨f, hf⟩ := h𝒞_count.exists_eq_range h𝒞_ne
    refine ⟨fun n ↦ closure (f n), fun n ↦ ?_, fun _ ↦ isOpen_interior, ?_⟩
    · have hfn : f n ∈ 𝒞 := by rw [hf]; exact Set.mem_range_self n
      exact hfn.2
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ U ∈ 𝒞, U := by rw [h𝒞_cov]; trivial
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨U, hU𝒞, hxU⟩ := hx
      rw [hf] at hU𝒞
      obtain ⟨n, rfl⟩ := hU𝒞
      exact ⟨n, subset_closure hxU⟩
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, fun _ ↦ isOpen_interior, ?_⟩
    ext x; exact (hne ⟨x⟩).elim

/-- Every locally finite Borel measure on a locally compact second-countable space is σ-finite. -/
private lemma sigmaFinite_of_secondCountable_locallyCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    SigmaFinite μ := by
  obtain ⟨s, hsc, -, hsuniv⟩ := exists_compact_covering_of_locallyCompact_secondCountable X
  exact ⟨⟨{ set := s
            set_mem := fun _ ↦ trivial
            finite := fun n ↦ (hsc n).measure_lt_top
            spanning := hsuniv }⟩⟩

end MeasureHelpers

/-! ### Lifting Doubling Along Compact Central and Closed Central `ℝ` Quotients -/

section QuotientDoubling

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]

/-- **Case 1 Doubling Lift (Compact Central Quotient)**: if `N ≤ center L` is compact and
`L ⧸ N` satisfies `c`-doubling for every left-invariant locally finite Borel measure, then `L`
also satisfies `c`-doubling. -/
theorem measure_doubling_of_compact_central_quot
    [LocallyCompactSpace L] [FirstCountableTopology L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L]
    (N : Subgroup L) [N.Normal] (hN_cent : N ≤ Subgroup.center L) (hN_comp : IsCompact (N : Set L))
    {c : ℝ≥0∞} (hc_ne_top : c ≠ ⊤)
    (hdoub :
      let _ : T2Space (L ⧸ N) := t2Space_quotient_of_isClosed N hN_comp.isClosed
      ∀ [MeasurableSpace (L ⧸ N)] [BorelSpace (L ⧸ N)]
        (ν' : Measure (L ⧸ N)) [Measure.IsMulLeftInvariant ν'] [IsFiniteMeasureOnCompacts ν'],
        ∀ K : Set (L ⧸ N), IsCompact K → c * ν' K ≤ ν' (K⁻¹ * K))
    (ν : Measure L) [Measure.IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
    {U : Set L} (hUc : IsCompact U) :
    c * ν U ≤ ν (U⁻¹ * U) := by
  let _ : T2Space (L ⧸ N) := t2Space_quotient_of_isClosed N hN_comp.isClosed
  let _ : LocallyCompactSpace (L ⧸ N) := locallyCompactSpace_quotient N
  let _ : FirstCountableTopology (L ⧸ N) := firstCountableTopology_quotient N
  let _ : MeasurableSpace (L ⧸ N) := borel (L ⧸ N)
  let _ : BorelSpace (L ⧸ N) := ⟨rfl⟩
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp hN_comp
  let _ : SigmaFinite ν := sigmaFinite_of_secondCountable_locallyCompact ν
  let π : L →* L ⧸ N := QuotientGroup.mk' N
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  -- Normalized Haar probability measure `μN` on compact `N`.
  let KN : TopologicalSpace.PositiveCompacts N :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μN : Measure N := Measure.haarMeasure KN
  have hμN_univ : μN Set.univ = 1 := Measure.haarMeasure_self
  have hμN_fin : IsFiniteMeasure μN := ⟨by rw [hμN_univ]; exact ENNReal.one_lt_top⟩
  -- Pushforward `ν' := ν.map π` is left-invariant and finite on compacts.
  let ν' : Measure (L ⧸ N) := ν.map π
  have hν'_inv : Measure.IsMulLeftInvariant ν' := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    change (ν.map π).map (π g * ·) = ν.map π
    rw [Measure.map_map (continuous_const_mul (π g)).measurable hπ_cont.measurable]
    have hcomp : ((π g * ·) ∘ π : L → L ⧸ N) = π ∘ (g * ·) := by
      ext x; exact (map_mul π g x).symm
    rw [hcomp, ← Measure.map_map hπ_cont.measurable (continuous_const_mul g).measurable,
      map_mul_left_eq_self]
  have hν'_fin : IsFiniteMeasureOnCompacts ν' := by
    refine ⟨fun K hKc ↦ ?_⟩
    rw [Measure.map_apply hπ_cont.measurable hKc.isClosed.measurableSet]
    exact (isCompact_preimage_quotient_mk N hN_comp hKc).measure_lt_top
  -- Fiber measure `φ A z = μN {h : N | g * h ∈ A}` for `π g = z`.
  let φ : Set L → (L ⧸ N) → ℝ≥0∞ := fun A z ↦ μN {h : N | Quotient.out z * (h : L) ∈ A}
  have hφ_eq : ∀ (A : Set L) (g : L), φ A (π g) = μN {h : N | g * (h : L) ∈ A} := by
    intro A g
    have hrel : QuotientGroup.mk (Quotient.out (π g)) = π g := Quotient.out_eq (π g)
    have hmem : g⁻¹ * Quotient.out (π g) ∈ N := QuotientGroup.eq.mp hrel.symm
    let n₀ : N := ⟨g⁻¹ * Quotient.out (π g), hmem⟩
    have hout : Quotient.out (π g) = g * (n₀ : L) := by simp [n₀]
    have hset : {h : N | Quotient.out (π g) * (h : L) ∈ A} =
        (n₀ * ·) ⁻¹' {h : N | g * (h : L) ∈ A} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hout, Subgroup.coe_mul, mul_assoc]
    dsimp only [φ]
    rw [hset, measure_preimage_mul]
  -- Superlevel sets `{z | ENNReal.ofReal t ≤ φ A z}` are compact for compact `A` and `t > 0`.
  have hφ_le_one : ∀ (A : Set L) (z : L ⧸ N), φ A z ≤ 1 := fun A z ↦
    le_trans (measure_mono (Set.subset_univ _)) (le_of_eq hμN_univ)
  have hsuper_comp : ∀ {A : Set L}, IsCompact A → ∀ {t : ℝ}, 0 < t →
      IsCompact {z : L ⧸ N | ENNReal.ofReal t ≤ φ A z} := by
    intro A hAc t ht
    let S : Set (L ⧸ N) := {z | ENNReal.ofReal t ≤ φ A z}
    have hS_sub : S ⊆ π '' A := by
      intro z hz
      by_contra hnot
      have hemp : {h : N | Quotient.out z * (h : L) ∈ A} = ∅ := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        apply hnot
        refine ⟨Quotient.out z * (h : L), hmem, ?_⟩
        have h1 : π (h : L) = 1 := (QuotientGroup.eq_one_iff _).mpr h.property
        rw [map_mul, h1, mul_one]
        exact Quotient.out_eq z
      have h0 : φ A z = 0 := by dsimp only [φ]; rw [hemp, measure_empty]
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
      have hle : ENNReal.ofReal t ≤ 0 := h0 ▸ hz
      exact not_lt_of_ge hle hpos
    have hS_closed : IsClosed S := by
      refine IsSeqClosed.isClosed fun zn z hzn htend ↦ ?_
      have ha : ∀ n, ∃ a ∈ A, π a = zn n := fun n ↦ hS_sub (hzn n)
      choose a haA haπ using ha
      obtain ⟨a₀, ha₀A, ψ, hψ_mono, hψ_lim⟩ := hAc.isSeqCompact haA
      have hz_eq : π a₀ = z :=
        tendsto_nhds_unique ((hπ_cont.continuousAt.tendsto).comp hψ_lim)
          (by simpa only [Function.comp_def, haπ] using htend.comp hψ_mono.tendsto_atTop)
      let E : ℕ → Set N := fun k ↦ {h : N | a (ψ k) * (h : L) ∈ A}
      let Elim : Set N := {h : N | a₀ * (h : L) ∈ A}
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
        (hAc.isClosed.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet
      have hlim_sub : (⋂ m : ℕ, ⋃ k ≥ m, E k) ⊆ Elim := by
        intro h hh
        have hfreq : ∃ᶠ k in atTop, a (ψ k) * (h : L) ∈ A := by
          rw [Filter.frequently_atTop]
          intro m
          have hm := Set.mem_iInter.mp hh m
          simp only [Set.mem_iUnion, exists_prop] at hm
          exact hm
        have hmul_lim : Tendsto (fun k ↦ a (ψ k) * (h : L)) atTop (𝓝 (a₀ * (h : L))) :=
          hψ_lim.mul tendsto_const_nhds
        exact hAc.isClosed.mem_of_frequently_of_tendsto hfreq hmul_lim
      have hc : ∀ k, ENNReal.ofReal t ≤ μN (E k) := fun k ↦ by
        have h1 : ENNReal.ofReal t ≤ φ A (zn (ψ k)) := hzn (ψ k)
        rwa [← haπ (ψ k), hφ_eq] at h1
      have hres := measure_le_of_limsup_subset μN (B₀ := Set.univ) (by rw [hμN_univ]; simp)
        hE_meas (fun _ ↦ Set.subset_univ _) hlim_sub hc
      change ENNReal.ofReal t ≤ φ A z
      rwa [← hz_eq, hφ_eq]
    exact (hAc.image hπ_cont).of_isClosed_subset hS_closed hS_sub
  -- Real-valued fiber function `f A z = (φ A z).toReal` is measurable and disintegrates `ν`.
  let f : Set L → (L ⧸ N) → ℝ := fun A z ↦ (φ A z).toReal
  have hf_meas : ∀ {A : Set L}, IsCompact A → Measurable (f A) := by
    intro A hAc
    refine measurable_of_Ici fun t ↦ ?_
    by_cases ht : 0 < t
    · have heq : f A ⁻¹' Set.Ici t = {z : L ⧸ N | ENNReal.ofReal t ≤ φ A z} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, f]
        have hne_top : φ A z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one A z)
        rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
      rw [heq]
      exact (hsuper_comp hAc ht).isClosed.measurableSet
    · have heq : f A ⁻¹' Set.Ici t = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true, f]
        exact le_trans (not_lt.mp ht) ENNReal.toReal_nonneg
      rw [heq]
      exact MeasurableSet.univ
  have hdisint : ∀ {A : Set L}, IsCompact A →
      ν A = ∫⁻ t in Set.Ioi (0 : ℝ), ν' {z : L ⧸ N | t ≤ f A z} := by
    intro A hAc
    have hφ_ofReal : ∀ z : L ⧸ N, φ A z = ENNReal.ofReal (f A z) := fun z ↦ by
      have hne_top : φ A z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one A z)
      exact (ENNReal.ofReal_toReal hne_top).symm
    have hφ_meas : Measurable (φ A) := by
      have : φ A = fun z ↦ ENNReal.ofReal (f A z) := funext hφ_ofReal
      rw [this]
      exact ENNReal.measurable_ofReal.comp (hf_meas hAc)
    have hprod_meas : Measurable (fun p : L × N ↦ A.indicator (1 : L → ℝ≥0∞) (p.1 * (p.2 : L))) :=
      (measurable_const.indicator hAc.isClosed.measurableSet).comp
        (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)).measurable
    have hton : ν A = ∫⁻ g : L, φ A (π g) ∂ν := by
      calc ν A = ∫⁻ _h : N, ν A ∂μN := by simp [hμN_univ]
        _ = ∫⁻ h : N, ν ((fun g : L ↦ g * (h : L)) ⁻¹' A) ∂μN := by
            refine lintegral_congr fun h ↦ ?_
            have hcomm : (fun g : L ↦ g * (h : L)) = fun g : L ↦ (h : L) * g := by
              ext g; exact Subgroup.mem_center_iff.mp (hN_cent h.property) g
            rw [hcomm, measure_preimage_mul]
        _ = ∫⁻ h : N, ∫⁻ g : L, A.indicator (1 : L → ℝ≥0∞) (g * (h : L)) ∂ν ∂μN := by
            refine lintegral_congr fun h ↦ ?_
            have hpre : (fun g : L ↦ A.indicator (1 : L → ℝ≥0∞) (g * (h : L))) =
                ((fun g : L ↦ g * (h : L)) ⁻¹' A).indicator 1 := by
              ext g; by_cases hg : g * (h : L) ∈ A <;> simp [hg]
            rw [hpre]
            exact (lintegral_indicator_one
              (hAc.isClosed.preimage (continuous_id.mul continuous_const)).measurableSet).symm
        _ = ∫⁻ g : L, ∫⁻ h : N, A.indicator (1 : L → ℝ≥0∞) (g * (h : L)) ∂μN ∂ν :=
            (lintegral_prod_symm _ hprod_meas.aemeasurable).symm.trans
              (lintegral_prod _ hprod_meas.aemeasurable)
        _ = ∫⁻ g : L, φ A (π g) ∂ν := by
            refine lintegral_congr fun g ↦ ?_
            rw [hφ_eq A g]
            have hpre : (fun h : N ↦ A.indicator (1 : L → ℝ≥0∞) (g * (h : L))) =
                ({h : N | g * (h : L) ∈ A}).indicator 1 := by
              ext h
              by_cases hh : g * (h : L) ∈ A <;> simp [hh]
            rw [hpre]
            exact lintegral_indicator_one
              (hAc.isClosed.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet
    rw [hton, ← lintegral_map hφ_meas hπ_cont.measurable]
    change ∫⁻ z : L ⧸ N, φ A z ∂ν' = _
    simp_rw [hφ_ofReal]
    exact lintegral_eq_lintegral_meas_le ν'
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (hf_meas hAc).aemeasurable
  -- Fiber inclusion `S_t⁻¹ * S_t ⊆ {z | t ≤ f (U⁻¹ * U) z}` for `t > 0`.
  have hsub_fib : ∀ {t : ℝ}, 0 < t →
      {z : L ⧸ N | t ≤ f U z}⁻¹ * {z : L ⧸ N | t ≤ f U z} ⊆
        {z : L ⧸ N | t ≤ f (U⁻¹ * U) z} := by
    intro t ht
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    have hne_top1 : φ U (π g₁⁻¹) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one U _)
    have hne_top2 : φ U (π g₂) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one U _)
    have hmem1 : ENNReal.ofReal t ≤ φ U (π g₁⁻¹) := by
      have hx' : t ≤ f U (π g₁)⁻¹ := Set.mem_inv.mp hx
      have hinv_eq : (π g₁)⁻¹ = π g₁⁻¹ := (map_inv π g₁).symm
      rw [hinv_eq] at hx'
      exact (ENNReal.ofReal_le_iff_le_toReal hne_top1).mpr hx'
    have hmem2 : ENNReal.ofReal t ≤ φ U (π g₂) :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top2).mpr hy
    rw [hφ_eq] at hmem1 hmem2
    have hne1 : {h : N | g₁⁻¹ * (h : L) ∈ U}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hmem1
      exact not_lt_of_ge hmem1 (ENNReal.ofReal_pos.mpr ht)
    obtain ⟨h₀, hh₀⟩ := hne1
    have hsub_N : (h₀⁻¹ * ·) '' {h : N | g₂ * (h : L) ∈ U} ⊆
        {h : N | (g₁ * g₂) * (h : L) ∈ U⁻¹ * U} := by
      rintro _ ⟨h, hh, rfl⟩
      simp only [Set.mem_ofPred_eq] at hh₀ hh ⊢
      have hcomm : (h₀ : L)⁻¹ * (g₂ * (h : L)) = g₂ * ((h₀ : L)⁻¹ * (h : L)) := by
        have hc := Subgroup.mem_center_iff.mp (hN_cent (N.inv_mem h₀.property)) g₂
        rw [← mul_assoc, ← hc, mul_assoc]
      have hprod : (g₁⁻¹ * (h₀ : L))⁻¹ * (g₂ * (h : L)) = (g₁ * g₂) * ((h₀⁻¹ * h : N) : L) := by
        have hc1 := Subgroup.mem_center_iff.mp (hN_cent (N.inv_mem h₀.property)) g₁
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc _ g₁,
          ← hc1, mul_assoc g₁, hcomm, mul_assoc g₁ g₂]
      rw [← hprod]
      exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hh₀) hh
    have hmeas_le : ENNReal.ofReal t ≤ φ (U⁻¹ * U) (π g₁ * π g₂) := by
      rw [← map_mul, hφ_eq]
      have himg : (h₀⁻¹ * ·) '' {h : N | g₂ * (h : L) ∈ U} =
          (h₀ * ·) ⁻¹' {h : N | g₂ * (h : L) ∈ U} := by
        ext h; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨k, hk, hkh⟩ ↦ by subst hkh; simpa using hk,
          fun hh ↦ ⟨h₀ * h, hh, by simp⟩⟩
      calc ENNReal.ofReal t ≤ μN {h : N | g₂ * (h : L) ∈ U} := hmem2
        _ = μN ((h₀ * ·) ⁻¹' {h : N | g₂ * (h : L) ∈ U}) := (measure_preimage_mul _ _ _).symm
        _ = μN ((h₀⁻¹ * ·) '' {h : N | g₂ * (h : L) ∈ U}) := by rw [himg]
        _ ≤ μN {h : N | (g₁ * g₂) * (h : L) ∈ U⁻¹ * U} := measure_mono hsub_N
    have hne_top3 : φ (U⁻¹ * U) (π g₁ * π g₂) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one _ _)
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top3).mp hmeas_le
  -- Integrate `c * ν' S_t ≤ ν' (S_t⁻¹ * S_t)` over `t > 0`.
  rw [hdisint hUc, hdisint (hUc.inv.mul hUc), ← lintegral_const_mul' _ _ hc_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  have hSt_eq : {z : L ⧸ N | t ≤ f U z} = {z : L ⧸ N | ENNReal.ofReal t ≤ φ U z} := by
    ext z; simp only [Set.mem_ofPred_eq, f]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one U z))).symm
  have hSt_comp : IsCompact {z : L ⧸ N | t ≤ f U z} := hSt_eq ▸ hsuper_comp hUc ht
  exact le_trans (hdoub ν' _ hSt_comp) (measure_mono (hsub_fib ht))

/-- **Case 2 Doubling Lift (Closed Central `ℝ`-Line Quotient)**: if `R₁ = exp '' (ℝ • v) ≤ center L`
is closed and topologically isomorphic to `(ℝ, +)` with a local transverse slice `W ∩ ball 0 r₂`,
and `L ⧸ R₁` satisfies `c`-doubling for every left-invariant locally finite Borel measure, then `L`
satisfies `(2 * c)`-doubling. -/
theorem measure_doubling_of_real_central_quot
    [LocallyCompactSpace L] [FirstCountableTopology L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L]
    (D : GleasonFrame L) {v : LieSpace D}
    (hv_cent : v ∈ LieSpace.centralLieSpace D) (hv_ne : v ≠ 0)
    {R₁ : Subgroup L} [R₁.Normal] (hR₁_cent : R₁ ≤ Subgroup.center L)
    (hR₁_closed : IsClosed (R₁ : Set L))
    (hR₁_eq : (R₁ : Set L) =
      LieSpace.exp '' (Submodule.span ℝ ({v} : Set (LieSpace D)) : Set (LieSpace D)))
    (hemb : Topology.IsClosedEmbedding (fun t : ℝ ↦ LieSpace.exp (t • v)))
    {W : Submodule ℝ (LieSpace D)}
    (hVW : IsCompl (Submodule.span ℝ ({v} : Set (LieSpace D))) W)
    {r₂ : ℝ} (hr₂_pos : 0 < r₂)
    (hUQ_open : IsOpen ((QuotientGroup.mk' R₁ ∘ LieSpace.exp) ''
      ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂)))
    (h1UQ : (1 : L ⧸ R₁) ∈ (QuotientGroup.mk' R₁ ∘ LieSpace.exp) ''
      ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))
    (hUQ_inj : Set.InjOn (QuotientGroup.mk' R₁ ∘ LieSpace.exp)
      ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))
    (hUQ_open_sub : ∀ S : Set (LieSpace D), IsOpen S →
      IsOpen ((QuotientGroup.mk' R₁ ∘ LieSpace.exp) ''
        (S ∩ ((W : Set (LieSpace D)) ∩ Metric.ball 0 r₂))))
    {c : ℝ≥0∞} (hc_ne_top : c ≠ ⊤)
    (hdoub :
      let _ : T2Space (L ⧸ R₁) := t2Space_quotient_of_isClosed R₁ hR₁_closed
      ∀ [MeasurableSpace (L ⧸ R₁)] [BorelSpace (L ⧸ R₁)]
        (ν' : Measure (L ⧸ R₁)) [Measure.IsMulLeftInvariant ν'] [IsFiniteMeasureOnCompacts ν'],
        ∀ K : Set (L ⧸ R₁), IsCompact K → c * ν' K ≤ ν' (K⁻¹ * K))
    (ν : Measure L) [Measure.IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
    {U : Set L} (hUc : IsCompact U) :
    2 * c * ν U ≤ ν (U⁻¹ * U) := by
  let _ : T2Space (L ⧸ R₁) := t2Space_quotient_of_isClosed R₁ hR₁_closed
  let _ : LocallyCompactSpace (L ⧸ R₁) := locallyCompactSpace_quotient R₁
  let _ : FirstCountableTopology (L ⧸ R₁) := firstCountableTopology_quotient R₁
  let _ : MeasurableSpace (L ⧸ R₁) := borel (L ⧸ R₁)
  let _ : BorelSpace (L ⧸ R₁) := ⟨rfl⟩
  let π : L →* L ⧸ R₁ := QuotientGroup.mk' R₁
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  have hexp_v_cont : Continuous (fun t : ℝ ↦ LieSpace.exp (t • v)) := hemb.continuous
  have hexp_v_add : ∀ s t : ℝ,
      LieSpace.exp (s • v) * LieSpace.exp (t • v) = LieSpace.exp ((s + t) • v) := fun s t ↦ by
    rw [add_smul, LieSpace.exp_add_of_central D (s • v) (t • v)
      ((LieSpace.centralLieSpace D).smul_mem t hv_cent)]
  have hexp_v_mem : ∀ t : ℝ, LieSpace.exp (t • v) ∈ R₁ := fun t ↦ by
    rw [← SetLike.mem_coe, hR₁_eq]
    exact ⟨t • v, Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton v)), rfl⟩
  have hexp_v_cent : ∀ (t : ℝ) (g : L), LieSpace.exp (t • v) * g = g * LieSpace.exp (t • v) :=
    fun t g ↦ (Subgroup.mem_center_iff.mp (hR₁_cent (hexp_v_mem t)) g).symm
  have hR₁_param : ∀ r ∈ R₁, ∃ t : ℝ, r = LieSpace.exp (t • v) := fun r hr ↦ by
    rw [← SetLike.mem_coe, hR₁_eq] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨t, rfl⟩
  -- Step 1: Construct a Borel measurable section `σ : L ⧸ R₁ → L` of `π`.
  let W_ball : Set (LieSpace D) := (W : Set (LieSpace D)) ∩ Metric.ball 0 r₂
  let U_Q : Set (L ⧸ R₁) := (π ∘ LieSpace.exp) '' W_ball
  let _ : DecidablePred (· ∈ U_Q) := fun _ ↦ Classical.propDecidable _
  let s₀ : L ⧸ R₁ → L := fun z ↦
    if hz : z ∈ U_Q then LieSpace.exp (Classical.choose hz) else 1
  have hs₀_mem : ∀ {z : L ⧸ R₁} (hz : z ∈ U_Q),
      Classical.choose hz ∈ W_ball ∧ π (s₀ z) = z := fun {z} hz ↦ by
    have hspec := Classical.choose_spec hz
    refine ⟨hspec.1, ?_⟩
    simp only [s₀, hz, ↓reduceDIte]
    exact hspec.2
  have hs₀_pre_open : ∀ {O : Set L}, IsOpen O → IsOpen (s₀ ⁻¹' O ∩ U_Q) := fun {O} hO ↦ by
    have heq : s₀ ⁻¹' O ∩ U_Q = (π ∘ LieSpace.exp) '' ((LieSpace.exp ⁻¹' O) ∩ W_ball) := by
      ext z
      constructor
      · rintro ⟨hzO, hzU⟩
        refine ⟨Classical.choose hzU, ⟨?_, (hs₀_mem hzU).1⟩, (Classical.choose_spec hzU).2⟩
        simp only [Set.mem_preimage, s₀, hzU, ↓reduceDIte] at hzO
        exact hzO
      · rintro ⟨w, ⟨hwO, hwW⟩, rfl⟩
        have hzU : (π ∘ LieSpace.exp) w ∈ U_Q := ⟨w, hwW, rfl⟩
        refine ⟨?_, hzU⟩
        have hch : Classical.choose hzU = w :=
          hUQ_inj (Classical.choose_spec hzU).1 hwW (Classical.choose_spec hzU).2
        simp only [Set.mem_preimage, s₀, hzU, ↓reduceDIte, hch]
        exact hwO
    rw [heq]
    exact hUQ_open_sub (LieSpace.exp ⁻¹' O) (hO.preimage (LieSpace.continuous_exp D))
  have hcov_L : ∃ g : ℕ → L, ⋃ n : ℕ, ((g n)⁻¹ * ·) ⁻¹' (π ⁻¹' U_Q) = Set.univ := by
    have hopen_fam : ∀ x : L, IsOpen (((x⁻¹ * ·) ⁻¹' (π ⁻¹' U_Q)) : Set L) := fun x ↦
      (hUQ_open.preimage hπ_cont).preimage (continuous_const.mul continuous_id)
    obtain ⟨I, hI_count, hI_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun x : L ↦ (x⁻¹ * ·) ⁻¹' (π ⁻¹' U_Q)) hopen_fam
    have huniv : ⋃ x : L, (x⁻¹ * ·) ⁻¹' (π ⁻¹' U_Q) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      refine ⟨y, ?_⟩
      rw [inv_mul_cancel, map_one]
      exact h1UQ
    have hI_ne : I.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h1 : (1 : L) ∈ (Set.univ : Set L) := trivial
      rw [← huniv, ← hI_eq, hemp] at h1
      simp at h1
    obtain ⟨g, hg⟩ := hI_count.exists_eq_range hI_ne
    refine ⟨g, ?_⟩
    rw [← huniv, ← hI_eq, hg]
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop, exists_exists_eq_and]
  obtain ⟨g, hg_cov⟩ := hcov_L
  let V_n : ℕ → Set (L ⧸ R₁) := fun n ↦ ((π (g n))⁻¹ * ·) ⁻¹' U_Q
  let _ : ∀ z : L ⧸ R₁, DecidablePred (fun n : ℕ ↦ z ∈ V_n n) :=
    fun _ _ ↦ Classical.propDecidable _
  have hVn_open : ∀ n, IsOpen (V_n n) := fun n ↦
    hUQ_open.preimage (continuous_const.mul continuous_id)
  have hVn_cov : ∀ z : L ⧸ R₁, ∃ n, z ∈ V_n n := fun z ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    have hx : x ∈ ⋃ n : ℕ, ((g n)⁻¹ * ·) ⁻¹' (π ⁻¹' U_Q) := by rw [hg_cov]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    refine ⟨n, ?_⟩
    simp only [V_n, Set.mem_preimage] at hn ⊢
    change (π (g n))⁻¹ * π x ∈ U_Q
    rwa [← map_inv, ← map_mul]
  let B_n : ℕ → Set (L ⧸ R₁) := fun n ↦ V_n n \ ⋃ k < n, V_n k
  have hBn_meas : ∀ n, MeasurableSet (B_n n) := fun n ↦
    (hVn_open n).measurableSet.diff
      (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (hVn_open k).measurableSet)
  let σ : L ⧸ R₁ → L := fun z ↦
    let n := Nat.find (hVn_cov z)
    g n * s₀ ((π (g n))⁻¹ * z)
  have hπσ : ∀ z : L ⧸ R₁, π (σ z) = z := fun z ↦ by
    dsimp only [σ]
    have hmem : (π (g (Nat.find (hVn_cov z))))⁻¹ * z ∈ U_Q := Nat.find_spec (hVn_cov z)
    rw [map_mul, (hs₀_mem hmem).2, mul_inv_cancel_left]
  have hσ_on_Bn : ∀ (n : ℕ) {z : L ⧸ R₁}, z ∈ B_n n → σ z = g n * s₀ ((π (g n))⁻¹ * z) := by
    intro n z hz
    have hfind : Nat.find (hVn_cov z) = n := by
      apply le_antisymm
      · exact Nat.find_le hz.1
      · by_contra hlt
        push Not at hlt
        exact hz.2 (Set.mem_iUnion₂.mpr ⟨Nat.find (hVn_cov z), hlt, Nat.find_spec (hVn_cov z)⟩)
    dsimp only [σ]
    rw [hfind]
  have hσ_meas : Measurable σ := by
    refine measurable_of_isOpen fun O hO ↦ ?_
    have hunion : σ ⁻¹' O =
        ⋃ n : ℕ, B_n n ∩ (((π (g n))⁻¹ * ·) ⁻¹' (s₀ ⁻¹' ((g n * ·) ⁻¹' O) ∩ U_Q)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hzO
        let n := Nat.find (hVn_cov z)
        have hzB : z ∈ B_n n := ⟨Nat.find_spec (hVn_cov z), fun h ↦ by
          obtain ⟨k, hk, hzk⟩ := Set.mem_iUnion₂.mp h
          exact Nat.find_min (hVn_cov z) hk hzk⟩
        refine ⟨n, hzB, ?_, hzB.1⟩
        have hσz := hσ_on_Bn n hzB
        rw [hσz] at hzO
        exact hzO
      · rintro ⟨n, hzB, hzO, -⟩
        rw [hσ_on_Bn n hzB]
        exact hzO
    rw [hunion]
    refine MeasurableSet.iUnion fun n ↦ (hBn_meas n).inter ?_
    have hO' : IsOpen ((g n * ·) ⁻¹' O) := hO.preimage (continuous_const.mul continuous_id)
    exact ((hs₀_pre_open hO').preimage (continuous_const.mul continuous_id)).measurableSet
  -- Step 2: Haar measure `ν'` on `L ⧸ R₁`, product lift `μ_lift = (ν'.prod volume).map Φ`.
  let ν' : Measure (L ⧸ R₁) := Measure.haar
  have hν'_sf : SigmaFinite ν' := by
    obtain ⟨s, hsc, -, hsuniv⟩ := exists_compact_covering_of_locallyCompact_secondCountable L
    refine ⟨⟨{ set := fun n ↦ π '' s n
               set_mem := fun _ ↦ trivial
               finite := fun n ↦ ((hsc n).image hπ_cont).measure_lt_top
               spanning := ?_ }⟩⟩
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    have hx : x ∈ ⋃ n, s n := by rw [hsuniv]; trivial
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    exact ⟨n, x, hxn, rfl⟩
  let Φ : (L ⧸ R₁) × ℝ → L := fun p ↦ σ p.1 * LieSpace.exp (p.2 • v)
  have hΦ_meas : Measurable Φ :=
    continuous_mul.measurable.comp
      ((hσ_meas.comp measurable_fst).prodMk (hexp_v_cont.measurable.comp measurable_snd))
  let μ_lift : Measure L := (ν'.prod (volume : Measure ℝ)).map Φ
  have hμ_lift_apply : ∀ {A : Set L}, MeasurableSet A →
      μ_lift A = ∫⁻ z : L ⧸ R₁, ∫⁻ t : ℝ, A.indicator (1 : L → ℝ≥0∞) (Φ (z, t)) ∂volume ∂ν' := by
    intro A hA
    rw [Measure.map_apply hΦ_meas hA, ← lintegral_indicator_one (hΦ_meas hA)]
    have hind : (Φ ⁻¹' A).indicator (1 : (L ⧸ R₁) × ℝ → ℝ≥0∞) =
        fun p ↦ A.indicator (1 : L → ℝ≥0∞) (Φ p) := by
      ext p; by_cases hp : Φ p ∈ A <;> simp [hp]
    rw [hind]
    exact lintegral_prod _ (((measurable_const.indicator hA).comp hΦ_meas).aemeasurable)
  -- Left-invariance of `μ_lift`.
  have hμ_lift_inv : Measure.IsMulLeftInvariant μ_lift := by
    refine ⟨fun x ↦ ?_⟩
    refine Measure.ext fun A hA ↦ ?_
    have hxA : MeasurableSet ((x * ·) ⁻¹' A) := hA.preimage (continuous_const_mul x).measurable
    rw [Measure.map_apply (continuous_const_mul x).measurable hA,
      hμ_lift_apply hxA, hμ_lift_apply hA]
    have hinner : ∀ z : L ⧸ R₁,
        ∫⁻ t : ℝ, ((x * ·) ⁻¹' A).indicator (1 : L → ℝ≥0∞) (Φ (z, t)) ∂volume =
        ∫⁻ t : ℝ, A.indicator (1 : L → ℝ≥0∞) (Φ (π x * z, t)) ∂volume := fun z ↦ by
      have hrel : (σ (π x * z))⁻¹ * (x * σ z) ∈ R₁ := by
        rw [← QuotientGroup.eq_one_iff]
        change π ((σ (π x * z))⁻¹ * (x * σ z)) = 1
        rw [map_mul, map_inv, hπσ, map_mul, hπσ, inv_mul_cancel]
      obtain ⟨c₀, hc₀⟩ := hR₁_param _ hrel
      have hmul : ∀ t : ℝ, x * Φ (z, t) = Φ (π x * z, c₀ + t) := fun t ↦ by
        dsimp only [Φ]
        have hstep : x * σ z = σ (π x * z) * LieSpace.exp (c₀ • v) := by
          rw [← hc₀, mul_inv_cancel_left]
        rw [← mul_assoc, hstep, mul_assoc, hexp_v_add]
      have hfn : (fun t : ℝ ↦ ((x * ·) ⁻¹' A).indicator (1 : L → ℝ≥0∞) (Φ (z, t))) =
          fun t : ℝ ↦ A.indicator (1 : L → ℝ≥0∞) (Φ (π x * z, c₀ + t)) := by
        ext t
        rw [← hmul t]
        by_cases ht : x * Φ (z, t) ∈ A <;> simp [ht]
      rw [hfn]
      exact lintegral_add_left_eq_self
        (fun t : ℝ ↦ A.indicator (1 : L → ℝ≥0∞) (Φ (π x * z, t))) c₀
    simp_rw [hinner]
    exact lintegral_mul_left_eq_self
      (fun z : L ⧸ R₁ ↦ ∫⁻ t : ℝ, A.indicator (1 : L → ℝ≥0∞) (Φ (z, t)) ∂volume) (π x)
  -- Fiber measure `φ A z = volume {t | Φ (z, t) ∈ A}` and compact-fiber volume bound.
  let φ : Set L → (L ⧸ R₁) → ℝ≥0∞ := fun A z ↦ volume {t : ℝ | Φ (z, t) ∈ A}
  have hφ_eq : ∀ (A : Set L) (x : L),
      φ A (π x) = volume {t : ℝ | x * LieSpace.exp (t • v) ∈ A} := by
    intro A x
    have hrel : x⁻¹ * σ (π x) ∈ R₁ := by
      rw [← QuotientGroup.eq_one_iff]
      change π (x⁻¹ * σ (π x)) = 1
      rw [map_mul, map_inv, hπσ, inv_mul_cancel]
    obtain ⟨t₀, ht₀⟩ := hR₁_param _ hrel
    have hσx : σ (π x) = x * LieSpace.exp (t₀ • v) := by rw [← ht₀, mul_inv_cancel_left]
    have hset : {t : ℝ | Φ (π x, t) ∈ A} =
        (t₀ + ·) ⁻¹' {t : ℝ | x * LieSpace.exp (t • v) ∈ A} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Φ, hσx, mul_assoc, hexp_v_add]
    dsimp only [φ]
    rw [hset, measure_preimage_add]
  have hφ_bound : ∀ {A : Set L}, IsCompact A →
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ z : L ⧸ R₁, φ A z ≤ M := by
    intro A hAc
    let S : Set ℝ := (fun t : ℝ ↦ LieSpace.exp (t • v)) ⁻¹' (A⁻¹ * A)
    have hSc : IsCompact S := hemb.isCompact_preimage (hAc.inv.mul hAc)
    refine ⟨volume S, hSc.measure_lt_top.ne, fun z ↦ ?_⟩
    by_cases hne : {t : ℝ | Φ (z, t) ∈ A}.Nonempty
    · obtain ⟨t₁, ht₁⟩ := hne
      have hsub : {t : ℝ | Φ (z, t) ∈ A} ⊆ (fun t : ℝ ↦ t - t₁) ⁻¹' S := by
        intro t ht
        simp only [Set.mem_preimage, S]
        have hdiff : LieSpace.exp ((t - t₁) • v) = (Φ (z, t₁))⁻¹ * Φ (z, t) := by
          dsimp only [Φ]
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, sub_eq_add_neg, add_comm,
            ← hexp_v_add, neg_smul, LieSpace.exp_neg]
        rw [hdiff]
        exact Set.mul_mem_mul (Set.inv_mem_inv.mpr ht₁) ht
      calc φ A z ≤ volume ((fun t : ℝ ↦ t - t₁) ⁻¹' S) := measure_mono hsub
        _ = volume S := by
            have hsub_add : (fun t : ℝ ↦ t - t₁) = (· + (-t₁)) := by ext t; ring
            rw [hsub_add, measure_preimage_add_right]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      dsimp only [φ]; rw [hne, measure_empty]; exact zero_le
  have hμ_lift_eq_lintegral : ∀ {A : Set L}, IsCompact A →
      μ_lift A = ∫⁻ z : L ⧸ R₁, φ A z ∂ν' := fun {A} hAc ↦ by
    rw [hμ_lift_apply hAc.isClosed.measurableSet]
    refine lintegral_congr fun z ↦ ?_
    have hpre : (fun t : ℝ ↦ A.indicator (1 : L → ℝ≥0∞) (Φ (z, t))) =
        ({t : ℝ | Φ (z, t) ∈ A}).indicator 1 := by
      ext t; by_cases ht : Φ (z, t) ∈ A <;> simp [ht]
    have hmeas_fib : MeasurableSet {t : ℝ | Φ (z, t) ∈ A} :=
      (hAc.isClosed.preimage ((continuous_const_mul (σ z)).comp hexp_v_cont)).measurableSet
    rw [hpre]
    exact lintegral_indicator_one hmeas_fib
  -- Step 3: Show `μ_lift` is a Haar measure on `L` via a compact neighborhood `K₀` of `1`.
  have hμ_lift_haar : Measure.IsHaarMeasure μ_lift := by
    let r₃ : ℝ := r₂ / 2
    have hr₃_pos : 0 < r₃ := half_pos hr₂_pos
    let W_c : Set (LieSpace D) := (W : Set (LieSpace D)) ∩ Metric.closedBall 0 r₃
    have hWc : IsCompact W_c :=
      (isCompact_closedBall (0 : LieSpace D) r₃).inter_left W.isClosed_of_finiteDimensional
    let I_c : Set ℝ := Set.Icc (-1 : ℝ) 1
    let K₀ : Set L :=
      (LieSpace.exp '' W_c) * ((fun t : ℝ ↦ LieSpace.exp (t • v)) '' I_c)
    have hK₀c : IsCompact K₀ :=
      (hWc.image (LieSpace.continuous_exp D)).mul (isCompact_Icc.image hexp_v_cont)
    -- `1 ∈ interior K₀`.
    have hK₀_int : (interior K₀).Nonempty := by
      obtain ⟨r₁, logL, hr₁_pos, -, hBo, -, -, -, hlog_exp, -, hlog_cont, -⟩ :=
        LieSpace.exists_exp_localHomeomorph D
      let V : Submodule ℝ (LieSpace D) := Submodule.span ℝ ({v} : Set (LieSpace D))
      let eV : ℝ ≃ₗ[ℝ] V := LinearEquiv.toSpanNonzeroSingleton ℝ (LieSpace D) v hv_ne
      let eVW : (V × W) ≃ₗ[ℝ] LieSpace D := Submodule.prodEquivOfIsCompl V W hVW
      let pW : LieSpace D →ₗ[ℝ] LieSpace D :=
        (W.subtype.comp (LinearMap.snd ℝ V W)).comp eVW.symm.toLinearMap
      let pVc : LieSpace D →ₗ[ℝ] ℝ :=
        eV.symm.toLinearMap.comp ((LinearMap.fst ℝ V W).comp eVW.symm.toLinearMap)
      have hdecomp : ∀ x : LieSpace D, x = pW x + pVc x • v := fun x ↦ by
        have h1 := eVW.apply_symm_apply x
        have h2 : (eV (eV.symm (eVW.symm x).1) : LieSpace D) = ((eVW.symm x).1 : LieSpace D) :=
          congrArg Subtype.val (eV.apply_symm_apply _)
        dsimp only [pW, pVc]
        simp only [LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
          Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
        have hv_eq : (eV (eV.symm (eVW.symm x).1) : LieSpace D) =
            (eV.symm (eVW.symm x).1 : ℝ) • v := rfl
        rw [← hv_eq, h2, add_comm]
        exact h1.symm
      let Ω₀ : Set (LieSpace D) :=
        Metric.ball 0 r₁ ∩ pW ⁻¹' Metric.ball 0 r₃ ∩ pVc ⁻¹' Set.Ioo (-1 : ℝ) 1
      have hΩ₀_open : IsOpen Ω₀ :=
        (Metric.isOpen_ball.inter
          (Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional pW))).inter
          (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional pVc))
      have h0Ω₀ : (0 : LieSpace D) ∈ Ω₀ := by
        refine ⟨⟨Metric.mem_ball_self hr₁_pos, ?_⟩, ?_⟩
        · simp [Metric.mem_ball_self hr₃_pos]
        · simp
      have hexpΩ₀_open : IsOpen (LieSpace.exp '' Ω₀) := by
        have heq : LieSpace.exp '' Ω₀ =
            (LieSpace.exp '' Metric.ball (0 : LieSpace D) r₁) ∩ (logL ⁻¹' Ω₀) := by
          ext y
          constructor
          · rintro ⟨x, hxΩ, rfl⟩
            refine ⟨⟨x, hxΩ.1.1, rfl⟩, ?_⟩
            change logL (LieSpace.exp x) ∈ Ω₀
            rwa [hlog_exp x (Metric.ball_subset_closedBall hxΩ.1.1)]
          · rintro ⟨⟨x, hx1, rfl⟩, hxlog⟩
            change logL (LieSpace.exp x) ∈ Ω₀ at hxlog
            rw [hlog_exp x (Metric.ball_subset_closedBall hx1)] at hxlog
            exact ⟨x, hxlog, rfl⟩
        rw [heq]
        exact (hlog_cont.mono (Set.image_mono Metric.ball_subset_closedBall)).isOpen_inter_preimage
          hBo hΩ₀_open
      have hexpΩ₀_sub : LieSpace.exp '' Ω₀ ⊆ K₀ := by
        rintro _ ⟨x, ⟨⟨-, hxW⟩, hxV⟩, rfl⟩
        rw [hdecomp x, LieSpace.exp_add_of_central D (pW x) (pVc x • v)
          ((LieSpace.centralLieSpace D).smul_mem _ hv_cent)]
        exact Set.mul_mem_mul
          ⟨pW x, ⟨(eVW.symm x).2.property, Metric.ball_subset_closedBall hxW⟩, rfl⟩
          ⟨pVc x, Set.Ioo_subset_Icc_self hxV, rfl⟩
      exact ⟨1, mem_interior.mpr ⟨LieSpace.exp '' Ω₀, hexpΩ₀_sub, hexpΩ₀_open,
        ⟨0, h0Ω₀, LieSpace.exp_zero⟩⟩⟩
    -- `μ_lift K₀ ≠ 0`.
    have hK₀_ne0 : μ_lift K₀ ≠ 0 := by
      let U_o : Set (L ⧸ R₁) :=
        (π ∘ LieSpace.exp) '' (Metric.ball (0 : LieSpace D) r₃ ∩ W_ball)
      have hUo_open : IsOpen U_o := hUQ_open_sub (Metric.ball 0 r₃) Metric.isOpen_ball
      have h1Uo : (1 : L ⧸ R₁) ∈ U_o :=
        ⟨0, ⟨Metric.mem_ball_self hr₃_pos, W.zero_mem, Metric.mem_ball_self hr₂_pos⟩,
          by simp [LieSpace.exp_zero]⟩
      have hν'Uo_pos : 0 < ν' U_o := hUo_open.measure_pos ν' ⟨1, h1Uo⟩
      have hφ_ge : ∀ z ∈ U_o, (2 : ℝ≥0∞) ≤ φ K₀ z := fun z hz ↦ by
        obtain ⟨w, ⟨hw3, hwW, -⟩, rfl⟩ := hz
        change (2 : ℝ≥0∞) ≤ φ K₀ (π (LieSpace.exp w))
        rw [hφ_eq K₀ (LieSpace.exp w)]
        have hIcc_sub : I_c ⊆ {t : ℝ | LieSpace.exp w * LieSpace.exp (t • v) ∈ K₀} := fun t ht ↦
          Set.mul_mem_mul ⟨w, ⟨hwW, Metric.ball_subset_closedBall hw3⟩, rfl⟩ ⟨t, ht, rfl⟩
        calc (2 : ℝ≥0∞) = ENNReal.ofReal (1 - (-1 : ℝ)) := by norm_num
          _ = volume I_c := Real.volume_Icc.symm
          _ ≤ volume {t : ℝ | LieSpace.exp w * LieSpace.exp (t • v) ∈ K₀} :=
              measure_mono hIcc_sub
      have hpos : 0 < μ_lift K₀ := by
        rw [hμ_lift_eq_lintegral hK₀c]
        calc (0 : ℝ≥0∞) < 2 * ν' U_o := ENNReal.mul_pos (by norm_num) hν'Uo_pos.ne'
          _ = ∫⁻ _z in U_o, (2 : ℝ≥0∞) ∂ν' := by rw [setLIntegral_const]
          _ ≤ ∫⁻ z in U_o, φ K₀ z ∂ν' := setLIntegral_mono' hUo_open.measurableSet hφ_ge
          _ ≤ ∫⁻ z, φ K₀ z ∂ν' := setLIntegral_le_lintegral _ _
      exact hpos.ne'
    -- `μ_lift K₀ ≠ ⊤`.
    have hK₀_ne_top : μ_lift K₀ ≠ ⊤ := by
      obtain ⟨M, hM_ne_top, hM_le⟩ := hφ_bound hK₀c
      have hsupp : ∀ z : L ⧸ R₁, φ K₀ z ≤ (π '' K₀).indicator (fun _ ↦ M) z := fun z ↦ by
        by_cases hz : z ∈ π '' K₀
        · rw [Set.indicator_of_mem hz]; exact hM_le z
        · rw [Set.indicator_of_notMem hz]
          have hemp : {t : ℝ | Φ (z, t) ∈ K₀} = ∅ := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro ht
            apply hz
            refine ⟨Φ (z, t), ht, ?_⟩
            change π (σ z * LieSpace.exp (t • v)) = z
            have h1 : π (LieSpace.exp (t • v)) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr (hexp_v_mem t)
            rw [map_mul, hπσ, h1, mul_one]
          dsimp only [φ]; rw [hemp, measure_empty]
      have hlt : μ_lift K₀ < ⊤ := by
        rw [hμ_lift_eq_lintegral hK₀c]
        calc ∫⁻ z, φ K₀ z ∂ν' ≤ ∫⁻ z, (π '' K₀).indicator (fun _ ↦ M) z ∂ν' :=
              lintegral_mono hsupp
          _ = M * ν' (π '' K₀) :=
              lintegral_indicator_const (hK₀c.image hπ_cont).isClosed.measurableSet M
          _ < ⊤ := ENNReal.mul_lt_top hM_ne_top.lt_top (hK₀c.image hπ_cont).measure_lt_top
      exact hlt.ne
    exact Measure.isHaarMeasure_of_isCompact_nonempty_interior μ_lift K₀ hK₀c hK₀_int
      hK₀_ne0 hK₀_ne_top
  -- Step 4: Uniqueness of Haar measure gives `ν = α • μ_lift` for `α : ℝ≥0`.
  have hν_eq : ν = Measure.haarScalarFactor ν μ_lift • μ_lift :=
    Measure.isMulLeftInvariant_eq_smul ν μ_lift
  let α : ℝ≥0 := Measure.haarScalarFactor ν μ_lift
  let ν'₀ : Measure (L ⧸ R₁) := (α : ℝ≥0∞) • ν'
  have hν'₀_inv : Measure.IsMulLeftInvariant ν'₀ := by
    refine ⟨fun z ↦ ?_⟩
    change ((α : ℝ≥0∞) • ν').map (z * ·) = (α : ℝ≥0∞) • ν'
    rw [Measure.map_smul, map_mul_left_eq_self]
    exact (continuous_const_mul z).measurable.aemeasurable
  have hν'₀_fin : IsFiniteMeasureOnCompacts ν'₀ := by
    refine ⟨fun K hKc ↦ ?_⟩
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hKc.measure_lt_top
  -- Step 5: Superlevel compactness, measurability, and layer-cake disintegration of `ν`.
  have hsuper_comp : ∀ {A : Set L}, IsCompact A → ∀ {r : ℝ}, 0 < r →
      IsCompact {z : L ⧸ R₁ | ENNReal.ofReal r ≤ φ A z} := by
    intro A hAc r hr
    let S : Set (L ⧸ R₁) := {z | ENNReal.ofReal r ≤ φ A z}
    have hS_sub : S ⊆ π '' A := by
      intro z hz
      by_contra hnot
      have hemp : {t : ℝ | Φ (z, t) ∈ A} = ∅ := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ht
        apply hnot
        refine ⟨Φ (z, t), ht, ?_⟩
        change π (σ z * LieSpace.exp (t • v)) = z
        have h1 : π (LieSpace.exp (t • v)) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hexp_v_mem t)
        rw [map_mul, hπσ, h1, mul_one]
      have h0 : φ A z = 0 := by dsimp only [φ]; rw [hemp, measure_empty]
      exact not_lt_of_ge (h0 ▸ hz) (ENNReal.ofReal_pos.mpr hr)
    have hS_closed : IsClosed S := by
      refine IsSeqClosed.isClosed fun zn z hzn htend ↦ ?_
      choose a haA haπ using fun n ↦ hS_sub (hzn n)
      obtain ⟨a₀, ha₀A, ψ, hψ_mono, hψ_lim⟩ := hAc.isSeqCompact haA
      have hz_eq : π a₀ = z :=
        tendsto_nhds_unique ((hπ_cont.continuousAt.tendsto).comp hψ_lim)
          (by simpa only [Function.comp_def, haπ] using htend.comp hψ_mono.tendsto_atTop)
      let B₀ : Set ℝ := (fun t : ℝ ↦ LieSpace.exp (t • v)) ⁻¹' (A⁻¹ * A)
      have hB₀_fin : volume B₀ ≠ ⊤ := (hemb.isCompact_preimage (hAc.inv.mul hAc)).measure_lt_top.ne
      let E : ℕ → Set ℝ := fun k ↦ {t : ℝ | a (ψ k) * LieSpace.exp (t • v) ∈ A}
      let Elim : Set ℝ := {t : ℝ | a₀ * LieSpace.exp (t • v) ∈ A}
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
        (hAc.isClosed.preimage (continuous_const.mul hexp_v_cont)).measurableSet
      have hE_sub : ∀ k, E k ⊆ B₀ := fun k t ht ↦ by
        simp only [B₀, Set.mem_preimage]
        have heq : LieSpace.exp (t • v) = (a (ψ k))⁻¹ * (a (ψ k) * LieSpace.exp (t • v)) := by
          group
        rw [heq]
        exact Set.mul_mem_mul (Set.inv_mem_inv.mpr (haA (ψ k))) ht
      have hlim_sub : (⋂ m : ℕ, ⋃ k ≥ m, E k) ⊆ Elim := by
        intro t ht
        have hfreq : ∃ᶠ k in atTop, a (ψ k) * LieSpace.exp (t • v) ∈ A := by
          rw [Filter.frequently_atTop]
          intro m
          have hm := Set.mem_iInter.mp ht m
          simp only [Set.mem_iUnion, exists_prop] at hm
          exact hm
        exact hAc.isClosed.mem_of_frequently_of_tendsto hfreq (hψ_lim.mul tendsto_const_nhds)
      have hc_le : ∀ k, ENNReal.ofReal r ≤ volume (E k) := fun k ↦ by
        have h1 : ENNReal.ofReal r ≤ φ A (zn (ψ k)) := hzn (ψ k)
        rwa [← haπ (ψ k), hφ_eq] at h1
      have hres := measure_le_of_limsup_subset volume hB₀_fin hE_meas hE_sub hlim_sub hc_le
      change ENNReal.ofReal r ≤ φ A z
      rwa [← hz_eq, hφ_eq]
    exact (hAc.image hπ_cont).of_isClosed_subset hS_closed hS_sub
  let f : Set L → (L ⧸ R₁) → ℝ := fun A z ↦ (φ A z).toReal
  have hf_meas : ∀ {A : Set L}, IsCompact A → Measurable (f A) := by
    intro A hAc
    obtain ⟨M, hM_ne_top, hM_le⟩ := hφ_bound hAc
    refine measurable_of_Ici fun r ↦ ?_
    by_cases hr : 0 < r
    · have heq : f A ⁻¹' Set.Ici r = {z : L ⧸ R₁ | ENNReal.ofReal r ≤ φ A z} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, f]
        exact (ENNReal.ofReal_le_iff_le_toReal
          (ne_top_of_le_ne_top hM_ne_top (hM_le z))).symm
      rw [heq]
      exact (hsuper_comp hAc hr).isClosed.measurableSet
    · have heq : f A ⁻¹' Set.Ici r = Set.univ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true, f]
        exact le_trans (not_lt.mp hr) ENNReal.toReal_nonneg
      rw [heq]
      exact MeasurableSet.univ
  have hdisint : ∀ {A : Set L}, IsCompact A →
      ν A = ∫⁻ r in Set.Ioi (0 : ℝ), ν'₀ {z : L ⧸ R₁ | r ≤ f A z} := by
    intro A hAc
    obtain ⟨M, hM_ne_top, hM_le⟩ := hφ_bound hAc
    have hφ_ofReal : ∀ z : L ⧸ R₁, φ A z = ENNReal.ofReal (f A z) := fun z ↦
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hM_ne_top (hM_le z))).symm
    calc ν A = (α • μ_lift) A := congrArg (fun μ : Measure L ↦ μ A) hν_eq
      _ = (α : ℝ≥0∞) * μ_lift A := by rw [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def,
          smul_eq_mul]
      _ = (α : ℝ≥0∞) * ∫⁻ z : L ⧸ R₁, φ A z ∂ν' := by rw [hμ_lift_eq_lintegral hAc]
      _ = ∫⁻ z : L ⧸ R₁, φ A z ∂ν'₀ := by rw [← smul_eq_mul, ← lintegral_smul_measure]
      _ = ∫⁻ z : L ⧸ R₁, ENNReal.ofReal (f A z) ∂ν'₀ := by simp_rw [hφ_ofReal]
      _ = ∫⁻ r in Set.Ioi (0 : ℝ), ν'₀ {z : L ⧸ R₁ | r ≤ f A z} :=
          lintegral_eq_lintegral_meas_le ν'₀
            (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (hf_meas hAc).aemeasurable
  -- Step 6: 1D Brunn–Minkowski fiber doubling `S_r⁻¹ * S_r ⊆ {z | 2 * r ≤ f (U⁻¹ * U) z}`.
  obtain ⟨MU, hMU_ne_top, hMU_le⟩ := hφ_bound hUc
  obtain ⟨MU2, hMU2_ne_top, hMU2_le⟩ := hφ_bound (hUc.inv.mul hUc)
  have hfib_comp : ∀ (x : L), IsCompact {t : ℝ | x * LieSpace.exp (t • v) ∈ U} := fun x ↦ by
    by_cases hne : {t : ℝ | x * LieSpace.exp (t • v) ∈ U}.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      let S : Set ℝ := (fun s : ℝ ↦ LieSpace.exp (s • v)) ⁻¹' (U⁻¹ * U)
      have hSc : IsCompact S := hemb.isCompact_preimage (hUc.inv.mul hUc)
      have hsub : {t : ℝ | x * LieSpace.exp (t • v) ∈ U} ⊆ (t₀ + ·) '' S := fun t ht ↦ by
        refine ⟨t - t₀, ?_, by ring⟩
        simp only [S, Set.mem_preimage]
        have hdiff : LieSpace.exp ((t - t₀) • v) =
            (x * LieSpace.exp (t₀ • v))⁻¹ * (x * LieSpace.exp (t • v)) := by
          rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, sub_eq_add_neg, add_comm,
            ← hexp_v_add, neg_smul, LieSpace.exp_neg]
        rw [hdiff]
        exact Set.mul_mem_mul (Set.inv_mem_inv.mpr ht₀) ht
      exact (hSc.image (continuous_const.add continuous_id)).of_isClosed_subset
        (hUc.isClosed.preimage (continuous_const.mul hexp_v_cont)) hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]; exact isCompact_empty
  have hsub_fib : ∀ {r : ℝ}, 0 < r →
      {z : L ⧸ R₁ | r ≤ f U z}⁻¹ * {z : L ⧸ R₁ | r ≤ f U z} ⊆
        {z : L ⧸ R₁ | 2 * r ≤ f (U⁻¹ * U) z} := by
    intro r hr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    have hmem1 : ENNReal.ofReal r ≤ φ U (π g₁⁻¹) := by
      have hx' : r ≤ f U (π g₁)⁻¹ := Set.mem_inv.mp hx
      have hinv_eq : (π g₁)⁻¹ = π g₁⁻¹ := (map_inv π g₁).symm
      rw [hinv_eq] at hx'
      exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top hMU_ne_top (hMU_le _))).mpr hx'
    have hmem2 : ENNReal.ofReal r ≤ φ U (π g₂) :=
      (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top hMU_ne_top (hMU_le _))).mpr hy
    rw [hφ_eq] at hmem1 hmem2
    let A₁ : Set ℝ := {t : ℝ | g₁⁻¹ * LieSpace.exp (t • v) ∈ U}
    let A₂ : Set ℝ := {t : ℝ | g₂ * LieSpace.exp (t • v) ∈ U}
    change ENNReal.ofReal r ≤ volume A₁ at hmem1
    change ENNReal.ofReal r ≤ volume A₂ at hmem2
    have hA₁ne : A₁.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hmem1
      exact not_lt_of_ge hmem1 (ENNReal.ofReal_pos.mpr hr)
    have hA₂ne : A₂.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hmem2
      exact not_lt_of_ge hmem2 (ENNReal.ofReal_pos.mpr hr)
    have hsub_R : A₂ - A₁ ⊆ {t : ℝ | (g₁ * g₂) * LieSpace.exp (t • v) ∈ U⁻¹ * U} := by
      rintro _ ⟨t₂, ht₂, t₁, ht₁, rfl⟩
      simp only [Set.mem_ofPred_eq]
      have hprod : (g₁⁻¹ * LieSpace.exp (t₁ • v))⁻¹ * (g₂ * LieSpace.exp (t₂ • v)) =
          (g₁ * g₂) * LieSpace.exp ((t₂ - t₁) • v) := by
        rw [mul_inv_rev, inv_inv, ← LieSpace.exp_neg, ← neg_smul, mul_assoc,
          ← mul_assoc (LieSpace.exp ((-t₁) • v)) g₁, hexp_v_cent (-t₁) g₁,
          mul_assoc g₁, ← mul_assoc (LieSpace.exp ((-t₁) • v)) g₂, hexp_v_cent (-t₁) g₂,
          mul_assoc g₂, hexp_v_add, ← mul_assoc g₁ g₂]
        congr 2; ring_nf
      rw [← hprod]
      exact Set.mul_mem_mul (Set.inv_mem_inv.mpr ht₁) ht₂
    have h2r : ENNReal.ofReal (2 * r) ≤ φ (U⁻¹ * U) (π g₁ * π g₂) := by
      rw [← map_mul, hφ_eq]
      calc ENNReal.ofReal (2 * r) = ENNReal.ofReal r + ENNReal.ofReal r := by
            rw [two_mul, ENNReal.ofReal_add (le_of_lt hr) (le_of_lt hr)]
        _ ≤ volume A₁ + volume A₂ := add_le_add hmem1 hmem2
        _ ≤ volume (A₂ - A₁) :=
            volume_add_le_volume_sub (hfib_comp g₁⁻¹) hA₁ne (hfib_comp g₂) hA₂ne
        _ ≤ volume {t : ℝ | (g₁ * g₂) * LieSpace.exp (t • v) ∈ U⁻¹ * U} := measure_mono hsub_R
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top hMU2_ne_top (hMU2_le _))).mp h2r
  -- Step 7: Integrate and apply the `s = 2 * r` layer-cake rescaling identity.
  rw [hdisint hUc, hdisint (hUc.inv.mul hUc), mul_assoc, ← lintegral_const_mul' _ _ hc_ne_top]
  have hmeas_g : Measurable (fun s : ℝ ↦ ν'₀ {z : L ⧸ R₁ | s ≤ f (U⁻¹ * U) z}) :=
    Antitone.measurable fun s₁ s₂ hle ↦ measure_mono fun z hz ↦ le_trans hle hz
  rw [← lintegral_comp_two_mul_Ioi hmeas_g]
  refine mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_) zero_le
  have hSr_eq : {z : L ⧸ R₁ | r ≤ f U z} = {z : L ⧸ R₁ | ENNReal.ofReal r ≤ φ U z} := by
    ext z; simp only [Set.mem_ofPred_eq, f]
    exact (ENNReal.ofReal_le_iff_le_toReal
      (ne_top_of_le_ne_top hMU_ne_top (hMU_le z))).symm
  have hSr_comp : IsCompact {z : L ⧸ R₁ | r ≤ f U z} := hSr_eq ▸ hsuper_comp hUc hr
  exact le_trans (hdoub ν'₀ _ hSr_comp) (measure_mono (hsub_fib hr))

end QuotientDoubling

/-! ### Sharp Nilpotent Lie Volume Doubling Theorem -/

section MainVolumeDoubling

private lemma isNilpotentOfStep_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {s : ℕ} (hnil : IsNilpotentOfStep G s) :
    IsNilpotentOfStep (G ⧸ N) s := by
  rw [isNilpotentOfStep_iff_lowerCentralSeries_eq_bot] at hnil ⊢
  have hmap : ∀ k : ℕ, (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k =
      ((⊤ : Subgroup G).lowerCentralSeries k).map (QuotientGroup.mk' N) := fun k ↦ by
    induction k with
    | zero =>
      simp only [lowerCentralSeries_zero]
      exact (Subgroup.map_top_of_surjective (QuotientGroup.mk' N)
        QuotientGroup.mk_surjective).symm
    | succ n ih =>
      simp only [lowerCentralSeries_succ, ih]
      rw [← Subgroup.map_top_of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective,
        ← Subgroup.map_commutator]
  rw [hmap s, hnil, Subgroup.map_bot]

private lemma hasNoSmallSubgroups_of_gleasonFrame {G : Type*} [Group G] [TopologicalSpace G]
    (D : GleasonFrame G) :
    TopologicalGroup.HasNoSmallSubgroups G := by
  refine ⟨D.U₀, D.mem_nhds_U₀, fun H hH ↦ D.nss4 H fun x hx ↦ ?_⟩
  have h1 : (1 : G) ∈ D.U₀ := mem_of_mem_nhds D.mem_nhds_U₀
  have hpow : x = x * 1 * 1 * 1 := by group
  rw [hpow, pow_succ, pow_succ, pow_succ, pow_one]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul (hH hx) h1) h1) h1

private lemma continuous_quotientBot {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    Continuous (QuotientGroup.quotientBot (G := G)) ∧
      Continuous (QuotientGroup.quotientBot (G := G)).symm := by
  have hsymm : Continuous (QuotientGroup.quotientBot (G := G)).symm :=
    QuotientGroup.continuous_mk
  have hq : Topology.IsQuotientMap (QuotientGroup.mk' (⊥ : Subgroup G)) :=
    QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
      QuotientGroup.mk_surjective
  have hf : Continuous (QuotientGroup.quotientBot (G := G)) := by
    rw [hq.continuous_iff]
    exact continuous_id
  exact ⟨hf, hsymm⟩

private lemma exists_compact_central_quot_doubling_aux.{u} (d : ℕ) :
    ∀ {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
      [LocallyCompactSpace L] [FirstCountableTopology L] [ConnectedSpace L]
      (D : GleasonFrame L) {s : ℕ}, IsNilpotentOfStep L s →
      Module.finrank ℝ (LieSpace D) = d →
      ∃ (T : Subgroup L) (_ : T.Normal) (m : ℕ),
        T ≤ Subgroup.center L ∧ IsCompact (T : Set L) ∧
        (∀ hT_comp : IsCompact (T : Set L),
          let _ : T2Space (L ⧸ T) := t2Space_quotient_of_isClosed T hT_comp.isClosed
          let _ : LocallyCompactSpace (L ⧸ T) := locallyCompactSpace_quotient T
          let _ : FirstCountableTopology (L ⧸ T) := firstCountableTopology_quotient T
          TopologicalGroup.HasNoSmallSubgroups (L ⧸ T) ∧
          ∃ D' : GleasonFrame (L ⧸ T), Module.finrank ℝ (LieSpace D') = m) ∧
        (∀ [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
            [Measure.IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
            {U : Set L}, IsCompact U → (2 : ℝ≥0∞) ^ m * ν U ≤ ν (U⁻¹ * U)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L _ _ _ _ _ _ _ D s hnil hdim
    have hSC : SecondCountableTopology L :=
      (LieSpace.exists_countable_cover_and_secondCountable D isOpen_univ trivial).2
    by_cases hd0 : d = 0
    · -- Base case `d = 0`: take `T = ⊥`, `m = 0`.
      subst hd0
      have hbot_comp : IsCompact ((⊥ : Subgroup L) : Set L) := by simp [Subgroup.coe_bot]
      refine ⟨⊥, inferInstance, 0, bot_le, hbot_comp, fun _ ↦ ?_, ?_⟩
      · let _ : T2Space (L ⧸ (⊥ : Subgroup L)) :=
          t2Space_quotient_of_isClosed ⊥ hbot_comp.isClosed
        let _ : LocallyCompactSpace (L ⧸ (⊥ : Subgroup L)) := locallyCompactSpace_quotient ⊥
        let _ : FirstCountableTopology (L ⧸ (⊥ : Subgroup L)) := firstCountableTopology_quotient ⊥
        obtain ⟨he, hes⟩ := continuous_quotientBot (G := L)
        have hNSS : TopologicalGroup.HasNoSmallSubgroups (L ⧸ (⊥ : Subgroup L)) :=
          hasNoSmallSubgroups_of_continuous_mulEquiv (QuotientGroup.quotientBot (G := L)).symm
            hes he (hasNoSmallSubgroups_of_gleasonFrame D)
        obtain ⟨D'⟩ := exists_gleasonFrame hNSS
        exact ⟨hNSS, D',
          (LieSpace.finrank_eq_of_continuous_mulEquiv D' D
            (QuotientGroup.quotientBot (G := L)) he hes).trans hdim⟩
      · intro _ _ ν _ _ U _
        rw [pow_zero, one_mul]
        by_cases hUne : U.Nonempty
        · obtain ⟨u₀, hu₀⟩ := hUne
          have hsub : (u₀ * ·) ⁻¹' U ⊆ U⁻¹ * U := fun x hx ↦ by
            have heq : x = u₀⁻¹ * (u₀ * x) := by group
            rw [heq]
            exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hu₀) hx
          calc ν U = ν ((u₀ * ·) ⁻¹' U) := (measure_preimage_mul ν u₀ U).symm
            _ ≤ ν (U⁻¹ * U) := measure_mono hsub
        · rw [Set.not_nonempty_iff_eq_empty] at hUne
          rw [hUne, measure_empty]; exact zero_le
    · -- Positive-dimensional case `0 < d`: apply the structure dichotomy.
      have hd_pos : 0 < Module.finrank ℝ (LieSpace D) := hdim.symm ▸ Nat.pos_of_ne_zero hd0
      rcases LieSpace.exists_compact_central_or_real_central D hnil hd_pos with
        ⟨V, N, hN_norm, r₀, hV_pos, hV_cent, hN_cent, hN_comp, hN_eq, hr₀_pos, hN_ball⟩ |
        ⟨v, R₁, hR₁_norm, r₀, hv_cent, hv_ne, hR₁_cent, hR₁_closed, hR₁_eq, hr₀_pos, hR₁_ball,
          hemb, hT₁_no1p⟩
      · -- Branch 1: nontrivial compact central quotient `L ⧸ N`.
        let _ : T2Space (L ⧸ N) := t2Space_quotient_of_isClosed N hN_comp.isClosed
        let _ : LocallyCompactSpace (L ⧸ N) := locallyCompactSpace_quotient N
        let _ : FirstCountableTopology (L ⧸ N) := firstCountableTopology_quotient N
        let _ : ConnectedSpace (L ⧸ N) :=
          QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
        obtain ⟨-, -, -, hNSS_N, hdim_N⟩ :=
          LieSpace.central_quotient_lie_structure D hV_cent hN_comp.isClosed hN_eq hr₀_pos hN_ball
        obtain ⟨D₁⟩ := exists_gleasonFrame hNSS_N
        have hd₁_lt : Module.finrank ℝ (LieSpace D₁) < d := by
          have hsum := hdim_N D₁
          omega
        obtain ⟨T₁, hT₁_norm, m, hT₁_cent, hT₁_comp, hT₁_lie, hT₁_doub⟩ :=
          ih (Module.finrank ℝ (LieSpace D₁)) hd₁_lt D₁ (isNilpotentOfStep_quotient N hnil) rfl
        -- Lift `T₁` to `T := T₁.comap (mk' N) ≤ center L`.
        let T : Subgroup L := T₁.comap (QuotientGroup.mk' N)
        have hT_comp : IsCompact (T : Set L) :=
          isCompact_preimage_quotient_mk N hN_comp hT₁_comp
        have hT_cent : T ≤ Subgroup.center L :=
          LieSpace.isCentral_of_isCompact_subgroup D hnil hT_comp
        have hT_norm : T.Normal := Subgroup.normal_of_le_center hT_cent
        refine ⟨T, hT_norm, m, hT_cent, hT_comp, fun _ ↦ ?_, ?_⟩
        · let _ : T2Space (L ⧸ T) := t2Space_quotient_of_isClosed T hT_comp.isClosed
          let _ : LocallyCompactSpace (L ⧸ T) := locallyCompactSpace_quotient T
          let _ : FirstCountableTopology (L ⧸ T) := firstCountableTopology_quotient T
          let _ : T2Space ((L ⧸ N) ⧸ T₁) := t2Space_quotient_of_isClosed T₁ hT₁_comp.isClosed
          let _ : LocallyCompactSpace ((L ⧸ N) ⧸ T₁) := locallyCompactSpace_quotient T₁
          let _ : FirstCountableTopology ((L ⧸ N) ⧸ T₁) := firstCountableTopology_quotient T₁
          obtain ⟨hNSS₂, D₂, hD₂_dim⟩ := hT₁_lie hT₁_comp
          -- Construct topological isomorphism `e : L ⧸ T ≃* (L ⧸ N) ⧸ T₁`.
          let φ : L ⧸ T →* (L ⧸ N) ⧸ T₁ :=
            QuotientGroup.lift T ((QuotientGroup.mk' T₁).comp (QuotientGroup.mk' N))
              fun x hx ↦ (QuotientGroup.eq_one_iff _).mpr hx
          let ψ₀ : L ⧸ N →* L ⧸ T :=
            QuotientGroup.lift N (QuotientGroup.mk' T) fun x hx ↦
              (QuotientGroup.eq_one_iff _).mpr (by
                change QuotientGroup.mk x ∈ T₁
                rw [(QuotientGroup.eq_one_iff _).mpr hx]
                exact T₁.one_mem)
          let ψ : (L ⧸ N) ⧸ T₁ →* L ⧸ T :=
            QuotientGroup.lift T₁ ψ₀ fun z hz ↦ by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
              exact (QuotientGroup.eq_one_iff _).mpr hz
          let e : (L ⧸ T) ≃* ((L ⧸ N) ⧸ T₁) :=
            { toFun := φ
              invFun := ψ
              left_inv := fun z ↦ by
                obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
                rfl
              right_inv := fun w ↦ by
                obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective w
                obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
                rfl
              map_mul' := φ.map_mul }
          have hqT : Topology.IsQuotientMap (QuotientGroup.mk' T) :=
            QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
              QuotientGroup.mk_surjective
          have hqN : Topology.IsQuotientMap (QuotientGroup.mk' N) :=
            QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
              QuotientGroup.mk_surjective
          have hqT₁ : Topology.IsQuotientMap (QuotientGroup.mk' T₁) :=
            QuotientGroup.isOpenMap_coe.isQuotientMap QuotientGroup.continuous_mk
              QuotientGroup.mk_surjective
          have he_cont : Continuous e := by
            rw [hqT.continuous_iff]
            have hcomp : (⇑e ∘ ⇑(QuotientGroup.mk' T)) =
                (QuotientGroup.mk (s := T₁) ∘ QuotientGroup.mk (s := N)) := rfl
            rw [hcomp]
            exact QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
          have hψ₀_cont : Continuous ψ₀ := by
            rw [hqN.continuous_iff]
            exact QuotientGroup.continuous_mk
          have hes_cont : Continuous e.symm := by
            rw [hqT₁.continuous_iff]
            exact hψ₀_cont
          have hNSS_T : TopologicalGroup.HasNoSmallSubgroups (L ⧸ T) :=
            hasNoSmallSubgroups_of_continuous_mulEquiv e.symm hes_cont he_cont hNSS₂
          obtain ⟨D'⟩ := exists_gleasonFrame hNSS_T
          exact ⟨hNSS_T, D',
            (LieSpace.finrank_eq_of_continuous_mulEquiv D' D₂ e he_cont hes_cont).trans hD₂_dim⟩
        · intro _ _ ν _ _ U hUc
          exact measure_doubling_of_compact_central_quot N hN_cent hN_comp (c := (2 : ℝ≥0∞) ^ m)
            (ENNReal.pow_ne_top (by norm_num))
            (by intro _ _ _ ν' _ _ K hKc; exact hT₁_doub ν' hKc) ν hUc
      · -- Branch 2: closed central `ℝ`-line `R₁ = exp '' (ℝ • v)` with 0-dim compact central
        -- subgroups in `L ⧸ R₁`.
        let V : Submodule ℝ (LieSpace D) := Submodule.span ℝ ({v} : Set (LieSpace D))
        have hV_cent : V ≤ LieSpace.centralLieSpace D :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_cent)
        have hV_dim : Module.finrank ℝ V = 1 := finrank_span_singleton hv_ne
        let _ : T2Space (L ⧸ R₁) := t2Space_quotient_of_isClosed R₁ hR₁_closed
        let _ : LocallyCompactSpace (L ⧸ R₁) := locallyCompactSpace_quotient R₁
        let _ : FirstCountableTopology (L ⧸ R₁) := firstCountableTopology_quotient R₁
        let _ : ConnectedSpace (L ⧸ R₁) :=
          QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
        obtain ⟨W, hVW, ⟨r₂, hr₂_pos, hUQ_open, h1UQ, hUQ_inj, hUQ_open_sub⟩, hNSS_R₁, hdim_R₁⟩ :=
          LieSpace.central_quotient_lie_structure D hV_cent hR₁_closed hR₁_eq hr₀_pos hR₁_ball
        obtain ⟨D₁⟩ := exists_gleasonFrame hNSS_R₁
        have hd₁_eq : Module.finrank ℝ (LieSpace D₁) + 1 = d := by
          have hsum := hdim_R₁ D₁
          omega
        have hd₁_lt : Module.finrank ℝ (LieSpace D₁) < d := by omega
        obtain ⟨T₁, hT₁_norm, m₁, hT₁_cent, hT₁_comp, hT₁_lie, hT₁_doub⟩ :=
          ih (Module.finrank ℝ (LieSpace D₁)) hd₁_lt D₁ (isNilpotentOfStep_quotient R₁ hnil) rfl
        let _ : T2Space ((L ⧸ R₁) ⧸ T₁) := t2Space_quotient_of_isClosed T₁ hT₁_comp.isClosed
        let _ : LocallyCompactSpace ((L ⧸ R₁) ⧸ T₁) := locallyCompactSpace_quotient T₁
        let _ : FirstCountableTopology ((L ⧸ R₁) ⧸ T₁) := firstCountableTopology_quotient T₁
        obtain ⟨-, D₂, hD₂_dim⟩ := hT₁_lie hT₁_comp
        -- The differential `dπ₁ : LieSpace D₁ →ₗ[ℝ] LieSpace D₂` is injective, so `d - 1 ≤ m₁`.
        let dπ₁ : LieSpace D₁ →ₗ[ℝ] LieSpace D₂ :=
          LieSpace.mapHom D₁ D₂ (QuotientGroup.mk' T₁) QuotientGroup.continuous_mk
        have hdπ₁_inj : Function.Injective dπ₁ := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          refine hT₁_no1p hR₁_closed D₁ T₁ hT₁_cent hT₁_comp y fun t ↦ ?_
          rw [← QuotientGroup.eq_one_iff]
          have hval := congrArg (fun z : LieSpace D₂ ↦ z.val t) hy
          change (QuotientGroup.mk' T₁) (LieSpace.exp (t • y)) = 1
          rw [LieSpace.exp_smul]
          exact hval
        have hd_le_m₁ : d ≤ m₁ + 1 := by
          have hfin_le : Module.finrank ℝ (LieSpace D₁) ≤ Module.finrank ℝ (LieSpace D₂) :=
            LinearMap.finrank_le_finrank_of_injective hdπ₁_inj
          omega
        -- Return `T = ⊥` and `m = d`.
        have hbot_comp : IsCompact ((⊥ : Subgroup L) : Set L) := by simp [Subgroup.coe_bot]
        refine ⟨⊥, inferInstance, d, bot_le, hbot_comp, fun _ ↦ ?_, ?_⟩
        · let _ : T2Space (L ⧸ (⊥ : Subgroup L)) :=
            t2Space_quotient_of_isClosed ⊥ hbot_comp.isClosed
          let _ : LocallyCompactSpace (L ⧸ (⊥ : Subgroup L)) := locallyCompactSpace_quotient ⊥
          let _ : FirstCountableTopology (L ⧸ (⊥ : Subgroup L)) :=
            firstCountableTopology_quotient ⊥
          obtain ⟨he, hes⟩ := continuous_quotientBot (G := L)
          have hNSS : TopologicalGroup.HasNoSmallSubgroups (L ⧸ (⊥ : Subgroup L)) :=
            hasNoSmallSubgroups_of_continuous_mulEquiv (QuotientGroup.quotientBot (G := L)).symm
              hes he (hasNoSmallSubgroups_of_gleasonFrame D)
          obtain ⟨D'⟩ := exists_gleasonFrame hNSS
          exact ⟨hNSS, D',
            (LieSpace.finrank_eq_of_continuous_mulEquiv D' D
              (QuotientGroup.quotientBot (G := L)) he hes).trans hdim⟩
        · intro _ _ ν _ _ U hUc
          have hlift := measure_doubling_of_real_central_quot D hv_cent hv_ne hR₁_cent hR₁_closed
            hR₁_eq hemb hVW hr₂_pos hUQ_open h1UQ hUQ_inj hUQ_open_sub (c := (2 : ℝ≥0∞) ^ m₁)
            (ENNReal.pow_ne_top (by norm_num))
            (by intro _ _ _ ν' _ _ K hKc; exact hT₁_doub ν' hKc) ν hUc
          have hpow_le : (2 : ℝ≥0∞) ^ d ≤ 2 * (2 : ℝ≥0∞) ^ m₁ := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ (by norm_num) hd_le_m₁
          exact le_trans (mul_le_mul_of_nonneg_right hpow_le (zero_le)) hlift

/-- **Sharp Haar Doubling for Connected Nilpotent Lie Groups**: every connected locally compact
Hausdorff first-countable nilpotent group `L` equipped with a `GleasonFrame` admits a compact
central subgroup `T ≤ center L` such that `L ⧸ T` has no small subgroups and a `GleasonFrame` of
dimension `m`, and every left-invariant locally finite Borel measure `ν` on `L` satisfies
`2 ^ m * ν U ≤ ν (U⁻¹ * U)` for every compact `U ⊆ L`. -/
theorem exists_compact_central_quot_doubling.{u}
    {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [LocallyCompactSpace L] [FirstCountableTopology L] [ConnectedSpace L]
    (D : GleasonFrame L) {s : ℕ} (hnil : IsNilpotentOfStep L s) :
    ∃ (T : Subgroup L) (_ : T.Normal) (m : ℕ),
      T ≤ Subgroup.center L ∧ IsCompact (T : Set L) ∧
      (∀ hT_comp : IsCompact (T : Set L),
        let _ : T2Space (L ⧸ T) := t2Space_quotient_of_isClosed T hT_comp.isClosed
        let _ : LocallyCompactSpace (L ⧸ T) := locallyCompactSpace_quotient T
        let _ : FirstCountableTopology (L ⧸ T) := firstCountableTopology_quotient T
        TopologicalGroup.HasNoSmallSubgroups (L ⧸ T) ∧
        ∃ D' : GleasonFrame (L ⧸ T), Module.finrank ℝ (LieSpace D') = m) ∧
      (∀ [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
          [Measure.IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
          {U : Set L}, IsCompact U → (2 : ℝ≥0∞) ^ m * ν U ≤ ν (U⁻¹ * U)) :=
  exists_compact_central_quot_doubling_aux (Module.finrank ℝ (LieSpace D)) D hnil rfl

end MainVolumeDoubling

end Group

end

