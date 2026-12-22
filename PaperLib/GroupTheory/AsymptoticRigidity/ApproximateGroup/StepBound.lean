module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.NilpotentCore
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.NilpotentVolume

/-!
# Sharp Breuillard–Green–Tao Nilpotency Step Bound

This module upgrades the dimension-step nilpotency bound `d = dim(M.L)` of `NilpotentCore.lean` to
the sharp Breuillard–Green–Tao step bound `s ≤ 6 ⌊log₂ K⌋ + 6` while preserving
`S.B n ⊆ A n ^ 4`:

* `Group.secondCountableTopology_openSubgroup_of_lieQuotient`: every open subgroup `M.G₀` of a
  `LieQuotient seq` is second-countable.
* `Group.measure_doubling_of_compact_normal_quot`: lifting Haar volume doubling from `M.L` back to
  `M.G₀` across a compact normal kernel `M.q.ker` (without assuming centrality).
* `Group.LieQuotient.two_pow_le_K_sq_of_doubling`: slicing `E = π(A*) ⊆ seq.Model` across
  `M.G₀`-cosets yields `2 ^ m ≤ seq.K ^ 2`.
* `Group.ApproxSeq.exists_sharp_nilpotent_ballQuotient`: double-sandwiching `M` with `M' = M ⧸ T`
  and applying uniform `T`-conjugation control yields `IsNilpotentOfStep Q_n (m + 1)` with
  `((m + 1 : ℕ) : ℤ) ≤ 6 * ⌊Real.logb 2 seq.K⌋ + 6` and `S.B n ⊆ seq.A n ^ 4` a.e.
-/

@[expose] public section

open Filter Topology Set Subgroup MeasureTheory
open scoped Pointwise BigOperators ENNReal NNReal commutatorElement

namespace Group

/-! ### Second-Countability and Compact-Normal Haar Doubling Lift on `M.G₀` -/

section OpenSubgroupMeasure

/-- Local copy: existence of a countable compact covering of a locally compact second-countable
Hausdorff space. -/
private lemma exists_compact_covering_of_lcsc (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    ∃ s : ℕ → Set X, (∀ n, IsCompact (s n)) ∧ ⋃ n, s n = Set.univ := by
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
    refine ⟨fun n ↦ closure (f n), fun n ↦ ?_, ?_⟩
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
  · refine ⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty, ?_⟩
    ext x; exact (hne ⟨x⟩).elim

/-- Local copy: every locally finite measure on a locally compact second-countable Hausdorff space
is σ-finite. -/
private lemma sigmaFinite_of_lcsc {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ := by
  obtain ⟨s, hsc, hsuniv⟩ := exists_compact_covering_of_lcsc X
  exact ⟨⟨{ set := s
            set_mem := fun _ ↦ trivial
            finite := fun n ↦ (hsc n).measure_lt_top
            spanning := hsuniv }⟩⟩

/-- Local copy: reverse Fatou bound for measurable subsets of a finite-measure ambient set. -/
private lemma measure_le_of_limsup_subset' {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B₀ : Set X} (hB₀ : μ B₀ ≠ ⊤) {E : ℕ → Set X} {Elim : Set X}
    (hE_meas : ∀ n, MeasurableSet (E n)) (hE_sub : ∀ n, E n ⊆ B₀)
    (hlim_sub : (⋂ m : ℕ, ⋃ n ≥ m, E n) ⊆ Elim)
    {c : ℝ≥0∞} (hc : ∀ n, c ≤ μ (E n)) :
    c ≤ μ Elim := by
  let U : ℕ → Set X := fun m ↦ ⋃ n ≥ m, E n
  have hU_meas : ∀ m, NullMeasurableSet (U m) μ := fun m ↦
    (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE_meas n).nullMeasurableSet
  have hU_anti : Antitone U := fun m₁ m₂ h₁₂ x hx ↦ by
    simp only [U, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, le_trans h₁₂ hn, hxn⟩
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

/-- The open subgroup `M.G₀` of any `LieQuotient seq` is second-countable (since `M.L` is
second-countable locally compact, `M.q` is proper, and `seq.Model` has a countable neighborhood
basis at `1`). -/
theorem secondCountableTopology_openSubgroup_of_lieQuotient {seq : ApproxSeq}
    (M : LieQuotient seq) : SecondCountableTopology M.G₀ := by
  classical
  let _ : SecondCountableTopology M.L :=
    (LieSpace.exists_countable_cover_and_secondCountable M.D isOpen_univ trivial).2
  obtain ⟨C, hCc, hCcov⟩ := exists_compact_covering_of_lcsc M.L
  let K : ℕ → Set M.G₀ := fun n ↦ M.q ⁻¹' C n
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ M.isCompact_preimage_q (hCc n)
  let V : ℕ → Set M.G₀ :=
    fun k ↦ (Subtype.val : M.G₀ → seq.Model) ⁻¹' interior (seq.nbhd k)
  have hVo : ∀ k, IsOpen (V k) := fun k ↦ isOpen_interior.preimage continuous_subtypeVal
  have h1V : ∀ k, (1 : M.G₀) ∈ V k := fun k ↦
    mem_interior_iff_mem_nhds.mpr (seq.nbhd_mem_nhds_one k)
  have hF_ex : ∀ n k : ℕ,
      ∃ F : Finset M.G₀, K n ⊆ ⋃ a ∈ F, a • V (k + 1) := fun n k ↦ by
    refine (hKc n).elim_finite_subcover (fun a : M.G₀ ↦ a • V (k + 1))
      (fun a ↦ (Homeomorph.mulLeft a).isOpenMap _ (hVo (k + 1))) fun x _ ↦ ?_
    exact Set.mem_iUnion.mpr ⟨x, ⟨1, h1V (k + 1), by simp⟩⟩
  choose F hF using hF_ex
  let ℬ : Set (Set M.G₀) :=
    ⋃ (n : ℕ) (k : ℕ), (fun a : M.G₀ ↦ a • V (k + 1)) '' (F n k : Set M.G₀)
  have hℬ_count : ℬ.Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ (F n k).countable_toSet.image _
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      simp only [ℬ, Set.mem_iUnion, Set.mem_image, Finset.mem_coe] at hU
      obtain ⟨n, k, a, -, rfl⟩ := hU
      exact (Homeomorph.mulLeft a).isOpenMap _ (hVo (k + 1))
    · intro x U hxU hUo
      have hU_model : IsOpen ((Subtype.val : M.G₀ → seq.Model) '' U) :=
        M.G₀.isOpen.isOpenMap_subtypeVal U hUo
      have hnhds : ((Subtype.val : M.G₀ → seq.Model) '' U) ∈ 𝓝 (x : seq.Model) :=
        hU_model.mem_nhds ⟨x, hxU, rfl⟩
      obtain ⟨k, -, hk⟩ := (seq.nhds_hasBasis_nbhd x.val).mem_iff.mp hnhds
      have hqx : M.q x ∈ ⋃ n, C n := by rw [hCcov]; trivial
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hqx
      have hxKn : x ∈ K n := hn
      obtain ⟨a, haF, hxa⟩ := Set.mem_iUnion₂.mp (hF n k hxKn)
      refine ⟨a • V (k + 1), ?_, hxa, ?_⟩
      · simp only [ℬ, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
        exact ⟨n, k, a, haF, rfl⟩
      · intro y hy
        rcases Set.mem_smul_set.mp hxa with ⟨v₁, hv₁, hx_eq⟩
        rcases Set.mem_smul_set.mp hy with ⟨v₂, hv₂, hy_eq⟩
        have hv₁_nb : (v₁ : seq.Model) ∈ seq.nbhd (k + 1) := interior_subset hv₁
        have hv₂_nb : (v₂ : seq.Model) ∈ seq.nbhd (k + 1) := interior_subset hv₂
        have hv₁_inv : ((v₁ : seq.Model))⁻¹ ∈ seq.nbhd (k + 1) := by
          rw [← seq.nbhd_inv (k + 1)]
          exact Set.inv_mem_inv.mpr hv₁_nb
        have hmul_nb : ((v₁ : seq.Model))⁻¹ * (v₂ : seq.Model) ∈ seq.nbhd k :=
          seq.nbhd_mul_subset k (Set.mul_mem_mul hv₁_inv hv₂_nb)
        have hy_in_img : (y : seq.Model) ∈ (Subtype.val : M.G₀ → seq.Model) '' U := by
          refine hk ?_
          refine ⟨((v₁ : seq.Model))⁻¹ * (v₂ : seq.Model), hmul_nb, ?_⟩
          have hx1 : (x : seq.Model) = (a : seq.Model) * (v₁ : seq.Model) :=
            congrArg Subtype.val hx_eq.symm
          have hy1 : (y : seq.Model) = (a : seq.Model) * (v₂ : seq.Model) :=
            congrArg Subtype.val hy_eq.symm
          change (x : seq.Model) * (((v₁ : seq.Model))⁻¹ * (v₂ : seq.Model)) =
            (y : seq.Model)
          rw [hx1, hy1]; group
        rcases hy_in_img with ⟨z, hzU, hzy⟩
        exact Subtype.ext hzy ▸ hzU
  exact ⟨⟨ℬ, hℬ_count, hℬ_basis.eq_generateFrom⟩⟩

/-- On a locally compact second-countable Hausdorff topological group `G`, every Haar measure is
right-invariant under every compact subgroup `H ≤ G`. -/
private lemma measure_preimage_mul_right_of_isCompact_subgroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ]
    {H : Subgroup G} (hHc : IsCompact (H : Set G)) {h : G} (hh : h ∈ H)
    {A : Set G} (hA : MeasurableSet A) :
    μ ((· * h) ⁻¹' A) = μ A := by
  have hscale_le : ∀ g ∈ H,
      (Measure.haarScalarFactor (μ.map (· * g)) μ : ℝ) ≤ 1 ∧
      μ.map (· * g) = Measure.haarScalarFactor (μ.map (· * g)) μ • μ := fun g hg ↦ by
    have hinv : Measure.IsMulLeftInvariant (μ.map (· * g)) := by
      refine ⟨fun x ↦ ?_⟩
      rw [Measure.map_map (continuous_const_mul x).measurable (continuous_mul_const g).measurable]
      have hcomp : ((x * ·) ∘ (· * g) : G → G) = (· * g) ∘ (x * ·) := by
        ext y; exact (mul_assoc x y g).symm
      rw [hcomp, ← Measure.map_map (continuous_mul_const g).measurable
        (continuous_const_mul x).measurable, map_mul_left_eq_self]
    have hfin : IsFiniteMeasureOnCompacts (μ.map (· * g)) := by
      refine ⟨fun K hKc ↦ ?_⟩
      rw [Measure.map_apply (continuous_mul_const g).measurable hKc.isClosed.measurableSet]
      have hpre : (· * g) ⁻¹' K = (· * g⁻¹) '' K := by
        ext x; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hx ↦ ⟨x * g, hx, by simp⟩,
          fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa using hy⟩
      rw [hpre]
      exact (hKc.image (continuous_mul_const g⁻¹)).measure_lt_top
    have heq : μ.map (· * g) = Measure.haarScalarFactor (μ.map (· * g)) μ • μ :=
      Measure.isMulLeftInvariant_eq_smul (μ.map (· * g)) μ
    set c : ℝ≥0 := Measure.haarScalarFactor (μ.map (· * g)) μ
    have hpow : ∀ n : ℕ, μ.map (· * g ^ n) = (c ^ n : ℝ≥0) • μ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hcomp : (· * g ^ (n + 1) : G → G) = (· * g) ∘ (· * g ^ n) := by
          ext x; simp [pow_succ, mul_assoc]
        calc μ.map (· * g ^ (n + 1))
            = (μ.map (· * g ^ n)).map (· * g) := by
                rw [hcomp, ← Measure.map_map (continuous_mul_const g).measurable
                  (continuous_mul_const (g ^ n)).measurable]
          _ = ((c ^ n : ℝ≥0) • μ).map (· * g) := by rw [ih]
          _ = (c ^ n : ℝ≥0) • μ.map (· * g) :=
                Measure.map_smul (c ^ n : ℝ≥0) (continuous_mul_const g).measurable.aemeasurable
          _ = (c ^ n : ℝ≥0) • (c • μ) := by rw [heq]
          _ = (c ^ (n + 1) : ℝ≥0) • μ := by rw [smul_smul, pow_succ]
    obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
    have hKpos : 0 < μ K := by
      have h1 : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.mpr hKnhds
      have hpos : 0 < μ (interior K) := isOpen_interior.measure_pos μ ⟨1, h1⟩
      exact lt_of_lt_of_le hpos (measure_mono interior_subset)
    have hKfin : μ K ≠ ⊤ := hKc.measure_lt_top.ne
    have hKHfin : μ (K * (H : Set G)) ≠ ⊤ := (hKc.mul hHc).measure_lt_top.ne
    have hbd : ∀ n : ℕ,
        (c : ℝ) ^ n * (μ K).toReal ≤ (μ (K * (H : Set G))).toReal := fun n ↦ by
      have hsub : (· * g ^ n) ⁻¹' K ⊆ K * (H : Set G) := fun x hx ↦ by
        have hx' : x * g ^ n ∈ K := hx
        have hmem : x = (x * g ^ n) * (g⁻¹) ^ n := by simp [inv_pow]
        rw [hmem]
        exact Set.mul_mem_mul hx' (H.pow_mem (H.inv_mem hg) n)
      have h1 : ((c ^ n : ℝ≥0) : ℝ≥0∞) * μ K ≤ μ (K * (H : Set G)) := by
        calc ((c ^ n : ℝ≥0) : ℝ≥0∞) * μ K = ((c ^ n : ℝ≥0) • μ) K := rfl
          _ = (μ.map (· * g ^ n)) K := by rw [← hpow n]
          _ = μ ((· * g ^ n) ⁻¹' K) :=
              Measure.map_apply (continuous_mul_const (g ^ n)).measurable hKc.isClosed.measurableSet
          _ ≤ μ (K * (H : Set G)) := measure_mono hsub
      have h2 := ENNReal.toReal_mono hKHfin h1
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow] at h2
      exact h2
    refine ⟨?_, heq⟩
    by_contra hgt
    have hc1 : 1 < (c : ℝ) := lt_of_not_ge hgt
    have hKreal : 0 < (μ K).toReal := ENNReal.toReal_pos (ne_of_gt hKpos) hKfin
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hc1)
      ((μ (K * (H : Set G))).toReal / (μ K).toReal + 1)).exists
    have hmul := mul_le_mul_of_nonneg_right hn (le_of_lt hKreal)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hKreal), one_mul] at hmul
    linarith [hbd n]
  obtain ⟨hc1, heq1⟩ := hscale_le h hh
  obtain ⟨hc2, heq2⟩ := hscale_le h⁻¹ (H.inv_mem hh)
  set c₁ : ℝ≥0 := Measure.haarScalarFactor (μ.map (· * h)) μ
  set c₂ : ℝ≥0 := Measure.haarScalarFactor (μ.map (· * h⁻¹)) μ
  have hprod : (c₂ * c₁ : ℝ≥0) • μ = μ := by
    have hcomp : ((· * h⁻¹) ∘ (· * h) : G → G) = id := by ext x; simp
    calc (c₂ * c₁ : ℝ≥0) • μ = c₁ • (c₂ • μ) := by rw [smul_smul, mul_comm]
      _ = c₁ • (μ.map (· * h⁻¹)) := by rw [← heq2]
      _ = (c₁ • μ).map (· * h⁻¹) :=
            (Measure.map_smul c₁ (continuous_mul_const h⁻¹).measurable.aemeasurable).symm
      _ = (μ.map (· * h)).map (· * h⁻¹) := by rw [← heq1]
      _ = μ.map ((· * h⁻¹) ∘ (· * h)) :=
            Measure.map_map (continuous_mul_const h⁻¹).measurable
              (continuous_mul_const h).measurable
      _ = μ := by rw [hcomp, Measure.map_id]
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
  have hKpos : 0 < μ K := lt_of_lt_of_le
    (isOpen_interior.measure_pos μ ⟨1, mem_interior_iff_mem_nhds.mpr hKnhds⟩)
    (measure_mono interior_subset)
  have hKfin : μ K ≠ ⊤ := hKc.measure_lt_top.ne
  have hmul_eq : ((c₂ * c₁ : ℝ≥0) : ℝ≥0∞) * μ K = 1 * μ K := by
    have h := congrArg (fun m : Measure G ↦ m K) hprod
    change ((c₂ * c₁ : ℝ≥0) : ℝ≥0∞) * μ K = μ K at h
    rw [one_mul]; exact h
  have hcprod : (c₂ : ℝ) * (c₁ : ℝ) = 1 := by
    have h1 := (ENNReal.mul_left_inj (ne_of_gt hKpos) hKfin).mp hmul_eq
    have h2 : c₂ * c₁ = 1 := by exact_mod_cast h1
    exact_mod_cast h2
  have hc1_eq : c₁ = 1 := by
    apply NNReal.coe_injective
    have hc1_nn : 0 ≤ (c₁ : ℝ) := c₁.val_nonneg
    have hc2_nn : 0 ≤ (c₂ : ℝ) := c₂.val_nonneg
    simp only [NNReal.coe_one]
    nlinarith
  have hmap_eq : μ.map (· * h) = μ := by rw [heq1, hc1_eq, one_smul]
  rw [← Measure.map_apply (continuous_mul_const h).measurable hA, hmap_eq]

/-- **Compact-Normal Haar Doubling Lift**: if `q : G →* L` is a continuous open surjective
homomorphism with compact kernel `N = q.ker` between locally compact second-countable Hausdorff
topological groups, and `L` satisfies `c`-doubling for every left-invariant locally finite Borel
measure, then every Haar measure `μ` on `G` satisfies `c * μ U ≤ μ (U⁻¹ * U)` for compact
`U ⊆ G`. Unlike `measure_doubling_of_compact_central_quot`, `N` need only be normal. -/
theorem measure_doubling_of_compact_normal_quot
    {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [FirstCountableTopology G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [FirstCountableTopology L]
    (q : G →* L) (hq_cont : Continuous q) (hq_surj : Function.Surjective q)
    (hq_proper : ∀ {K : Set L}, IsCompact K → IsCompact (q ⁻¹' K))
    (hker_comp : IsCompact (q.ker : Set G))
    {c : ℝ≥0∞} (hc_ne_top : c ≠ ⊤)
    (hdoub : ∀ [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
      [Measure.IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
      {K : Set L}, IsCompact K → c * ν K ≤ ν (K⁻¹ * K))
    (μ : Measure G) [Measure.IsHaarMeasure μ]
    {U : Set G} (hUc : IsCompact U) :
    c * μ U ≤ μ (U⁻¹ * U) := by
  let _ : MeasurableSpace L := borel L
  let _ : BorelSpace L := ⟨rfl⟩
  let N : Subgroup G := q.ker
  let _ : CompactSpace N := isCompact_iff_compactSpace.mp hker_comp
  let _ : SigmaFinite μ := sigmaFinite_of_lcsc μ
  -- Normalized Haar probability measure `μN` on compact `N`.
  let KN : TopologicalSpace.PositiveCompacts N := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μN : Measure N := Measure.haarMeasure KN
  have hμN_univ : μN Set.univ = 1 := Measure.haarMeasure_self
  have hμN_fin : IsFiniteMeasure μN := ⟨by rw [hμN_univ]; exact ENNReal.one_lt_top⟩
  -- Pushforward `ν := μ.map q` is left-invariant and finite on compacts.
  let ν : Measure L := μ.map q
  have hν_inv : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨g, rfl⟩ := hq_surj z
    change (μ.map q).map (q g * ·) = μ.map q
    rw [Measure.map_map (continuous_const_mul (q g)).measurable hq_cont.measurable]
    have hcomp : ((q g * ·) ∘ q : G → L) = q ∘ (g * ·) := by
      ext x; exact (map_mul q g x).symm
    rw [hcomp, ← Measure.map_map hq_cont.measurable (continuous_const_mul g).measurable,
      map_mul_left_eq_self]
  have hν_fin : IsFiniteMeasureOnCompacts ν := by
    refine ⟨fun K hKc ↦ ?_⟩
    rw [Measure.map_apply hq_cont.measurable hKc.isClosed.measurableSet]
    exact (hq_proper hKc).measure_lt_top
  -- Section `sec : L → G` with `q (sec z) = z`.
  let sec : L → G := fun z ↦ (hq_surj z).choose
  have hsec : ∀ z : L, q (sec z) = z := fun z ↦ (hq_surj z).choose_spec
  -- Fiber measure `φ A z = μN {h : N | sec z * h ∈ A}`.
  let φ : Set G → L → ℝ≥0∞ := fun A z ↦ μN {h : N | sec z * (h : G) ∈ A}
  have hφ_eq : ∀ (A : Set G) (g : G), φ A (q g) = μN {h : N | g * (h : G) ∈ A} := by
    intro A g
    have hmem : g⁻¹ * sec (q g) ∈ N := by
      change q (g⁻¹ * sec (q g)) = 1
      rw [map_mul, map_inv, hsec (q g), inv_mul_cancel]
    let n₀ : N := ⟨g⁻¹ * sec (q g), hmem⟩
    have hout : sec (q g) = g * (n₀ : G) := by simp [n₀]
    have hset : {h : N | sec (q g) * (h : G) ∈ A} =
        (n₀ * ·) ⁻¹' {h : N | g * (h : G) ∈ A} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hout, Subgroup.coe_mul, mul_assoc]
    dsimp only [φ]
    rw [hset, measure_preimage_mul]
  have hφ_le_one : ∀ (A : Set G) (z : L), φ A z ≤ 1 := fun A z ↦
    le_trans (measure_mono (Set.subset_univ _)) (le_of_eq hμN_univ)
  have hsuper_comp : ∀ {A : Set G}, IsCompact A → ∀ {t : ℝ}, 0 < t →
      IsCompact {z : L | ENNReal.ofReal t ≤ φ A z} := by
    intro A hAc t ht
    let S : Set L := {z | ENNReal.ofReal t ≤ φ A z}
    have hS_sub : S ⊆ q '' A := by
      intro z hz
      by_contra hnot
      have hemp : {h : N | sec z * (h : G) ∈ A} = ∅ := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        apply hnot
        refine ⟨sec z * (h : G), hmem, ?_⟩
        have h1 : q (h : G) = 1 := h.property
        rw [map_mul, h1, mul_one, hsec z]
      have h0 : φ A z = 0 := by dsimp only [φ]; rw [hemp, measure_empty]
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
      exact not_lt_of_ge (h0 ▸ hz) hpos
    have hS_closed : IsClosed S := by
      refine IsSeqClosed.isClosed fun zn z hzn htend ↦ ?_
      have ha : ∀ n, ∃ a ∈ A, q a = zn n := fun n ↦ hS_sub (hzn n)
      choose a haA haq using ha
      obtain ⟨a₀, ha₀A, ψ, hψ_mono, hψ_lim⟩ := hAc.isSeqCompact haA
      have hz_eq : q a₀ = z :=
        tendsto_nhds_unique ((hq_cont.continuousAt.tendsto).comp hψ_lim)
          (by simpa only [Function.comp_def, haq] using htend.comp hψ_mono.tendsto_atTop)
      let E : ℕ → Set N := fun k ↦ {h : N | a (ψ k) * (h : G) ∈ A}
      let Elim : Set N := {h : N | a₀ * (h : G) ∈ A}
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
        (hAc.isClosed.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet
      have hlim_sub : (⋂ m : ℕ, ⋃ k ≥ m, E k) ⊆ Elim := by
        intro h hh
        have hfreq : ∃ᶠ k in atTop, a (ψ k) * (h : G) ∈ A := by
          rw [Filter.frequently_atTop]
          intro m
          have hm := Set.mem_iInter.mp hh m
          simp only [Set.mem_iUnion, exists_prop] at hm
          exact hm
        have hmul_lim : Tendsto (fun k ↦ a (ψ k) * (h : G)) atTop (𝓝 (a₀ * (h : G))) :=
          hψ_lim.mul tendsto_const_nhds
        exact hAc.isClosed.mem_of_frequently_of_tendsto hfreq hmul_lim
      have hc : ∀ k, ENNReal.ofReal t ≤ μN (E k) := fun k ↦ by
        have h1 : ENNReal.ofReal t ≤ φ A (zn (ψ k)) := hzn (ψ k)
        rwa [← haq (ψ k), hφ_eq] at h1
      have hres := measure_le_of_limsup_subset' μN (B₀ := Set.univ) (by rw [hμN_univ]; simp)
        hE_meas (fun _ ↦ Set.subset_univ _) hlim_sub hc
      change ENNReal.ofReal t ≤ φ A z
      rwa [← hz_eq, hφ_eq]
    exact (hAc.image hq_cont).of_isClosed_subset hS_closed hS_sub
  let f : Set G → L → ℝ := fun A z ↦ (φ A z).toReal
  have hf_meas : ∀ {A : Set G}, IsCompact A → Measurable (f A) := by
    intro A hAc
    refine measurable_of_Ici fun t ↦ ?_
    by_cases ht : 0 < t
    · have heq : f A ⁻¹' Set.Ici t = {z : L | ENNReal.ofReal t ≤ φ A z} := by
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
  have hdisint : ∀ {A : Set G}, IsCompact A →
      μ A = ∫⁻ t in Set.Ioi (0 : ℝ), ν {z : L | t ≤ f A z} := by
    intro A hAc
    have hφ_ofReal : ∀ z : L, φ A z = ENNReal.ofReal (f A z) := fun z ↦
      (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one A z))).symm
    have hφ_meas : Measurable (φ A) := by
      have : φ A = fun z ↦ ENNReal.ofReal (f A z) := funext hφ_ofReal
      rw [this]
      exact ENNReal.measurable_ofReal.comp (hf_meas hAc)
    have hprod_meas :
        Measurable (fun p : G × N ↦ A.indicator (1 : G → ℝ≥0∞) (p.1 * (p.2 : G))) :=
      (measurable_const.indicator hAc.isClosed.measurableSet).comp
        (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)).measurable
    have hton : μ A = ∫⁻ g : G, φ A (q g) ∂μ := by
      calc μ A = ∫⁻ _h : N, μ A ∂μN := by simp [hμN_univ]
        _ = ∫⁻ h : N, μ ((· * (h : G)) ⁻¹' A) ∂μN := by
            refine lintegral_congr fun h ↦ ?_
            exact (measure_preimage_mul_right_of_isCompact_subgroup μ hker_comp h.property
              hAc.isClosed.measurableSet).symm
        _ = ∫⁻ h : N,
              ∫⁻ g : G, A.indicator (1 : G → ℝ≥0∞) (g * (h : G)) ∂μ ∂μN := by
            refine lintegral_congr fun h ↦ ?_
            have hpre : (fun g : G ↦ A.indicator (1 : G → ℝ≥0∞) (g * (h : G))) =
                ((· * (h : G)) ⁻¹' A).indicator 1 := by
              ext g; by_cases hg : g * (h : G) ∈ A <;> simp [hg]
            rw [hpre]
            exact (lintegral_indicator_one
              (hAc.isClosed.preimage (continuous_id.mul continuous_const)).measurableSet).symm
        _ = ∫⁻ g : G,
              ∫⁻ h : N, A.indicator (1 : G → ℝ≥0∞) (g * (h : G)) ∂μN ∂μ :=
            (lintegral_prod_symm _ hprod_meas.aemeasurable).symm.trans
              (lintegral_prod _ hprod_meas.aemeasurable)
        _ = ∫⁻ g : G, φ A (q g) ∂μ := by
            refine lintegral_congr fun g ↦ ?_
            rw [hφ_eq A g]
            have hpre : (fun h : N ↦ A.indicator (1 : G → ℝ≥0∞) (g * (h : G))) =
                ({h : N | g * (h : G) ∈ A}).indicator 1 := by
              ext h; by_cases hh : g * (h : G) ∈ A <;> simp [hh]
            rw [hpre]
            exact lintegral_indicator_one
              (hAc.isClosed.preimage (continuous_const.mul continuous_subtypeVal)).measurableSet
    rw [hton, ← lintegral_map hφ_meas hq_cont.measurable]
    change ∫⁻ z : L, φ A z ∂ν = _
    simp_rw [hφ_ofReal]
    exact lintegral_eq_lintegral_meas_le ν
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (hf_meas hAc).aemeasurable
  -- Fiber inclusion `S_t⁻¹ * S_t ⊆ {z | t ≤ f (U⁻¹ * U) z}` via conjugation.
  have hsub_fib : ∀ {t : ℝ}, 0 < t →
      {z : L | t ≤ f U z}⁻¹ * {z : L | t ≤ f U z} ⊆ {z : L | t ≤ f (U⁻¹ * U) z} := by
    intro t ht
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨g₁, rfl⟩ := hq_surj x
    obtain ⟨g₂, rfl⟩ := hq_surj y
    have hne_top1 : φ U (q g₁⁻¹) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one U _)
    have hne_top2 : φ U (q g₂) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one U _)
    have hmem1 : ENNReal.ofReal t ≤ φ U (q g₁⁻¹) := by
      have hx' : t ≤ f U (q g₁)⁻¹ := Set.mem_inv.mp hx
      have hinv_eq : (q g₁)⁻¹ = q g₁⁻¹ := (map_inv q g₁).symm
      rw [hinv_eq] at hx'
      exact (ENNReal.ofReal_le_iff_le_toReal hne_top1).mpr hx'
    have hmem2 : ENNReal.ofReal t ≤ φ U (q g₂) :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top2).mpr hy
    rw [hφ_eq] at hmem1 hmem2
    have hne1 : {h : N | g₁⁻¹ * (h : G) ∈ U}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hmem1
      exact not_lt_of_ge hmem1 (ENNReal.ofReal_pos.mpr ht)
    obtain ⟨h₀, hh₀⟩ := hne1
    have hconj_mem : (g₁ * g₂)⁻¹ * (h₀ : G)⁻¹ * (g₁ * g₂) ∈ N := by
      change q ((g₁ * g₂)⁻¹ * (h₀ : G)⁻¹ * (g₁ * g₂)) = 1
      have hh₀q : q (h₀ : G) = 1 := h₀.property
      simp [map_mul, map_inv, hh₀q]
    let h' : N := ⟨(g₁ * g₂)⁻¹ * (h₀ : G)⁻¹ * (g₁ * g₂), hconj_mem⟩
    have hsub_N : (h' * ·) '' {h : N | g₂ * (h : G) ∈ U} ⊆
        {h : N | (g₁ * g₂) * (h : G) ∈ U⁻¹ * U} := by
      rintro _ ⟨h, hh, rfl⟩
      simp only [Set.mem_ofPred_eq] at hh₀ hh ⊢
      have hprod : (g₁⁻¹ * (h₀ : G))⁻¹ * (g₂ * (h : G)) =
          (g₁ * g₂) * ((h' * h : N) : G) := by
        simp only [Subgroup.coe_mul, h']
        group
      rw [← hprod]
      exact Set.mul_mem_mul (Set.inv_mem_inv.mpr hh₀) hh
    have hmeas_le : ENNReal.ofReal t ≤ φ (U⁻¹ * U) (q g₁ * q g₂) := by
      rw [← map_mul, hφ_eq]
      have himg : (h' * ·) '' {h : N | g₂ * (h : G) ∈ U} =
          (h'⁻¹ * ·) ⁻¹' {h : N | g₂ * (h : G) ∈ U} := by
        ext h; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨k, hk, hkh⟩ ↦ by subst hkh; simpa using hk,
          fun hh ↦ ⟨h'⁻¹ * h, hh, by simp⟩⟩
      calc ENNReal.ofReal t ≤ μN {h : N | g₂ * (h : G) ∈ U} := hmem2
        _ = μN ((h'⁻¹ * ·) ⁻¹' {h : N | g₂ * (h : G) ∈ U}) :=
              (measure_preimage_mul _ _ _).symm
        _ = μN ((h' * ·) '' {h : N | g₂ * (h : G) ∈ U}) := by rw [himg]
        _ ≤ μN {h : N | (g₁ * g₂) * (h : G) ∈ U⁻¹ * U} := measure_mono hsub_N
    have hne_top3 : φ (U⁻¹ * U) (q g₁ * q g₂) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one _ _)
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top3).mp hmeas_le
  rw [hdisint hUc, hdisint (hUc.inv.mul hUc), ← lintegral_const_mul' c _ hc_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hSt_comp : IsCompact {z : L | t ≤ f U z} := by
    have heq : {z : L | t ≤ f U z} = {z : L | ENNReal.ofReal t ≤ φ U z} := by
      ext z
      simp only [Set.mem_ofPred_eq, f]
      exact (ENNReal.ofReal_le_iff_le_toReal
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hφ_le_one U z))).symm
    rw [heq]
    exact hsuper_comp hUc ht_pos
  exact le_trans (hdoub ν hSt_comp) (measure_mono (hsub_fib ht_pos))

end OpenSubgroupMeasure

/-! ### Sharp Volume Bound `2 ^ m ≤ K ^ 2` via Coset Slicing of `E = π(A*)` -/

section VolumeBound

/-- If `M.L` satisfies `2 ^ m`-doubling for left-invariant locally finite Borel measures, then
`(2 : ℝ) ^ m ≤ seq.K ^ 2`. -/
theorem LieQuotient.two_pow_le_K_sq_of_doubling {seq : ApproxSeq} (M : LieQuotient seq) {m : ℕ}
    (hL_doub : ∀ [MeasurableSpace M.L] [BorelSpace M.L] (ν : Measure M.L)
      [Measure.IsMulLeftInvariant ν] [IsFiniteMeasureOnCompacts ν]
      {U : Set M.L}, IsCompact U → (2 : ℝ≥0∞) ^ m * ν U ≤ ν (U⁻¹ * U)) :
    (2 : ℝ) ^ m ≤ seq.K ^ 2 := by
  classical
  let _ : MeasurableSpace seq.Model := borel seq.Model
  let _ : BorelSpace seq.Model := ⟨rfl⟩
  let _ : SecondCountableTopology M.G₀ := secondCountableTopology_openSubgroup_of_lieQuotient M
  let _ : FirstCountableTopology M.G₀ := Topology.IsInducing.subtypeVal.firstCountableTopology
  let _ : LocallyCompactSpace M.G₀ := M.G₀.isOpen.locallyCompactSpace
  -- Construct Haar measure `μ` on `seq.Model` and its restriction `μ₀` to `M.G₀`.
  obtain ⟨K_M0, hKM0c, hKM0nhds⟩ := exists_compact_mem_nhds (1 : seq.Model)
  let K_M : TopologicalSpace.PositiveCompacts seq.Model :=
    ⟨⟨K_M0, hKM0c⟩, ⟨1, mem_interior_iff_mem_nhds.mpr hKM0nhds⟩⟩
  let μ : Measure seq.Model := Measure.haarMeasure K_M
  have hval_emb : MeasurableEmbedding (Subtype.val : M.G₀ → seq.Model) :=
    MeasurableEmbedding.subtypeVal M.G₀.isOpen.measurableSet
  let μ₀ : Measure M.G₀ := μ.comap (Subtype.val : M.G₀ → seq.Model)
  have hμ₀_apply :
      ∀ S : Set M.G₀, μ₀ S = μ ((Subtype.val : M.G₀ → seq.Model) '' S) := fun S ↦
    hval_emb.comap_apply μ S
  have hμ_smul : ∀ (x : seq.Model) (S : Set seq.Model), μ (x • S) = μ S := fun x S ↦ by
    have hpre : x • S = (x⁻¹ * ·) ⁻¹' S := by
      ext y
      simp only [Set.mem_smul_set, smul_eq_mul, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, h⟩ ↦ by subst h; simpa using hz,
        fun hy ↦ ⟨x⁻¹ * y, hy, by simp⟩⟩
    rw [hpre, measure_preimage_mul]
  have hμ₀_inv : Measure.IsMulLeftInvariant μ₀ := by
    refine ⟨fun g ↦ ?_⟩
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply (continuous_const_mul g).measurable hS, hμ₀_apply, hμ₀_apply]
    have himg : (Subtype.val : M.G₀ → seq.Model) '' ((g * ·) ⁻¹' S) =
        ((g : seq.Model) * ·) ⁻¹' ((Subtype.val : M.G₀ → seq.Model) '' S) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨g * x, hx, rfl⟩
      · rintro ⟨z, hz, hgy⟩
        have hyG₀ : y ∈ M.G₀ := by
          have : y = (g : seq.Model)⁻¹ * (z : seq.Model) := by rw [hgy]; group
          rw [this]
          exact M.G₀.mul_mem (M.G₀.inv_mem g.property) z.property
        refine ⟨⟨y, hyG₀⟩, ?_, rfl⟩
        have heq : g * (⟨y, hyG₀⟩ : M.G₀) = z := Subtype.ext hgy.symm
        rwa [heq]
    rw [himg, measure_preimage_mul]
  have hμ₀_fin : IsFiniteMeasureOnCompacts μ₀ :=
    ⟨fun K hKc ↦ by
      rw [hμ₀_apply]
      exact (hKc.image continuous_subtypeVal).measure_lt_top⟩
  have hμ₀_openpos : Measure.IsOpenPosMeasure μ₀ :=
    ⟨fun U hUo hUne ↦ by
      rw [hμ₀_apply]
      exact (M.G₀.isOpen.isOpenMap_subtypeVal U hUo).measure_ne_zero μ (hUne.image _)⟩
  let _ : Measure.IsHaarMeasure μ₀ := {}
  -- Projected approximate subgroup `E := π(A*) ⊆ seq.Model`.
  let E : Set seq.Model := seq.proj '' seq.boundedSet seq.A
  have hEc : IsCompact E := seq.isCompact_proj_ultraSet (m := 1)
    (Filter.Eventually.of_forall fun n ↦ by simp)
  have hEinv : E⁻¹ = E := by
    have hAinv : (ultraSet seq.A)⁻¹ = ultraSet seq.A := by
      rw [← ultraSet_inv]
      congr 1; funext n; exact (seq.hA n).inv_eq_self
    ext x
    simp only [Set.mem_inv, E, Set.mem_image]
    constructor
    · rintro ⟨g, hg, hgx⟩
      refine ⟨g⁻¹, ?_, by rw [map_inv, hgx, inv_inv]⟩
      change g.val⁻¹ ∈ ultraSet seq.A
      rw [← hAinv]; exact Set.inv_mem_inv.mpr hg
    · rintro ⟨g, hg, hgx⟩
      refine ⟨g⁻¹, ?_, by rw [map_inv, hgx]⟩
      change g.val⁻¹ ∈ ultraSet seq.A
      rw [← hAinv]; exact Set.inv_mem_inv.mpr hg
  -- Covering `E * E ⊆ XE * E` with `|XE| ≤ K`.
  have hX'_ex : ∀ n, ∃ X' : Set (seq.G n), X'.Finite ∧ X'.ncard ≤ ⌊seq.K⌋₊ ∧
      X' ⊆ seq.A n ^ 3 ∧ seq.A n * seq.A n ⊆ X' * seq.A n := fun n ↦ by
    obtain ⟨-, -, -, X, hXfin, hXcard, hXcov⟩ :=
      isApproximateSubgroup_iff_exists_finite.mp (seq.hA n)
    let X' : Set (seq.G n) := {x ∈ X | (x • seq.A n ∩ (seq.A n * seq.A n)).Nonempty}
    have hX'sub : X' ⊆ X := fun _ hx ↦ hx.1
    refine ⟨X', hXfin.subset hX'sub, ?_, ?_, ?_⟩
    · have hle : X'.ncard ≤ X.ncard := Set.ncard_le_ncard hX'sub hXfin
      exact hle.trans (Nat.le_floor hXcard)
    · rintro x ⟨-, z, ⟨a, ha, rfl⟩, hz⟩
      rcases Set.mem_mul.mp hz with ⟨a₁, ha₁, a₂, ha₂, hprod⟩
      have hx : x = a₁ * a₂ * a⁻¹ := by rw [hprod]; simp only [smul_eq_mul]; group
      have hainv : a⁻¹ ∈ seq.A n := by
        rw [← (seq.hA n).inv_eq_self]; exact Set.inv_mem_inv.mpr ha
      rw [hx, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]
      exact Set.mul_mem_mul (Set.mul_mem_mul ha₁ ha₂) hainv
    · intro z hz
      rcases Set.mem_mul.mp (hXcov hz) with ⟨x, hxX, a, haA, rfl⟩
      exact ⟨x, ⟨hxX, x * a, ⟨a, haA, rfl⟩, hz⟩, a, haA, rfl⟩
  choose X' hX'fin hX'card hX'A3 hX'cov using hX'_ex
  obtain ⟨hX'u_fin, hX'u_card⟩ := finite_ultraSet_of_ncard_le ⌊seq.K⌋₊
    (Filter.Eventually.of_forall fun n ↦ ⟨hX'fin n, hX'card n⟩)
  let XE : Set seq.Model := seq.proj '' seq.boundedSet X'
  have hXE_fin : XE.Finite := by
    have hsub : (seq.boundedSet X').Finite :=
      (hX'u_fin.preimage Subtype.val_injective.injOn)
    exact hsub.image seq.proj
  have hXE_card : XE.ncard ≤ ⌊seq.K⌋₊ := by
    have h1 : XE.ncard ≤ (seq.boundedSet X').ncard :=
      Set.ncard_image_le (hX'u_fin.preimage Subtype.val_injective.injOn)
    have h2 : (seq.boundedSet X').ncard ≤ (ultraSet X').ncard := by
      have himg : (Subtype.val : seq.boundedSubgroup → UltraGroup seq.G) '' seq.boundedSet X' ⊆
          ultraSet X' := by rintro _ ⟨g, hg, rfl⟩; exact hg
      rw [← Set.ncard_image_of_injective (seq.boundedSet X') Subtype.val_injective]
      exact Set.ncard_le_ncard himg hX'u_fin
    exact (h1.trans h2).trans hX'u_card
  have hEE_cov : E * E ⊆ XE * E := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have hab : a.val * b.val ∈ ultraSet seq.A * ultraSet seq.A := Set.mul_mem_mul ha hb
    have hcov_u : ultraSet (fun n ↦ seq.A n * seq.A n) ⊆ ultraSet (fun n ↦ X' n * seq.A n) :=
      ultraSet_subset_of_eventually (Filter.Eventually.of_forall hX'cov)
    rw [ultraSet_mul, ultraSet_mul] at hcov_u
    rcases Set.mem_mul.mp (hcov_u hab) with ⟨x, hx, c, hc, hxc⟩
    have hx_bd : x ∈ seq.boundedSubgroup := by
      refine seq.mem_boundedSubgroup_iff.mpr ⟨3, ?_⟩
      rw [← ultraSet_pow]
      exact ultraSet_subset_of_eventually (Filter.Eventually.of_forall hX'A3) hx
    have hc_bd : c ∈ seq.boundedSubgroup :=
      seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using hc⟩
    have hmul_eq : a * b = ⟨x, hx_bd⟩ * ⟨c, hc_bd⟩ := Subtype.ext hxc.symm
    change seq.proj a * seq.proj b ∈ XE * E
    rw [← map_mul, hmul_eq, map_mul]
    exact Set.mul_mem_mul ⟨⟨x, hx_bd⟩, hx, rfl⟩ ⟨⟨c, hc_bd⟩, hc, rfl⟩
  have hE3_cov : E ^ 3 ⊆ (XE * XE) * E := by
    calc E ^ 3 = (E * E) * E := by rw [pow_succ, sq]
      _ ⊆ (XE * E) * E := Set.mul_subset_mul_right hEE_cov
      _ = XE * (E * E) := mul_assoc _ _ _
      _ ⊆ XE * (XE * E) := Set.mul_subset_mul_left hEE_cov
      _ = (XE * XE) * E := (mul_assoc _ _ _).symm
  have hE4_cov : E ^ 4 ⊆ (XE * XE * XE) * E := by
    calc E ^ 4 = (E ^ 3) * E := by rw [pow_succ]
      _ ⊆ ((XE * XE) * E) * E := Set.mul_subset_mul_right hE3_cov
      _ = (XE * XE) * (E * E) := mul_assoc _ _ _
      _ ⊆ (XE * XE) * (XE * E) := Set.mul_subset_mul_left hEE_cov
      _ = (XE * XE * XE) * E := (mul_assoc _ _ _).symm
  -- Helper: measure of `F * E` is at most `|F| * μ E` for finite `F`.
  have hμ_mul_le :
      ∀ F : Set seq.Model, F.Finite → μ (F * E) ≤ (F.ncard : ℝ≥0∞) * μ E := by
    intro F hFfin
    let FF : Finset seq.Model := hFfin.toFinset
    have hsub : F * E ⊆ ⋃ x ∈ FF, x • E := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hFfin.mem_toFinset.mpr hx, y, hy, rfl⟩
    calc μ (F * E) ≤ μ (⋃ x ∈ FF, x • E) := measure_mono hsub
      _ ≤ ∑ x ∈ FF, μ (x • E) := measure_biUnion_finset_le FF _
      _ = ∑ _x ∈ FF, μ E := Finset.sum_congr rfl fun x _ ↦ hμ_smul x E
      _ = (FF.card : ℝ≥0∞) * μ E := by simp
      _ = (F.ncard : ℝ≥0∞) * μ E := by rw [← Set.ncard_coe_finset FF, hFfin.coe_toFinset]
  -- Show `0 < μ E` and `μ E ≠ ⊤`.
  have hE_fin : μ E ≠ ⊤ := hEc.measure_lt_top.ne
  have hnbhd0_sub : seq.nbhd 0 ⊆ E ^ 4 := by
    rintro _ ⟨g, hg, rfl⟩
    have hg4 : g.val ∈ (ultraSet seq.A) ^ 4 := by
      rw [← ultraSet_pow]
      have hS0 : ultraSet (seq.S 0) = ultraSet (fun n ↦ seq.A n ^ 4) := by
        congr 1; funext n; exact seq.hS0 n
      rwa [← hS0]
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ] at hg4
    rcases Set.mem_mul.mp hg4 with ⟨u3, hu3, a4, ha4, h4⟩
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq] at hu3
    rcases Set.mem_mul.mp hu3 with ⟨u2, hu2, a3, ha3, rfl⟩
    rcases Set.mem_mul.mp hu2 with ⟨a1, ha1, a2, ha2, rfl⟩
    have hbd1 : a1 ∈ seq.boundedSubgroup :=
      seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using ha1⟩
    have hbd2 : a2 ∈ seq.boundedSubgroup :=
      seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using ha2⟩
    have hbd3 : a3 ∈ seq.boundedSubgroup :=
      seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using ha3⟩
    have hbd4 : a4 ∈ seq.boundedSubgroup :=
      seq.mem_boundedSubgroup_iff.mpr ⟨1, by simpa using ha4⟩
    have hgeq : g = ⟨a1, hbd1⟩ * ⟨a2, hbd2⟩ * ⟨a3, hbd3⟩ * ⟨a4, hbd4⟩ :=
      Subtype.ext h4.symm
    rw [hgeq, map_mul, map_mul, map_mul, show (4 : ℕ) = 3 + 1 by rfl, pow_succ,
      show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul
      ⟨⟨a1, hbd1⟩, ha1, rfl⟩ ⟨⟨a2, hbd2⟩, ha2, rfl⟩)
      ⟨⟨a3, hbd3⟩, ha3, rfl⟩) ⟨⟨a4, hbd4⟩, ha4, rfl⟩
  have hE_pos : 0 < μ E := by
    have hnbhd_pos : 0 < μ (seq.nbhd 0) :=
      lt_of_lt_of_le (isOpen_interior.measure_pos μ
        ⟨1, mem_interior_iff_mem_nhds.mpr (seq.nbhd_mem_nhds_one 0)⟩)
        (measure_mono interior_subset)
    have hle := (measure_mono (hnbhd0_sub.trans hE4_cov)).trans
      (hμ_mul_le (XE * XE * XE) ((hXE_fin.mul hXE_fin).mul hXE_fin))
    by_contra h0
    have hE0 : μ E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hE0, mul_zero] at hle
    exact not_lt_of_ge hle hnbhd_pos
  -- Upper bound `μ (E ^ 3) ≤ ENNReal.ofReal (seq.K ^ 2) * μ E`.
  have hE3_upper : μ (E ^ 3) ≤ ENNReal.ofReal (seq.K ^ 2) * μ E := by
    have hcard_XE2 : ((XE * XE).ncard : ℝ) ≤ seq.K ^ 2 := by
      let FXE := hXE_fin.toFinset
      have h1 : (XE * XE).ncard ≤ XE.ncard * XE.ncard := by
        calc (XE * XE).ncard = (↑(FXE * FXE) : Set seq.Model).ncard := by
              rw [Finset.coe_mul, hXE_fin.coe_toFinset]
          _ ≤ FXE.card * FXE.card := by rw [Set.ncard_coe_finset]; exact Finset.card_mul_le
          _ = XE.ncard * XE.ncard := by rw [← Set.ncard_coe_finset, hXE_fin.coe_toFinset]
      have h2 : (XE.ncard : ℝ) ≤ seq.K :=
        (by exact_mod_cast hXE_card : (XE.ncard : ℝ) ≤ (⌊seq.K⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith [seq.hK]))
      have h1R : ((XE * XE).ncard : ℝ) ≤ (XE.ncard : ℝ) * (XE.ncard : ℝ) := by
        exact_mod_cast h1
      nlinarith
    have hcard_enn : ((XE * XE).ncard : ℝ≥0∞) ≤ ENNReal.ofReal (seq.K ^ 2) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard_XE2
    exact (measure_mono hE3_cov).trans
      ((hμ_mul_le (XE * XE) (hXE_fin.mul hXE_fin)).trans
        (mul_le_mul_of_nonneg_right hcard_enn zero_le))
  -- Slice `E` into finitely many disjoint `M.G₀`-cosets and apply `2 ^ m`-doubling on `M.G₀`.
  let π₀ : seq.Model → seq.Model ⧸ M.G₀.toSubgroup := QuotientGroup.mk
  obtain ⟨T₀, hT₀⟩ := hEc.elim_finite_subcover
    (fun x : seq.Model ↦ x • (M.G₀ : Set seq.Model))
    (fun x ↦ (Homeomorph.mulLeft x).isOpenMap _ M.G₀.isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, M.G₀.one_mem, mul_one x⟩
  let I : Finset (seq.Model ⧸ M.G₀.toSubgroup) :=
    (T₀.image π₀).filter fun c ↦ (E ∩ π₀ ⁻¹' {c}).Nonempty
  have hE_eq_union : E = ⋃ c ∈ I, (E ∩ π₀ ⁻¹' {c}) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hyE
      obtain ⟨x, hxT₀, g, hgG₀, rfl⟩ := Set.mem_iUnion₂.mp (hT₀ hyE)
      refine ⟨π₀ x, ?_, hyE, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxT₀, x * g, hyE, ?_⟩
        exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using M.G₀.inv_mem hgG₀)
      · exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using M.G₀.inv_mem hgG₀)
    · rintro ⟨_, -, hyE, -⟩; exact hyE
  let xc : ∀ c : seq.Model ⧸ M.G₀.toSubgroup, seq.Model := fun c ↦
    if h : (E ∩ π₀ ⁻¹' {c}).Nonempty then h.choose else 1
  have hxc_spec : ∀ c ∈ I, xc c ∈ E ∧ π₀ (xc c) = c := fun c hc ↦ by
    have hne : (E ∩ π₀ ⁻¹' {c}).Nonempty := (Finset.mem_filter.mp hc).2
    have hs := hne.choose_spec
    simp only [xc, dite_eq_left hne]
    exact ⟨hs.1, Set.mem_singleton_iff.mp hs.2⟩
  let Ec : (seq.Model ⧸ M.G₀.toSubgroup) → Set seq.Model := fun c ↦ E ∩ π₀ ⁻¹' {c}
  let Fc : (seq.Model ⧸ M.G₀.toSubgroup) → Set M.G₀ := fun c ↦
    (Subtype.val : M.G₀ → seq.Model) ⁻¹' ((xc c)⁻¹ • Ec c)
  have hEc_comp : ∀ c ∈ I, IsCompact (Ec c) := fun c hc ↦ by
    have hπx : π₀ (xc c) = c := (hxc_spec c hc).2
    have hcoset : π₀ ⁻¹' {c} = xc c • (M.G₀ : Set seq.Model) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_smul_set, smul_eq_mul,
        SetLike.mem_coe]
      constructor
      · intro hy
        have h1 : π₀ (xc c) = π₀ y := hπx.trans hy.symm
        exact ⟨(xc c)⁻¹ * y, QuotientGroup.eq.mp h1, by group⟩
      · rintro ⟨g, hg, rfl⟩
        exact (QuotientGroup.eq.mpr (by simpa [mul_assoc] using M.G₀.inv_mem hg)).trans hπx
    rw [show Ec c = E ∩ xc c • (M.G₀ : Set seq.Model) by rw [← hcoset]]
    have hcl : IsClosed (xc c • (M.G₀ : Set seq.Model)) :=
      (Homeomorph.mulLeft (xc c)).isClosedMap _ M.G₀.isClosed
    exact hEc.inter_right hcl
  have hFc_img : ∀ c ∈ I,
      (Subtype.val : M.G₀ → seq.Model) '' Fc c = (xc c)⁻¹ • Ec c := fun c hc ↦ by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Fc]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      rcases Set.mem_smul_set.mp hy with ⟨z, ⟨_, hzc⟩, rfl⟩
      have hzG₀ : (xc c)⁻¹ * z ∈ M.G₀ := by
        have h1 : π₀ (xc c) = π₀ z := by
          rw [(hxc_spec c hc).2]; exact (Set.mem_singleton_iff.mp hzc).symm
        exact QuotientGroup.eq.mp h1
      exact ⟨⟨(xc c)⁻¹ * z, hzG₀⟩, hy, rfl⟩
  have hFc_comp : ∀ c ∈ I, IsCompact (Fc c) := fun c hc ↦ by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    change IsCompact ((Subtype.val : M.G₀ → seq.Model) '' Fc c)
    rw [hFc_img c hc]
    exact (hEc_comp c hc).image (continuous_const_mul (xc c)⁻¹)
  let Dc : (seq.Model ⧸ M.G₀.toSubgroup) → Set seq.Model := fun c ↦
    xc c • ((Subtype.val : M.G₀ → seq.Model) '' ((Fc c)⁻¹ * Fc c))
  have hDc_sub_coset : ∀ c ∈ I, Dc c ⊆ π₀ ⁻¹' {c} := fun c hc ↦ by
    have hπx : π₀ (xc c) = c := (hxc_spec c hc).2
    rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
    change π₀ (xc c * (g : seq.Model)) = c
    exact (QuotientGroup.eq.mpr (by simp [mul_assoc])).trans hπx
  have hDc_sub_E3 : ∀ c ∈ I, Dc c ⊆ E ^ 3 := fun c hc ↦ by
    rintro _ ⟨_, ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩, rfl⟩
    have hv' : xc c * (v : seq.Model) ∈ E := by
      have hmem : (v : seq.Model) ∈ (xc c)⁻¹ • Ec c := by
        rw [← hFc_img c hc]; exact ⟨v, hv, rfl⟩
      rcases Set.mem_smul_set.mp hmem with ⟨z, hz, hzv⟩
      have : xc c * (v : seq.Model) = z := by rw [← hzv]; simp only [smul_eq_mul]; group
      rw [this]; exact hz.1
    have hprod : xc c * ((u * v : M.G₀) : seq.Model) =
        xc c * (xc c * ((u⁻¹ : M.G₀) : seq.Model))⁻¹ * (xc c * (v : seq.Model)) := by
      change xc c * ((u : seq.Model) * (v : seq.Model)) =
        xc c * (xc c * (u : seq.Model)⁻¹)⁻¹ * (xc c * (v : seq.Model))
      group
    -- Note `u ∈ (Fc c)⁻¹`, so `u⁻¹ ∈ Fc c`, hence `xc c * u⁻¹ ∈ E`.
    have huinv' : xc c * ((u⁻¹ : M.G₀) : seq.Model) ∈ E := by
      have hmem : ((u⁻¹ : M.G₀) : seq.Model) ∈ (xc c)⁻¹ • Ec c := by
        rw [← hFc_img c hc]; exact ⟨u⁻¹, Set.mem_inv.mp hu, rfl⟩
      rcases Set.mem_smul_set.mp hmem with ⟨z, hz, hzu⟩
      have : xc c * ((u⁻¹ : M.G₀) : seq.Model) = z := by
        rw [← hzu]; simp only [smul_eq_mul]; group
      rw [this]; exact hz.1
    have hinv_mem : (xc c * ((u⁻¹ : M.G₀) : seq.Model))⁻¹ ∈ E := by
      rw [← hEinv]; exact Set.inv_mem_inv.mpr huinv'
    change xc c * ((u * v : M.G₀) : seq.Model) ∈ E ^ 3
    rw [hprod, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, sq]
    exact Set.mul_mem_mul (Set.mul_mem_mul (hxc_spec c hc).1 hinv_mem) hv'
  have hDc_meas : ∀ c ∈ I, MeasurableSet (Dc c) := fun c hc ↦
    ((((hFc_comp c hc).inv.mul (hFc_comp c hc)).image continuous_subtypeVal).image
      (continuous_const_mul (xc c))).isClosed.measurableSet
  have hDc_disj : (I : Set _).PairwiseDisjoint Dc := fun c₁ hc₁ c₂ hc₂ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne <| by
      have h1 : π₀ z = c₁ := hDc_sub_coset c₁ hc₁ hz₁
      have h2 : π₀ z = c₂ := hDc_sub_coset c₂ hc₂ hz₂
      exact h1.symm.trans h2
  have hEc_disj : (I : Set _).PairwiseDisjoint Ec := fun c₁ _ c₂ _ hne ↦
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne <| by
      have h1 : π₀ z = c₁ := hz₁.2
      have h2 : π₀ z = c₂ := hz₂.2
      exact h1.symm.trans h2
  have hdoub_c : ∀ c ∈ I, (2 : ℝ≥0∞) ^ m * μ (Ec c) ≤ μ (Dc c) := fun c hc ↦ by
    have h1 : (2 : ℝ≥0∞) ^ m * μ₀ (Fc c) ≤ μ₀ ((Fc c)⁻¹ * Fc c) :=
      measure_doubling_of_compact_normal_quot M.q M.continuous_q M.surjective_q
        (fun hK ↦ M.isCompact_preimage_q hK) M.isCompact_ker_q
        (ENNReal.pow_ne_top (by norm_num)) hL_doub μ₀ (hFc_comp c hc)
    have hμFc : μ₀ (Fc c) = μ (Ec c) := by
      rw [hμ₀_apply, hFc_img c hc, hμ_smul]
    have hμDc : μ (Dc c) = μ₀ ((Fc c)⁻¹ * Fc c) := by
      dsimp only [Dc]
      rw [hμ_smul, ← hμ₀_apply]
    rwa [hμFc, ← hμDc] at h1
  have hlow : (2 : ℝ≥0∞) ^ m * μ E ≤ μ (E ^ 3) := by
    calc (2 : ℝ≥0∞) ^ m * μ E
        = (2 : ℝ≥0∞) ^ m * μ (⋃ c ∈ I, Ec c) := by rw [← hE_eq_union]
      _ = (2 : ℝ≥0∞) ^ m * ∑ c ∈ I, μ (Ec c) := by
          rw [measure_biUnion_finset hEc_disj fun c hc ↦ (hEc_comp c hc).isClosed.measurableSet]
      _ = ∑ c ∈ I, (2 : ℝ≥0∞) ^ m * μ (Ec c) := Finset.mul_sum _ _ _
      _ ≤ ∑ c ∈ I, μ (Dc c) := Finset.sum_le_sum hdoub_c
      _ = μ (⋃ c ∈ I, Dc c) := (measure_biUnion_finset hDc_disj hDc_meas).symm
      _ ≤ μ (E ^ 3) := measure_mono (Set.iUnion₂_subset hDc_sub_E3)
  have hineq : (2 : ℝ≥0∞) ^ m * μ E ≤ ENNReal.ofReal (seq.K ^ 2) * μ E :=
    hlow.trans hE3_upper
  have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_fin) hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sq_nonneg seq.K)] at htoR
  have h2real : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2real] at htoR
  exact le_of_mul_le_mul_right htoR (ENNReal.toReal_pos (ne_of_gt hE_pos) hE_fin)

/-- Arithmetic step conversion: `(2 : ℝ) ^ m ≤ K ^ 2` with `1 ≤ K` implies
`((m + 1 : ℕ) : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6`. -/
private lemma step_bound_of_two_pow_le_sq {K : ℝ} (hK : 1 ≤ K) {m : ℕ}
    (hm : (2 : ℝ) ^ m ≤ K ^ 2) :
    ((m + 1 : ℕ) : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 := by
  have hlog : Real.logb 2 ((2 : ℝ) ^ m) ≤ Real.logb 2 (K ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hm
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  have hlog_nn : 0 ≤ Real.logb 2 K := Real.logb_nonneg (by norm_num) hK
  have hfl_nn : 0 ≤ ⌊Real.logb 2 K⌋ := Int.floor_nonneg.mpr hlog_nn
  have hfl_lt : Real.logb 2 K < (⌊Real.logb 2 K⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hm_lt : (m : ℝ) < (2 * ⌊Real.logb 2 K⌋ + 2 : ℤ) := by
    push_cast at hlog ⊢; linarith
  have hm_int : (m : ℤ) < 2 * ⌊Real.logb 2 K⌋ + 2 := by exact_mod_cast hm_lt
  omega

end VolumeBound

/-! ### Double-Sandwich Sharp Nilpotency Step for Gleason Ball Quotients -/

section SharpStep

/-- Local copy: `gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ` is generated by the image of
the open ball `{g | gleasonNorm B g < ρ}`. -/
private lemma closure_quot_ball_eq_top' {G : Type*} [Group G] {B : Set G}
    (hBinv : B⁻¹ = B) (ρ : ℝ) [(gleasonCoreIn B hBinv ρ).Normal] :
    Subgroup.closure
      {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
        quotGleasonNorm B hBinv ρ q < ρ} = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hsub : Subgroup.closure (gleasonBall B ρ) ≤
      Subgroup.map (gleasonBallSubgroup B ρ).subtype
        ((Subgroup.closure {q : gleasonBallSubgroup B ρ ⧸ gleasonCoreIn B hBinv ρ |
          quotGleasonNorm B hBinv ρ q < ρ}).comap
          (QuotientGroup.mk' (gleasonCoreIn B hBinv ρ))) := by
    rw [Subgroup.closure_le]
    intro x hx
    exact ⟨⟨x, Subgroup.subset_closure hx⟩, Subgroup.subset_closure hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hsub g.property
  have hgy : y = g := Subtype.ext hyx
  rwa [← hgy]

/-- The first term of the upper central series equals the center. -/
private lemma upperCentralSeries_one_eq_center' (Q : Type*) [Group Q] :
    upperCentralSeries Q 1 = Subgroup.center Q := by
  ext x
  simp only [mem_upperCentralSeries_succ_iff, upperCentralSeries_zero, Subgroup.mem_bot,
    Subgroup.mem_center_iff, commutatorElement_def]
  constructor
  · intro h y
    have hy := h y
    calc y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
      _ = x * y := by rw [hy]; group
  · intro h y
    rw [← h y]; group

/-- Purely algebraic lemma: in a nilpotent group `Q`, if a normal subgroup `K ◁ Q` is not central,
then `K` contains an element of `upperCentralSeries Q 2 \ upperCentralSeries Q 1`. -/
private lemma exists_mem_upperCentralSeries_two_not_one {Q : Type*} [Group Q] {d : ℕ}
    (hnil : IsNilpotentOfStep Q d) {K : Subgroup Q} [hKnorm : K.Normal]
    (hnot : ¬ K ≤ Subgroup.center Q) :
    ∃ k ∈ K, k ∈ upperCentralSeries Q 2 ∧ k ∉ upperCentralSeries Q 1 := by
  classical
  have htop : upperCentralSeries Q d = ⊤ :=
    (isNilpotentOfStep_iff_upperCentralSeries_eq_top Q d).mp hnil
  have hnot1 : ¬ K ≤ upperCentralSeries Q 1 := by
    rwa [upperCentralSeries_one_eq_center']
  have hex : ∃ j : ℕ, ∃ k ∈ K,
      k ∈ upperCentralSeries Q (j + 1) ∧ k ∉ upperCentralSeries Q 1 := by
    rw [not_le_iff_exists_mem_notMem] at hnot1
    obtain ⟨k, hkK, hk1⟩ := hnot1
    cases d with
    | zero =>
      exfalso
      have h1 : k ∈ upperCentralSeries Q 0 := by rw [htop]; trivial
      exact hk1 (upperCentralSeries_mono Q (Nat.zero_le 1) h1)
    | succ d' =>
      exact ⟨d', k, hkK, by rw [htop]; trivial, hk1⟩
  set j := Nat.find hex
  obtain ⟨k, hkK, hkj, hk1⟩ := Nat.find_spec hex
  change k ∈ upperCentralSeries Q (j + 1) at hkj
  have hj_ne0 : j ≠ 0 := fun h0 ↦ hk1 (by rw [h0] at hkj; exact hkj)
  by_cases hj1 : j = 1
  · exact ⟨k, hkK, by rw [hj1] at hkj; exact hkj, hk1⟩
  · exfalso
    have hj_ge2 : 2 ≤ j := by omega
    have hnot_two : k ∉ upperCentralSeries Q 2 := fun hk2 ↦
      Nat.find_min hex (by omega : 1 < j) ⟨k, hkK, hk2, hk1⟩
    have hcomm_not : ¬ ∀ g : Q, ⁅k, g⁆ ∈ upperCentralSeries Q 1 := fun hall ↦
      hnot_two (mem_upperCentralSeries_succ_iff.mpr hall)
    push Not at hcomm_not
    obtain ⟨g, hg⟩ := hcomm_not
    have hcommK : ⁅k, g⁆ ∈ K := by
      have hid : ⁅k, g⁆ = k * (g * k⁻¹ * g⁻¹) := by
        simp [commutatorElement_def, mul_assoc]
      rw [hid]
      exact K.mul_mem hkK (hKnorm.conj_mem k⁻¹ (K.inv_mem hkK) g)
    have hcomm_j : ⁅k, g⁆ ∈ upperCentralSeries Q j :=
      mem_upperCentralSeries_succ_iff.mp hkj g
    have hpred : j - 1 + 1 = j := by omega
    exact Nat.find_min hex (by omega : j - 1 < j) ⟨⁅k, g⁆, hcommK, hpred ▸ hcomm_j, hg⟩

/-- **Sharp Breuillard–Green–Tao Nilpotency Step Theorem**: every approximate-subgroup sequence
`seq` admits a connected Lie quotient `M`, a symmetric internal sandwich `S` with
`S.B n ⊆ A n ^ 4` a.e., a `FiniteGleasonFrame S`, a uniform radius `0 < ρ ≤ F.δ`, and a step
`s : ℕ` with `(s : ℤ) ≤ 6 * ⌊Real.logb 2 seq.K⌋ + 6` such that the Gleason ball quotient
`gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ` is nilpotent of step at most `s`
almost everywhere along `ultraFilter`. -/
theorem ApproxSeq.exists_sharp_nilpotent_ballQuotient (seq : ApproxSeq) :
    ∃ (M : LieQuotient seq) (S : LieSandwich M) (F : FiniteGleasonFrame S) (ρ : ℝ) (s : ℕ),
      0 < ρ ∧ ρ ≤ F.δ ∧
      (s : ℤ) ≤ 6 * ⌊Real.logb 2 seq.K⌋ + 6 ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ), S.B n ⊆ seq.A n ^ 4) ∧
      (∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ (hBinv : (S.B n)⁻¹ = S.B n) [(gleasonCoreIn (S.B n) hBinv ρ).Normal],
          IsNilpotentOfStep
            (gleasonBallSubgroup (S.B n) ρ ⧸ gleasonCoreIn (S.B n) hBinv ρ) s) := by
  classical
  -- Step 1: Yamabe connected Lie model `M` with `S.B n ⊆ A n ^ 4` a.e.
  obtain ⟨M, hker⟩ := seq.exists_lieModel_of_yamabe
  obtain ⟨S, hB_sub⟩ := M.exists_lieSandwich_subset_pow_four hker
  obtain ⟨F⟩ := S.exists_finiteGleasonFrame
  have hnilL : IsNilpotentOfStep M.L (Module.finrank ℝ (LieSpace M.D)) := F.isNilpotentOfStep_L
  -- Step 2: Compact central subgroup `T ≤ center M.L` and volume doubling `2 ^ m ≤ K ^ 2`.
  obtain ⟨T, hT_norm, m, -, hT_comp, hT_lie, hL_doub⟩ :=
    exists_compact_central_quot_doubling M.D hnilL
  let _ : T.Normal := hT_norm
  let _ : T2Space (M.L ⧸ T) := t2Space_quotient_of_isClosed T hT_comp.isClosed
  let _ : LocallyCompactSpace (M.L ⧸ T) := locallyCompactSpace_quotient T
  let _ : FirstCountableTopology (M.L ⧸ T) := firstCountableTopology_quotient T
  let _ : ConnectedSpace (M.L ⧸ T) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  obtain ⟨-, D', hD'_dim⟩ := hT_lie hT_comp
  have h2m_le : (2 : ℝ) ^ m ≤ seq.K ^ 2 := M.two_pow_le_K_sq_of_doubling hL_doub
  have hstep_bd : ((m + 1 : ℕ) : ℤ) ≤ 6 * ⌊Real.logb 2 seq.K⌋ + 6 :=
    step_bound_of_two_pow_le_sq seq.hK h2m_le
  -- Step 3: Auxiliary quotient model `M' = M ⧸ T`, its sandwich `S'`, and frame `F'`.
  have hker'_comp : IsCompact (((QuotientGroup.mk' T).comp M.q).ker : Set M.G₀) := by
    have heq : (((QuotientGroup.mk' T).comp M.q).ker : Set M.G₀) = M.q ⁻¹' (T : Set M.L) := by
      ext x
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, Set.mem_preimage]
      exact QuotientGroup.eq_one_iff (M.q x)
    rw [heq]
    exact M.isCompact_preimage_q hT_comp
  let M' : LieQuotient seq :=
    { G₀ := M.G₀
      L := M.L ⧸ T
      instGroupL := inferInstance
      instTopL := inferInstance
      instTopGroupL := inferInstance
      instT2L := inferInstance
      instLCL := inferInstance
      instFCL := inferInstance
      instConnL := inferInstance
      q := (QuotientGroup.mk' T).comp M.q
      continuous_q := QuotientGroup.continuous_mk.comp M.continuous_q
      isOpenMap_q := QuotientGroup.isOpenMap_coe.comp M.isOpenMap_q
      surjective_q := (QuotientGroup.mk'_surjective T).comp M.surjective_q
      isCompact_ker_q := hker'_comp
      D := D' }
  obtain ⟨S', -⟩ := M'.exists_lieSandwich isOpen_univ (Set.subset_univ _)
  obtain ⟨F'⟩ := S'.exists_finiteGleasonFrame
  obtain ⟨ρ', hρ'_pos, -, hlcs'⟩ := F'.exists_lowerCentralSeriesOne_gleasonNorm_eq_zero
  rw [show Module.finrank ℝ (LieSpace M'.D) = m from hD'_dim] at hlcs'
  -- Step 4: Uniform conjugation bound for `H'_n = {x | gleasonNorm (S'.B n) x = 0}` on `S.B n`.
  let H'_set : ∀ n, Set (seq.G n) := fun n ↦ {x : seq.G n | gleasonNorm (S'.B n) x = 0}
  have hH'_out : ∀ g : UltraGroup seq.G, g ∈ ultraSet H'_set →
      ∃ (hg_bd : g ∈ seq.boundedSubgroup) (hg_G₀ : seq.proj ⟨g, hg_bd⟩ ∈ M.G₀),
        M.projL ⟨⟨g, hg_bd⟩, hg_G₀⟩ ∈ (T : Set M.L) := by
    intro g hg
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
    have hx0 : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S'.B n) (x n) = 0 := hg
    have htend :
        Tendsto (fun n ↦ gleasonNorm (S'.B n) (x n)) (ultraFilter : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.congr' (hx0.mono fun _ h ↦ h.symm)
    obtain ⟨g', hg'_eq, hg'_1⟩ := F'.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp htend
    have hbd : UltraGroup.mk x ∈ seq.boundedSubgroup := hg'_eq ▸ g'.val.property
    have hG₀ : seq.proj ⟨UltraGroup.mk x, hbd⟩ ∈ M.G₀ := by
      have heq : (⟨UltraGroup.mk x, hbd⟩ : seq.boundedSubgroup) = g'.val := Subtype.ext hg'_eq
      rw [heq]; exact g'.property
    refine ⟨hbd, hG₀, ?_⟩
    have hq1 : QuotientGroup.mk' T (M.projL ⟨⟨UltraGroup.mk x, hbd⟩, hG₀⟩) = 1 := by
      have heq : (⟨⟨UltraGroup.mk x, hbd⟩, hG₀⟩ : M'.liftSubgroup) = g' :=
        Subtype.ext (Subtype.ext hg'_eq)
      change M'.projL ⟨⟨UltraGroup.mk x, hbd⟩, hG₀⟩ = 1
      rw [heq]
      exact hg'_1
    exact (QuotientGroup.eq_one_iff _).mp hq1
  obtain ⟨C_T, hC_T1, hconjT⟩ :=
    S.exists_gleasonNorm_conj_le F.δ_pos F.escape_sum hT_comp hH'_out
  -- Step 5: Small `S.B n`-ball lies inside `gleasonBall (S'.B n) ρ'` a.e.
  have hball_ex : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ F.δ ∧
      ∀ᶠ n in (ultraFilter : Filter ℕ),
        gleasonBall (S.B n) ρ₀ ⊆ gleasonBall (S'.B n) ρ' := by
    by_contra hnot
    push Not at hnot
    let E : ℕ → ∀ n, Set (seq.G n) := fun k n ↦
      {x : seq.G n |
        gleasonNorm (S.B n) x < F.δ / ((k : ℝ) + 1) ∧ ρ' ≤ gleasonNorm (S'.B n) x}
    have hE_anti : ∀ {i j : ℕ}, i ≤ j → ∀ n, E j n ⊆ E i n := fun hij n x hx ↦ by
      refine ⟨lt_of_lt_of_le hx.1 ?_, hx.2⟩
      exact div_le_div_of_nonneg_left (le_of_lt F.δ_pos) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)
    have hE_ne : ∀ k : ℕ, (ultraSet (E k)).Nonempty := fun k ↦ by
      have hkpos : 0 < F.δ / ((k : ℝ) + 1) := div_pos F.δ_pos (by positivity)
      have hkδ : F.δ / ((k : ℝ) + 1) ≤ F.δ :=
        div_le_self (le_of_lt F.δ_pos) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hbad := hnot (F.δ / ((k : ℝ) + 1)) hkpos hkδ
      refine (ultraSet_nonempty_iff (E k)).mpr (hbad.mono fun n hn ↦ ?_)
      obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp hn
      exact ⟨x, hx1, not_lt.mp hx2⟩
    have hfip : ∀ N : ℕ, (⋂ j ≤ N, ultraSet (E j)).Nonempty := fun N ↦ by
      obtain ⟨g, hg⟩ := hE_ne N
      exact ⟨g, Set.mem_iInter₂.mpr fun j hj ↦
        ultraSet_subset_of_eventually (Filter.Eventually.of_forall (hE_anti hj)) hg⟩
    obtain ⟨g, hg⟩ := iInter_ultraSet_nonempty E hfip
    obtain ⟨x, rfl⟩ := UltraGroup.mk_surjective g
    have htendS :
        Tendsto (fun n ↦ gleasonNorm (S.B n) (x n)) (ultraFilter : Filter ℕ) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (F.δ / ε)
      have hmemk : UltraGroup.mk x ∈ ultraSet (E k) := Set.mem_iInter.mp hg k
      refine hmemk.mono fun n hn ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)]
      have hdiv : F.δ / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : F.δ < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
        linarith
      exact lt_trans hn.1 hdiv
    obtain ⟨g₁, hg₁_eq, hg₁_1⟩ := F.tendsto_gleasonNorm_zero_iff_projL_eq_one.mp htendS
    have htendS' :
        Tendsto (fun n ↦ gleasonNorm (S'.B n) (x n)) (ultraFilter : Filter ℕ) (𝓝 0) := by
      refine F'.tendsto_gleasonNorm_zero_iff_projL_eq_one.mpr ⟨g₁, hg₁_eq, ?_⟩
      change QuotientGroup.mk' T (M.projL g₁) = 1
      rw [hg₁_1, map_one]
    have hlt_ρ' : ∀ᶠ n in (ultraFilter : Filter ℕ), gleasonNorm (S'.B n) (x n) < ρ' :=
      ((Metric.tendsto_nhds.mp htendS') ρ' hρ'_pos).mono fun n hn ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gleasonNorm_nonneg _ _)] at hn
    have hge_ρ' : ∀ᶠ n in (ultraFilter : Filter ℕ), ρ' ≤ gleasonNorm (S'.B n) (x n) :=
      (Set.mem_iInter.mp hg 0).mono fun _ h ↦ h.2
    obtain ⟨n, h1, h2⟩ := (hlt_ρ'.and hge_ρ').exists
    linarith
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_δ, hball_sub⟩ := hball_ex
  -- Step 6: Combine with baseline `d`-step nilpotency at `ρ_nil` and shrink `ρ`.
  obtain ⟨ρ_nil, hρnil_pos, -, hlcs_nil⟩ := F.exists_lowerCentralSeriesOne_gleasonNorm_eq_zero
  let ρ : ℝ :=
    min (min ρ₀ ρ_nil) (min (F.δ / (8 * (C_T + 1))) (F.δ ^ 2 / (16 * (C_T + 1))))
  have hρ_pos : 0 < ρ := by
    have hCT_pos : 0 < C_T + 1 := by linarith
    exact lt_min (lt_min hρ₀_pos hρnil_pos)
      (lt_min (div_pos F.δ_pos (by linarith)) (div_pos (sq_pos_of_pos F.δ_pos) (by linarith)))
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_le_ρnil : ρ ≤ ρ_nil := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_δ : ρ ≤ F.δ := hρ_le_ρ₀.trans hρ₀_δ
  have hCTρ_1 : (C_T + 1) * ρ ≤ F.δ / 8 := by
    have hCT_pos : 0 < C_T + 1 := by linarith
    have h1 : ρ ≤ F.δ / (8 * (C_T + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCT_pos)
    have heq : (C_T + 1) * (F.δ / (8 * (C_T + 1))) = F.δ / 8 := by
      field_simp [ne_of_gt hCT_pos]
    linarith
  have hCTρ_2 : (C_T + 1) * ρ ≤ F.δ ^ 2 / 16 := by
    have hCT_pos : 0 < C_T + 1 := by linarith
    have h1 : ρ ≤ F.δ ^ 2 / (16 * (C_T + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCT_pos)
    have heq : (C_T + 1) * (F.δ ^ 2 / (16 * (C_T + 1))) = F.δ ^ 2 / 16 := by
      field_simp [ne_of_gt hCT_pos]
    linarith
  refine ⟨M, S, F, ρ, m + 1, hρ_pos, hρ_le_δ, hstep_bd, hB_sub, ?_⟩
  refine (S.B_props.and (S'.B_props.and (F.escape_sum.and
    (hlcs'.and (hlcs_nil.and (hconjT.and hball_sub)))))).mono
      fun n ⟨⟨_, h1B, _⟩, ⟨_, _, hB'inv⟩, hδn, hlcs'n, hlcs_niln, hconjTn, hballn⟩
        hBinv hNorm ↦ ?_
  let Gn := gleasonBallSubgroup (S.B n) ρ
  let Hn := gleasonCoreIn (S.B n) hBinv ρ
  let Qn := Gn ⧸ Hn
  let πn : Gn →* Qn := QuotientGroup.mk' Hn
  -- Baseline `d`-step nilpotency of `Qn` from `hlcs_niln`.
  have hGn_le_nil : Gn ≤ gleasonBallSubgroup (S.B n) ρ_nil :=
    Subgroup.closure_mono fun x hx ↦ lt_of_lt_of_le hx hρ_le_ρnil
  have hQn_nil_d : IsNilpotentOfStep Qn (Module.finrank ℝ (LieSpace M.D)) := by
    rw [isNilpotentOfStep_iff, ← map_lowerCentralSeriesOne_eq_of_surjective
      (QuotientGroup.mk'_surjective Hn), eq_bot_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [Subgroup.mem_bot]
    change QuotientGroup.mk g = 1
    rw [QuotientGroup.eq_one_iff]
    have hmem : Subgroup.inclusion hGn_le_nil g ∈
        lowerCentralSeriesOne (gleasonBallSubgroup (S.B n) ρ_nil)
          (Module.finrank ℝ (LieSpace M.D) + 1) :=
      map_lowerCentralSeriesOne_le (Subgroup.inclusion hGn_le_nil) _ ⟨g, hg, rfl⟩
    exact hlcs_niln _ hmem
  -- Every element of `K̄ := lowerCentralSeriesOne Qn (m + 1)` lifts to an element of `Gn` with
  -- `gleasonNorm (S'.B n) k₀.1 = 0`.
  have hGn_le_S' : Gn ≤ gleasonBallSubgroup (S'.B n) ρ' :=
    Subgroup.closure_mono fun x hx ↦ hballn (lt_of_lt_of_le hx hρ_le_ρ₀)
  let Kbar : Subgroup Qn := lowerCentralSeriesOne Qn (m + 1)
  have hKbar_cent : Kbar ≤ Subgroup.center Qn := by
    by_contra hnot
    obtain ⟨k, hkK, hk2, hk1⟩ := exists_mem_upperCentralSeries_two_not_one hQn_nil_d hnot
    -- Lift `k ∈ Kbar` to `k₀ ∈ lowerCentralSeriesOne Gn (m + 1)`.
    have hk_map : k ∈ (lowerCentralSeriesOne Gn (m + 1)).map πn := by
      rwa [map_lowerCentralSeriesOne_eq_of_surjective (QuotientGroup.mk'_surjective Hn)]
    obtain ⟨k₀, hk₀_lcs, hk₀_eq⟩ := hk_map
    have hk₀_zero' : gleasonNorm (S'.B n) k₀.val = 0 := by
      have hmem : Subgroup.inclusion hGn_le_S' k₀ ∈
          lowerCentralSeriesOne (gleasonBallSubgroup (S'.B n) ρ') (m + 1) :=
        map_lowerCentralSeriesOne_le (Subgroup.inclusion hGn_le_S') _ ⟨k₀, hk₀_lcs, rfl⟩
      exact hlcs'n _ hmem
    have hk₀_pow_zero' : ∀ r : ℕ, gleasonNorm (S'.B n) (k₀.val ^ r) = 0 := fun r ↦
      (gleasonZeroSubgroup (S'.B n) hB'inv).pow_mem hk₀_zero' r
    -- Since `k ∉ center Qn` and `{q | quotGleasonNorm q < ρ}` generates `Qn`, find `q` with
    -- `quotGleasonNorm q < ρ` and `⁅k, q⁆ ≠ 1`.
    have hq_ex : ∃ q : Qn, quotGleasonNorm (S.B n) hBinv ρ q < ρ ∧ ⁅k, q⁆ ≠ 1 := by
      by_contra hall
      push Not at hall
      have hk_in_1 : k ∈ upperCentralSeries Qn 1 := by
        rw [mem_upperCentralSeries_succ_iff_of_closure (closure_quot_ball_eq_top' hBinv ρ)]
        intro q hq
        rw [upperCentralSeries_zero, Subgroup.mem_bot]
        exact hall q hq
      exact hk1 hk_in_1
    obtain ⟨q, hq_lt, hkq_ne⟩ := hq_ex
    obtain ⟨g₀, hg₀_eq⟩ := QuotientGroup.mk'_surjective Hn q
    set z : Qn := ⁅k, q⁆
    have hz_cent : z ∈ Subgroup.center Qn := by
      rw [← upperCentralSeries_one_eq_center']
      exact mem_upperCentralSeries_succ_iff.mp hk2 q
    -- For every `r : ℕ`, `quotGleasonNorm (z ^ r) < (C_T + 1) * ρ`.
    have hz_pow_lt :
        ∀ r : ℕ, quotGleasonNorm (S.B n) hBinv ρ (z ^ r) < (C_T + 1) * ρ := fun r ↦ by
      have hpow_comm : z ^ r = ⁅k ^ r, q⁆ :=
        (commutatorElement_pow_left_of_mem_center hz_cent r).symm
      rw [hpow_comm, ← hk₀_eq, ← hg₀_eq, ← map_pow, ← map_commutatorElement]
      change
        gleasonNorm (S.B n) (k₀.val ^ r * g₀.val * (k₀.val ^ r)⁻¹ * g₀.val⁻¹) < (C_T + 1) * ρ
      have h1 := gleasonNorm_mul_le (S.B n) (k₀.val ^ r * g₀.val * (k₀.val ^ r)⁻¹) g₀.val⁻¹
      have h2 := hconjTn (k₀.val ^ r) (hk₀_pow_zero' r) g₀.val
      have h3 : gleasonNorm (S.B n) g₀.val⁻¹ = gleasonNorm (S.B n) g₀.val :=
        gleasonNorm_inv hBinv g₀.val
      have hg₀_lt : gleasonNorm (S.B n) g₀.val < ρ := by
        rw [← hg₀_eq] at hq_lt
        exact hq_lt
      have hCT_pos : 0 < C_T + 1 := by linarith
      nlinarith
    have hz_pos : 0 < quotGleasonNorm (S.B n) hBinv ρ z := by
      have hne0 : quotGleasonNorm (S.B n) hBinv ρ z ≠ 0 :=
        fun h0 ↦ hkq_ne ((quotGleasonNorm_eq_zero_iff z).mp h0)
      exact lt_of_le_of_ne (quotGleasonNorm_nonneg z) (Ne.symm hne0)
    have hz_lt_δ4 : quotGleasonNorm (S.B n) hBinv ρ z < F.δ / 4 := by
      have h1 := hz_pow_lt 1
      rw [pow_one] at h1
      linarith
    let r : ℕ := ⌊(F.δ / 2) / quotGleasonNorm (S.B n) hBinv ρ z⌋₊
    have hr_le : (r : ℝ) * quotGleasonNorm (S.B n) hBinv ρ z ≤ F.δ / 2 := by
      have h1 : (r : ℝ) ≤ (F.δ / 2) / quotGleasonNorm (S.B n) hBinv ρ z :=
        Nat.floor_le (div_nonneg (by linarith [F.δ_pos]) (le_of_lt hz_pos))
      exact (mul_le_mul_of_nonneg_right h1 (le_of_lt hz_pos)).trans_eq
        (div_mul_cancel₀ _ (ne_of_gt hz_pos))
    have hr_ge : F.δ / 4 ≤ (r : ℝ) * quotGleasonNorm (S.B n) hBinv ρ z := by
      have h1 : (F.δ / 2) / quotGleasonNorm (S.B n) hBinv ρ z < (r : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 hz_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hz_pos)] at h2
      linarith
    obtain ⟨z₀, hz₀_eq⟩ := QuotientGroup.mk'_surjective Hn z
    have hpow_ge : F.δ ^ 2 / 8 ≤ quotGleasonNorm (S.B n) hBinv ρ (z ^ r) := by
      rw [← hz₀_eq, ← map_pow]
      have hz₀_norm : gleasonNorm (S.B n) z₀.val = quotGleasonNorm (S.B n) hBinv ρ z := by
        rw [← hz₀_eq]; rfl
      have hgl := gleasonNorm_pow_ge_of_escape_sum h1B hδn (hz₀_norm.symm ▸ hr_le)
      change F.δ ^ 2 / 8 ≤ gleasonNorm (S.B n) (z₀.val ^ r)
      have hmid : F.δ ^ 2 / 8 ≤ (F.δ / 2) * (r : ℝ) * gleasonNorm (S.B n) z₀.val := by
        rw [hz₀_norm]
        have := mul_le_mul_of_nonneg_left hr_ge (by linarith [F.δ_pos] : 0 ≤ F.δ / 2)
        nlinarith
      exact hmid.trans hgl
    have hcontra_lt := hz_pow_lt r
    have hδ2_pos : 0 < F.δ ^ 2 := sq_pos_of_pos F.δ_pos
    linarith
  rw [isNilpotentOfStep_iff, lowerCentralSeriesOne_succ_eq_commutator Qn (Nat.succ_pos m),
    eq_bot_iff, Subgroup.commutator_le]
  intro a ha b _
  rw [Subgroup.mem_bot, commutatorElement_def, ← Subgroup.mem_center_iff.mp (hKbar_cent ha) b]
  group

end SharpStep

end Group
