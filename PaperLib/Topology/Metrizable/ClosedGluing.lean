module

public import PaperLib.Topology.Compactness.Michael
public import PaperLib.Topology.Maps.Proper
public import PaperLib.Topology.Metrizable.NagataSmirnov

/-!
# The Hanai–Morita–Stone Theorem and Metrizability of Closed Adjunction Spaces

This module establishes the Hanai–Morita–Stone theorem that proper continuous surjections (and
closed continuous surjections with compact fibers) preserve paracompactness and metrizability,
together with the closed adjunction space `TopologicalSpace.ClosedGluing i₁ i₂` ($M_1 \cup_L M_2$)
along maps $i_1 : L \to M_1$ and $i_2 : L \to M_2$: universal property (`lift`), injectivity and
seam characterizations, properness of the quotient projection, closed embeddings of the summands,
and metrizability of $M_1 \cup_L M_2$ when $M_1, M_2$ are metrizable and $i_1, i_2$ are closed
embeddings, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsProperMap.paracompactSpace_of_metrizableSpace`,
  `IsProperMap.metrizableSpace_of_metrizableSpace`,
  `IsClosedMap.metrizableSpace_of_isCompact_preimage`,
  `IsProperMap.metrizableSpace_range`:
  the Hanai–Morita–Stone theorem for proper surjections and closed surjections with compact fibers.
- `TopologicalSpace.closedGluingSetoid`, `TopologicalSpace.ClosedGluing`,
  `TopologicalSpace.ClosedGluing.mk`, `TopologicalSpace.ClosedGluing.inl`,
  `TopologicalSpace.ClosedGluing.inr`, `TopologicalSpace.ClosedGluing.lift`,
  `TopologicalSpace.ClosedGluing.isProperMap_mk`,
  `TopologicalSpace.ClosedGluing.isClosedEmbedding_inl`,
  `TopologicalSpace.ClosedGluing.isClosedEmbedding_inr`,
  `TopologicalSpace.ClosedGluing.metrizableSpace`:
  closed adjunction spaces $M_1 \cup_L M_2$ along closed embeddings and their metrizability.
- `TopologicalSpace.metrizableSpace_closedGluing_real_unitInterval`,
  `TopologicalSpace.isClosedEmbedding_inl_closedGluing_real_unitInterval`:
  positive witnesses on $\mathbb{R} \cup_{\{0\}} [0, 1]$.

## References

* Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*,
  arXiv:2311.11624 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped Topology

universe u v w

/-! ### 1. The Hanai–Morita–Stone Theorem -/

section HanaiMoritaStone

private lemma locallyFinite_image_of_isProperMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f)
    {β : Type*} {F : β → Set X} (hFlf : LocallyFinite F) :
    LocallyFinite (fun b ↦ f '' F b) := fun y ↦ by
  classical
  have hex : ∀ x : f ⁻¹' {y},
      ∃ N : Set X, IsOpen N ∧ x.val ∈ N ∧ {b | (F b ∩ N).Nonempty}.Finite := fun x ↦ by
    obtain ⟨T, hTx, hTfin⟩ := hFlf x.val
    obtain ⟨N, hNT, hNo, hxN⟩ := mem_nhds_iff.mp hTx
    exact ⟨N, hNo, hxN, hTfin.subset fun b ⟨z, hzF, hzN⟩ ↦ ⟨z, hzF, hNT hzN⟩⟩
  choose N hNo hxN hNfin using hex
  have hKc : IsCompact (f ⁻¹' {y}) := hf.isCompact_preimage isCompact_singleton
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun x : f ⁻¹' {y} ↦ N x) (fun x ↦ hNo x)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩
  let G : Set X := ⋃ x ∈ s, N x
  have hGo : IsOpen G := isOpen_biUnion fun x _ ↦ hNo x
  let M : Set Y := Set.kernImage f G
  have hMo : IsOpen M := isClosedMap_iff_kernImage.mp hf.isClosedMap hGo
  have hyM : y ∈ M := subset_kernImage_iff.mpr hs (mem_singleton y)
  refine ⟨M, hMo.mem_nhds hyM, (s.finite_toSet.biUnion fun x _ ↦ hNfin x).subset ?_⟩
  rintro b ⟨z, ⟨w, hwF, rfl⟩, hzM⟩
  obtain ⟨x, hxs, hwN⟩ := mem_iUnion₂.mp (hzM rfl)
  exact mem_iUnion₂.mpr ⟨x, hxs, w, hwF, hwN⟩

/-- **Hanai–Morita–Stone paracompactness theorem**: the codomain of a proper continuous
surjection from a metrizable space is paracompact. -/
theorem IsProperMap.paracompactSpace_of_metrizableSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace X]
    {f : X → Y} (hf : IsProperMap f) (hsurj : Surjective f) :
    ParacompactSpace Y := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  refine paracompactSpace_of_closed_locallyFinite_refinement fun α U hUo hUcov ↦ ?_
  have hUpre_o : ∀ a, IsOpen (f ⁻¹' U a) := fun a ↦ (hUo a).preimage hf.continuous
  have hUpre_cov : ⋃ a, f ⁻¹' U a = univ := by
    rw [← preimage_iUnion, hUcov, preimage_univ]
  have hcov_X : ∀ x : X, ∃ a : α, x ∈ f ⁻¹' U a := fun x ↦
    mem_iUnion.mp (hUpre_cov ▸ mem_univ x)
  choose indX hindX using hcov_X
  have hexW : ∀ x : X, ∃ W : Set X, (x ∈ W ∧ IsOpen W) ∧ closure W ⊆ f ⁻¹' U (indX x) := fun x ↦
    (hasBasis_opens_closure x).mem_iff.mp ((hUpre_o (indX x)).mem_nhds (hindX x))
  choose W hW hWcl using hexW
  have hWcov : ⋃ x : X, W x = univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, (hW x).1⟩
  have : ParacompactSpace X := TopologicalSpace.paracompactSpace_of_metricSpace X
  obtain ⟨β, V, _, hVcov, hVlf, hVref⟩ :=
    ParacompactSpace.locallyFinite_refinement X W (fun x ↦ (hW x).2) hWcov
  let F : β → Set X := fun b ↦ closure (V b)
  have hKlf : LocallyFinite (fun b ↦ f '' F b) := locallyFinite_image_of_isProperMap hf hVlf.closure
  let S : Set (Set Y) := range (fun b ↦ f '' F b)
  refine ⟨S, fun K ↦ (K : Set Y), ?_, ?_, hKlf.on_range, ?_⟩
  · rintro ⟨K, b, rfl⟩
    exact hf.isClosedMap (F b) isClosed_closure
  · refine iUnion_eq_univ_iff.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨b, hxb⟩ := iUnion_eq_univ_iff.mp hVcov x
    exact ⟨⟨f '' F b, b, rfl⟩, x, subset_closure hxb, rfl⟩
  · rintro ⟨K, b, rfl⟩
    obtain ⟨x, hx⟩ := hVref b
    refine ⟨indX x, ?_⟩
    rintro y ⟨z, hzF, rfl⟩
    exact hWcl x ((closure_mono hx) hzF)

/-- **Hanai–Morita–Stone metrization theorem**: if $f : X \to Y$ is a proper continuous
surjection from a metrizable space $X$ onto a topological space $Y$, then $Y$ is metrizable. -/
theorem IsProperMap.metrizableSpace_of_metrizableSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace X]
    {f : X → Y} (hf : IsProperMap f) (hsurj : Surjective f) :
    TopologicalSpace.MetrizableSpace Y := by
  classical
  have : T3Space Y := hf.t3Space hsurj
  have : ParacompactSpace Y := hf.paracompactSpace_of_metrizableSpace hsurj
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : ParacompactSpace X := TopologicalSpace.paracompactSpace_of_metricSpace X
  have hex_cov : ∀ n : ℕ, ∃ (β : Type u) (F : β → Set X),
      (∀ b, IsClosed (F b)) ∧ (⋃ b, F b = univ) ∧ LocallyFinite F ∧
        ∀ b, ∃ x : X, F b ⊆ Metric.closedBall x (1 / (2 * ((n : ℝ) + 1))) := by
    intro n
    have hr : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have hcov : ⋃ x : X, Metric.ball x (1 / (2 * ((n : ℝ) + 1))) = univ :=
      iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, Metric.mem_ball_self hr⟩
    obtain ⟨β, V, _, hVcov, hVlf, hVref⟩ :=
      ParacompactSpace.locallyFinite_refinement X
        (fun x : X ↦ Metric.ball x (1 / (2 * ((n : ℝ) + 1))))
        (fun _ ↦ Metric.isOpen_ball) hcov
    refine ⟨β, fun b ↦ closure (V b), fun _ ↦ isClosed_closure,
      eq_univ_of_subset (iUnion_mono fun _ ↦ subset_closure) hVcov, hVlf.closure, fun b ↦ ?_⟩
    obtain ⟨x, hx⟩ := hVref b
    exact ⟨x, (closure_mono hx).trans Metric.closure_ball_subset_closedBall⟩
  choose β F hFc hFcov hFlf hFball using hex_cov
  let K : ∀ n : ℕ, β n → Set Y := fun n b ↦ f '' F n b
  have hKc : ∀ n b, IsClosed (K n b) := fun n b ↦ hf.isClosedMap _ (hFc n b)
  have hKcov : ∀ n, ⋃ b, K n b = univ := fun n ↦
    iUnion_eq_univ_iff.mpr fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      obtain ⟨b, hxb⟩ := iUnion_eq_univ_iff.mp (hFcov n) x
      exact ⟨b, x, hxb, rfl⟩
  have hKlf : ∀ n, LocallyFinite (K n) := fun n ↦ locallyFinite_image_of_isProperMap hf (hFlf n)
  let V : ℕ → Y → Set Y := fun n z ↦ ⋂ (b : β n) (_ : z ∉ K n b), (K n b)ᶜ
  have hVo : ∀ n z, IsOpen (V n z) := fun n z ↦ by
    have hcl : IsClosed (⋃ b : {b : β n // z ∉ K n b}, K n b.val) :=
      ((hKlf n).comp_injective Subtype.val_injective).isClosed_iUnion fun b ↦ hKc n b.val
    simpa [V, compl_iUnion, iInter_subtype] using hcl.isOpen_compl
  have hzV : ∀ n z, z ∈ V n z := fun n z ↦ mem_iInter₂.mpr fun _ hb ↦ hb
  have hVcov : ∀ n, ⋃ z : Y, V n z = univ := fun n ↦
    iUnion_eq_univ_iff.mpr fun z ↦ ⟨z, hzV n z⟩
  have hkey : ∀ y₀ : Y, ∀ O : Set Y, y₀ ∈ O → IsOpen O →
      ∃ n : ℕ, ∀ z : Y, y₀ ∈ V n z → V n z ⊆ O := fun y₀ O hy₀O hOo ↦ by
    by_contra! hnot
    have hex_witness : ∀ n : ℕ, ∃ z y : Y, y₀ ∈ V n z ∧ y ∈ V n z ∧ y ∉ O := fun n ↦ by
      obtain ⟨z, hz1, hz2⟩ := hnot n
      rw [not_subset] at hz2
      obtain ⟨y, hy1, hy2⟩ := hz2
      exact ⟨z, y, hz1, hy1, hy2⟩
    choose z y hy₀V hyV hyO using hex_witness
    have hex_pair : ∀ n : ℕ, ∃ (x u : X),
        f x = y₀ ∧ f u = z n ∧ dist x u ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨b, hxb⟩ := iUnion_eq_univ_iff.mp (hFcov n) (hsurj y₀).choose
      have hy₀K : y₀ ∈ K n b := ⟨_, hxb, (hsurj y₀).choose_spec⟩
      have hzb : z n ∈ K n b := by
        by_contra hnz
        exact mem_iInter₂.mp (hy₀V n) b hnz hy₀K
      obtain ⟨u, huF, huz⟩ := hzb
      obtain ⟨c, hcb⟩ := hFball n b
      refine ⟨(hsurj y₀).choose, u, (hsurj y₀).choose_spec, huz, ?_⟩
      have hx_ball := hcb hxb
      have hu_ball := hcb huF
      have htri := dist_triangle_right (hsurj y₀).choose u c
      have hdiv : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith [Metric.mem_closedBall.mp hx_ball, Metric.mem_closedBall.mp hu_ball]
    have hex_pair₂ : ∀ n : ℕ, ∃ (w v : X),
        f w = y n ∧ f v = z n ∧ dist w v ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨b, hwb⟩ := iUnion_eq_univ_iff.mp (hFcov n) (hsurj (y n)).choose
      have hyK : y n ∈ K n b := ⟨_, hwb, (hsurj (y n)).choose_spec⟩
      have hzb : z n ∈ K n b := by
        by_contra hnz
        exact mem_iInter₂.mp (hyV n) b hnz hyK
      obtain ⟨v, hvF, hvz⟩ := hzb
      obtain ⟨c, hcb⟩ := hFball n b
      refine ⟨(hsurj (y n)).choose, v, (hsurj (y n)).choose_spec, hvz, ?_⟩
      have hw_ball := hcb hwb
      have hv_ball := hcb hvF
      have htri := dist_triangle_right (hsurj (y n)).choose v c
      have hdiv : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith [Metric.mem_closedBall.mp hw_ball, Metric.mem_closedBall.mp hv_ball]
    choose x u hfx hfu hdxu using hex_pair
    choose w v hfw hfv hdwv using hex_pair₂
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have hfx_lim : Tendsto f (𝒰.map x) (𝓝 y₀) := by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      simp [Function.comp_def, hfx]
    obtain ⟨xLim, hxLim_eq, hx_lim⟩ := hf.ultrafilter_le_nhds_of_tendsto hfx_lim
    have h_inv_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 𝒰 (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰
    have hu_lim : Tendsto u 𝒰 (𝓝 xLim) := by
      have hx_tend : Tendsto x 𝒰 (𝓝 xLim) := by
        rw [Tendsto, ← Ultrafilter.coe_map]
        exact hx_lim
      rw [Metric.tendsto_nhds] at hx_tend ⊢
      intro ε hε
      filter_upwards [hx_tend (ε / 2) (half_pos hε),
        h_inv_zero (Iio_mem_nhds (half_pos hε))] with n hxn hn
      have hlt : dist (x n) (u n) < ε / 2 := (hdxu n).trans_lt hn
      have hle : dist (u n) xLim ≤ dist (x n) (u n) + dist (x n) xLim := by
        simpa [dist_comm (u n) (x n)] using dist_triangle_left (u n) xLim (x n)
      linarith
    have hz_lim : Tendsto z 𝒰 (𝓝 y₀) := by
      have hf_lim := (hf.continuous.tendsto xLim).comp hu_lim
      simpa [Function.comp_def, hfu, hxLim_eq] using hf_lim
    have hfv_lim : Tendsto f (𝒰.map v) (𝓝 y₀) := by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      simpa [Function.comp_def, hfv] using hz_lim
    obtain ⟨vLim, hvLim_eq, hv_lim⟩ := hf.ultrafilter_le_nhds_of_tendsto hfv_lim
    have hw_lim : Tendsto w 𝒰 (𝓝 vLim) := by
      have hv_tend : Tendsto v 𝒰 (𝓝 vLim) := by
        rw [Tendsto, ← Ultrafilter.coe_map]
        exact hv_lim
      rw [Metric.tendsto_nhds] at hv_tend ⊢
      intro ε hε
      filter_upwards [hv_tend (ε / 2) (half_pos hε),
        h_inv_zero (Iio_mem_nhds (half_pos hε))] with n hvn hn
      have hlt : dist (w n) (v n) < ε / 2 := (hdwv n).trans_lt hn
      have hle : dist (w n) vLim ≤ dist (w n) (v n) + dist (v n) vLim :=
        dist_triangle (w n) (v n) vLim
      linarith
    have hy_lim : Tendsto y 𝒰 (𝓝 y₀) := by
      have hf_lim := (hf.continuous.tendsto vLim).comp hw_lim
      simpa [Function.comp_def, hfw, hvLim_eq] using hf_lim
    have hev : ∀ᶠ n in 𝒰, y n ∈ O := hy_lim (hOo.mem_nhds hy₀O)
    obtain ⟨n, hn⟩ := hev.exists
    exact hyO n hn
  choose γ W hWo hWcov hWlf hWref using fun n : ℕ ↦
    ParacompactSpace.locallyFinite_refinement Y (V n) (hVo n) (hVcov n)
  let B : Set (Set Y) := ⋃ n : ℕ, range (W n)
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U hU
      rcases mem_iUnion.mp hU with ⟨n, b, rfl⟩
      exact hWo n b
    · intro y₀ O hy₀O hOo
      obtain ⟨n, hn⟩ := hkey y₀ O hy₀O hOo
      obtain ⟨b, hy₀W⟩ := iUnion_eq_univ_iff.mp (hWcov n) y₀
      obtain ⟨z, hWz⟩ := hWref n b
      exact ⟨W n b, mem_iUnion.mpr ⟨n, b, rfl⟩, hy₀W, hWz.trans (hn z (hWz hy₀W))⟩
  have hB_slf : TopologicalSpace.IsSigmaLocallyFiniteCollection B :=
    ⟨fun n ↦ range (W n), rfl, fun n ↦ ⟨subset_iUnion (fun k ↦ range (W k)) n,
      (hWlf n).on_range⟩⟩
  exact TopologicalSpace.metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis
    hB_basis hB_slf

/-- **Hanai–Morita–Stone theorem (closed-map form)**: if $f : X \to Y$ is a continuous closed
surjection with compact fibers from a metrizable space $X$ onto $Y$, then $Y$ is metrizable. -/
theorem IsClosedMap.metrizableSpace_of_isCompact_preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace X]
    {f : X → Y} (hcont : Continuous f) (hclosed : IsClosedMap f) (hsurj : Surjective f)
    (hfib : ∀ y : Y, IsCompact (f ⁻¹' {y})) :
    TopologicalSpace.MetrizableSpace Y :=
  (isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hcont, hclosed, hfib⟩)
    |>.metrizableSpace_of_metrizableSpace hsurj

/-- The image of a proper continuous map out of a metrizable space is metrizable. -/
theorem IsProperMap.metrizableSpace_range {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace X]
    {g : X → Z} (hg : IsProperMap g) :
    TopologicalSpace.MetrizableSpace (Set.range g) := by
  let g₀ : X → Set.range g := Set.rangeFactorization g
  have hg₀_cont : Continuous g₀ := hg.continuous.subtype_mk _
  have hg₀_proper : IsProperMap g₀ :=
    isProperMap_of_comp_of_inj hg₀_cont continuous_subtypeVal hg Subtype.val_injective
  exact hg₀_proper.metrizableSpace_of_metrizableSpace Set.rangeFactorization_surjective

end HanaiMoritaStone

/-! ### 2. Closed Adjunction Spaces and Metrizability -/

namespace TopologicalSpace

section SumMetrizable

private theorem metrizableSpace_sum {M₁ : Type v} {M₂ : Type w}
    [TopologicalSpace M₁] [TopologicalSpace M₂] [MetrizableSpace M₁] [MetrizableSpace M₂] :
    MetrizableSpace (M₁ ⊕ M₂) := by
  have : ParacompactSpace M₁ :=
    let : MetricSpace M₁ := metrizableSpaceMetric M₁
    paracompactSpace_of_metricSpace M₁
  have : ParacompactSpace M₂ :=
    let : MetricSpace M₂ := metrizableSpaceMetric M₂
    paracompactSpace_of_metricSpace M₂
  obtain ⟨B₁, hB₁, hB₁slf⟩ := exists_isTopologicalBasis_isSigmaLocallyFiniteCollection M₁
  obtain ⟨B₂, hB₂, hB₂slf⟩ := exists_isTopologicalBasis_isSigmaLocallyFiniteCollection M₂
  rcases hB₁slf with ⟨F₁, hF₁cov, hF₁⟩
  rcases hB₂slf with ⟨F₂, hF₂cov, hF₂⟩
  let G : ℕ → Set (Set (M₁ ⊕ M₂)) := fun n ↦
    (Set.image Sum.inl '' F₁ n) ∪ (Set.image Sum.inr '' F₂ n)
  let B : Set (Set (M₁ ⊕ M₂)) := ⋃ n, G n
  have hB_open : ∀ U ∈ B, IsOpen U := by
    rintro U hU
    rcases mem_iUnion.mp hU with ⟨n, (⟨V, hV, rfl⟩ | ⟨V, hV, rfl⟩)⟩
    · exact isOpenMap_inl _ (hB₁.isOpen ((hF₁ n).1 hV))
    · exact isOpenMap_inr _ (hB₂.isOpen ((hF₂ n).1 hV))
  have hB_basis : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds hB_open fun x O hxO hOo ↦ ?_
    cases x with
    | inl m₁ =>
      obtain ⟨U, hUB, hm₁U, hUO⟩ :=
        hB₁.exists_subset_of_mem_open hxO (hOo.preimage _root_.continuous_inl)
      obtain ⟨n, hnU⟩ := mem_iUnion.mp (hF₁cov.symm ▸ hUB)
      exact ⟨Sum.inl '' U, mem_iUnion.mpr ⟨n, Or.inl ⟨U, hnU, rfl⟩⟩,
        mem_image_of_mem _ hm₁U, image_subset_iff.mpr hUO⟩
    | inr m₂ =>
      obtain ⟨U, hUB, hm₂U, hUO⟩ :=
        hB₂.exists_subset_of_mem_open hxO (hOo.preimage _root_.continuous_inr)
      obtain ⟨n, hnU⟩ := mem_iUnion.mp (hF₂cov.symm ▸ hUB)
      exact ⟨Sum.inr '' U, mem_iUnion.mpr ⟨n, Or.inr ⟨U, hnU, rfl⟩⟩,
        mem_image_of_mem _ hm₂U, image_subset_iff.mpr hUO⟩
  have hB_slf : IsSigmaLocallyFiniteCollection B := by
    refine ⟨G, rfl, fun n ↦ ⟨subset_iUnion G n, fun x ↦ ?_⟩⟩
    cases x with
    | inl m₁ =>
      obtain ⟨N, hNm₁, hNfin⟩ := (hF₁ n).2 m₁
      refine ⟨Sum.inl '' N, isOpenMap_inl.image_mem_nhds hNm₁, ?_⟩
      let φ : (F₁ n) → G n := fun U ↦ ⟨Sum.inl '' U.val, Or.inl ⟨U.val, U.property, rfl⟩⟩
      refine (hNfin.image φ).subset ?_
      rintro ⟨V, (⟨U, hU, rfl⟩ | ⟨U, _, rfl⟩)⟩ ⟨z, ⟨a, haU, hza⟩, ⟨b, hbN, hzb⟩⟩
      · rcases Sum.inl.inj (hza.trans hzb.symm) with rfl
        exact ⟨⟨U, hU⟩, ⟨a, haU, hbN⟩, rfl⟩
      · exact absurd (hzb.trans hza.symm) Sum.inl_ne_inr
    | inr m₂ =>
      obtain ⟨N, hNm₂, hNfin⟩ := (hF₂ n).2 m₂
      refine ⟨Sum.inr '' N, isOpenMap_inr.image_mem_nhds hNm₂, ?_⟩
      let φ : (F₂ n) → G n := fun U ↦ ⟨Sum.inr '' U.val, Or.inr ⟨U.val, U.property, rfl⟩⟩
      refine (hNfin.image φ).subset ?_
      rintro ⟨V, (⟨U, _, rfl⟩ | ⟨U, hU, rfl⟩)⟩ ⟨z, ⟨a, haU, hza⟩, ⟨b, hbN, hzb⟩⟩
      · exact absurd (hzb.trans hza.symm) Sum.inr_ne_inl
      · rcases Sum.inr.inj (hza.trans hzb.symm) with rfl
        exact ⟨⟨U, hU⟩, ⟨a, haU, hbN⟩, rfl⟩
  have : RegularSpace (M₁ ⊕ M₂) :=
    RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ by
      cases x with
      | inl m₁ =>
        obtain ⟨t, htm₁, htc, hts⟩ :=
          exists_mem_nhds_isClosed_subset (_root_.continuous_inl.continuousAt hs)
        refine ⟨Sum.inl '' t, isOpenMap_inl.image_mem_nhds htm₁, isClosedMap_inl _ htc, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact hts ha
      | inr m₂ =>
        obtain ⟨t, htm₂, htc, hts⟩ :=
          exists_mem_nhds_isClosed_subset (_root_.continuous_inr.continuousAt hs)
        refine ⟨Sum.inr '' t, isOpenMap_inr.image_mem_nhds htm₂, isClosedMap_inr _ htc, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact hts ha
  have : T1Space (M₁ ⊕ M₂) := inferInstance
  have : T3Space (M₁ ⊕ M₂) := ⟨⟩
  exact metrizableSpace_of_t3Space_isSigmaLocallyFiniteCollection_basis hB_basis hB_slf

end SumMetrizable

section ClosedGluing

variable {L : Type u} {M₁ : Type v} {M₂ : Type w}

/-- The equivalence relation on $M_1 \sqcup M_2$ generated by identifying
$\mathrm{inl}(i_1(l)) \sim \mathrm{inr}(i_2(l))$ for all $l \in L$. -/
def closedGluingSetoid (i₁ : L → M₁) (i₂ : L → M₂) : Setoid (M₁ ⊕ M₂) :=
  Relation.EqvGen.setoid (fun a b ↦ ∃ l : L, a = Sum.inl (i₁ l) ∧ b = Sum.inr (i₂ l))

/-- The **adjunction space** $M_1 \cup_L M_2$ formed by gluing $M_1$ and $M_2$ along
$i_1 : L \to M_1$ and $i_2 : L \to M_2$, equipped with the quotient topology. -/
def ClosedGluing (i₁ : L → M₁) (i₂ : L → M₂) : Type max v w :=
  Quotient (closedGluingSetoid i₁ i₂)

namespace ClosedGluing

variable {i₁ : L → M₁} {i₂ : L → M₂}

@[no_expose] instance [TopologicalSpace M₁] [TopologicalSpace M₂] :
    TopologicalSpace (ClosedGluing i₁ i₂) :=
  inferInstanceAs (TopologicalSpace (Quotient (closedGluingSetoid i₁ i₂)))

/-- The quotient projection $M_1 \sqcup M_2 \to M_1 \cup_L M_2$. -/
def mk : M₁ ⊕ M₂ → ClosedGluing i₁ i₂ :=
  Quotient.mk (closedGluingSetoid i₁ i₂)

/-- The canonical map $M_1 \to M_1 \cup_L M_2$. -/
def inl (m : M₁) : ClosedGluing i₁ i₂ := mk (Sum.inl m)

/-- The canonical map $M_2 \to M_1 \cup_L M_2$. -/
def inr (m : M₂) : ClosedGluing i₁ i₂ := mk (Sum.inr m)

@[simp] lemma mk_inl (m : M₁) : (mk (Sum.inl m) : ClosedGluing i₁ i₂) = inl m := rfl

@[simp] lemma mk_inr (m : M₂) : (mk (Sum.inr m) : ClosedGluing i₁ i₂) = inr m := rfl

lemma inl_comp_eq_inr_comp : (inl (i₁ := i₁) (i₂ := i₂)) ∘ i₁ = inr ∘ i₂ := by
  ext l
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨l, rfl, rfl⟩)

@[simp] lemma inl_apply_eq_inr_apply (l : L) :
    (inl (i₁ l) : ClosedGluing i₁ i₂) = inr (i₂ l) :=
  congrFun inl_comp_eq_inr_comp l

/-- Induction principle for `ClosedGluing` along `inl` and `inr`. -/
@[elab_as_elim]
lemma ind {P : ClosedGluing i₁ i₂ → Prop} (h₁ : ∀ m : M₁, P (inl m))
    (h₂ : ∀ m : M₂, P (inr m)) (q : ClosedGluing i₁ i₂) : P q := by
  refine Quotient.inductionOn q ?_
  rintro (m | m)
  · exact h₁ m
  · exact h₂ m

section Topology

variable [TopologicalSpace M₁] [TopologicalSpace M₂]

lemma isQuotientMap_mk : Topology.IsQuotientMap (mk (i₁ := i₁) (i₂ := i₂)) :=
  isQuotientMap_quot_mk

@[continuity, fun_prop]
lemma continuous_mk : Continuous (mk (i₁ := i₁) (i₂ := i₂)) :=
  isQuotientMap_mk.continuous

@[continuity, fun_prop]
lemma continuous_inl : Continuous (inl (i₁ := i₁) (i₂ := i₂)) :=
  Continuous.comp continuous_mk _root_.continuous_inl

@[continuity, fun_prop]
lemma continuous_inr : Continuous (inr (i₁ := i₁) (i₂ := i₂)) :=
  Continuous.comp continuous_mk _root_.continuous_inr

/-- Universal property of `ClosedGluing`: continuous maps `f₁ : C(M₁, Z)` and `f₂ : C(M₂, Z)`
agreeing along `i₁` and `i₂` glue uniquely to a continuous map `C(ClosedGluing i₁ i₂, Z)`. -/
def lift {Z : Type*} [TopologicalSpace Z] (f₁ : C(M₁, Z)) (f₂ : C(M₂, Z))
    (h : ∀ l : L, f₁ (i₁ l) = f₂ (i₂ l)) : C(ClosedGluing i₁ i₂, Z) where
  toFun := Quotient.lift (Sum.elim f₁ f₂) fun _ _ hab ↦ by
    induction hab with
    | rel _ _ hxy =>
      rcases hxy with ⟨l, rfl, rfl⟩
      exact h l
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  continuous_toFun :=
    isQuotientMap_mk.continuous_iff.mpr (f₁.continuous.sumElim f₂.continuous)

@[simp] lemma lift_inl {Z : Type*} [TopologicalSpace Z] (f₁ : C(M₁, Z)) (f₂ : C(M₂, Z))
    (h : ∀ l : L, f₁ (i₁ l) = f₂ (i₂ l)) (m : M₁) :
    lift f₁ f₂ h (inl m) = f₁ m :=
  rfl

@[simp] lemma lift_inr {Z : Type*} [TopologicalSpace Z] (f₁ : C(M₁, Z)) (f₂ : C(M₂, Z))
    (h : ∀ l : L, f₁ (i₁ l) = f₂ (i₂ l)) (m : M₂) :
    lift f₁ f₂ h (inr m) = f₂ m :=
  rfl

lemma hom_ext {Z : Type*} [TopologicalSpace Z] {g₁ g₂ : C(ClosedGluing i₁ i₂, Z)}
    (h₁ : ∀ m : M₁, g₁ (inl m) = g₂ (inl m)) (h₂ : ∀ m : M₂, g₁ (inr m) = g₂ (inr m)) :
    g₁ = g₂ :=
  ContinuousMap.ext (ind h₁ h₂)

end Topology

section Injective

private def explicitGluingRel (i₁ : L → M₁) (i₂ : L → M₂) : M₁ ⊕ M₂ → M₁ ⊕ M₂ → Prop
  | Sum.inl m₁, Sum.inl m₁' => m₁ = m₁'
  | Sum.inr m₂, Sum.inr m₂' => m₂ = m₂'
  | Sum.inl m₁, Sum.inr m₂ => ∃ l : L, i₁ l = m₁ ∧ i₂ l = m₂
  | Sum.inr m₂, Sum.inl m₁ => ∃ l : L, i₁ l = m₁ ∧ i₂ l = m₂

private lemma equivalence_explicitGluingRel (hi₁ : Injective i₁) (hi₂ : Injective i₂) :
    Equivalence (explicitGluingRel i₁ i₂) where
  refl x := by cases x <;> rfl
  symm := by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  trans := by
    intro x y z hab hbc
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        cases z with
        | inl c => exact hab.trans hbc
        | inr c => obtain rfl : a = b := hab; exact hbc
      | inr b =>
        cases z with
        | inl c =>
          rcases hab with ⟨l₁, h1, h2⟩
          rcases hbc with ⟨l₂, h3, h4⟩
          obtain rfl : l₁ = l₂ := hi₂ (h2.trans h4.symm)
          exact h1.symm.trans h3
        | inr c => obtain rfl : b = c := hbc; exact hab
    | inr a =>
      cases y with
      | inl b =>
        cases z with
        | inl c => obtain rfl : b = c := hbc; exact hab
        | inr c =>
          rcases hab with ⟨l₁, h1, h2⟩
          rcases hbc with ⟨l₂, h3, h4⟩
          obtain rfl : l₁ = l₂ := hi₁ (h1.trans h3.symm)
          exact h2.symm.trans h4
      | inr b =>
        cases z with
        | inl c => obtain rfl : a = b := hab; exact hbc
        | inr c => exact hab.trans hbc

private lemma closedGluingSetoid_iff (hi₁ : Injective i₁) (hi₂ : Injective i₂)
    {a b : M₁ ⊕ M₂} :
    closedGluingSetoid i₁ i₂ a b ↔ explicitGluingRel i₁ i₂ a b := by
  constructor
  · intro hab
    induction hab with
    | rel x y hxy =>
      rcases hxy with ⟨l, rfl, rfl⟩
      exact ⟨l, rfl, rfl⟩
    | refl x => exact (equivalence_explicitGluingRel hi₁ hi₂).refl x
    | symm _ _ _ ih => exact (equivalence_explicitGluingRel hi₁ hi₂).symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (equivalence_explicitGluingRel hi₁ hi₂).trans ih₁ ih₂
  · rcases a with m₁ | m₂ <;> rcases b with m₁' | m₂'
    · rintro rfl; exact Relation.EqvGen.refl _
    · rintro ⟨l, rfl, rfl⟩; exact Relation.EqvGen.rel _ _ ⟨l, rfl, rfl⟩
    · rintro ⟨l, rfl, rfl⟩; exact (Relation.EqvGen.rel _ _ ⟨l, rfl, rfl⟩).symm
    · rintro rfl; exact Relation.EqvGen.refl _

lemma inl_eq_inl_iff (hi₁ : Injective i₁) (hi₂ : Injective i₂) {m₁ m₁' : M₁} :
    (inl m₁ : ClosedGluing i₁ i₂) = inl m₁' ↔ m₁ = m₁' := by
  change Quotient.mk (closedGluingSetoid i₁ i₂) (Sum.inl m₁) =
    Quotient.mk (closedGluingSetoid i₁ i₂) (Sum.inl m₁') ↔ m₁ = m₁'
  rw [Quotient.eq]
  exact closedGluingSetoid_iff hi₁ hi₂

lemma inr_eq_inr_iff (hi₁ : Injective i₁) (hi₂ : Injective i₂) {m₂ m₂' : M₂} :
    (inr m₂ : ClosedGluing i₁ i₂) = inr m₂' ↔ m₂ = m₂' := by
  change Quotient.mk (closedGluingSetoid i₁ i₂) (Sum.inr m₂) =
    Quotient.mk (closedGluingSetoid i₁ i₂) (Sum.inr m₂') ↔ m₂ = m₂'
  rw [Quotient.eq]
  exact closedGluingSetoid_iff hi₁ hi₂

lemma inl_eq_inr_iff (hi₁ : Injective i₁) (hi₂ : Injective i₂) {m₁ : M₁} {m₂ : M₂} :
    (inl m₁ : ClosedGluing i₁ i₂) = inr m₂ ↔ ∃ l : L, i₁ l = m₁ ∧ i₂ l = m₂ := by
  change Quotient.mk (closedGluingSetoid i₁ i₂) (Sum.inl m₁) =
    Quotient.mk (closedGluingSetoid i₁ i₂) (Sum.inr m₂) ↔ ∃ l : L, i₁ l = m₁ ∧ i₂ l = m₂
  rw [Quotient.eq]
  exact closedGluingSetoid_iff hi₁ hi₂

lemma inl_injective (hi₁ : Injective i₁) (hi₂ : Injective i₂) :
    Injective (inl (i₁ := i₁) (i₂ := i₂)) := fun _ _ h ↦
  (inl_eq_inl_iff hi₁ hi₂).mp h

lemma inr_injective (hi₁ : Injective i₁) (hi₂ : Injective i₂) :
    Injective (inr (i₁ := i₁) (i₂ := i₂)) := fun _ _ h ↦
  (inr_eq_inr_iff hi₁ hi₂).mp h

lemma range_inl_inter_range_inr (hi₁ : Injective i₁) (hi₂ : Injective i₂) :
    Set.range (inl (i₁ := i₁) (i₂ := i₂)) ∩ Set.range (inr (i₁ := i₁) (i₂ := i₂)) =
      Set.range (inl ∘ i₁) := by
  ext q
  constructor
  · rintro ⟨⟨m₁, rfl⟩, ⟨m₂, hm₂⟩⟩
    obtain ⟨l, rfl, _⟩ := (inl_eq_inr_iff hi₁ hi₂).mp hm₂.symm
    exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨⟨i₁ l, rfl⟩, ⟨i₂ l, (inl_apply_eq_inr_apply l).symm⟩⟩

lemma range_inl_union_range_inr :
    Set.range (inl (i₁ := i₁) (i₂ := i₂)) ∪ Set.range (inr (i₁ := i₁) (i₂ := i₂)) = univ := by
  refine eq_univ_iff_forall.mpr fun q ↦ ?_
  induction q using ind with
  | h₁ m => exact Or.inl ⟨m, rfl⟩
  | h₂ m => exact Or.inr ⟨m, rfl⟩

end Injective

section ClosedEmbeddings

variable [TopologicalSpace L] [TopologicalSpace M₁] [TopologicalSpace M₂]

lemma isClosedMap_mk (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) :
    IsClosedMap (mk (i₁ := i₁) (i₂ := i₂)) := by
  intro A hA
  rw [← isQuotientMap_mk.isClosed_preimage, isClosed_sum_iff]
  have hA₁ : IsClosed (Sum.inl ⁻¹' A) := hA.preimage _root_.continuous_inl
  have hA₂ : IsClosed (Sum.inr ⁻¹' A) := hA.preimage _root_.continuous_inr
  let fmk := mk (i₁ := i₁) (i₂ := i₂)
  have hpre₁ : Sum.inl ⁻¹' (fmk ⁻¹' (fmk '' A)) =
      (Sum.inl ⁻¹' A) ∪ i₁ '' (i₂ ⁻¹' (Sum.inr ⁻¹' A)) := by
    ext m₁
    simp only [mem_preimage, mem_image, mem_union]
    constructor
    · rintro ⟨(a | a), haA, haeq⟩
      · obtain rfl : a = m₁ := (inl_eq_inl_iff hi₁.injective hi₂.injective).mp haeq
        exact Or.inl haA
      · obtain ⟨l, rfl, rfl⟩ := (inl_eq_inr_iff hi₁.injective hi₂.injective).mp haeq.symm
        exact Or.inr ⟨l, haA, rfl⟩
    · rintro (hm₁ | ⟨l, hl, rfl⟩)
      · exact ⟨Sum.inl m₁, hm₁, rfl⟩
      · exact ⟨Sum.inr (i₂ l), hl, (inl_apply_eq_inr_apply l).symm⟩
  have hpre₂ : Sum.inr ⁻¹' (fmk ⁻¹' (fmk '' A)) =
      (Sum.inr ⁻¹' A) ∪ i₂ '' (i₁ ⁻¹' (Sum.inl ⁻¹' A)) := by
    ext m₂
    simp only [mem_preimage, mem_image, mem_union]
    constructor
    · rintro ⟨(a | a), haA, haeq⟩
      · obtain ⟨l, rfl, rfl⟩ := (inl_eq_inr_iff hi₁.injective hi₂.injective).mp haeq
        exact Or.inr ⟨l, haA, rfl⟩
      · obtain rfl : a = m₂ := (inr_eq_inr_iff hi₁.injective hi₂.injective).mp haeq
        exact Or.inl haA
    · rintro (hm₂ | ⟨l, hl, rfl⟩)
      · exact ⟨Sum.inr m₂, hm₂, rfl⟩
      · exact ⟨Sum.inl (i₁ l), hl, inl_apply_eq_inr_apply l⟩
  refine ⟨?_, ?_⟩
  · change IsClosed (Sum.inl ⁻¹' (fmk ⁻¹' (fmk '' A)))
    rw [hpre₁]
    exact hA₁.union (hi₁.isClosedMap _ (hA₂.preimage hi₂.continuous))
  · change IsClosed (Sum.inr ⁻¹' (fmk ⁻¹' (fmk '' A)))
    rw [hpre₂]
    exact hA₂.union (hi₂.isClosedMap _ (hA₁.preimage hi₁.continuous))

omit [TopologicalSpace L] in
lemma isCompact_preimage_singleton_mk (hi₁ : Injective i₁) (hi₂ : Injective i₂)
    (q : ClosedGluing i₁ i₂) : IsCompact ((mk (i₁ := i₁) (i₂ := i₂)) ⁻¹' {q}) := by
  have hsub : (mk (i₁ := i₁) (i₂ := i₂) ⁻¹' {q}).Subsingleton ∨
      ∃ a b, mk (i₁ := i₁) (i₂ := i₂) ⁻¹' {q} ⊆ {a, b} := by
    induction q using ind with
    | h₁ m₁ =>
      by_cases h : ∃ m₂, (inl m₁ : ClosedGluing i₁ i₂) = inr m₂
      · obtain ⟨m₂, hm₂⟩ := h
        refine Or.inr ⟨Sum.inl m₁, Sum.inr m₂, ?_⟩
        rintro (x | x) hx
        · left; exact congrArg Sum.inl ((inl_eq_inl_iff hi₁ hi₂).mp hx)
        · right; exact congrArg Sum.inr ((inr_eq_inr_iff hi₁ hi₂).mp (hx.trans hm₂))
      · refine Or.inl ?_
        rintro (x | x) hx (y | y) hy
        · exact congrArg Sum.inl (((inl_eq_inl_iff hi₁ hi₂).mp hx).trans
            ((inl_eq_inl_iff hi₁ hi₂).mp hy).symm)
        · exact False.elim (h ⟨y, hy.symm⟩)
        · exact False.elim (h ⟨x, hx.symm⟩)
        · exact False.elim (h ⟨x, hx.symm⟩)
    | h₂ m₂ =>
      by_cases h : ∃ m₁, (inl m₁ : ClosedGluing i₁ i₂) = inr m₂
      · obtain ⟨m₁, hm₁⟩ := h
        refine Or.inr ⟨Sum.inl m₁, Sum.inr m₂, ?_⟩
        rintro (x | x) hx
        · left; exact congrArg Sum.inl ((inl_eq_inl_iff hi₁ hi₂).mp (hx.trans hm₁.symm))
        · right; exact congrArg Sum.inr ((inr_eq_inr_iff hi₁ hi₂).mp hx)
      · refine Or.inl ?_
        rintro (x | x) hx (y | y) hy
        · exact False.elim (h ⟨x, hx⟩)
        · exact False.elim (h ⟨x, hx⟩)
        · exact False.elim (h ⟨y, hy⟩)
        · exact congrArg Sum.inr (((inr_eq_inr_iff hi₁ hi₂).mp hx).trans
            ((inr_eq_inr_iff hi₁ hi₂).mp hy).symm)
  rcases hsub with hs | ⟨a, b, hab⟩
  · exact hs.finite.isCompact
  · exact (({a, b} : Set (M₁ ⊕ M₂)).toFinite.subset hab).isCompact

lemma isProperMap_mk (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) :
    IsProperMap (mk (i₁ := i₁) (i₂ := i₂)) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_mk, isClosedMap_mk hi₁ hi₂,
      isCompact_preimage_singleton_mk hi₁.injective hi₂.injective⟩

/-- Metrizability of a closed adjunction space: if $M_1$ and $M_2$ are metrizable spaces and
$i_1 : L \to M_1$, $i_2 : L \to M_2$ are closed embeddings, then $M_1 \cup_L M_2$ is metrizable. -/
theorem metrizableSpace [MetrizableSpace M₁] [MetrizableSpace M₂]
    (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) :
    MetrizableSpace (ClosedGluing i₁ i₂) :=
  have : MetrizableSpace (M₁ ⊕ M₂) := metrizableSpace_sum
  (isProperMap_mk hi₁ hi₂).metrizableSpace_of_metrizableSpace Quotient.mk_surjective

lemma isClosedEmbedding_inl (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) :
    IsClosedEmbedding (inl (i₁ := i₁) (i₂ := i₂)) :=
  .of_continuous_injective_isClosedMap continuous_inl (inl_injective hi₁.injective hi₂.injective)
    ((isClosedMap_mk hi₁ hi₂).comp isClosedMap_inl)

lemma isClosedEmbedding_inr (hi₁ : IsClosedEmbedding i₁) (hi₂ : IsClosedEmbedding i₂) :
    IsClosedEmbedding (inr (i₁ := i₁) (i₂ := i₂)) :=
  .of_continuous_injective_isClosedMap continuous_inr (inr_injective hi₁.injective hi₂.injective)
    ((isClosedMap_mk hi₁ hi₂).comp isClosedMap_inr)

end ClosedEmbeddings

end ClosedGluing

end ClosedGluing

/-! ### 3. Positive Witnesses -/

section Witnesses

/-- Positive witness for closed gluing: gluing $\mathbb{R}$ and $[0, 1]$ at $0$ produces a
metrizable space. -/
theorem metrizableSpace_closedGluing_real_unitInterval :
    MetrizableSpace
      (ClosedGluing (fun _ : Unit ↦ (0 : ℝ)) (fun _ : Unit ↦ (0 : Set.Icc (0 : ℝ) 1))) :=
  ClosedGluing.metrizableSpace
    ⟨IsEmbedding.of_subsingleton _, by
      rw [range_const]
      exact isClosed_singleton⟩
    ⟨IsEmbedding.of_subsingleton _, by
      rw [range_const]
      exact isClosed_singleton⟩

/-- The canonical inclusion $\mathbb{R} \to \mathbb{R} \cup_{\{0\}} [0, 1]$ is a closed
topological embedding. -/
theorem isClosedEmbedding_inl_closedGluing_real_unitInterval :
    Topology.IsClosedEmbedding
      (ClosedGluing.inl (i₁ := fun _ : Unit ↦ (0 : ℝ))
        (i₂ := fun _ : Unit ↦ (0 : Set.Icc (0 : ℝ) 1))) :=
  ClosedGluing.isClosedEmbedding_inl
    ⟨IsEmbedding.of_subsingleton _, by
      rw [range_const]
      exact isClosed_singleton⟩
    ⟨IsEmbedding.of_subsingleton _, by
      rw [range_const]
      exact isClosed_singleton⟩

end Witnesses

end TopologicalSpace
