module

public import PaperLib.MeasureTheory.Group.CompactConvolution.Convolution

/-!
# Wendel's Support and Unit Theorems and the Kawada–Ito Idempotent Theorem

This submodule establishes Wendel's support multiplication law and unit characterization for
`MeasureTheory.RegularProbabilityMeasure G`, proves that nonempty compact subsemigroups of
Hausdorff topological groups are closed under inversion and contain `1`, and proves the
Kawada–Ito characterization of idempotent regular probability measures on compact Hausdorff
topological groups as normalized Haar probability measures pushed forward from their compact
support subgroups.

## Main declarations

* `MeasureTheory.RegularProbabilityMeasure.support_mul`: Wendel's support theorem
  `(μ * ν).support = μ.support * ν.support`.
* `MeasureTheory.RegularProbabilityMeasure.isUnit_iff_exists_eq_dirac`: Wendel's theorem that units
  of `RegularProbabilityMeasure G` are precisely the Dirac point masses.
* `MeasureTheory.isSubgroup_of_isCompact_mul_self`: nonempty compact subsemigroups of Hausdorff
  topological groups contain `1` and are closed under inversion.
* `MeasureTheory.RegularProbabilityMeasure.supportSubgroup`,
  `MeasureTheory.RegularProbabilityMeasure.coe_supportSubgroup`: the compact support subgroup of an
  idempotent regular probability measure.
* `MeasureTheory.RegularProbabilityMeasure.eq_map_haarProbMeasure_of_isIdempotentElem`: the
  Kawada–Ito theorem characterizing idempotent regular probability measures as pushed-forward Haar
  measures on their support subgroups.
* `MeasureTheory.RegularProbabilityMeasure.eq_haarProb_of_isIdempotentElem_of_support_eq_univ`
  and `eq_dirac_one_of_isIdempotentElem_of_support_subset_singleton`: full-support and
  singleton-support specializations.

## References

* M. N. N. Namboodiri, *Regularity Of The Semi-group Of Regular Probability Measures On Compact
  Hausdorff Topological Groups*, arXiv:2204.09478 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

namespace RegularProbabilityMeasure

section Wendel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Wendel's support theorem**: for regular probability measures `μ` and `ν` on a compact
Hausdorff group `G`, `(μ * ν).support = μ.support * ν.support`. -/
theorem support_mul (μ ν : RegularProbabilityMeasure G) :
    (μ * ν).support = μ.support * ν.support := by
  have h_closed : IsClosed (μ.support * ν.support) :=
    (μ.isCompact_support.mul ν.isCompact_support).isClosed
  refine Subset.antisymm ?_ ?_
  · refine support_subset_of_isClosed h_closed ?_
    rw [mul_apply μ ν h_closed.measurableSet]
    have h_ae : ∀ᵐ y ∂ν.toMeasure, μ.toMeasure ((μ.support * ν.support) * {y⁻¹}) = 1 := by
      filter_upwards [mem_ae_iff.mpr ν.measure_compl_support] with y hy_supp
      refine le_antisymm prob_le_one ?_
      rw [← μ.measure_support]
      exact measure_mono fun x hx ↦
        ⟨x * y, Set.mul_mem_mul hx hy_supp, y⁻¹, Set.mem_singleton y⁻¹, by group⟩
    rw [lintegral_congr_ae h_ae, lintegral_one, ν.measure_univ]
  · rintro z ⟨x, hx, y, hy, rfl⟩
    rw [mem_support_iff]
    intro U hxyU hUo
    obtain ⟨Vx, Vy, hVxo, hVyo, hxVx, hyVy, hVsub⟩ :=
      isOpen_prod_iff.mp (hUo.preimage (continuous_fst.mul continuous_snd)) x y hxyU
    have h_le : ∀ b ∈ Vy, μ.toMeasure Vx ≤ μ.toMeasure (U * {b⁻¹}) := fun b hb ↦
      measure_mono fun a ha ↦ ⟨a * b, hVsub (Set.mk_mem_prod ha hb), b⁻¹,
        Set.mem_singleton b⁻¹, by group⟩
    have h_pos_x : 0 < μ.toMeasure Vx := (mem_support_iff μ).mp hx Vx hxVx hVxo
    have h_pos_y : 0 < ν.toMeasure Vy := (mem_support_iff ν).mp hy Vy hyVy hVyo
    rw [mul_apply μ ν hUo.measurableSet]
    have h_ind_le : ∀ b : G,
        Vy.indicator (fun _ ↦ μ.toMeasure Vx) b ≤ μ.toMeasure (U * {b⁻¹}) := fun b ↦ by
      by_cases hb : b ∈ Vy
      · exact (Set.indicator_of_mem hb _).trans_le (h_le b hb)
      · simp [hb]
    calc 0 < μ.toMeasure Vx * ν.toMeasure Vy := ENNReal.mul_pos h_pos_x.ne' h_pos_y.ne'
      _ = ∫⁻ b, Vy.indicator (fun _ ↦ μ.toMeasure Vx) b ∂ν.toMeasure := by
          rw [lintegral_indicator hVyo.measurableSet, lintegral_const,
            Measure.restrict_apply_univ]
      _ ≤ ∫⁻ b, μ.toMeasure (U * {b⁻¹}) ∂ν.toMeasure := lintegral_mono h_ind_le

/-- **Wendel's invertible-element theorem**: a regular probability measure on a compact Hausdorff
group `G` is a unit in the convolution monoid iff it is a Dirac point mass. -/
theorem isUnit_iff_exists_eq_dirac (μ : RegularProbabilityMeasure G) :
    IsUnit μ ↔ ∃ x : G, μ = dirac x := by
  constructor
  · rintro ⟨u, rfl⟩
    let ν : RegularProbabilityMeasure G := ↑u⁻¹
    have h_supp : (u : RegularProbabilityMeasure G).support * ν.support = {1} := by
      rw [← support_mul, u.mul_inv, support_one]
    obtain ⟨y, hy⟩ := ν.support_nonempty
    refine ⟨y⁻¹, eq_dirac_of_support_subset_singleton fun x hx ↦ ?_⟩
    have hxy : x * y ∈ ({1} : Set G) := h_supp ▸ Set.mul_mem_mul hx hy
    rw [Set.mem_singleton_iff] at hxy ⊢
    exact eq_inv_of_mul_eq_one_left hxy
  · rintro ⟨x, rfl⟩
    exact ⟨⟨dirac x, dirac x⁻¹, by simp [← one_def], by simp [← one_def]⟩, rfl⟩

end Wendel

end RegularProbabilityMeasure

section CompactSubsemigroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- Any nonempty compact subsemigroup of a Hausdorff topological group contains `1` and is closed
under inversion (hence is a subgroup). -/
theorem isSubgroup_of_isCompact_mul_self {H : Set G} (hne : H.Nonempty) (hc : IsCompact H)
    (hmul : H * H ⊆ H) : 1 ∈ H ∧ ∀ x ∈ H, x⁻¹ ∈ H := by
  have hclosed : IsClosed H := hc.isClosed
  have hpow : ∀ x ∈ H, ∀ n : ℕ, x ^ (n + 1) ∈ H := fun x hx n ↦ by
    induction n with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ']; exact hmul (Set.mul_mem_mul hx ih)
  have hinv : ∀ x ∈ H, x⁻¹ ∈ H := by
    intro x hx
    obtain ⟨z, _, hz⟩ := hc.exists_clusterPt (f := Filter.map (fun n : ℕ ↦ x ^ (n + 1)) atTop)
      (Filter.le_principal_iff.mpr (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ hpow x hx n⟩))
    rw [← hclosed.closure_eq]
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    have h_cont : ContinuousAt (fun p : G × G ↦ (p.1⁻¹ * p.2) * x⁻¹) (z, z) :=
      ((continuous_fst.inv.mul continuous_snd).mul continuous_const).continuousAt
    have h_ev : (z⁻¹ * z) * x⁻¹ = x⁻¹ := by group
    have h_mem := h_cont (by simpa [h_ev] using hU)
    rw [nhds_prod_eq] at h_mem
    obtain ⟨V₁, hV₁, V₂, hV₂, hVsub⟩ := Filter.mem_prod_iff.mp h_mem
    have h_freq : ∃ᶠ n in atTop, x ^ (n + 1) ∈ V₁ ∩ V₂ :=
      mapClusterPt_iff_frequently.mp hz (V₁ ∩ V₂) (Filter.inter_mem hV₁ hV₂)
    obtain ⟨n₁, hn₁⟩ := h_freq.exists
    obtain ⟨n₂, hn₂, hn_ge⟩ := (h_freq.and_eventually (Filter.eventually_ge_atTop (n₁ + 2))).exists
    let m := n₂ - n₁ - 2
    have h_exp : n₂ + 1 = (n₁ + 1) + (m + 1) + 1 := by omega
    have h_eq : (x ^ (n₁ + 1))⁻¹ * x ^ (n₂ + 1) * x⁻¹ = x ^ (m + 1) := by
      rw [h_exp, pow_succ, pow_add]; group
    have h_in_U : x ^ (m + 1) ∈ U := h_eq ▸ hVsub (Set.mk_mem_prod hn₁.1 hn₂.2)
    exact ⟨x ^ (m + 1), h_in_U, hpow x hx m⟩
  refine ⟨?_, hinv⟩
  obtain ⟨x, hx⟩ := hne
  simpa using hmul (Set.mul_mem_mul hx (hinv x hx))

end CompactSubsemigroup

namespace RegularProbabilityMeasure

section KawadaIto

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The closed (hence compact) subgroup `μ.support` of `G` when `μ` is an idempotent regular
probability measure (`μ * μ = μ`). -/
def supportSubgroup {μ : RegularProbabilityMeasure G} (hμ : IsIdempotentElem μ) :
    Subgroup G where
  carrier := μ.support
  mul_mem' {a b} ha hb := by
    have h_eq : μ.support * μ.support = μ.support := by rw [← support_mul, hμ.eq]
    rw [← h_eq]
    exact Set.mul_mem_mul ha hb
  one_mem' := (isSubgroup_of_isCompact_mul_self μ.support_nonempty μ.isCompact_support
    (by rw [← support_mul, hμ.eq])).1
  inv_mem' {a} ha := (isSubgroup_of_isCompact_mul_self μ.support_nonempty μ.isCompact_support
    (by rw [← support_mul, hμ.eq])).2 a ha

/-- Underlying set of `supportSubgroup` is `μ.support`. -/
@[simp]
theorem coe_supportSubgroup {μ : RegularProbabilityMeasure G} (hμ : IsIdempotentElem μ) :
    (supportSubgroup hμ : Set G) = μ.support := rfl

private theorem integral_left_mul_eq_self_of_isIdempotentElem {μ : RegularProbabilityMeasure G}
    (hμ : IsIdempotentElem μ) {h : G} (hh : h ∈ μ.support) (f : C(G, ℝ)) :
    ∫ x, f (h * x) ∂μ.toMeasure = ∫ x, f x ∂μ.toMeasure := by
  let H := supportSubgroup hμ
  let F : C(G, ℝ) := convSectionRight μ f
  obtain ⟨y₀, hy₀H, hy₀_max⟩ := μ.isCompact_support.exists_isMaxOn μ.support_nonempty
    F.continuous.continuousOn
  have hF_eq : ∀ y : G, F y = ∫ z, F (y * z) ∂μ.toMeasure := fun y ↦ by
    let fy : C(G, ℝ) := ⟨fun x ↦ f (y * x), by fun_prop⟩
    calc F y = ∫ x, fy x ∂μ.toMeasure := rfl
      _ = ∫ x, fy x ∂(μ * μ).toMeasure := by rw [hμ.eq]
      _ = ∫ z, ∫ x, fy (z * x) ∂μ.toMeasure ∂μ.toMeasure := integral_mul μ μ fy
      _ = ∫ z, F (y * z) ∂μ.toMeasure := integral_congr_ae (Eventually.of_forall fun z ↦ by
          simp only [fy, F, convSectionRight_apply, ContinuousMap.coe_mk, mul_assoc])
  let g : C(G, ℝ) := ⟨fun z ↦ F y₀ - F (y₀ * z), by fun_prop⟩
  have hg_nn : ∀ z ∈ μ.support, 0 ≤ g z := fun z hz ↦
    sub_nonneg.mpr (hy₀_max (H.mul_mem hy₀H hz))
  have hg_int : ∫ z, g z ∂μ.toMeasure = 0 := by
    have h_Fz : Integrable (fun z : G ↦ F (y₀ * z)) μ.toMeasure :=
      (F.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ z, (F y₀ - F (y₀ * z)) ∂μ.toMeasure = 0
    rw [integral_sub (integrable_const _) h_Fz, integral_const, smul_eq_mul, measureReal_univ,
      one_mul, ← hF_eq y₀, sub_self]
  have hg_zero : ∀ z ∈ μ.support, g z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < g z := lt_of_le_of_ne (hg_nn z hz) (Ne.symm hne)
    let U : Set G := {w : G | g z / 2 < g w}
    have hUo : IsOpen U := isOpen_lt continuous_const g.continuous
    have hμU : 0 < μ.toMeasure U := (mem_support_iff μ).mp hz U (half_lt_self hpos) hUo
    have h_ae_nn : ∀ᵐ w ∂μ.toMeasure, 0 ≤ g w := by
      filter_upwards [mem_ae_iff.mpr μ.measure_compl_support] with w hw
      exact hg_nn w hw
    have h_int_ge : (g z / 2) * μ.toMeasure.real U ≤ ∫ w, g w ∂μ.toMeasure := by
      have h_ind_le : ∀ᵐ w ∂μ.toMeasure, U.indicator (fun _ ↦ g z / 2) w ≤ g w := by
        filter_upwards [h_ae_nn] with w hw
        by_cases hwU : w ∈ U
        · simp [hwU, (show g z / 2 < g w from hwU).le]
        · simp [hwU, hw]
      calc (g z / 2) * μ.toMeasure.real U
          = ∫ w, U.indicator (fun _ ↦ g z / 2) w ∂μ.toMeasure := by
            rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_comm]
        _ ≤ ∫ w, g w ∂μ.toMeasure :=
            integral_mono_ae
              (IntegrableOn.integrable_indicator integrableOn_const hUo.measurableSet)
              (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              h_ind_le
    rw [hg_int] at h_int_ge
    have hμU_real : 0 < μ.toMeasure.real U :=
      ENNReal.toReal_pos_iff.mpr ⟨hμU, measure_lt_top _ _⟩
    linarith [mul_pos (half_pos hpos) hμU_real]
  have hF_const : ∀ u ∈ (H : Set G), F u = F y₀ := fun u hu ↦ by
    have hz0 := hg_zero (y₀⁻¹ * u) (H.mul_mem (H.inv_mem hy₀H) hu)
    change F y₀ - F (y₀ * (y₀⁻¹ * u)) = 0 at hz0
    rw [mul_inv_cancel_left] at hz0
    linarith
  have h_eq : F h = F 1 := (hF_const h hh).trans (hF_const 1 H.one_mem).symm
  simpa [F, convSectionRight_apply] using h_eq

/-- **Kawada–Ito theorem**: an idempotent regular probability measure `μ` on a compact Hausdorff
group `G` is the pushforward along subtype inclusion of the normalized Haar probability measure on
its compact support subgroup `supportSubgroup hμ`. -/
theorem eq_map_haarProbMeasure_of_isIdempotentElem {μ : RegularProbabilityMeasure G}
    (hμ : IsIdempotentElem μ) :
    let H := supportSubgroup hμ
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp μ.isCompact_support
    μ.toMeasure = (Measure.haarProbMeasure H).map Subtype.val := by
  intro H _
  let μH : Measure H := μ.toMeasure.comap Subtype.val
  have hH_meas : MeasurableSet (H : Set G) := μ.isClosed_support.measurableSet
  have h_emb : MeasurableEmbedding (Subtype.val : H → G) :=
    MeasurableEmbedding.subtypeVal hH_meas
  have h_map_μH : μH.map Subtype.val = μ.toMeasure := by
    rw [show μH = μ.toMeasure.comap Subtype.val from rfl, h_emb.map_comap, Subtype.range_coe]
    ext s hs
    rw [Measure.restrict_apply hs]
    have h0 : μ.toMeasure (s \ (H : Set G)) = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) μ.measure_compl_support
    have h_add := measure_sdiff_add_inter s hH_meas (μ := μ.toMeasure)
    rw [h0, zero_add] at h_add
    exact h_add
  have h_prob : IsProbabilityMeasure μH := by
    refine ⟨?_⟩
    have : μH Set.univ = (μH.map Subtype.val) (H : Set G) := by
      rw [h_emb.map_apply]; congr 1; ext x; simp
    rw [this, h_map_μH]
    exact μ.measure_support
  have h_left_inv : μH.IsMulLeftInvariant := by
    refine ⟨fun h ↦ ?_⟩
    have h_G_inv : μ.toMeasure.map ((h : G) * ·) = μ.toMeasure := by
      refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
      change ∫ x, f.toContinuousMap x ∂(μ.toMeasure.map ((h : G) * ·)) =
        ∫ x, f.toContinuousMap x ∂μ.toMeasure
      rw [integral_map (continuous_const_mul (h : G)).aemeasurable
        f.continuous.aestronglyMeasurable]
      exact integral_left_mul_eq_self_of_isIdempotentElem hμ h.property f.toContinuousMap
    ext B hB
    rw [Measure.map_apply (continuous_const_mul h).measurable hB]
    have h_eq1 : μH ((h * ·) ⁻¹' B) = μ.toMeasure (Subtype.val '' ((h * ·) ⁻¹' B)) := by
      rw [← h_map_μH, h_emb.map_apply, Set.preimage_image_eq _ Subtype.val_injective]
    have h_eq2 : μH B = μ.toMeasure (Subtype.val '' B) := by
      rw [← h_map_μH, h_emb.map_apply, Set.preimage_image_eq _ Subtype.val_injective]
    have h_set : Subtype.val '' ((h * ·) ⁻¹' B) = ((h : G) * ·) ⁻¹' (Subtype.val '' B) := by
      ext x
      refine ⟨fun ⟨a, ha, hax⟩ ↦ ⟨h * a, ha, by simpa using hax⟩, fun ⟨b, hb, hbx⟩ ↦ ?_⟩
      have hxH : x ∈ H :=
          (eq_inv_mul_of_mul_eq hbx.symm) ▸ H.mul_mem (H.inv_mem h.property) b.property
      have hx_eq : h * ⟨x, hxH⟩ = b := Subtype.ext hbx.symm
      exact ⟨⟨x, hxH⟩, by simpa [Set.mem_preimage, hx_eq] using hb, rfl⟩
    rw [h_eq1, h_set, ← Measure.map_apply (continuous_const_mul (h : G)).measurable
      (h_emb.measurableSet_image.mpr hB), h_G_inv, ← h_eq2]
  have h_haar : μH = Measure.haarProbMeasure H :=
    Measure.eq_haarProbMeasure_of_isMulLeftInvariant μH
  rw [← h_haar, h_map_μH]

/-- An idempotent regular probability measure supported on all of `G` is `haarProb G`. -/
theorem eq_haarProb_of_isIdempotentElem_of_support_eq_univ {μ : RegularProbabilityMeasure G}
    (hμ : IsIdempotentElem μ) (hsupp : μ.support = Set.univ) :
    μ = haarProb G := by
  have h_left_inv : μ.toMeasure.IsMulLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    change ∫ x, f.toContinuousMap x ∂(μ.toMeasure.map (g * ·)) =
      ∫ x, f.toContinuousMap x ∂μ.toMeasure
    rw [integral_map (continuous_const_mul g).aemeasurable f.continuous.aestronglyMeasurable]
    exact integral_left_mul_eq_self_of_isIdempotentElem hμ (hsupp ▸ Set.mem_univ g)
      f.toContinuousMap
  exact RegularProbabilityMeasure.ext (Measure.eq_haarProbMeasure_of_isMulLeftInvariant μ.toMeasure)

/-- An idempotent regular probability measure whose support is contained in a singleton equals
`dirac 1` (`1`). -/
theorem eq_dirac_one_of_isIdempotentElem_of_support_subset_singleton
    {μ : RegularProbabilityMeasure G} (hμ : IsIdempotentElem μ) {x : G}
    (hx : μ.support ⊆ {x}) : μ = 1 := by
  have h1 : (1 : G) ∈ μ.support := (supportSubgroup hμ).one_mem
  have hx1 : (1 : G) = x := Set.mem_singleton_iff.mp (hx h1)
  exact eq_dirac_of_support_subset_singleton (hx1 ▸ hx)

end KawadaIto

end RegularProbabilityMeasure

end MeasureTheory
