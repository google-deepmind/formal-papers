module

public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable
public import PaperLib.SetTheory.Ordinal.Compactification
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Dieudonné's Cocountable Measure and Continuous Functions on $[0, \omega_1]$

This module formalizes Dieudonné's diffuse $\{0, 1\}$-valued cocountable probability measure on an
uncountable type equipped with `MeasurableSpace.countableCocountable`, together with its
specialization to the compact Hausdorff ordinal interval $[0, \omega_1] = \mathrm{Iic}\,(\omega_1)$
up to the first uncountable ordinal $\omega_1$:
- On any uncountable type $\alpha$, `MeasureTheory.cocountableMeasure` is a $\{0, 1\}$-valued
  singleton-null probability measure (`IsProbabilityMeasure`, `IsZeroOneMeasure`,
  `NullSingletonClass`, distinct from every `Measure.dirac x`) whose almost-everywhere filter
  consists precisely of cocountable subsets.
- Building on `Cardinal.countable_Iio_of_lt_omega_one` and
  `PaperLib.SetTheory.Ordinal.Compactification`, proper closed initial segments below $\omega_1$
  are countable, countable families strictly below $\omega_1$ admit the explicit strict upper bound
  `Ordinal.seqStrictUpperBound`, and continuous maps $f : [0, \omega_1] \to \mathbb{k}$ stabilize at
  $f(\omega_1)$ above `Ordinal.eventualConstIndex` and agree with $f(\omega_1)$ almost everywhere.
- Continuous clopen tail indicators `Ordinal.omegaOneTailIndicator` ($X_\alpha$) of norm $1$ and
  discrete $\ell^1([0, \omega_1])$ dual functionals `Ordinal.omegaOneL1Dual` ($\Lambda_\xi$) on
  $C([0, \omega_1], \mathbb{R})$.

## Main declarations

- `MeasureTheory.cocountableMeasure`, `MeasureTheory.cocountableMeasure_def`,
  `MeasureTheory.ae_cocountableMeasure_iff`, `MeasureTheory.cocountableMeasure_ne_dirac`:
  Dieudonné's cocountable probability measure, outer-measure formula, almost-everywhere
  characterization, and non-Dirac separation.
- `Ordinal.countable_Iic_of_lt_omega_one`, `Ordinal.countable_Iic_of_lt_top`,
  `Ordinal.seqStrictUpperBound`, `Ordinal.exists_lt_top_forall_gt`, `Ordinal.eventualConstIndex`:
  countability of proper closed initial segments, explicit strict upper bounds below $\omega_1$,
  and eventual-constancy thresholds on $[0, \omega_1]$.
- `Ordinal.omegaOneTailIndicator`, `Ordinal.omegaOneL1Dual`,
  `Ordinal.ae_cocountableMeasure_eq_top_of_continuousMap`: continuous tail indicators, discrete
  $\ell^1([0, \omega_1])$ dual functionals, and cocountable almost-everywhere constancy.
-/

@[expose] public section

section CocountableMeasure

open Set Function
open scoped ENNReal

namespace MeasureTheory

/-- On an uncountable type $\alpha$ equipped with `MeasurableSpace.countableCocountable α`,
Dieudonné's $\{0, 1\}$-valued probability measure ($0$ on countable sets, $1$ on cocountable). -/
noncomputable def cocountableMeasure (α : Type*) [Uncountable α] :
    @Measure α (MeasurableSpace.countableCocountable α) :=
  @Measure.ofMeasurable α (MeasurableSpace.countableCocountable α)
    (fun s _ ↦ @ite ℝ≥0∞ s.Countable (Classical.propDecidable _) 0 1) (by simp [countable_empty])
    fun f hf h_disj ↦ by
      classical
      by_cases h_all : ∀ n, (f n).Countable
      · simp [countable_iUnion h_all, h_all]
      · push Not at h_all; obtain ⟨n₀, hn₀⟩ := h_all
        have hn₀_c : (f n₀)ᶜ.Countable :=
          (MeasurableSpace.measurableSet_countableCocountable_iff.mp (hf n₀)).resolve_left hn₀
        have hU_c : (⋃ n, f n)ᶜ.Countable :=
          hn₀_c.mono (compl_subset_compl.mpr (subset_iUnion f n₀))
        have hU : ¬ (⋃ n, f n).Countable := fun h ↦
          not_countable_univ (union_compl_self (⋃ n, f n) ▸ h.union hU_c)
        have h_other : ∀ n, n ≠ n₀ →
            @ite ℝ≥0∞ (f n).Countable (Classical.propDecidable _) 0 1 = 0 := fun n hne ↦ by
          simp [hn₀_c.mono (Disjoint.subset_compl_right (h_disj hne))]
        rw [tsum_eq_single n₀ h_other]; simp [hU, hn₀]

section Lemmas

variable {α : Type*} [Uncountable α]

/-- Every countable subset $s \subseteq \alpha$ has measure $0$ under `cocountableMeasure α`. -/
@[simp, grind =]
theorem cocountableMeasure_apply_of_countable {s : Set α} (hs : s.Countable) :
    cocountableMeasure α s = 0 := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  unfold cocountableMeasure
  rw [Measure.ofMeasurable_apply s
    (MeasurableSpace.measurableSet_countableCocountable_of_countable hs)]
  simp [hs]

/-- Every cocountable subset $s \subseteq \alpha$ ($s^c$ countable) has measure $1$. -/
@[simp, grind =]
theorem cocountableMeasure_apply_of_compl_countable {s : Set α} (hs : sᶜ.Countable) :
    cocountableMeasure α s = 1 := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  have hs_not : ¬ s.Countable := fun h ↦ not_countable_univ (union_compl_self s ▸ h.union hs)
  unfold cocountableMeasure
  rw [Measure.ofMeasurable_apply s
    (MeasurableSpace.measurableSet_countableCocountable_of_countable_compl hs)]
  simp [hs_not]

/- `IsProbabilityMeasure`, `IsZeroOneMeasure`, and `NullSingletonClass` for `cocountableMeasure α`
are `Prop`-valued and keyed on `cocountableMeasure`, so they cannot create instance diamonds. -/

/-- Dieudonné's cocountable measure on an uncountable type $\alpha$ is a probability measure. -/
instance instIsProbabilityMeasureCocountableMeasure :
    IsProbabilityMeasure (cocountableMeasure α) :=
  ⟨cocountableMeasure_apply_of_compl_countable (by simp)⟩

/-- Dieudonné's cocountable measure on an uncountable type $\alpha$ is $\{0, 1\}$-valued. -/
instance instIsZeroOneMeasureCocountableMeasure :
    IsZeroOneMeasure (cocountableMeasure α) where
  zero_one₀ _ hs := (MeasurableSpace.measurableSet_countableCocountable_iff.mp hs).imp
    cocountableMeasure_apply_of_countable cocountableMeasure_apply_of_compl_countable

/-- Every singleton in an uncountable type $\alpha$ has measure $0$ under `cocountableMeasure α`. -/
instance instNullSingletonClassCocountableMeasure :
    NullSingletonClass (cocountableMeasure α) :=
  ⟨fun x ↦ cocountableMeasure_apply_of_countable (countable_singleton x)⟩

/-- Every uncountable subset $s \subseteq \alpha$ (measurable or not) has outer measure $1$. -/
theorem cocountableMeasure_apply_of_not_countable {s : Set α} (hs : ¬ s.Countable) :
    cocountableMeasure α s = 1 := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  rcases (cocountableMeasure α).zero_one s with h0 | h1
  · obtain ⟨t, hst, ht_meas, ht0⟩ := exists_measurable_superset_of_null h0
    rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp ht_meas with htc | htcc
    · exact (hs (htc.mono hst)).elim
    · rw [cocountableMeasure_apply_of_compl_countable htcc] at ht0; exact (one_ne_zero ht0).elim
  · exact h1

/-- Outer-measure formula for `cocountableMeasure`: `0` if countable and `1` otherwise. -/
theorem cocountableMeasure_def (s : Set α) [Decidable s.Countable] :
    cocountableMeasure α s = if s.Countable then 0 else 1 := by
  split_ifs with hs
  · exact cocountableMeasure_apply_of_countable hs
  · exact cocountableMeasure_apply_of_not_countable hs

/-- A subset $s \subseteq \alpha$ has cocountable outer measure $0$ iff $s$ is countable. -/
theorem cocountableMeasure_eq_zero_iff {s : Set α} : cocountableMeasure α s = 0 ↔ s.Countable :=
  ⟨fun h0 ↦ by_contra fun hnc ↦
    one_ne_zero ((cocountableMeasure_apply_of_not_countable hnc).symm.trans h0),
    cocountableMeasure_apply_of_countable⟩

/-- A subset $s \subseteq \alpha$ has cocountable outer measure $1$ iff $s$ is uncountable. -/
theorem cocountableMeasure_eq_one_iff {s : Set α} : cocountableMeasure α s = 1 ↔ ¬ s.Countable :=
  ⟨fun h1 hc ↦ zero_ne_one ((cocountableMeasure_apply_of_countable hc).symm.trans h1),
    cocountableMeasure_apply_of_not_countable⟩

/-- Almost-everywhere holding under `cocountableMeasure α` iff the failure set is countable. -/
@[simp, grind =]
theorem ae_cocountableMeasure_iff {p : α → Prop} :
    (∀ᵐ x ∂cocountableMeasure α, p x) ↔ {x : α | ¬ p x}.Countable := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  rw [ae_iff, cocountableMeasure_eq_zero_iff]

/-- Dieudonné's cocountable measure is distinct from every Dirac point mass `Measure.dirac x`. -/
theorem cocountableMeasure_ne_dirac (x : α) :
    cocountableMeasure α ≠ @Measure.dirac α (MeasurableSpace.countableCocountable α) x := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  have : MeasurableSingletonClass α :=
    MeasurableSpace.measurableSingletonClass_countableCocountable α
  intro h; have hx := congrArg (fun μ : Measure α ↦ μ {x}) h; simp at hx

end Lemmas

end MeasureTheory

end CocountableMeasure

section OrdinalCocountableMeasure

open Set MeasureTheory

/- Explicit universe `u` keeps `[0, ω₁] = Set.Iic (Ordinal.omega.{u} 1)` universe-polymorphic. -/
universe u

namespace Ordinal

/-- Every closed initial segment `[0, o] = Set.Iic o` of ordinals with `o < ω₁` is countable. -/
theorem countable_Iic_of_lt_omega_one {o : Ordinal.{u}} (ho : o < Ordinal.omega.{u} 1) :
    (Set.Iic o).Countable :=
  (Cardinal.countable_Iio_of_lt_omega_one ((Cardinal.isSuccLimit_omega 1).add_one_lt ho)).mono
    fun _ hx ↦ (mem_Iic.mp hx).trans_lt (lt_add_one o)

/-- Every closed initial segment `[0, β] = Set.Iic β` in `[0, ω₁]` with `β < ⊤` is countable. -/
theorem countable_Iic_of_lt_top {β : Set.Iic (Ordinal.omega.{u} 1)} (hβ : β < ⊤) :
    (Set.Iic β).Countable := by
  have hβ_lt : β.val < Ordinal.omega.{u} 1 := Subtype.mk_lt_mk.mp hβ
  refine ((countable_Iic_of_lt_omega_one hβ_lt).preimage Subtype.val_injective).mono fun x hx ↦ ?_
  change x.val ∈ Set.Iic β.val
  exact mem_Iic.mpr (Subtype.coe_le_coe.mpr (mem_Iic.mp hx))

section SeqUpperBound

variable {ι : Sort*} [Countable ι] {α : ι → Set.Iic (Ordinal.omega.{u} 1)}

/-- Explicit strict upper bound `(⨆ i, (α i).1) + 1 < ω₁` in `[0, ω₁]` for a countable family
`(α i)_{i : ι}` strictly below `⊤`. -/
noncomputable def seqStrictUpperBound (hα : ∀ i, α i < ⊤) : Set.Iic (Ordinal.omega.{u} 1) :=
  ⟨(⨆ i, (α i).val) + 1, mem_Iic.mpr <| by
    have hsup : (⨆ i, (α i).val) < Ordinal.omega.{u} 1 := by
      rw [← iSup_plift_down]
      exact Ordinal.iSup_lt_omega_one fun i : PLift ι ↦ Subtype.mk_lt_mk.mp (hα i.down)
    exact ((Cardinal.isSuccLimit_omega 1).add_one_lt hsup).le⟩

/-- Explicit underlying ordinal formula for `Ordinal.seqStrictUpperBound`. -/
theorem seqStrictUpperBound_def (hα : ∀ i, α i < ⊤) :
    (seqStrictUpperBound hα : Ordinal.{u}) = (⨆ i, (α i).val) + 1 := rfl

/-- The upper bound `Ordinal.seqStrictUpperBound` lies strictly below `ω₁`. -/
@[simp]
theorem seqStrictUpperBound_lt_top (hα : ∀ i, α i < ⊤) : seqStrictUpperBound hα < ⊤ := by
  have hsup : (⨆ i, (α i).val) < Ordinal.omega.{u} 1 := by
    rw [← iSup_plift_down]
    exact Ordinal.iSup_lt_omega_one fun i : PLift ι ↦ Subtype.mk_lt_mk.mp (hα i.down)
  exact Subtype.mk_lt_mk.mpr ((Cardinal.isSuccLimit_omega 1).add_one_lt hsup)

/-- Every term `α i` lies strictly below `Ordinal.seqStrictUpperBound hα`. -/
theorem lt_seqStrictUpperBound (hα : ∀ i, α i < ⊤) (i : ι) : α i < seqStrictUpperBound hα := by
  refine Subtype.mk_lt_mk.mpr ?_
  have hle : (α i).val ≤ ⨆ j, (α j).val := by
    rw [← iSup_plift_down]
    exact le_ciSup (f := fun j : PLift ι ↦ (α j.down).val) bddAbove_of_small ⟨i⟩
  exact hle.trans_lt (lt_add_one _)

/-- Combined specification of `Ordinal.seqStrictUpperBound`. -/
theorem seqStrictUpperBound_spec (hα : ∀ i, α i < ⊤) :
    seqStrictUpperBound hα < ⊤ ∧ ∀ i, α i < seqStrictUpperBound hα :=
  ⟨seqStrictUpperBound_lt_top hα, lt_seqStrictUpperBound hα⟩

/-- Every countable family `(α i)_{i : ι}` strictly below `ω₁` admits a strict upper bound `< ⊤`. -/
theorem exists_lt_top_forall_gt (hα : ∀ i, α i < ⊤) :
    ∃ γ : Set.Iic (Ordinal.omega.{u} 1), γ < ⊤ ∧ ∀ i, α i < γ :=
  ⟨seqStrictUpperBound hα, seqStrictUpperBound_spec hα⟩

end SeqUpperBound

section EventualConst

variable {𝕜 : Type*} [NormedAddCommGroup 𝕜] (f : C(Set.Iic (Ordinal.omega.{u} 1), 𝕜))

/-- Chosen threshold `α < ⊤` above which `f : C(Set.Iic (Ordinal.omega 1), 𝕜)` equals `f ⊤`. -/
noncomputable def eventualConstIndex : Set.Iic (Ordinal.omega.{u} 1) :=
  Classical.choose (exists_lt_top_forall_ge_eq_top_of_continuousMap f)

/-- Definitional equation for `Ordinal.eventualConstIndex`. -/
theorem eventualConstIndex_def :
    eventualConstIndex f = Classical.choose (exists_lt_top_forall_ge_eq_top_of_continuousMap f) :=
  rfl

/-- Specification of `Ordinal.eventualConstIndex`: `eventualConstIndex f < ⊤` and `f` equals `f ⊤`
on `Set.Ici (eventualConstIndex f)`. -/
theorem eventualConstIndex_spec :
    eventualConstIndex f < ⊤ ∧
      ∀ β : Set.Iic (Ordinal.omega.{u} 1), eventualConstIndex f ≤ β → f β = f ⊤ :=
  Classical.choose_spec (exists_lt_top_forall_ge_eq_top_of_continuousMap f)

/-- The eventual-constancy threshold `Ordinal.eventualConstIndex f` lies strictly below `⊤`. -/
@[simp]
theorem eventualConstIndex_lt_top : eventualConstIndex f < ⊤ := (eventualConstIndex_spec f).1

/-- Above `Ordinal.eventualConstIndex f`, `f β = f ⊤`. -/
theorem apply_eq_top_of_eventualConstIndex_le {β : Set.Iic (Ordinal.omega.{u} 1)}
    (hβ : eventualConstIndex f ≤ β) : f β = f ⊤ :=
  (eventualConstIndex_spec f).2 β hβ

end EventualConst

/-- The continuous tail indicator function $X_\alpha \in C([0, \omega_1], \mathbb{R})$, equal to
$\mathbf{1}_{(\alpha, \omega_1]}$ for $\alpha < \omega_1$ and identically $1$ at $\omega_1$. -/
noncomputable def omegaOneTailIndicator (α : Set.Iic (Ordinal.omega.{u} 1)) :
    C(Set.Iic (Ordinal.omega.{u} 1), ℝ) where
  toFun β := if α < ⊤ then (if α < β then (1 : ℝ) else 0) else 1
  continuous_toFun := by
    by_cases hα : α < ⊤
    · simp only [hα, ↓reduceIte]; rw [continuous_iff_continuousAt]; intro β
      by_cases hβ : α < β
      · exact (continuousAt_const (y := (1 : ℝ))).congr
          (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hβ) fun γ hγ ↦ by simp [mem_Ioi.mp hγ])
      · have hα_ord : α.val < Ordinal.omega.{u} 1 := Subtype.mk_lt_mk.mp hα
        let α_succ : Set.Iic (Ordinal.omega.{u} 1) :=
          ⟨Order.succ α.val, mem_Iic.mpr (Order.succ_le_of_lt hα_ord)⟩
        have hβ_lt : β < α_succ :=
          Subtype.mk_lt_mk.mpr (Order.lt_succ_iff.mpr (Subtype.mk_le_mk.mp (not_lt.mp hβ)))
        refine (continuousAt_const (y := (0 : ℝ))).congr
          (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hβ_lt) fun γ hγ ↦ ?_)
        have hγ_le : γ ≤ α :=
          Subtype.mk_le_mk.mpr (Order.lt_succ_iff.mp (Subtype.mk_lt_mk.mp (mem_Iio.mp hγ)))
        simp [not_lt.mpr hγ_le]
    · simp only [hα, ↓reduceIte]; exact continuous_const

/-- Underlying function equation for `Ordinal.omegaOneTailIndicator`. -/
theorem omegaOneTailIndicator_def (α : Set.Iic (Ordinal.omega.{u} 1)) :
    (omegaOneTailIndicator α : Set.Iic (Ordinal.omega.{u} 1) → ℝ) =
      fun β ↦ if α < ⊤ then (if α < β then (1 : ℝ) else 0) else 1 := rfl

/-- Pointwise evaluation of `Ordinal.omegaOneTailIndicator` at $\alpha, \beta \in [0, \omega_1]$. -/
@[simp, grind =]
theorem omegaOneTailIndicator_apply (α β : Set.Iic (Ordinal.omega.{u} 1)) :
    omegaOneTailIndicator α β = if α < ⊤ then (if α < β then (1 : ℝ) else 0) else 1 := rfl

/-- Every tail indicator `Ordinal.omegaOneTailIndicator α` evaluates to $1$ at $\omega_1$. -/
theorem omegaOneTailIndicator_top (α : Set.Iic (Ordinal.omega.{u} 1)) :
    omegaOneTailIndicator α ⊤ = 1 := by
  simp only [omegaOneTailIndicator_apply]; split_ifs <;> rfl

/-- When $\alpha < \beta$ in $[0, \omega_1]$, `Ordinal.omegaOneTailIndicator α β` equals $1$. -/
theorem omegaOneTailIndicator_apply_of_lt {α β : Set.Iic (Ordinal.omega.{u} 1)} (h : α < β) :
    omegaOneTailIndicator α β = 1 := by
  simp only [omegaOneTailIndicator_apply, h, ↓reduceIte, ite_self]

/-- When $\beta \le \alpha < \omega_1$, `Ordinal.omegaOneTailIndicator α β` equals $0$. -/
theorem omegaOneTailIndicator_apply_of_le_of_lt_top {α β : Set.Iic (Ordinal.omega.{u} 1)}
    (hβα : β ≤ α) (hα : α < ⊤) : omegaOneTailIndicator α β = 0 := by
  simp only [omegaOneTailIndicator_apply, hα, not_lt.mpr hβα, ↓reduceIte]

/-- Every tail indicator `Ordinal.omegaOneTailIndicator α` has supremum norm at most $1$. -/
theorem norm_omegaOneTailIndicator_le_one (α : Set.Iic (Ordinal.omega.{u} 1)) :
    ‖omegaOneTailIndicator α‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]; intro β
  simp only [omegaOneTailIndicator_apply]; split_ifs <;> norm_num

/-- Every tail indicator `Ordinal.omegaOneTailIndicator α` has supremum norm equal to $1$. -/
@[simp, grind =]
theorem norm_omegaOneTailIndicator (α : Set.Iic (Ordinal.omega.{u} 1)) :
    ‖omegaOneTailIndicator α‖ = 1 :=
  le_antisymm (norm_omegaOneTailIndicator_le_one α) <| by
    have h := (omegaOneTailIndicator α).norm_coe_le_norm ⊤
    rwa [omegaOneTailIndicator_top, norm_one] at h

/-- Pointwise product summability of $(\xi(\beta) f(\beta))_{\beta \in [0, \omega_1]}$ for
$\xi \in \ell^1([0, \omega_1])$ and $f \in C([0, \omega_1], \mathbb{R})$. -/
theorem summable_mul_continuousMap_of_lp_one
    (ξ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1)
    (f : C(Set.Iic (Ordinal.omega.{u} 1), ℝ)) :
    Summable (fun β : Set.Iic (Ordinal.omega.{u} 1) ↦ ξ β * f β) := by
  have h_norm : Summable (fun β : Set.Iic (Ordinal.omega.{u} 1) ↦ ‖ξ β‖) := by
    simpa using (lp.memℓp ξ).summable one_pos
  refine Summable.of_norm_bounded (h_norm.mul_right ‖f‖) fun β ↦ ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm β) (norm_nonneg _)

/-- The discrete $\ell^1$ continuous linear functional $\Lambda_\xi$ on
$C([0, \omega_1], \mathbb{R})$ associated to $\xi \in \ell^1([0, \omega_1])$. -/
noncomputable def omegaOneL1Dual (ξ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1) :
    StrongDual ℝ C(Set.Iic (Ordinal.omega.{u} 1), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' β : Set.Iic (Ordinal.omega.{u} 1), ξ β * f β
      map_add' := fun f g ↦ by
        simp only [add_apply, mul_add]
        exact (summable_mul_continuousMap_of_lp_one ξ f).tsum_add
          (summable_mul_continuousMap_of_lp_one ξ g)
      map_smul' := fun c f ↦ by
        simp only [smul_apply, _root_.smul_eq_mul, RingHom.id_apply,
          mul_left_comm (ξ _)]
        exact tsum_mul_left }
    ‖ξ‖ fun f ↦ by
      have h_norm : Summable (fun β : Set.Iic (Ordinal.omega.{u} 1) ↦ ‖ξ β‖) := by
        simpa using (lp.memℓp ξ).summable one_pos
      have h_le (β) : ‖ξ β * f β‖ ≤ ‖ξ β‖ * ‖f‖ := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm β) (norm_nonneg _)
      have h_sum := (h_norm.mul_right ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le
      refine (norm_tsum_le_tsum_norm h_sum).trans
        ((h_sum.tsum_le_tsum h_le (h_norm.mul_right ‖f‖)).trans_eq ?_)
      rw [tsum_mul_right]; congr 1
      simpa using (lp.norm_eq_tsum_rpow (p := 1) one_pos ξ).symm

/-- Underlying function equation for `Ordinal.omegaOneL1Dual`. -/
theorem omegaOneL1Dual_def (ξ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1) :
    (omegaOneL1Dual ξ : C(Set.Iic (Ordinal.omega.{u} 1), ℝ) → ℝ) =
      fun f ↦ ∑' β : Set.Iic (Ordinal.omega.{u} 1), ξ β * f β := rfl

/-- Pointwise evaluation of `Ordinal.omegaOneL1Dual ξ` at $f \in C([0, \omega_1], \mathbb{R})$. -/
@[simp, grind =]
theorem omegaOneL1Dual_apply (ξ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1)
    (f : C(Set.Iic (Ordinal.omega.{u} 1), ℝ)) :
    omegaOneL1Dual ξ f = ∑' β : Set.Iic (Ordinal.omega.{u} 1), ξ β * f β := rfl

/-- `Ordinal.omegaOneL1Dual` maps the zero $\ell^1$ weight to the zero functional. -/
@[simp]
theorem omegaOneL1Dual_zero :
    omegaOneL1Dual (0 : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1) = 0 := by
  ext f; simp

/-- `Ordinal.omegaOneL1Dual` preserves addition of $\ell^1([0, \omega_1])$ weights. -/
@[simp]
theorem omegaOneL1Dual_add (ξ₁ ξ₂ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1) :
    omegaOneL1Dual (ξ₁ + ξ₂) = omegaOneL1Dual ξ₁ + omegaOneL1Dual ξ₂ := by
  ext f; simp only [omegaOneL1Dual_apply, add_apply, add_mul]
  exact (summable_mul_continuousMap_of_lp_one ξ₁ f).tsum_add
    (summable_mul_continuousMap_of_lp_one ξ₂ f)

/-- `Ordinal.omegaOneL1Dual` preserves real scalar multiplication of $\ell^1$ weights. -/
@[simp]
theorem omegaOneL1Dual_smul (c : ℝ) (ξ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1) :
    omegaOneL1Dual (c • ξ) = c • omegaOneL1Dual ξ := by
  ext f
  simp only [omegaOneL1Dual_apply, smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- Operator norm bound `‖omegaOneL1Dual ξ‖ ≤ ‖ξ‖` on $C([0, \omega_1], \mathbb{R})$. -/
theorem norm_omegaOneL1Dual_le (ξ : lp (fun _ : Set.Iic (Ordinal.omega.{u} 1) ↦ ℝ) 1) :
    ‖omegaOneL1Dual ξ‖ ≤ ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg ξ) _

/-- Under `cocountableMeasure` on $[0, \omega_1]$, $[0, \beta]$ has measure $0$ ($\beta < \top$). -/
theorem cocountableMeasure_Iic_of_lt_top {β : Set.Iic (Ordinal.omega.{u} 1)} (hβ : β < ⊤) :
    cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)) (Set.Iic β) = 0 :=
  cocountableMeasure_apply_of_countable (countable_Iic_of_lt_top hβ)

/-- On $[0, \omega_1]$, $[\alpha, \omega_1]$ has cocountable measure $1$ for $\alpha < \top$. -/
theorem cocountableMeasure_Ici_of_lt_top {α : Set.Iic (Ordinal.omega.{u} 1)} (hα : α < ⊤) :
    cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)) (Set.Ici α) = 1 :=
  cocountableMeasure_apply_of_compl_countable
    (by rw [compl_Ici]; exact (countable_Iic_of_lt_top hα).mono Iio_subset_Iic_self)

/-- On $[0, \omega_1]$, $(\alpha, \omega_1]$ has cocountable measure $1$ for $\alpha < \top$. -/
theorem cocountableMeasure_Ioi_of_lt_top {α : Set.Iic (Ordinal.omega.{u} 1)} (hα : α < ⊤) :
    cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)) (Set.Ioi α) = 1 :=
  cocountableMeasure_apply_of_compl_countable (by rw [compl_Ioi]; exact countable_Iic_of_lt_top hα)

/-- Every continuous map $f : [0, \omega_1] \to \mathbb{k}$ into a normed additive commutative
group equals $f(\omega_1)$ almost everywhere under `cocountableMeasure` on $[0, \omega_1]$. -/
theorem ae_cocountableMeasure_eq_top_of_continuousMap {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    (f : C(Set.Iic (Ordinal.omega.{u} 1), 𝕜)) :
    ∀ᵐ β ∂cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)), f β = f ⊤ := by
  rw [ae_cocountableMeasure_iff]
  exact (countable_Iic_of_lt_top (eventualConstIndex_lt_top f)).mono fun β hβ ↦
    le_of_lt (not_le.mp fun hle ↦ hβ (apply_eq_top_of_eventualConstIndex_le f hle))

/-- Dieudonné's cocountable measure on $[0, \omega_1]$ assigns measure $1$ to `Set.univ`. -/
theorem cocountableMeasure_univ_Iic_omega_one :
    cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)) Set.univ = 1 :=
  cocountableMeasure_apply_of_compl_countable (by simp)

/-- Dieudonné's cocountable measure on $[0, \omega_1]$ assigns measure $0$ to `{⊤}`. -/
theorem cocountableMeasure_singleton_top_Iic_omega_one :
    cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)) {⊤} = 0 :=
  cocountableMeasure_apply_of_countable (countable_singleton ⊤)

/-- Positive witness on $[0, \omega_1]$: $\beta < \omega_1$ holds `cocountableMeasure`-a.e. -/
theorem ae_cocountableMeasure_lt_top :
    ∀ᵐ β : Set.Iic (Ordinal.omega.{u} 1)
      ∂cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)), β < ⊤ := by
  rw [ae_cocountableMeasure_iff]
  exact (countable_singleton ⊤).mono fun β hβ ↦ eq_top_iff.mpr (not_lt.mp hβ)

/-- Negative witness on $[0, \omega_1]$: $\beta = \omega_1$ fails `cocountableMeasure`-a.e. -/
theorem not_ae_cocountableMeasure_eq_top :
    ¬ (∀ᵐ β : Set.Iic (Ordinal.omega.{u} 1)
      ∂cocountableMeasure (Set.Iic (Ordinal.omega.{u} 1)), β = ⊤) := by
  rw [ae_cocountableMeasure_iff]; intro hc
  have huniv : (Set.univ : Set (Set.Iic (Ordinal.omega.{u} 1))).Countable :=
    (hc.union (countable_singleton ⊤)).mono fun _ _ ↦ by_cases Or.inr Or.inl
  exact not_countable_Iic_omega_one (countable_univ_iff.mp huniv)

end Ordinal

end OrdinalCocountableMeasure
