module

public import PaperLib.Topology.UniformSpace.AdherenceDuality
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.UnitInterval

/-!
# The Unit-Interval Quantale, Filter Asymptotics, and Indicator Functions

This module develops the residuum calculus on the unit-interval quantale $([0, 1], \cdot)$,
pseudocomplements on `unitInterval`, upper and lower filter limits `Filter.unitLimsup` and
`Filter.unitLiminf` with Choquet grill duality, and basic indicator functions `theta` valued in
`unitInterval`.

## Main declarations

- `unitInterval.res`, `unitInterval.mul_le_iff_le_res`, `unitInterval.res_eq_one_iff`,
  `unitInterval.le_res_res_res`, `unitInterval.res_sSup`, `unitInterval.sSup_res`,
  `unitInterval.sInf_res`, `unitInterval.sSup_mul`, `unitInterval.sInf_mul`: residuated quantale
  operations on `unitInterval`.
- `unitInterval.compl_eq_ite`, `unitInterval.compl_compl_eq_ite`: Heyting pseudocomplements on
  `unitInterval`.
- `Filter.unitLiminf`, `Filter.unitLimsup`, `Filter.iSup_grill_iInf_eq_unitLimsup`,
  `Filter.unitLimsup_mul`, `Filter.unitLiminf_mul`, `Filter.unitLimsup_res`,
  `Filter.unitLiminf_res`, `Filter.unitLimsup_sup`: filter asymptotics valued in `unitInterval` and
  complete-distributivity grill duality.
- `Topology.ConvergenceApproachSpace.theta`,
  `Topology.ConvergenceApproachSpace.compl_compl_fun_unitInterval`,
  `Topology.ConvergenceApproachSpace.theta_compl_compl`: indicator functions into `unitInterval`
  and their frame properties.

## Formalization notes

None.

## References

* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter

section UnitIntervalQuantale

namespace unitInterval

/-- Residuum `t ⊘ x` in the unit-interval quantale `([0, 1], *)`, defined as `min (t / x) 1`
when `x ≠ 0` and `1` when `x = 0`. -/
noncomputable def res (t x : unitInterval) : unitInterval :=
  ⟨if (x : ℝ) = 0 then 1 else min ((t : ℝ) / (x : ℝ)) 1, by
    split_ifs with hx
    · exact ⟨zero_le_one, le_rfl⟩
    · refine ⟨le_min (div_nonneg t.property.1 x.property.1) zero_le_one, min_le_right _ _⟩⟩

/-- Definitional unfolding of `unitInterval.res`. -/
lemma res_def (t x : unitInterval) :
    (res t x : ℝ) = if (x : ℝ) = 0 then 1 else min ((t : ℝ) / (x : ℝ)) 1 := rfl

@[simp, grind =]
lemma res_zero (t : unitInterval) : res t 0 = 1 := by
  ext; simp [res_def]

@[simp, grind =]
lemma res_one (t : unitInterval) : res t 1 = t := by
  ext; simp [res_def, min_eq_left t.property.2]

@[simp, grind =]
lemma one_res (x : unitInterval) : res 1 x = 1 := by
  ext
  rw [res_def]
  split_ifs with hx
  · rfl
  · have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx)
    rw [Set.Icc.coe_one, min_eq_right ((one_le_div hxpos).mpr x.property.2)]

/-- Galois adjunction for the unit-interval quantale: `v * x ≤ y ↔ x ≤ res y v`. -/
theorem mul_le_iff_le_res {v x y : unitInterval} : v * x ≤ y ↔ x ≤ res y v := by
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, Set.Icc.coe_mul, res_def]
  by_cases hv : (v : ℝ) = 0
  · simp [hv, y.property.1, x.property.2]
  · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.property.1 (Ne.symm hv)
    simp only [hv, ↓reduceIte, le_min_iff, x.property.2, and_true]
    rw [mul_comm, le_div_iff₀ hvpos]

/-- Characterization of `res t x = 1`: `res t x = 1 ↔ x ≤ t`. -/
@[simp, grind =]
theorem res_eq_one_iff {t x : unitInterval} : res t x = 1 ↔ x ≤ t := by
  have h1 : (1 : unitInterval) = ⊤ := rfl
  rw [h1, ← top_le_iff]
  change 1 ≤ res t x ↔ x ≤ t
  simpa using (mul_le_iff_le_res (v := x) (x := 1) (y := t)).symm

@[simp, grind .]
theorem res_self (x : unitInterval) : res x x = 1 :=
  res_eq_one_iff.mpr le_rfl

/-- Multiplication cancellation bound `res t x * x ≤ t`. -/
theorem res_mul_le (t x : unitInterval) : res t x * x ≤ t := by
  rw [mul_comm]
  exact mul_le_iff_le_res.mpr le_rfl

/-- Commuted multiplication cancellation bound `x * res t x ≤ t`. -/
theorem mul_res_le (t x : unitInterval) : x * res t x ≤ t :=
  mul_le_iff_le_res.mpr le_rfl

/-- Residuation is extensive in the numerator: `t ≤ res t x`. -/
theorem le_res_self (t x : unitInterval) : t ≤ res t x :=
  mul_le_iff_le_res.mp (unitInterval.mul_le_right)

/-- Monotonicity of `res` in the first argument. -/
theorem res_mono_left {t₁ t₂ : unitInterval} (h : t₁ ≤ t₂) (x : unitInterval) :
    res t₁ x ≤ res t₂ x :=
  mul_le_iff_le_res.mp ((mul_res_le t₁ x).trans h)

/-- Antitonicity of `res` in the second argument. -/
theorem res_anti_right (t : unitInterval) {x₁ x₂ : unitInterval} (h : x₁ ≤ x₂) :
    res t x₂ ≤ res t x₁ :=
  mul_le_iff_le_res.mp ((mul_le_mul_left h (res t x₂)).trans (mul_res_le t x₂))

/-- Double-residuum inequality `(v ⊘ x) ⊘ (v ⊘ t) ≥ t ⊘ x`. -/
theorem le_res_res_res (v t x : unitInterval) : res t x ≤ res (res v x) (res v t) := by
  rw [← mul_le_iff_le_res, ← mul_le_iff_le_res, mul_comm x _, mul_assoc]
  calc
    res v t * (res t x * x) ≤ res v t * t := mul_le_mul_right (res_mul_le t x) _
    _ ≤ v := res_mul_le v t

/-- `res v` converts arbitrary suprema in the denominator to infima. -/
theorem res_sSup (v : unitInterval) (S : Set unitInterval) :
    res v (sSup S) = ⨅ a ∈ S, res v a := by
  apply le_antisymm
  · exact le_iInf₂ fun a ha ↦ res_anti_right v (le_sSup ha)
  · rw [← mul_le_iff_le_res]
    by_cases hS : S.Nonempty
    · rw [← Subtype.coe_le_coe, Set.Icc.coe_mul, Set.Icc.coe_sSup zero_le_one hS]
      by_cases hc : ((⨅ a ∈ S, res v a : unitInterval) : ℝ) = 0
      · simp [hc, v.property.1]
      · have hcpos : 0 < ((⨅ a ∈ S, res v a : unitInterval) : ℝ) :=
          lt_of_le_of_ne (nonneg _) (Ne.symm hc)
        rw [← le_div_iff₀ hcpos]
        refine csSup_le (hS.image Subtype.val) ?_
        rintro r ⟨a, ha, rfl⟩
        rw [le_div_iff₀ hcpos]
        have h1 : (⨅ b ∈ S, res v b) ≤ res v a := iInf₂_le a ha
        exact Subtype.coe_le_coe.mpr ((mul_le_mul_right h1 a).trans (mul_res_le v a))
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      simp only [sSup_empty]
      have h0 : (⊥ : unitInterval) = 0 := rfl
      rw [h0, zero_mul]
      exact bot_le

/-- `res · v` preserves nonempty suprema in the numerator. -/
theorem sSup_res {S : Set unitInterval} (hS : S.Nonempty) (v : unitInterval) :
    res (sSup S) v = ⨆ a ∈ S, res a v := by
  by_cases hv : (v : ℝ) = 0
  · have hv0 : v = 0 := Subtype.ext hv
    subst hv0
    simp only [res_zero]
    exact le_antisymm (le_iSup₂ (f := fun _ _ ↦ (1 : unitInterval)) hS.some hS.some_mem) le_top
  · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.property.1 (Ne.symm hv)
    apply le_antisymm
    · rw [← Subtype.coe_le_coe, res_def, ite_eq_right hv, Set.Icc.coe_sSup zero_le_one hS]
      by_cases hle : sSup (Subtype.val '' S) / (v : ℝ) ≤ 1
      · rw [min_eq_left hle, div_le_iff₀ hvpos]
        refine csSup_le (hS.image Subtype.val) ?_
        rintro r ⟨a, ha, rfl⟩
        rw [← div_le_iff₀ hvpos]
        have ha_le : (a : ℝ) / (v : ℝ) ≤ 1 := hle.trans' <| div_le_div_of_nonneg_right
          (le_csSup ⟨1, fun _ ⟨b, _, hb⟩ ↦ hb ▸ b.property.2⟩ ⟨a, ha, rfl⟩) v.property.1
        have hres : (res a v : ℝ) = (a : ℝ) / (v : ℝ) := by
          rw [res_def, ite_eq_right hv, min_eq_left ha_le]
        rw [← hres]
        exact Subtype.coe_le_coe.mpr (le_iSup₂ (f := fun x _ ↦ res x v) a ha)
      · rw [min_eq_right (le_of_not_ge hle)]
        have h1lt : (v : ℝ) < sSup (Subtype.val '' S) := by
          rwa [not_le, one_lt_div hvpos] at hle
        obtain ⟨r, ⟨a, ha, rfl⟩, hvr⟩ := exists_lt_of_lt_csSup (hS.image Subtype.val) h1lt
        have h1 : res a v = 1 := res_eq_one_iff.mpr (Subtype.coe_le_coe.mp hvr.le)
        have hle1 : (1 : unitInterval) ≤ ⨆ b ∈ S, res b v :=
          h1 ▸ le_iSup₂ (f := fun b _ ↦ res b v) a ha
        exact Subtype.coe_le_coe.mpr hle1
    · exact iSup₂_le fun a ha ↦ res_mono_left (le_sSup ha) v

/-- `res · v` preserves arbitrary infima in the numerator. -/
theorem sInf_res (S : Set unitInterval) (v : unitInterval) :
    res (sInf S) v = ⨅ a ∈ S, res a v := by
  by_cases hS : S.Nonempty
  · apply le_antisymm
    · exact le_iInf₂ fun a ha ↦ res_mono_left (sInf_le ha) v
    · rw [← mul_le_iff_le_res]
      refine le_sInf fun a ha ↦ ?_
      rw [mul_le_iff_le_res]
      exact iInf₂_le a ha
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [sInf_empty, Set.mem_empty_iff_false, iInf_false, iInf_top]
    have h1 : (⊤ : unitInterval) = 1 := rfl
    rw [h1, one_res]

/-- Multiplication on `unitInterval` preserves arbitrary suprema. -/
theorem sSup_mul (S : Set unitInterval) (v : unitInterval) :
    sSup S * v = ⨆ a ∈ S, a * v := by
  apply le_antisymm
  · rw [mul_comm, mul_le_iff_le_res]
    refine sSup_le fun a ha ↦ ?_
    rw [← mul_le_iff_le_res, mul_comm]
    exact le_iSup₂ (f := fun x _ ↦ x * v) a ha
  · exact iSup₂_le (f := fun (x : unitInterval) (_ : x ∈ S) ↦ x * v)
      fun a ha ↦ mul_le_mul_left (le_sSup ha) v

/-- Multiplication on `unitInterval` preserves nonempty infima. -/
theorem sInf_mul {S : Set unitInterval} (hS : S.Nonempty) (v : unitInterval) :
    sInf S * v = ⨅ a ∈ S, a * v := by
  apply le_antisymm
  · exact le_iInf₂ fun a ha ↦ mul_le_mul_left (sInf_le ha) v
  · by_cases hv : (v : ℝ) = 0
    · have hv0 : v = 0 := Subtype.ext hv
      subst hv0
      simp only [mul_zero]
      exact iInf₂_le hS.some hS.some_mem
    · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne v.property.1 (Ne.symm hv)
      rw [← Subtype.coe_le_coe, Set.Icc.coe_mul, Set.Icc.coe_sInf zero_le_one hS]
      have hne : (Subtype.val '' S).Nonempty := hS.image Subtype.val
      rw [← div_le_iff₀ hvpos]
      refine le_csInf hne ?_
      rintro r ⟨a, ha, rfl⟩
      rw [div_le_iff₀ hvpos]
      exact Subtype.coe_le_coe.mpr (iInf₂_le (f := fun b _ ↦ b * v) a ha)

/-- `res v` converts indexed `iSup₂` suprema in the denominator to infima. -/
theorem res_iSup₂ {α : Type*} {p : α → Prop} (v : unitInterval)
    (f : ∀ a, p a → unitInterval) :
    res v (⨆ a, ⨆ h : p a, f a h) = ⨅ a, ⨅ h : p a, res v (f a h) := by
  apply le_antisymm
  · exact le_iInf fun a ↦ le_iInf fun h ↦ res_anti_right v (le_iSup₂ a h)
  · rw [← mul_le_iff_le_res, mul_comm, mul_le_iff_le_res]
    refine iSup₂_le fun a h ↦ ?_
    rw [← mul_le_iff_le_res, mul_comm, mul_le_iff_le_res]
    exact iInf₂_le a h

/-- In the frame `unitInterval`, the Heyting pseudocomplement satisfies
`vᶜ = if v = 0 then 1 else 0`. -/
lemma compl_eq_ite (v : unitInterval) : vᶜ = if v = 0 then 1 else 0 := by
  classical
  split_ifs with hv
  · subst hv
    exact compl_bot
  · have hdisj : v ⊓ vᶜ = ⊥ := inf_compl_self v
    rcases le_total v vᶜ with h | h
    · rw [inf_of_le_left h] at hdisj
      exact absurd hdisj hv
    · rw [inf_of_le_right h] at hdisj
      exact hdisj

/-- Double pseudocomplement on `unitInterval`: `vᶜᶜ = if 0 < v then 1 else 0`. -/
lemma compl_compl_eq_ite (v : unitInterval) : vᶜᶜ = if 0 < v then 1 else 0 := by
  classical
  have hc0 : (0 : unitInterval)ᶜ = 1 := compl_bot
  have hc1 : (1 : unitInterval)ᶜ = 0 := compl_top
  by_cases hv : v = 0
  · subst hv
    rw [hc0, hc1, ite_eq_right (lt_irrefl _)]
  · have hpos : 0 < v := unitInterval.pos_iff_ne_zero.mpr hv
    have hc : vᶜ = 0 := by
      rw [compl_eq_ite, ite_eq_right hv]
    rw [hc, hc0, ite_eq_left hpos]

end unitInterval

end UnitIntervalQuantale

section FilterUnitLimits

namespace Filter

open unitInterval

variable {X Y : Type*}

/-- Lower filter limit `liminf_F φ = ⨆ s ∈ F, ⨅ x ∈ s, φ x` valued in `unitInterval`. -/
noncomputable def unitLiminf (F : Filter X) (φ : X → unitInterval) : unitInterval :=
  ⨆ s ∈ F, ⨅ x ∈ s, φ x

/-- Upper filter limit `limsup_F φ = ⨅ s ∈ F, ⨆ x ∈ s, φ x` valued in `unitInterval`. -/
noncomputable def unitLimsup (F : Filter X) (φ : X → unitInterval) : unitInterval :=
  ⨅ s ∈ F, ⨆ x ∈ s, φ x

/-- Definitional unfolding of `Filter.unitLiminf`. -/
lemma unitLiminf_def (F : Filter X) (φ : X → unitInterval) :
    unitLiminf F φ = ⨆ s ∈ F, ⨅ x ∈ s, φ x := rfl

/-- Definitional unfolding of `Filter.unitLimsup`. -/
lemma unitLimsup_def (F : Filter X) (φ : X → unitInterval) :
    unitLimsup F φ = ⨅ s ∈ F, ⨆ x ∈ s, φ x := rfl

/-- `unitLiminf` is monotone along filter refinement (`F ≤ G → unitLiminf G φ ≤ unitLiminf F φ`). -/
lemma unitLiminf_mono_filter {F G : Filter X} (hFG : F ≤ G) (φ : X → unitInterval) :
    unitLiminf G φ ≤ unitLiminf F φ :=
  iSup₂_le fun s hs ↦ le_iSup₂ (f := fun t _ ↦ ⨅ x ∈ t, φ x) s (hFG hs)

/-- `unitLimsup` is antitone along filter refinement (`F ≤ G → unitLimsup F φ ≤ unitLimsup G φ`). -/
lemma unitLimsup_mono_filter {F G : Filter X} (hFG : F ≤ G) (φ : X → unitInterval) :
    unitLimsup F φ ≤ unitLimsup G φ :=
  le_iInf₂ fun s hs ↦ iInf₂_le s (hFG hs)

/-- Monotonicity of `unitLiminf` in the function argument. -/
lemma unitLiminf_mono_fun (F : Filter X) {φ ψ : X → unitInterval} (h : φ ≤ ψ) :
    unitLiminf F φ ≤ unitLiminf F ψ :=
  iSup₂_mono fun _ _ ↦ iInf₂_mono fun x _ ↦ h x

/-- Monotonicity of `unitLimsup` in the function argument. -/
lemma unitLimsup_mono_fun (F : Filter X) {φ ψ : X → unitInterval} (h : φ ≤ ψ) :
    unitLimsup F φ ≤ unitLimsup F ψ :=
  iInf₂_mono fun _ _ ↦ iSup₂_mono fun x _ ↦ h x

@[simp, grind =]
lemma unitLiminf_pure (x : X) (φ : X → unitInterval) :
    unitLiminf (pure x) φ = φ x := by
  apply le_antisymm
  · exact iSup₂_le fun s hs ↦ iInf₂_le x (mem_pure.mp hs)
  · refine le_trans ?_ (le_iSup₂ (f := fun s _ ↦ ⨅ y ∈ s, φ y) {x} (mem_pure.mpr rfl))
    simp

@[simp, grind =]
lemma unitLimsup_pure (x : X) (φ : X → unitInterval) :
    unitLimsup (pure x) φ = φ x := by
  apply le_antisymm
  · exact le_trans (iInf₂_le {x} (mem_pure.mpr rfl)) (by simp)
  · exact le_iInf₂ fun s hs ↦ le_iSup₂ (f := fun y _ ↦ φ y) x (mem_pure.mp hs)

@[simp, grind =]
lemma unitLimsup_bot (φ : X → unitInterval) : unitLimsup (⊥ : Filter X) φ = 0 := by
  apply le_antisymm _ bot_le
  exact le_trans (iInf₂_le ∅ Filter.mem_bot) (by simp)

@[simp, grind =]
lemma unitLiminf_bot (φ : X → unitInterval) : unitLiminf (⊥ : Filter X) φ = 1 := by
  apply le_antisymm le_top
  refine le_trans (by simp) (le_iSup₂ (f := fun s _ ↦ ⨅ x ∈ s, φ x) ∅ Filter.mem_bot)

/-- For any proper filter `F`, `unitLiminf F φ ≤ unitLimsup F φ`. -/
lemma unitLiminf_le_unitLimsup (F : Filter X) [F.NeBot] (φ : X → unitInterval) :
    unitLiminf F φ ≤ unitLimsup F φ := by
  refine iSup₂_le fun s hs ↦ le_iInf₂ fun t ht ↦ ?_
  obtain ⟨x, hxs, hxt⟩ := ‹F.NeBot›.nonempty_of_mem (F.inter_mem hs ht)
  exact (iInf₂_le x hxs).trans (le_iSup₂ (f := fun y _ ↦ φ y) x hxt)

@[simp, grind =]
lemma unitLimsup_map (f : X → Y) (F : Filter X) (φ : Y → unitInterval) :
    unitLimsup (F.map f) φ = unitLimsup F (φ ∘ f) := by
  apply le_antisymm
  · refine le_iInf₂ fun s hs ↦ ?_
    refine (iInf₂_le (f '' s) (Filter.image_mem_map hs)).trans (iSup₂_le ?_)
    rintro y ⟨x, hx, rfl⟩
    exact le_iSup₂ (f := fun z _ ↦ (φ ∘ f) z) x hx
  · refine le_iInf₂ fun t ht ↦ ?_
    refine (iInf₂_le (f ⁻¹' t) (Filter.mem_map.mp ht)).trans (iSup₂_le fun x hx ↦ ?_)
    exact le_iSup₂ (f := fun y _ ↦ φ y) (f x) hx

@[simp, grind =]
lemma unitLiminf_map (f : X → Y) (F : Filter X) (φ : Y → unitInterval) :
    unitLiminf (F.map f) φ = unitLiminf F (φ ∘ f) := by
  apply le_antisymm
  · refine iSup₂_le fun t ht ↦ ?_
    refine le_trans ?_ (le_iSup₂ (f := fun s _ ↦ ⨅ x ∈ s, (φ ∘ f) x) (f ⁻¹' t)
      (Filter.mem_map.mp ht))
    exact le_iInf₂ fun x hx ↦ iInf₂_le (f x) hx
  · refine iSup₂_le fun s hs ↦ ?_
    refine le_trans ?_ (le_iSup₂ (f := fun t _ ↦ ⨅ y ∈ t, φ y) (f '' s)
      (Filter.image_mem_map hs))
    refine le_iInf₂ ?_
    rintro y ⟨x, hx, rfl⟩
    exact iInf₂_le x hx

/-- Complete distributivity grill duality on `unitInterval`:
`⨆ A ∈ F.grill, ⨅ x ∈ A, φ x = unitLimsup F φ`. -/
theorem iSup_grill_iInf_eq_unitLimsup (F : Filter X) (φ : X → unitInterval) :
    (⨆ A ∈ F.grill, ⨅ x ∈ A, φ x) = unitLimsup F φ := by
  by_cases hne : F.NeBot
  · apply le_antisymm
    · refine iSup₂_le fun A hA ↦ le_iInf₂ fun s hs ↦ ?_
      obtain ⟨x, hxs, hxA⟩ := mem_grill_iff.mp hA s hs
      exact (iInf₂_le x hxA).trans (le_iSup₂ (f := fun y _ ↦ φ y) x hxs)
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
      let rI : unitInterval := ⟨r, (nonneg _).trans hr1.le, hr2.le.trans (le_one _)⟩
      let A : Set X := {x : X | rI < φ x}
      have hA : A ∈ F.grill := by
        rw [mem_grill_iff]
        intro s hs
        have hrs : rI < ⨆ x ∈ s, φ x :=
          lt_of_lt_of_le (Subtype.coe_lt_coe.mp hr2) (iInf₂_le s hs)
        obtain ⟨x, hxs, hrx⟩ := lt_biSup_iff.mp hrs
        exact ⟨x, hxs, hrx⟩
      have hrA : rI ≤ ⨅ x ∈ A, φ x := le_iInf₂ fun x hx ↦ hx.le
      have hle : rI ≤ ⨆ B ∈ F.grill, ⨅ x ∈ B, φ x := hrA.trans (le_iSup₂ (f := fun B _ ↦
        ⨅ x ∈ B, φ x) A hA)
      exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hr1
  · have hbot : F = ⊥ := Filter.not_neBot.mp hne
    subst hbot
    rw [unitLimsup_bot]
    apply le_antisymm _ bot_le
    refine iSup₂_le fun A hA ↦ ?_
    exfalso
    obtain ⟨_, h, _⟩ := mem_grill_iff.mp hA ∅ Filter.mem_bot
    exact h

private lemma sInf_image_unitInterval (S : Set X) (ψ : X → unitInterval) :
    (⨅ x ∈ S, ψ x) = sInf (ψ '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact iInf₂_le x hx
  · exact le_iInf₂ fun x hx ↦ sInf_le ⟨x, hx, rfl⟩

private lemma sSup_image_unitInterval (S : Set X) (ψ : X → unitInterval) :
    (⨆ x ∈ S, ψ x) = sSup (ψ '' S) := by
  apply le_antisymm
  · exact iSup₂_le fun x hx ↦ le_sSup ⟨x, hx, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_iSup₂ (f := fun y _ ↦ ψ y) x hx

private lemma iSup_mul_unitInterval (S : Set X) (φ : X → unitInterval) (v : unitInterval) :
    (⨆ x ∈ S, φ x) * v = ⨆ x ∈ S, φ x * v := by
  conv_lhs => rw [sSup_image_unitInterval, unitInterval.sSup_mul]
  apply le_antisymm
  · exact iSup₂_le fun _ ⟨x, hx, h⟩ ↦ h ▸ le_iSup₂ (f := fun y _ ↦ φ y * v) x hx
  · exact iSup₂_le fun x hx ↦ le_iSup₂ (f := fun a _ ↦ a * v) (φ x) ⟨x, hx, rfl⟩

private lemma iInf_mul_unitInterval {S : Set X} (hS : S.Nonempty) (φ : X → unitInterval)
    (v : unitInterval) : (⨅ x ∈ S, φ x) * v = ⨅ x ∈ S, φ x * v := by
  rw [sInf_image_unitInterval, unitInterval.sInf_mul (hS.image _), sInf_image_unitInterval]
  apply le_antisymm
  · exact le_iInf₂ fun x hx ↦ sInf_le ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact iInf₂_le x hx

private lemma iSup_res_unitInterval {S : Set X} (hS : S.Nonempty) (φ : X → unitInterval)
    (v : unitInterval) : res (⨆ x ∈ S, φ x) v = ⨆ x ∈ S, res (φ x) v := by
  conv_lhs => rw [sSup_image_unitInterval, unitInterval.sSup_res (hS.image _)]
  apply le_antisymm
  · exact iSup₂_le fun _ ⟨x, hx, h⟩ ↦ h ▸ le_iSup₂ (f := fun y _ ↦ res (φ y) v) x hx
  · exact iSup₂_le fun x hx ↦ le_iSup₂ (f := fun a _ ↦ res a v) (φ x) ⟨x, hx, rfl⟩

private lemma iInf_res_unitInterval (S : Set X) (φ : X → unitInterval) (v : unitInterval) :
    res (⨅ x ∈ S, φ x) v = ⨅ x ∈ S, res (φ x) v := by
  rw [sInf_image_unitInterval, unitInterval.sInf_res, sInf_image_unitInterval]
  apply le_antisymm
  · exact le_iInf₂ fun x hx ↦ sInf_le ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact iInf₂_le x hx

/-- Right multiplication by a constant commutes with `unitLimsup`. -/
theorem unitLimsup_mul (F : Filter X) (φ : X → unitInterval) (v : unitInterval) :
    unitLimsup F φ * v = unitLimsup F (fun x ↦ φ x * v) := by
  have hFne : (F.sets : Set (Set X)).Nonempty := ⟨Set.univ, Filter.univ_mem⟩
  have h1 : unitLimsup F φ = sInf ((fun s ↦ ⨆ x ∈ s, φ x) '' F.sets) := by
    rw [unitLimsup_def]
    exact le_antisymm (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ iInf₂_le s hs)
      (le_iInf₂ fun s hs ↦ sInf_le ⟨s, hs, rfl⟩)
  have h2 : unitLimsup F (fun x ↦ φ x * v) =
      sInf ((fun s ↦ ⨆ x ∈ s, φ x * v) '' F.sets) := by
    rw [unitLimsup_def]
    exact le_antisymm (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ iInf₂_le s hs)
      (le_iInf₂ fun s hs ↦ sInf_le ⟨s, hs, rfl⟩)
  rw [h1, unitInterval.sInf_mul (hFne.image _), h2]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (iInf₂_le (⨆ x ∈ s, φ x) ⟨s, hs, rfl⟩).trans (iSup_mul_unitInterval s φ v).le
  · refine le_iInf₂ (f := fun (a : unitInterval)
        (_ : a ∈ (fun s ↦ ⨆ x ∈ s, φ x) '' F.sets) ↦ a * v) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [iSup_mul_unitInterval]
    exact sInf_le ⟨s, hs, rfl⟩

/-- Right multiplication by a constant commutes with `unitLiminf` on proper filters. -/
theorem unitLiminf_mul (F : Filter X) [F.NeBot] (φ : X → unitInterval) (v : unitInterval) :
    unitLiminf F φ * v = unitLiminf F (fun x ↦ φ x * v) := by
  have h1 : unitLiminf F φ = sSup ((fun s ↦ ⨅ x ∈ s, φ x) '' F.sets) := by
    rw [unitLiminf_def]
    exact le_antisymm (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
      (sSup_le fun _ ⟨s, hs, h⟩ ↦ h ▸ le_iSup₂ (f := fun t _ ↦ ⨅ x ∈ t, φ x) s hs)
  have h2 : unitLiminf F (fun x ↦ φ x * v) =
      sSup ((fun s ↦ ⨅ x ∈ s, φ x * v) '' F.sets) := by
    rw [unitLiminf_def]
    exact le_antisymm (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
      (sSup_le fun _ ⟨s, hs, h⟩ ↦ h ▸ le_iSup₂ (f := fun t _ ↦ ⨅ x ∈ t, φ x * v) s hs)
  rw [h1, unitInterval.sSup_mul, h2]
  apply le_antisymm
  · refine iSup₂_le (f := fun (a : unitInterval)
        (_ : a ∈ (fun s ↦ ⨅ x ∈ s, φ x) '' F.sets) ↦ a * v) ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [iInf_mul_unitInterval (‹F.NeBot›.nonempty_of_mem hs)]
    exact le_sSup ⟨s, hs, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [← iInf_mul_unitInterval (‹F.NeBot›.nonempty_of_mem hs)]
    exact le_iSup₂ (f := fun a _ ↦ a * v) (⨅ x ∈ s, φ x) ⟨s, hs, rfl⟩

/-- Residuation by a constant in the denominator commutes with `unitLimsup` on proper filters. -/
theorem unitLimsup_res (F : Filter X) [F.NeBot] (φ : X → unitInterval) (v : unitInterval) :
    res (unitLimsup F φ) v = unitLimsup F (fun x ↦ res (φ x) v) := by
  have h1 : unitLimsup F φ = sInf ((fun s ↦ ⨆ x ∈ s, φ x) '' F.sets) := by
    rw [unitLimsup_def]
    exact le_antisymm (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ iInf₂_le s hs)
      (le_iInf₂ fun s hs ↦ sInf_le ⟨s, hs, rfl⟩)
  have h2 : unitLimsup F (fun x ↦ res (φ x) v) =
      sInf ((fun s ↦ ⨆ x ∈ s, res (φ x) v) '' F.sets) := by
    rw [unitLimsup_def]
    exact le_antisymm (le_sInf fun _ ⟨s, hs, h⟩ ↦ h ▸ iInf₂_le s hs)
      (le_iInf₂ fun s hs ↦ sInf_le ⟨s, hs, rfl⟩)
  rw [h1, unitInterval.sInf_res, h2]
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (iInf₂_le (⨆ x ∈ s, φ x) ⟨s, hs, rfl⟩).trans
      (iSup_res_unitInterval (‹F.NeBot›.nonempty_of_mem hs) φ v).le
  · refine le_iInf₂ (f := fun (a : unitInterval)
        (_ : a ∈ (fun s ↦ ⨆ x ∈ s, φ x) '' F.sets) ↦ res a v) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [iSup_res_unitInterval (‹F.NeBot›.nonempty_of_mem hs)]
    exact sInf_le ⟨s, hs, rfl⟩

/-- Residuation by a constant in the denominator commutes with `unitLiminf`. -/
theorem unitLiminf_res (F : Filter X) (φ : X → unitInterval) (v : unitInterval) :
    res (unitLiminf F φ) v = unitLiminf F (fun x ↦ res (φ x) v) := by
  have hFne : (F.sets : Set (Set X)).Nonempty := ⟨Set.univ, Filter.univ_mem⟩
  have h1 : unitLiminf F φ = sSup ((fun s ↦ ⨅ x ∈ s, φ x) '' F.sets) := by
    rw [unitLiminf_def]
    exact le_antisymm (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
      (sSup_le fun _ ⟨s, hs, h⟩ ↦ h ▸ le_iSup₂ (f := fun t _ ↦ ⨅ x ∈ t, φ x) s hs)
  have h2 : unitLiminf F (fun x ↦ res (φ x) v) =
      sSup ((fun s ↦ ⨅ x ∈ s, res (φ x) v) '' F.sets) := by
    rw [unitLiminf_def]
    exact le_antisymm (iSup₂_le fun s hs ↦ le_sSup ⟨s, hs, rfl⟩)
      (sSup_le fun _ ⟨s, hs, h⟩ ↦ h ▸ le_iSup₂ (f := fun t _ ↦ ⨅ x ∈ t, res (φ x) v) s hs)
  rw [h1, unitInterval.sSup_res (hFne.image _), h2]
  apply le_antisymm
  · refine iSup₂_le (f := fun (a : unitInterval)
        (_ : a ∈ (fun s ↦ ⨅ x ∈ s, φ x) '' F.sets) ↦ res a v) ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [iInf_res_unitInterval]
    exact le_sSup ⟨s, hs, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [← iInf_res_unitInterval]
    exact le_iSup₂ (f := fun a _ ↦ res a v) (⨅ x ∈ s, φ x) ⟨s, hs, rfl⟩

/-- `unitLimsup` distributes over binary pointwise suprema of functions into `unitInterval`. -/
theorem unitLimsup_sup (F : Filter X) (f g : X → unitInterval) :
    unitLimsup F (f ⊔ g) = unitLimsup F f ⊔ unitLimsup F g := by
  apply le_antisymm
  · rw [← not_lt]
    intro hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
    let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
      hr2.le.trans (unitInterval.le_one _)⟩
    have hf : unitLimsup F f < rI := lt_of_le_of_lt le_sup_left (Subtype.coe_lt_coe.mp hr1)
    have hg : unitLimsup F g < rI := lt_of_le_of_lt le_sup_right (Subtype.coe_lt_coe.mp hr1)
    rw [unitLimsup_def] at hf hg
    obtain ⟨s₁, hs₁_raw⟩ := iInf_lt_iff.mp hf
    obtain ⟨hs₁, hrs₁⟩ := iInf_lt_iff.mp hs₁_raw
    obtain ⟨s₂, hs₂_raw⟩ := iInf_lt_iff.mp hg
    obtain ⟨hs₂, hrs₂⟩ := iInf_lt_iff.mp hs₂_raw
    have hs : s₁ ∩ s₂ ∈ F := F.inter_mem hs₁ hs₂
    have hle_sup : ⨆ x ∈ s₁ ∩ s₂, (f ⊔ g) x ≤ rI := by
      refine iSup₂_le fun x hx ↦ ?_
      exact sup_le ((le_iSup₂ (f := fun y _ ↦ f y) x hx.1).trans hrs₁.le)
        ((le_iSup₂ (f := fun y _ ↦ g y) x hx.2).trans hrs₂.le)
    have hlim_le : unitLimsup F (f ⊔ g) ≤ rI :=
      (iInf₂_le (s₁ ∩ s₂) hs).trans hle_sup
    exact not_lt_of_ge (Subtype.coe_le_coe.mpr hlim_le) hr2
  · exact sup_le (unitLimsup_mono_fun F le_sup_left) (unitLimsup_mono_fun F le_sup_right)

end Filter

end FilterUnitLimits

section UnitIntervalIndicators

namespace Topology.ConvergenceApproachSpace

/-- Indicator function `θ_A : X → unitInterval` taking `1` on `A` and `0` outside `A`. -/
noncomputable def theta {X : Type*} (A : Set X) (x : X) : unitInterval := by
  classical
  exact if x ∈ A then 1 else 0

/-- Definitional unfolding of `theta`. -/
lemma theta_def {X : Type*} (A : Set X) (x : X) :
    theta A x = @ite unitInterval (x ∈ A) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
lemma theta_apply_mem {X : Type*} {A : Set X} {x : X} (hx : x ∈ A) : theta A x = 1 :=
  (theta_def A x).trans (ite_eq_left hx)

@[simp, grind =]
lemma theta_apply_notMem {X : Type*} {A : Set X} {x : X} (hx : x ∉ A) : theta A x = 0 :=
  (theta_def A x).trans (ite_eq_right hx)

@[simp]
lemma theta_empty {X : Type*} : theta (∅ : Set X) = ⊥ := by
  funext x
  rw [theta_apply_notMem (Set.notMem_empty x), Pi.bot_apply]
  rfl

@[simp]
lemma theta_univ {X : Type*} : theta (Set.univ : Set X) = ⊤ := by
  funext x
  rw [theta_apply_mem (Set.mem_univ x), Pi.top_apply]
  rfl

/-- `theta` preserves binary intersections as pointwise infima. -/
lemma theta_inter {X : Type*} (A B : Set X) : theta (A ∩ B) = theta A ⊓ theta B := by
  funext x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

/-- Order embedding property of `theta`. -/
@[simp]
lemma theta_le_theta_iff {X : Type*} {A B : Set X} : theta A ≤ theta B ↔ A ⊆ B := by
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · by_contra hnx
    have hle := h x
    rw [theta_apply_mem hx, theta_apply_notMem hnx] at hle
    exact absurd hle (not_le_of_gt zero_lt_one)
  · by_cases hx : x ∈ A
    · rw [theta_apply_mem hx, theta_apply_mem (h hx)]
    · rw [theta_apply_notMem hx]
      exact bot_le

/-- Equality criterion for indicator functions `theta`. -/
@[simp]
lemma theta_inj {X : Type*} {A B : Set X} : theta A = theta B ↔ A = B := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff, theta_le_theta_iff, theta_le_theta_iff]

/-- Injectivity of `theta : Set X → X → unitInterval`. -/
lemma theta_injective {X : Type*} : Function.Injective (@theta X) :=
  fun _ _ h ↦ theta_inj.mp h

/-- Indicator of a nonempty subset is nonzero in `X → unitInterval`. -/
lemma theta_ne_bot {X : Type*} {A : Set X} (hA : A.Nonempty) : theta A ≠ ⊥ := by
  intro h
  obtain ⟨x, hx⟩ := hA
  have hx1 := congrFun h x
  rw [theta_apply_mem hx, Pi.bot_apply] at hx1
  exact one_ne_zero hx1

/-- Double pseudocomplement in the frame `X → unitInterval` equals the indicator of `{0 < f}`. -/
lemma compl_compl_fun_unitInterval {X : Type*} (f : X → unitInterval) :
    fᶜᶜ = theta {x : X | 0 < f x} := by
  funext x
  rw [Pi.compl_apply, Pi.compl_apply, unitInterval.compl_compl_eq_ite]
  by_cases hx : 0 < f x
  · have hmem : x ∈ {y : X | 0 < f y} := hx
    rw [ite_eq_left hx, theta_apply_mem hmem]
  · have hnot : x ∉ {y : X | 0 < f y} := hx
    rw [ite_eq_right hx, theta_apply_notMem hnot]

/-- Indicator functions `theta A` are double-complement regular in `X → unitInterval`. -/
@[simp]
lemma theta_compl_compl {X : Type*} (A : Set X) : (theta A)ᶜᶜ = theta A := by
  rw [compl_compl_fun_unitInterval]
  congr 1
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

end Topology.ConvergenceApproachSpace

end UnitIntervalIndicators
