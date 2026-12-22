module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Defs

/-!
# Maximal Quasilinear Evolution Flow, Blow-Up Alternative, and Global Continuous Dependence

This module develops the global maximal-flow continuation machinery for Kato's autonomous
quasilinear evolution problem
$$
  \frac{d}{dt}(\iota u)(t) + A_Y(u(t))\,u(t) = \iota(f(u(t))), \qquad u(0) = u_0,
$$
building on `PaperLib.Analysis.PDE.QuasilinearEvolution.Defs`. All declarations in this module
are proved under standard Lean axioms.

## Main declarations

* `PaperLib.QuasilinearEvolution.isQuasilinearSolutionOn_shift`: forward time-shift invariance of
  quasilinear solutions.
* `PaperLib.QuasilinearEvolution.isQuasilinearSolutionOn_glue`: pasting two quasilinear solutions at
  an interior time `t₀ ∈ lifespanIco T₁`.
* `PaperLib.QuasilinearEvolution.katoMaxTime`, `PaperLib.QuasilinearEvolution.katoMaxTime_def`,
  `PaperLib.QuasilinearEvolution.le_katoMaxTime`: maximal forward lifespan as the supremum of all
  local solution horizons starting at `u₀`.
* `PaperLib.QuasilinearEvolution.katoMaxSol`, `PaperLib.QuasilinearEvolution.katoMaxSol_of_notMem`,
  `PaperLib.QuasilinearEvolution.eqOn_katoMaxSol_of_isQuasilinearSolutionOn`: canonical maximal
  trajectory agreeing with every local solution on its lifespan.
* `PaperLib.QuasilinearEvolution.isQuasilinearSolutionOn_katoMaxSol`: existence and classical
  solution property of `katoMaxSol` on `lifespanIco (katoMaxTime ι A_Y f u₀)`.
* `PaperLib.QuasilinearEvolution.kato_global_flow_of_local_wellposed`: upgrades uniform-on-balls
  local well-posedness and local continuous dependence to a maximal flow satisfying the `Y`-norm
  blow-up alternative and finite-step global continuous dependence in $C([0, T']; Y) \cap C^1([0,
  T']; X)$.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal
open Filter Set

open QuasilinearEvolution

namespace PaperLib.QuasilinearEvolution

open TauCeti.Semigroups

/-! ### 1. Time-shift invariance and gluing of quasilinear solutions -/

section ShiftAndGlue

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Shifting a quasilinear solution `u` on `lifespanIco T` forward by `t₀ ≥ 0` with
`ENNReal.ofReal t₀ < T` yields a quasilinear solution starting at `u t₀` on any horizon `T'`
satisfying `ENNReal.ofReal t₀ + T' ≤ T`. -/
theorem isQuasilinearSolutionOn_shift
    {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y}
    (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (_ht₀T : ENNReal.ofReal t₀ < T)
    {T' : ℝ≥0∞} (hT' : ENNReal.ofReal t₀ + T' ≤ T) :
    IsQuasilinearSolutionOn ι A_Y f (u t₀) T' (fun s ↦ u (t₀ + s)) := by
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (lifespanIco T') (lifespanIco T) := by
    intro s hs
    rw [mem_lifespanIco] at hs ⊢
    refine ⟨add_nonneg ht₀ hs.1, ?_⟩
    rw [ENNReal.ofReal_add ht₀ hs.1]
    exact ((ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mpr hs.2).trans_le hT'
  rw [isQuasilinearSolutionOn_iff]
  refine ⟨by simp only [add_zero],
    hu.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps,
    fun s hs ↦ ?_⟩
  have hderiv : HasDerivWithinAt (ι ∘ u)
      (-(A_Y (u (t₀ + s)) (u (t₀ + s))) + ι (f (u (t₀ + s)))) (lifespanIco T) (t₀ + s) :=
    hu.hasDerivWithinAt (hmaps hs)
  have hshift : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (lifespanIco T') s := by
    simpa only [zero_add] using ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
  simpa only [Function.comp_def, one_smul] using hderiv.scomp s hshift hmaps

/-- Gluing a quasilinear solution `u` on `lifespanIco T₁` up to `t₀ ∈ lifespanIco T₁` with a
quasilinear solution `v` starting at `u t₀` on `lifespanIco T₂` (`0 < T₂`) yields a quasilinear
solution starting at `u₀` on `lifespanIco (ENNReal.ofReal t₀ + T₂)`. -/
theorem isQuasilinearSolutionOn_glue
    {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T₁ T₂ : ℝ≥0∞} {u v : ℝ → Y}
    (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T₁ u)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T₁ : ENNReal.ofReal t₀ < T₁)
    (hv : IsQuasilinearSolutionOn ι A_Y f (u t₀) T₂ v) (hT₂ : 0 < T₂) :
    IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal t₀ + T₂)
      (fun t ↦ if t ≤ t₀ then u t else v (t - t₀)) := by
  let T : ℝ≥0∞ := ENNReal.ofReal t₀ + T₂
  let w : ℝ → Y := fun t ↦ if t ≤ t₀ then u t else v (t - t₀)
  have hw_le : ∀ {t : ℝ}, t ≤ t₀ → w t = u t :=
    fun hle ↦ ite_eq_left_iff.mpr fun h ↦ absurd hle h
  have hw_ge : ∀ {t : ℝ}, t₀ ≤ t → w t = v (t - t₀) := fun {t} hge ↦ by
    rcases hge.eq_or_lt with rfl | hlt
    · simp only [w, le_rfl, ↓reduceIte, sub_self, hv.apply_zero]
    · simp only [w, not_le.mpr hlt, ↓reduceIte]
  have hmem_left : ∀ {t : ℝ}, t ∈ lifespanIco T → t ≤ t₀ → t ∈ lifespanIco T₁ :=
    fun ht hle ↦ ⟨ht.1, (ENNReal.ofReal_le_ofReal hle).trans_lt ht₀T₁⟩
  have hmem_right : ∀ {t : ℝ}, t ∈ lifespanIco T → t₀ ≤ t → t - t₀ ∈ lifespanIco T₂ := by
    intro t ht hge
    refine ⟨sub_nonneg.mpr hge, ?_⟩
    have hsum : ENNReal.ofReal t₀ + ENNReal.ofReal (t - t₀) < ENNReal.ofReal t₀ + T₂ := by
      rw [← ENNReal.ofReal_add ht₀ (sub_nonneg.mpr hge), add_sub_cancel]
      exact ht.2
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hsum
  have hw_cont : ContinuousOn w (lifespanIco T) := by
    intro t ht
    have hleft_cont : t ≤ t₀ → ContinuousWithinAt w (lifespanIco T ∩ Iic t₀) t := by
      intro hle
      have hsub : lifespanIco T ∩ Iic t₀ ⊆ lifespanIco T₁ := fun _ hs ↦ hmem_left hs.1 hs.2
      have hcu : ContinuousWithinAt u (lifespanIco T ∩ Iic t₀) t :=
        (hu.continuousOn.continuousWithinAt (hmem_left ht hle)).mono hsub
      exact hcu.congr (fun _ hs ↦ hw_le hs.2) (hw_le hle)
    have hright_cont : t₀ ≤ t → ContinuousWithinAt w (lifespanIco T ∩ Ici t₀) t := by
      intro hge
      have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (lifespanIco T ∩ Ici t₀) (lifespanIco T₂) :=
        fun _ hs ↦ hmem_right hs.1 hs.2
      have hcv_on : ContinuousOn (fun s : ℝ ↦ v (s - t₀)) (lifespanIco T ∩ Ici t₀) :=
        hv.continuousOn.comp (continuous_sub_right t₀).continuousOn hmaps
      exact (hcv_on.continuousWithinAt ⟨ht, hge⟩).congr (fun _ hs ↦ hw_ge hs.2) (hw_ge hge)
    rcases lt_trichotomy t t₀ with hlt | heq | hgt
    · have hsub : lifespanIco T ∩ Iio t₀ ⊆ lifespanIco T ∩ Iic t₀ :=
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      exact (continuousWithinAt_inter (Iio_mem_nhds hlt)).mp ((hleft_cont hlt.le).mono hsub)
    · subst t
      have hunion : (lifespanIco T ∩ Iic t₀) ∪ (lifespanIco T ∩ Ici t₀) = lifespanIco T := by
        ext s
        simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun h ↦ (le_total s t₀).imp (fun hle ↦ ⟨h, hle⟩) (fun hge ↦ ⟨h, hge⟩)⟩
      rw [← hunion]
      exact (hleft_cont le_rfl).union (hright_cont le_rfl)
    · have hsub : lifespanIco T ∩ Ioi t₀ ⊆ lifespanIco T ∩ Ici t₀ :=
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      exact (continuousWithinAt_inter (Ioi_mem_nhds hgt)).mp ((hright_cont hgt.le).mono hsub)
  refine ⟨by change w 0 = u₀; rw [hw_le ht₀, hu.apply_zero], hw_cont, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · have ht₁ : t ∈ lifespanIco T₁ := hmem_left ht hlt.le
    have hsub : lifespanIco T ∩ Iio t₀ ⊆ lifespanIco T₁ := fun _ hs ↦ hmem_left hs.1 hs.2.le
    have hd := (hu.hasDerivWithinAt ht₁).mono hsub
    have hd_w : HasDerivWithinAt (ι ∘ w) (-(A_Y (w t) (w t)) + ι (f (w t)))
        (lifespanIco T ∩ Iio t₀) t := by
      rw [hw_le hlt.le]
      exact hd.congr (fun _ hs ↦ congrArg ι (hw_le hs.2.le)) (congrArg ι (hw_le hlt.le))
    exact (hasDerivWithinAt_inter (Iio_mem_nhds hlt)).mp hd_w
  · subst t
    rcases ht₀.eq_or_lt with ht₀_eq | ht₀_pos
    · subst t₀
      have hmaps : MapsTo (fun s : ℝ ↦ s - 0) (lifespanIco T) (lifespanIco T₂) :=
        fun s hs ↦ hmem_right hs hs.1
      have hshift : HasDerivWithinAt (fun s : ℝ ↦ s - 0) 1 (lifespanIco T) 0 :=
        ((hasDerivAt_id 0).sub_const 0).hasDerivWithinAt
      have hd := (hv.hasDerivWithinAt (zero_mem_lifespanIco.mpr hT₂)).scomp_of_eq 0 hshift hmaps
        (sub_zero 0).symm
      have heq_0 : w 0 = v 0 := by simpa only [sub_zero] using hw_ge le_rfl
      have hpt : (ι ∘ w) 0 = ((ι ∘ v) ∘ fun s : ℝ ↦ s - 0) 0 := by
        simpa only [Function.comp_def, sub_zero] using congrArg ι heq_0
      change HasDerivWithinAt (ι ∘ w) (-(A_Y (w 0) (w 0)) + ι (f (w 0))) (lifespanIco T) 0
      rw [heq_0]
      simpa only [Function.comp_def, one_smul] using
        hd.congr (fun s hs ↦ congrArg ι (hw_ge hs.1)) hpt
    · let D : X := -(A_Y (u t₀) (u t₀)) + ι (f (u t₀))
      have hd_left : HasDerivWithinAt (ι ∘ w) D (Iic t₀) t₀ := by
        have hd_u : HasDerivWithinAt (ι ∘ u) D (Iic t₀) t₀ :=
          (hu.hasDerivAt ht₀_pos ht₀T₁).hasDerivWithinAt
        exact hd_u.congr (fun _ hs ↦ congrArg ι (hw_le hs)) (congrArg ι (hw_le le_rfl))
      have hd_right : HasDerivWithinAt (ι ∘ w) D (Ici t₀) t₀ := by
        obtain ⟨b, _, hb_pos_enn, hb_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT₂
        have hb_pos : 0 < b := by
          by_contra hle
          push Not at hle
          rw [ENNReal.ofReal_of_nonpos hle] at hb_pos_enn
          exact not_lt_zero hb_pos_enn
        have hdv0 : HasDerivWithinAt (ι ∘ v) D (Ici 0) 0 := by
          simpa only [D, hv.apply_zero] using hv.hasDerivWithinAt_Ici le_rfl hb_pos hb_lt
        have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Ici t₀) (Ici 0) :=
          fun _ hs ↦ sub_nonneg.mpr hs
        have hshift : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) 1 (Ici t₀) t₀ :=
          ((hasDerivAt_id t₀).sub_const t₀).hasDerivWithinAt
        have hcomp := hdv0.scomp_of_eq t₀ hshift hmaps (sub_self t₀).symm
        simp only [one_smul] at hcomp
        exact hcomp.congr (fun _ hs ↦ congrArg ι (hw_ge hs)) (congrArg ι (hw_ge le_rfl))
      have hunion : Iic t₀ ∪ Ici t₀ = univ := Iic_union_Ici
      have hd_univ : HasDerivWithinAt (ι ∘ w) D univ t₀ := hunion ▸ hd_left.union hd_right
      have hd_fin : HasDerivWithinAt (ι ∘ w) D (lifespanIco T) t₀ := hd_univ.mono (subset_univ _)
      have hw0 : w t₀ = u t₀ := hw_le le_rfl
      change HasDerivWithinAt (ι ∘ w) (-(A_Y (w t₀) (w t₀)) + ι (f (w t₀))) (lifespanIco T) t₀
      rwa [hw0]
  · have ht₂ : t - t₀ ∈ lifespanIco T₂ := hmem_right ht hgt.le
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (lifespanIco T ∩ Ioi t₀) (lifespanIco T₂) :=
      fun _ hs ↦ hmem_right hs.1 hs.2.le
    have hshift : HasDerivWithinAt (fun s : ℝ ↦ s - t₀) 1 (lifespanIco T ∩ Ioi t₀) t :=
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
    have hd := (hv.hasDerivWithinAt ht₂).scomp t hshift hmaps
    have hd_w : HasDerivWithinAt (ι ∘ w) (-(A_Y (w t) (w t)) + ι (f (w t)))
        (lifespanIco T ∩ Ioi t₀) t := by
      rw [hw_ge hgt.le]
      simpa only [Function.comp_def, one_smul] using
        hd.congr (fun _ hs ↦ congrArg ι (hw_ge hs.2.le)) (congrArg ι (hw_ge hgt.le))
    exact (hasDerivWithinAt_inter (Ioi_mem_nhds hgt)).mp hd_w

end ShiftAndGlue

/-! ### 2. Maximal lifespan `katoMaxTime` and glued flow `katoMaxSol` -/

section MaximalLifespan

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The maximal forward lifespan `katoMaxTime ι A_Y f u₀ : ℝ≥0∞` is the supremum of all
horizons `T` for which the quasilinear Cauchy problem starting at `u₀` admits a classical solution
on `lifespanIco T`. -/
def katoMaxTime (ι : Y →L[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (f : Y → Y) (u₀ : Y) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ T u}

/-- Definitional unfolding of `katoMaxTime`. -/
lemma katoMaxTime_def (ι : Y →L[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (f : Y → Y) (u₀ : Y) :
    katoMaxTime ι A_Y f u₀ =
      sSup {T : ℝ≥0∞ | ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ T u} := by
  unfold katoMaxTime; rfl

/-- Every horizon `T` admitting a quasilinear solution starting at `u₀` satisfies
`T ≤ katoMaxTime ι A_Y f u₀`. -/
theorem le_katoMaxTime {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u) :
    T ≤ katoMaxTime ι A_Y f u₀ := by
  rw [katoMaxTime_def]
  exact le_sSup ⟨u, hu⟩

private lemma exists_solution_of_mem_lifespanIco_katoMaxTime
    {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y} {u₀ : Y} {t : ℝ}
    (ht : t ∈ lifespanIco (katoMaxTime ι A_Y f u₀)) :
    ∃ (T : ℝ≥0∞) (u : ℝ → Y),
      ENNReal.ofReal t < T ∧ IsQuasilinearSolutionOn ι A_Y f u₀ T u := by
  have hlt : ENNReal.ofReal t <
      sSup {T : ℝ≥0∞ | ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ T u} := ht.2
  obtain ⟨T, ⟨u, hu⟩, htT⟩ := lt_sSup_iff.mp hlt
  exact ⟨T, u, htT, hu⟩

/-- The canonical maximal quasilinear trajectory `katoMaxSol ι A_Y f u₀ : ℝ → Y`, defined for
each `t ∈ lifespanIco (katoMaxTime ι A_Y f u₀)` by evaluating a witnessing local solution on
`lifespanIco T` with `ENNReal.ofReal t < T`, and `0` elsewhere. -/
def katoMaxSol (ι : Y →L[ℝ] X) (A_Y : Y → Y →L[ℝ] X) (f : Y → Y) (u₀ : Y) (t : ℝ) : Y :=
  @dite Y (t ∈ lifespanIco (katoMaxTime ι A_Y f u₀)) (Classical.propDecidable _)
    (fun ht ↦ (exists_solution_of_mem_lifespanIco_katoMaxTime ht).choose_spec.choose t)
    (fun _ ↦ 0)

/-- Outside `lifespanIco (katoMaxTime ι A_Y f u₀)`, `katoMaxSol` takes the default value `0`. -/
lemma katoMaxSol_of_notMem {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    {u₀ : Y} {t : ℝ} (ht : t ∉ lifespanIco (katoMaxTime ι A_Y f u₀)) :
    katoMaxSol ι A_Y f u₀ t = 0 := by
  rw [katoMaxSol]
  split_ifs
  rfl

end MaximalLifespan

section MaximalSolutionHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every local quasilinear solution `u` on `lifespanIco T` agrees with `katoMaxSol ι A_Y f u₀`
throughout `lifespanIco T`. -/
theorem eqOn_katoMaxSol_of_isQuasilinearSolutionOn
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA4 : IsBiscaleLipschitz ι f)
    {u₀ : Y} {T : ℝ≥0∞} {u : ℝ → Y} (hu : IsQuasilinearSolutionOn ι A_Y f u₀ T u) :
    EqOn u (katoMaxSol ι A_Y f u₀) (lifespanIco T) := by
  intro t ht
  have ht_max : t ∈ lifespanIco (katoMaxTime ι A_Y f u₀) :=
    lifespanIco_mono (le_katoMaxTime hu) ht
  rw [katoMaxSol]
  split_ifs
  let hEx := exists_solution_of_mem_lifespanIco_katoMaxTime ht_max
  have hspec := hEx.choose_spec.choose_spec
  have heq := eqOn_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hu hspec.2
  exact heq (by rw [lifespanIco_inf]; exact ⟨ht, ⟨ht.1, hspec.1⟩⟩)

private lemma exists_local_subsolution_nhd
    {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y} {u₀ : Y} {t : ℝ}
    (ht : t ∈ lifespanIco (katoMaxTime ι A_Y f u₀)) :
    ∃ (T : ℝ≥0∞) (u : ℝ → Y) (b : ℝ),
      t < b ∧
      IsQuasilinearSolutionOn ι A_Y f u₀ T u ∧
      t ∈ lifespanIco T ∧
      lifespanIco (katoMaxTime ι A_Y f u₀) ∩ Iio b ⊆ lifespanIco T := by
  obtain ⟨T, u, htT, hu⟩ := exists_solution_of_mem_lifespanIco_katoMaxTime ht
  obtain ⟨b, _, htb_enn, hbT⟩ := ENNReal.lt_iff_exists_real_btwn.mp htT
  have htb : t < b := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) htb_enn
  refine ⟨T, u, b, htb, hu, ⟨ht.1, htT⟩, fun s hs ↦ ?_⟩
  exact ⟨hs.1.1, (ENNReal.ofReal_le_ofReal hs.2.le).trans_lt hbT⟩

/-- Given local existence for every initial datum `u₀ : Y`, the maximal lifespan
`katoMaxTime ι A_Y f u₀` is strictly positive and `katoMaxSol ι A_Y f u₀` is a classical
quasilinear solution on `lifespanIco (katoMaxTime ι A_Y f u₀)`. -/
theorem isQuasilinearSolutionOn_katoMaxSol
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A)
    (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA4 : IsBiscaleLipschitz ι f)
    (hex : ∀ u₀ : Y, ∃ T > 0, ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ T u)
    (u₀ : Y) :
    0 < katoMaxTime ι A_Y f u₀ ∧
      IsQuasilinearSolutionOn ι A_Y f u₀ (katoMaxTime ι A_Y f u₀) (katoMaxSol ι A_Y f u₀) := by
  obtain ⟨T₀, hT₀_pos, u, hu⟩ := hex u₀
  have hmax_pos : 0 < katoMaxTime ι A_Y f u₀ := hT₀_pos.trans_le (le_katoMaxTime hu)
  refine ⟨hmax_pos, ?_⟩
  rw [isQuasilinearSolutionOn_iff]
  have hzero : katoMaxSol ι A_Y f u₀ 0 = u₀ := by
    have heq := eqOn_katoMaxSol_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hu
    rw [← heq (zero_mem_lifespanIco.mpr hT₀_pos), hu.apply_zero]
  refine ⟨hzero, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨T, u', b, htb, hu', htT, hsub⟩ := exists_local_subsolution_nhd ht
    have heq : EqOn (katoMaxSol ι A_Y f u₀) u' (lifespanIco T) :=
      (eqOn_katoMaxSol_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hu').symm
    have hc : ContinuousWithinAt (katoMaxSol ι A_Y f u₀) (lifespanIco T) t :=
      (hu'.continuousOn.continuousWithinAt htT).congr (fun _ hs ↦ heq hs) (heq htT)
    exact (continuousWithinAt_inter (Iio_mem_nhds htb)).mp (hc.mono hsub)
  · obtain ⟨T, u', b, htb, hu', htT, hsub⟩ := exists_local_subsolution_nhd ht
    have heq : EqOn (katoMaxSol ι A_Y f u₀) u' (lifespanIco T) :=
      (eqOn_katoMaxSol_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hu').symm
    have hd_u' := hu'.hasDerivWithinAt htT
    rw [← heq htT] at hd_u'
    have hd : HasDerivWithinAt (ι ∘ katoMaxSol ι A_Y f u₀)
        (-(A_Y (katoMaxSol ι A_Y f u₀ t) (katoMaxSol ι A_Y f u₀ t)) +
          ι (f (katoMaxSol ι A_Y f u₀ t))) (lifespanIco T) t :=
      hd_u'.congr (fun _ hs ↦ congrArg ι (heq hs)) (congrArg ι (heq htT))
    exact (hasDerivWithinAt_inter (Iio_mem_nhds htb)).mp (hd.mono hsub)

end MaximalSolutionHilbert

/-! ### 3. Blow-up alternative and finite-step global continuous dependence -/

section GlobalFlow

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma deriv_rhs_lipschitz_on_ball
    {ι : Y →L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA2 : IsRestrictedLipschitz ι A A_Y) (hA4 : IsBiscaleLipschitz ι f)
    {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ u v : Y, ‖u‖ ≤ R → ‖v‖ ≤ R →
      max ‖v - u‖ ‖(-(A_Y v v) + ι (f v)) - (-(A_Y u u) + ι (f u))‖ ≤ L * ‖v - u‖ := by
  obtain ⟨C₁, hC₁, hlipA⟩ := hA2.2 R hR
  obtain ⟨C₃, hC₃, hlipf⟩ := hA4.1 R hR
  let L_F : ℝ := (C₁ * ‖ι‖ * R + ‖A_Y 0‖) + C₁ * ‖ι‖ * R + C₃ * ‖ι‖
  refine ⟨max L_F 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun u v hu hv ↦ max_le ?_ ?_⟩
  · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
  · have hsplit : (-(A_Y v v) + ι (f v)) - (-(A_Y u u) + ι (f u)) =
        -(A_Y v (v - u)) - (A_Y v - A_Y u) u + (ι (f v) - ι (f u)) := by
      simp only [map_sub, sub_apply]; abel
    have hAv0 : ‖A_Y v - A_Y 0‖ ≤ C₁ * ‖ι‖ * R := by
      have h0 : ‖A_Y v - A_Y 0‖ ≤ C₁ * ‖ι v‖ := by
        simpa only [map_zero, sub_zero] using hlipA v 0 hv (by simp [hR.le])
      exact h0.trans ((mul_le_mul_of_nonneg_left
        ((ι.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg ι))) hC₁).trans_eq
        (by ring))
    have hAv : ‖A_Y v‖ ≤ C₁ * ‖ι‖ * R + ‖A_Y 0‖ :=
      ((sub_add_cancel (A_Y v) (A_Y 0) ▸ norm_add_le (A_Y v - A_Y 0) (A_Y 0))).trans
        (add_le_add hAv0 le_rfl)
    have h1 : ‖-(A_Y v (v - u))‖ ≤ (C₁ * ‖ι‖ * R + ‖A_Y 0‖) * ‖v - u‖ := by
      rw [norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hAv (norm_nonneg _))
    have h2 : ‖(A_Y v - A_Y u) u‖ ≤ C₁ * ‖ι‖ * R * ‖v - u‖ := by
      have hlip := (hlipA v u hv hu).trans_eq (by rw [← map_sub])
      have hlip' : ‖A_Y v - A_Y u‖ ≤ C₁ * ‖ι‖ * ‖v - u‖ :=
        hlip.trans ((mul_le_mul_of_nonneg_left (ι.le_opNorm _) hC₁).trans_eq (by ring))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul hlip' hu (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h3 : ‖ι (f v) - ι (f u)‖ ≤ C₃ * ‖ι‖ * ‖v - u‖ :=
      ((hlipf v u hv hu).trans_eq (by rw [← map_sub])).trans
        ((mul_le_mul_of_nonneg_left (ι.le_opNorm _) hC₃).trans_eq (by ring))
    have hsum : ‖(-(A_Y v v) + ι (f v)) - (-(A_Y u u) + ι (f u))‖ ≤ L_F * ‖v - u‖ := by
      rw [hsplit]
      have htri := (norm_add_le (-(A_Y v (v - u)) - (A_Y v - A_Y u) u) (ι (f v) - ι (f u))).trans
        (add_le_add (norm_sub_le (-(A_Y v (v - u))) ((A_Y v - A_Y u) u)) le_rfl)
      exact htri.trans (by dsimp [L_F]; linarith)
    exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private lemma exists_local_of_uniform_ball_exist {ι : Y →L[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hex : ∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : Y, ‖u₀‖ ≤ r →
      ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u) (w₀ : Y) :
    ∃ T > 0, ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f w₀ T u := by
  obtain ⟨τ, hτ, hloc⟩ := hex (max ‖w₀‖ 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  obtain ⟨u, hu⟩ := hloc w₀ (le_max_left _ _)
  exact ⟨ENNReal.ofReal τ, ENNReal.ofReal_pos.mpr hτ, u, hu⟩

private lemma katoMaxTime_blowup_of_local_wellposed
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A) (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA4 : IsBiscaleLipschitz ι f)
    (hex : ∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧ ∀ u₀ : Y, ‖u₀‖ ≤ r →
      ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u)
    {u₀ : Y} (hfin : katoMaxTime ι A_Y f u₀ < ⊤) (M : ℝ) :
    ∃ t : lifespanIco (katoMaxTime ι A_Y f u₀), M < ‖katoMaxSol ι A_Y f u₀ t.val‖ := by
  obtain ⟨hpos, hsol⟩ := isQuasilinearSolutionOn_katoMaxSol hι_inj hA1 hA2 hA4
    (exists_local_of_uniform_ball_exist hex) u₀
  by_contra hnot
  push Not at hnot
  let T₀ : ℝ := (katoMaxTime ι A_Y f u₀).toReal
  have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hT₀_eq : ENNReal.ofReal T₀ = katoMaxTime ι A_Y f u₀ := ENNReal.ofReal_toReal hfin.ne
  obtain ⟨τ, hτ, hloc⟩ := hex (max M 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  let t₀ : ℝ := max 0 (T₀ - τ / 2)
  have ht₀_nonneg : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < T₀ := max_lt hT₀_pos (by linarith)
  have ht₀_mem : t₀ ∈ lifespanIco (katoMaxTime ι A_Y f u₀) :=
    ⟨ht₀_nonneg, by rw [← hT₀_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr ht₀_lt⟩
  obtain ⟨v, hv⟩ := hloc (katoMaxSol ι A_Y f u₀ t₀) ((hnot ⟨t₀, ht₀_mem⟩).trans (le_max_left _ _))
  have hle := le_katoMaxTime (isQuasilinearSolutionOn_glue hsol ht₀_nonneg ht₀_mem.2 hv
    (ENNReal.ofReal_pos.mpr hτ))
  rw [← ENNReal.ofReal_add ht₀_nonneg hτ.le, ← hT₀_eq] at hle
  have ht₀τ_le : t₀ + τ ≤ T₀ := (ENNReal.ofReal_le_ofReal_iff hT₀_pos.le).mp hle
  linarith [le_max_right (0 : ℝ) (T₀ - τ / 2)]

private lemma kato_continuous_dependence_step_induction
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A) (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA4 : IsBiscaleLipschitz ι f)
    (hex_all : ∀ w₀ : Y, ∃ T > 0, ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f w₀ T u)
    {u₀ : Y} {T' T'' M R τ η : ℝ} (hT'0 : 0 ≤ T') (hT'T'' : T' < T'')
    (hT''_lt : ENNReal.ofReal T'' < katoMaxTime ι A_Y f u₀)
    (hM : ∀ t ∈ Icc 0 T', ‖katoMaxSol ι A_Y f u₀ t‖ ≤ M) (hMR : M + 1 ≤ R) (hτ : 0 < τ)
    (hloc_τ : ∀ w₀ : Y, ‖w₀‖ ≤ R → ∃ u : ℝ → Y,
      IsQuasilinearSolutionOn ι A_Y f w₀ (ENNReal.ofReal τ) u ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (v₀ : Y) (v : ℝ → Y), ‖v₀‖ ≤ R → ‖v₀ - w₀‖ < δ →
          IsQuasilinearSolutionOn ι A_Y f v₀ (ENNReal.ofReal τ) v → ∀ t ∈ Ico 0 τ, ‖v t - u t‖ < ε)
    (hη_pos : 0 < η) (k : ℕ) :
    ∀ ε_end : ℝ, 0 < ε_end → ∃ δ : ℝ, 0 < δ ∧ ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
      ENNReal.ofReal (min T' ((k : ℝ) * (τ / 2))) < katoMaxTime ι A_Y f v₀ ∧
      ‖katoMaxSol ι A_Y f v₀ (min T' ((k : ℝ) * (τ / 2))) -
        katoMaxSol ι A_Y f u₀ (min T' ((k : ℝ) * (τ / 2)))‖ < ε_end ∧
      ∀ t ∈ Icc 0 (min T' ((k : ℝ) * (τ / 2))),
        ‖katoMaxSol ι A_Y f v₀ t - katoMaxSol ι A_Y f u₀ t‖ < η := by
  let a : ℕ → ℝ := fun n ↦ min T' ((n : ℝ) * (τ / 2))
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n :=
    fun n ↦ le_min hT'0 (mul_nonneg n.cast_nonneg (half_pos hτ).le)
  have ha_le : ∀ n : ℕ, a n ≤ T' := fun n ↦ min_le_left _ _
  have hu_sol := (isQuasilinearSolutionOn_katoMaxSol hι_inj hA1 hA2 hA4 hex_all u₀).2
  induction k with
  | zero =>
    intro ε_end hε_end
    have ha0 : min T' (((0 : ℕ) : ℝ) * (τ / 2)) = 0 := by simp [hT'0]
    refine ⟨min ε_end η, lt_min hε_end hη_pos, fun v₀ hv₀ ↦ ?_⟩
    obtain ⟨hv_pos, hv_sol⟩ := isQuasilinearSolutionOn_katoMaxSol hι_inj hA1 hA2 hA4 hex_all v₀
    have hdiff0 : ‖katoMaxSol ι A_Y f v₀ 0 - katoMaxSol ι A_Y f u₀ 0‖ = ‖v₀ - u₀‖ := by
      rw [hv_sol.apply_zero, hu_sol.apply_zero]
    refine ⟨by simpa only [ha0, ENNReal.ofReal_zero] using hv_pos,
      by rw [ha0, hdiff0]; exact hv₀.trans_le (min_le_left _ _), fun t ht ↦ ?_⟩
    rw [ha0, Icc_self, mem_singleton_iff] at ht
    subst ht
    rw [hdiff0]
    exact hv₀.trans_le (min_le_right _ _)
  | succ k ih =>
    intro ε_end hε_end
    have ha_step : a (k + 1) = min T' (a k + τ / 2) := by
      dsimp only [a]; rw [Nat.cast_succ, add_mul, one_mul]
      rcases le_total ((k : ℝ) * (τ / 2)) T' with hkt | hkt
      · rw [min_eq_right hkt]
      · rw [min_eq_left hkt, min_eq_left (hkt.trans (le_add_of_nonneg_right (half_pos hτ).le)),
          min_eq_left (le_add_of_nonneg_right (half_pos hτ).le)]
    have ha_mono : a k ≤ a (k + 1) :=
      ha_step ▸ le_min (ha_le k) (le_add_of_nonneg_right (half_pos hτ).le)
    have ha_lt_tau : a (k + 1) < a k + τ := ha_step ▸ (min_le_right _ _).trans_lt (by linarith)
    have hw₀_norm : ‖katoMaxSol ι A_Y f u₀ (a k)‖ ≤ R :=
      (hM (a k) ⟨ha_nonneg k, ha_le k⟩).trans (by linarith)
    obtain ⟨u_loc, hu_loc, hcont_loc⟩ := hloc_τ (katoMaxSol ι A_Y f u₀ (a k)) hw₀_norm
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hcont_loc (min ε_end η) (lt_min hε_end hη_pos)
    obtain ⟨δ, hδ, ih_spec⟩ := ih (min δ₁ 1) (lt_min hδ₁ one_pos)
    refine ⟨δ, hδ, fun v₀ hv₀ ↦ ?_⟩
    obtain ⟨hv_ak_lt, hv_ak_err, hv_Icc⟩ := ih_spec v₀ hv₀
    have hv_sol := (isQuasilinearSolutionOn_katoMaxSol hι_inj hA1 hA2 hA4 hex_all v₀).2
    have hz₀_norm : ‖katoMaxSol ι A_Y f v₀ (a k)‖ ≤ R := by
      have htri := norm_le_norm_add_norm_sub' (katoMaxSol ι A_Y f v₀ (a k))
        (katoMaxSol ι A_Y f u₀ (a k))
      have h1 : ‖katoMaxSol ι A_Y f v₀ (a k) - katoMaxSol ι A_Y f u₀ (a k)‖ < 1 :=
        hv_ak_err.trans_le (min_le_right _ _)
      linarith [hM (a k) ⟨ha_nonneg k, ha_le k⟩]
    obtain ⟨z, hz, _⟩ := hloc_τ (katoMaxSol ι A_Y f v₀ (a k)) hz₀_norm
    have hz_err := hδ₁_spec (katoMaxSol ι A_Y f v₀ (a k)) z hz₀_norm
      (hv_ak_err.trans_le (min_le_left _ _)) hz
    have hglue := isQuasilinearSolutionOn_glue hv_sol (ha_nonneg k) hv_ak_lt hz
      (ENNReal.ofReal_pos.mpr hτ)
    have hglue_horizon : ENNReal.ofReal (a k + τ) ≤ katoMaxTime ι A_Y f v₀ := by
      rw [ENNReal.ofReal_add (ha_nonneg k) hτ.le]; exact le_katoMaxTime hglue
    have ha_next_lt : ENNReal.ofReal (a (k + 1)) < katoMaxTime ι A_Y f v₀ :=
      ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (ha_nonneg k) hτ)).mpr
        ha_lt_tau).trans_le hglue_horizon
    have hshift_u : IsQuasilinearSolutionOn ι A_Y f (katoMaxSol ι A_Y f u₀ (a k))
        (ENNReal.ofReal (T'' - a k)) (fun s ↦ katoMaxSol ι A_Y f u₀ (a k + s)) := by
      have hsum_le : ENNReal.ofReal (a k) + ENNReal.ofReal (T'' - a k) ≤
          katoMaxTime ι A_Y f u₀ := by
        rw [← ENNReal.ofReal_add (ha_nonneg k) (sub_nonneg.mpr ((ha_le k).trans hT'T''.le)),
          add_sub_cancel]
        exact hT''_lt.le
      exact isQuasilinearSolutionOn_shift hu_sol (ha_nonneg k)
        ((ENNReal.ofReal_le_ofReal ((ha_le k).trans hT'T''.le)).trans_lt hT''_lt) hsum_le
    have heq_u := eqOn_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hu_loc hshift_u
    have heq_v := eqOn_katoMaxSol_of_isQuasilinearSolutionOn hι_inj hA1 hA2 hA4 hglue
    have hsub_err : ∀ t ∈ Icc (a k) (a (k + 1)),
        ‖katoMaxSol ι A_Y f v₀ t - katoMaxSol ι A_Y f u₀ t‖ < min ε_end η := fun t ht ↦ by
      have hs0 : 0 ≤ t - a k := sub_nonneg.mpr ht.1
      have hstau : t - a k < τ := by linarith [ht.2, ha_lt_tau]
      have ht_glue : t ∈ lifespanIco (ENNReal.ofReal (a k) + ENNReal.ofReal τ) := by
        refine ⟨(ha_nonneg k).trans ht.1, ?_⟩
        rw [← ENNReal.ofReal_add (ha_nonneg k) hτ.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos (ha_nonneg k) hτ)).mpr
          (ht.2.trans_lt ha_lt_tau)
      have hv_eq : katoMaxSol ι A_Y f v₀ t = z (t - a k) := by
        rw [← heq_v ht_glue]
        rcases ht.1.eq_or_lt with rfl | hgt
        · simp only [le_rfl, ↓reduceIte, sub_self, hz.apply_zero]
        · simp only [not_le.mpr hgt, ↓reduceIte]
      have hs_min : t - a k ∈ lifespanIco (min (ENNReal.ofReal τ) (ENNReal.ofReal (T'' -
        a k))) := by
        rw [lifespanIco_inf, mem_inter_iff, mem_lifespanIco, mem_lifespanIco]
        exact ⟨⟨hs0, (ENNReal.ofReal_lt_ofReal_iff hτ).mpr (by linarith [ht.2, ha_lt_tau])⟩,
          ⟨hs0, (ENNReal.ofReal_lt_ofReal_iff (by linarith [ha_le k])).mpr
            (by linarith [ht.2, ha_le (k + 1), hT'T''])⟩⟩
      have hu_eq : katoMaxSol ι A_Y f u₀ t = u_loc (t - a k) := by
        have hloc_eq := heq_u hs_min
        dsimp only at hloc_eq; rw [add_sub_cancel] at hloc_eq; exact hloc_eq.symm
      rw [hv_eq, hu_eq]; exact hz_err (t - a k) ⟨hs0, hstau⟩
    refine ⟨ha_next_lt, (hsub_err (a (k + 1)) ⟨ha_mono, le_rfl⟩).trans_le (min_le_left _ _),
      fun t ht ↦ ?_⟩
    rcases le_total t (a k) with hle | hge
    · exact hv_Icc t ⟨ht.1, hle⟩
    · exact (hsub_err t ⟨hge, ht.2⟩).trans_le (min_le_right _ _)

/-- **Kato's Maximal Flow and Continuous Dependence from Uniform Local Well-Posedness**:
given `Function.Injective ι` and `(A1)`, `(A2)`, `(A4)` together with uniform-on-balls local
well-posedness and local continuous dependence `hlocal`, the canonical maximal flow
`(katoMaxTime ι A_Y f, katoMaxSol ι A_Y f)` satisfies local/maximal classical solvability, the
`Y`-norm blow-up alternative on finite lifespans, and finite-horizon continuous dependence in
$C([0, T']; Y) \cap C^1([0, T']; X)$. -/
theorem kato_global_flow_of_local_wellposed
    {ι : Y →L[ℝ] X} (hι_inj : Function.Injective ι)
    {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X} {f : Y → Y}
    (hA1 : IsQuasiMAccretiveOnBalls A) (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA4 : IsBiscaleLipschitz ι f)
    (hlocal : ∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧
      ∀ u₀ : Y, ‖u₀‖ ≤ r →
        ∃ u : ℝ → Y,
          IsQuasilinearSolutionOn ι A_Y f u₀ (ENNReal.ofReal τ) u ∧
          (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ (v₀ : Y) (v : ℝ → Y), ‖v₀‖ ≤ r → ‖v₀ - u₀‖ < δ →
              IsQuasilinearSolutionOn ι A_Y f v₀ (ENNReal.ofReal τ) v →
              ∀ t ∈ Ico 0 τ, ‖v t - u t‖ < ε)) :
    ∃ (maxTime : Y → ℝ≥0∞) (sol : Y → ℝ → Y),
      (∀ u₀ : Y, 0 < maxTime u₀ ∧
        IsQuasilinearSolutionOn ι A_Y f u₀ (maxTime u₀) (sol u₀)) ∧
      (∀ u₀ : Y, maxTime u₀ < ⊤ →
        ∀ M : ℝ, ∃ t : lifespanIco (maxTime u₀), M < ‖sol u₀ t.val‖) ∧
      (∀ (u₀ : Y) (T' : ℝ), 0 ≤ T' → ENNReal.ofReal T' < maxTime u₀ →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ v₀ : Y, ‖v₀ - u₀‖ < δ →
            ENNReal.ofReal T' < maxTime v₀ ∧
            ∀ t ∈ Icc 0 T',
              max ‖sol v₀ t - sol u₀ t‖
                ‖(-(A_Y (sol v₀ t) (sol v₀ t)) + ι (f (sol v₀ t))) -
                  (-(A_Y (sol u₀ t) (sol u₀ t)) + ι (f (sol u₀ t)))‖ < ε) := by
  have hex_exist : ∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧ ∀ w₀ : Y, ‖w₀‖ ≤ r →
      ∃ u : ℝ → Y, IsQuasilinearSolutionOn ι A_Y f w₀ (ENNReal.ofReal τ) u := fun r hr ↦
    let ⟨τ, hτ, hloc⟩ := hlocal r hr
    ⟨τ, hτ, fun w₀ hw₀ ↦ let ⟨u, hu, _⟩ := hloc w₀ hw₀; ⟨u, hu⟩⟩
  have hex_all := exists_local_of_uniform_ball_exist hex_exist
  refine ⟨katoMaxTime ι A_Y f, katoMaxSol ι A_Y f,
    isQuasilinearSolutionOn_katoMaxSol hι_inj hA1 hA2 hA4 hex_all,
    fun u₀ hfin M ↦ katoMaxTime_blowup_of_local_wellposed hι_inj hA1 hA2 hA4 hex_exist hfin M,
    fun u₀ T' hT'0 hT'_lt ε hε ↦ ?_⟩
  have hu_sol := (isQuasilinearSolutionOn_katoMaxSol hι_inj hA1 hA2 hA4 hex_all u₀).2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_sol.continuousOn.mono (Icc_subset_lifespanIco hT'_lt))
  let R : ℝ := max M 0 + 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right M 0]
  have hMR : M + 1 ≤ R := by dsimp [R]; linarith [le_max_left M 0]
  obtain ⟨L, hL_pos, hLip⟩ := deriv_rhs_lipschitz_on_ball hA2 hA4 hR_pos
  obtain ⟨τ, hτ, hloc_τ⟩ := hlocal R hR_pos
  obtain ⟨T'', _, hT'_T''_enn, hT''_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hT'_lt
  have hT'T'' : T' < T'' := by
    by_contra hle; push Not at hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hT'_T''_enn
  let η : ℝ := min 1 (ε / L)
  have hη_pos : 0 < η := lt_min one_pos (div_pos hε hL_pos)
  obtain ⟨N, hN⟩ := exists_nat_ge (T' / (τ / 2))
  have haN : min T' ((N : ℝ) * (τ / 2)) = T' := min_eq_left ((div_le_iff₀ (half_pos hτ)).mp hN)
  obtain ⟨δ, hδ, hstep⟩ := kato_continuous_dependence_step_induction hι_inj hA1 hA2 hA4 hex_all
    hT'0 hT'T'' hT''_lt hM hMR hτ hloc_τ hη_pos N 1 one_pos
  rw [haN] at hstep
  refine ⟨δ, hδ, fun v₀ hv₀ ↦ ⟨(hstep v₀ hv₀).1, fun t ht ↦ ?_⟩⟩
  have herr_t : ‖katoMaxSol ι A_Y f v₀ t - katoMaxSol ι A_Y f u₀ t‖ < η :=
    (hstep v₀ hv₀).2.2 t ht
  have hu_R : ‖katoMaxSol ι A_Y f u₀ t‖ ≤ R := (hM t ht).trans (by linarith)
  have hv_R : ‖katoMaxSol ι A_Y f v₀ t‖ ≤ R := by
    have htri := norm_le_norm_add_norm_sub' (katoMaxSol ι A_Y f v₀ t) (katoMaxSol ι A_Y f u₀ t)
    have h1 : ‖katoMaxSol ι A_Y f v₀ t - katoMaxSol ι A_Y f u₀ t‖ < 1 :=
      herr_t.trans_le (min_le_left _ _)
    linarith [hM t ht]
  calc
    max ‖katoMaxSol ι A_Y f v₀ t - katoMaxSol ι A_Y f u₀ t‖
        ‖(-(A_Y (katoMaxSol ι A_Y f v₀ t) (katoMaxSol ι A_Y f v₀ t)) +
            ι (f (katoMaxSol ι A_Y f v₀ t))) -
          (-(A_Y (katoMaxSol ι A_Y f u₀ t) (katoMaxSol ι A_Y f u₀ t)) +
            ι (f (katoMaxSol ι A_Y f u₀ t)))‖
        ≤ L * ‖katoMaxSol ι A_Y f v₀ t - katoMaxSol ι A_Y f u₀ t‖ :=
          hLip (katoMaxSol ι A_Y f u₀ t) (katoMaxSol ι A_Y f v₀ t) hu_R hv_R
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (herr_t.trans_le (min_le_right _ _)) hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

end GlobalFlow

end PaperLib.QuasilinearEvolution

end
