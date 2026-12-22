module

public import PaperLib.GroupTheory.FreeGroup.UnitaryWitness
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Topology.Instances.Matrix

/-!
# Haar-Generic Free Subgroups of Unitary and Special Unitary Matrix Groups

This module proves that almost all finitely generated subgroups of the unitary group
$\mathrm{U}(d)$ and special unitary group $\mathrm{SU}(d)$ ($d \ge 2$) with respect to normalized
Haar probability measure are free and projectively free modulo scalar matrices, following
D. B. A. Epstein (*J. Algebra* 19 (1971), 261--262) and E. Hewitt and K. A. Ross (*Abstract
Harmonic Analysis*), under standard Lean axioms.

## Main declarations

- `MeasureTheory.volume_eq_zero_of_coordAnalytic_ne_zero`,
  `MeasureTheory.measure_eq_zero_of_surjective_coordAnalytic`: Lebesgue and right-invariant group
  nullity for nonzero functions with coordinatewise real-analytic pullbacks.
- `Matrix.SpecialUnitaryGroup.suDiagPhase`, `Matrix.SpecialUnitaryGroup.givensRot`,
  `Matrix.SpecialUnitaryGroup.exists_surjective_coordAnalytic`: elementary factors and surjective
  coordinatewise real-analytic parameterizations of $\mathrm{SU}(d)$ for $d \ge 1$.
- `Matrix.UnitaryGroup.circleDiag`, `Matrix.UnitaryGroup.diagPhase`,
  `Matrix.UnitaryGroup.exists_surjective_coordAnalytic`: phase factors and surjective
  coordinatewise real-analytic parameterizations of $\mathrm{U}(d)$.
- `Matrix.SpecialUnitaryGroup.ae_forall_lift_ne_smul_one`,
  `Matrix.SpecialUnitaryGroup.ae_injective_freeGroup_lift`,
  `Matrix.SpecialUnitaryGroup.ae_isFreeGroup_range`: Haar-generic projective freeness and freeness
  in $\mathrm{SU}(d)$ for $d \ge 2$.
- `Matrix.UnitaryGroup.ae_forall_lift_ne_smul_one`,
  `Matrix.UnitaryGroup.ae_injective_freeGroup_lift`,
  `Matrix.UnitaryGroup.ae_isFreeGroup_range`, `Matrix.UnitaryGroup.ae_forall_entry_ne_zero`,
  `Matrix.UnitaryGroup.ae_circle_diag_mul_lift_ne_smul_one`: Haar-generic projective freeness,
  freeness, entrywise nonvanishing, and twisted rank-two projective freeness in $\mathrm{U}(d)$.
- `Matrix.SpecialUnitaryGroup.not_ae_injective_freeGroup_fin_one`,
  `Matrix.UnitaryGroup.not_ae_forall_lift_ne_smul_one_fin_one`,
  `Matrix.UnitaryGroup.not_ae_injective_freeGroup_fin_two_fin_one`: dimension-one obstructions.

## References

* Alessandro Foligno, Bruno Bertini, *Entanglement of Disjoint Intervals in Dual-Unitary
  Circuits: Exact Results*, arXiv:2408.16750 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Matrix Pointwise Topology

/-! ### Coordinatewise Real-Analytic Zero-Locus Nullity -/

namespace MeasureTheory

private theorem volume_zero_locus_of_analyticOnNhd_univ {g : ℝ → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) {t₀ : ℝ} (ht₀ : g t₀ ≠ 0) :
    (volume : Measure ℝ) {t : ℝ | g t = 0} = 0 := by
  let S : Set ℝ := {t : ℝ | g t = 0}
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨t, ht⟩
    have hnotfreq : ¬∃ᶠ z in 𝓝[≠] t, g z = 0 := fun hfreq ↦
      ht₀ (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ t) hfreq (Set.mem_univ t₀))
    rw [Filter.not_frequently, nhdsWithin] at hnotfreq
    rcases Filter.mem_inf_iff.mp hnotfreq with ⟨U, hU, V, hV, hUV⟩
    rcases mem_nhds_iff.mp hU with ⟨W, hWU, hWopen, htW⟩
    refine isOpen_induced_iff.mpr ⟨W, hWopen, ?_⟩
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    refine ⟨fun hzW ↦ by_contra fun hzt ↦ ?_, fun hzt ↦ hzt ▸ htW⟩
    exact (Set.ext_iff.mp hUV z).mpr ⟨hWU hzW, Filter.mem_principal.mp hV hzt⟩ hz
  have hcount : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Set.Countable.measure_zero (Set.countable_coe_iff.mp hcount) volume

/-- If a measurable function `f : (Fin M → ℝ) → ℝ` is real-analytic in each coordinate separately
and does not vanish identically, then its zero locus has Lebesgue volume zero. -/
theorem volume_eq_zero_of_coordAnalytic_ne_zero {M : ℕ} {f : (Fin M → ℝ) → ℝ}
    (hmeas : Measurable f)
    (hana : ∀ (x : Fin M → ℝ) (i : Fin M),
      AnalyticOnNhd ℝ (fun t : ℝ ↦ f (Function.update x i t)) Set.univ)
    (hne : ∃ x₀ : Fin M → ℝ, f x₀ ≠ 0) :
    (volume : Measure (Fin M → ℝ)) {x | f x = 0} = 0 := by
  induction M with
  | zero =>
    rcases hne with ⟨x₀, hx₀⟩
    rw [show {x : Fin 0 → ℝ | f x = 0} = ∅ by ext x; simp [Subsingleton.elim x x₀, hx₀],
      measure_empty]
  | succ M ih =>
    rcases hne with ⟨x₀, hx₀⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) 0
    have hcons_zero : ∀ (t s : ℝ) (y : Fin M → ℝ),
        Function.update (e.symm (t, y)) 0 s = e.symm (s, y) := fun t s y ↦ by
      ext k; refine Fin.cases ?_ ?_ k <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hcons_succ : ∀ (t s : ℝ) (y : Fin M → ℝ) (j : Fin M),
        Function.update (e.symm (t, y)) j.succ s = e.symm (t, Function.update y j s) := by
      intro t s y j; ext k; refine Fin.cases ?_ (fun l ↦ ?_) k
      · simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp
      · by_cases hlj : l = j <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, hlj]
    let t₀ : ℝ := (e x₀).1
    have hslice_null : (volume : Measure (Fin M → ℝ))
        {y : Fin M → ℝ | f (e.symm (t₀, y)) = 0} = 0 :=
      ih (hmeas.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun y j ↦ by simpa [hcons_succ] using hana (e.symm (t₀, y)) j.succ)
        ⟨(e x₀).2, (show e.symm (t₀, (e x₀).2) = x₀ by simp [t₀]).symm ▸ hx₀⟩
    let Z : Set (ℝ × (Fin M → ℝ)) := {p | f (e.symm p) = 0}
    have hZ : MeasurableSet Z :=
      (measurableSet_singleton 0).preimage (hmeas.comp e.symm.measurable)
    rw [show {x : Fin (M + 1) → ℝ | f x = 0} = e ⁻¹' Z by ext x; simp [Z],
      hmp.measure_preimage hZ.nullMeasurableSet, Measure.prod_apply_symm hZ]
    have hae : (fun y : Fin M → ℝ ↦ (volume : Measure ℝ) ((fun t : ℝ ↦ (t, y)) ⁻¹' Z))
        =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun y hy ↦ by_contra fun hne_y ↦ hy ?_) hslice_null
      exact volume_zero_locus_of_analyticOnNhd_univ
        (by simpa [hcons_zero] using hana (e.symm (t₀, y)) 0) hne_y
    exact (lintegral_congr_ae hae).trans lintegral_zero

/-- If `μ` is a right-multiplication-invariant finite Borel measure on a topological group `G`
and `Ψ : (Fin M → ℝ) → G` is a continuous surjection such that `F (g * Ψ ·)` is real-analytic in
each coordinate for every `g : G`, then any continuous `F : G → ℝ` not identically zero has
`μ`-null zero locus. -/
theorem measure_eq_zero_of_surjective_coordAnalytic
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasure μ]
    (hright : ∀ h : G, MeasurePreserving (· * h) μ μ)
    {M : ℕ} {Ψ : (Fin M → ℝ) → G} (hΨ_cont : Continuous Ψ) (hΨ_surj : Function.Surjective Ψ)
    {F : G → ℝ} (hF_cont : Continuous F)
    (hana : ∀ (g : G) (x : Fin M → ℝ) (r : Fin M),
      AnalyticOnNhd ℝ (fun t : ℝ ↦ F (g * Ψ (Function.update x r t))) Set.univ)
    (hne : ∃ g₀ : G, F g₀ ≠ 0) :
    μ {g : G | F g = 0} = 0 := by
  let S : Set G := {g : G | F g = 0}
  have hS : MeasurableSet S := (isClosed_singleton.preimage hF_cont).measurableSet
  let ν : Measure (Fin M → ℝ) := (volume : Measure (Fin M → ℝ)).restrict (Set.Icc 0 1)
  have hν_univ : ν Set.univ = 1 := by rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]; simp
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  let Z : Set (G × (Fin M → ℝ)) := {p | F (p.1 * Ψ p.2) = 0}
  have hZ : MeasurableSet Z := (isClosed_singleton.preimage
    (hF_cont.comp (continuous_fst.mul (hΨ_cont.comp continuous_snd)))).measurableSet
  have hsymm : (μ.prod ν) Z = μ S := by
    rw [Measure.prod_apply_symm hZ]
    have hconst : ∀ x : Fin M → ℝ, μ ((fun g : G ↦ (g, x)) ⁻¹' Z) = μ S := fun x ↦
      (hright (Ψ x)).measure_preimage hS.nullMeasurableSet
    simp_rw [hconst, lintegral_const, hν_univ, mul_one]
  have hprod : (μ.prod ν) Z = 0 := by
    rw [Measure.prod_apply hZ]
    have hzero : ∀ g : G, ν (Prod.mk g ⁻¹' Z) = 0 := fun g ↦ by
      rcases hne with ⟨g₀, hg₀⟩; rcases hΨ_surj (g⁻¹ * g₀) with ⟨x₀, hx₀⟩
      have hvol := volume_eq_zero_of_coordAnalytic_ne_zero
        (hF_cont.comp (continuous_const.mul hΨ_cont)).measurable (hana g) ⟨x₀, by simp [hx₀, hg₀]⟩
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hvol) bot_le
    simp [hzero]
  exact hsymm.symm.trans hprod

end MeasureTheory

/-! ### Elementary Rotations and Real-Analytic Parameterizations of `SU(d)` -/

namespace Matrix.SpecialUnitaryGroup

private def isCoordAnalyticMat {N d : ℕ} (Φ : (Fin N → ℝ) → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ (x : Fin N → ℝ) (r : Fin N) (p q : Fin d),
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x r t) p q).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x r t) p q).im) Set.univ

private theorem analyticOnNhd_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∑ i ∈ s, f i t) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem isCoordAnalyticMat_const {N d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) :
    isCoordAnalyticMat (fun _ : Fin N → ℝ ↦ C) :=
  fun _ _ _ _ ↦ ⟨analyticOnNhd_const, analyticOnNhd_const⟩

private theorem isCoordAnalyticMat_star {N d : ℕ} {Φ : (Fin N → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    (hΦ : isCoordAnalyticMat Φ) : isCoordAnalyticMat (fun x ↦ star (Φ x)) := fun x r p q ↦ by
  rcases hΦ x r q p with ⟨hre, him⟩
  have hneg : AnalyticOnNhd ℝ (fun t ↦ -(Φ (Function.update x r t) q p).im) Set.univ := him.neg
  exact ⟨by simpa [Matrix.star_apply] using hre, by simpa [Matrix.star_apply] using hneg⟩

private theorem isCoordAnalyticMat_mul {N d : ℕ}
    {Φ₁ Φ₂ : (Fin N → ℝ) → Matrix (Fin d) (Fin d) ℂ}
    (h₁ : isCoordAnalyticMat Φ₁) (h₂ : isCoordAnalyticMat Φ₂) :
    isCoordAnalyticMat (fun x ↦ Φ₁ x * Φ₂ x) := fun x r p q ↦ ⟨by
  rw [show (fun t : ℝ ↦ ((Φ₁ (Function.update x r t) * Φ₂ (Function.update x r t)) p q).re) =
      fun t ↦ ∑ k : Fin d,
        ((Φ₁ (Function.update x r t) p k).re * (Φ₂ (Function.update x r t) k q).re -
          (Φ₁ (Function.update x r t) p k).im * (Φ₂ (Function.update x r t) k q).im) by
    ext t; simp [Matrix.mul_apply, Complex.mul_re]]
  exact analyticOnNhd_finset_sum Finset.univ fun k _ ↦
    ((h₁ x r p k).1.mul (h₂ x r k q).1).sub ((h₁ x r p k).2.mul (h₂ x r k q).2), by
  rw [show (fun t : ℝ ↦ ((Φ₁ (Function.update x r t) * Φ₂ (Function.update x r t)) p q).im) =
      fun t ↦ ∑ k : Fin d,
        ((Φ₁ (Function.update x r t) p k).re * (Φ₂ (Function.update x r t) k q).im +
          (Φ₁ (Function.update x r t) p k).im * (Φ₂ (Function.update x r t) k q).re) by
    ext t; simp [Matrix.mul_apply, Complex.mul_im]]
  exact analyticOnNhd_finset_sum Finset.univ fun k _ ↦
    ((h₁ x r p k).1.mul (h₂ x r k q).2).add ((h₁ x r p k).2.mul (h₂ x r k q).1)⟩

private theorem isCoordAnalyticMat_comp_injective {M N d : ℕ}
    {Φ : (Fin N → ℝ) → Matrix (Fin d) (Fin d) ℂ} (hΦ : isCoordAnalyticMat Φ)
    {σ : Fin N → Fin M} (hσ : Function.Injective σ) :
    isCoordAnalyticMat (fun x : Fin M → ℝ ↦ Φ (x ∘ σ)) := fun x r p q ↦ by
  by_cases hr : ∃ r₀ : Fin N, σ r₀ = r
  · rcases hr with ⟨r₀, rfl⟩
    have hupd : ∀ t : ℝ, Function.update x (σ r₀) t ∘ σ = Function.update (x ∘ σ) r₀ t := by
      intro t; ext j; by_cases hj : j = r₀
      · subst hj; simp
      · simp [Function.update, hj, hσ.ne hj]
    simpa [hupd] using hΦ (x ∘ σ) r₀ p q
  · simp_rw [show ∀ t : ℝ, Function.update x r t ∘ σ = x ∘ σ from fun t ↦ by
      ext j; simp [Function.update, show σ j ≠ r from fun h ↦ hr ⟨j, h⟩]]
    exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩

private theorem isCoordAnalyticMat_oneParam {d : ℕ} (γ : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (hγ : ∀ p q : Fin d, AnalyticOnNhd ℝ (fun t : ℝ ↦ (γ t p q).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (γ t p q).im) Set.univ) :
    isCoordAnalyticMat (fun x : Fin 1 → ℝ ↦ γ (x 0)) := fun x r p q ↦ by
  fin_cases r; simpa using hγ p q

private theorem exists_exp_mul_eq_norm (z : ℂ) :
    ∃ θ : ℝ, Complex.exp (θ * Complex.I) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hw : star z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]
    rcases Circle.exp_surjective ⟨star z / (‖z‖ : ℂ), hw⟩ with ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    rw [show Complex.exp (θ * Complex.I) = star z / (‖z‖ : ℂ) by
        simpa [Circle.coe_exp] using congrArg Subtype.val hθ,
      div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq]
    exact mul_div_cancel_left₀ (‖z‖ : ℂ) hnorm_ne

private theorem exists_cos_sin_clear (a b : ℝ) :
    ∃ φ : ℝ, Real.cos φ * a - Real.sin φ * b = 0 ∧
      Real.sin φ * a + Real.cos φ * b = Real.sqrt (a ^ 2 + b ^ 2) := by
  let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hR : R = 0
  · have hab : a ^ 2 + b ^ 2 = 0 := by linarith [show R ^ 2 = 0 by simp [hR]]
    exact ⟨0, by simp [show a = 0 by nlinarith, show b = 0 by nlinarith],
      by simp [show a = 0 by nlinarith, show b = 0 by nlinarith]⟩
  · have hw : ((b / R : ℝ) : ℂ) + ((a / R : ℝ) : ℂ) * Complex.I ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_add_mul_I]
      field_simp; linarith
    rcases Circle.exp_surjective ⟨((b / R : ℝ) : ℂ) + ((a / R : ℝ) : ℂ) * Complex.I, hw⟩ with
      ⟨φ, hφ⟩
    have hval := congrArg Subtype.val hφ
    rw [Circle.coe_exp, Complex.exp_mul_I] at hval
    have hcos : Real.cos φ = b / R := by
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_im] using congrArg Complex.re hval
    have hsin : Real.sin φ = a / R := by
      simpa [Complex.cos_ofReal_im, Complex.sin_ofReal_re] using congrArg Complex.im hval
    exact ⟨φ, by rw [hcos, hsin]; ring, by rw [hcos, hsin]; field_simp; linarith⟩

private theorem diagonal_mem_unitary {d : ℕ} {v : Fin d → ℂ}
    (hv : ∀ k : Fin d, v k * star (v k) = 1) :
    Matrix.diagonal v ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with k; exact hv k

private theorem suDiagPhase_mem {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    Matrix.diagonal (Function.update
      (Function.update (1 : Fin d → ℂ) j (Complex.exp (-(θ * Complex.I))))
      i (Complex.exp (θ * Complex.I))) ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
  let v : Fin d → ℂ := Function.update
    (Function.update (1 : Fin d → ℂ) j (Complex.exp (-(θ * Complex.I))))
    i (Complex.exp (θ * Complex.I))
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨diagonal_mem_unitary fun k ↦ ?_, ?_⟩
  · by_cases hki : k = i
    · rw [hki]; simp [← Complex.exp_conj, ← Complex.exp_add]
    · by_cases hkj : k = j
      · rw [hkj]; simp [hij.symm, ← Complex.exp_conj, ← Complex.exp_add]
      · simp [hki, hkj]
  · rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) v
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one fun k hk ↦ by
        simp [v, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1],
      mul_one]
    simp [v, hij.symm, ← Complex.exp_add]

/-- Diagonal phase matrix in $\mathrm{SU}(d)$ multiplying coordinate $i$ by $e^{i\theta}$ and
coordinate $j \neq i$ by $e^{-i\theta}$. -/
def suDiagPhase {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    Matrix.specialUnitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal (Function.update
    (Function.update (1 : Fin d → ℂ) j (Complex.exp (-(θ * Complex.I))))
    i (Complex.exp (θ * Complex.I))), suDiagPhase_mem i j hij θ⟩

/-- Matrix coercion of `suDiagPhase`. -/
@[simp]
theorem coe_suDiagPhase {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    (suDiagPhase i j hij θ : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (Function.update
        (Function.update (1 : Fin d → ℂ) j (Complex.exp (-(θ * Complex.I))))
        i (Complex.exp (θ * Complex.I))) := by rfl

private theorem continuous_suDiagPhase {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    Continuous (suDiagPhase i j hij) := by
  refine (continuous_matrix fun p q ↦ ?_).subtype_mk _
  by_cases hpq : p = q
  · rw [hpq]
    by_cases hqi : q = i
    · rw [hqi]; simp only [Matrix.diagonal_apply_eq, Function.update_self]
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    · by_cases hqj : q = j
      · rw [hqj]; simp only [Matrix.diagonal_apply_eq, Function.update_of_ne hij.symm,
          Function.update_self]
        exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg
      · simp [hqi, hqj, continuous_const]
  · simp [Matrix.diagonal_apply_ne _ hpq, continuous_const]

private theorem analytic_re_im_ite {P : Prop} [Decidable P] {f g : ℝ → ℂ}
    (hf : AnalyticOnNhd ℝ (fun t : ℝ ↦ (f t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (f t).im) Set.univ)
    (hg : AnalyticOnNhd ℝ (fun t : ℝ ↦ (g t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (g t).im) Set.univ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (if P then f t else g t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (if P then f t else g t).im) Set.univ := by
  by_cases h : P <;> simp [h, hf, hg]

private theorem analytic_exp_I :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (Complex.exp (↑t * Complex.I)).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (Complex.exp (↑t * Complex.I)).im) Set.univ := by
  rw [show (fun t : ℝ ↦ (Complex.exp (↑t * Complex.I)).re) = Real.cos by
      ext t; simp [Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    show (fun t : ℝ ↦ (Complex.exp (↑t * Complex.I)).im) = Real.sin by
      ext t; simp [Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]]
  exact ⟨Real.analyticOnNhd_cos, Real.analyticOnNhd_sin⟩

private theorem analytic_suDiagPhase {d : ℕ} (i j : Fin d) (hij : i ≠ j) (p q : Fin d) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ((suDiagPhase i j hij t : Matrix (Fin d) (Fin d) ℂ) p q).re)
        Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((suDiagPhase i j hij t : Matrix (Fin d) (Fin d) ℂ) p q).im)
        Set.univ := by
  simp_rw [coe_suDiagPhase]
  by_cases hpq : p = q
  · rw [← hpq]; simp_rw [Matrix.diagonal_apply_eq]
    by_cases hpi : p = i
    · rw [hpi]; simp_rw [Function.update_self]; exact analytic_exp_I
    · simp_rw [Function.update_of_ne hpi]
      by_cases hpj : p = j
      · rw [hpj]; simp_rw [Function.update_self]
        have hconj : ∀ t : ℝ, Complex.exp (-(↑t * Complex.I)) =
            (starRingEnd ℂ) (Complex.exp (↑t * Complex.I)) := fun t ↦ by
          rw [← Complex.exp_conj]; simp
        simp_rw [hconj, Complex.conj_re, Complex.conj_im]
        exact ⟨analytic_exp_I.1, analytic_exp_I.2.neg⟩
      · simp_rw [Function.update_of_ne hpj]; exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  · simp_rw [Matrix.diagonal_apply_ne _ hpq]; exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩

private theorem reindex_fromBlocks_mem_unitary {α β γ : Type*}
    [Fintype α] [DecidableEq α] [Finite β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) {U : Matrix α α ℂ} (hU : U * Uᴴ = 1) :
    Matrix.reindex e e (Matrix.fromBlocks U 0 0 (1 : Matrix β β ℂ)) ∈
      Matrix.unitaryGroup γ ℂ := by
  let _ := Fintype.ofFinite β
  rw [Matrix.mem_unitaryGroup_iff]
  let B := Matrix.fromBlocks U 0 0 (1 : Matrix β β ℂ)
  have hB : B * Bᴴ = 1 := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hU, Matrix.fromBlocks_one]
  have hct : (Matrix.reindex e e B)ᴴ = Matrix.reindex e e Bᴴ := by ext p q; rfl
  rw [Matrix.star_eq_conjTranspose, hct]
  change (Matrix.reindexAlgEquiv ℂ ℂ e) B * (Matrix.reindexAlgEquiv ℂ ℂ e) Bᴴ = 1
  rw [← map_mul, hB, map_one]

private def givensTwo (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(Real.cos θ : ℂ), -(Real.sin θ : ℂ)], ![(Real.sin θ : ℂ), (Real.cos θ : ℂ)]]

private def givensEquiv {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    Fin 2 ⊕ {k : Fin d // k ≠ i ∧ k ≠ j} ≃ Fin d where
  toFun
    | Sum.inl 0 => i
    | Sum.inl 1 => j
    | Sum.inr k => k.val
  invFun p :=
    if hpi : p = i then Sum.inl 0
    else if hpj : p = j then Sum.inl 1
    else Sum.inr ⟨p, hpi, hpj⟩
  left_inv x := by
    rcases x with r | ⟨k, hki, hkj⟩
    · fin_cases r <;> simp [hij.symm]
    · simp [hki, hkj]
  right_inv p := by
    by_cases hpi : p = i
    · rw [hpi]; simp
    · by_cases hpj : p = j
      · rw [hpj]; simp [hij.symm]
      · simp [hpi, hpj]

private def givensMat {d : ℕ} (i j : Fin d) (θ : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun p q ↦
    if p = i ∧ q = i then (Real.cos θ : ℂ)
    else if p = i ∧ q = j then -(Real.sin θ : ℂ)
    else if p = j ∧ q = i then (Real.sin θ : ℂ)
    else if p = j ∧ q = j then (Real.cos θ : ℂ)
    else if p = q then 1 else 0

private theorem givensMat_eq_reindex {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    givensMat i j θ =
      Matrix.reindex (givensEquiv i j hij) (givensEquiv i j hij)
        (Matrix.fromBlocks (givensTwo θ) 0 0 1) := by
  ext p q
  simp only [givensMat, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    givensEquiv, Equiv.coe_fn_symm_mk]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j
  all_goals simp [givensTwo, Matrix.one_apply, Subtype.mk.injEq, hpi, hpj, hqi, hqj, hij,
    hij.symm, show i = q ↔ q = i from eq_comm, show j = q ↔ q = j from eq_comm]

private theorem givensMat_mem {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    givensMat i j θ ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
  have htwo_mul : givensTwo θ * (givensTwo θ)ᴴ = 1 := by
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [givensTwo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.conjTranspose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, Complex.star_def, map_neg, Complex.conj_ofReal,
        ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  have htwo_det : (givensTwo θ).det = 1 := by
    simp only [givensTwo, Matrix.det_fin_two_of]; norm_cast; linarith [Real.cos_sq_add_sin_sq θ]
  rw [givensMat_eq_reindex i j hij θ]
  refine Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨reindex_fromBlocks_mem_unitary (givensEquiv i j hij) htwo_mul, ?_⟩
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, htwo_det, Matrix.det_one, mul_one]

/-- Real Givens rotation matrix in $\mathrm{SU}(d)$ acting in the $(i, j)$-plane ($i \neq j$) by
$\begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$. -/
def givensRot {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) :
    Matrix.specialUnitaryGroup (Fin d) ℂ :=
  ⟨givensMat i j θ, givensMat_mem i j hij θ⟩

/-- Matrix entry formula for `givensRot`. -/
@[simp]
theorem coe_givensRot {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ) (p q : Fin d) :
    (givensRot i j hij θ : Matrix (Fin d) (Fin d) ℂ) p q =
      if p = i ∧ q = i then (Real.cos θ : ℂ)
      else if p = i ∧ q = j then -(Real.sin θ : ℂ)
      else if p = j ∧ q = i then (Real.sin θ : ℂ)
      else if p = j ∧ q = j then (Real.cos θ : ℂ)
      else if p = q then 1 else 0 := by rfl

private theorem continuous_givensRot {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    Continuous (givensRot i j hij) := by
  refine (continuous_matrix fun p q ↦ ?_).subtype_mk _
  change Continuous fun θ : ℝ ↦ (givensRot i j hij θ : Matrix (Fin d) (Fin d) ℂ) p q
  simp only [coe_givensRot]; split_ifs
  · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · exact (Complex.continuous_ofReal.comp Real.continuous_sin).neg
  · exact Complex.continuous_ofReal.comp Real.continuous_sin
  · exact Complex.continuous_ofReal.comp Real.continuous_cos
  · exact continuous_const
  · exact continuous_const

private theorem analytic_givensRot {d : ℕ} (i j : Fin d) (hij : i ≠ j) (p q : Fin d) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ((givensRot i j hij t : Matrix (Fin d) (Fin d) ℂ) p q).re)
        Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((givensRot i j hij t : Matrix (Fin d) (Fin d) ℂ) p q).im)
        Set.univ := by
  simp_rw [coe_givensRot]
  have hcos : AnalyticOnNhd ℝ (fun t : ℝ ↦ ((Real.cos t : ℂ)).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((Real.cos t : ℂ)).im) Set.univ :=
    ⟨Real.analyticOnNhd_cos, analyticOnNhd_const⟩
  have hsin : AnalyticOnNhd ℝ (fun t : ℝ ↦ ((Real.sin t : ℂ)).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((Real.sin t : ℂ)).im) Set.univ :=
    ⟨Real.analyticOnNhd_sin, analyticOnNhd_const⟩
  have hnsin : AnalyticOnNhd ℝ (fun t : ℝ ↦ (-(Real.sin t : ℂ)).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (-(Real.sin t : ℂ)).im) Set.univ := by
    refine ⟨Real.analyticOnNhd_sin.neg, ?_⟩
    rw [show (fun t : ℝ ↦ (-(Real.sin t : ℂ)).im) = fun _ ↦ 0 by ext t; simp]
    exact analyticOnNhd_const
  have hc1 : AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℂ).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (1 : ℂ).im) Set.univ :=
    ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  have hc0 : AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℂ).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun _ : ℝ ↦ (0 : ℂ).im) Set.univ :=
    ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  exact analytic_re_im_ite hcos (analytic_re_im_ite hnsin
    (analytic_re_im_ite hsin (analytic_re_im_ite hcos (analytic_re_im_ite hc1 hc0))))

private theorem givensRot_mul_apply_left {d : ℕ} (i j : Fin d) (hij : i ≠ j) (θ : ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) (q : Fin d) :
    ((givensRot i j hij θ : Matrix (Fin d) (Fin d) ℂ) * A) i q =
        (Real.cos θ : ℂ) * A i q - (Real.sin θ : ℂ) * A j q ∧
      ((givensRot i j hij θ : Matrix (Fin d) (Fin d) ℂ) * A) j q =
        (Real.sin θ : ℂ) * A i q + (Real.cos θ : ℂ) * A j q ∧
      ∀ k : Fin d, k ≠ i → k ≠ j →
        ((givensRot i j hij θ : Matrix (Fin d) (Fin d) ℂ) * A) k q = A k q := by
  have hsum2 : ∀ f : Fin d → ℂ,
      ∑ r : Fin d, f r = f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := fun f ↦ by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, hsum2, Finset.sum_eq_zero fun r hr ↦ by
      simp [coe_givensRot, hij, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1.symm, (Finset.mem_erase.mp hr).1],
      add_zero]
    simp only [coe_givensRot, and_self, ↓reduceIte, hij.symm, and_false, neg_mul, sub_eq_add_neg]
  · rw [Matrix.mul_apply, hsum2, Finset.sum_eq_zero fun r hr ↦ by
      simp [coe_givensRot, hij.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        (Finset.mem_erase.mp hr).1, (Finset.mem_erase.mp hr).1.symm], add_zero]
    simp only [coe_givensRot, hij.symm, false_and, and_false, and_self, ↓reduceIte]
  · intro k hki hkj; rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [coe_givensRot, hki, hkj]
    · intro r _ hrk; simp [coe_givensRot, hki, hkj, hrk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))

private def blockSuccEquiv (d : ℕ) : Fin d ⊕ Unit ≃ Fin (d + 1) where
  toFun
    | Sum.inl i => i.castSucc
    | Sum.inr () => Fin.last d
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with i | ⟨⟩ <;> simp [Fin.lastCases_castSucc, Fin.lastCases_last]
  right_inv p := Fin.lastCases (by simp [Fin.lastCases_last])
    (fun i ↦ by simp [Fin.lastCases_castSucc]) p

private def blockSuccMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.reindex (blockSuccEquiv d) (blockSuccEquiv d)
    (Matrix.fromBlocks U 0 0 (1 : Matrix Unit Unit ℂ))

private theorem blockSuccMat_mem_specialUnitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin d) ℂ) :
    blockSuccMat U ∈ Matrix.specialUnitaryGroup (Fin (d + 1)) ℂ := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp hU with ⟨hUu, hUdet⟩
  refine Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨reindex_fromBlocks_mem_unitary (blockSuccEquiv d) (by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUu), ?_⟩
  rw [blockSuccMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hUdet, Matrix.det_one,
    mul_one]

private theorem unitary_row_eq_zero_of_last_eq_one {d : ℕ}
    {W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hW : W * star W = 1) (hlast : W (Fin.last d) (Fin.last d) = 1) (j : Fin d) :
    W (Fin.last d) j.castSucc = 0 := by
  have hdiag := congrArg Complex.re (congr_fun₂ hW (Fin.last d) (Fin.last d))
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_castSucc, hlast, star_one, mul_one, Matrix.one_apply_eq, Complex.add_re,
    Complex.one_re] at hdiag
  have hre : (∑ k : Fin d, W (Fin.last d) k.castSucc * star (W (Fin.last d) k.castSucc)).re =
      ∑ k : Fin d, Complex.normSq (W (Fin.last d) k.castSucc) := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hsum : ∑ k : Fin d, Complex.normSq (W (Fin.last d) k.castSucc) = 0 := by linarith
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp hsum j (Finset.mem_univ j))

private theorem exists_blockSuccMat_of_last_eq_one {d : ℕ}
    {W : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hWu : W ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ)
    (hlast : W (Fin.last d) (Fin.last d) = 1) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ U.det = W.det ∧ W = blockSuccMat U := by
  have hW_mul_star : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hWu
  have hrow : ∀ j : Fin d, W (Fin.last d) j.castSucc = 0 :=
    unitary_row_eq_zero_of_last_eq_one hW_mul_star hlast
  have hcol : ∀ j : Fin d, W j.castSucc (Fin.last d) = 0 := fun j ↦ star_eq_zero.mp
    (unitary_row_eq_zero_of_last_eq_one (W := star W)
      (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hWu)
      (by simp [Matrix.star_apply, hlast]) j)
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ W i.castSucc j.castSucc
  have hW_eq : W = blockSuccMat U := by
    ext p q
    refine Fin.lastCases ?_ (fun i ↦ ?_) p <;> refine Fin.lastCases ?_ (fun j ↦ ?_) q
    · simpa [blockSuccMat, blockSuccEquiv, Fin.lastCases_last] using hlast
    · simpa [blockSuccMat, blockSuccEquiv] using hrow j
    · simpa [blockSuccMat, blockSuccEquiv] using hcol i
    · simp [blockSuccMat, blockSuccEquiv, U]
  have hUu : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simpa [Matrix.mul_apply, Fin.sum_univ_castSucc, hcol, U, Matrix.one_apply,
      Fin.castSucc_inj] using congr_fun₂ hW_mul_star i.castSucc j.castSucc
  have hdet : U.det = W.det := by
    rw [hW_eq, blockSuccMat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  exact ⟨U, hUu, hdet, hW_eq⟩

private def IsGoodParamSU (d : ℕ) (S : Set (Matrix.specialUnitaryGroup (Fin d) ℂ)) : Prop :=
  ∃ (N : ℕ) (Φ : (Fin N → ℝ) → Matrix.specialUnitaryGroup (Fin d) ℂ),
    S ⊆ Set.range Φ ∧ Continuous Φ ∧ isCoordAnalyticMat fun x ↦ (Φ x : Matrix (Fin d) (Fin d) ℂ)

private theorem isGoodParamSU_one (d : ℕ) : IsGoodParamSU d {1} :=
  ⟨0, fun _ ↦ 1, by intro g hg; simp at hg; exact ⟨0, hg.symm⟩, continuous_const,
    isCoordAnalyticMat_const 1⟩

private theorem isGoodParamSU_mul {d : ℕ} {S₁ S₂ : Set (Matrix.specialUnitaryGroup (Fin d) ℂ)}
    (h₁ : IsGoodParamSU d S₁) (h₂ : IsGoodParamSU d S₂) : IsGoodParamSU d (S₁ * S₂) := by
  rcases h₁ with ⟨N₁, Φ₁, hS₁, hC₁, hA₁⟩; rcases h₂ with ⟨N₂, Φ₂, hS₂, hC₂, hA₂⟩
  refine ⟨N₁ + N₂, fun x ↦ Φ₁ (x ∘ Fin.castAdd N₂) * Φ₂ (x ∘ Fin.natAdd N₁), ?_, ?_, ?_⟩
  · rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    rcases hS₁ hg₁ with ⟨x₁, rfl⟩; rcases hS₂ hg₂ with ⟨x₂, rfl⟩
    have hl : Fin.append x₁ x₂ ∘ Fin.castAdd N₂ = x₁ := funext (Fin.append_left x₁ x₂)
    have hr : Fin.append x₁ x₂ ∘ Fin.natAdd N₁ = x₂ := funext (Fin.append_right x₁ x₂)
    refine ⟨Fin.append x₁ x₂, ?_⟩
    change Φ₁ (Fin.append x₁ x₂ ∘ Fin.castAdd N₂) * Φ₂ (Fin.append x₁ x₂ ∘ Fin.natAdd N₁) =
      Φ₁ x₁ * Φ₂ x₂
    rw [hl, hr]
  · exact (hC₁.comp (continuous_pi fun _ ↦ continuous_apply _)).mul
      (hC₂.comp (continuous_pi fun _ ↦ continuous_apply _))
  · exact isCoordAnalyticMat_mul
      (isCoordAnalyticMat_comp_injective hA₁ (Fin.castAdd_injective N₁ N₂))
      (isCoordAnalyticMat_comp_injective hA₂ (Fin.natAdd_injective N₂ N₁))

private theorem isGoodParamSU_inv {d : ℕ} {S : Set (Matrix.specialUnitaryGroup (Fin d) ℂ)}
    (hS : IsGoodParamSU d S) : IsGoodParamSU d S⁻¹ := by
  rcases hS with ⟨N, Φ, hr, hC, hA⟩
  refine ⟨N, fun x ↦ (Φ x)⁻¹, fun g hg ↦ ?_, hC.inv, isCoordAnalyticMat_star hA⟩
  rcases hr (Set.mem_inv.mp hg) with ⟨x, hx⟩; exact ⟨x, inv_eq_iff_eq_inv.mpr hx⟩

private theorem isGoodParamSU_suDiagPhase {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    IsGoodParamSU d (Set.range (suDiagPhase i j hij)) :=
  ⟨1, fun x ↦ suDiagPhase i j hij (x 0), by rintro _ ⟨θ, rfl⟩; exact ⟨fun _ ↦ θ, rfl⟩,
    (continuous_suDiagPhase i j hij).comp (continuous_apply 0),
    isCoordAnalyticMat_oneParam _ (analytic_suDiagPhase i j hij)⟩

private theorem isGoodParamSU_givensRot {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    IsGoodParamSU d (Set.range (givensRot i j hij)) :=
  ⟨1, fun x ↦ givensRot i j hij (x 0), by rintro _ ⟨θ, rfl⟩; exact ⟨fun _ ↦ θ, rfl⟩,
    (continuous_givensRot i j hij).comp (continuous_apply 0),
    isCoordAnalyticMat_oneParam _ (analytic_givensRot i j hij)⟩

private def givensClearSet (m : ℕ) :
    (k : ℕ) → k ≤ m → Set (Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)
  | 0, _ => {1}
  | k + 1, _ => Set.range (givensRot ⟨k, by omega⟩ (Fin.last m) (by simp [Fin.ext_iff]; omega)) *
      givensClearSet m k (by omega)

private theorem isGoodParamSU_givensClearSet (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), IsGoodParamSU (m + 1) (givensClearSet m k hk)
  | 0, _ => isGoodParamSU_one (m + 1)
  | k + 1, _ => isGoodParamSU_mul (isGoodParamSU_givensRot _ _ _)
      (isGoodParamSU_givensClearSet m k (by omega))

private theorem exists_mem_givensClearSet_last_eq_one (m : ℕ)
    {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hBu : B ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ)
    (him : ∀ j : Fin m, (B j.castSucc (Fin.last m)).im = 0)
    (hlast_im : (B (Fin.last m) (Fin.last m)).im = 0)
    (hlast_re : 0 ≤ (B (Fin.last m) (Fin.last m)).re) :
    ∃ G ∈ givensClearSet m m le_rfl, (G.val * B) (Fin.last m) (Fin.last m) = 1 := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m), ∃ G ∈ givensClearSet m k hk,
      (∀ j : Fin m, ((G.val * B) j.castSucc (Fin.last m)).im = 0) ∧
      (∀ j : Fin m, j.val < k → (G.val * B) j.castSucc (Fin.last m) = 0) ∧
      ((G.val * B) (Fin.last m) (Fin.last m)).im = 0 ∧
      0 ≤ ((G.val * B) (Fin.last m) (Fin.last m)).re := by
    intro k hk; induction k with
    | zero => exact ⟨1, rfl, by simpa using him, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        by simpa using hlast_im, by simpa using hlast_re⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨G₀, hG₀, him₀, hzero₀, hlim₀, _⟩
      let j₀ : Fin m := ⟨k, hk⟩
      let idx : Fin (m + 1) := j₀.castSucc
      have hne : idx ≠ Fin.last m := Fin.castSucc_ne_last j₀
      let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := G₀.val * B
      let a : ℝ := (M₀ idx (Fin.last m)).re
      let b : ℝ := (M₀ (Fin.last m) (Fin.last m)).re
      have ha_eq : M₀ idx (Fin.last m) = (a : ℂ) := Complex.ext rfl (him₀ j₀)
      have hb_eq : M₀ (Fin.last m) (Fin.last m) = (b : ℂ) := Complex.ext rfl hlim₀
      rcases exists_cos_sin_clear a b with ⟨φ, hφ_zero, hφ_norm⟩
      rcases givensRot_mul_apply_left idx (Fin.last m) hne φ M₀ (Fin.last m) with
        ⟨hrow_i, hrow_l, hrow_other⟩
      have hnorm_c : (Real.sin φ : ℂ) * a + (Real.cos φ : ℂ) * b =
          (Real.sqrt (a ^ 2 + b ^ 2) : ℂ) := by exact_mod_cast hφ_norm
      have hzero_c : (Real.cos φ : ℂ) * a - (Real.sin φ : ℂ) * b = 0 := by exact_mod_cast hφ_zero
      have hmul : (givensRot idx (Fin.last m) hne φ * G₀).val * B =
          (givensRot idx (Fin.last m) hne φ).val * M₀ := Matrix.mul_assoc _ _ _
      refine ⟨givensRot idx (Fin.last m) hne φ * G₀,
        ⟨givensRot idx (Fin.last m) hne φ, ⟨φ, rfl⟩, G₀, hG₀, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro j; rw [hmul]; by_cases hjk : j.val = k
        · rw [show j.castSucc = idx from Fin.ext hjk, hrow_i, ha_eq, hb_eq, hzero_c,
            Complex.zero_im]
        · rw [hrow_other j.castSucc (by simp [idx, j₀, Fin.ext_iff, hjk])
            (Fin.castSucc_ne_last j)]
          exact him₀ j
      · intro j hj; rw [hmul]; by_cases hjk : j.val = k
        · rw [show j.castSucc = idx from Fin.ext hjk, hrow_i, ha_eq, hb_eq, hzero_c]
        · rw [hrow_other j.castSucc (by simp [idx, j₀, Fin.ext_iff, hjk])
            (Fin.castSucc_ne_last j)]
          exact hzero₀ j (by omega)
      · rw [hmul, hrow_l, ha_eq, hb_eq, hnorm_c]; simp
      · rw [hmul, hrow_l, ha_eq, hb_eq, hnorm_c, Complex.ofReal_re]; exact Real.sqrt_nonneg _
  rcases hstep m le_rfl with ⟨G, hG, _, hzero, hlim, hlre⟩
  refine ⟨G, hG, ?_⟩
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := G.val * B
  have hMu : M ∈ Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
    Submonoid.mul_mem _ (Matrix.specialUnitaryGroup_le_unitaryGroup G.property) hBu
  have hdiag := congr_fun₂ (Matrix.mem_unitaryGroup_iff'.mp hMu) (Fin.last m) (Fin.last m)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_castSucc, Matrix.one_apply_eq] at hdiag
  rw [Finset.sum_eq_zero fun j _ ↦ by simp [M, hzero j j.isLt], zero_add] at hdiag
  let r : ℝ := (M (Fin.last m) (Fin.last m)).re
  have hr_eq : M (Fin.last m) (Fin.last m) = (r : ℂ) := Complex.ext rfl hlim
  change M (Fin.last m) (Fin.last m) = 1; rw [hr_eq] at hdiag ⊢
  have hr_sq : r ^ 2 = 1 := by simpa [sq] using congrArg Complex.re hdiag
  simp [show r = 1 by nlinarith [(show 0 ≤ r from hlre)]]

private def suPhaseSet (m : ℕ) :
    (k : ℕ) → k ≤ m → Set (Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)
  | 0, _ => {1}
  | k + 1, _ =>
    Set.range (suDiagPhase ⟨k, by omega⟩ (Fin.last m) (by simp [Fin.ext_iff]; omega)) *
      suPhaseSet m k (by omega)

private theorem isGoodParamSU_suPhaseSet (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), IsGoodParamSU (m + 1) (suPhaseSet m k hk)
  | 0, _ => isGoodParamSU_one (m + 1)
  | k + 1, _ => isGoodParamSU_mul (isGoodParamSU_suDiagPhase _ _ _)
      (isGoodParamSU_suPhaseSet m k (by omega))

private theorem exists_mem_suPhaseSet_im_zero (m : ℕ) (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ∃ P ∈ suPhaseSet m m le_rfl, ∀ j : Fin m, ((P.val * W) j.castSucc (Fin.last m)).im = 0 := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m), ∃ P ∈ suPhaseSet m k hk,
      ∀ j : Fin m, j.val < k → ((P.val * W) j.castSucc (Fin.last m)).im = 0 := by
    intro k hk; induction k with
    | zero => exact ⟨1, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨P₀, hP₀, him₀⟩
      let idx : Fin (m + 1) := ⟨k, by omega⟩
      have hne : idx ≠ Fin.last m := by simp [idx, Fin.ext_iff]; omega
      let M₀ := P₀.val * W
      rcases exists_exp_mul_eq_norm (M₀ idx (Fin.last m)) with ⟨θ, hθ⟩
      refine ⟨suDiagPhase idx (Fin.last m) hne θ * P₀,
        ⟨suDiagPhase idx (Fin.last m) hne θ, ⟨θ, rfl⟩, P₀, hP₀, rfl⟩, fun j hj ↦ ?_⟩
      rw [Submonoid.coe_mul, Matrix.mul_assoc, coe_suDiagPhase, Matrix.diagonal_mul]
      by_cases hjk : j.val = k
      · rw [show j.castSucc = idx from Fin.ext hjk, Function.update_self]
        change (Complex.exp (θ * Complex.I) * M₀ idx (Fin.last m)).im = 0; rw [hθ]; simp
      · rw [Function.update_of_ne (by simp [idx, Fin.ext_iff, hjk]),
          Function.update_of_ne (Fin.castSucc_ne_last j)]
        simpa [M₀] using him₀ j (by omega)
  rcases hstep m le_rfl with ⟨P, hP, him⟩; exact ⟨P, hP, fun j ↦ him j j.isLt⟩

/-- For every $d \ge 1$, $\mathrm{SU}(d)$ admits a continuous surjective parameterization from
$\mathbb{R}^N$ whose matrix entries have real-analytic real and imaginary parts in each coordinate
separately. -/
theorem exists_surjective_coordAnalytic {d : ℕ} (hd : 1 ≤ d) :
    ∃ (N : ℕ) (Φ : (Fin N → ℝ) → Matrix.specialUnitaryGroup (Fin d) ℂ),
      Function.Surjective Φ ∧ Continuous Φ ∧
        ∀ (x : Fin N → ℝ) (r : Fin N) (p q : Fin d),
          AnalyticOnNhd ℝ
            (fun t : ℝ ↦ (((Φ (Function.update x r t) : Matrix.specialUnitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) p q).re) Set.univ ∧
          AnalyticOnNhd ℝ
            (fun t : ℝ ↦ (((Φ (Function.update x r t) : Matrix.specialUnitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) p q).im) Set.univ := by
  suffices hgood : IsGoodParamSU d Set.univ by
    rcases hgood with ⟨N, Φ, huniv, hcont, hana⟩
    exact ⟨N, Φ, fun g ↦ huniv (Set.mem_univ g), hcont, hana⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero =>
    exact ⟨0, fun _ ↦ 1, fun g _ ↦ ⟨0, (Matrix.SpecialUnitaryGroup.eq_one_fin_one g).symm⟩,
      continuous_const, isCoordAnalyticMat_const 1⟩
  | succ k ih =>
    rcases ih (by omega) with ⟨N₀, Φ₀, hΦ₀_univ, hΦ₀_cont, hΦ₀_ana⟩
    let liftSU : Matrix.specialUnitaryGroup (Fin (k + 1)) ℂ →
        Matrix.specialUnitaryGroup (Fin (k + 1 + 1)) ℂ :=
      fun U ↦ ⟨blockSuccMat U.val, blockSuccMat_mem_specialUnitary U.property⟩
    have hlift_good : IsGoodParamSU (k + 1 + 1) (Set.range liftSU) := by
      refine ⟨N₀, fun x ↦ liftSU (Φ₀ x), ?_, ?_, ?_⟩
      · rintro _ ⟨U, rfl⟩; rcases hΦ₀_univ (Set.mem_univ U) with ⟨x, rfl⟩; exact ⟨x, rfl⟩
      · have hΦ₀_mat : Continuous fun x ↦ (Φ₀ x : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :=
          continuous_subtypeVal.comp hΦ₀_cont
        refine (continuous_matrix fun p q ↦ ?_).subtype_mk
          (fun x ↦ blockSuccMat_mem_specialUnitary (Φ₀ x).property)
        refine Fin.lastCases ?_ (fun i ↦ ?_) p <;> refine Fin.lastCases ?_ (fun j ↦ ?_) q
        · simp [blockSuccMat, blockSuccEquiv, continuous_const]
        · simp [blockSuccMat, blockSuccEquiv, continuous_const]
        · simp [blockSuccMat, blockSuccEquiv, continuous_const]
        · rw [show (fun x ↦ blockSuccMat (Φ₀ x).val i.castSucc j.castSucc) =
              fun x ↦ (Φ₀ x : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) i j by
            ext x; simp [blockSuccMat, blockSuccEquiv]]
          exact (continuous_apply j).comp ((continuous_apply i).comp hΦ₀_mat)
      · intro x r p q
        refine Fin.lastCases ?_ (fun i ↦ ?_) p <;> refine Fin.lastCases ?_ (fun j ↦ ?_) q
        · simp [liftSU, blockSuccMat, blockSuccEquiv, analyticOnNhd_const]
        · simp [liftSU, blockSuccMat, blockSuccEquiv, analyticOnNhd_const]
        · simp [liftSU, blockSuccMat, blockSuccEquiv, analyticOnNhd_const]
        · simpa [liftSU, blockSuccMat, blockSuccEquiv] using hΦ₀_ana x r i j
    let z0 : Fin (k + 1 + 1) := 0
    let lst : Fin (k + 1 + 1) := Fin.last (k + 1)
    have h0l : z0 ≠ lst := by simp [z0, lst, Fin.ext_iff]
    let alignSet : Set (Matrix.specialUnitaryGroup (Fin (k + 1 + 1)) ℂ) :=
      Set.range (suDiagPhase z0 lst h0l) *
        (Set.range (givensRot z0 lst h0l) * Set.range (suDiagPhase z0 lst h0l))
    have halign_good : IsGoodParamSU (k + 1 + 1) alignSet :=
      isGoodParamSU_mul (isGoodParamSU_suDiagPhase z0 lst h0l)
        (isGoodParamSU_mul (isGoodParamSU_givensRot z0 lst h0l)
          (isGoodParamSU_suDiagPhase z0 lst h0l))
    rcases isGoodParamSU_mul (isGoodParamSU_inv (isGoodParamSU_mul
        (isGoodParamSU_givensClearSet (k + 1) (k + 1) le_rfl)
        (isGoodParamSU_mul halign_good (isGoodParamSU_suPhaseSet (k + 1) (k + 1) le_rfl))))
        hlift_good with ⟨N, Φ, hsub, hcont, hana⟩
    refine ⟨N, Φ, fun W _ ↦ hsub ?_, hcont, hana⟩
    rcases exists_mem_suPhaseSet_im_zero (k + 1) W.val with ⟨P, hP, hP_im⟩
    let B₁ : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℂ := P.val * W.val
    rcases exists_exp_mul_eq_norm (B₁ z0 lst) with ⟨α₀, hα₀⟩
    rcases exists_exp_mul_eq_norm (B₁ lst lst) with ⟨α₁, hα₁⟩
    let δ : ℝ := (α₀ - α₁) / 2
    let γ : ℝ := (α₀ + α₁) / 2
    have hexp₀ : Complex.exp (δ * Complex.I) * B₁ z0 lst =
        (‖B₁ z0 lst‖ : ℂ) * Complex.exp ((-γ : ℝ) * Complex.I) := by
      rw [show (δ : ℂ) * Complex.I = (α₀ : ℂ) * Complex.I + ((-γ : ℝ) : ℂ) * Complex.I by
        push_cast; simp [δ, γ]; ring, Complex.exp_add, mul_right_comm, hα₀]
    have hexp₁ : Complex.exp (-(δ * Complex.I)) * B₁ lst lst =
        (‖B₁ lst lst‖ : ℂ) * Complex.exp ((-γ : ℝ) * Complex.I) := by
      rw [show -((δ : ℂ) * Complex.I) = (α₁ : ℂ) * Complex.I + ((-γ : ℝ) : ℂ) * Complex.I by
        push_cast; simp [δ, γ]; ring, Complex.exp_add, mul_right_comm, hα₁]
    rcases exists_cos_sin_clear ‖B₁ z0 lst‖ ‖B₁ lst lst‖ with ⟨φ, hφ_zero, hφ_norm⟩
    let Q : Matrix.specialUnitaryGroup (Fin (k + 1 + 1)) ℂ :=
      suDiagPhase z0 lst h0l (-γ) * (givensRot z0 lst h0l φ * suDiagPhase z0 lst h0l δ)
    have hQ_mem : Q ∈ alignSet := ⟨_, ⟨-γ, rfl⟩, _, ⟨_, ⟨φ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩, rfl⟩
    let B₂ : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℂ := Q.val * B₁
    have hDδ_z0 : ((suDiagPhase z0 lst h0l δ).val * B₁) z0 lst =
        (‖B₁ z0 lst‖ : ℂ) * Complex.exp ((-γ : ℝ) * Complex.I) := by
      rw [coe_suDiagPhase, Matrix.diagonal_mul, Function.update_self]; exact hexp₀
    have hDδ_lst : ((suDiagPhase z0 lst h0l δ).val * B₁) lst lst =
        (‖B₁ lst lst‖ : ℂ) * Complex.exp ((-γ : ℝ) * Complex.I) := by
      rw [coe_suDiagPhase, Matrix.diagonal_mul, Function.update_of_ne h0l.symm,
        Function.update_self]; exact hexp₁
    rcases givensRot_mul_apply_left z0 lst h0l φ ((suDiagPhase z0 lst h0l δ).val * B₁) lst with
      ⟨hG_z0, hG_lst, hG_other⟩
    have hB₂_z0 : B₂ z0 lst = 0 := by
      simp only [B₂, Q, Submonoid.coe_mul, Matrix.mul_assoc]
      rw [coe_suDiagPhase, Matrix.diagonal_mul, Function.update_self, hG_z0, hDδ_z0, hDδ_lst]
      have hsub0 : (Real.cos φ : ℂ) * ‖B₁ z0 lst‖ - (Real.sin φ : ℂ) * ‖B₁ lst lst‖ = 0 := by
        exact_mod_cast hφ_zero
      linear_combination Complex.exp ((-γ : ℝ) * Complex.I) *
        Complex.exp ((-γ : ℝ) * Complex.I) * hsub0
    have hB₂_lst : B₂ lst lst = (Real.sqrt (‖B₁ z0 lst‖ ^ 2 + ‖B₁ lst lst‖ ^ 2) : ℂ) := by
      simp only [B₂, Q, Submonoid.coe_mul, Matrix.mul_assoc]
      rw [coe_suDiagPhase, Matrix.diagonal_mul, Function.update_of_ne h0l.symm,
        Function.update_self, hG_lst, hDδ_z0, hDδ_lst]
      have hadd : (Real.sin φ : ℂ) * ‖B₁ z0 lst‖ + (Real.cos φ : ℂ) * ‖B₁ lst lst‖ =
          (Real.sqrt (‖B₁ z0 lst‖ ^ 2 + ‖B₁ lst lst‖ ^ 2) : ℂ) := by exact_mod_cast hφ_norm
      have hexp : Complex.exp (-((-γ : ℝ) * Complex.I)) *
          Complex.exp ((-γ : ℝ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
      linear_combination hexp * (Real.sqrt (‖B₁ z0 lst‖ ^ 2 + ‖B₁ lst lst‖ ^ 2) : ℂ) +
        Complex.exp (-((-γ : ℝ) * Complex.I)) * Complex.exp ((-γ : ℝ) * Complex.I) * hadd
    have hB₂_im : ∀ j : Fin (k + 1), (B₂ j.castSucc lst).im = 0 := fun j ↦ by
      by_cases hj0 : j.castSucc = z0
      · rw [hj0, hB₂_z0, Complex.zero_im]
      · have hj_lst : j.castSucc ≠ lst := Fin.castSucc_ne_last j
        simp only [B₂, Q, Submonoid.coe_mul, Matrix.mul_assoc]
        rw [coe_suDiagPhase, Matrix.diagonal_mul, Function.update_of_ne hj0,
          Function.update_of_ne hj_lst, Pi.one_apply, one_mul, hG_other j.castSucc hj0 hj_lst,
          coe_suDiagPhase, Matrix.diagonal_mul, Function.update_of_ne hj0,
          Function.update_of_ne hj_lst, Pi.one_apply, one_mul]
        exact hP_im j
    have hB₂_u : B₂ ∈ Matrix.unitaryGroup (Fin (k + 1 + 1)) ℂ :=
      Submonoid.mul_mem _ (Matrix.specialUnitaryGroup_le_unitaryGroup Q.property)
        (Submonoid.mul_mem _ (Matrix.specialUnitaryGroup_le_unitaryGroup P.property)
          (Matrix.specialUnitaryGroup_le_unitaryGroup W.property))
    rcases exists_mem_givensClearSet_last_eq_one (k + 1) hB₂_u hB₂_im
      (by change (B₂ lst lst).im = 0; rw [hB₂_lst]; simp)
      (by change 0 ≤ (B₂ lst lst).re; rw [hB₂_lst, Complex.ofReal_re]; exact Real.sqrt_nonneg _)
      with ⟨G, hG_mem, hG_last⟩
    let M : Matrix.specialUnitaryGroup (Fin (k + 1 + 1)) ℂ := G * (Q * P)
    have hMW_last : (M * W).val lst lst = 1 := by
      simpa [M, B₂, B₁, Submonoid.coe_mul, Matrix.mul_assoc, lst] using hG_last
    rcases exists_blockSuccMat_of_last_eq_one
      (Matrix.specialUnitaryGroup_le_unitaryGroup (M * W).property) hMW_last with
      ⟨U_mat, hUu, hUdet, hMW_eq⟩
    let U : Matrix.specialUnitaryGroup (Fin (k + 1)) ℂ :=
      ⟨U_mat, Matrix.mem_specialUnitaryGroup_iff.mpr
        ⟨hUu, hUdet.trans (Matrix.mem_specialUnitaryGroup_iff.mp (M * W).property).2⟩⟩
    rw [show W = M⁻¹ * liftSU U by
      rw [← (Subtype.ext hMW_eq : M * W = liftSU U), inv_mul_cancel_left]]
    refine ⟨M⁻¹, Set.mem_inv.mpr ?_, liftSU U, ⟨U, rfl⟩, rfl⟩
    rw [inv_inv]; exact ⟨G, hG_mem, Q * P, ⟨Q, hQ_mem, P, hP, rfl⟩, rfl⟩

end Matrix.SpecialUnitaryGroup

/-! ### Phase Factors and Real-Analytic Parameterizations of `U(d)` -/

namespace Matrix.UnitaryGroup

private theorem circleDiag_mem {d : ℕ} (i : Fin d) (z : Circle) :
    Matrix.diagonal (Function.update (1 : Fin d → ℂ) i (z : ℂ)) ∈
      Matrix.unitaryGroup (Fin d) ℂ := by
  refine Matrix.SpecialUnitaryGroup.diagonal_mem_unitary fun k ↦ ?_
  by_cases hki : k = i
  · rw [hki, Function.update_self, Complex.star_def, Complex.mul_conj']
    simp [Circle.norm_coe]
  · simp [hki]

/-- Diagonal unitary matrix in $\mathrm{U}(d)$ with entry $z \in \mathbb{S}^1$ at $(i, i)$ and $1$
elsewhere on the diagonal. -/
def circleDiag {d : ℕ} (i : Fin d) (z : Circle) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal (Function.update (1 : Fin d → ℂ) i (z : ℂ)), circleDiag_mem i z⟩

/-- Matrix coercion of `circleDiag`. -/
@[simp]
theorem coe_circleDiag {d : ℕ} (i : Fin d) (z : Circle) :
    (circleDiag i z : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (Function.update (1 : Fin d → ℂ) i (z : ℂ)) := by rfl

/-- Explicit $2 \times 2$ diagonal form of `circleDiag 0 z`. -/
theorem coe_circleDiag_fin_two_zero (z : Circle) :
    (circleDiag (0 : Fin 2) z : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(z : ℂ), 1] := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [coe_circleDiag]

/-- Diagonal unitary matrix in $\mathrm{U}(d)$ multiplying coordinate $i$ by $e^{i\theta}$. -/
def diagPhase {d : ℕ} (i : Fin d) (θ : ℝ) : Matrix.unitaryGroup (Fin d) ℂ :=
  circleDiag i (Circle.exp θ)

/-- Matrix coercion of `diagPhase`. -/
@[simp]
theorem coe_diagPhase {d : ℕ} (i : Fin d) (θ : ℝ) :
    (diagPhase i θ : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (Function.update (1 : Fin d → ℂ) i (Complex.exp (θ * Complex.I))) := by
  simp [diagPhase, Circle.coe_exp]

private theorem continuous_circleDiag {d : ℕ} (i : Fin d) :
    Continuous (circleDiag i) := by
  refine (continuous_matrix fun p q ↦ ?_).subtype_mk _
  by_cases hpq : p = q
  · rw [← hpq]
    by_cases hpi : p = i
    · rw [hpi]; simp only [Matrix.diagonal_apply_eq, Function.update_self]
      exact continuous_subtypeVal
    · simp [hpi, continuous_const]
  · simp [Matrix.diagonal_apply_ne _ hpq, continuous_const]

private theorem analytic_diagPhase {d : ℕ} (i : Fin d) (p q : Fin d) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ((diagPhase i t : Matrix (Fin d) (Fin d) ℂ) p q).re)
        Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((diagPhase i t : Matrix (Fin d) (Fin d) ℂ) p q).im)
        Set.univ := by
  simp_rw [coe_diagPhase]
  by_cases hpq : p = q
  · rw [← hpq]; simp_rw [Matrix.diagonal_apply_eq]
    by_cases hpi : p = i
    · rw [hpi]; simp_rw [Function.update_self]; exact Matrix.SpecialUnitaryGroup.analytic_exp_I
    · simp_rw [Function.update_of_ne hpi]; exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  · simp_rw [Matrix.diagonal_apply_ne _ hpq]; exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩

/-- For every dimension $d \in \mathbb{N}$, $\mathrm{U}(d)$ admits a continuous surjective
parameterization from $\mathbb{R}^N$ whose matrix entries have real-analytic real and imaginary
parts in each coordinate separately. -/
theorem exists_surjective_coordAnalytic (d : ℕ) :
    ∃ (N : ℕ) (Φ : (Fin N → ℝ) → Matrix.unitaryGroup (Fin d) ℂ),
      Function.Surjective Φ ∧ Continuous Φ ∧
        ∀ (x : Fin N → ℝ) (r : Fin N) (p q : Fin d),
          AnalyticOnNhd ℝ
            (fun t : ℝ ↦ (((Φ (Function.update x r t) : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) p q).re) Set.univ ∧
          AnalyticOnNhd ℝ
            (fun t : ℝ ↦ (((Φ (Function.update x r t) : Matrix.unitaryGroup (Fin d) ℂ) :
              Matrix (Fin d) (Fin d) ℂ) p q).im) Set.univ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun _ ↦ 1, fun g ↦ ⟨0, Subsingleton.elim 1 g⟩, continuous_const,
      Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_const 1⟩
  · rcases Matrix.SpecialUnitaryGroup.exists_surjective_coordAnalytic hd with
      ⟨N, Φ₀, hΦ₀_surj, hΦ₀_cont, hΦ₀_ana⟩
    have hΦ₀_mat : Matrix.SpecialUnitaryGroup.isCoordAnalyticMat
        (fun x ↦ (Φ₀ x : Matrix (Fin d) (Fin d) ℂ)) := hΦ₀_ana
    let i₀ : Fin d := ⟨0, hd⟩
    let incl := Submonoid.inclusion
      (Matrix.specialUnitaryGroup_le_unitaryGroup (n := Fin d) (α := ℂ))
    let Φ : (Fin (1 + N) → ℝ) → Matrix.unitaryGroup (Fin d) ℂ :=
      fun x ↦ diagPhase i₀ (x (Fin.castAdd N 0)) * incl (Φ₀ (x ∘ Fin.natAdd 1))
    refine ⟨1 + N, Φ, ?_, ?_, ?_⟩
    · intro W
      have hdet_sphere : W.val.det ∈ Metric.sphere (0 : ℂ) 1 := by
        have hdet := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp W.property)
        rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
          Matrix.det_one, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_eq_one] at hdet
        have hnn := norm_nonneg W.val.det
        rw [mem_sphere_zero_iff_norm]
        exact (sq_eq_one_iff.mp hdet).resolve_right fun hneg ↦ by linarith
      rcases Circle.exp_surjective ⟨W.val.det, hdet_sphere⟩ with ⟨θ, hθ⟩
      have hexp : Complex.exp (θ * Complex.I) = W.val.det := by
        simpa [Circle.coe_exp] using congrArg Subtype.val hθ
      let S_u : Matrix.unitaryGroup (Fin d) ℂ := (diagPhase i₀ θ)⁻¹ * W
      have hS_det : S_u.val.det = 1 := by
        have hd_det : (diagPhase i₀ θ).val.det = Complex.exp (θ * Complex.I) := by
          rw [coe_diagPhase, Matrix.det_diagonal,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
            Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1],
            mul_one, Function.update_self]
        have hd_inv_det : ((diagPhase i₀ θ)⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).val.det =
            Complex.exp (-(θ * Complex.I)) := by
          change (star (diagPhase i₀ θ).val).det = Complex.exp (-(θ * Complex.I))
          rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hd_det,
            Complex.star_def, ← Complex.exp_conj]; simp
        change (((diagPhase i₀ θ)⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).val * W.val).det = 1
        rw [Matrix.det_mul, hd_inv_det, ← hexp, ← Complex.exp_add]; simp
      rcases hΦ₀_surj
        ⟨S_u.val, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨S_u.property, hS_det⟩⟩ with ⟨y, hy⟩
      have hr : Fin.append (fun _ : Fin 1 ↦ θ) y ∘ Fin.natAdd 1 = y :=
        funext (Fin.append_right (fun _ : Fin 1 ↦ θ) y)
      have hinc : incl (Φ₀ y) = S_u := by rw [hy]; rfl
      refine ⟨Fin.append (fun _ : Fin 1 ↦ θ) y, ?_⟩
      change diagPhase i₀ (Fin.append (fun _ : Fin 1 ↦ θ) y (Fin.castAdd N 0)) *
        incl (Φ₀ (Fin.append (fun _ : Fin 1 ↦ θ) y ∘ Fin.natAdd 1)) = W
      rw [Fin.append_left (fun _ : Fin 1 ↦ θ) y 0, hr, hinc, mul_inv_cancel_left]
    · exact (((continuous_circleDiag i₀).comp Circle.exp.continuous).comp
        (continuous_apply _)).mul
        ((continuous_subtypeVal.comp
          (hΦ₀_cont.comp (continuous_pi fun _ ↦ continuous_apply _))).subtype_mk
            fun x ↦ Matrix.specialUnitaryGroup_le_unitaryGroup (Φ₀ (x ∘ Fin.natAdd 1)).property)
    · exact Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_mul
        (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_comp_injective
          (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_oneParam _ (analytic_diagPhase i₀))
          (Fin.castAdd_injective 1 N))
        (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_comp_injective hΦ₀_mat
          (Fin.natAdd_injective N 1))

end Matrix.UnitaryGroup

/-! ### Haar-Generic Projective Freeness, Entrywise Nonvanishing, and Sharpness -/

namespace Matrix.SpecialUnitaryGroup

private def scalarDefect {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ p : Fin d, ∑ q : Fin d,
    Complex.normSq (A p q - if p = q then A ⟨0, by omega⟩ ⟨0, by omega⟩ else 0)

private theorem scalarDefect_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℂ) :
    scalarDefect hd A = 0 ↔ ∃ c : ℂ, A = c • 1 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  constructor
  · intro h0
    have hall : ∀ p q : Fin d,
        Complex.normSq (A p q - if p = q then A i₀ i₀ else 0) = 0 := fun p q ↦ by
      have hp := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp h0 p (Finset.mem_univ p)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Complex.normSq_nonneg _).mp hp q (Finset.mem_univ q)
    refine ⟨A i₀ i₀, ?_⟩
    ext p q
    have hpq := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hall p q))
    by_cases h : p = q
    · rw [h] at hpq ⊢; simpa using hpq
    · simp [hpq, h]
  · rintro ⟨c, rfl⟩
    refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases h : p = q <;> simp [h]

private theorem continuous_scalarDefect {d : ℕ} (hd : 1 ≤ d) :
    Continuous (scalarDefect hd) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine continuous_finset_sum_aux Finset.univ fun p _ ↦
    continuous_finset_sum_aux Finset.univ fun q _ ↦ ?_
  have hentry : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A p q) :=
    (continuous_apply q).comp (continuous_apply p)
  have hdiag : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦
      if p = q then A i₀ i₀ else 0) := by
    by_cases h : p = q
    · simp only [h, ↓reduceIte]; exact (continuous_apply i₀).comp (continuous_apply i₀)
    · simp [h, continuous_const]
  exact Complex.continuous_normSq.comp (hentry.sub hdiag)

private theorem analyticOnNhd_normSq {N : ℕ} {f : (Fin N → ℝ) → ℂ} (x : Fin N → ℝ) (r : Fin N)
    (hre : AnalyticOnNhd ℝ (fun t ↦ (f (Function.update x r t)).re) Set.univ)
    (him : AnalyticOnNhd ℝ (fun t ↦ (f (Function.update x r t)).im) Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ Complex.normSq (f (Function.update x r t))) Set.univ := by
  rw [show (fun t ↦ Complex.normSq (f (Function.update x r t))) =
      fun t ↦ (f (Function.update x r t)).re * (f (Function.update x r t)).re +
        (f (Function.update x r t)).im * (f (Function.update x r t)).im by
    ext t; simp [Complex.normSq_apply]]
  exact (hre.mul hre).add (him.mul him)

private theorem analyticOnNhd_scalarDefect {N d : ℕ} (hd : 1 ≤ d)
    (Φ : (Fin N → ℝ) → Matrix (Fin d) (Fin d) ℂ) (hΦ : isCoordAnalyticMat Φ)
    (x : Fin N → ℝ) (r : Fin N) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ scalarDefect hd (Φ (Function.update x r t))) Set.univ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine analyticOnNhd_finset_sum Finset.univ fun p _ ↦
    analyticOnNhd_finset_sum Finset.univ fun q _ ↦ ?_
  by_cases hpq : p = q
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h]
    exact analyticOnNhd_normSq (f := fun y ↦ Φ y p q - Φ y i₀ i₀) x r
      ((hΦ x r p q).1.sub (hΦ x r i₀ i₀).1) ((hΦ x r p q).2.sub (hΦ x r i₀ i₀).2)
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq, sub_zero]
    exact analyticOnNhd_normSq (f := fun y ↦ Φ y p q) x r (hΦ x r p q).1 (hΦ x r p q).2

private theorem continuous_freeGroup_lift {X ι H : Type*} [TopologicalSpace X] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {g : X → ι → H}
    (hg : ∀ i : ι, Continuous (fun x ↦ g x i)) (w : FreeGroup ι) :
    Continuous (fun x : X ↦ FreeGroup.lift (g x) w) := by
  refine FreeGroup.induction_on w (by simpa using continuous_const)
    (fun i ↦ by simpa using hg i) (fun i hi ↦ ?_) (fun w₁ w₂ h₁ h₂ ↦ ?_)
  · rw [show (fun x : X ↦ FreeGroup.lift (g x) (FreeGroup.of i)⁻¹) =
      fun x ↦ (FreeGroup.lift (g x) (FreeGroup.of i))⁻¹ by ext x; simp]; exact hi.inv
  · rw [show (fun x : X ↦ FreeGroup.lift (g x) (w₁ * w₂)) =
      fun x ↦ FreeGroup.lift (g x) w₁ * FreeGroup.lift (g x) w₂ by ext x; simp]; exact h₁.mul h₂

private theorem isCoordAnalyticMat_freeGroup_lift_unitary {M d : ℕ} {ι : Type*}
    {g : (Fin M → ℝ) → ι → Matrix.unitaryGroup (Fin d) ℂ}
    (hg : ∀ i : ι, isCoordAnalyticMat (fun x ↦ (g x i : Matrix (Fin d) (Fin d) ℂ)))
    (w : FreeGroup ι) :
    isCoordAnalyticMat
      (fun x : Fin M → ℝ ↦ (FreeGroup.lift (g x) w : Matrix (Fin d) (Fin d) ℂ)) := by
  refine FreeGroup.induction_on w (by simpa using isCoordAnalyticMat_const 1)
    (fun i ↦ by simpa using hg i) (fun i hi ↦ ?_) (fun w₁ w₂ h₁ h₂ ↦ ?_)
  · rw [show (fun x : Fin M → ℝ ↦
        (FreeGroup.lift (g x) (FreeGroup.of i)⁻¹ : Matrix (Fin d) (Fin d) ℂ)) =
      fun x ↦ star (FreeGroup.lift (g x) (FreeGroup.of i) : Matrix (Fin d) (Fin d) ℂ) by
        ext x p q; simp]; exact isCoordAnalyticMat_star hi
  · rw [show (fun x : Fin M → ℝ ↦
        (FreeGroup.lift (g x) (w₁ * w₂) : Matrix (Fin d) (Fin d) ℂ)) =
      fun x ↦ (FreeGroup.lift (g x) w₁ : Matrix (Fin d) (Fin d) ℂ) *
        (FreeGroup.lift (g x) w₂ : Matrix (Fin d) (Fin d) ℂ) by ext x p q; simp]
    exact isCoordAnalyticMat_mul h₁ h₂

private theorem measurePreserving_mul_right_haarProb
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] (h : H) :
    MeasureTheory.MeasurePreserving (· * h) (TauCeti.haarProb H) (TauCeti.haarProb H) :=
  ⟨(continuous_id.mul continuous_const).measurable,
    MeasureTheory.map_mul_right_eq_self (TauCeti.haarProb H) h⟩

private theorem ae_lift_ne_smul_one_of_surjective_coordAnalytic
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.IsFiniteMeasure μ]
    (hright : ∀ h : G, MeasureTheory.MeasurePreserving (· * h) μ μ)
    {d M : ℕ} (hd1 : 1 ≤ d) {Ψ : (Fin M → ℝ) → G}
    (hΨ_cont : Continuous Ψ) (hΨ_surj : Function.Surjective Ψ)
    {ι : Type*} [Countable ι] (gen : G → ι → Matrix.unitaryGroup (Fin d) ℂ)
    (hgen_cont : ∀ i : ι, Continuous (fun g ↦ gen g i))
    (hgen_ana : ∀ (g : G) (i : ι),
      isCoordAnalyticMat (fun x ↦ (gen (g * Ψ x) i : Matrix (Fin d) (Fin d) ℂ)))
    (hwit : ∃ g₀ : G, ∀ w : FreeGroup ι, w ≠ 1 →
      ¬∃ c : ℂ, (FreeGroup.lift (gen g₀) w : Matrix (Fin d) (Fin d) ℂ) = c • 1) :
    ∀ᵐ g ∂μ, ∀ w : FreeGroup ι, w ≠ 1 →
      ¬∃ c : ℂ, (FreeGroup.lift (gen g) w : Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  have : Countable (FreeGroup ι) := Quot.mk_surjective.countable
  rcases hwit with ⟨g₀, hg₀⟩
  rw [eventually_countable_forall]; intro w
  by_cases hw : w = 1
  · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hw hne
  · let F : G → ℝ := fun g ↦
      scalarDefect hd1 (FreeGroup.lift (gen g) w : Matrix (Fin d) (Fin d) ℂ)
    have hnull : μ {g : G | F g = 0} = 0 :=
      MeasureTheory.measure_eq_zero_of_surjective_coordAnalytic hright hΨ_cont hΨ_surj
        ((continuous_scalarDefect hd1).comp (continuous_subtypeVal.comp
          (continuous_freeGroup_lift hgen_cont w)))
        (fun g x r ↦ analyticOnNhd_scalarDefect hd1
          (fun y ↦ (FreeGroup.lift (gen (g * Ψ y)) w : Matrix (Fin d) (Fin d) ℂ))
          (isCoordAnalyticMat_freeGroup_lift_unitary (hgen_ana g) w) x r)
        ⟨g₀, (scalarDefect_eq_zero_iff hd1 _).not.mpr (hg₀ w hw)⟩
    have hae : ∀ᵐ g ∂μ, F g ≠ 0 := by
      rw [MeasureTheory.ae_iff, show {g : G | ¬F g ≠ 0} = {g : G | F g = 0} by ext g; simp]
      exact hnull
    exact hae.mono fun g hg _ ↦ (scalarDefect_eq_zero_iff hd1 _).not.mp hg

private theorem ae_pi_haarProb_lift_ne_smul_one
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    {d N : ℕ} (hd1 : 1 ≤ d)
    (ιH : H →* Matrix.unitaryGroup (Fin d) ℂ) (hιH_cont : Continuous ιH)
    {Φ : (Fin N → ℝ) → H} (hΦ_surj : Function.Surjective Φ) (hΦ_cont : Continuous Φ)
    (hΦ_ana : isCoordAnalyticMat (fun x ↦ (ιH (Φ x) : Matrix (Fin d) (Fin d) ℂ)))
    {ι : Type*} [Fintype ι]
    (hwit : ∃ u₀ : ι → H, ∀ w : FreeGroup ι, w ≠ 1 →
      ¬∃ c : ℂ, (ιH (FreeGroup.lift u₀ w) : Matrix (Fin d) (Fin d) ℂ) = c • 1) :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦ TauCeti.haarProb H),
      ∀ w : FreeGroup ι, w ≠ 1 →
        ¬∃ c : ℂ, (ιH (FreeGroup.lift u w) : Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  let e : ι × Fin N ≃ Fin (Fintype.card ι * N) :=
    ((Fintype.equivFin ι).prodCongr (Equiv.refl (Fin N))).trans finProdFinEquiv
  let Ψ : (Fin (Fintype.card ι * N) → ℝ) → (ι → H) := fun x i ↦ Φ (fun r ↦ x (e (i, r)))
  have hΨ_cont : Continuous Ψ :=
    continuous_pi fun i ↦ hΦ_cont.comp (continuous_pi fun r ↦ continuous_apply _)
  have hΨ_surj : Function.Surjective Ψ := fun g ↦ by
    choose y hy using fun i ↦ hΦ_surj (g i)
    exact ⟨fun m ↦ y (e.symm m).1 (e.symm m).2, by ext i; simp [Ψ, hy]⟩
  have hhom : ∀ u : ι → H, ∀ w : FreeGroup ι,
      FreeGroup.lift (fun i ↦ ιH (u i)) w = ιH (FreeGroup.lift u w) := fun u w ↦
    DFunLike.congr_fun (by ext i; simp : FreeGroup.lift (fun i ↦ ιH (u i)) =
      ιH.comp (FreeGroup.lift u)) w
  simp_rw [← hhom]
  refine ae_lift_ne_smul_one_of_surjective_coordAnalytic
    (fun g ↦ MeasureTheory.measurePreserving_pi _ _ fun i ↦
      measurePreserving_mul_right_haarProb (g i))
    hd1 hΨ_cont hΨ_surj (fun u i ↦ ιH (u i))
    (fun i ↦ hιH_cont.comp (continuous_apply i))
    (fun g i ↦ ?_)
    (by rcases hwit with ⟨u₀, hu₀⟩; exact ⟨u₀, fun w hw ↦ by rw [hhom]; exact hu₀ w hw⟩)
  rw [show (fun y : Fin (Fintype.card ι * N) → ℝ ↦
      (ιH ((g * Ψ y) i) : Matrix (Fin d) (Fin d) ℂ)) =
    fun y ↦ (ιH (g i) : Matrix (Fin d) (Fin d) ℂ) *
      (ιH (Φ (fun k ↦ y (e (i, k)))) : Matrix (Fin d) (Fin d) ℂ) by ext y p q; simp [Ψ]]
  exact isCoordAnalyticMat_mul (isCoordAnalyticMat_const _)
    (isCoordAnalyticMat_comp_injective hΦ_ana fun _ _ h ↦
      ((Prod.mk.injEq ..).mp (e.injective h)).2)

/-- **Epstein's theorem for $\mathrm{SU}(d)$ (projective freeness)**: for $d \ge 2$ and any finite
index type $\iota$, almost every tuple $u : \iota \to \mathrm{SU}(d)$ with respect to product Haar
probability measure sends no nontrivial element of $\mathrm{FreeGroup}(\iota)$ to a scalar matrix
$c \cdot I_d$. -/
theorem ae_forall_lift_ne_smul_one {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin d) ℂ)),
      ∀ w : FreeGroup ι, w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift u w : Matrix.specialUnitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  have : SecondCountableTopology (Matrix.specialUnitaryGroup (Fin d) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin d) (Fin d) ℂ) Subtype.val
  rcases exists_surjective_coordAnalytic (by omega : 1 ≤ d) with ⟨N, Φ, hsurj, hcont, hana⟩
  exact ae_pi_haarProb_lift_ne_smul_one (by omega)
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
    (continuous_subtypeVal.subtype_mk _) hsurj hcont hana (exists_lift_ne_smul_one hd ι)

/-- **Epstein's theorem for $\mathrm{SU}(d)$ (injective free lift)**: for $d \ge 2$ and any finite
index type $\iota$, `FreeGroup.lift u` is injective for product-Haar-almost every tuple
$u : \iota \to \mathrm{SU}(d)$. -/
theorem ae_injective_freeGroup_lift {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin d) ℂ)),
      Function.Injective (FreeGroup.lift u) :=
  (ae_forall_lift_ne_smul_one hd ι).mono fun _ hu ↦ injective_of_lift_ne_smul_one hu

/-- **Epstein's theorem for $\mathrm{SU}(d)$ (free subgroup generation)**: for $d \ge 2$ and any
finite index type $\iota$, the subgroup generated by $u : \iota \to \mathrm{SU}(d)$ is free for
product-Haar-almost every $u$. -/
theorem ae_isFreeGroup_range {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin d) ℂ)),
      IsFreeGroup (FreeGroup.lift u).range :=
  (ae_injective_freeGroup_lift hd ι).mono fun _ hu ↦ FreeGroup.isFreeGroup_range_of_injective hu

/-- In dimension $d = 1$, `FreeGroup.lift u` fails to be injective on a set of full Haar measure
for every nonempty finite index type $\iota$. -/
theorem not_ae_injective_freeGroup_fin_one {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬(∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.specialUnitaryGroup (Fin 1) ℂ)),
      Function.Injective (FreeGroup.lift u)) := by
  intro hae; rcases hae.exists with ⟨u, hu⟩
  exact not_injective_freeGroup_fin_one (FreeGroup.lift u) hu

end Matrix.SpecialUnitaryGroup

namespace Matrix.UnitaryGroup

/-- **Epstein's theorem for $\mathrm{U}(d)$ (projective freeness)**: for $d \ge 2$ and any finite
index type $\iota$, almost every tuple $u : \iota \to \mathrm{U}(d)$ with respect to product Haar
probability measure sends no nontrivial element of $\mathrm{FreeGroup}(\iota)$ to a scalar matrix
$c \cdot I_d$. -/
theorem ae_forall_lift_ne_smul_one {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)),
      ∀ w : FreeGroup ι, w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift u w : Matrix.unitaryGroup (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ) = c • 1 := by
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin d) (Fin d) ℂ) Subtype.val
  rcases exists_surjective_coordAnalytic d with ⟨N, Φ, hsurj, hcont, hana⟩
  exact Matrix.SpecialUnitaryGroup.ae_pi_haarProb_lift_ne_smul_one (by omega)
    (MonoidHom.id _) continuous_id hsurj hcont hana (exists_lift_ne_smul_one hd ι)

/-- **Epstein's theorem for $\mathrm{U}(d)$ (injective free lift)**: for $d \ge 2$ and any finite
index type $\iota$, `FreeGroup.lift u` is injective for product-Haar-almost every tuple
$u : \iota \to \mathrm{U}(d)$. -/
theorem ae_injective_freeGroup_lift {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)),
      Function.Injective (FreeGroup.lift u) :=
  (ae_forall_lift_ne_smul_one hd ι).mono fun _ hu ↦ injective_of_lift_ne_smul_one hu

/-- **Epstein's theorem for $\mathrm{U}(d)$ (free subgroup generation)**: for $d \ge 2$ and any
finite index type $\iota$, the subgroup generated by $u : \iota \to \mathrm{U}(d)$ is free for
product-Haar-almost every $u$. -/
theorem ae_isFreeGroup_range {d : ℕ} (hd : 2 ≤ d) (ι : Type*) [Fintype ι] :
    ∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)),
      IsFreeGroup (FreeGroup.lift u).range :=
  (ae_injective_freeGroup_lift hd ι).mono fun _ hu ↦ FreeGroup.isFreeGroup_range_of_injective hu

/-- For every dimension $d \in \mathbb{N}$, Haar-almost every unitary matrix $v \in \mathrm{U}(d)$
has all matrix entries nonzero. -/
theorem ae_forall_entry_ne_zero (d : ℕ) :
    ∀ᵐ (v : Matrix.unitaryGroup (Fin d) ℂ) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ),
      ∀ i j : Fin d, (v : Matrix (Fin d) (Fin d) ℂ) i j ≠ 0 := by
  rcases exists_surjective_coordAnalytic d with ⟨N, Φ, hΦ_surj, hΦ_cont, hΦ_ana⟩
  have hΦ_mat : Matrix.SpecialUnitaryGroup.isCoordAnalyticMat
      (fun x ↦ (Φ x : Matrix (Fin d) (Fin d) ℂ)) := hΦ_ana
  rw [eventually_countable_forall]; intro i
  rw [eventually_countable_forall]; intro j
  let P_mat : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun r s ↦ if r = Equiv.swap i j s then 1 else 0
  have hP_mem : P_mat ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext p q
    simp only [P_mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single ((Equiv.swap i j).symm p)]
    · by_cases hpq : p = q
      · subst q; simp
      · simp [hpq, Ne.symm hpq]
    · intro s _ hs
      have hne : p ≠ Equiv.swap i j s := fun hp ↦ hs ((Equiv.swap i j).symm_apply_eq.mpr hp).symm
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  let F : Matrix.unitaryGroup (Fin d) ℂ → ℝ := fun v ↦ Complex.normSq (v.val i j)
  let μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin d) ℂ)
  have hnull : μ {v : Matrix.unitaryGroup (Fin d) ℂ | F v = 0} = 0 := by
    refine MeasureTheory.measure_eq_zero_of_surjective_coordAnalytic
      Matrix.SpecialUnitaryGroup.measurePreserving_mul_right_haarProb hΦ_cont hΦ_surj
      (Complex.continuous_normSq.comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)))
      (fun g x r ↦ ?_)
      ⟨⟨P_mat, hP_mem⟩, by simp [F, P_mat]⟩
    have hprod := Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_mul
      (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_const g.val) hΦ_mat x r i j
    exact Matrix.SpecialUnitaryGroup.analyticOnNhd_normSq
      (f := fun y ↦ (g.val * (Φ y).val) i j) x r hprod.1 hprod.2
  have hae : ∀ᵐ v ∂μ, F v ≠ 0 := by
    rw [MeasureTheory.ae_iff,
      show {v : Matrix.unitaryGroup (Fin d) ℂ | ¬F v ≠ 0} =
        {v : Matrix.unitaryGroup (Fin d) ℂ | F v = 0} by ext v; simp]
    exact hnull
  exact hae.mono fun v hv ↦ Complex.normSq_eq_zero.not.mp hv

/-- For Haar-almost every pair $(z, v) \in \mathbb{S}^1 \times \mathrm{U}(2)$, the pair
$(v,\, \mathrm{diag}(z, 1) v)$ generates a projectively free rank-two subgroup of $\mathrm{U}(2)$.
-/
theorem ae_circle_diag_mul_lift_ne_smul_one :
    ∀ᵐ p ∂(TauCeti.haarProb Circle).prod
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)),
      ∀ w : FreeGroup (Fin 2), w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift ![p.2, circleDiag 0 p.1 * p.2] w : Matrix.unitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := by
  rcases exists_surjective_coordAnalytic 2 with ⟨N, Φ, hΦ_surj, hΦ_cont, hΦ_ana⟩
  have hΦ_mat : Matrix.SpecialUnitaryGroup.isCoordAnalyticMat
      (fun x ↦ (Φ x : Matrix (Fin 2) (Fin 2) ℂ)) := hΦ_ana
  rcases exists_diagonal_exp_lift_ne_smul_one with ⟨φ₀, d₀, v₀, hd₀_coe, _, hmul_free, _⟩
  have hd₀_eq : d₀ = circleDiag 0 (Circle.exp φ₀) :=
    Subtype.ext (by rw [hd₀_coe, coe_circleDiag_fin_two_zero, Circle.coe_exp])
  let Ψ : (Fin (1 + N) → ℝ) → Circle × Matrix.unitaryGroup (Fin 2) ℂ :=
    fun x ↦ (Circle.exp (x (Fin.castAdd N 0)), Φ (x ∘ Fin.natAdd 1))
  have hΨ_cont : Continuous Ψ := (Circle.exp.continuous.comp (continuous_apply _)).prodMk
    (hΦ_cont.comp (continuous_pi fun _ ↦ continuous_apply _))
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨z, v⟩; rcases Circle.exp_surjective z with ⟨θ, rfl⟩; rcases hΦ_surj v with ⟨y, rfl⟩
    have hr : Fin.append (fun _ : Fin 1 ↦ θ) y ∘ Fin.natAdd 1 = y :=
      funext (Fin.append_right (fun _ : Fin 1 ↦ θ) y)
    refine ⟨Fin.append (fun _ : Fin 1 ↦ θ) y, ?_⟩
    change (Circle.exp (Fin.append (fun _ : Fin 1 ↦ θ) y (Fin.castAdd N 0)),
      Φ (Fin.append (fun _ : Fin 1 ↦ θ) y ∘ Fin.natAdd 1)) = (Circle.exp θ, Φ y)
    rw [Fin.append_left (fun _ : Fin 1 ↦ θ) y 0, hr]
  refine Matrix.SpecialUnitaryGroup.ae_lift_ne_smul_one_of_surjective_coordAnalytic
    (fun h ↦ (Matrix.SpecialUnitaryGroup.measurePreserving_mul_right_haarProb h.1).prod
      (Matrix.SpecialUnitaryGroup.measurePreserving_mul_right_haarProb h.2))
    (by omega) hΨ_cont hΨ_surj (fun p ↦ ![p.2, circleDiag 0 p.1 * p.2])
    (fun i ↦ by
      fin_cases i
      · exact continuous_snd
      · exact ((continuous_circleDiag 0).comp continuous_fst).mul continuous_snd)
    (fun g i ↦ ?_) ⟨(Circle.exp φ₀, v₀), hd₀_eq ▸ hmul_free⟩
  have hv_ana : Matrix.SpecialUnitaryGroup.isCoordAnalyticMat
      (fun y : Fin (1 + N) → ℝ ↦ (g.2 * (Ψ y).2 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_mul
      (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_const _)
      (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_comp_injective hΦ_mat
        (Fin.natAdd_injective N 1))
  have hd_ana : Matrix.SpecialUnitaryGroup.isCoordAnalyticMat
      (fun y : Fin (1 + N) → ℝ ↦
        (circleDiag (0 : Fin 2) (g.1 * (Ψ y).1) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [show (fun y : Fin (1 + N) → ℝ ↦
          (circleDiag (0 : Fin 2) (g.1 * (Ψ y).1) : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun y ↦ (circleDiag (0 : Fin 2) g.1 : Matrix (Fin 2) (Fin 2) ℂ) *
          (diagPhase (0 : Fin 2) ((y ∘ Fin.castAdd N) 0) : Matrix (Fin 2) (Fin 2) ℂ) by
      ext y p q; fin_cases p <;> fin_cases q <;>
        simp [Ψ, coe_circleDiag, coe_diagPhase, Circle.coe_exp]]
    exact Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_mul
      (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_const _)
      (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_comp_injective
        (Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_oneParam _ (analytic_diagPhase 0))
        (Fin.castAdd_injective 1 N))
  fin_cases i
  · simpa using hv_ana
  · simpa [Submonoid.coe_mul] using
      Matrix.SpecialUnitaryGroup.isCoordAnalyticMat_mul hd_ana hv_ana

/-- In dimension $d = 1$, projective freeness fails on a set of full Haar measure for every
nonempty finite index type $\iota$. -/
theorem not_ae_forall_lift_ne_smul_one_fin_one {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬(∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : ι ↦
      TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ)),
      ∀ w : FreeGroup ι, w ≠ 1 →
        ¬∃ c : ℂ,
          ((FreeGroup.lift u w : Matrix.unitaryGroup (Fin 1) ℂ) :
            Matrix (Fin 1) (Fin 1) ℂ) = c • 1) := by
  intro hae; rcases hae.exists with ⟨u, hu⟩; inhabit ι
  have hne : FreeGroup.of (default : ι) ≠ 1 := fun h ↦ by
    have h1 := congrArg (FreeGroup.lift fun _ : ι ↦ Multiplicative.ofAdd (1 : ℤ)) h
    simp at h1
  exact hu (FreeGroup.of default) hne
    (exists_eq_smul_one_fin_one (FreeGroup.lift u (FreeGroup.of default)))

/-- In dimension $d = 1$, rank-two free group lifts into $\mathrm{U}(1)$ fail to be injective on
a set of full Haar measure. -/
theorem not_ae_injective_freeGroup_fin_two_fin_one :
    ¬(∀ᵐ u ∂(MeasureTheory.Measure.pi fun _ : Fin 2 ↦
      TauCeti.haarProb (Matrix.unitaryGroup (Fin 1) ℂ)),
      Function.Injective (FreeGroup.lift u)) := by
  intro hae; rcases hae.exists with ⟨u, hu⟩
  exact not_injective_freeGroup_fin_two_fin_one (FreeGroup.lift u) hu

end Matrix.UnitaryGroup

end
