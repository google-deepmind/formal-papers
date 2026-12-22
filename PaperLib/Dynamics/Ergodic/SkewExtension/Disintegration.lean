/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.SkewExtension.Basic

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Rokhlin Disintegration and Cocycles for Skew-Product Automorphisms

Building on `PaperLib.Dynamics.Ergodic.SkewExtension.Basic`, this module establishes under
standard Lean axioms:
1. **Rokhlin fiber disintegration**: every `R ∈ skewExtensions S` on a standard probability space
   is realized as `skewProdAut S τ hτ` (`MeasureAlgebraAut.exists_fiberAut_of_mem_skewExtensions`).
2. **Skew-product cocycles and power-distance integral identities**:
   `MeasureAlgebraAut.skewCocycle`, `MeasureAlgebraAut.skewProdAut_pow`,
   `MeasureAlgebraAut.integral_dist_pow_skewProdAut_sndProd`, and
   `MeasureAlgebraAut.integral_dist_inv_pow_skewProdAut_sndProd`.
3. **Nontriviality witnesses**: `MeasureTheory.exists_nontrivial_skewExtension_witnesses` on
   `(UnitAddCircle, AddCircle.haarAddCircle)`.

## Main definitions

- `MeasureTheory.MeasureAlgebraAut.skewCocycle`: recursive dynamical cocycle
  `n ↦ τ (s^[n - 1] x) * ... * τ (s x) * τ x` over a map `s : Ω → Ω` and fiber map
  `τ : Ω → MeasureAlgebraAut μ`.

## Main results

- `MeasureTheory.MeasureAlgebraAut.exists_fiberAut_of_mem_skewExtensions`: Rokhlin fiber
  disintegration realizing any skew-product extension `R ∈ skewExtensions S` via a measurable
  fiber map `τ : Ω → MeasureAlgebraAut μ`.
- `MeasureTheory.MeasureAlgebraAut.skewCocycle_zero`,
  `MeasureTheory.MeasureAlgebraAut.skewCocycle_succ`,
  `MeasureTheory.MeasureAlgebraAut.skewCocycle_one`,
  `MeasureTheory.MeasureAlgebraAut.skewCocycle_add`,
  `MeasureTheory.MeasureAlgebraAut.measurable_skewCocycle`,
  `MeasureTheory.MeasureAlgebraAut.skewCocycle_coboundary`,
  `MeasureTheory.MeasureAlgebraAut.skewCocycle_congr_ae`: algebraic, measurability, coboundary,
  and a.e.-congruence properties of `skewCocycle`.
- `MeasureTheory.MeasureAlgebraAut.skewProdAut_pow`,
  `MeasureTheory.MeasureAlgebraAut.integral_dist_pow_skewProdAut_sndProd`,
  `MeasureTheory.MeasureAlgebraAut.integral_dist_inv_pow_skewProdAut_sndProd`: powers of
  `skewProdAut` and $L^1$ fiber-distance integral formulas.
- `MeasureTheory.exists_nontrivial_skewExtension_witnesses`: nontriviality witnesses on the
  unit circle with normalized Haar measure.

## References

- Eli Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs, vol. 101,
  American Mathematical Society, Providence, RI, 2003, doi:10.1090/surv/101.
- Alexander S. Kechris, *Global Aspects of Ergodic Group Actions*, Mathematical Surveys and
  Monographs, vol. 160, American Mathematical Society, Providence, RI, 2010,
  doi:10.1090/surv/160.
- Daniel J. Rudolph, *Fundamentals of Measurable Dynamics: Ergodic Theory on Lebesgue Spaces*,
  Clarendon Press, Oxford, 1990.
- Manfred Einsiedler and Thomas Ward, *Ergodic Theory with a view towards Number Theory*,
  Graduate Texts in Mathematics, vol. 259, Springer-Verlag, London, 2011,
  doi:10.1007/978-0-85729-021-2.
* D. K. Kozyreva, V. V. Ryzhikov, *Generic extensions are recurrent for aperiodic probability
  automorphisms*, arXiv:2510.16006 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

namespace MeasureAlgebraAut

/-! #### Disintegration and Almost-Everywhere Uniqueness -/

section Disintegration

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private noncomputable def evalDenseAutPair
    (d : ℕ → MeasureAlgebra μ) (Φ : MeasureAlgebraAut μ) :
    (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ) :=
  (fun n ↦ Φ (d n), fun n ↦ Φ⁻¹ (d n))

omit [StandardBorelSpace Ω] in
private lemma isInducing_evalDenseAutPair {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d) :
    IsInducing (evalDenseAutPair (μ := μ) d) := by
  refine isInducing_iff_nhds.mpr fun Φ₀ ↦ le_antisymm ?_ ?_
  · exact ((continuous_pi fun n ↦ continuous_eval (d n)).prodMk
      (continuous_pi fun n ↦ (continuous_eval (d n)).comp continuous_inv)).continuousAt.le_comap
  · rw [isInducing_coeFn.nhds_eq_comap, ← Filter.tendsto_iff_comap, tendsto_pi_nhds]
    intro a; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ a)
      (ε / 3) (by positivity)
    have hn' : dist (d n) a < ε / 3 := by rwa [dist_comm]
    have hcont_n : Tendsto (fun Φ : MeasureAlgebraAut μ ↦ Φ (d n))
        (comap (evalDenseAutPair (μ := μ) d) (𝓝 (evalDenseAutPair d Φ₀))) (𝓝 (Φ₀ (d n))) :=
      (((continuous_apply n).comp continuous_fst).continuousAt
        (x := evalDenseAutPair d Φ₀)).tendsto.comp tendsto_comap
    filter_upwards [Metric.tendsto_nhds.mp hcont_n (ε / 3) (by positivity)] with Φ hΦ
    calc dist (Φ a) (Φ₀ a)
        ≤ dist (Φ a) (Φ (d n)) + dist (Φ (d n)) (Φ₀ (d n)) + dist (Φ₀ (d n)) (Φ₀ a) :=
          dist_triangle4 _ _ _ _
      _ = dist a (d n) + dist (Φ (d n)) (Φ₀ (d n)) + dist (d n) a := by
          rw [Φ.dist_apply, Φ₀.dist_apply]
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hn hΦ) hn'
      _ = ε := by ring

omit [StandardBorelSpace Ω] in
private lemma measurable_slice_mk (μ : Measure Ω) [IsFiniteMeasure μ]
    [SeparableSpace (MeasureAlgebra μ)] (E : Set (Ω × Ω)) (hE : MeasurableSet E) :
    @Measurable Ω (MeasureAlgebra μ) _ (borel (MeasureAlgebra μ))
      (fun x : Ω ↦ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E) (measurable_prodMk_left hE)) := by
  let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
  have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
  let d := denseSeq (MeasureAlgebra μ)
  have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
  let φ : Ω → MeasureAlgebra μ :=
    fun x ↦ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E) (measurable_prodMk_left hE)
  have hdist_meas : ∀ m : ℕ, Measurable (fun x : Ω ↦ dist (φ x) (d m)) := fun m ↦ by
    have hS : MeasurableSet (E ∆ (univ ×ˢ (Quotient.out (d m)).val)) :=
      hE.symmDiff
        ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod (Quotient.out (d m)).property)
    have hd_eq :
        MeasureAlgebra.mk μ (Quotient.out (d m)).val (Quotient.out (d m)).property = d m :=
      Quotient.out_eq (d m)
    have hfn : (fun x : Ω ↦ dist (φ x) (d m)) =
        fun x : Ω ↦ (μ (Prod.mk x ⁻¹' (E ∆ (univ ×ˢ (Quotient.out (d m)).val)))).toReal := by
      ext x
      calc dist (φ x) (d m)
          = dist (φ x)
              (MeasureAlgebra.mk μ (Quotient.out (d m)).val (Quotient.out (d m)).property) :=
              congrArg (dist (φ x)) hd_eq.symm
        _ = (μ ((Prod.mk x ⁻¹' E) ∆ (Quotient.out (d m)).val)).toReal := by
              rw [MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
        _ = (μ (Prod.mk x ⁻¹' (E ∆ (univ ×ˢ (Quotient.out (d m)).val)))).toReal := by
              congr 2; ext y; simp [mem_symmDiff]
    rw [hfn]; exact (measurable_measure_prodMk_left hS).ennreal_toReal
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hU_eq : U = ⋃ (m : ℕ) (q : ℚ)
      (_ : 0 < q ∧ Metric.ball (d m) (q : ℝ) ⊆ U), Metric.ball (d m) (q : ℝ) := by
    ext z; simp only [mem_iUnion, exists_prop]
    refine ⟨fun hz ↦ ?_, fun ⟨_, _, ⟨_, hsub⟩, hmem⟩ ↦ hsub hmem⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_pos_rat_lt (half_pos hε)
    obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ mem_univ z) (q : ℝ)
      (by exact_mod_cast hq_pos)
    refine ⟨m, q, ⟨hq_pos, fun y hy ↦ hball ?_⟩, ?_⟩
    · calc dist y z ≤ dist y (d m) + dist (d m) z := dist_triangle _ _ _
        _ < (q : ℝ) + (q : ℝ) := by rw [dist_comm (d m) z]; exact add_lt_add hy hm
        _ < ε / 2 + ε / 2 := add_lt_add hq_lt hq_lt
        _ = ε := add_halves ε
    · rwa [Metric.mem_ball]
  rw [hU_eq]; simp only [preimage_iUnion]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hpre_ball : φ ⁻¹' Metric.ball (d m) (q : ℝ) =
      (fun x ↦ dist (φ x) (d m)) ⁻¹' Iio (q : ℝ) := by ext x; simp [Metric.mem_ball]
  rw [hpre_ball]; exact hdist_meas m measurableSet_Iio

omit [StandardBorelSpace Ω] in
private lemma lintegral_slice_symmDiff (μ : Measure Ω) [IsFiniteMeasure μ]
    (E₁ E₂ : Set (Ω × Ω)) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (C : Set Ω) (hC : MeasurableSet C) :
    ∫⁻ x in C, edist
      (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E₁) (measurable_prodMk_left hE₁))
      (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' E₂) (measurable_prodMk_left hE₂)) ∂μ =
      (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) ⊓
        (MeasureAlgebra.mk (μ.prod μ) E₁ hE₁ ∆ MeasureAlgebra.mk (μ.prod μ) E₂ hE₂)).measure := by
  rw [MeasureAlgebra.fstProd_mk, ← MeasureAlgebra.mk_symmDiff, ← MeasureAlgebra.mk_inter,
    MeasureAlgebra.measure_mk,
    Measure.prod_apply ((hC.prod MeasurableSet.univ).inter (hE₁.symmDiff hE₂)),
    ← lintegral_indicator hC]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx, MeasureAlgebra.edist_mk_mk]; congr 1; ext y; simp [hx, mem_symmDiff]
  · rw [indicator_of_notMem hx]
    have hemp : Prod.mk x ⁻¹' ((C ×ˢ univ) ∩ (E₁ ∆ E₂)) = ∅ := by ext y; simp [hx]
    rw [hemp, measure_empty]

omit [StandardBorelSpace Ω] in
private lemma ae_slice_measure_eq_const (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : Set (Ω × Ω)) (hE : MeasurableSet E) (c : ℝ≥0∞)
    (hset : ∀ (C : Set Ω) (hC : MeasurableSet C),
      (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) ⊓
        MeasureAlgebra.mk (μ.prod μ) E hE).measure = μ C * c) :
    (fun x : Ω ↦ μ (Prod.mk x ⁻¹' E)) =ᵐ[μ] fun _ ↦ c := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_measure_prodMk_left hE)
    measurable_const fun C hC _ ↦ ?_
  rw [setLIntegral_const, mul_comm, ← hset C hC, MeasureAlgebra.fstProd_mk,
    ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    Measure.prod_apply ((hC.prod MeasurableSet.univ).inter hE), ← lintegral_indicator hC]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]; congr 1; ext y; simp [hx]
  · rw [indicator_of_notMem hx]
    have hemp : Prod.mk x ⁻¹' ((C ×ˢ univ) ∩ E) = ∅ := by ext y; simp [hx]
    rw [hemp, measure_empty]

omit [StandardBorelSpace Ω] in
private lemma measureAlgebra_measure_ne_top (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : a.measure ≠ ∞ := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ A

omit [StandardBorelSpace Ω] in
private lemma continuous_measure_toReal (μ : Measure Ω) [IsFiniteMeasure μ] :
    Continuous (fun a : MeasureAlgebra μ ↦ a.measure.toReal) := by
  have heq : (fun a : MeasureAlgebra μ ↦ a.measure.toReal) = fun a ↦ dist a ⊥ := by
    ext a; rw [MeasureAlgebra.dist_eq, symmDiff_bot]
  exact heq ▸ continuous_id.dist continuous_const

omit [StandardBorelSpace Ω] in
private lemma measureAlgebra_le_iff_edist_add_measure (a b : MeasureAlgebra μ) :
    a ≤ b ↔ edist a b + a.measure = b.measure := by
  have hb : b.measure = (a ⊓ b).measure + (b \ a).measure := by
    conv_lhs => rw [show b = (a ⊓ b) ⊔ (b \ a) by rw [inf_comm, sup_inf_sdiff]]
    exact MeasureAlgebra.measure_sup_of_disjoint (by rw [inf_comm]; exact disjoint_inf_sdiff)
  have ha : a.measure = (a ⊓ b).measure + (a \ b).measure := by
    conv_lhs => rw [show a = (a ⊓ b) ⊔ (a \ b) from (sup_inf_sdiff a b).symm]
    exact MeasureAlgebra.measure_sup_of_disjoint disjoint_inf_sdiff
  have hab : (a ∆ b).measure = (a \ b).measure + (b \ a).measure := by
    rw [symmDiff_def]
    exact MeasureAlgebra.measure_sup_of_disjoint (disjoint_sdiff_self_left.mono_right sdiff_le)
  have hfin_b : b.measure ≠ ∞ := measureAlgebra_measure_ne_top μ b
  rw [MeasureAlgebra.edist_eq, hab, ha, hb]
  have hsum : (a \ b).measure + (b \ a).measure + ((a ⊓ b).measure + (a \ b).measure) =
      ((a \ b).measure + (a \ b).measure) + ((a ⊓ b).measure + (b \ a).measure) := by ring
  rw [hsum]
  constructor
  · intro h
    have h0 : (a \ b).measure = 0 := MeasureAlgebra.measure_eq_zero_iff.mpr (sdiff_eq_bot_iff.mpr h)
    simp [h0]
  · intro h
    rw [← hb] at h
    have hsum' : ((a \ b).measure + (a \ b).measure) + b.measure = 0 + b.measure := by
      rw [h, zero_add]
    have h0 : (a \ b).measure + (a \ b).measure = 0 := (ENNReal.add_left_inj hfin_b).mp hsum'
    rw [← sdiff_eq_bot_iff, ← MeasureAlgebra.measure_eq_zero_iff]
    exact (add_eq_zero.mp h0).1

omit [StandardBorelSpace Ω] in
private lemma exists_aut_of_dense_pair {d : ℕ → MeasureAlgebra μ} (hd : DenseRange d)
    {u v : ℕ → MeasureAlgebra μ}
    (hu_dist : ∀ m n, dist (u m) (u n) = dist (d m) (d n))
    (hv_dist : ∀ m n, dist (v m) (v n) = dist (d m) (d n))
    (huv_adj : ∀ m n, dist (u m) (d n) = dist (d m) (v n))
    (hu_meas : ∀ m, (u m).measure = (d m).measure) :
    ∃ Φ : MeasureAlgebraAut μ, (∀ n, Φ (d n) = u n) ∧ (∀ n, Φ⁻¹ (d n) = v n) := by
  classical
  let s : Set (MeasureAlgebra μ) := Set.range d
  have hs : Dense s := hd
  let f₀ : s → MeasureAlgebra μ := fun y ↦ u (Classical.choose y.property)
  have hf₀_apply : ∀ n : ℕ, f₀ ⟨d n, ⟨n, rfl⟩⟩ = u n := fun n ↦ by
    rw [← dist_eq_zero]; dsimp only [f₀]
    rw [hu_dist, Classical.choose_spec (⟨n, rfl⟩ : d n ∈ s), dist_self]
  have hf₀_iso : Isometry f₀ := Isometry.of_dist_eq fun ⟨_, ⟨m, rfl⟩⟩ ⟨_, ⟨n, rfl⟩⟩ ↦ by
    rw [hf₀_apply m, hf₀_apply n, hu_dist m n]; rfl
  let g₀ : s → MeasureAlgebra μ := fun y ↦ v (Classical.choose y.property)
  have hg₀_apply : ∀ n : ℕ, g₀ ⟨d n, ⟨n, rfl⟩⟩ = v n := fun n ↦ by
    rw [← dist_eq_zero]; dsimp only [g₀]
    rw [hv_dist, Classical.choose_spec (⟨n, rfl⟩ : d n ∈ s), dist_self]
  have hg₀_iso : Isometry g₀ := Isometry.of_dist_eq fun ⟨_, ⟨m, rfl⟩⟩ ⟨_, ⟨n, rfl⟩⟩ ↦ by
    rw [hg₀_apply m, hg₀_apply n, hv_dist m n]; rfl
  let F : MeasureAlgebra μ → MeasureAlgebra μ := hs.extend f₀
  let G : MeasureAlgebra μ → MeasureAlgebra μ := hs.extend g₀
  have hF_cont : Continuous F := (hs.uniformContinuous_extend hf₀_iso.uniformContinuous).continuous
  have hG_cont : Continuous G := (hs.uniformContinuous_extend hg₀_iso.uniformContinuous).continuous
  have hFu : ∀ n, F (d n) = u n := fun n ↦ by
    change hs.extend f₀ (d n) = u n
    rw [hs.extend_of_ind hf₀_iso.uniformContinuous ⟨d n, ⟨n, rfl⟩⟩, hf₀_apply n]
  have hGv : ∀ n, G (d n) = v n := fun n ↦ by
    change hs.extend g₀ (d n) = v n
    rw [hs.extend_of_ind hg₀_iso.uniformContinuous ⟨d n, ⟨n, rfl⟩⟩, hg₀_apply n]
  have hF_iso : Isometry F := Isometry.of_dist_eq fun a b ↦
    congrFun (hd.equalizer (continuous_const.dist hF_cont) (continuous_const.dist continuous_id)
      (funext fun n ↦ congrFun (hd.equalizer (hF_cont.dist continuous_const)
        (continuous_id.dist continuous_const)
        (funext fun m ↦ by
          change dist (F (d m)) (F (d n)) = dist (d m) (d n); rw [hFu m, hFu n, hu_dist m n])) a)) b
  have hadj : ∀ a b, dist (F a) b = dist a (G b) := fun a ↦
    congrFun (hd.equalizer (continuous_const.dist continuous_id) (continuous_const.dist hG_cont)
      (funext fun n ↦ congrFun (hd.equalizer (hF_cont.dist continuous_const)
        (continuous_id.dist continuous_const)
        (funext fun m ↦ by
          change dist (F (d m)) (d n) = dist (d m) (G (d n)); rw [hFu m, hGv n, huv_adj m n])) a))
  have hGF : ∀ a, G (F a) = a := fun a ↦ dist_eq_zero.mp (by rw [dist_comm, ← hadj, dist_self])
  have hFG : ∀ b, F (G b) = b := fun b ↦ dist_eq_zero.mp (by rw [hadj, dist_self])
  have hmeas_cont : Continuous (fun a : MeasureAlgebra μ ↦ a.measure.toReal) :=
    continuous_measure_toReal μ
  have hF_meas : ∀ a : MeasureAlgebra μ, (F a).measure = a.measure := fun a ↦ by
    have hreal : (F a).measure.toReal = a.measure.toReal :=
      congrFun (hd.equalizer (hmeas_cont.comp hF_cont) hmeas_cont
        (funext fun m ↦ by
          change (F (d m)).measure.toReal = (d m).measure.toReal; rw [hFu m, hu_meas m])) a
    exact (ENNReal.toReal_eq_toReal_iff'
      (measureAlgebra_measure_ne_top μ (F a)) (measureAlgebra_measure_ne_top μ a)).mp hreal
  let e : MeasureAlgebra μ ≃o MeasureAlgebra μ :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG
      map_rel_iff' := fun {a b} ↦ by
        change F a ≤ F b ↔ a ≤ b
        rw [measureAlgebra_le_iff_edist_add_measure, measureAlgebra_le_iff_edist_add_measure,
          hF_iso.edist_eq, hF_meas a, hF_meas b] }
  exact ⟨⟨e, hF_meas⟩, hFu, hGv⟩

private def IsDenseFiberPair (d : ℕ → MeasureAlgebra μ)
    (p : (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ)) : Prop :=
  (∀ m n, dist (p.1 m) (p.1 n) = dist (d m) (d n)) ∧
  (∀ m n, dist (p.2 m) (p.2 n) = dist (d m) (d n)) ∧
  (∀ m n, dist (p.1 m) (d n) = dist (d m) (p.2 n)) ∧
  (∀ m, (p.1 m).measure.toReal = (d m).measure.toReal)

omit [StandardBorelSpace Ω] in
private lemma isClosed_isDenseFiberPair (d : ℕ → MeasureAlgebra μ) :
    IsClosed {p | IsDenseFiberPair d p} := by
  let E := (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ)
  have hc1 : ∀ m, Continuous (fun p : E ↦ p.1 m) := fun m ↦ (continuous_apply m).comp continuous_fst
  have hc2 : ∀ m, Continuous (fun p : E ↦ p.2 m) := fun m ↦ (continuous_apply m).comp continuous_snd
  have hmeas : Continuous (fun a : MeasureAlgebra μ ↦ a.measure.toReal) :=
    continuous_measure_toReal μ
  have h1 : IsClosed (⋂ m, ⋂ n, {p : E | dist (p.1 m) (p.1 n) = dist (d m) (d n)}) :=
    isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_eq ((hc1 m).dist (hc1 n)) continuous_const
  have h2 : IsClosed (⋂ m, ⋂ n, {p : E | dist (p.2 m) (p.2 n) = dist (d m) (d n)}) :=
    isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_eq ((hc2 m).dist (hc2 n)) continuous_const
  have h3 : IsClosed (⋂ m, ⋂ n, {p : E | dist (p.1 m) (d n) = dist (d m) (p.2 n)}) :=
    isClosed_iInter fun m ↦ isClosed_iInter fun n ↦
      isClosed_eq ((hc1 m).dist continuous_const) (continuous_const.dist (hc2 n))
  have h4 : IsClosed (⋂ m, {p : E | (p.1 m).measure.toReal = (d m).measure.toReal}) :=
    isClosed_iInter fun m ↦ isClosed_eq (hmeas.comp (hc1 m)) continuous_const
  have heq : {p : E | IsDenseFiberPair d p} =
      ((⋂ m, ⋂ n, {p : E | dist (p.1 m) (p.1 n) = dist (d m) (d n)}) ∩
       (⋂ m, ⋂ n, {p : E | dist (p.2 m) (p.2 n) = dist (d m) (d n)})) ∩
      ((⋂ m, ⋂ n, {p : E | dist (p.1 m) (d n) = dist (d m) (p.2 n)}) ∩
       (⋂ m, {p : E | (p.1 m).measure.toReal = (d m).measure.toReal})) := by
    ext p; simp [IsDenseFiberPair, and_assoc]
  rw [heq]; exact (h1.inter h2).inter (h3.inter h4)

omit [StandardBorelSpace Ω] in
private lemma skewExtension_fstProd_inf_sndProd_measure (μ : Measure Ω) [IsFiniteMeasure μ]
    {Q : MeasureAlgebraAut (μ.prod μ)} {T : MeasureAlgebraAut μ} (hQ : Q ∈ skewExtensions T)
    (C : Set Ω) (hC : MeasurableSet C) (b : MeasureAlgebra μ) :
    (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) ⊓
      Q (MeasureAlgebra.sndProd μ b)).measure = μ C * b.measure := by
  have hfst : MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) =
      Q (MeasureAlgebra.fstProd μ (T⁻¹ (MeasureAlgebra.mk μ C hC))) := by
    rw [hQ (T⁻¹ (MeasureAlgebra.mk μ C hC)), apply_inv_apply]
  rw [hfst, ← map_inf, measure_apply]
  induction hTinv : T⁻¹ (MeasureAlgebra.mk μ C hC) using MeasureAlgebra.ind with | _ C' hC' =>
  induction b using MeasureAlgebra.ind with | _ B' hB' =>
  rw [MeasureAlgebra.fstProd_inf_sndProd μ C' B' hC' hB', MeasureAlgebra.measure_mk,
    Measure.prod_prod, ← MeasureAlgebra.measure_mk C' hC', ← hTinv,
    MeasureAlgebraAut.measure_apply, MeasureAlgebra.measure_mk C hC,
    ← MeasureAlgebra.measure_mk B' hB']

omit [StandardBorelSpace Ω] in
private lemma ae_edist_slice_mk (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ → MeasureAlgebra μ} {Q : MeasureAlgebraAut (μ.prod μ)} {T : MeasureAlgebraAut μ}
    (hQ : Q ∈ skewExtensions T) (M : ℕ → Set (Ω × Ω)) (hM : ∀ n, MeasurableSet (M n))
    (hM_mk : ∀ n, MeasureAlgebra.mk (μ.prod μ) (M n) (hM n) = Q (MeasureAlgebra.sndProd μ (d n)))
    (m n : ℕ) :
    (fun x ↦ edist
      (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' M m) (measurable_prodMk_left (hM m)))
      (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' M n) (measurable_prodMk_left (hM n)))) =ᵐ[μ]
      fun _ ↦ edist (d m) (d n) := by
  have hslice : (fun x ↦ edist
      (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' M m) (measurable_prodMk_left (hM m)))
      (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' M n) (measurable_prodMk_left (hM n)))) =
      fun x ↦ μ (Prod.mk x ⁻¹' (M m ∆ M n)) := by
    ext x; rw [MeasureAlgebra.edist_mk_mk]; congr 2
  rw [hslice]
  refine ae_slice_measure_eq_const μ (M m ∆ M n) ((hM m).symmDiff (hM n)) _ fun C hC ↦ ?_
  have hmk_sd : MeasureAlgebra.mk (μ.prod μ) (M m ∆ M n) ((hM m).symmDiff (hM n)) =
      MeasureAlgebra.mk (μ.prod μ) (M m) (hM m) ∆
        MeasureAlgebra.mk (μ.prod μ) (M n) (hM n) := rfl
  rw [hmk_sd, hM_mk m, hM_mk n, ← map_symmDiff, ← MeasureAlgebra.sndProd_symmDiff,
    skewExtension_fstProd_inf_sndProd_measure μ hQ C hC, MeasureAlgebra.edist_eq]

omit [StandardBorelSpace Ω] in
private lemma ae_edist_slice_adjoint (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : MeasureAlgebraAut μ} {R : MeasureAlgebraAut (μ.prod μ)}
    (hR_inv : R⁻¹ ∈ skewExtensions S⁻¹)
    {s s_inv : Ω → Ω} (hs : MeasurePreserving s μ μ) (hs_inv : MeasurePreserving s_inv μ μ)
    (hss : s_inv ∘ s =ᵐ[μ] id)
    (hs_inv_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s_inv ⁻¹' A) (hs_inv.measurable hA) = S⁻¹ (MeasureAlgebra.mk μ A hA))
    {d : ℕ → MeasureAlgebra μ} {D : ℕ → Set Ω} (hD : ∀ m, MeasurableSet (D m))
    (hD_mk : ∀ m, MeasureAlgebra.mk μ (D m) (hD m) = d m)
    {W : ℕ → Set (Ω × Ω)} (hW : ∀ n, MeasurableSet (W n))
    (hW_mk : ∀ n, MeasureAlgebra.mk (μ.prod μ) (W n) (hW n) = R (MeasureAlgebra.sndProd μ (d n)))
    {V : ℕ → Set (Ω × Ω)} (hV : ∀ n, MeasurableSet (V n))
    (hV_mk : ∀ n, MeasureAlgebra.mk (μ.prod μ) (V n) (hV n) = R⁻¹ (MeasureAlgebra.sndProd μ (d n)))
    (m n : ℕ) :
    (fun x ↦ edist (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' W m) (measurable_prodMk_left (hW m)))
      (d n)) =ᵐ[μ]
      fun x ↦ edist (d m)
        (MeasureAlgebra.mk μ (Prod.mk (s x) ⁻¹' V n) (measurable_prodMk_left (hV n))) := by
  let u : Ω → ℕ → MeasureAlgebra μ :=
    fun x k ↦ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' W k) (measurable_prodMk_left (hW k))
  let v : Ω → ℕ → MeasureAlgebra μ :=
    fun x k ↦ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' V k) (measurable_prodMk_left (hV k))
  have hmeas_lhs : Measurable (fun x ↦ edist (u x m) (d n)) := by
    have hfn : (fun x ↦ edist (u x m) (d n)) =
        fun x ↦ μ (Prod.mk x ⁻¹' (W m ∆ (univ ×ˢ D n))) := by
      ext x; rw [← hD_mk n, MeasureAlgebra.edist_mk_mk]; congr 2; ext y; simp [mem_symmDiff]
    rw [hfn]
    exact measurable_measure_prodMk_left
      ((hW m).symmDiff ((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod (hD n)))
  have hmeas_v : Measurable (fun y ↦ edist (d m) (v y n)) := by
    have hfn : (fun y ↦ edist (d m) (v y n)) =
        fun y ↦ μ (Prod.mk y ⁻¹' ((univ ×ˢ D m) ∆ V n)) := by
      ext y; rw [← hD_mk m, MeasureAlgebra.edist_mk_mk]; congr 2; ext z; simp [mem_symmDiff]
    rw [hfn]
    exact measurable_measure_prodMk_left
      (((MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod (hD m)).symmDiff (hV n))
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmeas_lhs
    (hmeas_v.comp hs.measurable) fun C hC _ ↦ ?_
  let hsnd_set : ∀ k, MeasurableSet ((univ : Set Ω) ×ˢ D k) :=
    fun k ↦ (MeasurableSet.univ : MeasurableSet (univ : Set Ω)).prod (hD k)
  have hsnd_dn : MeasureAlgebra.mk (μ.prod μ) (univ ×ˢ D n) (hsnd_set n) =
      MeasureAlgebra.sndProd μ (d n) := by rw [← hD_mk n, MeasureAlgebra.sndProd_mk]
  have hsnd_dm : MeasureAlgebra.mk (μ.prod μ) (univ ×ˢ D m) (hsnd_set m) =
      MeasureAlgebra.sndProd μ (d m) := by rw [← hD_mk m, MeasureAlgebra.sndProd_mk]
  have hpre_D : ∀ (x : Ω) (k : ℕ), Prod.mk x ⁻¹' (univ ×ˢ D k) = D k := fun x k ↦ by ext y; simp
  have hlhs : ∫⁻ x in C, edist (u x m) (d n) ∂μ =
      (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) ⊓
        (R (MeasureAlgebra.sndProd μ (d m)) ∆ MeasureAlgebra.sndProd μ (d n))).measure := by
    have h1 := lintegral_slice_symmDiff μ (W m) (univ ×ˢ D n) (hW m) (hsnd_set n) C hC
    have hslice_eq : (fun x ↦ edist
        (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' W m) (measurable_prodMk_left (hW m)))
        (MeasureAlgebra.mk μ (Prod.mk x ⁻¹' (univ ×ˢ D n))
          (measurable_prodMk_left (hsnd_set n)))) =
        fun x ↦ edist (u x m) (d n) := by
      ext x
      have hmk_dn : MeasureAlgebra.mk μ (Prod.mk x ⁻¹' (univ ×ˢ D n))
          (measurable_prodMk_left (hsnd_set n)) = d n := by
        rw [← hD_mk n]; congr 1; exact hpre_D x n
      rw [hmk_dn]
    rw [hslice_eq, hW_mk m, hsnd_dn] at h1; exact h1
  have hrhs : ∫⁻ x in C, edist (d m) (v (s x) n) ∂μ =
      (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ (s_inv ⁻¹' C) (hs_inv.measurable hC)) ⊓
        (MeasureAlgebra.sndProd μ (d m) ∆ R⁻¹ (MeasureAlgebra.sndProd μ (d n)))).measure := by
    have hcomp_int : ∫⁻ x in C, edist (d m) (v (s x) n) ∂μ =
        ∫⁻ y in s_inv ⁻¹' C, edist (d m) (v y n) ∂μ := by
      have hL : ∫⁻ x in C, edist (d m) (v (s x) n) ∂μ =
          ∫⁻ x, C.indicator (fun z ↦ edist (d m) (v (s z) n)) x ∂μ :=
        (lintegral_indicator (f := fun z ↦ edist (d m) (v (s z) n)) hC).symm
      have hR' : ∫⁻ y in s_inv ⁻¹' C, edist (d m) (v y n) ∂μ =
          ∫⁻ x, (s_inv ⁻¹' C).indicator (fun z ↦ edist (d m) (v z n)) (s x) ∂μ := by
        rw [← lintegral_indicator (f := fun z ↦ edist (d m) (v z n)) (hs_inv.measurable hC)]
        exact (hs.lintegral_comp (hmeas_v.indicator (hs_inv.measurable hC))).symm
      rw [hL, hR']
      refine lintegral_congr_ae ?_
      filter_upwards [hss] with x hx
      have hx' : s_inv (s x) = x := hx
      by_cases hxc : x ∈ C
      · have hsx : s x ∈ s_inv ⁻¹' C := by simp [mem_preimage, hx', hxc]
        rw [indicator_of_mem hxc, indicator_of_mem hsx]
      · have hsx : s x ∉ s_inv ⁻¹' C := by simp [mem_preimage, hx', hxc]
        rw [indicator_of_notMem hxc, indicator_of_notMem hsx]
    have h2 := lintegral_slice_symmDiff μ (univ ×ˢ D m) (V n)
      (hsnd_set m) (hV n) (s_inv ⁻¹' C) (hs_inv.measurable hC)
    have hslice_eq : (fun y ↦ edist
        (MeasureAlgebra.mk μ (Prod.mk y ⁻¹' (univ ×ˢ D m))
          (measurable_prodMk_left (hsnd_set m)))
        (MeasureAlgebra.mk μ (Prod.mk y ⁻¹' V n) (measurable_prodMk_left (hV n)))) =
        fun y ↦ edist (d m) (v y n) := by
      ext y
      have hmk_dm : MeasureAlgebra.mk μ (Prod.mk y ⁻¹' (univ ×ˢ D m))
          (measurable_prodMk_left (hsnd_set m)) = d m := by
        rw [← hD_mk m]; congr 1; exact hpre_D y m
      rw [hmk_dm]
    rw [hslice_eq, hsnd_dm, hV_mk n] at h2
    exact hcomp_int.trans h2
  rw [hlhs, hrhs]
  have happly_Rinv :
      (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) ⊓
        (R (MeasureAlgebra.sndProd μ (d m)) ∆ MeasureAlgebra.sndProd μ (d n))).measure =
      (R⁻¹ (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC) ⊓
        (R (MeasureAlgebra.sndProd μ (d m)) ∆ MeasureAlgebra.sndProd μ (d n)))).measure :=
    (measure_apply R⁻¹ _).symm
  rw [happly_Rinv, map_inf, map_symmDiff, inv_apply_apply,
    show R⁻¹ (MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ C hC)) =
      MeasureAlgebra.fstProd μ (MeasureAlgebra.mk μ (s_inv ⁻¹' C) (hs_inv.measurable hC)) by
      rw [hR_inv (MeasureAlgebra.mk μ C hC), hs_inv_alg C hC]]

/-- **Rokhlin fiber disintegration**: every skew-product extension `R ∈ skewExtensions S` on a
standard probability space is realized as `skewProdAut S τ hτ` for a Borel measurable fiber map
`τ : Ω → MeasureAlgebraAut μ`. -/
theorem exists_fiberAut_of_mem_skewExtensions {S : MeasureAlgebraAut μ}
    {R : MeasureAlgebraAut (μ.prod μ)} (hR : R ∈ skewExtensions S) :
    ∃ (τ : Ω → MeasureAlgebraAut μ) (hτ : Measurable τ), R = skewProdAut S τ hτ := by
  -- Step 1: Fix a point realization `(s, s_inv)` of `S` and a countable dense sequence `d`.
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨s, s_inv, hs, hs_inv, hss, _, hs_alg⟩ := S.exists_measurePreserving_realization
  have hR_inv : R⁻¹ ∈ skewExtensions S⁻¹ := fun a ↦ by
    calc R⁻¹ (MeasureAlgebra.fstProd μ a)
        = R⁻¹ (MeasureAlgebra.fstProd μ (S (S⁻¹ a))) := by rw [apply_inv_apply]
      _ = R⁻¹ (R (MeasureAlgebra.fstProd μ (S⁻¹ a))) := by rw [hR (S⁻¹ a)]
      _ = MeasureAlgebra.fstProd μ (S⁻¹ a) := inv_apply_apply R _
  have hs_inv_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s_inv ⁻¹' A) (hs_inv.measurable hA) =
        S⁻¹ (MeasureAlgebra.mk μ A hA) :=
    inv_realization_alg hs hs_inv hss hs_alg
  let d := denseSeq (MeasureAlgebra μ)
  have hd : DenseRange d := denseRange_denseSeq (MeasureAlgebra μ)
  let D : ℕ → Set Ω := fun m ↦ (Quotient.out (d m)).val
  have hD : ∀ m, MeasurableSet (D m) := fun m ↦ (Quotient.out (d m)).property
  have hD_mk : ∀ m, MeasureAlgebra.mk μ (D m) (hD m) = d m := fun m ↦ Quotient.out_eq (d m)
  let W : ℕ → Set (Ω × Ω) := fun n ↦ (Quotient.out (R (MeasureAlgebra.sndProd μ (d n)))).val
  have hW : ∀ n, MeasurableSet (W n) :=
    fun n ↦ (Quotient.out (R (MeasureAlgebra.sndProd μ (d n)))).property
  have hW_mk : ∀ n, MeasureAlgebra.mk (μ.prod μ) (W n) (hW n) =
      R (MeasureAlgebra.sndProd μ (d n)) := fun n ↦ Quotient.out_eq _
  let V : ℕ → Set (Ω × Ω) := fun n ↦ (Quotient.out (R⁻¹ (MeasureAlgebra.sndProd μ (d n)))).val
  have hV : ∀ n, MeasurableSet (V n) :=
    fun n ↦ (Quotient.out (R⁻¹ (MeasureAlgebra.sndProd μ (d n)))).property
  have hV_mk : ∀ n, MeasureAlgebra.mk (μ.prod μ) (V n) (hV n) =
      R⁻¹ (MeasureAlgebra.sndProd μ (d n)) := fun n ↦ Quotient.out_eq _
  -- Step 2: Establish a.e. isometry, measure-preservation, and adjointness of fiber slices.
  let u : Ω → ℕ → MeasureAlgebra μ :=
    fun x n ↦ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' W n) (measurable_prodMk_left (hW n))
  let v : Ω → ℕ → MeasureAlgebra μ :=
    fun x n ↦ MeasureAlgebra.mk μ (Prod.mk x ⁻¹' V n) (measurable_prodMk_left (hV n))
  let w : Ω → ℕ → MeasureAlgebra μ := fun x n ↦ v (s x) n
  have hu_edist := ae_edist_slice_mk μ hR W hW hW_mk
  have hv_edist := ae_edist_slice_mk μ hR_inv V hV hV_mk
  have hw_edist : ∀ m n, (fun x ↦ edist (w x m) (w x n)) =ᵐ[μ] fun _ ↦ edist (d m) (d n) :=
    fun m n ↦ hs.quasiMeasurePreserving.ae_eq_comp (hv_edist m n)
  have hu_meas : ∀ m, (fun x ↦ (u x m).measure) =ᵐ[μ] fun _ ↦ (d m).measure := fun m ↦ by
    have hslice : (fun x ↦ (u x m).measure) = fun x ↦ μ (Prod.mk x ⁻¹' W m) := by
      ext x; rw [MeasureAlgebra.measure_mk]
    rw [hslice]
    refine ae_slice_measure_eq_const μ (W m) (hW m) _ fun C hC ↦ ?_
    rw [hW_mk m, skewExtension_fstProd_inf_sndProd_measure μ hR C hC]
  have huv_adj := ae_edist_slice_adjoint μ hR_inv hs hs_inv hss hs_inv_alg
    hD hD_mk hW hW_mk hV hV_mk
  -- Step 3: Collect full-measure locus `G` and extend fibers to automorphisms `τ x`.
  let G : Set Ω := {x | IsDenseFiberPair d (u x, w x)}
  have h_edist_eq_dist : ∀ a₁ a₂ b₁ b₂ : MeasureAlgebra μ,
      edist a₁ a₂ = edist b₁ b₂ → dist a₁ a₂ = dist b₁ b₂ := fun a₁ a₂ b₁ b₂ h ↦ by
    rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, ← MeasureAlgebra.edist_eq,
      ← MeasureAlgebra.edist_eq, h]
  have hae_G : ∀ᵐ x ∂μ, x ∈ G := by
    have h1 : ∀ᵐ x ∂μ, ∀ m n, dist (u x m) (u x n) = dist (d m) (d n) :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
        Eventually.mono (hu_edist m n) fun x hx ↦ h_edist_eq_dist _ _ _ _ hx
    have h2 : ∀ᵐ x ∂μ, ∀ m n, dist (w x m) (w x n) = dist (d m) (d n) :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
        Eventually.mono (hw_edist m n) fun x hx ↦ h_edist_eq_dist _ _ _ _ hx
    have h3 : ∀ᵐ x ∂μ, ∀ m n, dist (u x m) (d n) = dist (d m) (w x n) :=
      ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
        Eventually.mono (huv_adj m n) fun x hx ↦ h_edist_eq_dist _ _ _ _ hx
    have h4 : ∀ᵐ x ∂μ, ∀ m, (u x m).measure.toReal = (d m).measure.toReal :=
      ae_all_iff.mpr fun m ↦ Eventually.mono (hu_meas m) fun x hx ↦ congrArg ENNReal.toReal hx
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4; exact ⟨hx1, hx2, hx3, hx4⟩
  classical
  have hex_tau : ∀ x ∈ G, ∃ Φ : MeasureAlgebraAut μ,
      (∀ n, Φ (d n) = u x n) ∧ (∀ n, Φ⁻¹ (d n) = w x n) := fun x hx ↦ by
    refine exists_aut_of_dense_pair hd hx.1 hx.2.1 hx.2.2.1 fun m ↦ ?_
    exact (ENNReal.toReal_eq_toReal_iff'
      (measureAlgebra_measure_ne_top μ (u x m)) (measureAlgebra_measure_ne_top μ (d m))).mp
      (hx.2.2.2 m)
  let τ : Ω → MeasureAlgebraAut μ := fun x ↦ if hx : x ∈ G then (hex_tau x hx).choose else 1
  have hτ_spec : ∀ x ∈ G, (∀ n, τ x (d n) = u x n) ∧ (∀ n, (τ x)⁻¹ (d n) = w x n) :=
    fun x hx ↦ by simp only [τ, hx, ↓reduceDIte]; exact (hex_tau x hx).choose_spec
  -- Step 4: Verify Borel measurability of `τ` via the dense evaluation embedding.
  let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
  have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
  have : SecondCountableTopology (MeasureAlgebra μ) := UniformSpace.secondCountable_of_separable _
  have hu_meas_fn : Measurable (fun x : Ω ↦ u x) :=
    measurable_pi_iff.mpr fun n ↦ measurable_slice_mk μ (W n) (hW n)
  have hw_meas_fn : Measurable (fun x : Ω ↦ w x) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_slice_mk μ (V n) (hV n)).comp hs.measurable
  have hG_meas : MeasurableSet G :=
    (isClosed_isDenseFiberPair d).measurableSet.preimage (hu_meas_fn.prodMk hw_meas_fn)
  have hτ_meas : Measurable τ := by
    let E := (ℕ → MeasureAlgebra μ) × (ℕ → MeasureAlgebra μ)
    have hind : IsInducing (evalDenseAutPair (μ := μ) d) := isInducing_evalDenseAutPair hd
    have hborel_eq : borel (MeasureAlgebraAut μ) =
        MeasurableSpace.comap (evalDenseAutPair (μ := μ) d)
          (inferInstance : MeasurableSpace E) := by
      rw [BorelSpace.measurable_eq (α := E)]
      exact (@borel_comap (MeasureAlgebraAut μ) E (evalDenseAutPair (μ := μ) d) _).symm ▸
        congrArg (@borel (MeasureAlgebraAut μ)) hind.eq_induced
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap τ (borel (MeasureAlgebraAut μ)) ≤ _
    rw [hborel_eq, MeasurableSpace.comap_comp]
    refine Measurable.comap_le (Measurable.prodMk
      (measurable_pi_iff.mpr fun n ↦ measurable_of_isOpen fun U hU ↦ ?_)
      (measurable_pi_iff.mpr fun n ↦ measurable_of_isOpen fun U hU ↦ ?_))
    · have hpre : (fun x ↦ τ x (d n)) ⁻¹' U =
          (G ∩ ((fun x ↦ u x n) ⁻¹' U)) ∪ (Gᶜ ∩ if d n ∈ U then univ else ∅) := by
        ext x; by_cases hx : x ∈ G
        · simp [hx, (hτ_spec x hx).1 n]
        · simp [τ, hx]
      rw [hpre]
      refine (hG_meas.inter (measurable_slice_mk μ (W n) (hW n) hU.measurableSet)).union
        (hG_meas.compl.inter ?_)
      by_cases hmem : d n ∈ U <;> simp [hmem]
    · have hpre : (fun x ↦ (τ x)⁻¹ (d n)) ⁻¹' U =
          (G ∩ (s ⁻¹' ((fun x ↦ v x n) ⁻¹' U))) ∪ (Gᶜ ∩ if d n ∈ U then univ else ∅) := by
        ext x; by_cases hx : x ∈ G
        · simp [hx, (hτ_spec x hx).2 n, w]
        · simp [τ, hx]
      rw [hpre]
      refine (hG_meas.inter
        (hs.measurable (measurable_slice_mk μ (V n) (hV n) hU.measurableSet))).union
        (hG_meas.compl.inter ?_)
      by_cases hmem : d n ∈ U <;> simp [hmem]
  -- Step 5: Identify `R` with `skewProdAut S τ hτ_meas` on horizontal and vertical generators.
  have hR_eq : R = skewProdAut S τ hτ_meas := by
    refine eq_on_prod_of_fstProd_sndProd (fun a ↦ ?_) (fun b ↦ ?_)
    · rw [hR a, skewProdAut_fstProd]
    · have h_dense : ∀ n : ℕ, R (MeasureAlgebra.sndProd μ (d n)) =
          skewProdAut S τ hτ_meas (MeasureAlgebra.sndProd μ (d n)) := fun n ↦ by
        refine eq_of_forall_inf_measure_eq fun e ↦ ?_
        induction e using MeasureAlgebra.ind with | _ E hE =>
        rw [measure_skewProdAut_sndProd_inf S τ hτ_meas (d n) E hE, ← hW_mk n,
          ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
          Measure.prod_apply ((hW n).inter hE)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_G] with x hx
        have hslice : Prod.mk x ⁻¹' (W n ∩ E) = (Prod.mk x ⁻¹' W n) ∩ (Prod.mk x ⁻¹' E) := rfl
        rw [hslice, (hτ_spec x hx).1 n, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk]
      have hsnd_cont : Continuous (MeasureAlgebra.sndProd μ) :=
        (Isometry.of_dist_eq fun a b ↦ by simp).continuous
      exact congrFun (hd.equalizer (R.isometry.continuous.comp hsnd_cont)
        ((skewProdAut S τ hτ_meas).isometry.continuous.comp hsnd_cont) (funext h_dense)) b
  exact ⟨τ, hτ_meas, hR_eq⟩

end Disintegration

/-! ### 4. Skew-Product Cocycles and Power-Distance Integral Identities -/

section SkewCocycle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Dynamical skew-product cocycle `n ↦ τ (s^[n - 1] x) * ... * τ (s x) * τ x` over a point
transformation `s : Ω → Ω` and fiber map `τ : Ω → MeasureAlgebraAut μ`. -/
@[expose] def skewCocycle (s : Ω → Ω) (τ : Ω → MeasureAlgebraAut μ) (x : Ω) :
    ℕ → MeasureAlgebraAut μ
  | 0 => 1
  | n + 1 => τ (s^[n] x) * skewCocycle s τ x n

/-- Zero-step base value `skewCocycle s τ x 0 = 1`. -/
@[simp, grind =] theorem skewCocycle_zero (s : Ω → Ω) (τ : Ω → MeasureAlgebraAut μ) (x : Ω) :
    skewCocycle s τ x 0 = 1 := rfl

/-- Successor recurrence `skewCocycle s τ x (n + 1) = τ (s^[n] x) * skewCocycle s τ x n`. -/
@[simp, grind =] theorem skewCocycle_succ (s : Ω → Ω) (τ : Ω → MeasureAlgebraAut μ) (x : Ω)
    (n : ℕ) : skewCocycle s τ x (n + 1) = τ (s^[n] x) * skewCocycle s τ x n := rfl

/-- One-step value `skewCocycle s τ x 1 = τ x`. -/
@[grind =] theorem skewCocycle_one (s : Ω → Ω) (τ : Ω → MeasureAlgebraAut μ) (x : Ω) :
    skewCocycle s τ x 1 = τ x := by
  rw [← zero_add 1, skewCocycle_succ, Function.iterate_zero, id_eq, skewCocycle_zero, mul_one]

/-- Cocycle additivity identity `skewCocycle s τ x (m + n) = skewCocycle s τ (s^[m] x) n *
skewCocycle s τ x m`. -/
theorem skewCocycle_add (s : Ω → Ω) (τ : Ω → MeasureAlgebraAut μ) (x : Ω) (m n : ℕ) :
    skewCocycle s τ x (m + n) = skewCocycle s τ (s^[m] x) n * skewCocycle s τ x m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, skewCocycle_succ, ih, skewCocycle_succ, mul_assoc,
      ← Function.iterate_add_apply, add_comm n m]

/-- Measurability of `x ↦ skewCocycle s τ x n` for measurable `s` and `τ`. -/
@[fun_prop]
theorem measurable_skewCocycle [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    {s : Ω → Ω} (hs : Measurable s) {τ : Ω → MeasureAlgebraAut μ} (hτ : Measurable τ) (n : ℕ) :
    Measurable (fun x ↦ skewCocycle s τ x n) := by
  induction n with
  | zero => simpa only [skewCocycle_zero] using measurable_const
  | succ n ih => exact (hτ.comp (hs.iterate n)).mul ih

/-- Coboundary conjugation identity for `skewCocycle`: conjugating `τ` by
`y ↦ (σ (s y))⁻¹ * · * σ y` conjugates the `n`-th cocycle by `(σ (s^[n] x))⁻¹ * · * σ x`. -/
theorem skewCocycle_coboundary (s : Ω → Ω) (τ σ : Ω → MeasureAlgebraAut μ) (x : Ω) (n : ℕ) :
    skewCocycle s (fun y ↦ (σ (s y))⁻¹ * τ y * σ y) x n =
      (σ (s^[n] x))⁻¹ * skewCocycle s τ x n * σ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [skewCocycle_succ, ih, skewCocycle_succ, ← Function.iterate_succ_apply' s n x]; group

/-- Almost-everywhere congruence of `skewCocycle` under a measure-preserving base map `s`. -/
theorem skewCocycle_congr_ae {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    {τ₁ τ₂ : Ω → MeasureAlgebraAut μ} (h : τ₁ =ᵐ[μ] τ₂) (n : ℕ) :
    (fun x ↦ skewCocycle s τ₁ x n) =ᵐ[μ] (fun x ↦ skewCocycle s τ₂ x n) := by
  induction n with
  | zero => simp only [skewCocycle_zero]; exact EventuallyEq.rfl
  | succ n ih =>
    filter_upwards [(hs.iterate n).quasiMeasurePreserving.ae_eq_comp h, ih] with x hx1 hx2
    have hx1' : τ₁ (s^[n] x) = τ₂ (s^[n] x) := hx1
    change τ₁ (s^[n] x) * skewCocycle s τ₁ x n = τ₂ (s^[n] x) * skewCocycle s τ₂ x n
    rw [hx1', hx2]

private lemma iterate_comp_ae_id {f g : Ω → Ω} (hf : MeasurePreserving f μ μ)
    (h : g ∘ f =ᵐ[μ] id) (n : ℕ) : g^[n] ∘ f^[n] =ᵐ[μ] id := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : g^[n + 1] ∘ f^[n + 1] = g^[n] ∘ (g ∘ f) ∘ f^[n] := by
      ext x; simp only [comp_apply]
      rw [Function.iterate_succ_apply g, Function.iterate_succ_apply' f]
    rw [hstep]
    filter_upwards [(hf.iterate n).quasiMeasurePreserving.ae_eq_comp h, ih] with x hx1 hx2
    simp only [comp_apply, id_eq] at hx1 hx2 ⊢; rw [hx1, hx2]

private lemma iterate_realization_alg {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    {S : MeasureAlgebraAut μ}
    (hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (n : ℕ) (A : Set Ω) (hA : MeasurableSet A) :
    MeasureAlgebra.mk μ (s^[n] ⁻¹' A) ((hs.iterate n).measurable hA) =
      (S ^ n) (MeasureAlgebra.mk μ A hA) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply, ← ih]
    have hmk : MeasureAlgebra.mk μ (s^[n + 1] ⁻¹' A) ((hs.iterate (n + 1)).measurable hA) =
        MeasureAlgebra.mk μ (s ⁻¹' (s^[n] ⁻¹' A))
          (hs.measurable ((hs.iterate n).measurable hA)) := rfl
    rw [hmk, hs_alg (s^[n] ⁻¹' A) ((hs.iterate n).measurable hA)]

/-- `n`-th power of a skew-product automorphism `skewProdAut S τ hτ` in terms of `skewCocycle`. -/
theorem skewProdAut_pow [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ} {τ : Ω → MeasureAlgebraAut μ} {hτ : Measurable τ}
    (s s_inv : Ω → Ω) (hs : MeasurePreserving s μ μ) (hs_inv : MeasurePreserving s_inv μ μ)
    (hleft : s_inv ∘ s =ᵐ[μ] id) (hright : s ∘ s_inv =ᵐ[μ] id)
    (hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (n : ℕ) :
    (skewProdAut S τ hτ) ^ n =
      skewProdAut (S ^ n) (fun x ↦ skewCocycle s τ x n)
        (measurable_skewCocycle hs.measurable hτ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, skewCocycle_zero]; rw [← prodHom_one_one, ← skewProdAut_const]
  | succ n ih =>
    rw [pow_succ, ih, skewProdAut_mul_of_realization s s_inv hs hs_inv hleft hright hs_alg]
    have hpow : S ^ n * S = S ^ (n + 1) := (pow_succ S n).symm
    have hcoc : (fun x ↦ skewCocycle s τ (s x) n * τ x) =
        fun x ↦ skewCocycle s τ x (n + 1) := funext fun x ↦ by
      rw [← skewCocycle_one s τ x, ← show s^[1] x = s x from rfl, ← skewCocycle_add, add_comm 1 n]
    rw [hpow]; exact skewProdAut_congr_ae _ _ (EventuallyEq.of_eq hcoc)

/-- $L^1$ fiber-distance identity for powers of skew-product automorphisms evaluated on
`sndProd μ b`. -/
theorem integral_dist_pow_skewProdAut_sndProd [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ} {τ₁ τ₂ : Ω → MeasureAlgebraAut μ}
    {hτ₁ : Measurable τ₁} {hτ₂ : Measurable τ₂}
    (s s_inv : Ω → Ω) (hs : MeasurePreserving s μ μ) (hs_inv : MeasurePreserving s_inv μ μ)
    (hleft : s_inv ∘ s =ᵐ[μ] id) (hright : s ∘ s_inv =ᵐ[μ] id)
    (hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (n : ℕ) (b : MeasureAlgebra μ) :
    ∫ x, dist (skewCocycle s τ₁ x n b) (skewCocycle s τ₂ x n b) ∂μ =
      dist (((skewProdAut S τ₁ hτ₁) ^ n) (MeasureAlgebra.sndProd μ b))
        (((skewProdAut S τ₂ hτ₂) ^ n) (MeasureAlgebra.sndProd μ b)) := by
  rw [skewProdAut_pow s s_inv hs hs_inv hleft hright hs_alg n,
    skewProdAut_pow s s_inv hs hs_inv hleft hright hs_alg n]
  exact integral_dist_skewProdAut_sndProd (S ^ n)
    (fun x ↦ skewCocycle s τ₁ x n) (fun x ↦ skewCocycle s τ₂ x n)
    (measurable_skewCocycle hs.measurable hτ₁ n) (measurable_skewCocycle hs.measurable hτ₂ n) b

private lemma measurable_dist_apply [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    {σ₁ σ₂ : Ω → MeasureAlgebraAut μ} (hσ₁ : Measurable σ₁) (hσ₂ : Measurable σ₂)
    (b : MeasureAlgebra μ) :
    Measurable (fun x : Ω ↦ dist (σ₁ x b) (σ₂ x b)) := by
  let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
  have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
  exact continuous_dist.measurable.comp
    (((continuous_eval b).measurable.comp hσ₁).prodMk ((continuous_eval b).measurable.comp hσ₂))

/-- $L^1$ fiber-distance identity for inverse powers of skew-product automorphisms evaluated on
`sndProd μ b`. -/
theorem integral_dist_inv_pow_skewProdAut_sndProd [StandardBorelSpace Ω] [IsProbabilityMeasure μ]
    {S : MeasureAlgebraAut μ} {τ₁ τ₂ : Ω → MeasureAlgebraAut μ}
    {hτ₁ : Measurable τ₁} {hτ₂ : Measurable τ₂}
    (s s_inv : Ω → Ω) (hs : MeasurePreserving s μ μ) (hs_inv : MeasurePreserving s_inv μ μ)
    (hleft : s_inv ∘ s =ᵐ[μ] id) (hright : s ∘ s_inv =ᵐ[μ] id)
    (hs_alg : ∀ (A : Set Ω) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (s ⁻¹' A) (hs.measurable hA) = S (MeasureAlgebra.mk μ A hA))
    (n : ℕ) (b : MeasureAlgebra μ) :
    ∫ x, dist ((skewCocycle s τ₁ x n)⁻¹ b) ((skewCocycle s τ₂ x n)⁻¹ b) ∂μ =
      dist (((skewProdAut S τ₁ hτ₁)⁻¹ ^ n) (MeasureAlgebra.sndProd μ b))
        (((skewProdAut S τ₂ hτ₂)⁻¹ ^ n) (MeasureAlgebra.sndProd μ b)) := by
  have hσ₁ : Measurable (fun x ↦ skewCocycle s τ₁ x n) := measurable_skewCocycle hs.measurable hτ₁ n
  have hσ₂ : Measurable (fun x ↦ skewCocycle s τ₂ x n) := measurable_skewCocycle hs.measurable hτ₂ n
  have hσ₁_inv : Measurable (fun x ↦ (skewCocycle s τ₁ x n)⁻¹) := hσ₁.inv
  have hσ₂_inv : Measurable (fun x ↦ (skewCocycle s τ₂ x n)⁻¹) := hσ₂.inv
  have hpow1 := skewProdAut_pow (hτ := hτ₁) s s_inv hs hs_inv hleft hright hs_alg n
  have hpow2 := skewProdAut_pow (hτ := hτ₂) s s_inv hs hs_inv hleft hright hs_alg n
  have hinv1 := skewProdAut_inv_of_realization
    (hτ := hσ₁) (s^[n]) (s_inv^[n])
    (hs.iterate n) (hs_inv.iterate n) (iterate_comp_ae_id hs hleft n)
    (iterate_comp_ae_id hs_inv hright n) (iterate_realization_alg hs hs_alg n)
  have hinv2 := skewProdAut_inv_of_realization
    (hτ := hσ₂) (s^[n]) (s_inv^[n])
    (hs.iterate n) (hs_inv.iterate n) (iterate_comp_ae_id hs hleft n)
    (iterate_comp_ae_id hs_inv hright n) (iterate_realization_alg hs hs_alg n)
  have hint := integral_dist_skewProdAut_sndProd (S ^ n)⁻¹
    (fun x ↦ (skewCocycle s τ₁ (s_inv^[n] x) n)⁻¹)
    (fun x ↦ (skewCocycle s τ₂ (s_inv^[n] x) n)⁻¹)
    (hσ₁_inv.comp (hs_inv.iterate n).measurable) (hσ₂_inv.comp (hs_inv.iterate n).measurable) b
  rw [inv_pow, inv_pow, hpow1, hpow2, hinv1, hinv2, ← hint,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ dist_nonneg)
      (measurable_dist_apply hσ₁_inv hσ₂_inv b).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ dist_nonneg)
      ((measurable_dist_apply hσ₁_inv hσ₂_inv b).comp
        (hs_inv.iterate n).measurable).aestronglyMeasurable]
  congr 1
  exact ((hs_inv.iterate n).lintegral_comp
    (ENNReal.continuous_ofReal.measurable.comp (measurable_dist_apply hσ₁_inv hσ₂_inv b))).symm

end SkewCocycle

end MeasureAlgebraAut

/-! ### 5. Nontriviality Witnesses on the Unit Circle -/

section Witnesses

/-- Nontriviality witnesses on `(UnitAddCircle, AddCircle.haarAddCircle)`:
there exist a nontrivial base automorphism `S ≠ 1`, a skew-product extension
`R ∈ skewExtensions S` that is not a direct product `prodHom S T`, a nontrivial vertical
automorphism `J ∈ verticalAutomorphisms μ` (`J ≠ 1`), and an automorphism `Q ∉ skewExtensions S`. -/
theorem exists_nontrivial_skewExtension_witnesses :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (S : MeasureAlgebraAut μ)
      (R Q : MeasureAlgebraAut (μ.prod μ))
      (J : MeasureAlgebraAut.verticalAutomorphisms μ),
      S ≠ 1 ∧
      R ∈ MeasureAlgebraAut.skewExtensions S ∧
      (∀ T : MeasureAlgebraAut μ, R ≠ MeasureAlgebraAut.prodHom S T) ∧
      (J : MeasureAlgebraAut (μ.prod μ)) ≠ 1 ∧
      Q ∉ MeasureAlgebraAut.skewExtensions S := by
  classical
  -- Step 1: Construct the half-turn involution `s` on `UnitAddCircle` and verify `S ≠ 1`.
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hvol : (volume : Measure UnitAddCircle) = μ := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  let a : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have ha_add : a + a = 0 := by
    change ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0
    rw [← QuotientAddGroup.mk_add, show (1 / 2 : ℝ) + 1 / 2 = (1 : ℝ) by norm_num,
      AddCircle.coe_period]
  have ha_neg : -a = a := neg_eq_of_add_eq_zero_right ha_add
  let s : UnitAddCircle → UnitAddCircle := fun x ↦ x + a
  have hs_mp : MeasurePreserving s μ μ := by
    have hhaar : Measure.IsAddHaarMeasure μ := by rw [← hvol]; exact inferInstance
    exact measurePreserving_add_right μ a
  have hss : s ∘ s = id := by ext x; simp [s, add_assoc, ha_add]
  let S : MeasureAlgebraAut μ :=
    MeasureAlgebraAut.ofMeasurePreserving s s hs_mp hs_mp
      (EventuallyEq.of_eq hss) (EventuallyEq.of_eq hss)
  let B : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) (1 / 8)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_vol : μ B = 1 / 4 := by
    rw [← hvol, AddCircle.volume_closedBall,
      show min (1 : ℝ) (2 * (1 / 8)) = (4 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hnorm_a : (1 / 2 : ℝ) ≤ ‖a‖ := by
    have hcoe : ‖((1 / 2 : ℝ) : UnitAddCircle)‖ = |(1 / 2 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero (x := (1 / 2 : ℝ))).mpr
        (by norm_num)
    change (1 / 2 : ℝ) ≤ ‖((1 / 2 : ℝ) : UnitAddCircle)‖; rw [hcoe]; norm_num
  have hpre_B : s ⁻¹' B = Metric.closedBall a (1 / 8) := by
    ext x; simp only [s, B, mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    rw [show x + a = x - a by rw [sub_eq_add_neg, ha_neg]]
  have hdisj : Disjoint B (Metric.closedBall a (1 / 8)) := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    rw [Metric.mem_closedBall, dist_zero_right] at hy1
    rw [Metric.mem_closedBall, dist_eq_norm] at hy2
    have htri : ‖a‖ ≤ ‖y‖ + ‖y - a‖ := by
      calc ‖a‖ = ‖y - (y - a)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖y‖ + ‖y - a‖ := norm_sub_le _ _
    linarith
  have hS_ne_one : S ≠ 1 := by
    intro hS1
    have hB_eq : S (MeasureAlgebra.mk μ B hB_meas) = MeasureAlgebra.mk μ B hB_meas := by
      rw [hS1, MeasureAlgebraAut.one_apply]
    rw [MeasureAlgebraAut.ofMeasurePreserving_apply, MeasureAlgebra.mk_eq_mk_iff] at hB_eq
    have hsub : B ⊆ (s ⁻¹' B) ∆ B := fun x hx ↦ Or.inr ⟨hx, by
      rw [hpre_B]; exact Set.disjoint_left.mp hdisj hx⟩
    exact (lt_of_lt_of_le (by rw [hB_vol]; norm_num) (measure_mono hsub)).ne' hB_eq
  -- Step 2: Define a non-constant fiber map `τ` and rule out direct products `prodHom S₀ T₀`.
  let τ : UnitAddCircle → MeasureAlgebraAut μ := fun x ↦ if x ∈ B then 1 else S
  have hτ_meas : Measurable τ := Measurable.ite hB_meas measurable_const measurable_const
  have hnot_const : ∀ (S₀ T₀ : MeasureAlgebraAut μ),
      MeasureAlgebraAut.skewProdAut S₀ τ hτ_meas ≠ MeasureAlgebraAut.prodHom S₀ T₀ := by
    intro S₀ T₀ hEq
    rw [← MeasureAlgebraAut.skewProdAut_const S₀ T₀] at hEq
    have hN : μ {x | τ x ≠ T₀} = 0 :=
      ae_iff.mp (MeasureAlgebraAut.ae_eq_of_skewProdAut_eq hτ_meas measurable_const hEq)
    have h1_pos : μ (B \ {x | τ x ≠ T₀}) ≠ 0 := by
      rw [measure_sdiff_null hN, hB_vol]; norm_num
    have hne1 : (B \ {x | τ x ≠ T₀}) ≠ ∅ := fun hemp ↦ h1_pos (by simp [hemp])
    obtain ⟨x₁, hx₁B, hx₁N⟩ := Set.ne_empty_iff_nonempty.mp hne1
    have hT1 : T₀ = 1 := by simpa [τ, hx₁B] using (not_not.mp hx₁N).symm
    have h2_pos : μ ((s ⁻¹' B) \ {x | τ x ≠ T₀}) ≠ 0 := by
      rw [measure_sdiff_null hN, hs_mp.measure_preimage hB_meas.nullMeasurableSet, hB_vol]; norm_num
    have hne2 : ((s ⁻¹' B) \ {x | τ x ≠ T₀}) ≠ ∅ := fun hemp ↦ h2_pos (by simp [hemp])
    obtain ⟨x₂, hx₂_pre, hx₂N⟩ := Set.ne_empty_iff_nonempty.mp hne2
    have hx₂_notB : x₂ ∉ B := by
      rw [hpre_B] at hx₂_pre; exact Set.disjoint_right.mp hdisj hx₂_pre
    have hTS : T₀ = S := by simpa [τ, hx₂_notB] using (not_not.mp hx₂N).symm
    exact hS_ne_one (hTS.symm.trans hT1)
  -- Step 3: Build a nontrivial vertical automorphism `J` and verify `1 ∉ skewExtensions S`.
  let J : MeasureAlgebraAut.verticalAutomorphisms μ :=
    ⟨MeasureAlgebraAut.skewProdAut 1 τ hτ_meas,
      MeasureAlgebraAut.skewProdAut_mem_skewExtensions 1 τ hτ_meas⟩
  have hJ_ne : (J : MeasureAlgebraAut (μ.prod μ)) ≠ 1 := by
    simpa only [J, MeasureAlgebraAut.prodHom_one_one] using hnot_const 1 1
  have hnot_ext : (1 : MeasureAlgebraAut (μ.prod μ)) ∉ MeasureAlgebraAut.skewExtensions S := by
    intro h1; apply hS_ne_one; ext c; exact MeasureAlgebra.fstProd_injective μ (h1 c).symm
  exact ⟨UnitAddCircle, inferInstance, inferInstance, μ, hprob, S,
    MeasureAlgebraAut.skewProdAut S τ hτ_meas, 1, J,
    hS_ne_one, MeasureAlgebraAut.skewProdAut_mem_skewExtensions S τ hτ_meas,
    hnot_const S, hJ_ne, hnot_ext⟩

end Witnesses

end MeasureTheory

end
