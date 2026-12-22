/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Bilinear

/-!
# Hilbertian Gagliardo--Slobodeckij Spaces `H^s(Ω)`: Null-Set Invariance and Contractions

This module supplies function-to-Hilbert-space constructors (`GagliardoH.ofMemWsp`,
`GagliardoH.const`), canonical surjective linear isometries `GagliardoH.congrSet` and
`GagliardoH.congrIooIcc` under Lebesgue-null domain modifications, and Beurling--Deny Markovian
normal contractions (`GagliardoH.compLipschitzZero`, `GagliardoH.abs`, `GagliardoH.posPart`,
`GagliardoH.negPart`).

## Main declarations

* `MeasureTheory.GagliardoH.ofMemWsp`, `MeasureTheory.GagliardoH.const`: lift `TauCeti.MemWsp`
  functions and constants on finite-measure domains into `H^s(Ω)`.
* `MeasureTheory.GagliardoH.congrSet`, `MeasureTheory.GagliardoH.congrIooIcc`: linear isometric
  equivalences `H^s(Ω₁) ≃ₗᵢ[ℝ] H^s(Ω₂)` for `Ω₁ =ᵐ[volume] Ω₂` and `(a, b)` vs `[a, b]`.
* `MeasureTheory.GagliardoH.compLipschitzZero`, `MeasureTheory.GagliardoH.abs`,
  `MeasureTheory.GagliardoH.posPart`, `MeasureTheory.GagliardoH.negPart`: Markovian normal
  contractions on `H^s(Ω)`.

## References

* Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, Khidir Shaib Mohamed, *A fractional
  variational problem on a continuous-discrete time scale: coercivity and weak solvability*,
  arXiv:2603.14178 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Function constructors, constants, and null-set domain invariance -/

section ConstructorsAndCongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Construct an element of `GagliardoH s Ω` from a function `u : E → ℝ` satisfying
`TauCeti.MemWsp 2 s Ω u`. -/
def GagliardoH.ofMemWsp {s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp 2 s Ω u) : GagliardoH s Ω := by
  have hu2 : MemLp u 2 (volume.restrict Ω) := by
    simpa only [ENNReal.ofReal_ofNat] using hu.memLp
  exact ⟨hu2.toLp u, by
    rw [gagliardoEnergy_congr_ae hu2.coeFn_toLp]
    exact hu.gagliardoEnergy_ne_top⟩

/-- Almost-everywhere evaluation of `(GagliardoH.ofMemWsp hu).toLp` on `Ω`. -/
theorem GagliardoH.coeFn_ofMemWsp {s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp 2 s Ω u) :
    ((GagliardoH.ofMemWsp hu).toLp : E → ℝ) =ᵐ[volume.restrict Ω] u := by
  have hu2 : MemLp u 2 (volume.restrict Ω) := by
    simpa only [ENNReal.ofReal_ofNat] using hu.memLp
  exact hu2.coeFn_toLp

@[simp, grind =] theorem gagliardoSeminormSq_ofMemWsp {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : MemWsp 2 s Ω u) :
    gagliardoSeminormSq s Ω (GagliardoH.ofMemWsp hu) = (gagliardoEnergy 2 s Ω u).toReal := by
  rw [gagliardoSeminormSq_def, gagliardoEnergy_congr_ae (GagliardoH.coeFn_ofMemWsp hu)]

@[simp, grind =] theorem GagliardoH.norm_ofMemWsp {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : MemWsp 2 s Ω u) : ‖GagliardoH.ofMemWsp hu‖ = wspNorm 2 s Ω u := by
  rw [GagliardoH.norm_eq_wspNorm, wspNorm_congr_ae (GagliardoH.coeFn_ofMemWsp hu)]

/-- Constant function element in `GagliardoH s Ω` on any finite-measure domain `Ω`. -/
def GagliardoH.const (s : ℝ) {Ω : Set E} (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) :
    GagliardoH s Ω :=
  GagliardoH.ofMemWsp (memWsp_const_of_measure_lt_top two_pos s hΩ c)

/-- Almost-everywhere evaluation of `(GagliardoH.const s hΩ c).toLp`. -/
theorem GagliardoH.coeFn_const (s : ℝ) {Ω : Set E} (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) :
    ((GagliardoH.const s hΩ c).toLp : E → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ c :=
  GagliardoH.coeFn_ofMemWsp (memWsp_const_of_measure_lt_top two_pos s hΩ c)

@[simp, grind =] theorem GagliardoH.diffLp_const (s : ℝ) {Ω : Set E}
    (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) :
    GagliardoH.diffLp (GagliardoH.const s hΩ c) = 0 := by
  apply Lp.ext
  filter_upwards [GagliardoH.coeFn_diffLp (GagliardoH.const s hΩ c),
    Lp.coeFn_zero ℝ 2 (gagliardoProdMeasure s Ω),
    ae_gagliardoProdMeasure_of_ae_restrict (GagliardoH.coeFn_const s hΩ c)]
    with z hdiff hz ⟨hx, hy⟩
  rw [hdiff, hz, Pi.zero_apply, hx, hy, sub_self]

@[simp, grind =] theorem gagliardoSeminormSq_const (s : ℝ) {Ω : Set E}
    (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) :
    gagliardoSeminormSq s Ω (GagliardoH.const s hΩ c) = 0 := by
  simp [gagliardoSeminormSq_eq_norm_diffLp_sq]

@[simp, grind =] theorem gagliardoBilin_const_left (s : ℝ) {Ω : Set E}
    (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) (v : GagliardoH s Ω) :
    gagliardoBilin s Ω (GagliardoH.const s hΩ c) v = 0 := by simp [gagliardoBilin_def]

@[simp, grind =] theorem gagliardoBilin_const_right (s : ℝ) {Ω : Set E}
    (hΩ : (volume : Measure E) Ω < ⊤) (u : GagliardoH s Ω) (c : ℝ) :
    gagliardoBilin s Ω u (GagliardoH.const s hΩ c) = 0 := by simp [gagliardoBilin_def]

private theorem gagliardoEnergy_congr_restrict (p s : ℝ) {Ω₁ Ω₂ : Set E}
    (hμ : (volume : Measure E).restrict Ω₁ = (volume : Measure E).restrict Ω₂) (f : E → ℝ) :
    gagliardoEnergy p s Ω₁ f = gagliardoEnergy p s Ω₂ f := by simp only [gagliardoEnergy_def, hμ]

private theorem wspNorm_congr_restrict (p s : ℝ) {Ω₁ Ω₂ : Set E}
    (hμ : (volume : Measure E).restrict Ω₁ = (volume : Measure E).restrict Ω₂) (f : E → ℝ) :
    wspNorm p s Ω₁ f = wspNorm p s Ω₂ f := by simp only [wspNorm_def, gagliardoEnergy_def, hμ]

private theorem memWsp_of_restrict_eq {s : ℝ} {Ω₁ Ω₂ : Set E}
    (hμ : (volume : Measure E).restrict Ω₁ = (volume : Measure E).restrict Ω₂)
    (u : GagliardoH s Ω₁) :
    MemWsp 2 s Ω₂ u.toLp := by
  let f : E → ℝ := u.toLp
  have hlp₁ : MemLp f 2 ((volume : Measure E).restrict Ω₁) := Lp.memLp u.toLp
  have hlp₂ : MemLp f 2 ((volume : Measure E).restrict Ω₂) := hμ ▸ hlp₁
  rw [memWsp_iff, ENNReal.ofReal_ofNat, ← gagliardoEnergy_congr_restrict 2 s hμ]
  exact ⟨hlp₂, u.gagliardoEnergy_ne_top'⟩

private def congrSetLinearMap (s : ℝ) {Ω₁ Ω₂ : Set E}
    (hμ : (volume : Measure E).restrict Ω₁ = (volume : Measure E).restrict Ω₂) :
    GagliardoH s Ω₁ →ₗ[ℝ] GagliardoH s Ω₂ where
  toFun u := GagliardoH.ofMemWsp (memWsp_of_restrict_eq hμ u)
  map_add' u₁ u₂ := GagliardoH.ext <| Lp.ext <| by
    let f₁ : E → ℝ := u₁.toLp
    let f₂ : E → ℝ := u₂.toLp
    let f₁₂ : E → ℝ := (u₁ + u₂).toLp
    have hadd₁ : f₁₂ =ᵐ[volume.restrict Ω₁] f₁ + f₂ := Lp.coeFn_add u₁.toLp u₂.toLp
    have hadd₂ : f₁₂ =ᵐ[volume.restrict Ω₂] f₁ + f₂ := hμ ▸ hadd₁
    filter_upwards [GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ (u₁ + u₂)), hadd₂,
      Lp.coeFn_add (GagliardoH.ofMemWsp (memWsp_of_restrict_eq hμ u₁)).toLp
        (GagliardoH.ofMemWsp (memWsp_of_restrict_eq hμ u₂)).toLp,
      GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ u₁),
      GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ u₂)]
      with x h12 hsum hadd h1 h2
    dsimp only [f₁₂, f₁, f₂] at hsum
    rw [h12, hsum, Pi.add_apply, GagliardoH.toLp_add, hadd, Pi.add_apply, h1, h2]
  map_smul' c u := GagliardoH.ext <| Lp.ext <| by
    let f : E → ℝ := u.toLp
    let fc : E → ℝ := (c • u).toLp
    have hsmul₁ : fc =ᵐ[volume.restrict Ω₁] c • f := Lp.coeFn_smul c u.toLp
    have hsmul₂ : fc =ᵐ[volume.restrict Ω₂] c • f := hμ ▸ hsmul₁
    filter_upwards [GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ (c • u)), hsmul₂,
      Lp.coeFn_smul c (GagliardoH.ofMemWsp (memWsp_of_restrict_eq hμ u)).toLp,
      GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ u)]
      with x hcu hcs hsmul hu'
    dsimp only [fc, f] at hcs
    rw [hcu, hcs, Pi.smul_apply, RingHom.id_apply, GagliardoH.toLp_smul, hsmul, Pi.smul_apply, hu']

/-- Canonical surjective linear isometry `GagliardoH s Ω₁ ≃ₗᵢ[ℝ] GagliardoH s Ω₂` when `Ω₁` and
`Ω₂` differ by a Lebesgue-null set (`Ω₁ =ᵐ[volume] Ω₂`). -/
def GagliardoH.congrSet (s : ℝ) {Ω₁ Ω₂ : Set E} (h : Ω₁ =ᵐ[volume] Ω₂) :
    GagliardoH s Ω₁ ≃ₗᵢ[ℝ] GagliardoH s Ω₂ := by
  have hμ : (volume : Measure E).restrict Ω₁ = (volume : Measure E).restrict Ω₂ :=
    Measure.restrict_congr_set h
  refine LinearIsometryEquiv.mk
    (LinearEquiv.ofLinearMap (congrSetLinearMap s hμ) (congrSetLinearMap s hμ.symm)
      (LinearMap.ext fun v ↦ GagliardoH.ext <| Lp.ext <| by
        let g₁ : E → ℝ := (congrSetLinearMap s hμ.symm v).toLp
        let g₀ : E → ℝ := v.toLp
        have hc₁ : g₁ =ᵐ[volume.restrict Ω₁] g₀ :=
          GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ.symm v)
        have hc₂ : g₁ =ᵐ[volume.restrict Ω₂] g₀ := hμ ▸ hc₁
        exact (GagliardoH.coeFn_ofMemWsp
          (memWsp_of_restrict_eq hμ (congrSetLinearMap s hμ.symm v))).trans hc₂)
      (LinearMap.ext fun u ↦ GagliardoH.ext <| Lp.ext <| by
        let f₂ : E → ℝ := (congrSetLinearMap s hμ u).toLp
        let f₀ : E → ℝ := u.toLp
        have hc₂ : f₂ =ᵐ[volume.restrict Ω₂] f₀ :=
          GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq hμ u)
        have hc₁ : f₂ =ᵐ[volume.restrict Ω₁] f₀ := hμ.symm ▸ hc₂
        exact (GagliardoH.coeFn_ofMemWsp
          (memWsp_of_restrict_eq hμ.symm (congrSetLinearMap s hμ u))).trans hc₁))
    (fun u ↦ by
      change ‖GagliardoH.ofMemWsp (memWsp_of_restrict_eq hμ u)‖ = ‖u‖
      rw [GagliardoH.norm_ofMemWsp, GagliardoH.norm_eq_wspNorm, wspNorm_congr_restrict 2 s hμ])

/-- Almost-everywhere evaluation of `(GagliardoH.congrSet s h u).toLp` on `Ω₂`. -/
theorem GagliardoH.coeFn_congrSet (s : ℝ) {Ω₁ Ω₂ : Set E} (h : Ω₁ =ᵐ[volume] Ω₂)
    (u : GagliardoH s Ω₁) :
    ((GagliardoH.congrSet s h u).toLp : E → ℝ) =ᵐ[volume.restrict Ω₂] u.toLp :=
  GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq (Measure.restrict_congr_set h) u)

@[simp, grind =] theorem GagliardoH.congrSet_refl (s : ℝ) (Ω : Set E) (u : GagliardoH s Ω) :
    GagliardoH.congrSet s Filter.EventuallyEqSet.rfl u = u :=
  GagliardoH.ext (Lp.ext (GagliardoH.coeFn_congrSet s Filter.EventuallyEqSet.rfl u))

@[simp, grind =] theorem GagliardoH.congrSet_symm (s : ℝ) {Ω₁ Ω₂ : Set E} (h : Ω₁ =ᵐ[volume] Ω₂) :
    (GagliardoH.congrSet s h).symm = GagliardoH.congrSet s h.symm := by
  refine LinearIsometryEquiv.ext fun v ↦ GagliardoH.ext (Lp.ext ?_)
  have h1 : (((GagliardoH.congrSet s h).symm v).toLp : E → ℝ) =ᵐ[volume.restrict Ω₁] v.toLp :=
    GagliardoH.coeFn_ofMemWsp (memWsp_of_restrict_eq (Measure.restrict_congr_set h).symm v)
  exact h1.trans (GagliardoH.coeFn_congrSet s h.symm v).symm

@[simp, grind =] theorem gagliardoSeminormSq_congrSet (s : ℝ) {Ω₁ Ω₂ : Set E}
    (h : Ω₁ =ᵐ[volume] Ω₂) (u : GagliardoH s Ω₁) :
    gagliardoSeminormSq s Ω₂ (GagliardoH.congrSet s h u) = gagliardoSeminormSq s Ω₁ u := by
  rw [gagliardoSeminormSq_def, gagliardoEnergy_congr_ae (GagliardoH.coeFn_congrSet s h u),
    gagliardoSeminormSq_def, gagliardoEnergy_congr_restrict 2 s (Measure.restrict_congr_set h)]

@[simp, grind =] theorem gagliardoBilin_congrSet (s : ℝ) {Ω₁ Ω₂ : Set E} (h : Ω₁ =ᵐ[volume] Ω₂)
    (u v : GagliardoH s Ω₁) :
    gagliardoBilin s Ω₂ (GagliardoH.congrSet s h u) (GagliardoH.congrSet s h v) =
      gagliardoBilin s Ω₁ u v := by
  have hinner : ⟪GagliardoH.congrSet s h u, GagliardoH.congrSet s h v⟫_ℝ = ⟪u, v⟫_ℝ :=
    (GagliardoH.congrSet s h).inner_map_map u v
  have hlp : ⟪(GagliardoH.congrSet s h u).toLp, (GagliardoH.congrSet s h v).toLp⟫_ℝ =
      ⟪u.toLp, v.toLp⟫_ℝ := by
    have hμ := Measure.restrict_congr_set h
    let fu : E → ℝ := u.toLp
    let fv : E → ℝ := v.toLp
    have hc : ∫ a, ⟪(GagliardoH.congrSet s h u).toLp a,
        (GagliardoH.congrSet s h v).toLp a⟫_ℝ ∂volume.restrict Ω₂ =
        ∫ a, ⟪fu a, fv a⟫_ℝ ∂volume.restrict Ω₂ := by
      refine integral_congr_ae ?_
      filter_upwards [GagliardoH.coeFn_congrSet s h u, GagliardoH.coeFn_congrSet s h v]
        with a hau hav
      rw [hau, hav]
    rw [L2.inner_def, hc, ← hμ, L2.inner_def]
  rw [GagliardoH.inner_eq, GagliardoH.inner_eq, hlp] at hinner
  linarith

/-- Canonical surjective linear isometry `GagliardoH s (Ioo a b) ≃ₗᵢ[ℝ] GagliardoH s (Icc a b)` on
one-dimensional intervals. -/
def GagliardoH.congrIooIcc (s a b : ℝ) :
    GagliardoH s (Set.Ioo a b) ≃ₗᵢ[ℝ] GagliardoH s (Set.Icc a b) :=
  GagliardoH.congrSet s MeasureTheory.Ioo_ae_eq_Icc

end ConstructorsAndCongr

/-! ### Markovian normal contractions -/

section MarkovContractions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace GagliardoH

private theorem memWsp_comp_of_lipschitzZero {s : ℝ} {Ω : Set E} {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf0 : f 0 = 0) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (u : GagliardoH s Ω) :
    MemWsp 2 s Ω (fun x : E ↦ f (u.toLp x)) := by
  let K : ℝ≥0 := ⟨L, hL⟩
  have hK : (K : ℝ) = L := rfl
  have hf_lip : LipschitzWith K f := fun a b ↦ by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal, hK,
      ← ENNReal.ofReal_mul hL]
    exact ENNReal.ofReal_le_ofReal (hf a b)
  have hmem_lp : MemLp (fun x : E ↦ f (u.toLp x)) 2 (volume.restrict Ω) := by
    refine MemLp.of_le_mul (Lp.memLp u.toLp)
      (hf_lip.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.toLp))
      (c := L) (ae_of_all _ fun x ↦ ?_)
    simpa only [hf0, sub_zero, Real.norm_eq_abs] using hf (u.toLp x) 0
  have henergy : gagliardoEnergy 2 s Ω (fun x : E ↦ f (u.toLp x)) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)
        u.gagliardoEnergy_ne_top')
      (gagliardoEnergy_comp_le_of_lipschitz zero_le_two s Ω hL hf u.toLp)
  rw [memWsp_iff, ENNReal.ofReal_ofNat]
  exact ⟨hmem_lp, henergy⟩

/-- Postcomposition of `u : GagliardoH s Ω` by a zero-preserving `L`-Lipschitz map `f : ℝ → ℝ`
(`f 0 = 0`, `|f a - f b| ≤ L * |a - b|`). -/
def compLipschitzZero {s : ℝ} {Ω : Set E} {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf0 : f 0 = 0)
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (u : GagliardoH s Ω) : GagliardoH s Ω :=
  ofMemWsp (memWsp_comp_of_lipschitzZero hL hf0 hf u)

/-- Almost-everywhere evaluation of `(GagliardoH.compLipschitzZero hL hf0 hf u).toLp`. -/
theorem coeFn_compLipschitzZero {s : ℝ} {Ω : Set E} {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf0 : f 0 = 0) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (u : GagliardoH s Ω) :
    ((compLipschitzZero hL hf0 hf u).toLp : E → ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ f (u.toLp x) :=
  coeFn_ofMemWsp (memWsp_comp_of_lipschitzZero hL hf0 hf u)

/-- Quadratic seminorm bound for `GagliardoH.compLipschitzZero`:
`gagliardoSeminormSq s Ω (compLipschitzZero ...) ≤ L ^ 2 * gagliardoSeminormSq s Ω u`. -/
theorem gagliardoSeminormSq_compLipschitzZero_le {s : ℝ} {Ω : Set E} {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf0 : f 0 = 0) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω (compLipschitzZero hL hf0 hf u) ≤
      L ^ 2 * gagliardoSeminormSq s Ω u := by
  rw [gagliardoSeminormSq_def, gagliardoEnergy_congr_ae (coeFn_compLipschitzZero hL hf0 hf u)]
  have hfin : ENNReal.ofReal L ^ (2 : ℝ) * gagliardoEnergy 2 s Ω u.toLp ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)
      u.gagliardoEnergy_ne_top'
  have hle := ENNReal.toReal_mono hfin
    (gagliardoEnergy_comp_le_of_lipschitz zero_le_two s Ω hL hf u.toLp)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL, Real.rpow_two,
    ← gagliardoSeminormSq_def] at hle

/-- Norm contraction bound for `GagliardoH.compLipschitzZero`:
`‖compLipschitzZero hL hf0 hf u‖ ≤ L * ‖u‖`. -/
theorem norm_compLipschitzZero_le {s : ℝ} {Ω : Set E} {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf0 : f 0 = 0) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (u : GagliardoH s Ω) :
    ‖compLipschitzZero hL hf0 hf u‖ ≤ L * ‖u‖ := by
  have hlp : ‖(compLipschitzZero hL hf0 hf u).toLp‖ ≤ L * ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have heLp : eLpNorm (compLipschitzZero hL hf0 hf u).toLp 2 (volume.restrict Ω) ≤
        ENNReal.ofReal L * eLpNorm u.toLp 2 (volume.restrict Ω) := by
      calc eLpNorm (compLipschitzZero hL hf0 hf u).toLp 2 (volume.restrict Ω)
          = eLpNorm (fun x : E ↦ f (u.toLp x)) 2 (volume.restrict Ω) :=
            eLpNorm_congr_ae (coeFn_compLipschitzZero hL hf0 hf u)
        _ ≤ eLpNorm (L • (u.toLp : E → ℝ)) 2 (volume.restrict Ω) :=
            eLpNorm_mono_ae
              ((memWsp_comp_of_lipschitzZero hL hf0 hf u).memLp.aestronglyMeasurable)
              (ae_of_all _ fun x ↦ by
                rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs (f _), Real.norm_eq_abs L,
                  Real.norm_eq_abs (u.toLp x), abs_of_nonneg hL]
                simpa only [hf0, sub_zero] using hf (u.toLp x) 0)
        _ = ENNReal.ofReal L * eLpNorm u.toLp 2 (volume.restrict Ω) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hL]
    have hfin : ENNReal.ofReal L * eLpNorm u.toLp 2 (volume.restrict Ω) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u.toLp).eLpNorm_lt_top.ne
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] using ENNReal.toReal_mono hfin heLp
  have hsq : ‖compLipschitzZero hL hf0 hf u‖ ^ 2 ≤ (L * ‖u‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, norm_sq_eq, mul_add]
    refine add_le_add ?_ (gagliardoSeminormSq_compLipschitzZero_le hL hf0 hf u)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hlp 2
  exact le_of_sq_le_sq hsq (mul_nonneg hL (norm_nonneg u))

private theorem abs_abs_sub_le_one_mul (a b : ℝ) : |(|a|) - (|b|)| ≤ 1 * |a - b| := by
  simpa only [one_mul] using abs_abs_sub_abs_le a b

/-- Pointwise absolute value `|u|` in `GagliardoH s Ω`. -/
def abs {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : GagliardoH s Ω :=
  compLipschitzZero (f := fun t : ℝ ↦ |t|) zero_le_one abs_zero abs_abs_sub_le_one_mul u

/-- Almost-everywhere evaluation of `(GagliardoH.abs u).toLp`. -/
theorem coeFn_abs {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    ((abs u).toLp : E → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ |u.toLp x| :=
  coeFn_compLipschitzZero (f := fun t : ℝ ↦ |t|) zero_le_one abs_zero abs_abs_sub_le_one_mul u

/-- Taking absolute values does not increase `MeasureTheory.gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_abs_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω (abs u) ≤ gagliardoSeminormSq s Ω u := by
  unfold abs
  simpa only [one_pow, one_mul] using gagliardoSeminormSq_compLipschitzZero_le
    (f := fun t : ℝ ↦ |t|) zero_le_one abs_zero abs_abs_sub_le_one_mul u

/-- Taking absolute values does not increase the `H^s(Ω)` norm. -/
theorem norm_abs_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : ‖abs u‖ ≤ ‖u‖ := by
  unfold abs
  simpa only [one_mul] using norm_compLipschitzZero_le (f := fun t : ℝ ↦ |t|) zero_le_one abs_zero
    abs_abs_sub_le_one_mul u

private theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ 1 * |a - b| := by
  rw [one_mul]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [max_eq_left ha, max_eq_left hb]

/-- Positive part `u_+ = max u 0` in `GagliardoH s Ω`. -/
def posPart {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : GagliardoH s Ω :=
  compLipschitzZero (f := fun t : ℝ ↦ max t 0) zero_le_one (max_self 0) abs_max_zero_sub_le u

/-- Almost-everywhere evaluation of `(GagliardoH.posPart u).toLp`. -/
theorem coeFn_posPart {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    ((posPart u).toLp : E → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ max (u.toLp x) 0 :=
  coeFn_compLipschitzZero (f := fun t : ℝ ↦ max t 0) zero_le_one (max_self 0) abs_max_zero_sub_le u

/-- Taking the positive part does not increase `MeasureTheory.gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_posPart_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω (posPart u) ≤ gagliardoSeminormSq s Ω u := by
  unfold posPart
  simpa only [one_pow, one_mul] using gagliardoSeminormSq_compLipschitzZero_le
    (f := fun t : ℝ ↦ max t 0) zero_le_one (max_self 0) abs_max_zero_sub_le u

/-- Taking the positive part does not increase the `H^s(Ω)` norm. -/
theorem norm_posPart_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : ‖posPart u‖ ≤ ‖u‖ := by
  unfold posPart
  simpa only [one_mul] using norm_compLipschitzZero_le (f := fun t : ℝ ↦ max t 0) zero_le_one
    (max_self 0) abs_max_zero_sub_le u

/-- Negative part `u_- = max (-u) 0` in `GagliardoH s Ω`. -/
def negPart {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : GagliardoH s Ω :=
  posPart (-u)

/-- Almost-everywhere evaluation of `(GagliardoH.negPart u).toLp`. -/
theorem coeFn_negPart {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    ((negPart u).toLp : E → ℝ) =ᵐ[volume.restrict Ω] fun x ↦ max (-u.toLp x) 0 := by
  filter_upwards [coeFn_posPart (-u), Lp.coeFn_neg u.toLp] with x hx hneg
  change ((posPart (-u)).toLp : E → ℝ) x = max (-u.toLp x) 0
  rw [hx, toLp_neg, hneg, Pi.neg_apply]

/-- Taking the negative part does not increase `MeasureTheory.gagliardoSeminormSq`. -/
theorem gagliardoSeminormSq_negPart_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) :
    gagliardoSeminormSq s Ω (negPart u) ≤ gagliardoSeminormSq s Ω u :=
  (gagliardoSeminormSq_posPart_le (-u)).trans_eq (gagliardoSeminormSq_neg s Ω u)

/-- Taking the negative part does not increase the `H^s(Ω)` norm. -/
theorem norm_negPart_le {s : ℝ} {Ω : Set E} (u : GagliardoH s Ω) : ‖negPart u‖ ≤ ‖u‖ :=
  (norm_posPart_le (-u)).trans_eq (norm_neg u)

end GagliardoH

end MarkovContractions

end MeasureTheory
