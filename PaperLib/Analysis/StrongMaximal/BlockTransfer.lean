module

public import PaperLib.Analysis.StrongMaximal.StrongWeight

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Coordinate-Block Splitting and Recursive Coordinate-Pair Domination

This module develops the product coordinate splitting, coordinate-block dyadic maximal operators,
and recursive two-dimensional coordinate-pair domination for the dyadic strong maximal operator on
`Fin d → ℝ`:

1. **Product coordinate splitting (`piFinTwoProdEquiv`)**: measure-preserving measurable
   equivalence `(Fin (d + 2) → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin d → ℝ)` splitting off the leading two
   coordinates, together with Tonelli factorization of dyadic rectangle averages
   (`setLAverage_dyadicRect_split_two`).
2. **Coordinate-block dyadic maximal operators (`dyadicCoordMaximal1D`,
   `dyadicCoordPairMaximal`)**: maximal operators acting along a single coordinate `i : Fin d` or
   a coordinate pair `(i, j) : Fin d × Fin d` while holding remaining coordinates fixed, with Borel
   measurability, monotonicity, `L^∞` non-expansiveness, subadditivity, and slice identities.
3. **Recursive coordinate-pair domination (`iteratedPairDyadicMaximal`,
   `dyadicStrongMaximal_le_iteratedPairDyadicMaximal`)**: recursive composition of two-dimensional
   dyadic strong maximal operators over consecutive coordinate pairs dominating
   `dyadicStrongMaximal` pointwise in every dimension `d : ℕ`.

## Main declarations

* `MeasureTheory.piFinTwoProdEquiv`, `MeasureTheory.volume_preserving_piFinTwoProdEquiv`,
  `MeasureTheory.setLAverage_dyadicRect_split_two`.
* `MeasureTheory.dyadicCoordMaximal1D`, `MeasureTheory.dyadicCoordPairMaximal`,
  `MeasureTheory.measurable_dyadicCoordMaximal1D`,
  `MeasureTheory.measurable_dyadicCoordPairMaximal`.
* `MeasureTheory.iteratedPairDyadicMaximal`,
  `MeasureTheory.dyadicStrongMaximal_le_iteratedPairDyadicMaximal`.

## References

* Sheldy Ombrosi, Guillermo Rey, *Improved weighted bounds for the strong maximal function*,
  arXiv:2609.17246 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section Helpers

private lemma measurable_comp_countable_idx {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] {m : α → ι} (hm : Measurable m)
    {ψ : ι → α → ℝ≥0∞} (hψ : ∀ k, Measurable (ψ k)) :
    Measurable fun x ↦ ψ (m x) x := by
  have heq : (fun x ↦ ψ (m x) x) = fun x ↦ ∑' k : ι, (m ⁻¹' {k}).indicator (ψ k) x := by
    ext x
    rw [tsum_eq_single (m x)]
    · simp
    · intro k hk
      simp [Ne.symm hk]
  rw [heq]
  exact Measurable.tsum fun k ↦ (hψ k).indicator (hm (measurableSet_singleton k))

private lemma lintegral_prod_le_lintegral_lintegral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν] (g : α × β → ℝ≥0∞) :
    ∫⁻ p, g p ∂(μ.prod ν) ≤ ∫⁻ z, ∫⁻ y, g (z, y) ∂ν ∂μ := by
  obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq (μ.prod ν) g
  rw [hueq, lintegral_prod u hum.aemeasurable]
  exact lintegral_mono fun z ↦ lintegral_mono fun y ↦ hule (z, y)

private lemma ae_eq_of_mp_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {f g : α → ℝ≥0∞} (h : ∀ᵐ p ∂ν, f (e.symm p) = g (e.symm p)) : f =ᵐ[μ] g := by
  have h1 : ∀ᵐ x ∂μ, f (e.symm (e x)) = g (e.symm (e x)) := he.quasiMeasurePreserving.ae h
  filter_upwards [h1] with x hx
  simpa using hx

private lemma ae_ae_slice_of_mp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {κ : Measure γ}
    [SigmaFinite ν] [SigmaFinite κ] (e : α ≃ᵐ β × γ)
    (he : MeasurePreserving e.symm (ν.prod κ) μ) {P : α → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂κ, ∀ᵐ z ∂ν, P (e.symm (z, y)) := by
  have h1 : ∀ᵐ q : γ × β ∂(κ.prod ν), P ((MeasurableEquiv.prodComm.trans e.symm) q) :=
    (Measure.measurePreserving_swap.trans he).quasiMeasurePreserving.ae hP
  exact Measure.ae_ae_of_ae_prod h1

private lemma ae_prod_of_ae_snd {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {ν : Measure β} {κ : Measure γ} [SigmaFinite κ] {P : γ → Prop}
    (hP : ∀ᵐ y ∂κ, P y) : ∀ᵐ p : β × γ ∂(ν.prod κ), P p.2 := by
  rw [ae_iff] at hP ⊢
  have hpre : {p : β × γ | ¬ P p.2} = Set.univ ×ˢ {y : γ | ¬ P y} := by ext p; simp
  rw [hpre, Measure.prod_prod, hP, mul_zero]

private lemma volume_preserving_piPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ) volume volume := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
  have he_symm : MeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (s ∘ σ.symm) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Function.comp_apply]
      exact ⟨fun h j ↦ by
        have hj : x (σ (σ.symm j)) ∈ s (σ.symm j) := h (σ.symm j)
        rwa [Equiv.apply_symm_apply] at hj,
      fun h i ↦ by
        have hi : x (σ i) ∈ s (σ.symm (σ i)) := h (σ i)
        rwa [Equiv.symm_apply_apply] at hi⟩
    rw [e.symm.map_apply, hpre, volume_pi_pi]
    exact Equiv.prod_comp σ.symm (fun i ↦ volume (s i))
  exact he_symm.symm

end Helpers

/-! ### 1. Product Coordinate Splitting and Dyadic Rectangle Factorization -/

section PiTwoSplit

/-- Measurable equivalence splitting `(Fin (d + 2) → ℝ)` into the first two coordinates
`Fin 2 → ℝ` and the tail `Fin d → ℝ`. -/
def piFinTwoProdEquiv (d : ℕ) : (Fin (d + 2) → ℝ) ≃ᵐ (Fin 2 → ℝ) × (Fin d → ℝ) where
  toFun x := (![x 0, x 1], Fin.tail (Fin.tail x))
  invFun p := Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2)
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k ↦ ?_) j <;> rfl
  right_inv p := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> exact measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ.succ)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
      · exact (measurable_pi_apply k).comp measurable_snd

@[simp]
theorem piFinTwoProdEquiv_apply (d : ℕ) (x : Fin (d + 2) → ℝ) :
    piFinTwoProdEquiv d x = (![x 0, x 1], Fin.tail (Fin.tail x)) := by rfl

@[simp]
theorem piFinTwoProdEquiv_symm_apply (d : ℕ) (p : (Fin 2 → ℝ) × (Fin d → ℝ)) :
    (piFinTwoProdEquiv d).symm p = Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2) := by rfl

/-- The coordinate split `piFinTwoProdEquiv d` preserves Lebesgue measure on `Fin (d + 2) → ℝ`. -/
theorem volume_preserving_piFinTwoProdEquiv (d : ℕ) :
    MeasurePreserving (piFinTwoProdEquiv d) volume volume := by
  set e := piFinTwoProdEquiv d
  have he_symm : MeasurePreserving e.symm volume volume := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi ![s 0, s 1]) ×ˢ (Set.univ.pi fun j : Fin d ↦ s j.succ.succ) := by
      ext ⟨z, y⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · intro h
        refine ⟨fun i ↦ ?_, fun j ↦ h j.succ.succ⟩
        fin_cases i
        · exact h 0
        · exact h 1
      · rintro ⟨hz, hy⟩ i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hz 0
        · refine Fin.cases ?_ (fun k ↦ ?_) j
          · exact hz 1
          · exact hy k
    rw [e.symm.map_apply, hpre, Measure.volume_eq_prod, Measure.prod_prod,
      volume_pi_pi, volume_pi_pi, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]
    rfl
  exact he_symm.symm

/-- Preimage of a `(d + 2)`-dimensional dyadic rectangle under `(piFinTwoProdEquiv d).symm`. -/
theorem dyadicRect_piFinTwoProd_preimage {d : ℕ} (𝒟 : Fin (d + 2) → DyadicGrid)
    (k m : Fin (d + 2) → ℤ) :
    (piFinTwoProdEquiv d).symm ⁻¹' (dyadicRect 𝒟 k m) =
      dyadicRect ![𝒟 0, 𝒟 1] ![k 0, k 1] ![m 0, m 1] ×ˢ
        dyadicRect (Fin.tail (Fin.tail 𝒟)) (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail m)) := by
  ext ⟨z, y⟩
  simp only [mem_preimage, mem_prod, mem_dyadicRect_iff, piFinTwoProdEquiv_symm_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ h j.succ.succ⟩
    fin_cases i
    · exact h 0
    · exact h 1
  · rintro ⟨hz, hy⟩ i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact hz 0
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · exact hz 1
      · exact hy k

/-- Factorization of the Lebesgue measure of a `(d + 2)`-dimensional dyadic rectangle into its
leading `2`-coordinate face and trailing `d`-coordinate face. -/
theorem volume_dyadicRect_split_two {d : ℕ} (𝒟 : Fin (d + 2) → DyadicGrid)
    (k m : Fin (d + 2) → ℤ) :
    volume (dyadicRect 𝒟 k m) =
      volume (dyadicRect ![𝒟 0, 𝒟 1] ![k 0, k 1] ![m 0, m 1]) *
        volume (dyadicRect (Fin.tail (Fin.tail 𝒟))
          (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail m))) := by
  simp only [volume_dyadicRect, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_assoc]
  rfl

/-- Tonelli upper bound for the integral average over a `(d + 2)`-dimensional dyadic rectangle as an
iterated average over the leading `2` coordinates and trailing `d` coordinates. -/
theorem setLAverage_dyadicRect_split_two {d : ℕ} (𝒟 : Fin (d + 2) → DyadicGrid)
    (k m : Fin (d + 2) → ℤ) (g : (Fin (d + 2) → ℝ) → ℝ≥0∞) :
    ⨍⁻ w in dyadicRect 𝒟 k m, g w ∂volume ≤
      ⨍⁻ z in dyadicRect ![𝒟 0, 𝒟 1] ![k 0, k 1] ![m 0, m 1],
        (⨍⁻ y in dyadicRect (Fin.tail (Fin.tail 𝒟)) (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail m)),
          g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume) ∂volume := by
  set R := dyadicRect 𝒟 k m
  set R₀ := dyadicRect ![𝒟 0, 𝒟 1] ![k 0, k 1] ![m 0, m 1]
  set R' := dyadicRect (Fin.tail (Fin.tail 𝒟)) (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail m))
  set e := piFinTwoProdEquiv d
  have he : MeasurePreserving e.symm volume volume := (volume_preserving_piFinTwoProdEquiv d).symm
  have hint_eq : ∫⁻ w in R, g w ∂volume =
      ∫⁻ p in R₀ ×ˢ R', g (Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2)) ∂(volume.prod volume) := by
    rw [← dyadicRect_piFinTwoProd_preimage 𝒟 k m]
    exact (he.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding g R).symm
  have hint_le : ∫⁻ w in R, g w ∂volume ≤
      ∫⁻ z in R₀, ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume ∂volume := by
    rw [hint_eq, ← Measure.prod_restrict]
    exact lintegral_prod_le_lintegral_lintegral (volume.restrict R₀) (volume.restrict R')
      (fun p ↦ g (Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2)))
  have hvolR₀_pos : 0 < volume R₀ := volume_dyadicRect_pos _ _ _
  have hvolR₀_top : volume R₀ ≠ ∞ := volume_dyadicRect_ne_top _ _ _
  have hvolR'_pos : 0 < volume R' := volume_dyadicRect_pos _ _ _
  have hvolR'_top : volume R' ≠ ∞ := volume_dyadicRect_ne_top _ _ _
  rw [setLAverage_eq, volume_dyadicRect_split_two 𝒟 k m,
    ENNReal.div_le_iff_le_mul (.inl (mul_ne_zero hvolR₀_pos.ne' hvolR'_pos.ne'))
      (.inl (ENNReal.mul_ne_top hvolR₀_top hvolR'_top))]
  refine hint_le.trans_eq ?_
  simp_rw [setLAverage_eq, ENNReal.div_eq_inv_mul]
  have hinner : ∀ z : Fin 2 → ℝ,
      ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume =
        volume R' * ((volume R')⁻¹ * ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume) :=
    fun z ↦ by rw [← mul_assoc, ENNReal.mul_inv_cancel hvolR'_pos.ne' hvolR'_top, one_mul]
  calc ∫⁻ z in R₀, ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume ∂volume
      = ∫⁻ z in R₀,
          volume R' * ((volume R')⁻¹ * ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume)
          ∂volume := lintegral_congr hinner
    _ = volume R' * ∫⁻ z in R₀,
          ((volume R')⁻¹ * ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume) ∂volume :=
        lintegral_const_mul' (volume R') _ hvolR'_top
    _ = (((volume R₀)⁻¹ * volume R₀) * ∫⁻ z in R₀,
          ((volume R')⁻¹ * ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume) ∂volume) *
          volume R' := by
        rw [ENNReal.inv_mul_cancel hvolR₀_pos.ne' hvolR₀_top, one_mul, mul_comm]
    _ = ((volume R₀)⁻¹ * ∫⁻ z in R₀,
          ((volume R')⁻¹ * ∫⁻ y in R', g (Fin.cons (z 0) (Fin.cons (z 1) y)) ∂volume) ∂volume) *
          (volume R₀ * volume R') := by ring

end PiTwoSplit

/-! ### 2. Coordinate-Block Dyadic Maximal Operators -/

section CoordBlockMaximal

variable {d : ℕ} {F F' : Type*} [ENorm F] [ENorm F']

/-- One-dimensional dyadic maximal operator acting along coordinate `i : Fin d` on `Fin d → ℝ`
while holding all other coordinates fixed. -/
noncomputable def dyadicCoordMaximal1D (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : ℝ≥0∞ :=
  dyadicMaximal1D (𝒟 i) (fun t ↦ f (Function.update x i t)) (x i)

theorem dyadicCoordMaximal1D_def (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    dyadicCoordMaximal1D 𝒟 i f x =
      dyadicMaximal1D (𝒟 i) (fun t ↦ f (Function.update x i t)) (x i) := by rfl

/-- Two-dimensional dyadic strong maximal operator acting along the coordinate pair `(i, j)` on
`Fin d → ℝ` while holding all remaining coordinates fixed. -/
noncomputable def dyadicCoordPairMaximal (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) : ℝ≥0∞ :=
  dyadicStrongMaximal ![𝒟 i, 𝒟 j]
    (fun z : Fin 2 → ℝ ↦ f (Function.update (Function.update x i (z 0)) j (z 1))) ![x i, x j]

theorem dyadicCoordPairMaximal_def (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    (f : (Fin d → ℝ) → F) (x : Fin d → ℝ) :
    dyadicCoordPairMaximal 𝒟 i j f x =
      dyadicStrongMaximal ![𝒟 i, 𝒟 j]
        (fun z : Fin 2 → ℝ ↦ f (Function.update (Function.update x i (z 0)) j (z 1)))
        ![x i, x j] := by rfl

/-- Borel measurability of `dyadicCoordMaximal1D 𝒟 i f` whenever `y ↦ ‖f y‖ₑ` is Borel
measurable. -/
theorem measurable_dyadicCoordMaximal1D (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    {f : (Fin d → ℝ) → F} (hf : Measurable fun y ↦ ‖f y‖ₑ) :
    Measurable (dyadicCoordMaximal1D 𝒟 i f) := by
  change Measurable fun x ↦ dyadicCoordMaximal1D 𝒟 i f x
  simp only [dyadicCoordMaximal1D_def, dyadicMaximal1D_def]
  refine Measurable.iSup (ι := ℤ) fun k ↦ ?_
  have hm : Measurable fun x : Fin d → ℝ ↦ (𝒟 i).index k (x i) :=
    (measurable_to_countable' fun m ↦ by
      rw [show (𝒟 i).index k ⁻¹' {m} = (𝒟 i).interval k m from
        Set.ext fun _ ↦ (𝒟 i).mem_interval_iff.symm]
      exact (𝒟 i).measurableSet_interval k m).comp (measurable_pi_apply i)
  refine measurable_comp_countable_idx
    (ψ := fun m (x : Fin d → ℝ) ↦ ⨍⁻ t in (𝒟 i).interval k m, ‖f (Function.update x i t)‖ₑ ∂volume)
    hm fun m ↦ ?_
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  refine Measurable.const_mul ?_ _
  have hjoint : Measurable fun p : (Fin d → ℝ) × ℝ ↦ ‖f (Function.update p.1 i p.2)‖ₑ := by
    refine hf.comp (measurable_pi_iff.mpr fun r ↦ ?_)
    by_cases hri : r = i
    · subst hri
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne hri]
      exact (measurable_pi_apply r).comp measurable_fst
  exact hjoint.lintegral_prod_right

/-- Borel measurability of `dyadicCoordPairMaximal 𝒟 i j f` whenever `y ↦ ‖f y‖ₑ` is Borel
measurable. -/
theorem measurable_dyadicCoordPairMaximal (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    {f : (Fin d → ℝ) → F} (hf : Measurable fun y ↦ ‖f y‖ₑ) :
    Measurable (dyadicCoordPairMaximal 𝒟 i j f) := by
  change Measurable fun x ↦ dyadicCoordPairMaximal 𝒟 i j f x
  simp only [dyadicCoordPairMaximal_def, dyadicStrongMaximal_def]
  refine Measurable.iSup (ι := Fin 2 → ℤ) fun k ↦ ?_
  have hm : Measurable fun x : Fin d → ℝ ↦
      fun a : Fin 2 ↦ (![𝒟 i, 𝒟 j] a).index (k a) (![x i, x j] a) := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    refine (measurable_to_countable' fun m ↦ ?_).comp ?_
    · rw [show (![𝒟 i, 𝒟 j] a).index (k a) ⁻¹' {m} = (![𝒟 i, 𝒟 j] a).interval (k a) m from
        Set.ext fun _ ↦ (![𝒟 i, 𝒟 j] a).mem_interval_iff.symm]
      exact (![𝒟 i, 𝒟 j] a).measurableSet_interval (k a) m
    · fin_cases a <;> exact measurable_pi_apply _
  refine measurable_comp_countable_idx
    (ψ := fun m (x : Fin d → ℝ) ↦
      ⨍⁻ z in dyadicRect ![𝒟 i, 𝒟 j] k m,
        ‖f (Function.update (Function.update x i (z 0)) j (z 1))‖ₑ ∂volume) hm fun m ↦ ?_
  simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
  refine Measurable.const_mul ?_ _
  have hjoint : Measurable fun p : (Fin d → ℝ) × (Fin 2 → ℝ) ↦
      ‖f (Function.update (Function.update p.1 i (p.2 0)) j (p.2 1))‖ₑ := by
    refine hf.comp (measurable_pi_iff.mpr fun r ↦ ?_)
    by_cases hrj : r = j
    · subst hrj
      simp only [Function.update_self]
      exact (measurable_pi_apply 1).comp measurable_snd
    · by_cases hri : r = i
      · subst hri
        simp only [Function.update_of_ne hrj, Function.update_self]
        exact (measurable_pi_apply 0).comp measurable_snd
      · simp only [Function.update_of_ne hrj, Function.update_of_ne hri]
        exact (measurable_pi_apply r).comp measurable_fst
  exact hjoint.lintegral_prod_right

/-- Almost-everywhere measurability of `dyadicCoordMaximal1D 𝒟 i f` whenever `y ↦ ‖f y‖ₑ` is
almost everywhere measurable with respect to `volume`. -/
theorem aemeasurable_dyadicCoordMaximal1D (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    {f : (Fin d → ℝ) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    AEMeasurable (dyadicCoordMaximal1D 𝒟 i f) volume := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    set g : (Fin (n + 1) → ℝ) → ℝ≥0∞ := hf.mk fun y ↦ ‖f y‖ₑ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hae_eq : dyadicCoordMaximal1D 𝒟 i f =ᵐ[volume] dyadicCoordMaximal1D 𝒟 i g := by
      refine ae_eq_of_mp_comp e he ?_
      filter_upwards [ae_prod_of_ae_snd (ae_ae_slice_of_mp e he.symm hf.ae_eq_mk)] with p hp
      have hupd : ∀ t : ℝ, Function.update (i.insertNth p.1 p.2) i t =
          Fin.insertNth (α := fun _ ↦ ℝ) i t p.2 := by
        intro t; ext r; by_cases hr : r = i
        · subst hr; simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne]
      have hp' : (fun t : ℝ ↦ ‖f (i.insertNth t p.2)‖ₑ) =ᵐ[volume]
          (fun t : ℝ ↦ ‖g (i.insertNth t p.2)‖ₑ) :=
        hp.mono fun t ht ↦ by
          have ht' : ‖f (i.insertNth t p.2)‖ₑ = g (i.insertNth t p.2) := ht
          exact ht'.trans (eNorm_eq_self _).symm
      change dyadicMaximal1D (𝒟 i)
          (fun t ↦ f (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2) i t))
          (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2 i) =
        dyadicMaximal1D (𝒟 i)
          (fun t ↦ g (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2) i t))
          (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2 i)
      simp only [Fin.insertNth_apply_same, hupd]
      exact congrFun (dyadicMaximal1D_congr_ae hp') p.1
    exact (measurable_dyadicCoordMaximal1D 𝒟 i hf.measurable_mk).aemeasurable.congr hae_eq.symm

/-- Almost-everywhere measurability of `dyadicCoordPairMaximal 𝒟 i j f` whenever `y ↦ ‖f y‖ₑ` is
almost everywhere measurable with respect to `volume`. -/
theorem aemeasurable_dyadicCoordPairMaximal (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    {f : (Fin d → ℝ) → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) :
    AEMeasurable (dyadicCoordPairMaximal 𝒟 i j f) volume := by
  set g : (Fin d → ℝ) → ℝ≥0∞ := hf.mk fun y ↦ ‖f y‖ₑ
  by_cases hij : i = j
  · subst hij
    cases d with
    | zero => exact Fin.elim0 i
    | succ n =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have he : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
      have he1 : MeasurePreserving e1 volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
      have hae_eq : dyadicCoordPairMaximal 𝒟 i i f =ᵐ[volume]
          dyadicCoordPairMaximal 𝒟 i i g := by
        refine ae_eq_of_mp_comp e he ?_
        filter_upwards [ae_prod_of_ae_snd (ae_ae_slice_of_mp e he.symm hf.ae_eq_mk)] with p hp
        have hupd : ∀ t : ℝ, Function.update (i.insertNth p.1 p.2) i t =
            Fin.insertNth (α := fun _ ↦ ℝ) i t p.2 := by
          intro t; ext r; by_cases hr : r = i
          · subst hr; simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne]
        have hupd2 : ∀ z : Fin 2 → ℝ,
            Function.update (Function.update (i.insertNth p.1 p.2) i (z 0)) i (z 1) =
              Fin.insertNth (α := fun _ ↦ ℝ) i (z 1) p.2 := fun z ↦ by
          rw [Function.update_idem]; exact hupd (z 1)
        have hp' : ∀ᵐ t : ℝ ∂volume, ‖f (i.insertNth t p.2)‖ₑ = g (i.insertNth t p.2) := hp
        have hz_ae : ∀ᵐ z : Fin 2 → ℝ ∂volume,
            ‖f (i.insertNth (z 1) p.2)‖ₑ = g (i.insertNth (z 1) p.2) := by
          have h1 : ∀ᵐ q : ℝ × (Fin 1 → ℝ) ∂(volume.prod volume),
              ‖f (i.insertNth q.1 p.2)‖ₑ = g (i.insertNth q.1 p.2) := by
            rw [ae_iff] at hp' ⊢
            have hpre : {q : ℝ × (Fin 1 → ℝ) | ¬ (‖f (i.insertNth q.1 p.2)‖ₑ =
                g (i.insertNth q.1 p.2))} =
                {t : ℝ | ¬ (‖f (i.insertNth t p.2)‖ₑ = g (i.insertNth t p.2))} ×ˢ Set.univ := by
              ext q; simp
            rw [hpre, Measure.prod_prod, hp', zero_mul]
          have h2 := he1.quasiMeasurePreserving.ae h1
          filter_upwards [h2] with z hz
          exact hz
        change dyadicStrongMaximal ![𝒟 i, 𝒟 i]
            (fun z ↦ f (Function.update
              (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2) i (z 0)) i (z 1)))
            ![Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2 i,
              Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2 i] =
          dyadicStrongMaximal ![𝒟 i, 𝒟 i]
            (fun z ↦ g (Function.update
              (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2) i (z 0)) i (z 1)))
            ![Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2 i,
              Fin.insertNth (α := fun _ ↦ ℝ) i p.1 p.2 i]
        simp only [Fin.insertNth_apply_same, hupd2]
        exact congrFun (dyadicStrongMaximal_congr_ae
          (hz_ae.mono fun z hz ↦ hz.trans (eNorm_eq_self _).symm)) _
      exact (measurable_dyadicCoordPairMaximal 𝒟 i i hf.measurable_mk).aemeasurable.congr
        hae_eq.symm
  · cases d with
    | zero => exact Fin.elim0 i
    | succ n =>
      cases n with
      | zero => fin_cases i; fin_cases j; exact absurd rfl hij
      | succ m =>
        let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (0 : Fin (m + 2)) i
        let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) (τ₁ j)
        let σ : Equiv.Perm (Fin (m + 2)) := τ₁.trans τ₂
        have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
        have h0j : (0 : Fin (m + 2)) ≠ τ₁ j := by
          intro h
          have hj : τ₁ 0 = j := by rw [h, Equiv.swap_apply_self]
          exact hij (by simpa [τ₁] using hj)
        have hσi : σ i = 0 := by
          dsimp [σ, τ₁, τ₂]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h0j]
        have hσj : σ j = 1 := by
          simp [σ, τ₂]
        let ePerm : (Fin (m + 2) → ℝ) ≃ᵐ (Fin (m + 2) → ℝ) :=
          MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) ↦ ℝ) σ
        let eFull := ePerm.trans (piFinTwoProdEquiv m)
        have heFull : MeasurePreserving eFull volume volume :=
          (volume_preserving_piPerm σ).trans (volume_preserving_piFinTwoProdEquiv m)
        have hae_eq : dyadicCoordPairMaximal 𝒟 i j f =ᵐ[volume]
            dyadicCoordPairMaximal 𝒟 i j g := by
          refine ae_eq_of_mp_comp eFull heFull ?_
          filter_upwards [ae_prod_of_ae_snd
            (ae_ae_slice_of_mp eFull heFull.symm hf.ae_eq_mk)] with p hp
          set x : Fin (m + 2) → ℝ := ePerm.symm (Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2))
          have hxi : x i = p.1 0 := by
            change (Fin.cons (α := fun _ ↦ ℝ) (p.1 0) (Fin.cons (α := fun _ ↦ ℝ) (p.1 1) p.2))
              (σ i) = p.1 0
            rw [hσi]; rfl
          have hxj : x j = p.1 1 := by
            change (Fin.cons (α := fun _ ↦ ℝ) (p.1 0) (Fin.cons (α := fun _ ↦ ℝ) (p.1 1) p.2))
              (σ j) = p.1 1
            rw [hσj]; rfl
          have hupd : ∀ z : Fin 2 → ℝ,
              Function.update (Function.update x i (z 0)) j (z 1) =
                ePerm.symm (Fin.cons (z 0) (Fin.cons (z 1) p.2)) := by
            intro z; ext r
            change Function.update (Function.update x i (z 0)) j (z 1) r =
              (Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) p.2)) (σ r)
            by_cases hrj : r = j
            · subst hrj; rw [Function.update_self, hσj]; rfl
            · rw [Function.update_of_ne hrj]
              by_cases hri : r = i
              · subst hri; rw [Function.update_self, hσi]; rfl
              · rw [Function.update_of_ne hri]
                have hσr0 : σ r ≠ 0 := by
                  intro h0; exact hri (σ.injective (h0.trans hσi.symm))
                have hσr1 : σ r ≠ 1 := by
                  intro h1; exact hrj (σ.injective (h1.trans hσj.symm))
                obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hσr0
                have hb0 : b ≠ 0 := fun h ↦ hσr1 (hb ▸ h ▸ rfl)
                obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb0
                change (Fin.cons (α := fun _ ↦ ℝ) (p.1 0)
                  (Fin.cons (α := fun _ ↦ ℝ) (p.1 1) p.2)) (σ r) =
                  (Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) p.2)) (σ r)
                rw [← hb]; rfl
          have hfull : eFull.symm p = x := rfl
          have hp' : (fun z : Fin 2 → ℝ ↦
              ‖f (ePerm.symm (Fin.cons (z 0) (Fin.cons (z 1) p.2)))‖ₑ) =ᵐ[volume]
              (fun z : Fin 2 → ℝ ↦
              ‖g (ePerm.symm (Fin.cons (z 0) (Fin.cons (z 1) p.2)))‖ₑ) :=
            hp.mono fun z hz ↦ hz.trans (eNorm_eq_self _).symm
          simp only [dyadicCoordPairMaximal_def, hfull, hxi, hxj, hupd]
          exact congrFun (dyadicStrongMaximal_congr_ae hp') _
        exact (measurable_dyadicCoordPairMaximal 𝒟 i j hf.measurable_mk).aemeasurable.congr
          hae_eq.symm

/-- Pointwise monotonicity of `dyadicCoordMaximal1D`. -/
theorem dyadicCoordMaximal1D_mono (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'} (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Fin d → ℝ) :
    dyadicCoordMaximal1D 𝒟 i f x ≤ dyadicCoordMaximal1D 𝒟 i g x :=
  dyadicMaximal1D_mono_ae (.of_forall fun _ ↦ h _) (x i)

@[simp]
theorem dyadicCoordMaximal1D_enorm (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    (f : (Fin d → ℝ) → F) :
    dyadicCoordMaximal1D 𝒟 i (fun y ↦ ‖f y‖ₑ) = dyadicCoordMaximal1D 𝒟 i f := by
  ext x
  simp [dyadicCoordMaximal1D_def]

/-- `dyadicCoordMaximal1D 𝒟 i f` is bounded pointwise by `b` whenever `∀ y, ‖f y‖ₑ ≤ b`. -/
theorem dyadicCoordMaximal1D_le_of_forall_le (𝒟 : Fin d → DyadicGrid) (i : Fin d)
    {f : (Fin d → ℝ) → F} {b : ℝ≥0∞} (h : ∀ y, ‖f y‖ₑ ≤ b) (x : Fin d → ℝ) :
    dyadicCoordMaximal1D 𝒟 i f x ≤ b :=
  dyadicMaximal1D_le_of_forall_le (fun _ ↦ h _) (x i)

/-- Pointwise monotonicity of `dyadicCoordPairMaximal`. -/
theorem dyadicCoordPairMaximal_mono (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    {f : (Fin d → ℝ) → F} {g : (Fin d → ℝ) → F'} (h : ∀ y, ‖f y‖ₑ ≤ ‖g y‖ₑ) (x : Fin d → ℝ) :
    dyadicCoordPairMaximal 𝒟 i j f x ≤ dyadicCoordPairMaximal 𝒟 i j g x :=
  dyadicStrongMaximal_mono_ae (.of_forall fun _ ↦ h _) ![x i, x j]

@[simp]
theorem dyadicCoordPairMaximal_enorm (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    (f : (Fin d → ℝ) → F) :
    dyadicCoordPairMaximal 𝒟 i j (fun y ↦ ‖f y‖ₑ) = dyadicCoordPairMaximal 𝒟 i j f := by
  ext x
  simp [dyadicCoordPairMaximal_def]

/-- `dyadicCoordPairMaximal 𝒟 i j f` is bounded pointwise by `b` whenever `∀ y, ‖f y‖ₑ ≤ b`. -/
theorem dyadicCoordPairMaximal_le_of_forall_le (𝒟 : Fin d → DyadicGrid) (i j : Fin d)
    {f : (Fin d → ℝ) → F} {b : ℝ≥0∞} (h : ∀ y, ‖f y‖ₑ ≤ b) (x : Fin d → ℝ) :
    dyadicCoordPairMaximal 𝒟 i j f x ≤ b :=
  dyadicStrongMaximal_le_of_forall_le (fun _ ↦ h _) ![x i, x j]

section CoordBlockSubadditive

variable {H : Type*} [TopologicalSpace H] [ESeminormedAddMonoid H]

@[simp]
theorem dyadicCoordMaximal1D_zero (𝒟 : Fin d → DyadicGrid) (i : Fin d) (x : Fin d → ℝ) :
    dyadicCoordMaximal1D 𝒟 i (0 : (Fin d → ℝ) → H) x = 0 := by
  simp [dyadicCoordMaximal1D_def, dyadicMaximal1D_def]

/-- Pointwise subadditivity of `dyadicCoordMaximal1D` along slice `x`. -/
theorem dyadicCoordMaximal1D_add_le (𝒟 : Fin d → DyadicGrid) (i : Fin d) (x : Fin d → ℝ)
    {f g : (Fin d → ℝ) → H} (hf : AEMeasurable (fun t ↦ ‖f (Function.update x i t)‖ₑ) volume) :
    dyadicCoordMaximal1D 𝒟 i (f + g) x ≤
      dyadicCoordMaximal1D 𝒟 i f x + dyadicCoordMaximal1D 𝒟 i g x :=
  dyadicMaximal1D_add_le hf (x i)

@[simp]
theorem dyadicCoordPairMaximal_zero (𝒟 : Fin d → DyadicGrid) (i j : Fin d) (x : Fin d → ℝ) :
    dyadicCoordPairMaximal 𝒟 i j (0 : (Fin d → ℝ) → H) x = 0 := by
  simp [dyadicCoordPairMaximal_def, dyadicStrongMaximal_def]

/-- Pointwise subadditivity of `dyadicCoordPairMaximal` along the coordinate-pair slice at `x`. -/
theorem dyadicCoordPairMaximal_add_le (𝒟 : Fin d → DyadicGrid) (i j : Fin d) (x : Fin d → ℝ)
    {f g : (Fin d → ℝ) → H}
    (hf : AEMeasurable
      (fun z : Fin 2 → ℝ ↦ ‖f (Function.update (Function.update x i (z 0)) j (z 1))‖ₑ) volume) :
    dyadicCoordPairMaximal 𝒟 i j (f + g) x ≤
      dyadicCoordPairMaximal 𝒟 i j f x + dyadicCoordPairMaximal 𝒟 i j g x :=
  dyadicStrongMaximal_add_le hf ![x i, x j]

end CoordBlockSubadditive

/-- Slice evaluation identity for `dyadicCoordMaximal1D` on `i.insertNth t y`. -/
theorem dyadicCoordMaximal1D_insertNth (𝒟 : Fin (d + 1) → DyadicGrid) (i : Fin (d + 1))
    (f : (Fin (d + 1) → ℝ) → F) (t : ℝ) (y : Fin d → ℝ) :
    dyadicCoordMaximal1D 𝒟 i f (i.insertNth t y) =
      dyadicMaximal1D (𝒟 i) (fun s ↦ f (i.insertNth s y)) t := by
  have hupd : ∀ s : ℝ, Function.update (i.insertNth t y) i s =
      Fin.insertNth (α := fun _ ↦ ℝ) i s y := by
    intro s; ext r; by_cases hr : r = i
    · subst hr; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr; simp [Fin.succAbove_ne]
  simp [dyadicCoordMaximal1D_def, hupd]

/-- Slice evaluation identity for `dyadicCoordPairMaximal 𝒟 0 1` on
`Fin.cons (z 0) (Fin.cons (z 1) y)`. -/
theorem dyadicCoordPairMaximal_zero_one_cons (𝒟 : Fin (d + 2) → DyadicGrid)
    (f : (Fin (d + 2) → ℝ) → F) (z : Fin 2 → ℝ) (y : Fin d → ℝ) :
    dyadicCoordPairMaximal 𝒟 0 1 f (Fin.cons (z 0) (Fin.cons (z 1) y)) =
      dyadicStrongMaximal ![𝒟 0, 𝒟 1]
        (fun w : Fin 2 → ℝ ↦ f (Fin.cons (w 0) (Fin.cons (w 1) y))) z := by
  have hupd : ∀ w : Fin 2 → ℝ,
      Function.update (Function.update (Fin.cons (z 0) (Fin.cons (z 1) y)) 0 (w 0)) 1 (w 1) =
        Fin.cons (α := fun _ ↦ ℝ) (w 0) (Fin.cons (α := fun _ ↦ ℝ) (w 1) y) := by
    intro w; ext r
    refine Fin.cases ?_ (fun j ↦ ?_) r
    · simp
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp
      · rw [Function.update_of_ne (by simp [Fin.ext_iff]),
          Function.update_of_ne (by simp [Fin.ext_iff])]; rfl
  have hz : ![Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y) 0,
      Fin.cons (α := fun _ ↦ ℝ) (z 0) (Fin.cons (α := fun _ ↦ ℝ) (z 1) y) 1] = z := by
    ext a; fin_cases a <;> rfl
  simp only [dyadicCoordPairMaximal_def, hupd, hz]

end CoordBlockMaximal

/-! ### 3. Recursive Coordinate-Pair Decomposition and Pointwise Domination -/

section IteratedPairMaximal

/-- Recursive coordinate-pair dyadic maximal operator on `Fin d → ℝ`:
- `d = 0`: identity `f x`;
- `d = 1`: one-dimensional dyadic maximal operator `dyadicStrongMaximal 𝒟 f x`;
- `d + 2`: `2`-dimensional dyadic strong maximal operator in `(x 0, x 1)` applied to the
  recursive `d`-dimensional operator in `Fin.tail (Fin.tail x)`. -/
noncomputable def iteratedPairDyadicMaximal :
    ∀ {d : ℕ}, (Fin d → DyadicGrid) → ((Fin d → ℝ) → ℝ≥0∞) → (Fin d → ℝ) → ℝ≥0∞
  | 0, _, f, x => f x
  | 1, 𝒟, f, x => dyadicStrongMaximal 𝒟 f x
  | _ + 2, 𝒟, f, x =>
      dyadicStrongMaximal ![𝒟 0, 𝒟 1]
        (fun z : Fin 2 → ℝ ↦
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin _ → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y)))
            (Fin.tail (Fin.tail x)))
        ![x 0, x 1]

@[simp]
theorem iteratedPairDyadicMaximal_zero (𝒟 : Fin 0 → DyadicGrid)
    (f : (Fin 0 → ℝ) → ℝ≥0∞) (x : Fin 0 → ℝ) :
    iteratedPairDyadicMaximal 𝒟 f x = f x := by rfl

@[simp]
theorem iteratedPairDyadicMaximal_one (𝒟 : Fin 1 → DyadicGrid)
    (f : (Fin 1 → ℝ) → ℝ≥0∞) (x : Fin 1 → ℝ) :
    iteratedPairDyadicMaximal 𝒟 f x = dyadicStrongMaximal 𝒟 f x := by rfl

theorem iteratedPairDyadicMaximal_succ_succ {d : ℕ} (𝒟 : Fin (d + 2) → DyadicGrid)
    (f : (Fin (d + 2) → ℝ) → ℝ≥0∞) (x : Fin (d + 2) → ℝ) :
    iteratedPairDyadicMaximal 𝒟 f x =
      dyadicStrongMaximal ![𝒟 0, 𝒟 1]
        (fun z : Fin 2 → ℝ ↦
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y)))
            (Fin.tail (Fin.tail x)))
        ![x 0, x 1] := by rfl

/-- Identification of `iteratedPairDyadicMaximal` in dimension `d + 2` with
`dyadicCoordPairMaximal 𝒟 0 1` applied to the inner recursive operator. -/
theorem iteratedPairDyadicMaximal_succ_succ_eq_dyadicCoordPairMaximal {d : ℕ}
    (𝒟 : Fin (d + 2) → DyadicGrid) (f : (Fin (d + 2) → ℝ) → ℝ≥0∞) (x : Fin (d + 2) → ℝ) :
    iteratedPairDyadicMaximal 𝒟 f x =
      dyadicCoordPairMaximal 𝒟 0 1
        (fun w : Fin (d + 2) → ℝ ↦
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ f (Fin.cons (w 0) (Fin.cons (w 1) y)))
            (Fin.tail (Fin.tail w))) x := by
  rw [iteratedPairDyadicMaximal_succ_succ, dyadicCoordPairMaximal_def]
  congr 1

/-- Pointwise monotonicity of `iteratedPairDyadicMaximal`. -/
theorem iteratedPairDyadicMaximal_mono :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {f g : (Fin d → ℝ) → ℝ≥0∞},
      (∀ y, f y ≤ g y) → ∀ x, iteratedPairDyadicMaximal 𝒟 f x ≤ iteratedPairDyadicMaximal 𝒟 g x
  | 0, _, _, _, h, x => h x
  | 1, _, _, _, h, x => dyadicStrongMaximal_mono_ae (.of_forall fun y ↦ h y) x
  | _ + 2, 𝒟, _, _, h, x =>
      dyadicStrongMaximal_mono_ae
        (.of_forall fun _ ↦ iteratedPairDyadicMaximal_mono (Fin.tail (Fin.tail 𝒟))
          (fun _ ↦ h _) (Fin.tail (Fin.tail x)))
        ![x 0, x 1]

private theorem measurable_iteratedPairDyadicMaximal_param {α : Type*} [MeasurableSpace α] :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {g : α × (Fin d → ℝ) → ℝ≥0∞},
      Measurable g → Measurable fun p : α × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal 𝒟 (fun y ↦ g (p.1, y)) p.2
  | 0, _, _, hg => hg
  | 1, 𝒟, g, hg => by
    simp only [iteratedPairDyadicMaximal_one, dyadicStrongMaximal_def]
    refine Measurable.iSup (ι := Fin 1 → ℤ) fun k ↦ ?_
    have hm : Measurable fun p : α × (Fin 1 → ℝ) ↦
        fun i : Fin 1 ↦ (𝒟 i).index (k i) (p.2 i) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      refine (measurable_to_countable' fun m ↦ ?_).comp
        ((measurable_pi_apply i).comp measurable_snd)
      rw [show (𝒟 i).index (k i) ⁻¹' {m} = (𝒟 i).interval (k i) m from
        Set.ext fun _ ↦ (𝒟 i).mem_interval_iff.symm]
      exact (𝒟 i).measurableSet_interval (k i) m
    refine measurable_comp_countable_idx
      (ψ := fun m (p : α × (Fin 1 → ℝ)) ↦ ⨍⁻ y in dyadicRect 𝒟 k m, ‖g (p.1, y)‖ₑ ∂volume)
      hm fun m ↦ ?_
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    refine Measurable.const_mul ?_ _
    exact Measurable.lintegral_prod_right'
      (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  | d + 2, 𝒟, g, hg => by
    simp only [iteratedPairDyadicMaximal_succ_succ]
    have hcomp : Measurable fun r : (α × (Fin 2 → ℝ)) × (Fin d → ℝ) ↦
        g (r.1.1, Fin.cons (r.1.2 0) (Fin.cons (r.1.2 1) r.2)) :=
      hg.comp ((measurable_fst.comp measurable_fst).prodMk
        ((piFinTwoProdEquiv d).symm.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hinner : Measurable fun q : α × (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1, Fin.cons (q.2.1 0) (Fin.cons (q.2.1 1) y))) q.2.2 :=
      (measurable_iteratedPairDyadicMaximal_param (Fin.tail (Fin.tail 𝒟)) hcomp).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    simp only [dyadicStrongMaximal_def]
    refine Measurable.iSup (ι := Fin 2 → ℤ) fun k ↦ ?_
    have hm : Measurable fun p : α × (Fin (d + 2) → ℝ) ↦
        fun a : Fin 2 ↦ (![𝒟 0, 𝒟 1] a).index (k a) (![p.2 0, p.2 1] a) := by
      refine measurable_pi_iff.mpr fun a ↦ ?_
      fin_cases a
      · simp only [Matrix.cons_val_zero, Fin.zero_eta]
        refine (measurable_to_countable' fun m ↦ ?_).comp
          ((measurable_pi_apply (0 : Fin (d + 2))).comp measurable_snd)
        rw [show (𝒟 0).index (k 0) ⁻¹' {m} = (𝒟 0).interval (k 0) m from
          Set.ext fun _ ↦ (𝒟 0).mem_interval_iff.symm]
        exact (𝒟 0).measurableSet_interval (k 0) m
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
        refine (measurable_to_countable' fun m ↦ ?_).comp
          ((measurable_pi_apply (1 : Fin (d + 2))).comp measurable_snd)
        rw [show (𝒟 1).index (k 1) ⁻¹' {m} = (𝒟 1).interval (k 1) m from
          Set.ext fun _ ↦ (𝒟 1).mem_interval_iff.symm]
        exact (𝒟 1).measurableSet_interval (k 1) m
    refine measurable_comp_countable_idx
      (ψ := fun m (p : α × (Fin (d + 2) → ℝ)) ↦
        ⨍⁻ z in dyadicRect ![𝒟 0, 𝒟 1] k m,
          ‖iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ g (p.1, Fin.cons (z 0) (Fin.cons (z 1) y)))
            (Fin.tail (Fin.tail p.2))‖ₑ ∂volume) hm fun m ↦ ?_
    simp only [setLAverage_eq, ENNReal.div_eq_inv_mul]
    refine Measurable.const_mul ?_ _
    have hjoint : Measurable fun q : (α × (Fin (d + 2) → ℝ)) × (Fin 2 → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ g (q.1.1, Fin.cons (q.2 0) (Fin.cons (q.2 1) y)))
          (Fin.tail (Fin.tail q.1.2)) :=
      hinner.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk
          ((measurable_snd.comp (piFinTwoProdEquiv d).measurable).comp
            (measurable_snd.comp measurable_fst))))
    exact Measurable.lintegral_prod_right' hjoint

/-- Borel measurability of `iteratedPairDyadicMaximal 𝒟 f` whenever `f` is Borel measurable. -/
theorem measurable_iteratedPairDyadicMaximal :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {f : (Fin d → ℝ) → ℝ≥0∞},
      Measurable f → Measurable (iteratedPairDyadicMaximal 𝒟 f)
  | 0, _, _, hf => hf
  | 1, 𝒟, f, _ => measurable_dyadicStrongMaximal 𝒟 f
  | d + 2, 𝒟, f, hf => by
    rw [show iteratedPairDyadicMaximal 𝒟 f =
      dyadicCoordPairMaximal 𝒟 0 1
        (fun w : Fin (d + 2) → ℝ ↦
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ f (Fin.cons (w 0) (Fin.cons (w 1) y)))
            (Fin.tail (Fin.tail w))) from
      funext (iteratedPairDyadicMaximal_succ_succ_eq_dyadicCoordPairMaximal 𝒟 f)]
    refine measurable_dyadicCoordPairMaximal 𝒟 0 1 ?_
    simp only [eNorm_eq_self]
    have hinner_meas : Measurable fun p : (Fin 2 → ℝ) × (Fin d → ℝ) ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ f (Fin.cons (p.1 0) (Fin.cons (p.1 1) y))) p.2 :=
      measurable_iteratedPairDyadicMaximal_param (Fin.tail (Fin.tail 𝒟))
        (hf.comp (piFinTwoProdEquiv d).symm.measurable)
    have hsplit : (fun w : Fin (d + 2) → ℝ ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ f (Fin.cons (w 0) (Fin.cons (w 1) y)))
          (Fin.tail (Fin.tail w))) =
        (fun p : (Fin 2 → ℝ) × (Fin d → ℝ) ↦
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ f (Fin.cons (p.1 0) (Fin.cons (p.1 1) y))) p.2) ∘
          piFinTwoProdEquiv d := by
      ext w; rfl
    rw [hsplit]
    exact hinner_meas.comp (piFinTwoProdEquiv d).measurable

private theorem iteratedPairDyadicMaximal_congr_ae_of_measurable :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {f g : (Fin d → ℝ) → ℝ≥0∞},
      Measurable f → Measurable g → f =ᵐ[volume] g →
        iteratedPairDyadicMaximal 𝒟 f =ᵐ[volume] iteratedPairDyadicMaximal 𝒟 g
  | 0, _, _, _, _, _, h => h
  | 1, 𝒟, _, _, _, _, h =>
      Eventually.of_forall fun x ↦ congrFun (dyadicStrongMaximal_congr_ae h) x
  | d + 2, 𝒟, f, g, hf, hg, h => by
    let e2 := (piFinTwoProdEquiv d).symm
    have he2 : MeasurePreserving e2 (volume.prod volume) volume :=
      (volume_preserving_piFinTwoProdEquiv d).symm
    let B : Set ((Fin 2 → ℝ) × (Fin d → ℝ)) := {p | f (e2 p) ≠ g (e2 p)}
    have hBm : MeasurableSet B :=
      (measurableSet_eq_fun (hf.comp e2.measurable) (hg.comp e2.measurable)).compl
    have hB0 : (volume.prod volume) B = 0 := by
      have h' : ∀ᵐ x ∂volume, f x = g x := h
      rw [ae_iff] at h'
      calc (volume.prod volume) B
          = (volume.prod volume) (e2 ⁻¹' {x | f x ≠ g x}) := rfl
        _ = Measure.map e2 (volume.prod volume) {x | f x ≠ g x} :=
            (Measure.map_apply e2.measurable (measurableSet_eq_fun hf hg).compl).symm
        _ = volume {x | f x ≠ g x} := by rw [he2.map_eq]
        _ = 0 := h'
    have hae_z_B : ∀ᵐ z : Fin 2 → ℝ ∂volume, volume (Prod.mk z ⁻¹' B) = 0 := by
      rwa [Measure.prod_apply hBm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hBm)]
        at hB0
    let S : Set ((Fin 2 → ℝ) × (Fin d → ℝ)) :=
      {p | iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟)) (fun y ↦ f (e2 (p.1, y))) p.2 ≠
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟)) (fun y ↦ g (e2 (p.1, y))) p.2}
    have hSm : MeasurableSet S :=
      (measurableSet_eq_fun
        (measurable_iteratedPairDyadicMaximal_param (Fin.tail (Fin.tail 𝒟))
          (hf.comp e2.measurable))
        (measurable_iteratedPairDyadicMaximal_param (Fin.tail (Fin.tail 𝒟))
          (hg.comp e2.measurable))).compl
    have hS0 : (volume.prod volume) S = 0 := by
      rw [Measure.prod_apply hSm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hSm)]
      filter_upwards [hae_z_B] with z hz
      exact ae_iff.mp <| iteratedPairDyadicMaximal_congr_ae_of_measurable (Fin.tail (Fin.tail 𝒟))
        (hf.comp (e2.measurable.comp (measurable_const.prodMk measurable_id)))
        (hg.comp (e2.measurable.comp (measurable_const.prodMk measurable_id))) (ae_iff.mpr hz)
    have hae_x' : ∀ᵐ x' : Fin d → ℝ ∂volume,
        ∀ᵐ z : Fin 2 → ℝ ∂volume,
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟)) (fun y ↦ f (e2 (z, y))) x' =
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟)) (fun y ↦ g (e2 (z, y))) x' := by
      rw [Measure.prod_apply_symm hSm,
        lintegral_eq_zero_iff (measurable_measure_prodMk_right hSm)] at hS0
      filter_upwards [hS0] with x' hx'
      rw [ae_iff]; exact hx'
    refine ae_eq_of_mp_comp (piFinTwoProdEquiv d) (volume_preserving_piFinTwoProdEquiv d) ?_
    filter_upwards [ae_prod_of_ae_snd hae_x'] with p hp
    simp only [piFinTwoProdEquiv_symm_apply, iteratedPairDyadicMaximal_succ_succ,
      Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
    have hp' : (fun z : Fin 2 → ℝ ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y))) p.2) =ᵐ[volume]
        (fun z : Fin 2 → ℝ ↦
        iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y ↦ g (Fin.cons (z 0) (Fin.cons (z 1) y))) p.2) :=
      hp.mono fun z hz ↦ by
        simpa only [e2, piFinTwoProdEquiv_symm_apply, Fin.cons_zero, Fin.cons_one] using hz
    exact congrFun (dyadicStrongMaximal_congr_ae hp') ![p.1 0, p.1 1]

/-- Almost-everywhere measurability of `iteratedPairDyadicMaximal 𝒟 f` whenever `f` is almost
everywhere measurable with respect to `volume`. -/
theorem aemeasurable_iteratedPairDyadicMaximal {d : ℕ} (𝒟 : Fin d → DyadicGrid)
    {f : (Fin d → ℝ) → ℝ≥0∞} (hf : AEMeasurable f volume) :
    AEMeasurable (iteratedPairDyadicMaximal 𝒟 f) volume := by
  classical
  set g := hf.mk f
  set N := toMeasurable volume {x | f x ≠ g x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hf.ae_eq_mk
  let g_lo : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ if x ∈ N then 0 else g x
  let g_hi : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ if x ∈ N then ∞ else g x
  have h_eq_outside : ∀ {x}, x ∉ N → f x = g x := fun hx ↦ by
    by_contra hne; exact hx (subset_toMeasurable _ _ hne)
  have hlo_hi_ae : g_lo =ᵐ[volume] g_hi := by
    change ∀ᵐ x ∂volume, g_lo x = g_hi x
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hN0
    by_contra hxN; simp [g_lo, g_hi, hxN] at hx
  have hsand : iteratedPairDyadicMaximal 𝒟 f =ᵐ[volume] iteratedPairDyadicMaximal 𝒟 g_lo := by
    filter_upwards [iteratedPairDyadicMaximal_congr_ae_of_measurable 𝒟
      (Measurable.ite hNm measurable_const hf.measurable_mk)
      (Measurable.ite hNm measurable_const hf.measurable_mk) hlo_hi_ae] with x hx
    refine le_antisymm ((iteratedPairDyadicMaximal_mono 𝒟 (fun y ↦ ?_) x).trans_eq hx.symm)
      (iteratedPairDyadicMaximal_mono 𝒟 (fun y ↦ ?_) x)
    · dsimp [g_hi]; split_ifs with hy
      · exact le_top
      · rw [h_eq_outside hy]
    · dsimp [g_lo]; split_ifs with hy
      · simp
      · rw [h_eq_outside hy]
  exact (measurable_iteratedPairDyadicMaximal 𝒟
    (Measurable.ite hNm measurable_const hf.measurable_mk)).aemeasurable.congr hsand.symm

/-- **Pointwise recursive coordinate-pair domination.** For every dimension `d : ℕ`, every product
dyadic grid `𝒟 : Fin d → DyadicGrid`, every `f : (Fin d → ℝ) → F` (`[ENorm F]`), and every
`x : Fin d → ℝ`, `dyadicStrongMaximal 𝒟 f x ≤ iteratedPairDyadicMaximal 𝒟 (fun y ↦ ‖f y‖ₑ) x`. -/
theorem dyadicStrongMaximal_le_iteratedPairDyadicMaximal :
    ∀ {d : ℕ} (𝒟 : Fin d → DyadicGrid) {F : Type*} [ENorm F] (f : (Fin d → ℝ) → F)
      (x : Fin d → ℝ),
      dyadicStrongMaximal 𝒟 f x ≤ iteratedPairDyadicMaximal 𝒟 (fun y ↦ ‖f y‖ₑ) x
  | 0, 𝒟, F, _, f, x => by
    rw [iteratedPairDyadicMaximal_zero, dyadicStrongMaximal_def]
    refine iSup_le fun k ↦ ?_
    set m := fun i : Fin 0 ↦ (𝒟 i).index (k i) (x i)
    have huniv : dyadicRect 𝒟 k m = Set.univ := by ext y; simp [dyadicRect_def]
    have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    have hsub : ∀ y : Fin 0 → ℝ, y = x := fun y ↦ Subsingleton.elim y x
    rw [huniv, setLAverage_eq, hvol, div_one]
    simp_rw [hsub]
    rw [lintegral_const, Measure.restrict_univ, hvol, mul_one]
  | 1, 𝒟, F, _, f, x => by
    rw [iteratedPairDyadicMaximal_one, dyadicStrongMaximal_enorm]
  | d + 2, 𝒟, F, _, f, x => by
    rw [iteratedPairDyadicMaximal_succ_succ, dyadicStrongMaximal_def]
    refine iSup_le fun k ↦ ?_
    set m := fun i : Fin (d + 2) ↦ (𝒟 i).index (k i) (x i)
    have hxR : x ∈ dyadicRect 𝒟 k m := mem_dyadicRect_iff.mpr fun _ ↦ rfl
    have hsplit := setLAverage_dyadicRect_split_two 𝒟 k m (fun w ↦ ‖f w‖ₑ)
    have hinner : ∀ z : Fin 2 → ℝ,
        ⨍⁻ y in dyadicRect (Fin.tail (Fin.tail 𝒟)) (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail m)),
          ‖f (Fin.cons (z 0) (Fin.cons (z 1) y))‖ₑ ∂volume ≤
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ ‖f (Fin.cons (z 0) (Fin.cons (z 1) y))‖ₑ)
            (Fin.tail (Fin.tail x)) := by
      intro z
      have hx' : Fin.tail (Fin.tail x) ∈
          dyadicRect (Fin.tail (Fin.tail 𝒟)) (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail m)) :=
        mem_dyadicRect_iff.mpr fun j ↦ (mem_dyadicRect_iff.mp hxR) j.succ.succ
      exact (setLAverage_dyadicRect_le_dyadicStrongMaximal
        (fun y : Fin d → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y))) hx').trans
        (dyadicStrongMaximal_le_iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
          (fun y : Fin d → ℝ ↦ f (Fin.cons (z 0) (Fin.cons (z 1) y))) (Fin.tail (Fin.tail x)))
    have hx₀ : ![x 0, x 1] ∈ dyadicRect ![𝒟 0, 𝒟 1] ![k 0, k 1] ![m 0, m 1] := by
      refine mem_dyadicRect_iff.mpr fun a ↦ ?_
      fin_cases a
      · exact (mem_dyadicRect_iff.mp hxR) 0
      · exact (mem_dyadicRect_iff.mp hxR) 1
    exact hsplit.trans ((setLAverage_mono_ae _ (.of_forall hinner)).trans
      (setLAverage_dyadicRect_le_dyadicStrongMaximal
        (fun z : Fin 2 → ℝ ↦
          iteratedPairDyadicMaximal (Fin.tail (Fin.tail 𝒟))
            (fun y : Fin d → ℝ ↦ ‖f (Fin.cons (z 0) (Fin.cons (z 1) y))‖ₑ)
            (Fin.tail (Fin.tail x))) hx₀))

end IteratedPairMaximal

end MeasureTheory
