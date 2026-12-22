module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebCoding
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Symmetric Loeb Hypergraph Factor Representation

This module constructs the symmetric Aldous–Hoover / Austin–Tao factor representation of a
permutation-invariant Loeb-measurable `r`-uniform hypergraph set `H_set ⊆ UltraTuple N U r`
(`r ≥ 2`) on the ultraproduct Loeb space `(UltraTuple N U m, loebMeasure hN hU m)`.

## Main Results

* `LowerFaces`, `coordMap`, `reindexLower`, `restrictLower`, `lowerMeasure`: the lower-face
  coordinate space, symmetry action, restriction along `orderEmbOfFin`, and i.i.d. uniform product
  measure on `[0, 1]^{LowerFaces m r}`.
* `map_loebMeasure_coordMap`: if each `ξ j` (`1 ≤ j < r`) is `[0, 1]`-valued, Loeb-measurable,
  and uniform independent of `lowerSigma hN U j`, then `coordMap ξ m` pushes `loebMeasure hN hU m`
  forward to `lowerMeasure m r` for every `m : ℕ`.
* `exists_hypergraph_factor`: for fast-growing `N` (`∀ n, 8 ^ n ≤ N n`) and any symmetric
  Loeb-measurable `H_set ⊆ UltraTuple N U r` (`2 ≤ r`), there exist symmetric uniform
  lower-arity coordinates `ξ j` (`1 ≤ j < r`) and a symmetric Borel kernel
  `W : (LowerFaces r r → ℝ) → ℝ` (`0 ≤ W ≤ 1`) such that
  `W ∘ coordMap ξ r =ᵐ (loebMeasure hN hU r)[H_set.indicator 1 | lowerSigma hN U r]` and
  `Measure.map (coordMap ξ m) (loebMeasure hN hU m) = lowerMeasure m r` for every `m : ℕ`.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section LoebFactor

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

/-! ### Lower-face coordinate space and product measure -/

/-- The nonempty proper subsets of `Fin m` of cardinality `< r`. -/
abbrev LowerFaces (m r : ℕ) : Type := {S : Finset (Fin m) // 1 ≤ #S ∧ #S < r}

/-- Joint coordinate map `UltraTuple N U m → (LowerFaces m r → ℝ)` evaluating `ξ #S` on every
lower-arity face `S ∈ LowerFaces m r`. -/
def coordMap {r : ℕ}
    (ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ) (m : ℕ) :
    UltraTuple N U m → (LowerFaces m r → ℝ) :=
  fun x S ↦ ξ #S.val S.property.1 S.property.2 (x.reindex (S.val.orderEmbOfFin rfl))

@[simp] lemma coordMap_apply {r : ℕ}
    (ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ)
    (m : ℕ) (x : UltraTuple N U m) (S : LowerFaces m r) :
    coordMap ξ m x S =
        ξ #S.val S.property.1 S.property.2 (x.reindex (S.val.orderEmbOfFin rfl)) := by rfl

/-- Coordinate action of a permutation `π : Equiv.Perm (Fin r)` on `LowerFaces r r → α`. -/
def reindexLower {α : Type*} {r : ℕ} (π : Equiv.Perm (Fin r)) (u : LowerFaces r r → α) :
    LowerFaces r r → α :=
  fun S ↦ u ⟨S.val.image π, by rw [Finset.card_image_of_injective _ π.injective]; exact S.property⟩

@[simp] lemma reindexLower_apply {α : Type*} {r : ℕ} (π : Equiv.Perm (Fin r))
    (u : LowerFaces r r → α) (S : LowerFaces r r) :
    reindexLower π u S =
      u ⟨S.val.image π, by rw [Finset.card_image_of_injective _ π.injective]; exact S.property⟩ :=
          by
  rfl

/-- Restrict a lower-face assignment `z : LowerFaces m r → α` to an `r`-element subset
`e ⊆ Fin m` along `e.orderEmbOfFin he`. -/
def restrictLower {α : Type*} {m r : ℕ} (e : Finset (Fin m)) (he : #e = r)
    (z : LowerFaces m r → α) : LowerFaces r r → α :=
  fun S ↦ z ⟨S.val.map (e.orderEmbOfFin he).toEmbedding, by rw [Finset.card_map]; exact S.property⟩

@[simp] lemma restrictLower_apply {α : Type*} {m r : ℕ} (e : Finset (Fin m)) (he : #e = r)
    (z : LowerFaces m r → α) (S : LowerFaces r r) :
    restrictLower e he z S =
      z ⟨S.val.map (e.orderEmbOfFin he).toEmbedding, by rw [Finset.card_map]; exact S.property⟩ :=
          by rfl

/-- The i.i.d. uniform product measure on `LowerFaces m r → ℝ` supported on `[0, 1]`. -/
noncomputable def lowerMeasure (m r : ℕ) : Measure (LowerFaces m r → ℝ) :=
  Measure.pi fun _ : LowerFaces m r ↦ volume.restrict (Set.Icc (0 : ℝ) 1)

@[simp] lemma lowerMeasure_pi (m r : ℕ) (s : LowerFaces m r → Set ℝ) :
    lowerMeasure m r (Set.univ.pi s) =
      ∏ S : LowerFaces m r, volume.restrict (Set.Icc (0 : ℝ) 1) (s S) :=
  Measure.pi_pi _ _

lemma measurable_coordMap_loeb (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {r : ℕ}
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξ : ∀ j (h1 : 1 ≤ j) (h2 : j < r), Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2))
    (m : ℕ) :
    @Measurable (UltraTuple N U m) (LowerFaces m r → ℝ)
      (loebMeasurableSpace hN U m) inferInstance (coordMap ξ m) := by
  let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
  refine measurable_pi_iff.mpr fun S ↦ ?_
  let _ : MeasurableSpace (UltraTuple N U #S.val) := loebMeasurableSpace hN U #S.val
  exact (hξ #S.val S.property.1 S.property.2).comp
    (measurePreserving_reindex hN hU (S.val.orderEmbOfFin rfl).injective).measurable

lemma measurable_coordMap_lowerSigma (hN : ∀ n, 0 < N n) {r : ℕ}
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξ : ∀ j (h1 : 1 ≤ j) (h2 : j < r), Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2)) :
    @Measurable (UltraTuple N U r) (LowerFaces r r → ℝ)
      (lowerSigma hN U r) inferInstance (coordMap ξ r) := by
  let _ : MeasurableSpace (UltraTuple N U r) := lowerSigma hN U r
  refine measurable_pi_iff.mpr fun S ↦ ?_
  let _ : MeasurableSpace (UltraTuple N U #S.val) := loebMeasurableSpace hN U #S.val
  have hre : @Measurable (UltraTuple N U r) (UltraTuple N U #S.val)
      (lowerSigma hN U r) (loebMeasurableSpace hN U #S.val)
      (UltraTuple.reindex (S.val.orderEmbOfFin rfl)) :=
    measurable_iff_comap_le.mpr (faceSigma_le_lowerSigma hN S.property.2)
  exact (hξ #S.val S.property.1 S.property.2).comp hre

private lemma ξ_reindex_eq_of_image_eq {r j k m : ℕ} (hjk : j = k) (h1 : 1 ≤ j) (h2 : j < r)
    {ξ : ∀ i : ℕ, 1 ≤ i → i < r → UltraTuple N U i → ℝ}
    (hξ_sym : ∀ i (hi1 : 1 ≤ i) (hi2 : i < r) (σ : Equiv.Perm (Fin i)) x,
      ξ i hi1 hi2 (x.reindex σ) = ξ i hi1 hi2 x)
    (φ : Fin j → Fin m) (ψ : Fin k → Fin m)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (himg : Finset.univ.image φ = Finset.univ.image ψ) (x : UltraTuple N U m) :
    ξ j h1 h2 (x.reindex φ) = ξ k (hjk ▸ h1) (hjk ▸ h2) (x.reindex ψ) := by
  subst hjk
  have hex : ∀ a : Fin j, ∃ b : Fin j, ψ b = φ a := fun a ↦ by
    have hmem : φ a ∈ Finset.univ.image ψ := by
      rw [← himg]; exact Finset.mem_image_of_mem φ (Finset.mem_univ a)
    rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun a₁ a₂ h ↦
    hφ (by rw [← hf a₁, ← hf a₂, h])
  let σ : Equiv.Perm (Fin j) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hcomp : x.reindex φ = (x.reindex ψ).reindex σ := by
    ext a
    simp only [UltraTuple.reindex_coords, σ, Equiv.ofBijective_apply, hf]
  rw [hcomp, hξ_sym j h1 h2 σ]

lemma coordMap_reindex_perm {r : ℕ}
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξ_sym : ∀ j (h1 : 1 ≤ j) (h2 : j < r) (σ : Equiv.Perm (Fin j)) x,
      ξ j h1 h2 (x.reindex σ) = ξ j h1 h2 x)
    (π : Equiv.Perm (Fin r)) (x : UltraTuple N U r) :
    coordMap ξ r (x.reindex π) = reindexLower π (coordMap ξ r x) := by
  funext S
  simp only [coordMap_apply, reindexLower_apply]
  have hcard : #S.val = #(S.val.image π) := (Finset.card_image_of_injective _ π.injective).symm
  have hre : (x.reindex π).reindex (S.val.orderEmbOfFin rfl) =
      x.reindex (π ∘ S.val.orderEmbOfFin rfl) := by ext a; rfl
  rw [hre]
  refine ξ_reindex_eq_of_image_eq hcard S.property.1 S.property.2 hξ_sym
    (π ∘ S.val.orderEmbOfFin rfl) ((S.val.image π).orderEmbOfFin rfl)
    (π.injective.comp (S.val.orderEmbOfFin rfl).injective)
    ((S.val.image π).orderEmbOfFin rfl).injective ?_ x
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    have hv : π (S.val.orderEmbOfFin rfl a) ∈ S.val.image π :=
      Finset.mem_image_of_mem π (S.val.orderEmbOfFin_mem rfl a)
    have hrange := Finset.range_orderEmbOfFin (S.val.image π) rfl
    have hmem : π (S.val.orderEmbOfFin rfl a) ∈ Set.range ((S.val.image π).orderEmbOfFin rfl) := by
      rw [hrange]; exact hv
    exact hmem
  · rintro ⟨b, rfl⟩
    have hv : (S.val.image π).orderEmbOfFin rfl b ∈ S.val.image π :=
      (S.val.image π).orderEmbOfFin_mem rfl b
    rcases Finset.mem_image.mp hv with ⟨w, hw, hwv⟩
    have hmem : w ∈ Set.range (S.val.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin S.val rfl]; exact hw
    rcases hmem with ⟨a, rfl⟩
    exact ⟨a, hwv⟩

lemma coordMap_reindex_orderEmb {m r : ℕ}
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξ_sym : ∀ j (h1 : 1 ≤ j) (h2 : j < r) (σ : Equiv.Perm (Fin j)) x,
      ξ j h1 h2 (x.reindex σ) = ξ j h1 h2 x)
    (e : Finset (Fin m)) (he : #e = r) (x : UltraTuple N U m) :
    coordMap ξ r (x.reindex (e.orderEmbOfFin he)) = restrictLower e he (coordMap ξ m x) := by
  funext S
  simp only [coordMap_apply, restrictLower_apply]
  have hcard : #S.val = #(S.val.map (e.orderEmbOfFin he).toEmbedding) := (Finset.card_map _).symm
  have hre : (x.reindex (e.orderEmbOfFin he)).reindex (S.val.orderEmbOfFin rfl) =
      x.reindex (e.orderEmbOfFin he ∘ S.val.orderEmbOfFin rfl) := by ext a; rfl
  rw [hre]
  refine ξ_reindex_eq_of_image_eq hcard S.property.1 S.property.2 hξ_sym
    (e.orderEmbOfFin he ∘ S.val.orderEmbOfFin rfl)
    ((S.val.map (e.orderEmbOfFin he).toEmbedding).orderEmbOfFin rfl)
    ((e.orderEmbOfFin he).injective.comp (S.val.orderEmbOfFin rfl).injective)
    ((S.val.map (e.orderEmbOfFin he).toEmbedding).orderEmbOfFin rfl).injective ?_ x
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    have hv : e.orderEmbOfFin he (S.val.orderEmbOfFin rfl a) ∈
        S.val.map (e.orderEmbOfFin he).toEmbedding :=
      Finset.mem_map_of_mem _ (S.val.orderEmbOfFin_mem rfl a)
    have hmem : e.orderEmbOfFin he (S.val.orderEmbOfFin rfl a) ∈
        Set.range ((S.val.map (e.orderEmbOfFin he).toEmbedding).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hv
    exact hmem
  · rintro ⟨b, rfl⟩
    have hv : (S.val.map (e.orderEmbOfFin he).toEmbedding).orderEmbOfFin rfl b ∈
        S.val.map (e.orderEmbOfFin he).toEmbedding :=
      (S.val.map (e.orderEmbOfFin he).toEmbedding).orderEmbOfFin_mem rfl b
    rcases Finset.mem_map.mp hv with ⟨w, hw, hwv⟩
    have hmem : w ∈ Set.range (S.val.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hw
    rcases hmem with ⟨a, rfl⟩
    exact ⟨a, hwv⟩

/-! ### Pushforward distribution of `coordMap` -/

private lemma measure_inter_borel_of_indep_uniform (hN : ∀ n, 0 < N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} {ξ : UltraTuple N U j → ℝ}
    (hξ_meas : Measurable[loebMeasurableSpace hN U j] ξ)
    (hξ_bounds : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    (hξ_indep : ∀ B, MeasurableSet[lowerSigma hN U j] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      loebMeasure hN hU j (B ∩ {x | ξ x ≤ u}) = ENNReal.ofReal u * loebMeasure hN hU j B)
    {B : Set (UltraTuple N U j)} (hB : MeasurableSet[lowerSigma hN U j] B)
    {A : Set ℝ} (hA : MeasurableSet A) :
    loebMeasure hN hU j (B ∩ ξ ⁻¹' A) =
      volume.restrict (Set.Icc (0 : ℝ) 1) A * loebMeasure hN hU j B := by
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let μ := loebMeasure hN hU j
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  let ν₁ : Measure ℝ := Measure.map ξ (μ.restrict B)
  let ν₂ : Measure ℝ := (μ B) • volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hξ_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_lt_top μ B
  have heq : ν₁ = ν₂ := by
    refine Measure.ext_of_Iic ν₁ ν₂ fun a ↦ ?_
    have hL : ν₁ (Set.Iic a) = μ (B ∩ {x | ξ x ≤ a}) := by
      rw [Measure.map_apply hξ_meas measurableSet_Iic,
        Measure.restrict_apply (hξ_meas measurableSet_Iic), Set.inter_comm]
      rfl
    have hR : ν₂ (Set.Iic a) = μ B * volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iic a) := rfl
    rw [hL, hR, mul_comm]
    by_cases ha0 : a < 0
    · have hempty : B ∩ {x | ξ x ≤ a} = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]
        intro _; exact ha0.trans_le (hξ_bounds x).1
      have hIempty : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hta ht0; linarith
      rw [hempty, measure_empty, Measure.restrict_apply measurableSet_Iic, hIempty, measure_empty,
        zero_mul]
    · push Not at ha0
      by_cases ha1 : 1 ≤ a
      · have hfull : B ∩ {x | ξ x ≤ a} = B :=
          Set.inter_eq_left.mpr fun x _ ↦ (hξ_bounds x).2.trans ha1
        have hIfull : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
          Set.inter_eq_right.mpr fun t ht ↦ ht.2.trans ha1
        rw [hfull, Measure.restrict_apply measurableSet_Iic, hIfull, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one, one_mul]
      · push Not at ha1
        have hIeq : Set.Iic a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) a := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · rintro ⟨hta, ht0, _⟩; exact ⟨ht0, hta⟩
          · rintro ⟨ht0, hta⟩; exact ⟨hta, ht0, hta.trans ha1.le⟩
        rw [Measure.restrict_apply measurableSet_Iic, hIeq, Real.volume_Icc, sub_zero]
        exact hξ_indep B hB a ha0 ha1.le
  have hval := congrArg (fun ν : Measure ℝ ↦ ν A) heq
  dsimp only [ν₁, ν₂] at hval
  rw [Measure.map_apply hξ_meas hA, Measure.restrict_apply (hξ_meas hA), Set.inter_comm] at hval
  simpa [smul_apply, smul_eq_mul, mul_comm] using hval

private lemma condExp_indicator_preimage_eq_const (hN : ∀ n, 0 < N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} {ξ : UltraTuple N U j → ℝ}
    (hξ_meas : Measurable[loebMeasurableSpace hN U j] ξ)
    (hξ_bounds : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1)
    (hξ_indep : ∀ B, MeasurableSet[lowerSigma hN U j] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      loebMeasure hN hU j (B ∩ {x | ξ x ≤ u}) = ENNReal.ofReal u * loebMeasure hN hU j B)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
    (fun _ : UltraTuple N U j ↦ (volume.restrict (Set.Icc (0 : ℝ) 1) A).toReal)
      =ᵐ[loebMeasure hN hU j]
      (loebMeasure hN hU j)[(ξ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) | lowerSigma hN U j] := by
  let m : MeasurableSpace (UltraTuple N U j) := lowerSigma hN U j
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  let μ := loebMeasure hN hU j
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  have hm : m ≤ loebMeasurableSpace hN U j := lowerSigma_le_loeb hN hU j
  have hind_meas : Measurable ((ξ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hξ_meas hA)
  have hind_int : Integrable ((ξ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) μ :=
    Integrable.of_bound hind_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ξ ⁻¹' A
      · rw [Set.indicator_of_mem hx]; norm_num
      · rw [Set.indicator_of_notMem hx]; norm_num)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hind_int
    (fun B _ _ ↦ (integrable_const _).integrableOn) ?_
    (@stronglyMeasurable_const _ _ m _ _).aestronglyMeasurable
  intro B hB _
  rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm,
    setIntegral_indicator (hξ_meas hA), setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    measure_inter_borel_of_indep_uniform hN hU hξ_meas hξ_bounds hξ_indep hB hA,
    ENNReal.toReal_mul]

/-- If each `ξ j` (`1 ≤ j < r`) is `[0, 1]`-valued, Loeb-measurable, and uniform independent of
`lowerSigma hN U j`, then `coordMap ξ m` pushes `loebMeasure hN hU m` forward to
`lowerMeasure m r` for every `m : ℕ`. -/
theorem map_loebMeasure_coordMap (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) {r : ℕ}
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξ_meas : ∀ j (h1 : 1 ≤ j) (h2 : j < r),
      Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2))
    (hξ_bounds : ∀ j (h1 : 1 ≤ j) (h2 : j < r) x, 0 ≤ ξ j h1 h2 x ∧ ξ j h1 h2 x ≤ 1)
    (hξ_indep : ∀ j (h1 : 1 ≤ j) (h2 : j < r) B, MeasurableSet[lowerSigma hN U j] B →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        loebMeasure hN hU j (B ∩ {x | ξ j h1 h2 x ≤ u}) =
          ENNReal.ofReal u * loebMeasure hN hU j B)
    (m : ℕ) :
    let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
    Measure.map (coordMap ξ m) (loebMeasure hN hU m) = lowerMeasure m r := by
  classical
  let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
  let μ := loebMeasure hN hU m
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  have hcm : Measurable (coordMap ξ m) := measurable_coordMap_loeb hN hU hξ_meas m
  have hν_fin : ∀ _ : LowerFaces m r,
      IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun _ ↦
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]; exact ENNReal.one_lt_top⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hprod_int : ∀ F : Finset (LowerFaces m r),
      ∫ x, (∏ S ∈ F, (s S).indicator (fun _ ↦ (1 : ℝ)) (coordMap ξ m x S)) ∂μ =
        ∏ S ∈ F, (volume.restrict (Set.Icc (0 : ℝ) 1) (s S)).toReal := by
    intro F
    induction hn : #F using Nat.strong_induction_on generalizing F with
    | ind n ih =>
      by_cases hF : F.Nonempty
      · obtain ⟨S₀, hS₀F, hS₀max⟩ := Finset.exists_max_image F (fun S ↦ #S.val) hF
        let F' := F.erase S₀
        have hcardF' : #F' < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hS₀F
        have hsplit : (fun x : UltraTuple N U m ↦
            ∏ S ∈ F, (s S).indicator (fun _ ↦ (1 : ℝ)) (coordMap ξ m x S)) =
            fun x ↦ (ξ #S₀.val S₀.property.1 S₀.property.2 ⁻¹' s S₀).indicator (fun _ ↦ (1 : ℝ))
              (x.reindex (S₀.val.orderEmbOfFin rfl)) *
              (∏ S : {S // S ∈ F'},
                  (ξ #S.val.val S.val.property.1 S.val.property.2 ⁻¹' s S.val).indicator
                (fun _ ↦ (1 : ℝ)) (x.reindex (S.val.val.orderEmbOfFin rfl))) := by
          funext x
          rw [← Finset.mul_prod_erase F _ hS₀F, ← Finset.prod_coe_sort F']
          rfl
        let c₀ : ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1) (s S₀)).toReal
        have hc₀_le : |c₀| ≤ 1 := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          have hle1 : volume.restrict (Set.Icc (0 : ℝ) 1) (s S₀) ≤ 1 := by
            calc volume.restrict (Set.Icc (0 : ℝ) 1) (s S₀)
                ≤ volume.restrict (Set.Icc (0 : ℝ) 1) Set.univ :=
                  measure_mono (Set.subset_univ _)
              _ = 1 := by
                rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
                  sub_zero, ENNReal.ofReal_one]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
        have hrepl := loeb_integral_replace_subset hN hU S₀.val rfl
          (f := (ξ #S₀.val S₀.property.1 S₀.property.2 ⁻¹' s S₀).indicator (fun _ ↦ (1 : ℝ)))
          (f' := fun _ ↦ c₀) (Cf := 1) (Cf' := 1)
          (measurable_const.indicator ((hξ_meas #S₀.val S₀.property.1 S₀.property.2) (hs S₀)))
          (fun y ↦ by
            by_cases hy : y ∈ ξ #S₀.val S₀.property.1 S₀.property.2 ⁻¹' s S₀
            · rw [Set.indicator_of_mem hy]; norm_num
            · rw [Set.indicator_of_notMem hy]; norm_num)
          measurable_const (fun _ ↦ hc₀_le)
          (condExp_indicator_preimage_eq_const hN hU (hξ_meas #S₀.val S₀.property.1 S₀.property.2)
            (hξ_bounds #S₀.val S₀.property.1 S₀.property.2)
                (hξ_indep #S₀.val S₀.property.1 S₀.property.2) (hs S₀))
          (ι := {S // S ∈ F'})
          (p := fun S ↦ #S.val.val)
          (φ := fun S ↦ S.val.val.orderEmbOfFin rfl)
          (fun S ↦ (S.val.val.orderEmbOfFin rfl).injective)
          (fun S ↦ by
            have hne : S.val ≠ S₀ := (Finset.mem_erase.mp S.property).1
            have hmemF : S.val ∈ F := (Finset.mem_erase.mp S.property).2
            have hcard_le : #S.val.val ≤ #S₀.val := hS₀max S.val hmemF
            have hnot_sub : ¬ S₀.val ⊆ S.val.val := fun hsub ↦
              hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard_le).symm)
            rcases Finset.not_subset.mp hnot_sub with ⟨a, haS₀, haS⟩
            exact ⟨a, haS₀, fun t ht ↦ haS (ht ▸ S.val.val.orderEmbOfFin_mem rfl t)⟩)
          (fun S ↦ (ξ #S.val.val S.val.property.1 S.val.property.2 ⁻¹' s S.val).indicator
              (fun _ ↦ (1 : ℝ)))
          (fun _ ↦ 1)
          (fun S ↦ measurable_const.indicator
              ((hξ_meas #S.val.val S.val.property.1 S.val.property.2) (hs S.val)))
          (fun S y ↦ by
            by_cases hy : y ∈ ξ #S.val.val S.val.property.1 S.val.property.2 ⁻¹' s S.val
            · rw [Set.indicator_of_mem hy]; norm_num
            · rw [Set.indicator_of_notMem hy]; norm_num)
        rw [hsplit, hrepl, integral_const_mul]
        have hback : (fun x : UltraTuple N U m ↦
            ∏ S : {S // S ∈ F'},
                (ξ #S.val.val S.val.property.1 S.val.property.2 ⁻¹' s S.val).indicator
              (fun _ ↦ (1 : ℝ)) (x.reindex (S.val.val.orderEmbOfFin rfl))) =
            fun x ↦ ∏ S ∈ F', (s S).indicator (fun _ ↦ (1 : ℝ)) (coordMap ξ m x S) := by
          funext x
          rw [← Finset.prod_coe_sort F']
          rfl
        rw [hback, ih #F' hcardF' F' rfl, ← Finset.mul_prod_erase F _ hS₀F]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
        simp [integral_const]
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hLHS_toReal : (Measure.map (coordMap ξ m) μ (Set.univ.pi s)).toReal =
      ∫ x, (∏ S : LowerFaces m r,
        (s S).indicator (fun _ ↦ (1 : ℝ)) (coordMap ξ m x S)) ∂μ := by
    rw [Measure.map_apply hcm hpi_meas]
    have hind_eq : (coordMap ξ m ⁻¹' Set.univ.pi s).indicator (fun _ ↦ (1 : ℝ)) =
        fun x ↦ ∏ S : LowerFaces m r,
          (s S).indicator (fun _ ↦ (1 : ℝ)) (coordMap ξ m x S) := by
      funext x
      by_cases hx : x ∈ coordMap ξ m ⁻¹' Set.univ.pi s
      · rw [Set.indicator_of_mem hx, Finset.prod_eq_one]
        intro S _
        exact Set.indicator_of_mem (hx S (Set.mem_univ S)) _
      · rw [Set.indicator_of_notMem hx]
        have hex : ∃ S : LowerFaces m r, coordMap ξ m x S ∉ s S := by
          by_contra hall; push Not at hall
          exact hx (fun S _ ↦ hall S)
        rcases hex with ⟨S₀, hS₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ S₀) (Set.indicator_of_notMem hS₀ _)
    rw [← hind_eq, integral_indicator_const _ (hcm hpi_meas), smul_eq_mul, mul_one, Measure.real]
  have hL_ne : Measure.map (coordMap ξ m) μ (Set.univ.pi s) ≠ ⊤ := by
    rw [Measure.map_apply hcm hpi_meas]; exact measure_ne_top μ _
  have hR_ne : (∏ S : LowerFaces m r, volume.restrict (Set.Icc (0 : ℝ) 1) (s S)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun S _ ↦ measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hL_ne, ← ENNReal.ofReal_toReal hR_ne, hLHS_toReal,
    hprod_int Finset.univ, ENNReal.toReal_prod]

/-! ### Top-down inductive construction of the symmetric factor -/

private lemma lowerSigma_one_le_bot (hN : ∀ n, 0 < N n) :
    lowerSigma hN U 1 ≤ ⊥ := by
  refine iSup₂_le fun S hS ↦ ?_
  have hS0 : #S = 0 := by omega
  intro A hA
  rcases hA with ⟨B, _, rfl⟩
  have huniq : ∀ y z : UltraTuple N U #S, y = z := fun y z ↦ by
    ext a; exact False.elim (by have := a.isLt; omega)
  by_cases hne : B.Nonempty
  · rcases hne with ⟨z, hz⟩
    have huniv : UltraTuple.reindex (S.orderEmbOfFin rfl) ⁻¹' B = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      rwa [huniq (x.reindex (S.orderEmbOfFin rfl)) z]
    rw [huniv]; exact @MeasurableSet.univ _ ⊥
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty]
    exact @MeasurableSet.empty _ ⊥

private lemma exists_lowerSigma_factor (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (A : ℕ → Set (UltraTuple N U m)),
        (∀ k, MeasurableSet[lowerSigma hN U m] (A k)) →
        ∃ ξ : ∀ j : ℕ, 1 ≤ j → j < m → UltraTuple N U j → ℝ,
          (∀ j (h1 : 1 ≤ j) (h2 : j < m),
            Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2)) ∧
          (∀ j (h1 : 1 ≤ j) (h2 : j < m) x, 0 ≤ ξ j h1 h2 x ∧ ξ j h1 h2 x ≤ 1) ∧
          (∀ j (h1 : 1 ≤ j) (h2 : j < m) (π : Equiv.Perm (Fin j)) x,
            ξ j h1 h2 (x.reindex π) = ξ j h1 h2 x) ∧
          (∀ j (h1 : 1 ≤ j) (h2 : j < m) B, MeasurableSet[lowerSigma hN U j] B →
            ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
              loebMeasure hN hU j (B ∩ {x | ξ j h1 h2 x ≤ u}) =
                ENNReal.ofReal u * loebMeasure hN hU j B) ∧
          (∀ k, ∃ B, MeasurableSet[MeasurableSpace.comap (coordMap ξ m) inferInstance] B ∧
            loebMeasure hN hU m (symmDiff (A k) B) = 0) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ j ih =>
    intro _ A hA
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨fun i h1 h2 ↦ False.elim (by omega),
        fun i h1 h2 ↦ False.elim (by omega),
        fun i h1 h2 ↦ False.elim (by omega),
        fun i h1 h2 ↦ False.elim (by omega),
        fun i h1 h2 ↦ False.elim (by omega), fun k ↦ ?_⟩
      exact ⟨A k, (bot_le : (⊥ : MeasurableSpace (UltraTuple N U 1)) ≤ _) _
        (lowerSigma_one_le_bot hN _ (hA k)), by simp⟩
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      obtain ⟨T, hTm, hAT⟩ := exists_countable_lower_generators hN hU A hA
      obtain ⟨ξj, Alow, hξjm, hξjb, hξjs, hξjind, hAlow, hTC⟩ :=
        exists_symmetric_coding hN hN_fast hU hj1 T hTm
      obtain ⟨ξb, hξbm, hξbb, hξbs, hξbind, hAlowD⟩ := ih hj1 Alow hAlow
      let ξ : ∀ i : ℕ, 1 ≤ i → i < j + 1 → UltraTuple N U i → ℝ := fun i h1 h2 ↦
        if hi : i < j then ξb i h1 hi else
          have heq : i = j := by omega
          heq ▸ ξj
      have hξ_eq_b : ∀ i (h1 : 1 ≤ i) (hi : i < j),
          ξ i h1 (Nat.lt_succ_of_lt hi) = ξb i h1 hi := fun i h1 hi ↦ by
        simp only [ξ, hi, ↓reduceDIte]
      have hξ_eq_j : ξ j hj1 (Nat.lt_succ_self j) = ξj := by
        simp only [ξ, lt_irrefl j, ↓reduceDIte]
      have hξm : ∀ i (h1 : 1 ≤ i) (h2 : i < j + 1),
          Measurable[loebMeasurableSpace hN U i] (ξ i h1 h2) := fun i h1 h2 ↦ by
        by_cases hi : i < j
        · rw [hξ_eq_b i h1 hi]; exact hξbm i h1 hi
        · have heq : i = j := by omega
          subst heq; rw [hξ_eq_j]; exact hξjm
      have hξb : ∀ i (h1 : 1 ≤ i) (h2 : i < j + 1) x,
          0 ≤ ξ i h1 h2 x ∧ ξ i h1 h2 x ≤ 1 := fun i h1 h2 x ↦ by
        by_cases hi : i < j
        · rw [hξ_eq_b i h1 hi]; exact hξbb i h1 hi x
        · have heq : i = j := by omega
          subst heq; rw [hξ_eq_j]; exact hξjb x
      have hξs : ∀ i (h1 : 1 ≤ i) (h2 : i < j + 1) (π : Equiv.Perm (Fin i)) x,
          ξ i h1 h2 (x.reindex π) = ξ i h1 h2 x := fun i h1 h2 π x ↦ by
        by_cases hi : i < j
        · rw [hξ_eq_b i h1 hi]; exact hξbs i h1 hi π x
        · have heq : i = j := by omega
          subst heq; rw [hξ_eq_j]; exact hξjs π x
      have hξind : ∀ i (h1 : 1 ≤ i) (h2 : i < j + 1) B, MeasurableSet[lowerSigma hN U i] B →
          ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
            loebMeasure hN hU i (B ∩ {x | ξ i h1 h2 x ≤ u}) =
              ENNReal.ofReal u * loebMeasure hN hU i B := fun i h1 h2 B hB u hu0 hu1 ↦ by
        by_cases hi : i < j
        · rw [hξ_eq_b i h1 hi]; exact hξbind i h1 hi B hB u hu0 hu1
        · have heq : i = j := by omega
          subst heq; rw [hξ_eq_j]; exact (hξjind B hB u hu0 hu1).1
      -- Transfer 1: every T n agrees a.e. with an M_j-measurable set E n.
      let Mj : MeasurableSpace (UltraTuple N U j) :=
        MeasurableSpace.comap (coordMap ξb j) inferInstance ⊔
          MeasurableSpace.comap ξj inferInstance
      have hT_Mj : ∀ n, ∃ E, MeasurableSet[Mj] E ∧
          loebMeasure hN hU j (symmDiff (T n) E) = 0 := fun n ↦ by
        obtain ⟨Cn, hCnM, hCn0⟩ := hTC n
        let Cgen : Set (Set (UltraTuple N U j)) :=
          Set.range Alow ∪ {s | MeasurableSet[MeasurableSpace.comap ξj inferInstance] s}
        have hsup_le : MeasurableSpace.generateFrom (Set.range Alow) ⊔
            MeasurableSpace.comap ξj inferInstance ≤ MeasurableSpace.generateFrom Cgen := by
          refine sup_le (MeasurableSpace.generateFrom_mono Set.subset_union_left) ?_
          intro s hs
          exact MeasurableSpace.measurableSet_generateFrom (Or.inr hs)
        have hCn_gen : MeasurableSet[MeasurableSpace.generateFrom Cgen] Cn := hsup_le _ hCnM
        obtain ⟨E, hEMj, hE0⟩ := exists_ae_eq_of_generateFrom_ae_eq (loebMeasure hN hU j)
          (M := Mj) (C := Cgen) (fun s hs ↦ by
            rcases hs with ⟨l, rfl⟩ | hsξ
            · obtain ⟨D, hDM, hD0⟩ := hAlowD l
              exact ⟨D, (le_sup_left : _ ≤ Mj) _ hDM, hD0⟩
            · exact ⟨s, (le_sup_right : _ ≤ Mj) _ hsξ, by simp⟩) hCn_gen
        refine ⟨E, hEMj, measure_mono_null (symmDiff_triangle (T n) Cn E)
          (measure_union_null hCn0 hE0)⟩
      choose E hEMj hE0 using hT_Mj
      -- Key inclusion: comap (reindex i.succAbove) Mj ≤ comap (coordMap ξ (j + 1)).
      have hcomap_le : ∀ i : Fin (j + 1),
          MeasurableSpace.comap (UltraTuple.reindex i.succAbove) Mj ≤
            MeasurableSpace.comap (coordMap ξ (j + 1)) inferInstance := by
        intro i
        dsimp only [Mj]
        rw [MeasurableSpace.comap_sup]
        refine sup_le ?_ ?_
        · rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
          let _ : MeasurableSpace (UltraTuple N U (j + 1)) :=
            MeasurableSpace.comap (coordMap ξ (j + 1)) inferInstance
          refine measurable_pi_iff.mpr fun S ↦ ?_
          let S' : LowerFaces (j + 1) (j + 1) :=
            ⟨S.val.map i.succAboveEmb,
              by rw [Finset.card_map]; exact ⟨S.property.1, Nat.lt_succ_of_lt S.property.2⟩⟩
          have hfun : (fun x : UltraTuple N U (j + 1) ↦
              (coordMap ξb j ∘ UltraTuple.reindex i.succAbove) x S) =
              fun x ↦ coordMap ξ (j + 1) x S' := by
            funext x
            simp only [Function.comp_apply, coordMap_apply]
            have hre : (x.reindex i.succAbove).reindex (S.val.orderEmbOfFin rfl) =
                x.reindex (i.succAbove ∘ S.val.orderEmbOfFin rfl) := by ext a; rfl
            rw [hre, ← hξ_eq_b #S.val S.property.1 S.property.2]
            have hcard : #S.val = #S'.val := (Finset.card_map _).symm
            refine ξ_reindex_eq_of_image_eq hcard S.property.1 (Nat.lt_succ_of_lt S.property.2) hξs
              (i.succAbove ∘ S.val.orderEmbOfFin rfl) (S'.val.orderEmbOfFin rfl)
              (Fin.succAbove_right_injective.comp (S.val.orderEmbOfFin rfl).injective)
              (S'.val.orderEmbOfFin rfl).injective ?_ x
            ext v
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · rintro ⟨a, rfl⟩
              have hv : i.succAbove (S.val.orderEmbOfFin rfl a) ∈ S'.val :=
                Finset.mem_map_of_mem i.succAboveEmb (S.val.orderEmbOfFin_mem rfl a)
              have hmem :
                  i.succAbove (S.val.orderEmbOfFin rfl a) ∈ Set.range
                      (S'.val.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact hv
              exact hmem
            · rintro ⟨b, rfl⟩
              have hv : S'.val.orderEmbOfFin rfl b ∈ S.val.map i.succAboveEmb :=
                S'.val.orderEmbOfFin_mem rfl b
              rcases Finset.mem_map.mp hv with ⟨w, hw, hwv⟩
              have hmem : w ∈ Set.range (S.val.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact hw
              rcases hmem with ⟨a, rfl⟩
              exact ⟨a, hwv⟩
          rw [hfun]
          have hcm : Measurable (coordMap ξ (j + 1)) := measurable_iff_comap_le.mpr le_rfl
          exact (measurable_pi_apply S').comp hcm
        · rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
          let _ : MeasurableSpace (UltraTuple N U (j + 1)) :=
            MeasurableSpace.comap (coordMap ξ (j + 1)) inferInstance
          let Si : Finset (Fin (j + 1)) := ({i} : Finset (Fin (j + 1)))ᶜ
          have hSi_card : #Si = j := by
            rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
          let S' : LowerFaces (j + 1) (j + 1) :=
            ⟨Si, by rw [hSi_card]; exact ⟨hj1, Nat.lt_succ_self j⟩⟩
          have hfun : (ξj ∘ UltraTuple.reindex i.succAbove) =
              fun x ↦ coordMap ξ (j + 1) x S' := by
            funext x
            simp only [Function.comp_apply, coordMap_apply]
            rw [← hξ_eq_j]
            refine ξ_reindex_eq_of_image_eq hSi_card.symm hj1 (Nat.lt_succ_self j) hξs
              i.succAbove (Si.orderEmbOfFin rfl)
              Fin.succAbove_right_injective (Si.orderEmbOfFin rfl).injective ?_ x
            ext v
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩
              have hv : i.succAbove a ∈ Si := by
                simp only [Si, Finset.mem_compl, Finset.mem_singleton]
                exact Fin.succAbove_ne i a
              have : i.succAbove a ∈ Set.range (Si.orderEmbOfFin rfl) := by
                rw [Finset.range_orderEmbOfFin]; exact hv
              exact this
            · rintro ⟨b, rfl⟩
              have hv : Si.orderEmbOfFin rfl b ≠ i := by
                have := Si.orderEmbOfFin_mem rfl b
                simpa only [Si, Finset.mem_compl, Finset.mem_singleton] using this
              exact Fin.exists_succAbove_eq hv
          rw [hfun]
          have hcm : Measurable (coordMap ξ (j + 1)) := measurable_iff_comap_le.mpr le_rfl
          exact (measurable_pi_apply S').comp hcm
      -- Transfer 2 & 3: transfer A k into comap (coordMap ξ (j + 1)).
      refine ⟨ξ, hξm, hξb, hξs, hξind, fun k ↦ ?_⟩
      let Ctop : Set (Set (UltraTuple N U (j + 1))) :=
        ⋃ i : Fin (j + 1), (fun s ↦ UltraTuple.reindex i.succAbove ⁻¹' s) '' Set.range T
      have htop_le : (⨆ i : Fin (j + 1),
          MeasurableSpace.comap (UltraTuple.reindex i.succAbove)
            (MeasurableSpace.generateFrom (Set.range T))) ≤
          MeasurableSpace.generateFrom Ctop := by
        refine iSup_le fun i ↦ ?_
        rw [MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_mono ?_
        exact Set.subset_iUnion (fun k : Fin (j + 1) ↦
          (fun s ↦ UltraTuple.reindex k.succAbove ⁻¹' s) '' Set.range T) i
      refine exists_ae_eq_of_generateFrom_ae_eq (loebMeasure hN hU (j + 1))
        (M := MeasurableSpace.comap (coordMap ξ (j + 1)) inferInstance)
        (C := Ctop) (fun s hs ↦ ?_) (htop_le _ (hAT k))
      rcases Set.mem_iUnion.mp hs with ⟨i, _, ⟨n, rfl⟩, rfl⟩
      refine ⟨UltraTuple.reindex i.succAbove ⁻¹' E n,
        hcomap_le i _ ⟨E n, hEMj n, rfl⟩, ?_⟩
      have hsd : symmDiff (UltraTuple.reindex i.succAbove ⁻¹' T n)
          (UltraTuple.reindex i.succAbove ⁻¹' E n) =
          UltraTuple.reindex i.succAbove ⁻¹' symmDiff (T n) (E n) := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_preimage]
      rw [hsd]
      let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
      let _ : MeasurableSpace (UltraTuple N U (j + 1)) := loebMeasurableSpace hN U (j + 1)
      have hmp := measurePreserving_reindex (N := N) (U := U) hN hU
        (Fin.succAbove_right_injective (p := i))
      have hnull : NullMeasurableSet (symmDiff (T n) (E n)) (loebMeasure hN hU j) :=
        NullMeasurableSet.of_null (hE0 n)
      rw [hmp.measure_preimage hnull, hE0 n]

/-! ### Main theorem: symmetric Loeb hypergraph factor representation -/

/-- **Symmetric Loeb Hypergraph Factor Representation**: given `2 ≤ r`, fast growth
`∀ n, 8 ^ n ≤ N n`, and a permutation-invariant Loeb-measurable set
`H_set ⊆ UltraTuple N U r`, there exist symmetric `[0, 1]`-valued Loeb-measurable lower-arity
coordinates `ξ j` (`1 ≤ j < r`) and a symmetric Borel kernel
`W : (LowerFaces r r → ℝ) → ℝ` (`0 ≤ W ≤ 1`) such that:
1. `W ∘ coordMap ξ r =ᵐ (loebMeasure hN hU r)[H_set.indicator 1 | lowerSigma hN U r]`, and
2. `Measure.map (coordMap ξ m) (loebMeasure hN hU m) = lowerMeasure m r` for every `m : ℕ`. -/
theorem exists_hypergraph_factor (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) {r : ℕ} (hr : 2 ≤ r)
    {H_set : Set (UltraTuple N U r)}
    (hH_meas : MeasurableSet[loebMeasurableSpace hN U r] H_set)
    (hH_sym : ∀ (π : Equiv.Perm (Fin r)) (x : UltraTuple N U r),
      x.reindex π ∈ H_set ↔ x ∈ H_set) :
    ∃ (ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ)
      (W : (LowerFaces r r → ℝ) → ℝ),
      (∀ j (h1 : 1 ≤ j) (h2 : j < r), Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2)) ∧
      (∀ j (h1 : 1 ≤ j) (h2 : j < r) x, 0 ≤ ξ j h1 h2 x ∧ ξ j h1 h2 x ≤ 1) ∧
      (∀ j (h1 : 1 ≤ j) (h2 : j < r) (π : Equiv.Perm (Fin j)) x,
        ξ j h1 h2 (x.reindex π) = ξ j h1 h2 x) ∧
      Measurable W ∧
      (∀ u, 0 ≤ W u ∧ W u ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin r)) u, W (reindexLower π u) = W u) ∧
      (let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
       W ∘ coordMap ξ r =ᵐ[loebMeasure hN hU r]
         (loebMeasure hN hU r)[H_set.indicator (fun _ ↦ (1 : ℝ)) | lowerSigma hN U r]) ∧
      (∀ m : ℕ,
        let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
        Measure.map (coordMap ξ m) (loebMeasure hN hU m) = lowerMeasure m r) := by
  classical
  let m_low : MeasurableSpace (UltraTuple N U r) := lowerSigma hN U r
  let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
  let μ := loebMeasure hN hU r
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  let indH : UltraTuple N U r → ℝ := H_set.indicator (fun _ ↦ (1 : ℝ))
  let fH : UltraTuple N U r → ℝ := μ[indH | m_low]
  have hfH_meas : Measurable[m_low] fH := stronglyMeasurable_condExp.measurable
  obtain ⟨eQ, heQ⟩ := exists_surjective_nat ℚ
  choose nQ hnQ using heQ
  let Ar : ℕ → Set (UltraTuple N U r) := fun k ↦ {x | fH x ≤ (eQ k : ℝ)}
  have hAr : ∀ k, MeasurableSet[m_low] (Ar k) := fun k ↦
    measurableSet_le hfH_meas measurable_const
  obtain ⟨ξ, hξm, hξb, hξs, hξind, hArB⟩ :=
    exists_lowerSigma_factor hN hN_fast hU r (by omega) Ar hAr
  choose B hBM hB0 using fun q : ℚ ↦ hArB (nQ q)
  have hB0' : ∀ q : ℚ, μ (symmDiff {x | fH x ≤ (q : ℝ)} (B q)) = 0 := fun q ↦ by
    simpa [Ar, hnQ q] using hB0 q
  let fTilde : UltraTuple N U r → ℝ := fun x ↦
    ⨅ q : ℚ, if 0 ≤ q ∧ q ≤ 1 ∧ x ∈ B q then (q : ℝ) else 1
  have hfTilde_meas : Measurable[MeasurableSpace.comap (coordMap ξ r) inferInstance] fTilde := by
    refine Measurable.iInf fun q ↦ ?_
    have hcond : MeasurableSet[MeasurableSpace.comap (coordMap ξ r) inferInstance]
        {x | 0 ≤ q ∧ q ≤ 1 ∧ x ∈ B q} := by
      by_cases hq : 0 ≤ q ∧ q ≤ 1
      · have hEq : {x | 0 ≤ q ∧ q ≤ 1 ∧ x ∈ B q} = B q := by
          ext x; simp [hq]
        rw [hEq]; exact hBM q
      · have hEq : {x | 0 ≤ q ∧ q ≤ 1 ∧ x ∈ B q} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact hq ⟨h1, h2⟩
        rw [hEq]; exact @MeasurableSet.empty _ (MeasurableSpace.comap (coordMap ξ r) inferInstance)
    exact Measurable.ite hcond measurable_const measurable_const
  have hindH_int : Integrable indH μ :=
    Integrable.of_bound (measurable_const.indicator hH_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        dsimp only [indH]; by_cases hx : x ∈ H_set
        · rw [Set.indicator_of_mem hx]; norm_num
        · rw [Set.indicator_of_notMem hx]; norm_num)
  have hfH_bounds : ∀ᵐ x ∂μ, 0 ≤ fH x ∧ fH x ≤ 1 := by
    have hind_bounds : ∀ x, 0 ≤ indH x ∧ indH x ≤ 1 := fun x ↦ by
      dsimp only [indH]; by_cases hx : x ∈ H_set
      · rw [Set.indicator_of_mem hx]; norm_num
      · rw [Set.indicator_of_notMem hx]; norm_num
    have h0 : 0 ≤ᵐ[μ] fH := condExp_nonneg (Eventually.of_forall fun x ↦ (hind_bounds x).1)
    have h1 : fH ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
      have hm1 := condExp_mono (m := m_low) hindH_int (integrable_const (1 : ℝ))
        (Eventually.of_forall fun x ↦ (hind_bounds x).2)
      rw [condExp_const (lowerSigma_le_loeb hN hU r) (1 : ℝ)] at hm1
      exact hm1
    filter_upwards [h0, h1] with x hx0 hx1 using ⟨hx0, hx1⟩
  have hfTilde_ae : fTilde =ᵐ[μ] fH := by
    have hnull : μ (⋃ q : ℚ, symmDiff {x | fH x ≤ (q : ℝ)} (B q)) = 0 :=
      measure_iUnion_null hB0'
    filter_upwards [hfH_bounds, compl_mem_ae_iff.mpr hnull] with x ⟨hx0, hx1⟩ hxok
    have hiff : ∀ q : ℚ, x ∈ B q ↔ fH x ≤ (q : ℝ) := fun q ↦ by
      have hnot : x ∉ symmDiff {y | fH y ≤ (q : ℝ)} (B q) := fun h ↦
        hxok (Set.mem_iUnion.mpr ⟨q, h⟩)
      simp only [Set.mem_symmDiff, Set.mem_ofPred_eq] at hnot
      tauto
    have hbdd : BddBelow (Set.range fun q : ℚ ↦
        if 0 ≤ q ∧ q ≤ 1 ∧ x ∈ B q then (q : ℝ) else 1) :=
      ⟨0, by
        rintro _ ⟨q, rfl⟩
        dsimp only
        split_ifs with h
        · exact_mod_cast h.1
        · exact zero_le_one⟩
    refine le_antisymm ?_ ?_
    · by_cases hx_eq1 : fH x = 1
      · rw [hx_eq1]
        have hle := ciInf_le hbdd (1 : ℚ)
        by_cases h1 : (0 : ℚ) ≤ 1 ∧ (1 : ℚ) ≤ 1 ∧ x ∈ B 1
        · simp only [h1, and_self, ↓reduceIte] at hle; exact_mod_cast hle
        · simp only [h1, ↓reduceIte] at hle; exact hle
      · have hx_lt1 : fH x < 1 := lt_of_le_of_ne hx1 hx_eq1
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨q, hq_lo, hq_hi⟩ :=
          exists_rat_btwn (lt_min hx_lt1 (lt_add_of_pos_right (fH x) hε))
        have hq0 : 0 ≤ q := by exact_mod_cast (hx0.trans hq_lo.le)
        have hq1 : q ≤ 1 := by exact_mod_cast (hq_hi.le.trans (min_le_left _ _))
        have hqB : x ∈ B q := (hiff q).mpr hq_lo.le
        have hle := ciInf_le hbdd q
        have hcond : 0 ≤ q ∧ q ≤ 1 ∧ x ∈ B q := ⟨hq0, hq1, hqB⟩
        simp only [hcond, and_self, ↓reduceIte] at hle
        linarith [min_le_right (1 : ℝ) (fH x + ε)]
    · refine le_ciInf fun q ↦ ?_
      split_ifs with h
      · exact (hiff q).mp h.2.2
      · exact hx1
  obtain ⟨W₀, hW₀_meas, hW₀_eq⟩ := hfTilde_meas.exists_eq_measurable_comp
  let W₁ : (LowerFaces r r → ℝ) → ℝ := fun u ↦ max 0 (min 1 (W₀ u))
  have hW₁_meas : Measurable W₁ :=
    measurable_const.max (measurable_const.min hW₀_meas)
  have hW₁_bounds : ∀ u, 0 ≤ W₁ u ∧ W₁ u ≤ 1 := fun u ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hW₁_ae : W₁ ∘ coordMap ξ r =ᵐ[μ] fH := by
    filter_upwards [hfTilde_ae, hfH_bounds] with x hx ⟨hx0, hx1⟩
    have h0 : W₀ (coordMap ξ r x) = fH x := by
      have := congrFun hW₀_eq x
      exact this.symm.trans hx
    simp only [Function.comp_apply, W₁, h0, min_eq_right hx1, max_eq_right hx0]
  have hre_meas : ∀ π : Equiv.Perm (Fin r),
      Measurable (reindexLower (α := ℝ) π) := fun π ↦
    measurable_pi_iff.mpr fun S ↦ measurable_pi_apply _
  let cardP : ℝ := (Fintype.card (Equiv.Perm (Fin r)) : ℝ)
  have hcardP_pos : 0 < cardP := Nat.cast_pos.mpr Fintype.card_pos
  let W : (LowerFaces r r → ℝ) → ℝ := fun u ↦
    cardP⁻¹ * ∑ π : Equiv.Perm (Fin r), W₁ (reindexLower π u)
  have hW_meas : Measurable W :=
    measurable_const.mul (Finset.measurable_sum _ fun π _ ↦ hW₁_meas.comp (hre_meas π))
  have hW_bounds : ∀ u, 0 ≤ W u ∧ W u ≤ 1 := fun u ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hcardP_pos.le)
        (Finset.sum_nonneg fun π _ ↦ (hW₁_bounds _).1), ?_⟩
    have hsum_le : ∑ π : Equiv.Perm (Fin r), W₁ (reindexLower π u) ≤ cardP := by
      calc ∑ π : Equiv.Perm (Fin r), W₁ (reindexLower π u)
          ≤ ∑ _π : Equiv.Perm (Fin r), (1 : ℝ) :=
            Finset.sum_le_sum fun π _ ↦ (hW₁_bounds _).2
        _ = cardP := by simp [cardP]
    rw [inv_mul_le_iff₀ hcardP_pos, mul_one]
    exact hsum_le
  have hW_sym : ∀ (π : Equiv.Perm (Fin r)) u, W (reindexLower π u) = W u := fun π u ↦ by
    dsimp only [W]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun σ ↦ ?_
    congr 1; funext S
    simp only [reindexLower_apply]
    congr 1; ext a; simp [Equiv.mulLeft, Finset.image_image]
  have hW₁_perm_ae : ∀ π : Equiv.Perm (Fin r),
      (fun x ↦ W₁ (reindexLower π (coordMap ξ r x))) =ᵐ[μ] fH := fun π ↦ by
    have hcomp : (fun x ↦ W₁ (reindexLower π (coordMap ξ r x))) =
        fun x ↦ (W₁ ∘ coordMap ξ r) (x.reindex π) := by
      funext x; simp [coordMap_reindex_perm hξs]
    rw [hcomp]
    have hmp := measurePreserving_reindex (N := N) (U := U) hN hU π.injective
    have h1 : (fun x ↦ (W₁ ∘ coordMap ξ r) (x.reindex π)) =ᵐ[μ]
        (fun x ↦ fH (x.reindex π)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hW₁_ae
    have h2 : (fun x ↦ fH (x.reindex π)) =ᵐ[μ] fH := by
      have hfH_perm_m : Measurable[m_low] (fun x ↦ fH (x.reindex π)) :=
        hfH_meas.comp (measurable_reindex_lowerSigma hN hU π)
      have hfH_perm_int : Integrable (fun x ↦ fH (x.reindex π)) μ := by
        refine Integrable.of_bound
          (hfH_perm_m.mono (lowerSigma_le_loeb hN hU r) le_rfl).aestronglyMeasurable 1 ?_
        filter_upwards [hmp.quasiMeasurePreserving.ae hfH_bounds] with x ⟨hx0, hx1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg hx0]
        exact hx1
      refine ae_eq_condExp_of_forall_setIntegral_eq (lowerSigma_le_loeb hN hU r) hindH_int
        (fun A _ _ ↦ hfH_perm_int.integrableOn) ?_
        hfH_perm_m.stronglyMeasurable.aestronglyMeasurable
      intro A hA _
      have hA_loeb : MeasurableSet A := lowerSigma_le_loeb hN hU r _ hA
      have hA_pre_m : MeasurableSet[m_low] (UltraTuple.reindex π.symm ⁻¹' A) :=
        (measurable_reindex_lowerSigma hN hU π.symm) hA
      have hA_pre_loeb : MeasurableSet (UltraTuple.reindex π.symm ⁻¹' A) :=
        lowerSigma_le_loeb hN hU r _ hA_pre_m
      have hre_set : ∀ (g : UltraTuple N U r → ℝ),
          ∫ x in A, g (x.reindex π) ∂μ =
            ∫ y in UltraTuple.reindex π.symm ⁻¹' A, g y ∂μ := fun g ↦ by
        rw [← integral_indicator hA_loeb, ← integral_indicator hA_pre_loeb,
          ← integral_reindex_equiv hN hU π.symm]
        congr 1; funext y
        by_cases hy : y ∈ UltraTuple.reindex π.symm ⁻¹' A
        · have hy' : y.reindex π.symm ∈ A := hy
          rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
          congr 1; ext a; simp
        · have hy' : y.reindex π.symm ∉ A := hy
          rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
      rw [hre_set fH, setIntegral_condExp (lowerSigma_le_loeb hN hU r) hindH_int hA_pre_m,
        ← hre_set indH]
      congr 1; funext x
      dsimp only [indH]
      by_cases hx : x ∈ H_set
      · rw [Set.indicator_of_mem ((hH_sym π x).mpr hx), Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (mt (hH_sym π x).mp hx), Set.indicator_of_notMem hx]
    exact h1.trans h2
  have hW_ae : W ∘ coordMap ξ r =ᵐ[μ] fH := by
    have hall : ∀ᵐ x ∂μ, ∀ π : Equiv.Perm (Fin r),
        W₁ (reindexLower π (coordMap ξ r x)) = fH x :=
      ae_all_iff.mpr hW₁_perm_ae
    filter_upwards [hall] with x hx
    simp only [Function.comp_apply, W, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcardP_pos.ne', one_mul]
  exact ⟨ξ, W, hξm, hξb, hξs, hW_meas, hW_bounds, hW_sym, hW_ae,
    fun m ↦ map_loebMeasure_coordMap hN hU hξm hξb hξind m⟩

end LoebFactor

end TauCeti.UniformHypergraph.InducedRemoval
