module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.SkyscraperEntropy
public import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Circle-Rotation Skew Products and Dyadic Product-Partition Entropy Approximation

This module builds the measure-theoretic foundation for Abramov's entropy formula on special
semiflows:

1. **Circle-rotation skew products** (`Dynamics.UnitIco`, `Dynamics.unitIcoMeasure`,
   `Dynamics.rotAdd`, `Dynamics.rotSkew`, `Dynamics.measurePreserving_rotSkew`,
   `Dynamics.rotSkew_iterate`): normalized Lebesgue measure on `[0, 1)`, measure-preserving
   modulo-1 translations, and measurable skew-product extensions `(x, θ) ↦ (T x, fract (θ + α x))`.
2. **Fiberwise entropy inequalities and dyadic product approximation**
   (`Dynamics.unifCell`, `Dynamics.unifPart`, `Dynamics.dyadicPart`, `Dynamics.prodPart`,
   `Dynamics.exists_prodPart_condPartitionEntropy_lt`): every finite measurable partition of
   `X × [0, 1)` can be approximated to arbitrarily small conditional entropy by a product of a
   finite measurable partition of `X` with a dyadic partition of `[0, 1)`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Circle-Rotation Skew Products on `X × [0, 1)` -/

section RotSkew

/-- The half-open unit interval `[0, 1)` as a subtype of `ℝ`. -/
public abbrev UnitIco : Type := Set.Ico (0 : ℝ) 1

/-- Normalized Lebesgue measure on `UnitIco = [0, 1)`. -/
@[expose] public noncomputable def unitIcoMeasure : Measure UnitIco :=
  volume.comap Subtype.val

/-- Definitional unfolding of `unitIcoMeasure`. -/
public lemma unitIcoMeasure_def : unitIcoMeasure = volume.comap Subtype.val := rfl

/-- `unitIcoMeasure` is a probability measure on `[0, 1)`. -/
public lemma isProbabilityMeasure_unitIco : IsProbabilityMeasure unitIcoMeasure := by
  constructor
  have hemb : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ico
  rw [unitIcoMeasure_def, hemb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one]

/-- Translation modulo `1` on `UnitIco = [0, 1)`. -/
@[expose] public noncomputable def rotAdd (c : ℝ) (θ : UnitIco) : UnitIco :=
  ⟨Int.fract (θ.val + c), Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Coercion to `ℝ` of `rotAdd c θ`. -/
@[simp] public lemma rotAdd_val (c : ℝ) (θ : UnitIco) :
    (rotAdd c θ).val = Int.fract (θ.val + c) := rfl

private lemma fract_fract_add (x y : ℝ) : Int.fract (Int.fract x + y) = Int.fract (x + y) := by
  rw [show Int.fract x + y = (x + y) - ↑⌊x⌋ by rw [Int.fract]; ring, Int.fract_sub_intCast]

/-- Additive cocycle law for modulo-`1` translation `rotAdd`. -/
public lemma rotAdd_add (c₁ c₂ : ℝ) (θ : UnitIco) :
    rotAdd c₂ (rotAdd c₁ θ) = rotAdd (c₁ + c₂) θ := by
  apply Subtype.ext
  simp only [rotAdd_val, fract_fract_add, add_assoc]

/-- Zero translation acts as the identity on `UnitIco`. -/
@[simp] public lemma rotAdd_zero (θ : UnitIco) : rotAdd 0 θ = θ := by
  apply Subtype.ext
  simp only [rotAdd_val, add_zero]
  exact Int.fract_eq_self.mpr θ.property

/-- Measurability of `rotAdd c`. -/
public lemma measurable_rotAdd (c : ℝ) : Measurable (rotAdd c) :=
  (measurable_fract.comp (measurable_subtypeVal.add measurable_const)).subtype_mk

/-- Every modulo-`1` translation `rotAdd c` preserves `unitIcoMeasure`. -/
public lemma measurePreserving_rotAdd (c : ℝ) :
    MeasurePreserving (rotAdd c) unitIcoMeasure unitIcoMeasure := by
  have hemb : MeasurableEmbedding (Subtype.val : UnitIco → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Ico
  refine ⟨measurable_rotAdd c, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_rotAdd c) hs, unitIcoMeasure_def,
    hemb.comap_apply, hemb.comap_apply]
  set S : Set ℝ := Subtype.val '' s
  have hS_meas : MeasurableSet S := hemb.measurableSet_image.mpr hs
  have hS_sub : S ⊆ Set.Ico 0 1 := fun x hx ↦ by
    obtain ⟨θ, _, rfl⟩ := hx; exact θ.property
  set a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_a (x : ℝ) : Int.fract (x + c) = Int.fract (x + a) := by
    rw [add_comm x c, add_comm x a, fract_fract_add]
  let A₁ : Set ℝ := (· + a) ⁻¹' (S ∩ Set.Ico a 1)
  let A₂ : Set ℝ := (· + (a - 1)) ⁻¹' (S ∩ Set.Ico 0 a)
  have himg : Subtype.val '' (rotAdd c ⁻¹' s) = A₁ ∪ A₂ := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_union, A₁, A₂, Set.mem_inter_iff,
      Set.mem_Ico]
    constructor
    · rintro ⟨θ, hθs, rfl⟩
      have hθ0 : 0 ≤ θ.val := θ.property.1
      have hθ1 : θ.val < 1 := θ.property.2
      have hmemS : Int.fract (θ.val + a) ∈ S := by
        rw [← hfract_a]
        exact ⟨rotAdd c θ, hθs, rfl⟩
      by_cases hlt : θ.val + a < 1
      · left
        have hf : Int.fract (θ.val + a) = θ.val + a :=
          Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
        rw [hf] at hmemS
        exact ⟨hmemS, by linarith, hlt⟩
      · right
        have hge : 1 ≤ θ.val + a := not_lt.mp hlt
        have hf : Int.fract (θ.val + a) = θ.val + (a - 1) := by
          have h1 : θ.val + a = (θ.val + (a - 1)) + (1 : ℤ) := by push_cast; ring
          rw [h1, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hf] at hmemS
        exact ⟨hmemS, by linarith, by linarith⟩
    · rintro (⟨hS1, hlo, hhi⟩ | ⟨hS2, hlo, hhi⟩)
      · have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have hf : Int.fract (x + c) = x + a := by
          rw [hfract_a]; exact Int.fract_eq_self.mpr ⟨by linarith, hhi⟩
        obtain ⟨θ', hθ's, hθ'eq⟩ := hS1
        have hEq : rotAdd c ⟨x, hx⟩ = θ' := Subtype.ext (by rw [rotAdd_val, hf, hθ'eq])
        rwa [hEq]
      · have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        have hf : Int.fract (x + c) = x + (a - 1) := by
          rw [hfract_a]
          have h1 : x + a = (x + (a - 1)) + (1 : ℤ) := by push_cast; ring
          rw [h1, Int.fract_add_intCast]
          exact Int.fract_eq_self.mpr ⟨hlo, by linarith⟩
        obtain ⟨θ', hθ's, hθ'eq⟩ := hS2
        have hEq : rotAdd c ⟨x, hx⟩ = θ' := Subtype.ext (by rw [rotAdd_val, hf, hθ'eq])
        rwa [hEq]
  have hA₂_meas : MeasurableSet A₂ :=
    (measurable_id.add measurable_const) (hS_meas.inter measurableSet_Ico)
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    have h1' : x + a < 1 := h1.2.2
    have h2' : 0 ≤ x + (a - 1) := h2.2.1
    linarith
  have hS_split : S = (S ∩ Set.Ico a 1) ∪ (S ∩ Set.Ico 0 a) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro hx
      have hxI := hS_sub hx
      by_cases hxa : a ≤ x
      · exact Or.inl ⟨hx, hxa, hxI.2⟩
      · exact Or.inr ⟨hx, hxI.1, not_le.mp hxa⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hS_disj : Disjoint (S ∩ Set.Ico a 1) (S ∩ Set.Ico 0 a) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2.1 h2.2.2
  rw [himg, measure_union hdisj hA₂_meas,
    show volume A₁ = volume (S ∩ Set.Ico a 1) from measure_preimage_add_right volume a _,
    show volume A₂ = volume (S ∩ Set.Ico 0 a) from measure_preimage_add_right volume (a - 1) _,
    ← measure_union hS_disj (hS_meas.inter measurableSet_Ico), ← hS_split]

/-- Circle-rotation skew product `(x, θ) ↦ (T x, fract (θ + α x))` on `X × UnitIco`. -/
@[expose] public noncomputable def rotSkew {X : Type*} (T : X → X) (α : X → ℝ) :
    X × UnitIco → X × UnitIco :=
  fun p ↦ (T p.1, rotAdd (α p.1) p.2)

/-- Evaluation of `rotSkew` on a pair `(x, θ)`. -/
@[simp] public lemma rotSkew_apply {X : Type*} (T : X → X) (α : X → ℝ) (x : X) (θ : UnitIco) :
    rotSkew T α (x, θ) = (T x, rotAdd (α x) θ) := rfl

/-- Measurability of `rotSkew T α`. -/
public lemma measurable_rotSkew {X : Type*} [MeasurableSpace X] {T : X → X} (hT : Measurable T)
    {α : X → ℝ} (hα : Measurable α) : Measurable (rotSkew T α) := by
  refine (hT.comp measurable_fst).prodMk ?_
  exact (measurable_fract.comp
    ((measurable_subtypeVal.comp measurable_snd).add (hα.comp measurable_fst))).subtype_mk

/-- Measure preservation of `rotSkew T α` under `ν.prod unitIcoMeasure`. -/
public lemma measurePreserving_rotSkew {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {T : X → X} (hT : MeasurePreserving T ν ν)
    {α : X → ℝ} (hα : Measurable α) :
    MeasurePreserving (rotSkew T α) (ν.prod unitIcoMeasure) (ν.prod unitIcoMeasure) := by
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  have hR_meas : Measurable (rotSkew T α) := measurable_rotSkew hT.measurable hα
  refine ⟨hR_meas, ?_⟩
  ext S hS
  rw [Measure.map_apply hR_meas hS, Measure.prod_apply (hR_meas hS), Measure.prod_apply hS]
  have hsec (x : X) :
      unitIcoMeasure (Prod.mk x ⁻¹' (rotSkew T α ⁻¹' S)) =
        unitIcoMeasure (Prod.mk (T x) ⁻¹' S) := by
    have hpre : Prod.mk x ⁻¹' (rotSkew T α ⁻¹' S) = rotAdd (α x) ⁻¹' (Prod.mk (T x) ⁻¹' S) := rfl
    have hmeas_sec : MeasurableSet (Prod.mk (T x) ⁻¹' S) :=
      (measurable_const.prodMk measurable_id) hS
    rw [hpre, (measurePreserving_rotAdd (α x)).measure_preimage hmeas_sec.nullMeasurableSet]
  simp_rw [hsec]
  exact hT.lintegral_comp (measurable_measure_prodMk_left hS)

/-- Iterates of `rotSkew T α` accumulate `α` as a Birkhoff sum along `T`. -/
public lemma rotSkew_iterate {X : Type*} (T : X → X) (α : X → ℝ) (j : ℕ)
    (x : X) (θ : UnitIco) :
    (rotSkew T α)^[j] (x, θ) = (T^[j] x, rotAdd (birkhoffSum T α j x) θ) := by
  induction j with
  | zero => simp [birkhoffSum_zero, rotAdd_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, rotSkew_apply, rotAdd_add, ← birkhoffSum_succ_apply,
      ← Function.iterate_succ_apply' T j x]

end RotSkew

/-! ### Partition Entropy Helpers and Dyadic Product Approximation -/

section ProductApproximation

/-- Every point of `X` belongs to some part of a `Finpartition (Set.univ : Set X)`. -/
public lemma finpartition_exists_mem {X : Type*} (P : Finpartition (Set.univ : Set X)) (x : X) :
    ∃ A ∈ P.parts, x ∈ A := by
  have h : x ∈ ⋃₀ (P.parts : Set (Set X)) := by
    rw [← Finset.sup_id_set_eq_sUnion, P.sup_parts]; exact Set.mem_univ x
  exact Set.mem_sUnion.mp h

private lemma sum_erase_empty_image_abr {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (φ : α → Set β)
    (hdisj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, a₁ ≠ a₂ → Disjoint (φ a₁) (φ a₂))
    (g : Set β → M) (hg : g ∅ = 0) :
    ∑ C ∈ (s.image φ).erase ∅, g C = ∑ a ∈ s, g (φ a) := by
  classical
  have h1 : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext C
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hC, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hC⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    by_contra hne
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hbot := (hdisj a₁ h₁'.1 a₂ h₂'.1 hne).eq_bot
    rw [h12, Set.inter_self, Set.bot_eq_empty] at hbot
    exact h₂'.2 hbot
  have hzero : ∑ a ∈ s.filter (fun a ↦ ¬φ a ≠ ∅), g (φ a) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg]
  rw [h1, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    hzero, add_zero]

private lemma sum_parts_inf_abr {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image_abr (P.parts ×ˢ Q.parts) (fun bc ↦ bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne ↦ by
        rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
        · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
            Set.inter_subset_left Set.inter_subset_left
        · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
            fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
      g hg,
    ← Finset.sum_product']

/-- Sum of `μ.real (A ∩ B)` over parts `A ∈ P.parts` equals `μ.real B`. -/
public lemma sum_measureReal_inter_parts_abr {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
    simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B :=
    Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) fun x hxB ↦
      let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

/-- Fiberwise expansion of conditional partition entropy over parts of `Q`. -/
public lemma condPartitionEntropy_eq_sum_fiber_abr {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q =
      ∑ B ∈ Q.parts, μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf_abr P Q _ (by simp), Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
        Real.negMulLog (μ.real B) +
          μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, zero_mul]
    · have hexp (A : Set X) (_ : A ∈ P.parts) :
          Real.negMulLog (μ.real (A ∩ B)) =
            (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
              μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs =>
          rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
            (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        sum_measureReal_inter_parts_abr hP (hQ B hB), div_self hB0, one_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]

/-- Subadditivity of `Real.negMulLog` on nonnegative reals. -/
public lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [Real.negMulLog_zero]
  rcases hb.eq_or_lt with rfl | hb'
  · simp [Real.negMulLog_zero]
  simp only [Real.negMulLog]
  have h1 : Real.log a ≤ Real.log (a + b) := Real.log_le_log ha' (by linarith)
  have h2 : Real.log b ≤ Real.log (a + b) := Real.log_le_log hb' (by linarith)
  nlinarith

/-- Jensen upper bound for a sum of `Real.negMulLog` over a finite set of nonnegative weights. -/
public lemma sum_negMulLog_le_card {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.negMulLog (f i) ≤
      Real.negMulLog (∑ i ∈ s, f i) + (∑ i ∈ s, f i) * Real.log (s.card : ℝ) := by
  set S : ℝ := ∑ i ∈ s, f i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hf0 : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    rw [← hS0, Real.negMulLog_zero, zero_mul, add_zero]
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hf0 i hi, Real.negMulLog_zero]).le
  · have hcard_pos : 0 < s.card := by
      by_contra h0
      have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [S, hs] at hS_pos
    have hcard_rpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := s)
      (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := fun i ↦ f i / S)
      (fun _ _ ↦ inv_nonneg.mpr hcard_rpos.le)
      (by simp [hcard_rpos.ne'])
      (fun i hi ↦ div_nonneg (hf i hi) hS_pos.le)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hsum_div : ∑ i ∈ s, f i / S = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    rw [hsum_div, mul_one] at hjensen
    have hscaled : ∑ i ∈ s, Real.negMulLog (f i / S) ≤ Real.log (s.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hcard_rpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hcard_rpos.ne', one_mul] at h1
      have h2 : (s.card : ℝ) * Real.negMulLog (s.card : ℝ)⁻¹ = Real.log (s.card : ℝ) := by
        rw [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc,
          mul_inv_cancel₀ hcard_rpos.ne', one_mul]
      linarith
    have hident : ∑ i ∈ s, Real.negMulLog (f i) =
        Real.negMulLog S + S * ∑ i ∈ s, Real.negMulLog (f i / S) := by
      have hS_term : -S * Real.log S = ∑ i ∈ s, -(f i * Real.log S) := by
        simp [S, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.mul_sum, Real.negMulLog, hS_term, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases (hf i hi).eq_or_lt with h0 | hpos
      · simp [← h0, Real.negMulLog_zero]
      · simp only [Real.negMulLog, Real.log_div hpos.ne' hS_pos.ne']
        field_simp [hS_pos.ne']
        ring
    rw [hident]
    linarith [mul_le_mul_of_nonneg_left hscaled hS_pos.le]

private lemma sum_negMulLog_le_binary_of_one_sub {ι : Type*}
    (s : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∑ i ∈ s, Real.negMulLog (p i) ≤
      Real.negMulLog (1 - (1 - p i₀)) + Real.negMulLog (1 - p i₀) +
        (1 - p i₀) * Real.log (s.card : ℝ) := by
  classical
  rw [sub_sub_cancel, ← Finset.add_sum_erase _ _ hi₀]
  have hsum_er : ∑ i ∈ s.erase i₀, p i = 1 - p i₀ := by
    have := Finset.add_sum_erase s p hi₀
    linarith
  have h1 := sum_negMulLog_le_card (s.erase i₀) (fun i hi ↦ hp i (Finset.mem_of_mem_erase hi))
  rw [hsum_er] at h1
  have hcard_le : ((s.erase i₀).card : ℝ) ≤ (s.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset i₀ s))
  have hr_nn : 0 ≤ 1 - p i₀ := hsum_er ▸ Finset.sum_nonneg fun i hi ↦
    hp i (Finset.mem_of_mem_erase hi)
  rcases hr_nn.eq_or_lt with hr0 | hr_pos
  · have hzero : ∀ i ∈ s.erase i₀, p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        hp i (Finset.mem_of_mem_erase hi)).mp (hsum_er.trans hr0.symm)
    rw [← hr0, Real.negMulLog_zero, zero_mul, add_zero, add_zero]
    exact (add_le_add_right (Finset.sum_eq_zero fun i hi ↦ by
      rw [hzero i hi, Real.negMulLog_zero]).le _).trans_eq (add_zero _)
  · have her_pos : 0 < (s.erase i₀).card := by
      by_contra h0
      have hnil : s.erase i₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hnil, Finset.sum_empty] at hsum_er; linarith
    have hlog_le : Real.log ((s.erase i₀).card : ℝ) ≤ Real.log (s.card : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr her_pos) hcard_le
    linarith [mul_le_mul_of_nonneg_left hlog_le hr_pos.le]

/-- Uniform grid index `θ ↦ ⌊θ * L⌋₊` on `UnitIco = [0, 1)`. -/
@[expose] public noncomputable def unifCell (L : ℕ) (hL : 0 < L) (θ : UnitIco) : Fin L :=
  ⟨⌊θ.val * (L : ℝ)⌋₊, (Nat.floor_lt (mul_nonneg θ.property.1 (Nat.cast_nonneg L))).mpr (by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    nlinarith [θ.property.2])⟩

/-- Underlying natural number of `unifCell L hL θ`. -/
@[simp] public lemma unifCell_val (L : ℕ) (hL : 0 < L) (θ : UnitIco) :
    (unifCell L hL θ).val = ⌊θ.val * (L : ℝ)⌋₊ := rfl

/-- Measurability of `unifCell L hL`. -/
public lemma measurable_unifCell (L : ℕ) (hL : 0 < L) : Measurable (unifCell L hL) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hpre : unifCell L hL ⁻¹' {k} =
      Subtype.val ⁻¹' Set.Ico ((k.val : ℝ) / (L : ℝ)) (((k.val + 1 : ℕ) : ℝ) / (L : ℝ)) := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Fin.ext_iff, unifCell]
    constructor
    · intro h
      have hle : (k.val : ℝ) ≤ θ.val * (L : ℝ) :=
          h ▸ Nat.floor_le (mul_nonneg θ.property.1 hLpos.le)
      have hlt : θ.val * (L : ℝ) < (k.val : ℝ) + 1 := h ▸ Nat.lt_floor_add_one (θ.val * (L : ℝ))
      exact ⟨(div_le_iff₀ hLpos).mpr hle, (lt_div_iff₀ hLpos).mpr (by push_cast; exact hlt)⟩
    · rintro ⟨hlo, hhi⟩
      have hle : (k.val : ℝ) ≤ θ.val * (L : ℝ) := (div_le_iff₀ hLpos).mp hlo
      have hlt : θ.val * (L : ℝ) < (k.val : ℝ) + 1 := by
        have := (lt_div_iff₀ hLpos).mp hhi; push_cast at this; exact this
      exact (Nat.floor_eq_iff (mul_nonneg θ.property.1 hLpos.le)).mpr ⟨hle, hlt⟩
  rw [hpre]
  exact measurable_subtypeVal measurableSet_Ico

/-- Uniform partition of `UnitIco = [0, 1)` into `L` subintervals `[k/L, (k+1)/L)`. -/
@[expose] public noncomputable def unifPart (L : ℕ) (hL : 0 < L) :
    Finpartition (Set.univ : Set UnitIco) :=
  Finpartition.ofFibers (unifCell L hL)

/-- Every part of `unifPart L hL` is measurable. -/
public lemma measurableSet_of_mem_unifPart (L : ℕ) (hL : 0 < L)
    {C : Set UnitIco} (hC : C ∈ (unifPart L hL).parts) : MeasurableSet C :=
  Finpartition.measurableSet_of_mem_ofFibers (measurable_unifCell L hL) hC

/-- Dyadic partition of `UnitIco = [0, 1)` into `2^n` subintervals. -/
@[expose] public noncomputable def dyadicPart (n : ℕ) : Finpartition (Set.univ : Set UnitIco) :=
  unifPart (2 ^ n) (pow_pos (by norm_num) n)

private lemma dyadicPart_antitone {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    dyadicPart n₂ ≤ dyadicPart n₁ := by
  classical
  intro C hC
  obtain ⟨θ₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  refine ⟨unifCell (2 ^ n₁) _ ⁻¹' {unifCell (2 ^ n₁) _ θ₀},
    Finpartition.mem_ofFibers_parts.mpr ⟨θ₀, rfl⟩, fun θ hθ ↦ ?_⟩
  have heq : ⌊θ.val * ((2 ^ n₂ : ℕ) : ℝ)⌋₊ = ⌊θ₀.val * ((2 ^ n₂ : ℕ) : ℝ)⌋₊ :=
    congrArg Fin.val (Set.mem_singleton_iff.mp hθ)
  have hpow : (2 ^ n₂ : ℕ) = 2 ^ n₁ * 2 ^ (n₂ - n₁) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hdiv (u : UnitIco) :
      ⌊u.val * ((2 ^ n₁ : ℕ) : ℝ)⌋₊ = ⌊u.val * ((2 ^ n₂ : ℕ) : ℝ)⌋₊ / 2 ^ (n₂ - n₁) := by
    have hd_pos : 0 < (2 ^ (n₂ - n₁) : ℕ) := pow_pos (by norm_num) _
    have hd_rpos : (0 : ℝ) < ((2 ^ (n₂ - n₁) : ℕ) : ℝ) := Nat.cast_pos.mpr hd_pos
    have hmul : u.val * ((2 ^ n₂ : ℕ) : ℝ) =
        (u.val * ((2 ^ n₁ : ℕ) : ℝ)) * ((2 ^ (n₂ - n₁) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul, mul_assoc]
    have h1 := Nat.floor_le (mul_nonneg u.property.1 (Nat.cast_nonneg (2 ^ n₁)))
    have h2 := Nat.lt_floor_add_one (u.val * ((2 ^ n₁ : ℕ) : ℝ))
    have hlo : (⌊u.val * ((2 ^ n₁ : ℕ) : ℝ)⌋₊ * 2 ^ (n₂ - n₁) : ℕ) ≤
        ⌊u.val * ((2 ^ n₂ : ℕ) : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (mul_nonneg u.property.1 (Nat.cast_nonneg _)), Nat.cast_mul, hmul]
      exact mul_le_mul_of_nonneg_right h1 hd_rpos.le
    have hhi : ⌊u.val * ((2 ^ n₂ : ℕ) : ℝ)⌋₊ <
        (⌊u.val * ((2 ^ n₁ : ℕ) : ℝ)⌋₊ + 1) * 2 ^ (n₂ - n₁) := by
      rw [Nat.floor_lt (mul_nonneg u.property.1 (Nat.cast_nonneg _)), Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, hmul]
      exact mul_lt_mul_of_pos_right h2 hd_rpos
    exact le_antisymm ((Nat.le_div_iff_mul_le hd_pos).mpr hlo)
      (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr hhi))
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, unifCell]
  rw [hdiv θ, hdiv θ₀, heq]

/-- Product partition `P.preimage Prod.fst ⊓ Q.preimage Prod.snd` on `X × Y`. -/
@[expose] public noncomputable def prodPart {X Y : Type*}
    (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)) :
    Finpartition (Set.univ : Set (X × Y)) :=
  P.preimage Prod.fst ⊓ Q.preimage Prod.snd

/-- Every part of a measurable product partition `prodPart P Q` is measurable. -/
public lemma measurableSet_of_mem_prodPart {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {C : Set (X × Y)} (hC : C ∈ (prodPart P Q).parts) : MeasurableSet C :=
  Finpartition.measurableSet_of_mem_inf
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP measurable_fst)
    (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ measurable_snd) hC

private def ProdAlg (X : Type*) [MeasurableSpace X] : Set (Set (X × UnitIco)) :=
  {E | ∃ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A) (n : ℕ)
      (S : Finset (Set (X × UnitIco))),
    S ⊆ (prodPart P (dyadicPart n)).parts ∧ E = ⋃ C ∈ S, C}

private lemma mem_prodAlg_refine {X : Type*} {E : Set (X × UnitIco)}
    {P₁ P₂ : Finpartition (Set.univ : Set X)}
    {n₁ n₂ : ℕ} (hP : P₂ ≤ P₁) (hn : n₁ ≤ n₂)
    {S₁ : Finset (Set (X × UnitIco))} (hS₁ : S₁ ⊆ (prodPart P₁ (dyadicPart n₁)).parts)
    (hE : E = ⋃ C ∈ S₁, C) :
    ∃ S₂ ⊆ (prodPart P₂ (dyadicPart n₂)).parts, E = ⋃ C ∈ S₂, C := by
  classical
  have href : prodPart P₂ (dyadicPart n₂) ≤ prodPart P₁ (dyadicPart n₁) :=
    inf_le_inf (Finpartition.preimage_mono hP Prod.fst)
      (Finpartition.preimage_mono (dyadicPart_antitone hn) Prod.snd)
  let S₂ := (prodPart P₂ (dyadicPart n₂)).parts.filter fun D ↦ D ⊆ E
  refine ⟨S₂, Finset.filter_subset _ _, ?_⟩
  ext p
  simp only [Set.mem_iUnion, exists_prop, S₂, Finset.mem_filter]
  constructor
  · intro hpE
    obtain ⟨D, hD, hpD⟩ := finpartition_exists_mem (prodPart P₂ (dyadicPart n₂)) p
    refine ⟨D, ⟨hD, fun q hqD ↦ ?_⟩, hpD⟩
    obtain ⟨C, hC, hDC⟩ := href hD
    have hpC : p ∈ C := hDC hpD
    rw [hE] at hpE ⊢
    simp only [Set.mem_iUnion, exists_prop] at hpE ⊢
    obtain ⟨C', hC'S, hpC'⟩ := hpE
    have hCC' : C = C' := by
      by_contra hne
      exact Set.disjoint_left.mp
        ((prodPart P₁ (dyadicPart n₁)).disjoint hC (hS₁ hC'S) hne) hpC hpC'
    exact ⟨C', hC'S, hCC' ▸ hDC hqD⟩
  · rintro ⟨D, ⟨_, hDE⟩, hpD⟩
    exact hDE hpD

private lemma prodAlg_measurableSet {X : Type*} [MeasurableSpace X] {E : Set (X × UnitIco)}
    (hE : E ∈ ProdAlg X) : MeasurableSet E := by
  obtain ⟨P, hP, n, S, hS, rfl⟩ := hE
  exact Finset.measurableSet_biUnion S fun C hC ↦
    measurableSet_of_mem_prodPart hP (fun _ ↦ measurableSet_of_mem_unifPart _ _) (hS hC)

private lemma isSetRing_prodAlg (X : Type*) [MeasurableSpace X] : IsSetRing (ProdAlg X) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⊤, fun A hA ↦ (Finset.mem_singleton.mp
      (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ,
      0, ∅, Finset.empty_subset _, by simp⟩
  · rintro E₁ E₂ ⟨P₁, hP₁, n₁, S₁, hS₁, hE₁⟩ ⟨P₂, hP₂, n₂, S₂, hS₂, hE₂⟩
    let P := P₁ ⊓ P₂
    have hP : ∀ A ∈ P.parts, MeasurableSet A := fun _ ↦
      Finpartition.measurableSet_of_mem_inf hP₁ hP₂
    let n := max n₁ n₂
    obtain ⟨T₁, hT₁, hE₁'⟩ := mem_prodAlg_refine inf_le_left (le_max_left n₁ n₂) hS₁ hE₁
    obtain ⟨T₂, hT₂, hE₂'⟩ := mem_prodAlg_refine inf_le_right (le_max_right n₁ n₂) hS₂ hE₂
    refine ⟨P, hP, n, T₁ ∪ T₂, Finset.union_subset hT₁ hT₂, ?_⟩
    rw [hE₁', hE₂']
    ext p; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop]
    exact ⟨by rintro (⟨C, h, hp⟩ | ⟨C, h, hp⟩); exacts [⟨C, Or.inl h, hp⟩, ⟨C, Or.inr h, hp⟩],
      by rintro ⟨C, h | h, hp⟩; exacts [Or.inl ⟨C, h, hp⟩, Or.inr ⟨C, h, hp⟩]⟩
  · rintro E₁ E₂ ⟨P₁, hP₁, n₁, S₁, hS₁, hE₁⟩ ⟨P₂, hP₂, n₂, S₂, hS₂, hE₂⟩
    let P := P₁ ⊓ P₂
    have hP : ∀ A ∈ P.parts, MeasurableSet A := fun _ ↦
      Finpartition.measurableSet_of_mem_inf hP₁ hP₂
    let n := max n₁ n₂
    obtain ⟨T₁, hT₁, hE₁'⟩ := mem_prodAlg_refine inf_le_left (le_max_left n₁ n₂) hS₁ hE₁
    obtain ⟨T₂, hT₂, hE₂'⟩ := mem_prodAlg_refine inf_le_right (le_max_right n₁ n₂) hS₂ hE₂
    refine ⟨P, hP, n, T₁ \ T₂, Finset.sdiff_subset.trans hT₁, ?_⟩
    rw [hE₁', hE₂']
    ext p
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_sdiff, exists_prop]
    constructor
    · rintro ⟨⟨C, hCT₁, hpC⟩, hnot⟩
      refine ⟨C, ⟨hCT₁, fun hCT₂ ↦ hnot ⟨C, hCT₂, hpC⟩⟩, hpC⟩
    · rintro ⟨C, ⟨hCT₁, hnotT₂⟩, hpC⟩
      refine ⟨⟨C, hCT₁, hpC⟩, fun ⟨C', hCT₂, hpC'⟩ ↦ ?_⟩
      have hEq : C = C' := by
        by_contra hne
        exact Set.disjoint_left.mp
          ((prodPart P (dyadicPart n)).disjoint (hT₁ hCT₁) (hT₂ hCT₂) hne) hpC hpC'
      exact hnotT₂ (hEq ▸ hCT₂)

private lemma univ_mem_prodAlg (X : Type*) [MeasurableSpace X] :
    (Set.univ : Set (X × UnitIco)) ∈ ProdAlg X := by
  let P : Finpartition (Set.univ : Set X) := ⊤
  have hP : ∀ A ∈ P.parts, MeasurableSet A := fun A hA ↦
    (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ
  refine ⟨P, hP, 0, (prodPart P (dyadicPart 0)).parts, Finset.Subset.rfl, ?_⟩
  ext p
  simp only [Set.mem_univ, Set.mem_iUnion, exists_prop, true_iff]
  exact finpartition_exists_mem (prodPart P (dyadicPart 0)) p

private lemma generateFrom_prodAlg_eq (X : Type*) [MeasurableSpace X] :
    MeasurableSpace.generateFrom (ProdAlg X) = (inferInstance : MeasurableSpace (X × UnitIco)) := by
  classical
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun _ hE ↦ prodAlg_measurableSet hE
  · refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_le_iff_le_map]
      intro A hA
      have hmem : Prod.fst ⁻¹' A ∈ ProdAlg X := by
        let P := Finpartition.splitPartition (Set.univ : Set X) A
        have hP : ∀ C ∈ P.parts, MeasurableSet C := fun _ ↦
          Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ hA
        let S := (prodPart P (dyadicPart 0)).parts.filter fun D ↦ D ⊆ Prod.fst ⁻¹' A
        refine ⟨P, hP, 0, S, Finset.filter_subset _ _, ?_⟩
        ext p
        simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, S, Finset.mem_filter]
        constructor
        · intro hpA
          obtain ⟨D, hD, hpD⟩ := finpartition_exists_mem (prodPart P (dyadicPart 0)) p
          refine ⟨D, ⟨hD, fun q hqD ↦ ?_⟩, hpD⟩
          obtain ⟨W, hW, hDW⟩ := (inf_le_left : prodPart P (dyadicPart 0) ≤ P.preimage Prod.fst) hD
          obtain ⟨_, C, hC, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hW
          rcases (Finpartition.le_splitPartition_iff.mp le_rfl) C hC with hCA | hCA
          · exact hCA (hDW hqD)
          · exact False.elim (Set.disjoint_left.mp hCA (hDW hpD) hpA)
        · rintro ⟨D, ⟨_, hDA⟩, hpD⟩
          exact hDA hpD
      exact MeasurableSpace.measurableSet_generateFrom hmem
    · have hU_eq : (Subtype.instMeasurableSpace : MeasurableSpace UnitIco) =
          MeasurableSpace.comap (Subtype.val : UnitIco → ℝ)
            (MeasurableSpace.generateFrom (Set.range Set.Iio)) := by
        have hR : (inferInstance : MeasurableSpace ℝ) =
            MeasurableSpace.generateFrom (Set.range Set.Iio) :=
          BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)
        change MeasurableSpace.comap Subtype.val inferInstance = _
        rw [hR]
      rw [hU_eq, MeasurableSpace.comap_comp, MeasurableSpace.comap_generateFrom,
        MeasurableSpace.generateFrom_le_iff]
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      have hpre_cell (N : ℕ) (k : Fin (2 ^ N)) :
          Prod.snd ⁻¹' (unifCell (2 ^ N) (pow_pos (by norm_num) N) ⁻¹' {k}) ∈ ProdAlg X := by
        let P : Finpartition (Set.univ : Set X) := ⊤
        have hP : ∀ A ∈ P.parts, MeasurableSet A := fun A hA ↦
          (Finset.mem_singleton.mp
            (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ
        let E : Set (X × UnitIco) :=
          Prod.snd ⁻¹' (unifCell (2 ^ N) (pow_pos (by norm_num) N) ⁻¹' {k})
        let S := (prodPart P (dyadicPart N)).parts.filter fun D ↦ D ⊆ E
        refine ⟨P, hP, N, S, Finset.filter_subset _ _, ?_⟩
        ext p
        simp only [Set.mem_iUnion, exists_prop, S, Finset.mem_filter]
        constructor
        · intro hpE
          obtain ⟨D, hD, hpD⟩ := finpartition_exists_mem (prodPart P (dyadicPart N)) p
          refine ⟨D, ⟨hD, fun q hqD ↦ ?_⟩, hpD⟩
          obtain ⟨W, hW, hDW⟩ :=
            (inf_le_right : prodPart P (dyadicPart N) ≤ (dyadicPart N).preimage Prod.snd) hD
          obtain ⟨_, C, hC, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hW
          obtain ⟨θ₀, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
          have hp_eq : unifCell (2 ^ N) _ p.2 = unifCell (2 ^ N) _ θ₀ := hDW hpD
          have hq_eq : unifCell (2 ^ N) _ q.2 = unifCell (2 ^ N) _ θ₀ := hDW hqD
          have hpk : unifCell (2 ^ N) _ p.2 = k := hpE
          exact hq_eq.trans (hp_eq.symm.trans hpk)
        · rintro ⟨D, ⟨_, hDE⟩, hpD⟩
          exact hDE hpD
      by_cases hb0 : b ≤ 0
      · have hempty : ((Subtype.val : UnitIco → ℝ) ∘ (Prod.snd : X × UnitIco → UnitIco)) ⁻¹'
            Set.Iio b = ∅ := by
          ext p; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iio,
            Set.mem_empty_iff_false, iff_false, not_lt]
          exact hb0.trans p.2.property.1
        rw [hempty]
        exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (ProdAlg X))
      · push Not at hb0
        by_cases hb1 : 1 ≤ b
        · have huniv : ((Subtype.val : UnitIco → ℝ) ∘ (Prod.snd : X × UnitIco → UnitIco)) ⁻¹'
              Set.Iio b = Set.univ := by
            ext p; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iio,
              Set.mem_univ, iff_true]
            exact p.2.property.2.trans_le hb1
          rw [huniv]
          exact @MeasurableSet.univ _ (MeasurableSpace.generateFrom (ProdAlg X))
        · push Not at hb1
          have heq : ((Subtype.val : UnitIco → ℝ) ∘ (Prod.snd : X × UnitIco → UnitIco)) ⁻¹'
              Set.Iio b =
              ⋃ N : ℕ, ⋃ k : Fin (2 ^ N),
                ⋃ (_ : ((k.val + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ) < b),
                  (Prod.snd : X × UnitIco → UnitIco) ⁻¹'
                    (unifCell (2 ^ N) (pow_pos (by norm_num) N) ⁻¹' {k}) := by
            ext ⟨x, θ⟩
            simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iio, Set.mem_iUnion,
              Set.mem_singleton_iff]
            constructor
            · intro hθb
              have hpos : 0 < b - θ.val := sub_pos.mpr hθb
              obtain ⟨N, hN⟩ := exists_nat_gt (1 / (b - θ.val))
              have hpow_gt : 1 / (b - θ.val) < ((2 ^ N : ℕ) : ℝ) :=
                hN.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le)
              have h2N : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
              let k : Fin (2 ^ N) := unifCell (2 ^ N) (pow_pos (by norm_num) N) θ
              refine ⟨N, k, ?_, rfl⟩
              rw [div_lt_iff₀ h2N]
              have hk_le : (k.val : ℝ) ≤ θ.val * ((2 ^ N : ℕ) : ℝ) :=
                Nat.floor_le (mul_nonneg θ.property.1 h2N.le)
              have h1_lt : (1 : ℝ) < (b - θ.val) * ((2 ^ N : ℕ) : ℝ) :=
                ((div_lt_iff₀ hpos).mp hpow_gt).trans_eq (mul_comm _ _)
              push_cast at hk_le h1_lt ⊢
              linarith
            · rintro ⟨N, k, hkb, hk_eq⟩
              have h2N : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
              have hk_lt : θ.val * ((2 ^ N : ℕ) : ℝ) < (k.val : ℝ) + 1 := by
                have := congrArg Fin.val hk_eq
                dsimp only [unifCell] at this
                rw [← this]
                exact Nat.lt_floor_add_one _
              have hdiv : θ.val < ((k.val + 1 : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ) := by
                rw [lt_div_iff₀ h2N]; push_cast at hk_lt ⊢; exact hk_lt
              exact hdiv.trans hkb
          rw [heq]
          exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (ProdAlg X)) _ _ fun N ↦
            @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (ProdAlg X)) _ _ fun k ↦
              @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (ProdAlg X)) _ _ fun _ ↦
                MeasurableSpace.measurableSet_generateFrom (hpre_cell N k)

/-- Every finite measurable partition `Q` of `X × UnitIco` can be approximated to arbitrarily small
conditional entropy by a product partition `prodPart P (dyadicPart n)`. -/
public theorem exists_prodPart_condPartitionEntropy_lt {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]
    {Q : Finpartition (Set.univ : Set (X × UnitIco))} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A) (n : ℕ),
      condPartitionEntropy (ν.prod unitIcoMeasure) Q (prodPart P (dyadicPart n)) < ε := by
  classical
  have _ : IsProbabilityMeasure unitIcoMeasure := isProbabilityMeasure_unitIco
  let μ : Measure (X × UnitIco) := ν.prod unitIcoMeasure
  let φ : ℝ → ℝ := fun t ↦
    Real.negMulLog (1 - t) + Real.negMulLog t + t * Real.log (Q.parts.card : ℝ)
  have hφ_cont : ContinuousAt φ 0 :=
    (((Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).add
      Real.continuous_negMulLog).add (continuous_id.mul continuous_const)).continuousAt
  have hφ0 : φ 0 = 0 := by simp [φ, Real.negMulLog_one, Real.negMulLog_zero]
  obtain ⟨η, hη_pos, hη_lt⟩ := Metric.continuousAt_iff.mp hφ_cont ε hε
  let δ : ℝ := min η 1 / ((Q.parts.card : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos (lt_min hη_pos zero_lt_one) (by positivity)
  have happrox (B : Set (X × UnitIco)) (hB : B ∈ Q.parts) :
      ∃ F ∈ ProdAlg X, μ (symmDiff F B) < ENNReal.ofReal δ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (isSetRing_prodAlg X)
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr (univ_mem_prodAlg X),
        by simp⟩ (generateFrom_prodAlg_eq X).symm (hQ B hB) (ENNReal.ofReal_pos.mpr hδ_pos)
  choose F hF_alg hF_lt using happrox
  choose PF hPF_meas nF SF hSF_sub hF_eq using fun B hB ↦ hF_alg B hB
  let P : Finpartition (Set.univ : Set X) :=
    Q.parts.inf fun B ↦ if hB : B ∈ Q.parts then PF B hB else ⊤
  have hP_meas : ∀ A ∈ P.parts, MeasurableSet A := by
    suffices ∀ s : Finset (Set (X × UnitIco)),
        ∀ A ∈ (s.inf fun B ↦ if hB : B ∈ Q.parts then PF B hB else ⊤).parts, MeasurableSet A from
      this Q.parts
    intro s
    induction s using Finset.induction with
    | empty =>
      intro A hA
      rw [Finset.inf_empty] at hA
      exact (Finset.mem_singleton.mp
        (Finpartition.parts_top_subset Set.univ hA)) ▸ MeasurableSet.univ
    | insert B s _ ih =>
      intro A hA
      rw [Finset.inf_insert] at hA
      refine Finpartition.measurableSet_of_mem_inf (fun C hC ↦ ?_) ih hA
      split_ifs at hC with hB
      · exact hPF_meas B hB C hC
      · exact (Finset.mem_singleton.mp
          (Finpartition.parts_top_subset Set.univ hC)) ▸ MeasurableSet.univ
  let n : ℕ := Q.parts.sup fun B ↦ if hB : B ∈ Q.parts then nF B hB else 0
  let R := prodPart P (dyadicPart n)
  have hR_meas : ∀ C ∈ R.parts, MeasurableSet C :=
    fun _ ↦ measurableSet_of_mem_prodPart hP_meas (fun _ ↦ measurableSet_of_mem_unifPart _ _)
  have href_all (B : Set (X × UnitIco)) (hB : B ∈ Q.parts) :
      ∃ T ⊆ R.parts, F B hB = ⋃ C ∈ T, C := by
    have hP_le : P ≤ PF B hB := by
      have := Finset.inf_le (f := fun B ↦ if hB : B ∈ Q.parts then PF B hB else ⊤) hB
      simpa [hB] using this
    have hn_le : nF B hB ≤ n := by
      have := Finset.le_sup (f := fun B ↦ if hB : B ∈ Q.parts then nF B hB else 0) hB
      simpa [hB] using this
    exact mem_prodAlg_refine hP_le hn_le (hSF_sub B hB) (hF_eq B hB)
  choose TF hTF_sub hTF_eq using href_all
  let E : Set (X × UnitIco) := ⋃ B ∈ Q.parts, symmDiff (if hB : B ∈ Q.parts then F B hB else ∅) B
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion Q.parts fun B hB ↦ by
      simp only [dite_eq_left hB]
      exact (prodAlg_measurableSet (hF_alg B hB)).symmDiff (hQ B hB)
  have hE_lt : μ.real E < η := by
    have h1 : μ.real E ≤ ∑ B ∈ Q.parts,
        μ.real (symmDiff (if hB : B ∈ Q.parts then F B hB else ∅) B) :=
      measureReal_biUnion_finset_le Q.parts _
    have h2 : ∑ B ∈ Q.parts,
        μ.real (symmDiff (if hB : B ∈ Q.parts then F B hB else ∅) B) ≤ (Q.parts.card : ℝ) * δ := by
      calc ∑ B ∈ Q.parts, μ.real (symmDiff (if hB : B ∈ Q.parts then F B hB else ∅) B)
          ≤ ∑ _B ∈ Q.parts, δ := Finset.sum_le_sum fun B hB ↦ by
            simp only [dite_eq_left hB]
            exact ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
              (hF_lt B hB)).le.trans_eq (ENNReal.toReal_ofReal hδ_pos.le)
        _ = (Q.parts.card : ℝ) * δ := by simp
    have h3 : (Q.parts.card : ℝ) * δ < min η 1 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [lt_min hη_pos zero_lt_one]
    exact lt_of_le_of_lt (h1.trans h2) (h3.trans_le (min_le_left _ _))
  refine ⟨P, hP_meas, n, ?_⟩
  rw [condPartitionEntropy_eq_sum_fiber_abr hQ hR_meas]
  have hfiber (C : Set (X × UnitIco)) (hC : C ∈ R.parts) :
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ μ.real C * r ≤ μ.real (C ∩ E) ∧
        μ.real C * ∑ B ∈ Q.parts, Real.negMulLog (μ.real (B ∩ C) / μ.real C) ≤
          μ.real C * φ r := by
    by_cases hC0 : μ.real C = 0
    · exact ⟨0, le_rfl, zero_le_one, by simp [hC0, measureReal_nonneg], by simp [hC0]⟩
    have hCpos : 0 < μ.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hC0)
    have hp_nn (B : Set (X × UnitIco)) : 0 ≤ μ.real (B ∩ C) / μ.real C :=
      div_nonneg measureReal_nonneg hCpos.le
    have hp_sum : ∑ B ∈ Q.parts, μ.real (B ∩ C) / μ.real C = 1 := by
      rw [← Finset.sum_div, sum_measureReal_inter_parts_abr hQ (hR_meas C hC), div_self hC0]
    by_cases huniq : ∃ B₀ : Set (X × UnitIco), ∃ hB₀ : B₀ ∈ Q.parts,
        C ∈ TF B₀ hB₀ ∧ ∀ B (hB : B ∈ Q.parts), C ∈ TF B hB → B = B₀
    · obtain ⟨B₀, hB₀, hCT₀, _⟩ := huniq
      let r : ℝ := 1 - μ.real (B₀ ∩ C) / μ.real C
      have hr0 : 0 ≤ r := by
        dsimp only [r]; rw [sub_nonneg, div_le_one hCpos]
        exact measureReal_mono Set.inter_subset_right
      have hr1 : r ≤ 1 := by dsimp only [r]; linarith [hp_nn B₀]
      have hdiff_sub : C \ B₀ ⊆ C ∩ E := fun p ⟨hpC, hpB₀⟩ ↦ by
        refine ⟨hpC, Set.mem_iUnion₂.mpr ⟨B₀, hB₀, ?_⟩⟩
        rw [dite_eq_left hB₀]
        left
        refine ⟨?_, hpB₀⟩
        rw [hTF_eq B₀ hB₀]
        exact Set.mem_iUnion₂.mpr ⟨C, hCT₀, hpC⟩
      have hCr : μ.real C * r ≤ μ.real (C ∩ E) := by
        have hEq : μ.real C * r = μ.real (C \ B₀) := by
          dsimp only [r]
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hC0]
          have hadd := measureReal_inter_add_sdiff (μ := μ) (s := C) (hQ B₀ hB₀)
          rw [Set.inter_comm] at hadd
          linarith
        rw [hEq]
        exact measureReal_mono hdiff_sub
      refine ⟨r, hr0, hr1, hCr, mul_le_mul_of_nonneg_left ?_ hCpos.le⟩
      exact sum_negMulLog_le_binary_of_one_sub Q.parts (fun B _ ↦ hp_nn B) hp_sum hB₀
    · have hCE : C ⊆ E := fun p hpC ↦ by
        obtain ⟨B, hB, hpB⟩ := finpartition_exists_mem Q p
        by_cases hCB : C ∈ TF B hB
        · push Not at huniq
          obtain ⟨B', hB', hCB', hne⟩ := huniq B hB hCB
          refine Set.mem_iUnion₂.mpr ⟨B', hB', ?_⟩
          rw [dite_eq_left hB']
          left
          refine ⟨?_, fun hpB' ↦ Set.disjoint_left.mp (Q.disjoint hB' hB hne) hpB' hpB⟩
          rw [hTF_eq B' hB']
          exact Set.mem_iUnion₂.mpr ⟨C, hCB', hpC⟩
        · refine Set.mem_iUnion₂.mpr ⟨B, hB, ?_⟩
          rw [dite_eq_left hB]
          right
          refine ⟨hpB, fun hpFB ↦ ?_⟩
          rw [hTF_eq B hB] at hpFB
          obtain ⟨C', hC'T, hpC'⟩ := Set.mem_iUnion₂.mp hpFB
          have hEq : C = C' := by
            by_contra hne
            exact Set.disjoint_left.mp (R.disjoint hC (hTF_sub B hB hC'T) hne) hpC hpC'
          exact hCB (hEq ▸ hC'T)
      refine ⟨1, zero_le_one, le_rfl, by rw [mul_one, Set.inter_eq_left.mpr hCE],
        mul_le_mul_of_nonneg_left ?_ hCpos.le⟩
      have hcard := sum_negMulLog_le_card Q.parts (fun B _ ↦ hp_nn B)
      rw [hp_sum, Real.negMulLog_one, zero_add, one_mul] at hcard
      simpa [φ, Real.negMulLog_zero, Real.negMulLog_one] using hcard
  choose r hr0 hr1 hrE hfb using fun C hC ↦ hfiber C hC
  let r' (C : Set (X × UnitIco)) : ℝ := if hC : C ∈ R.parts then r C hC else 0
  have hsum_w : ∑ C ∈ R.parts, μ.real C = 1 := by
    have h1 := sum_measureReal_inter_parts_abr (μ := μ) hR_meas MeasurableSet.univ
    simpa [Set.inter_univ, probReal_univ] using h1
  set rBar : ℝ := ∑ C ∈ R.parts, μ.real C * r' C
  have hrBar0 : 0 ≤ rBar := Finset.sum_nonneg fun C hC ↦
    mul_nonneg measureReal_nonneg (by simp only [r', dite_eq_left hC]; exact hr0 C hC)
  have hrBar_lt : rBar < η := by
    have hle : rBar ≤ μ.real E := by
      calc rBar = ∑ C ∈ R.parts, μ.real C * r' C := rfl
        _ ≤ ∑ C ∈ R.parts, μ.real (C ∩ E) := Finset.sum_le_sum fun C hC ↦ by
            simp only [r', dite_eq_left hC]; exact hrE C hC
        _ = μ.real E := sum_measureReal_inter_parts_abr hR_meas hE_meas
    exact lt_of_le_of_lt hle hE_lt
  have hconc1 := Real.concaveOn_negMulLog.le_map_sum (t := R.parts)
    (w := fun C ↦ μ.real C) (p := fun C ↦ 1 - r' C)
    (fun _ _ ↦ measureReal_nonneg) hsum_w
    (fun C hC ↦ by simp only [Set.mem_Ici, r', dite_eq_left hC]; linarith [hr1 C hC])
  have hconc2 := Real.concaveOn_negMulLog.le_map_sum (t := R.parts)
    (w := fun C ↦ μ.real C) (p := r')
    (fun _ _ ↦ measureReal_nonneg) hsum_w
    (fun C hC ↦ by simp only [Set.mem_Ici, r', dite_eq_left hC]; exact hr0 C hC)
  have hsum_1sub : ∑ C ∈ R.parts, μ.real C * (1 - r' C) = 1 - rBar := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_w, rBar]
  simp only [smul_eq_mul, hsum_1sub] at hconc1 hconc2
  have hle_phi :
      ∑ C ∈ R.parts, μ.real C * ∑ B ∈ Q.parts, Real.negMulLog (μ.real (B ∩ C) / μ.real C) ≤
        φ rBar := by
    calc ∑ C ∈ R.parts, μ.real C * ∑ B ∈ Q.parts, Real.negMulLog (μ.real (B ∩ C) / μ.real C)
        ≤ ∑ C ∈ R.parts, μ.real C * φ (r' C) := Finset.sum_le_sum fun C hC ↦ by
          simp only [r', dite_eq_left hC]; exact hfb C hC
      _ = (∑ C ∈ R.parts, μ.real C * Real.negMulLog (1 - r' C)) +
            (∑ C ∈ R.parts, μ.real C * Real.negMulLog (r' C)) +
            rBar * Real.log (Q.parts.card : ℝ) := by
          simp only [φ, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, rBar]
      _ ≤ φ rBar := by dsimp only [φ]; linarith
  have hphi_lt : φ rBar < ε := by
    have hdist : dist rBar 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hrBar0]; exact hrBar_lt
    have hlt := hη_lt hdist
    rw [hφ0, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self (φ rBar)).trans_lt hlt
  exact hle_phi.trans_lt hphi_lt

end ProductApproximation

end Dynamics
