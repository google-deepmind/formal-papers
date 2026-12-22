module

public import PaperLib.Dynamics.Circle.ExpandingMap
public import Mathlib.Dynamics.Ergodic.AddCircle

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Ergodic Measure Saturation and Almost-Everywhere Orbit Density for Expanding Circle Maps

Haar-measure preservation, $m$-torsion nullity, saturated preimages, forward-image measurability,
measure saturation under iterates, and almost-everywhere orbit density for the expanding circle
multiplication endomorphisms $E_m : \mathbb{S} \to \mathbb{S}$, $z \mapsto m \cdot z$, on
`UnitAddCircle`.

## Main declarations
- `UnitAddCircle.measurableSet_quotient_iff`, `UnitAddCircle.volume_eq_one_of_volume_compl_eq_zero`,
  `UnitAddCircle.finite_nsmul_eq_zero`, `UnitAddCircle.volume_nsmul_eq_zero`: quotient
  measurability, full-measure criterion, and finiteness and Haar-nullity of $m$-torsion points on
  `UnitAddCircle`.
- `Dynamics.measurePreserving_circleMulMap`, `Dynamics.ergodic_circleMulMap`,
  `Dynamics.preimage_circleMulMap_image_eq_iUnion_zsmul`,
  `Dynamics.preimage_circleMulMap_image_eq_iUnion_fin`,
  `Dynamics.measurableSet_image_circleMulMap`,
  `Dynamics.volume_image_circleMulMap_eq_volume_preimage`: Haar-measure preservation, ergodicity,
  saturated preimage unions, measurability of images, and outer-measure preimage equality for
  `circleMulMap m` ($m \ge 1$).
- `Dynamics.tendsto_volume_image_circleMulMap_iterate_eq_one`,
  `Dynamics.tendsto_volume_image_pow_nsmul_eq_one`,
  `Dynamics.not_tendsto_volume_image_circleMulMap_one`,
  `Dynamics.not_tendsto_volume_image_circleMulMap_zero`: measure saturation
  $\lim_{n \to \infty} \mu(E_q^n(A)) = 1$ for positive-measure measurable sets under $q \ge 2$,
  with sharpness counterexamples at $q \le 1$ and active ball witnesses.
- `Dynamics.volume_compl_denseRange_circleMulMap_iterate_eq_zero`,
  `Dynamics.volume_denseRange_circleMulMap_iterate_eq_one`,
  `Dynamics.ae_denseRange_circleMulMap_iterate`,
  `Dynamics.ae_real_denseRange_circleMulMap_iterate`,
  `Dynamics.ae_denseRange_circleMulMap_iterate_iff`,
  `Dynamics.ae_real_denseRange_circleMulMap_iterate_iff`,
  `Dynamics.not_denseRange_circleMulMap_iterate_of_le_one`,
  `Dynamics.not_ae_denseRange_circleMulMap_iterate_of_le_one`,
  `Dynamics.not_ae_real_denseRange_circleMulMap_iterate_of_le_one`,
  `Dynamics.irrational_of_denseRange_circleMulMap_iterate`: almost-everywhere orbit density on
  `UnitAddCircle` and $\mathbb{R}$, sharp $2 \le q$ characterization, explicit counterexamples for
  $q \le 1$, and irrationality of real points with dense expanding orbits.

## References

* Pierre-Alexandre Bazin, Ihor Pylaiev, Fred Tyrrell, *Bounded Exponential Sums with
  Multiplicative Coefficients*, arXiv:2506.12845 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace UnitAddCircle

private lemma volume_univ_eq_one : volume (Set.univ : Set UnitAddCircle) = 1 := by
  rw [AddCircle.measure_univ, ENNReal.ofReal_one]

private lemma volume_singleton_eq_zero (x : UnitAddCircle) :
    volume ({x} : Set UnitAddCircle) = 0 := by
  rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
  simp

private lemma nsmul_coe_div {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    m • (((t / (m : ℝ)) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ t hm0]

private lemma nsmul_coe_int_div_eq_zero {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    m • ((((a : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
  rw [nsmul_coe_div hm (a : ℝ), AddCircle.coe_eq_zero_iff]
  exact ⟨a, by simp⟩

private lemma nsmul_coe_nat_div_eq_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    m • ((((k : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) = 0 := by
  simpa using nsmul_coe_int_div_eq_zero hm (k : ℤ)

private lemma coe_int_div_eq_coe_emod_div {m : ℕ} (hm : 1 ≤ m) (a : ℤ) :
    ((((a : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) =
      ((((((a % (m : ℤ)).toNat : ℕ) : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmod_nonneg : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm_pos.ne'
  set r : ℕ := (a % (m : ℤ)).toNat
  have hr_eq : (r : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hdiv_add : (a : ℤ) = (m : ℤ) * (a / (m : ℤ)) + (r : ℤ) := by
    linarith [Int.mul_ediv_add_emod a (m : ℤ)]
  have ha_real : (a : ℝ) / (m : ℝ) = ((r : ℝ) / (m : ℝ)) + ((a / (m : ℤ) : ℤ) : ℝ) := by
    have hcast : (a : ℝ) = (m : ℝ) * ((a / (m : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
      exact_mod_cast hdiv_add
    rw [hcast, add_div, mul_div_cancel_left₀ _ hm0, add_comm]
  rw [ha_real, UnitAddCircle.coe_add_int]

private lemma nsmul_eq_zero_iff_exists_fin {m : ℕ} (hm : 1 ≤ m) (x : UnitAddCircle) :
    m • x = 0 ↔ ∃ k : Fin m, x = ((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) := by
  constructor
  · induction x using QuotientAddGroup.induction_on with
    | H rx =>
      intro h
      have h0 : ((((m : ℝ) * rx) : ℝ) : UnitAddCircle) = 0 := by
        rwa [← nsmul_eq_mul, AddCircle.coe_nsmul]
      obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h0
      rw [zsmul_one] at ha
      have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrx : rx = (a : ℝ) / (m : ℝ) := (eq_div_iff hm0).mpr (by linarith)
      have hr_lt : (a % (m : ℤ)).toNat < m := by
        have hlt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a hm_pos
        have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm_pos.ne'
        omega
      refine ⟨⟨(a % (m : ℤ)).toNat, hr_lt⟩, ?_⟩
      rw [hrx, coe_int_div_eq_coe_emod_div hm a]
  · rintro ⟨k, rfl⟩
    exact nsmul_coe_nat_div_eq_zero hm k.val

/-- A subset $S \subseteq \mathbb{S}$ is measurable if and only if its preimage under the quotient
projection $\mathbb{R} \to \mathbb{S}$ is measurable in $\mathbb{R}$. -/
theorem measurableSet_quotient_iff (S : Set UnitAddCircle) :
    MeasurableSet (((↑) : ℝ → UnitAddCircle) ⁻¹' S) ↔ MeasurableSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ AddCircle.measurable_mk' h⟩
  let e := AddCircle.measurableEquivIco (1 : ℝ) 0
  have hsub : MeasurableSet (e.symm ⁻¹' S) := measurable_subtypeVal h
  have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by
    ext x
    simp [e]
  rw [← hpre]
  exact e.measurable hsub

/-- If $E \subseteq \mathbb{S}$ has Haar measure $0$, then its preimage in $\mathbb{R}$ under the
quotient projection $\mathbb{R} \to \mathbb{S}$ has Lebesgue measure $0$. -/
theorem volume_preimage_coe_eq_zero {E : Set UnitAddCircle} (hE : volume E = 0) :
    volume (((↑) : ℝ → UnitAddCircle) ⁻¹' E) = 0 := by
  have hcover : (((↑) : ℝ → UnitAddCircle) ⁻¹' E) ⊆
      ⋃ z : ℤ, (((↑) : ℝ → UnitAddCircle) ⁻¹' E) ∩ Ioc (z : ℝ) ((z : ℝ) + 1) := by
    intro x hx
    rw [mem_iUnion]
    refine ⟨⌈x⌉ - 1, hx, ?_⟩
    rw [mem_Ioc]
    push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one x], by linarith [Int.le_ceil x]⟩
  refine measure_mono_null hcover (measure_iUnion_null fun z ↦ ?_)
  let M : Set UnitAddCircle := toMeasurable volume E
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume E
  have hsub : (((↑) : ℝ → UnitAddCircle) ⁻¹' E) ∩ Ioc (z : ℝ) ((z : ℝ) + 1) ⊆
      (((↑) : ℝ → UnitAddCircle) ⁻¹' M) ∩ Ioc (z : ℝ) ((z : ℝ) + 1) :=
    inter_subset_inter_left _ (preimage_mono (subset_toMeasurable volume E))
  refine measure_mono_null hsub ?_
  rw [← AddCircle.add_projection_respects_measure (1 : ℝ) (z : ℝ) hM_meas,
    measure_toMeasurable, hE]

/-- Any subset $S \subseteq \mathbb{S}$ whose complement has Haar measure $0$ has full Haar
measure $1$. -/
theorem volume_eq_one_of_volume_compl_eq_zero {S : Set UnitAddCircle} (hS : volume Sᶜ = 0) :
    volume S = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← volume_univ_eq_one]
    exact measure_mono (subset_univ S)
  · calc (1 : ℝ≥0∞)
        = volume (S ∪ Sᶜ) := by rw [union_compl_self, volume_univ_eq_one]
      _ ≤ volume S + volume Sᶜ := measure_union_le S Sᶜ
      _ = volume S := by rw [hS, add_zero]

/-- For every nonzero $m \in \mathbb{N}$, the $m$-torsion set
$\{x \in \mathbb{S} \mid m \cdot x = 0\}$ is finite. -/
theorem finite_nsmul_eq_zero (m : ℕ) [NeZero m] :
    {x : UnitAddCircle | m • x = 0}.Finite := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hset : {x : UnitAddCircle | m • x = 0} =
      Set.range (fun k : Fin m ↦ ((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle)) := by
    ext x
    simp only [mem_ofPred_eq, mem_range, nsmul_eq_zero_iff_exists_fin hm, eq_comm]
  rw [hset]
  exact Set.finite_range _

/-- For every nonzero $m \in \mathbb{N}$, the $m$-torsion set
$\{x \in \mathbb{S} \mid m \cdot x = 0\}$ has Haar measure $0$. -/
theorem volume_nsmul_eq_zero (m : ℕ) [NeZero m] :
    volume {x : UnitAddCircle | m • x = 0} = 0 := by
  have : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨volume_singleton_eq_zero⟩
  exact (finite_nsmul_eq_zero m).measure_zero volume

/-- For every nonzero $m \in \mathbb{N}$, almost every $x \in \mathbb{S}$ satisfies
$m \cdot x \ne 0$. -/
theorem ae_nsmul_ne_zero (m : ℕ) [NeZero m] :
    ∀ᵐ x : UnitAddCircle, m • x ≠ 0 := by
  rw [ae_iff]
  simpa only [Classical.not_not] using volume_nsmul_eq_zero m

end UnitAddCircle

namespace Dynamics

section MeasurePreservingAndSaturatedPreimages

private lemma vadd_set_eq_preimage (u : UnitAddCircle) (W : Set UnitAddCircle) :
    (u +ᵥ W) = (fun x : UnitAddCircle ↦ -u + x) ⁻¹' W := by
  ext x; simp only [mem_vadd_set, mem_preimage, vadd_eq_add]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨-u + x, hx, by abel⟩⟩

private lemma measurableSet_vadd {u : UnitAddCircle} {W : Set UnitAddCircle}
    (hW : MeasurableSet W) : MeasurableSet (u +ᵥ W) :=
  vadd_set_eq_preimage u W ▸ measurable_const_add (-u) hW

/-- For every $m \ge 1$, the multiplication endomorphism `circleMulMap m` preserves Haar measure on
`UnitAddCircle`. -/
theorem measurePreserving_circleMulMap {m : ℕ} (hm : 1 ≤ m) :
    MeasurePreserving (circleMulMap m) volume volume := by
  have hm_int : (m : ℤ) ≠ 0 := by omega
  rw [circleMulMap_def]
  simpa only [natCast_zsmul] using
    measurePreserving_zsmul (volume : Measure UnitAddCircle) hm_int

/-- For every $q \ge 2$, the expanding endomorphism `circleMulMap q` is ergodic with respect to
Haar measure on `UnitAddCircle`. -/
theorem ergodic_circleMulMap {q : ℕ} (hq : 2 ≤ q) :
    Ergodic (circleMulMap q) volume := by
  rw [circleMulMap_def]
  exact AddCircle.ergodic_nsmul (lt_of_lt_of_le one_lt_two hq)

/-- For $m \ge 1$, two points $x, y \in \mathbb{S}$ satisfy $E_m(x) = E_m(y)$ if and only if
$y = e(a / m) + x$ for some $a \in \mathbb{Z}$. -/
theorem circleMulMap_eq_circleMulMap_iff_exists_int {m : ℕ} (hm : 1 ≤ m)
    (x y : UnitAddCircle) :
    circleMulMap m x = circleMulMap m y ↔
      ∃ a : ℤ, y = ((((a : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) + x := by
  constructor
  · induction x using QuotientAddGroup.induction_on with
    | H rx =>
      induction y using QuotientAddGroup.induction_on with
      | H ry =>
        intro h
        have h0 : ((((m : ℝ) * ry - (m : ℝ) * rx) : ℝ) : UnitAddCircle) = 0 := by
          rw [AddCircle.coe_sub, ← circleMulMap_coe, ← circleMulMap_coe, h, sub_self]
        obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h0
        rw [zsmul_one] at ha
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine ⟨a, ?_⟩
        rw [← AddCircle.coe_add]
        congr 1
        have hdiv : (a : ℝ) / (m : ℝ) = ry - rx := (div_eq_iff hm0).mpr (by linarith)
        linarith
  · rintro ⟨a, rfl⟩
    rw [circleMulMap_add,
      (circleMulMap_apply m _).trans (UnitAddCircle.nsmul_coe_int_div_eq_zero hm a), zero_add]

/-- For $m \ge 1$, two points $x, y \in \mathbb{S}$ satisfy $E_m(x) = E_m(y)$ if and only if
$y = e(k / m) + x$ for some $k \in \mathrm{Fin}\, m$. -/
theorem circleMulMap_eq_circleMulMap_iff_exists_fin {m : ℕ} (hm : 1 ≤ m)
    (x y : UnitAddCircle) :
    circleMulMap m x = circleMulMap m y ↔
      ∃ k : Fin m, y = ((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) + x := by
  rw [circleMulMap_eq_circleMulMap_iff_exists_int hm]
  constructor
  · rintro ⟨a, rfl⟩
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    have hnn : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hm_pos.ne'
    have hlt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a hm_pos
    refine ⟨⟨(a % (m : ℤ)).toNat, by omega⟩, ?_⟩
    rw [UnitAddCircle.coe_int_div_eq_coe_emod_div hm a]
  · rintro ⟨k, rfl⟩
    exact ⟨(k.val : ℤ), by simp⟩

/-- For $m \ge 1$ and $A \subseteq \mathbb{S}$, the saturated preimage $E_m^{-1}(E_m(A))$ equals
the union $\bigcup_{a \in \mathbb{Z}} (e(a / m) + A)$. -/
theorem preimage_circleMulMap_image_eq_iUnion_zsmul {m : ℕ} (hm : 1 ≤ m)
    (A : Set UnitAddCircle) :
    circleMulMap m ⁻¹' (circleMulMap m '' A) =
      ⋃ a : ℤ, (((((a : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) +ᵥ A) := by
  ext y; simp only [mem_preimage, mem_image, mem_iUnion, mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨a, x, hx, hy⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (circleMulMap_eq_circleMulMap_iff_exists_int hm x y).mp hxy
    exact ⟨a, x, hx, rfl⟩
  · exact ⟨x, hx, (circleMulMap_eq_circleMulMap_iff_exists_int hm x y).mpr ⟨a, hy.symm⟩⟩

/-- For $m \ge 1$ and $A \subseteq \mathbb{S}$, the saturated preimage $E_m^{-1}(E_m(A))$ equals
the finite union $\bigcup_{k : \mathrm{Fin}\, m} (e(k / m) + A)$. -/
theorem preimage_circleMulMap_image_eq_iUnion_fin {m : ℕ} (hm : 1 ≤ m)
    (A : Set UnitAddCircle) :
    circleMulMap m ⁻¹' (circleMulMap m '' A) =
      ⋃ k : Fin m, (((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) +ᵥ A) := by
  ext y; simp only [mem_preimage, mem_image, mem_iUnion, mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨k, x, hx, hy⟩ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (circleMulMap_eq_circleMulMap_iff_exists_fin hm x y).mp hxy
    exact ⟨k, x, hx, rfl⟩
  · exact ⟨x, hx, (circleMulMap_eq_circleMulMap_iff_exists_fin hm x y).mpr ⟨k, hy.symm⟩⟩

/-- If $W \subseteq \mathbb{S}$ is measurable and $m \ge 1$, then its forward image
`circleMulMap m '' W` is measurable in `UnitAddCircle`. -/
theorem measurableSet_image_circleMulMap {m : ℕ} (hm : 1 ≤ m)
    {W : Set UnitAddCircle} (hW : MeasurableSet W) :
    MeasurableSet (circleMulMap m '' W) := by
  rw [← UnitAddCircle.measurableSet_quotient_iff]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' (circleMulMap m '' W) =
      (fun t : ℝ ↦ (((t / (m : ℝ)) : ℝ) : UnitAddCircle)) ⁻¹'
        (circleMulMap m ⁻¹' (circleMulMap m '' W)) := by
    ext t; simp only [mem_preimage, circleMulMap_apply, UnitAddCircle.nsmul_coe_div hm t]
  rw [hpre, preimage_circleMulMap_image_eq_iUnion_zsmul hm W]
  exact (AddCircle.measurable_mk'.comp (measurable_id.div_const (m : ℝ)))
    (MeasurableSet.iUnion fun _ ↦ measurableSet_vadd hW)

private lemma preimage_circleMulMap_image_iInter_eq_self {m : ℕ} (hm : 1 ≤ m)
    (W : Set UnitAddCircle) :
    let W₀ : Set UnitAddCircle :=
      ⋂ k : Fin m, (fun x ↦ ((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) + x) ⁻¹' W
    circleMulMap m ⁻¹' (circleMulMap m '' W₀) = W₀ := by
  intro W₀
  refine Subset.antisymm (fun y ⟨x, hx, hxy⟩ ↦ mem_iInter.mpr fun k ↦ ?_)
    (fun x hx ↦ ⟨x, hx, rfl⟩)
  obtain ⟨j, hj⟩ := (circleMulMap_eq_circleMulMap_iff_exists_fin hm x
    (((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) + y)).mp (by
    rw [circleMulMap_add,
      (circleMulMap_apply m _).trans (UnitAddCircle.nsmul_coe_nat_div_eq_zero hm k.val), zero_add]
    exact hxy)
  rw [mem_preimage, hj]; exact mem_iInter.mp hx j

/-- For every $m \ge 1$ and every (not necessarily measurable) subset $S \subseteq \mathbb{S}$,
the preimage `circleMulMap m ⁻¹' S` has the same outer Haar measure as $S$. -/
theorem volume_preimage_circleMulMap {m : ℕ} (hm : 1 ≤ m) (S : Set UnitAddCircle) :
    volume (circleMulMap m ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving (circleMulMap m) volume volume := measurePreserving_circleMulMap hm
  refine le_antisymm ?_ ?_
  · calc volume (circleMulMap m ⁻¹' S)
        ≤ volume (circleMulMap m ⁻¹' toMeasurable volume S) :=
          measure_mono (preimage_mono (subset_toMeasurable volume S))
      _ = volume (toMeasurable volume S) :=
          hmp.measure_preimage (measurableSet_toMeasurable volume S).nullMeasurableSet
      _ = volume S := measure_toMeasurable S
  · let W : Set UnitAddCircle := toMeasurable volume (circleMulMap m ⁻¹' S)
    let W₀ : Set UnitAddCircle :=
      ⋂ k : Fin m, (fun x ↦ ((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) + x) ⁻¹' W
    have hW₀_meas : MeasurableSet W₀ :=
      MeasurableSet.iInter fun _ ↦ measurable_const_add _ (measurableSet_toMeasurable _ _)
    have hW₀_sub_W : W₀ ⊆ W := fun x hx ↦ by simpa using mem_iInter.mp hx ⟨0, hm⟩
    have hpre_sub : circleMulMap m ⁻¹' S ⊆ W₀ := fun x hx ↦ mem_iInter.mpr fun k ↦ by
      apply subset_toMeasurable volume (circleMulMap m ⁻¹' S)
      change circleMulMap m (((((k.val : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) + x) ∈ S
      rw [circleMulMap_add,
        (circleMulMap_apply m _).trans (UnitAddCircle.nsmul_coe_nat_div_eq_zero hm k.val), zero_add]
      exact hx
    have hS_sub : S ⊆ circleMulMap m '' W₀ := fun y hy ↦ by
      obtain ⟨x, rfl⟩ := surjective_circleMulMap hm y
      exact ⟨x, hpre_sub hy, rfl⟩
    have hmW₀_meas : MeasurableSet (circleMulMap m '' W₀) :=
      measurableSet_image_circleMulMap hm hW₀_meas
    calc volume S
        ≤ volume (circleMulMap m '' W₀) := measure_mono hS_sub
      _ = volume (circleMulMap m ⁻¹' (circleMulMap m '' W₀)) :=
          (hmp.measure_preimage hmW₀_meas.nullMeasurableSet).symm
      _ = volume W₀ := by rw [preimage_circleMulMap_image_iInter_eq_self hm W]
      _ ≤ volume W := measure_mono hW₀_sub_W
      _ = volume (circleMulMap m ⁻¹' S) := measure_toMeasurable (circleMulMap m ⁻¹' S)

/-- For every $m \ge 1$ and every subset $A \subseteq \mathbb{S}$, the Haar measure of the image
$E_m(A)$ equals the Haar measure of its saturated preimage $E_m^{-1}(E_m(A))$. -/
theorem volume_image_circleMulMap_eq_volume_preimage {m : ℕ} (hm : 1 ≤ m)
    (A : Set UnitAddCircle) :
    volume (circleMulMap m '' A) = volume (circleMulMap m ⁻¹' (circleMulMap m '' A)) :=
  (volume_preimage_circleMulMap hm (circleMulMap m '' A)).symm

end MeasurePreservingAndSaturatedPreimages

section MeasureSaturation

private lemma monotone_preimage_circleMulMap_iterate {q : ℕ} (hq : 1 ≤ q)
    (A : Set UnitAddCircle) :
    Monotone (fun n : ℕ ↦ (circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hqn : 1 ≤ q ^ n := Nat.one_le_pow n q hq
  have hqn1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q hq
  simp only [circleMulMap_iterate]
  rw [preimage_circleMulMap_image_eq_iUnion_zsmul hqn A,
    preimage_circleMulMap_image_eq_iUnion_zsmul hqn1 A]
  intro y hy
  rw [mem_iUnion] at hy ⊢
  rcases hy with ⟨a, ha⟩
  refine ⟨a * (q : ℤ), ?_⟩
  have hdiv : ((a * (q : ℤ) : ℤ) : ℝ) / ((q ^ (n + 1) : ℕ) : ℝ) =
      (a : ℝ) / ((q ^ n : ℕ) : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [pow_succ, mul_div_mul_right _ _ hq0]
  simpa only [hdiv] using ha

private lemma vadd_iUnion_preimage_circleMulMap_iterate_eq_self {q : ℕ} (hq : 1 ≤ q)
    (A : Set UnitAddCircle) (j : ℕ) :
    ((((1 / ((q : ℝ) ^ j)) : ℝ) : UnitAddCircle) +ᵥ
      ⋃ n : ℕ, (circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A)) =
      ⋃ n : ℕ, (circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A) := by
  let u : UnitAddCircle := (((1 / ((q : ℝ) ^ j)) : ℝ) : UnitAddCircle)
  let C : ℕ → Set UnitAddCircle :=
    fun n ↦ (circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A)
  have hsub : ∀ z : UnitAddCircle,
      (∃ b : ℤ, z = ((((b : ℝ) / ((q : ℝ) ^ j)) : ℝ) : UnitAddCircle)) →
      z +ᵥ (⋃ n : ℕ, C n) ⊆ ⋃ n : ℕ, C n := by
    rintro z ⟨b, rfl⟩ y ⟨x, hx, rfl⟩
    rw [mem_iUnion] at hx ⊢
    rcases hx with ⟨n, hxn⟩
    refine ⟨n + j, ?_⟩
    have hqn : 1 ≤ q ^ n := Nat.one_le_pow n q hq
    have hqnj : 1 ≤ q ^ (n + j) := Nat.one_le_pow (n + j) q hq
    have hCn : C n =
        ⋃ a : ℤ, (((((a : ℝ) / ((q ^ n : ℕ) : ℝ)) : ℝ) : UnitAddCircle) +ᵥ A) := by
      simp only [C, circleMulMap_iterate]
      exact preimage_circleMulMap_image_eq_iUnion_zsmul hqn A
    have hCnj : C (n + j) =
        ⋃ a : ℤ, (((((a : ℝ) / ((q ^ (n + j) : ℕ) : ℝ)) : ℝ) : UnitAddCircle) +ᵥ A) := by
      simp only [C, circleMulMap_iterate]
      exact preimage_circleMulMap_image_eq_iUnion_zsmul hqnj A
    rw [hCn, mem_iUnion] at hxn
    rcases hxn with ⟨a, w, hw, rfl⟩
    rw [hCnj, mem_iUnion]
    refine ⟨b * (q : ℤ) ^ n + a * (q : ℤ) ^ j, w, hw, ?_⟩
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((b * (q : ℤ) ^ n + a * (q : ℤ) ^ j : ℤ) : ℝ) / ((q ^ (n + j) : ℕ) : ℝ) =
        (b : ℝ) / ((q : ℝ) ^ j) + (a : ℝ) / ((q ^ n : ℕ) : ℝ) := by
      have hqn0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq0
      have hqj0 : (q : ℝ) ^ j ≠ 0 := pow_ne_zero j hq0
      push_cast
      rw [pow_add]
      field_simp
    dsimp only
    rw [hdiv, AddCircle.coe_add, add_vadd]
  refine Subset.antisymm (hsub u ⟨1, by simp [u]⟩) (fun y hy ↦ ?_)
  have hneg : -u = ((((-1 : ℤ) : ℝ) / ((q : ℝ) ^ j)) : ℝ) := by
    rw [← AddCircle.coe_neg]
    congr 1
    ring
  have hmem := hsub (-u) ⟨-1, hneg⟩ ⟨y, hy, rfl⟩
  simpa only [vadd_vadd, add_neg_cancel, zero_vadd] using vadd_mem_vadd_set (a := u) hmem

private lemma volume_iUnion_preimage_circleMulMap_iterate_eq_one {q : ℕ} (hq : 2 ≤ q)
    {A : Set UnitAddCircle} (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) :
    volume (⋃ n : ℕ, (circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A)) = 1 := by
  have hq1 : 1 < q := lt_of_lt_of_le one_lt_two hq
  let C : Set UnitAddCircle :=
    ⋃ n : ℕ, (circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A)
  have hC_meas : MeasurableSet C := by
    refine MeasurableSet.iUnion fun n ↦ ?_
    rw [circleMulMap_iterate, preimage_circleMulMap_image_eq_iUnion_fin (Nat.one_le_pow n q hq1.le)]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_vadd hA_meas
  let u : ℕ → UnitAddCircle := fun j ↦ (((1 / ↑(q ^ j) * 1) : ℝ) : UnitAddCircle)
  have hu_order : ∀ j : ℕ, addOrderOf (u j) = q ^ j := fun j ↦ by
    have h := AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := 1)
      (pow_pos (zero_lt_one.trans hq1) j) (Nat.gcd_one_left _)
    simpa [u] using h
  have hu_inv : ∀ j : ℕ, (u j +ᵥ C : Set UnitAddCircle) =ᵐ[volume] C := fun j ↦ by
    have hC : u j +ᵥ C = C := by
      simpa only [u, Nat.cast_pow, mul_one] using
        vadd_iUnion_preimage_circleMulMap_iterate_eq_self hq1.le A j
    rw [hC]
  have hu_tendsto : Tendsto (addOrderOf ∘ u) atTop atTop := by
    change Tendsto (fun j : ℕ ↦ addOrderOf (u j)) atTop atTop
    simp_rw [hu_order]
    exact tendsto_pow_atTop_atTop_of_one_lt hq1
  have hA_sub_C : A ⊆ C := fun x hx ↦ mem_iUnion.mpr ⟨0, x, hx, rfl⟩
  have hC_pos : 0 < volume C := hA_pos.trans_le (measure_mono hA_sub_C)
  rcases AddCircle.ae_empty_or_univ_of_forall_vadd_ae_eq_self
      hC_meas.nullMeasurableSet hu_inv hu_tendsto with hemp | huniv
  · rw [ae_eq_empty] at hemp
    exact (hC_pos.ne' hemp).elim
  · rw [ae_eq_univ_iff_measure_eq hC_meas.nullMeasurableSet,
      AddCircle.measure_univ, ENNReal.ofReal_one] at huniv
    exact huniv

/-- For every integer $q \ge 2$ and every measurable subset $A \subseteq \mathbb{S}$ of positive
Haar measure, the Haar measure of the iterates $E_q^n(A)$ converges to $1$ as $n \to \infty$. -/
theorem tendsto_volume_image_circleMulMap_iterate_eq_one {q : ℕ} (hq : 2 ≤ q)
    {A : Set UnitAddCircle} (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) :
    Tendsto (fun n : ℕ ↦ volume ((circleMulMap q)^[n] '' A)) atTop (𝓝 1) := by
  have hq1 : 1 ≤ q := le_trans (by decide) hq
  have hrew : (fun n : ℕ ↦ volume ((circleMulMap q)^[n] '' A)) =
      fun n : ℕ ↦ volume ((circleMulMap q)^[n] ⁻¹' ((circleMulMap q)^[n] '' A)) := by
    ext n
    rw [circleMulMap_iterate]
    exact volume_image_circleMulMap_eq_volume_preimage (Nat.one_le_pow n q hq1) A
  rw [hrew, ← volume_iUnion_preimage_circleMulMap_iterate_eq_one hq hA_meas hA_pos]
  exact tendsto_measure_iUnion_atTop (monotone_preimage_circleMulMap_iterate hq1 A)

/-- For every integer $q \ge 2$ and every measurable subset $A \subseteq \mathbb{S}$ of positive
Haar measure, the Haar measure of $\{q^n \cdot x \mid x \in A\}$ converges to $1$ as
$n \to \infty$. -/
theorem tendsto_volume_image_pow_nsmul_eq_one {q : ℕ} (hq : 2 ≤ q)
    {A : Set UnitAddCircle} (hA_meas : MeasurableSet A) (hA_pos : 0 < volume A) :
    Tendsto (fun n : ℕ ↦ volume ((fun x : UnitAddCircle ↦ (q ^ n) • x) '' A)) atTop (𝓝 1) := by
  have hrew : (fun n : ℕ ↦ volume ((fun x : UnitAddCircle ↦ (q ^ n) • x) '' A)) =
      fun n : ℕ ↦ volume ((circleMulMap q)^[n] '' A) := by
    ext n
    rw [circleMulMap_iterate, circleMulMap_def]
  rw [hrew]
  exact tendsto_volume_image_circleMulMap_iterate_eq_one hq hA_meas hA_pos

/-- Sharpness at $q = 1$: if $A \subseteq \mathbb{S}$ satisfies $\mu(A) < 1$, then
$\mu(E_1^n(A)) = \mu(A)$ does not converge to $1$. -/
theorem not_tendsto_volume_image_circleMulMap_one {A : Set UnitAddCircle}
    (hA_lt : volume A < 1) :
    ¬ Tendsto (fun n : ℕ ↦ volume ((circleMulMap 1)^[n] '' A)) atTop (𝓝 1) := by
  have hconst : (fun n : ℕ ↦ volume ((circleMulMap 1)^[n] '' A)) = fun _ ↦ volume A := by
    ext n
    have hid : (circleMulMap 1)^[n] = id := by
      ext z
      rw [circleMulMap_iterate, one_pow, circleMulMap_one_left, id_eq]
    rw [hid, image_id]
  rw [hconst, tendsto_const_nhds_iff]
  exact hA_lt.ne

/-- Sharpness at $q = 0$: for every subset $A \subseteq \mathbb{S}$, $\mu(E_0^n(A)) = 0$ for all
$n \ge 1$, so $\mu(E_0^n(A))$ does not converge to $1$. -/
theorem not_tendsto_volume_image_circleMulMap_zero (A : Set UnitAddCircle) :
    ¬ Tendsto (fun n : ℕ ↦ volume ((circleMulMap 0)^[n] '' A)) atTop (𝓝 1) := by
  intro ht
  have hev : ∀ᶠ n : ℕ in atTop, volume ((circleMulMap 0)^[n] '' A) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : (circleMulMap 0)^[n] '' A ⊆ ({0} : Set UnitAddCircle) := by
      rintro _ ⟨x, _, rfl⟩
      rw [circleMulMap_iterate, zero_pow (by omega), circleMulMap_zero_left]
      exact mem_singleton 0
    exact measure_mono_null hsub (UnitAddCircle.volume_singleton_eq_zero 0)
  have h01 : (0 : ℝ≥0∞) = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)) ht
  exact zero_ne_one h01

private lemma volume_ball_zero_quarter :
    volume (Metric.ball (0 : UnitAddCircle) (1 / 4)) = ENNReal.ofReal (1 / 2) := by
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]
  norm_num

/-- Non-vacuity witness for measure saturation: the open ball $B(0, 1/4) \subseteq \mathbb{S}$
has Haar measure $1/2 \in (0, 1)$, and its iterates under $E_2$ saturate $\mathbb{S}$ in measure. -/
theorem tendsto_volume_image_circleMulMap_two_ball_quarter :
    Tendsto (fun n : ℕ ↦ volume ((circleMulMap 2)^[n] '' Metric.ball (0 : UnitAddCircle) (1 / 4)))
      atTop (𝓝 1) := by
  refine tendsto_volume_image_circleMulMap_iterate_eq_one (le_refl 2) measurableSet_ball ?_
  rw [volume_ball_zero_quarter]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- Concrete sharpness witness at $q = 1$: the positive-measure open ball
$B(0, 1/4) \subseteq \mathbb{S}$ fails measure saturation under `circleMulMap 1`. -/
theorem not_tendsto_volume_image_circleMulMap_one_ball_quarter :
    ¬ Tendsto
      (fun n : ℕ ↦ volume ((circleMulMap 1)^[n] '' Metric.ball (0 : UnitAddCircle) (1 / 4)))
      atTop (𝓝 1) := by
  refine not_tendsto_volume_image_circleMulMap_one ?_
  rw [volume_ball_zero_quarter, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

end MeasureSaturation

section AlmostEverywhereOrbitDensity

/-- If $q \ge 2$ and $U \subseteq \mathbb{S}$ is a nonempty open set, then the set of points
$\alpha \in \mathbb{S}$ whose forward orbit under `circleMulMap q` avoids $U$ has Haar measure
$0$. -/
theorem volume_forall_circleMulMap_iterate_notMem_eq_zero {q : ℕ} (hq : 2 ≤ q)
    {U : Set UnitAddCircle} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    volume {α : UnitAddCircle | ∀ k : ℕ, (circleMulMap q)^[k] α ∉ U} = 0 := by
  let E : Set UnitAddCircle := {α : UnitAddCircle | ∀ k : ℕ, (circleMulMap q)^[k] α ∉ U}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ k : ℕ, (circleMulMap q)^[k] ⁻¹' Uᶜ := by
      ext α
      simp [E]
    rw [hE_eq]
    refine MeasurableSet.iInter fun k ↦ ?_
    rw [circleMulMap_iterate]
    exact (continuous_circleMulMap (q ^ k)).measurable hU_open.measurableSet.compl
  by_contra hE_ne
  have hE_pos : 0 < volume E := pos_iff_ne_zero.mpr hE_ne
  have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hcompl_lt : volume Uᶜ < 1 := by
    rw [measure_compl hU_open.measurableSet (measure_ne_top volume U),
      AddCircle.measure_univ, ENNReal.ofReal_one]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hU_pos.ne'
  have hsub : ∀ k : ℕ, ((circleMulMap q)^[k] '' E) ⊆ Uᶜ := by
    rintro k _ ⟨α, hα, rfl⟩
    exact hα k
  have hle : ∀ k : ℕ, volume ((circleMulMap q)^[k] '' E) ≤ volume Uᶜ :=
    fun k ↦ measure_mono (hsub k)
  have htend := tendsto_volume_image_circleMulMap_iterate_eq_one hq hE_meas hE_pos
  have h1_le : (1 : ℝ≥0∞) ≤ volume Uᶜ :=
    le_of_tendsto htend (Eventually.of_forall hle)
  exact hcompl_lt.not_ge h1_le

/-- For every integer $q \ge 2$, the set of $\alpha \in \mathbb{S}$ whose forward orbit under
`circleMulMap q` is not dense in $\mathbb{S}$ has Haar measure $0$. -/
theorem volume_compl_denseRange_circleMulMap_iterate_eq_zero {q : ℕ} (hq : 2 ≤ q) :
    volume {α : UnitAddCircle | ¬ DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α)} = 0 := by
  let B := countableBasis UnitAddCircle
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis UnitAddCircle
  have hsub : {α : UnitAddCircle | ¬ DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α)} ⊆
      ⋃ u : B, {α : UnitAddCircle | ∀ k : ℕ, (circleMulMap q)^[k] α ∉ u.val} := by
    intro α hα
    rw [mem_ofPred_eq, DenseRange, hB_basis.dense_iff] at hα
    push Not at hα
    rcases hα with ⟨u, huB, _, hu_disj⟩
    rw [mem_iUnion]
    refine ⟨⟨u, huB⟩, fun k hk ↦ ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mp hu_disj ((circleMulMap q)^[k] α) ⟨hk, ⟨k, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun u ↦ ?_)
  exact volume_forall_circleMulMap_iterate_notMem_eq_zero hq
    (isOpen_of_mem_countableBasis u.property) (nonempty_of_mem_countableBasis u.property)

/-- For every integer $q \ge 2$, the set of $\alpha \in \mathbb{S}$ whose forward orbit under
`circleMulMap q` is dense in $\mathbb{S}$ has full Haar measure $1$. -/
theorem volume_denseRange_circleMulMap_iterate_eq_one {q : ℕ} (hq : 2 ≤ q) :
    volume {α : UnitAddCircle | DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α)} = 1 :=
  UnitAddCircle.volume_eq_one_of_volume_compl_eq_zero
    (volume_compl_denseRange_circleMulMap_iterate_eq_zero hq)

/-- For every integer $q \ge 2$, almost every $\alpha \in \mathbb{S}$ has a dense forward orbit
under `circleMulMap q`. -/
theorem ae_denseRange_circleMulMap_iterate {q : ℕ} (hq : 2 ≤ q) :
    ∀ᵐ α : UnitAddCircle, DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α) := by
  rw [ae_iff]
  exact volume_compl_denseRange_circleMulMap_iterate_eq_zero hq

/-- For every integer $q \ge 2$, Lebesgue-almost every $\alpha \in \mathbb{R}$ projects to a point
in $\mathbb{S}$ with a dense forward orbit under `circleMulMap q`. -/
theorem ae_real_denseRange_circleMulMap_iterate {q : ℕ} (hq : 2 ≤ q) :
    ∀ᵐ α : ℝ, DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] (α : UnitAddCircle)) := by
  rw [ae_iff]
  exact UnitAddCircle.volume_preimage_coe_eq_zero
    (volume_compl_denseRange_circleMulMap_iterate_eq_zero hq)

private lemma infinite_univ_unitAddCircle : (Set.univ : Set UnitAddCircle).Infinite :=
  ((Set.Ico_infinite (by norm_num : (0 : ℝ) < 0 + 1)).image (UnitAddCircle.injOn_coe_Ico 0)).mono
    (subset_univ _)

/-- Counterexample for $q \le 1$: for every $\alpha \in \mathbb{S}$, the forward orbit of $\alpha$
under `circleMulMap q` is contained in $\{0, \alpha\}$ and is never dense in $\mathbb{S}$. -/
theorem not_denseRange_circleMulMap_iterate_of_le_one {q : ℕ} (hq : q ≤ 1)
    (α : UnitAddCircle) :
    ¬ DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α) := by
  intro hd
  have hsub : Set.range (fun k : ℕ ↦ (circleMulMap q)^[k] α) ⊆
      ({0, α} : Set UnitAddCircle) := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [circleMulMap_iterate]
    interval_cases q
    · rcases k with _ | k
      · simp
      · simp [zero_pow (Nat.succ_ne_zero k)]
    · simp
  have hfin : ({0, α} : Set UnitAddCircle).Finite := Set.toFinite _
  have huniv : (Set.univ : Set UnitAddCircle) ⊆ ({0, α} : Set UnitAddCircle) := by
    rw [← hd.closure_eq]
    exact hfin.isClosed.closure_subset_iff.mpr hsub
  exact infinite_univ_unitAddCircle (hfin.subset huniv)

/-- Counterexample on `UnitAddCircle` for $q \le 1$: it is false that almost every
$\alpha \in \mathbb{S}$ has a dense forward orbit under `circleMulMap q`. -/
theorem not_ae_denseRange_circleMulMap_iterate_of_le_one {q : ℕ} (hq : q ≤ 1) :
    ¬ (∀ᵐ α : UnitAddCircle, DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α)) := by
  intro h
  have hfalse : ∀ᵐ _ : UnitAddCircle, False :=
    h.mono fun α hα ↦ not_denseRange_circleMulMap_iterate_of_le_one hq α hα
  rw [ae_iff] at hfalse
  simp [AddCircle.measure_univ] at hfalse

/-- Counterexample on $\mathbb{R}$ for $q \le 1$: it is false that Lebesgue-almost every
$\alpha \in \mathbb{R}$ projects to a point with a dense forward orbit under `circleMulMap q`. -/
theorem not_ae_real_denseRange_circleMulMap_iterate_of_le_one {q : ℕ} (hq : q ≤ 1) :
    ¬ (∀ᵐ α : ℝ, DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] (α : UnitAddCircle))) := by
  intro h
  have hfalse : ∀ᵐ _ : ℝ, False :=
    h.mono fun α hα ↦ not_denseRange_circleMulMap_iterate_of_le_one hq (α : UnitAddCircle) hα
  rw [ae_iff] at hfalse
  simp at hfalse

/-- Sharp characterization on `UnitAddCircle`: almost every $\alpha \in \mathbb{S}$ has a dense
forward orbit under `circleMulMap q` if and only if $q \ge 2$. -/
theorem ae_denseRange_circleMulMap_iterate_iff {q : ℕ} :
    (∀ᵐ α : UnitAddCircle, DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] α)) ↔ 2 ≤ q := by
  refine ⟨fun h ↦ ?_, ae_denseRange_circleMulMap_iterate⟩
  by_contra hlt
  exact not_ae_denseRange_circleMulMap_iterate_of_le_one (by omega) h

/-- Sharp characterization on $\mathbb{R}$: Lebesgue-almost every $\alpha \in \mathbb{R}$ projects
to a point with a dense forward orbit under `circleMulMap q` if and only if $q \ge 2$. -/
theorem ae_real_denseRange_circleMulMap_iterate_iff {q : ℕ} :
    (∀ᵐ α : ℝ, DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] (α : UnitAddCircle))) ↔ 2 ≤ q := by
  refine ⟨fun h ↦ ?_, ae_real_denseRange_circleMulMap_iterate⟩
  by_contra hlt
  exact not_ae_real_denseRange_circleMulMap_iterate_of_le_one (by omega) h

/-- Any real number $\alpha \in \mathbb{R}$ whose projection to `UnitAddCircle` has a dense forward
orbit under `circleMulMap q` is irrational. -/
theorem irrational_of_denseRange_circleMulMap_iterate {q : ℕ} {α : ℝ}
    (hd : DenseRange (fun k : ℕ ↦ (circleMulMap q)^[k] (α : UnitAddCircle))) :
    Irrational α := by
  rintro ⟨r, rfl⟩
  have hne : NeZero r.den := ⟨r.pos.ne'⟩
  have hden_mul : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    exact_mod_cast (mul_comm (r.den : ℚ) r).trans r.mul_den_eq_num
  have hden_coe : r.den • ((r : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hden_mul, AddCircle.coe_eq_zero_iff]
    exact ⟨r.num, by simp⟩
  have hsub : Set.range (fun k : ℕ ↦ (circleMulMap q)^[k] ((r : ℝ) : UnitAddCircle)) ⊆
      {x : UnitAddCircle | r.den • x = 0} := by
    rintro _ ⟨k, rfl⟩
    rw [mem_ofPred_eq]
    dsimp only
    rw [circleMulMap_iterate, circleMulMap_apply, smul_comm, hden_coe, smul_zero]
  have hfin : {x : UnitAddCircle | r.den • x = 0}.Finite :=
    UnitAddCircle.finite_nsmul_eq_zero r.den
  have huniv : (Set.univ : Set UnitAddCircle) ⊆ {x : UnitAddCircle | r.den • x = 0} := by
    rw [← hd.closure_eq]
    exact hfin.isClosed.closure_subset_iff.mpr hsub
  exact infinite_univ_unitAddCircle (hfin.subset huniv)

end AlmostEverywhereOrbitDensity

end Dynamics
