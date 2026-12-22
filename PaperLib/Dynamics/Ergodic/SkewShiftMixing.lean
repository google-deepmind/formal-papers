module

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import Mathlib.Probability.ProductMeasure

import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Escaping-Coordinate Bernoulli Shifts, Skew-Product Mixing, and Monotone Invariants

This module develops general ergodic and strong-mixing criteria for coordinate-reindexing shifts,
skew-product shifts driven by an additive cocycle, and monotone-subinvariant observables:

1. **Escaping-coordinate Bernoulli shifts on `ι → α`**:
   `MeasureTheory.coordShift` reindexes a configuration `f : ι → α` along a map `φ : ι → ι`.
   Whenever `φ` is injective, `coordShift φ` preserves the homogeneous infinite product probability
   measure `Measure.infinitePi fun _ : ι ↦ ρ`
   (`MeasureTheory.measurePreserving_coordShift_infinitePi`), and if iterates of `φ` eventually
   separate every pair of finite index sets, then `coordShift φ` is strongly mixing and ergodic
   (`MeasureTheory.isStronglyMixing_coordShift_infinitePi`,
   `MeasureTheory.ergodic_coordShift_infinitePi`). As an immediate specialization, translation by
   any element of infinite additive order in an `AddCancelMonoid` yields a strongly mixing Bernoulli
   shift (`MeasureTheory.isStronglyMixing_coordShift_add_infinitePi`), covering `ℤ` shifts and
   diagonal `ℤ × ℤ` shifts uniformly.
2. **Skew-product shifts over an additive monoid or group `G`**:
   Given a base map `T₀ : Ω → Ω` and displacement observable `D : Ω → G`,
   `MeasureTheory.skewShift T₀ D` acts on `(G → α) × Ω` by
   `(η, ω) ↦ (fun x ↦ η (x + D ω), T₀ ω)`, with iterates governed by the additive cocycle
   `MeasureTheory.skewCocycle T₀ D`. When `G` is countable with measurable singletons,
   `skewShift T₀ D` is measurable (`MeasureTheory.measurable_skewShift`) and preserves any product
   measure `μ.prod ν` whose fiber law `μ` is `G`-shift-invariant and whose base law `ν` is
   `T₀`-invariant (`MeasureTheory.measurePreserving_skewShift`). When `μ` is an i.i.d. product
   probability measure, `T₀` is strongly mixing on `(Ω, ν)`, and the cocycle escapes every pair of
   finite subsets of `G` in probability (or almost surely), `skewShift T₀ D` is strongly mixing and
   ergodic (`MeasureTheory.isStronglyMixing_skewShift_infinitePi`,
   `MeasureTheory.isStronglyMixing_skewShift_infinitePi_of_ae_disjoint`,
   `MeasureTheory.ergodic_skewShift_infinitePi`).
3. **Ergodic monotone-subinvariant constancy**:
   For any measure-preserving map `T` and integrable real observable `f` with `f ≤ᵐ[μ] f ∘ T`, one
   has `f =ᵐ[μ] f ∘ T` (`MeasureTheory.MeasurePreserving.ae_eq_comp_of_ae_le`), and if `T` is
   ergodic then `f` is almost everywhere constant (`MeasureTheory.Ergodic.ae_eq_const_of_ae_le`).
4. **Nontrivial positive and negative witnesses**:
   On `((ℤ → Bool) × (ℤ → Bool))` endowed with the product of fair Bernoulli measures, the
   unit-displacement skew shift over the `ℤ`-shift is strongly mixing and ergodic, whereas the
   zero-displacement skew shift preserves the measure yet fails both ergodicity and strong mixing.

## Main declarations

- `MeasureTheory.coordShift`, `MeasureTheory.coordShift_def`, `MeasureTheory.coordShift_apply`,
  `MeasureTheory.coordShift_id`, `MeasureTheory.coordShift_comp`,
  `MeasureTheory.coordShift_iterate`, `MeasureTheory.measurable_coordShift`,
  `MeasureTheory.measurePreserving_coordShift_infinitePi`,
  `MeasureTheory.isStronglyMixing_coordShift_infinitePi`,
  `MeasureTheory.ergodic_coordShift_infinitePi`,
  `MeasureTheory.isStronglyMixing_coordShift_add_infinitePi`,
  `MeasureTheory.ergodic_coordShift_add_infinitePi`.
- `MeasureTheory.skewShift`, `MeasureTheory.skewShift_def`, `MeasureTheory.skewShift_apply`,
  `MeasureTheory.skewCocycle`, `MeasureTheory.skewCocycle_zero`, `MeasureTheory.skewCocycle_succ`,
  `MeasureTheory.skewCocycle_eq_sum`, `MeasureTheory.skewCocycle_const`,
  `MeasureTheory.skewShift_iterate`, `MeasureTheory.measurable_skewShift`,
  `MeasureTheory.measurable_skewCocycle`, `MeasureTheory.measurePreserving_skewShift`,
  `MeasureTheory.isStronglyMixing_skewShift_infinitePi`,
  `MeasureTheory.isStronglyMixing_skewShift_infinitePi_of_ae_disjoint`,
  `MeasureTheory.ergodic_skewShift_infinitePi`,
  `MeasureTheory.ergodic_skewShift_infinitePi_of_ae_disjoint`.
- `MeasureTheory.MeasurePreserving.ae_eq_comp_of_ae_le`,
  `MeasureTheory.Ergodic.ae_eq_const_of_ae_le`.
- `MeasureTheory.isStronglyMixing_skewShift_unit_int_bool`,
  `MeasureTheory.ergodic_skewShift_unit_int_bool`,
  `MeasureTheory.not_ergodic_skewShift_zero_int_bool`,
  `MeasureTheory.not_isStronglyMixing_skewShift_zero_int_bool`,
  `MeasureTheory.exists_nontrivial_skewShift_mixing_and_nonergodic`.

## References

* Mark Holmes, Thomas S. Salisbury, *The velocity is deterministic in random walk in 2-valued
  i.i.d. random environment*, arXiv:2610.40464 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Escaping-coordinate Bernoulli shifts on `ι → α` -/

section CoordShift

variable {ι α : Type*}

/-- Coordinate-reindexing shift on `ι → α` along an index self-map `φ : ι → ι`. -/
def coordShift (φ : ι → ι) (f : ι → α) : ι → α := fun i ↦ f (φ i)

/-- Definitional expansion of `MeasureTheory.coordShift`. -/
theorem coordShift_def (φ : ι → ι) (f : ι → α) :
    coordShift φ f = fun i ↦ f (φ i) := by rfl

/-- Pointwise evaluation of `MeasureTheory.coordShift`. -/
@[simp, grind =]
theorem coordShift_apply (φ : ι → ι) (f : ι → α) (i : ι) :
    coordShift φ f i = f (φ i) := by rfl

/-- Reindexing along the identity map is the identity transformation on `ι → α`. -/
@[simp, grind =]
theorem coordShift_id : coordShift (α := α) (id : ι → ι) = id := by rfl

/-- Composition of coordinate shifts reverses the order of the index maps. -/
@[simp, grind =]
theorem coordShift_comp (φ ψ : ι → ι) :
    coordShift (α := α) φ ∘ coordShift ψ = coordShift (ψ ∘ φ) := by rfl

/-- The `n`-th iterate of `coordShift φ` is the coordinate shift along `φ^[n]`. -/
@[simp, grind =]
theorem coordShift_iterate (φ : ι → ι) (n : ℕ) :
    (coordShift (α := α) φ)^[n] = coordShift (φ^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ', ih, coordShift_comp, iterate_succ]

/-- Coordinate reindexing is measurable for the product σ-algebra. -/
@[fun_prop]
theorem measurable_coordShift [MeasurableSpace α] (φ : ι → ι) :
    Measurable (coordShift (α := α) φ) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (φ i)

/-- Any injective index map `φ : ι → ι` induces a measure-preserving coordinate shift on the
homogeneous infinite product probability measure `Measure.infinitePi fun _ : ι ↦ ρ`. -/
theorem measurePreserving_coordShift_infinitePi [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {φ : ι → ι} (hφ : Function.Injective φ) :
    MeasurePreserving (coordShift φ)
      (Measure.infinitePi fun _ : ι ↦ ρ) (Measure.infinitePi fun _ : ι ↦ ρ) :=
  ⟨measurable_coordShift φ, Measure.map_infinitePi_infinitePi_of_inj hφ⟩

private lemma infinitePi_coordShift_inter_cylinder_eq [DecidableEq ι] [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {φ : ι → ι} (hφ : Function.Injective φ)
    {F₁ F₂ : Finset ι} {S₁ : Set (F₁ → α)} {S₂ : Set (F₂ → α)}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hdisj : Disjoint (F₁.image φ) F₂) :
    (Measure.infinitePi fun _ : ι ↦ ρ)
        (coordShift φ ⁻¹' cylinder (α := fun _ : ι ↦ α) F₁ S₁ ∩
          cylinder (α := fun _ : ι ↦ α) F₂ S₂) =
      (Measure.infinitePi fun _ : ι ↦ ρ) (cylinder (α := fun _ : ι ↦ α) F₁ S₁) *
        (Measure.infinitePi fun _ : ι ↦ ρ) (cylinder (α := fun _ : ι ↦ α) F₂ S₂) := by
  let μ := Measure.infinitePi fun _ : ι ↦ ρ
  let Z : ι → (ι → α) → α := fun k f ↦ f k
  have hindep : iIndepFun Z μ := iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    hindep (fun k ↦ measurable_pi_apply k) (Finset.disjoint_coe.mpr hdisj)
  have hB_meas : MeasurableSet[TauCeti.Probability.blockSigma Z ↑F₂]
      (cylinder (α := fun _ : ι ↦ α) F₂ S₂) := by
    rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    exact ⟨S₂, hS₂, rfl⟩
  have hA_meas : MeasurableSet[TauCeti.Probability.blockSigma Z ↑(F₁.image φ)]
      (coordShift φ ⁻¹' cylinder (α := fun _ : ι ↦ α) F₁ S₁) := by
    have hmap : Measurable[TauCeti.Probability.blockSigma Z ↑(F₁.image φ)]
        (fun f : ι → α ↦ fun i : F₁ ↦ Z (φ i.val) f) :=
      @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z ↑(F₁.image φ)) _ _
        fun i ↦ TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ i.property))
    have hpre : coordShift φ ⁻¹' cylinder (α := fun _ : ι ↦ α) F₁ S₁ =
        (fun f : ι → α ↦ fun i : F₁ ↦ Z (φ i.val) f) ⁻¹' S₁ := by
      ext f
      simp [cylinder, Finset.restrict_def, Z, coordShift_apply]
    rw [hpre]
    exact hmap hS₁
  have hmp := measurePreserving_coordShift_infinitePi ρ hφ
  rw [(Indep_iff _ _ μ).mp hind _ _ hA_meas hB_meas,
    hmp.measure_preimage hS₁.cylinder.nullMeasurableSet]

/-- **Strong mixing of escaping-coordinate Bernoulli shifts.** If `φ : ι → ι` is injective and its
iterates eventually carry every finite subset `F₁ ⊆ ι` disjointly from every finite subset
`F₂ ⊆ ι`, then `coordShift φ` is strongly mixing for `Measure.infinitePi fun _ : ι ↦ ρ`. -/
theorem isStronglyMixing_coordShift_infinitePi [DecidableEq ι] [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {φ : ι → ι} (hφ : Function.Injective φ)
    (hesc : ∀ F₁ F₂ : Finset ι, ∀ᶠ n in atTop, Disjoint (F₁.image (φ^[n])) F₂) :
    IsStronglyMixing (coordShift φ) (Measure.infinitePi fun _ : ι ↦ ρ) := by
  let μ := Measure.infinitePi fun _ : ι ↦ ρ
  have hmp : MeasurePreserving (coordShift φ) μ μ :=
    measurePreserving_coordShift_infinitePi ρ hφ
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp
    (isSetSemiring_measurableCylinders (α := fun _ : ι ↦ α))
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm ?_
  intro A B hA hB
  obtain ⟨F₁, S₁, hS₁, rfl⟩ := (mem_measurableCylinders A).mp hA
  obtain ⟨F₂, S₂, hS₂, rfl⟩ := (mem_measurableCylinders B).mp hB
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hesc F₁ F₂] with n hdisj
  rw [coordShift_iterate, probReal_univ, mul_one]
  have hinter := infinitePi_coordShift_inter_cylinder_eq ρ (hφ.iterate n) hS₁ hS₂ hdisj
  simp only [Measure.real, hinter, ENNReal.toReal_mul]

/-- Every escaping-coordinate Bernoulli shift is ergodic with respect to its homogeneous infinite
product probability measure. -/
theorem ergodic_coordShift_infinitePi [DecidableEq ι] [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {φ : ι → ι} (hφ : Function.Injective φ)
    (hesc : ∀ F₁ F₂ : Finset ι, ∀ᶠ n in atTop, Disjoint (F₁.image (φ^[n])) F₂) :
    Ergodic (coordShift φ) (Measure.infinitePi fun _ : ι ↦ ρ) :=
  (isStronglyMixing_coordShift_infinitePi ρ hφ hesc).ergodic

private lemma add_iterate_eq_add_nsmul {G : Type*} [AddMonoid G] (a : G) (n : ℕ) (x : G) :
    ((· + a)^[n]) x = x + n • a := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iterate_succ_apply', ih, add_assoc, succ_nsmul]

private lemma eventually_disjoint_image_add_nsmul {G : Type*} [AddCancelMonoid G] [DecidableEq G]
    {a : G} (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) (F₁ F₂ : Finset G) :
    ∀ᶠ n : ℕ in atTop, Disjoint (F₁.image (· + n • a)) F₂ := by
  have hsub (x y : G) : ({n : ℕ | x + n • a = y}).Subsingleton := by
    intro m hm n hn
    have hmn : m • a = n • a := add_left_cancel (hm.trans hn.symm)
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      have hsum : m • a + (n - m) • a = m • a + 0 := by
        rw [← add_nsmul, Nat.add_sub_of_le hlt.le, add_zero, hmn]
      exact ha (n - m) (Nat.sub_ne_zero_of_lt hlt) (add_left_cancel hsum)
    · rfl
    · exfalso
      have hsum : n • a + (m - n) • a = n • a + 0 := by
        rw [← add_nsmul, Nat.add_sub_of_le hgt.le, add_zero, hmn.symm]
      exact ha (m - n) (Nat.sub_ne_zero_of_lt hgt) (add_left_cancel hsum)
  have hfin : ({n : ℕ | ¬ Disjoint (F₁.image (· + n • a)) F₂}).Finite := by
    refine ((F₁ ×ˢ F₂).finite_toSet.biUnion fun p _ ↦ (hsub p.1 p.2).finite).subset ?_
    intro n hn
    rw [Set.mem_ofPred_eq, Finset.not_disjoint_iff] at hn
    obtain ⟨y, hy₁, hy₂⟩ := hn
    obtain ⟨x, hx₁, hxy⟩ := Finset.mem_image.mp hy₁
    exact Set.mem_biUnion (x := (x, y))
      (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hx₁, hy₂⟩)) hxy
  rw [Filter.eventually_atTop]
  by_cases hne : ({n : ℕ | ¬ Disjoint (F₁.image (· + n • a)) F₂}).Nonempty
  · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne) + 1, fun n hn ↦ ?_⟩
    by_contra hnd
    have hle := Finset.le_max' hfin.toFinset n (hfin.mem_toFinset.mpr hnd)
    omega
  · refine ⟨0, fun n _ ↦ ?_⟩
    by_contra hnd
    exact hne ⟨n, hnd⟩

/-- **Strong mixing of infinite-order additive Bernoulli shifts.** On any cancellative additive
monoid `G` (such as `ℕ`, `ℤ`, or `ℤ × ℤ`), translation by an element `a : G` satisfying
`n • a ≠ 0` for all `n ≠ 0` induces a strongly mixing coordinate shift on
`Measure.infinitePi fun _ : G ↦ ρ`. -/
theorem isStronglyMixing_coordShift_add_infinitePi {G : Type*} [AddCancelMonoid G]
    [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {a : G} (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) :
    IsStronglyMixing (coordShift (· + a)) (Measure.infinitePi fun _ : G ↦ ρ) := by
  classical
  refine isStronglyMixing_coordShift_infinitePi ρ (add_left_injective a) fun F₁ F₂ ↦ ?_
  filter_upwards [eventually_disjoint_image_add_nsmul ha F₁ F₂] with n hdisj
  have heq : (fun x : G ↦ ((· + a)^[n]) x) = (· + n • a) := funext (add_iterate_eq_add_nsmul a n)
  simpa only [heq] using hdisj

/-- Every infinite-order additive Bernoulli shift is ergodic with respect to its homogeneous
infinite product probability measure. -/
theorem ergodic_coordShift_add_infinitePi {G : Type*} [AddCancelMonoid G]
    [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {a : G} (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) :
    Ergodic (coordShift (· + a)) (Measure.infinitePi fun _ : G ↦ ρ) :=
  (isStronglyMixing_coordShift_add_infinitePi ρ ha).ergodic

end CoordShift

/-! ### 2. Skew-product shifts over an additive monoid or group `G` -/

section SkewShiftAlgebra

variable {G α Ω : Type*}

/-- Skew-product shift on `(G → α) × Ω` driven by base dynamics `T₀ : Ω → Ω` and displacement
observable `D : Ω → G`. -/
def skewShift [Add G] (T₀ : Ω → Ω) (D : Ω → G) :
    ((G → α) × Ω) → ((G → α) × Ω) :=
  fun p ↦ (fun x ↦ p.1 (x + D p.2), T₀ p.2)

/-- Definitional expansion of `MeasureTheory.skewShift`. -/
theorem skewShift_def [Add G] (T₀ : Ω → Ω) (D : Ω → G) (p : (G → α) × Ω) :
    skewShift T₀ D p = (fun x ↦ p.1 (x + D p.2), T₀ p.2) := by rfl

/-- Evaluation of `MeasureTheory.skewShift` on a pair `(η, ω)`. -/
@[simp, grind =]
theorem skewShift_apply [Add G] (T₀ : Ω → Ω) (D : Ω → G) (η : G → α) (ω : Ω) :
    skewShift T₀ D (η, ω) = (fun x ↦ η (x + D ω), T₀ ω) := by rfl

/-- Cumulative additive displacement cocycle associated with `(T₀, D)`. -/
def skewCocycle [AddMonoid G] (T₀ : Ω → Ω) (D : Ω → G) : ℕ → Ω → G
  | 0, _ => 0
  | n + 1, ω => skewCocycle T₀ D n ω + D (T₀^[n] ω)

/-- Base case `n = 0` of `MeasureTheory.skewCocycle`. -/
@[simp, grind =]
theorem skewCocycle_zero [AddMonoid G] (T₀ : Ω → Ω) (D : Ω → G) (ω : Ω) :
    skewCocycle T₀ D 0 ω = 0 := by rfl

/-- Recursive step of `MeasureTheory.skewCocycle`. -/
@[simp, grind =]
theorem skewCocycle_succ [AddMonoid G] (T₀ : Ω → Ω) (D : Ω → G) (n : ℕ) (ω : Ω) :
    skewCocycle T₀ D (n + 1) ω = skewCocycle T₀ D n ω + D (T₀^[n] ω) := by rfl

/-- Explicit Birkhoff-sum formula for `MeasureTheory.skewCocycle`. -/
theorem skewCocycle_eq_sum [AddCommMonoid G] (T₀ : Ω → Ω) (D : Ω → G) (n : ℕ) (ω : Ω) :
    skewCocycle T₀ D n ω = ∑ k ∈ Finset.range n, D (T₀^[k] ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [skewCocycle_succ, ih, Finset.sum_range_succ]

/-- For a constant displacement observable `D ω = a`, the `n`-step cocycle equals `n • a`. -/
@[simp]
theorem skewCocycle_const [AddMonoid G] (T₀ : Ω → Ω) (a : G) (n : ℕ) (ω : Ω) :
    skewCocycle T₀ (fun _ ↦ a) n ω = n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [skewCocycle_succ, ih, succ_nsmul]

/-- The `n`-th iterate of `skewShift T₀ D` translates the fiber configuration by the `n`-step
cocycle `skewCocycle T₀ D n ω` and advances the base by `T₀^[n]`. -/
@[simp, grind =]
theorem skewShift_iterate [AddCommMonoid G] (T₀ : Ω → Ω) (D : Ω → G) (n : ℕ)
    (η : G → α) (ω : Ω) :
    (skewShift T₀ D)^[n] (η, ω) =
      (fun x ↦ η (x + skewCocycle T₀ D n ω), T₀^[n] ω) := by
  induction n with
  | zero =>
      ext x
      · simp
      · rfl
  | succ n ih =>
      rw [iterate_succ_apply', ih, skewShift_apply, ← iterate_succ_apply' T₀ n ω]
      refine Prod.ext (funext fun x ↦ ?_) rfl
      dsimp only
      rw [skewCocycle_succ, add_assoc, add_comm (D (T₀^[n] ω))]

end SkewShiftAlgebra

section SkewShiftMeasure

variable {G α Ω : Type*} [MeasurableSpace G] [MeasurableSpace α] [MeasurableSpace Ω]

/-- Measurability of `MeasureTheory.skewShift` when `G` is countable with measurable singletons. -/
@[fun_prop]
theorem measurable_skewShift [Add G] [Countable G] [MeasurableSingletonClass G]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : Measurable T₀) (hD : Measurable D) :
    Measurable (skewShift (α := α) T₀ D) := by
  refine Measurable.prodMk ?_ (hT₀.comp measurable_snd)
  refine Measurable.of_eval fun x s hs ↦ ?_
  have hpre : (fun p : (G → α) × Ω ↦ p.1 (x + D p.2)) ⁻¹' s =
      ⋃ g : G, ((D ∘ Prod.snd) ⁻¹' {g}) ∩ ((fun p : (G → α) × Ω ↦ p.1 (x + g)) ⁻¹' s) := by
    ext ⟨η, ω⟩
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, comp_apply, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨D ω, rfl, h⟩, fun ⟨g, hg, h⟩ ↦ hg ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun g ↦
    ((hD.comp measurable_snd) (measurableSet_singleton g)).inter
      (((measurable_pi_apply (x + g)).comp measurable_fst) hs)

/-- Measurability of each step `skewCocycle T₀ D n` when `G` is countable with measurable
singletons. -/
@[fun_prop]
theorem measurable_skewCocycle [AddMonoid G] [Countable G] [MeasurableSingletonClass G]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : Measurable T₀) (hD : Measurable D) (n : ℕ) :
    Measurable (skewCocycle T₀ D n) := by
  have hadd : Measurable (fun p : G × G ↦ p.1 + p.2) := .of_discrete
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact hadd.comp (ih.prodMk (hD.comp (hT₀.iterate n)))

/-- **Measure preservation for skew-product shifts.** If `μ` is `G`-shift-invariant and `T₀`
preserves `ν`, then `skewShift T₀ D` preserves `μ.prod ν` for any measurable displacement `D`. -/
theorem measurePreserving_skewShift [Add G] [Countable G] [MeasurableSingletonClass G]
    {μ : Measure (G → α)} [SFinite μ] {ν : Measure Ω} [SFinite ν]
    {T₀ : Ω → Ω} {D : Ω → G}
    (hμ : ∀ g : G, MeasurePreserving (coordShift (· + g)) μ μ)
    (hT₀ : MeasurePreserving T₀ ν ν) (hD : Measurable D) :
    MeasurePreserving (skewShift T₀ D) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable (skewShift (α := α) T₀ D) := measurable_skewShift hT₀.measurable hD
  refine ⟨hmeas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hmeas hE, Measure.prod_apply_symm (hmeas hE), Measure.prod_apply_symm hE]
  have hsec (ω : Ω) :
      μ ((fun η ↦ (η, ω)) ⁻¹' (skewShift T₀ D ⁻¹' E)) = μ ((fun η ↦ (η, T₀ ω)) ⁻¹' E) := by
    have hpre : (fun η ↦ (η, ω)) ⁻¹' (skewShift T₀ D ⁻¹' E) =
        coordShift (· + D ω) ⁻¹' ((fun η ↦ (η, T₀ ω)) ⁻¹' E) := by
      ext η
      rfl
    rw [hpre, (hμ (D ω)).measure_preimage (measurable_prodMk_right hE).nullMeasurableSet]
  simp_rw [hsec]
  exact hT₀.lintegral_comp (measurable_measure_prodMk_right hE)

private lemma isSetSemiring_prod_image2_measurableSet {X Y : Type*} [MeasurableSpace Y]
    {C : Set (Set X)} (hC : IsSetSemiring C) :
    IsSetSemiring (Set.image2 (· ×ˢ ·) C {B : Set Y | MeasurableSet B}) where
  empty_mem := ⟨∅, hC.empty_mem, ∅, MeasurableSet.empty, Set.empty_prod⟩
  inter_mem := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ ∩ A₂, hC.inter_mem A₁ hA₁ A₂ hA₂, B₁ ∩ B₂, hB₁.inter hB₂, Set.prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    obtain ⟨I, hIC, hIdisj, hIsUnion⟩ := hC.sdiff_eq_sUnion' A₁ hA₁ A₂ hA₂
    let R₂ : Set (X × Y) := (A₁ ∩ A₂) ×ˢ (B₁ \ B₂)
    let J : Finset (Set (X × Y)) := insert R₂ (I.image (· ×ˢ B₁))
    refine ⟨J, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hR
      rcases hR with rfl | ⟨U, hUI, rfl⟩
      · exact ⟨A₁ ∩ A₂, hC.inter_mem A₁ hA₁ A₂ hA₂, B₁ \ B₂, hB₁.diff hB₂, rfl⟩
      · exact ⟨U, hIC hUI, B₁, hB₁, rfl⟩
    · have hdisj_img : Set.PairwiseDisjoint (↑(I.image (· ×ˢ B₁)) : Set (Set (X × Y))) id := by
        intro R hR S hS hRS
        rw [Finset.mem_coe, Finset.mem_image] at hR hS
        obtain ⟨U, hUI, rfl⟩ := hR
        obtain ⟨V, hVI, rfl⟩ := hS
        have hUV : U ≠ V := fun h ↦ hRS (by rw [h])
        exact (hIdisj hUI hVI hUV).set_prod_left B₁ B₁
      rw [Finset.coe_insert]
      refine hdisj_img.insert fun R hR _ ↦ ?_
      rw [Finset.mem_coe, Finset.mem_image] at hR
      obtain ⟨U, hUI, rfl⟩ := hR
      rw [Set.disjoint_left]
      rintro ⟨x, _⟩ hxR₂ hxU
      have hx_sdiff : x ∈ A₁ \ A₂ := hIsUnion ▸ Set.mem_sUnion.mpr ⟨U, hUI, hxU.1⟩
      exact hx_sdiff.2 hxR₂.1.2
    · ext ⟨x, y⟩
      have hx_diff : x ∈ A₁ \ A₂ ↔ ∃ U ∈ I, x ∈ U := by
        simpa only [Set.mem_sUnion, Finset.mem_coe, exists_prop] using
          Eq.to_iff (congrArg (x ∈ ·) hIsUnion)
      simp only [J, Finset.coe_insert, Finset.coe_image, sUnion_insert, sUnion_image,
        mem_union, mem_iUnion, Finset.mem_coe, mem_prod, mem_inter_iff, Set.mem_sdiff,
        exists_prop, R₂]
      rw [Set.mem_sdiff] at hx_diff
      have hU_and : (∃ i ∈ I, x ∈ i ∧ y ∈ B₁) ↔ (∃ U ∈ I, x ∈ U) ∧ y ∈ B₁ :=
        ⟨fun ⟨U, hU, hx, hy⟩ ↦ ⟨⟨U, hU, hx⟩, hy⟩, fun ⟨⟨U, hU, hx⟩, hy⟩ ↦ ⟨U, hU, hx, hy⟩⟩
      rw [hU_and, ← hx_diff]
      tauto

private lemma skewShift_prod_inter_bound [AddCancelCommMonoid G] [DecidableEq G]
    [Countable G] [MeasurableSingletonClass G]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : Measurable T₀) (hD : Measurable D)
    {F₁ F₂ : Finset G} {S₁ : Set (F₁ → α)} {S₂ : Set (F₂ → α)}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    {B₁ B₂ : Set Ω} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (n : ℕ) :
    let μ := Measure.infinitePi fun _ : G ↦ ρ
    |(μ.prod ν).real
        ((skewShift T₀ D)^[n] ⁻¹' (cylinder (α := fun _ : G ↦ α) F₁ S₁ ×ˢ B₁) ∩
          (cylinder (α := fun _ : G ↦ α) F₂ S₂ ×ˢ B₂)) -
      (μ.real (cylinder (α := fun _ : G ↦ α) F₁ S₁) *
        μ.real (cylinder (α := fun _ : G ↦ α) F₂ S₂)) *
        ν.real (T₀^[n] ⁻¹' B₁ ∩ B₂)| ≤
      ν.real {ω : Ω | ¬ Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂} := by
  intro μ
  let A₁ := cylinder (α := fun _ : G ↦ α) F₁ S₁
  let A₂ := cylinder (α := fun _ : G ↦ α) F₂ S₂
  let E := T₀^[n] ⁻¹' B₁ ∩ B₂
  let Bad : Set Ω := {ω : Ω | ¬ Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂}
  let c : ℝ := μ.real A₁ * μ.real A₂
  let H : Set ((G → α) × Ω) := (skewShift T₀ D)^[n] ⁻¹' (A₁ ×ˢ B₁) ∩ (A₂ ×ˢ B₂)
  have hskew_m : Measurable (skewShift (α := α) T₀ D) := measurable_skewShift hT₀ hD
  have hH_m : MeasurableSet H :=
    ((hskew_m.iterate n) (hS₁.cylinder.prod hB₁)).inter (hS₂.cylinder.prod hB₂)
  have hE_m : MeasurableSet E := ((hT₀.iterate n) hB₁).inter hB₂
  have hBad_m : MeasurableSet Bad :=
    (measurable_skewCocycle hT₀ hD n) (MeasurableSet.of_discrete (s :=
      {g : G | ¬ Disjoint (F₁.image (· + g)) F₂}))
  let φ : Ω → ℝ := fun ω ↦ μ.real ((fun η ↦ (η, ω)) ⁻¹' H)
  have hφ_m : Measurable φ := (measurable_measure_prodMk_right hH_m).ennreal_toReal
  have hφ_int : Integrable φ ν :=
    Integrable.of_mem_Icc 0 1 hφ_m.aemeasurable (Eventually.of_forall fun ω ↦
      ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hP_eq : (μ.prod ν).real H = ∫ ω, φ ω ∂ν := by
    rw [measureReal_def, Measure.prod_apply_symm hH_m]
    exact (integral_toReal (measurable_measure_prodMk_right hH_m).aemeasurable
      (Eventually.of_forall fun ω ↦ measure_lt_top μ _)).symm
  have hE_int : Integrable (E.indicator fun _ ↦ c) ν :=
    (integrable_const c).indicator hE_m
  have hcE_eq : c * ν.real E = ∫ ω, E.indicator (fun _ ↦ c) ω ∂ν := by
    rw [integral_indicator_const c hE_m, smul_eq_mul, mul_comm]
  have hBad_int : Integrable (Bad.indicator fun _ ↦ (1 : ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hBad_m
  have hBad_eq : ν.real Bad = ∫ ω, Bad.indicator (fun _ ↦ (1 : ℝ)) ω ∂ν := by
    rw [integral_indicator_const (1 : ℝ) hBad_m, smul_eq_mul, mul_one]
  have hpt (ω : Ω) :
      |φ ω - E.indicator (fun _ ↦ c) ω| ≤ Bad.indicator (fun _ ↦ (1 : ℝ)) ω := by
    by_cases hωE : ω ∈ E
    · simp only [Set.indicator_of_mem hωE]
      have hsec : (fun η ↦ (η, ω)) ⁻¹' H =
          coordShift (· + skewCocycle T₀ D n ω) ⁻¹' A₁ ∩ A₂ := by
        ext η
        simp only [H, mem_preimage, mem_inter_iff, skewShift_iterate, mem_prod, coordShift_def]
        exact ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, hωE.1⟩, ⟨h.2, hωE.2⟩⟩⟩
      by_cases hωBad : ω ∈ Bad
      · simp only [Set.indicator_of_mem hωBad]
        have hφ01 : 0 ≤ φ ω ∧ φ ω ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
        have hc01 : 0 ≤ c ∧ c ≤ 1 :=
          ⟨mul_nonneg measureReal_nonneg measureReal_nonneg,
            (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans measureReal_le_one⟩
        rw [abs_le]
        constructor <;> linarith
      · simp only [Set.indicator_of_notMem hωBad]
        have hdisj : Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂ :=
          not_not.mp hωBad
        have hinter := infinitePi_coordShift_inter_cylinder_eq ρ
          (add_left_injective (skewCocycle T₀ D n ω)) hS₁ hS₂ hdisj
        have hφc : φ ω = c := by
          dsimp only [φ, c, A₁, A₂]
          rw [hsec, Measure.real, hinter, ENNReal.toReal_mul]
          rfl
        rw [hφc, sub_self, abs_zero]
    · simp only [Set.indicator_of_notMem hωE, sub_zero]
      have hempty : (fun η ↦ (η, ω)) ⁻¹' H = ∅ := by
        ext η
        simp only [H, mem_preimage, mem_inter_iff, skewShift_iterate, mem_prod,
          mem_empty_iff_false, iff_false]
        intro h
        exact hωE ⟨h.1.2, h.2.2⟩
      have hφ0 : φ ω = 0 := by simp [φ, hempty]
      rw [hφ0, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  rw [hP_eq, hcE_eq, ← integral_sub hφ_int hE_int, hBad_eq]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (hφ_int.sub hE_int).abs hBad_int hpt)

/-- **Strong mixing of escaping skew-product shifts.** Let `G` be a countable cancellative
commutative additive monoid with decidable equality and measurable singletons (for example `ℤ` or
`ℤ × ℤ`), let `ρ` and `ν` be probability measures, let `T₀ : Ω → Ω` be strongly mixing for `ν`, and
let `D : Ω → G` be measurable. If the displacement cocycle `skewCocycle T₀ D` escapes every pair of
finite subsets `F₁, F₂ ⊆ G` in probability, then `skewShift T₀ D` is strongly mixing for
`(Measure.infinitePi fun _ : G ↦ ρ).prod ν`. -/
theorem isStronglyMixing_skewShift_infinitePi [AddCancelCommMonoid G] [DecidableEq G]
    [Countable G] [MeasurableSingletonClass G]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : IsStronglyMixing T₀ ν) (hD : Measurable D)
    (hEscape : ∀ F₁ F₂ : Finset G,
      Tendsto (fun n ↦ ν.real {ω | ¬ Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂})
        atTop (𝓝 0)) :
    IsStronglyMixing (skewShift T₀ D) ((Measure.infinitePi fun _ : G ↦ ρ).prod ν) := by
  let μ := Measure.infinitePi fun _ : G ↦ ρ
  let P := μ.prod ν
  have hmp : MeasurePreserving (skewShift T₀ D) P P :=
    measurePreserving_skewShift
      (fun g ↦ measurePreserving_coordShift_infinitePi ρ (add_left_injective g))
      hT₀.measurePreserving hD
  let C : Set (Set ((G → α) × Ω)) :=
    Set.image2 (· ×ˢ ·) (measurableCylinders fun _ : G ↦ α) {B : Set Ω | MeasurableSet B}
  have huniv_mem : (Set.univ : Set ((G → α) × Ω)) ∈ C :=
    ⟨Set.univ, univ_mem_measurableCylinders _, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  have hgen : (inferInstance : MeasurableSpace ((G → α) × Ω)) = MeasurableSpace.generateFrom C :=
    (generateFrom_eq_prod generateFrom_measurableCylinders
      MeasurableSpace.generateFrom_measurableSet
      ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_measurableCylinders _, Set.iUnion_const _⟩
      isCountablySpanning_measurableSet).symm
  refine IsStronglyMixing.of_generateFrom_isSetSemiring hmp
    (isSetSemiring_prod_image2_measurableSet
      (isSetSemiring_measurableCylinders (α := fun _ : G ↦ α)))
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_mem, by simp⟩
    hgen ?_
  rintro _ _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  obtain ⟨F₁, S₁, hS₁, rfl⟩ := (mem_measurableCylinders A₁).mp hA₁
  obtain ⟨F₂, S₂, hS₂, rfl⟩ := (mem_measurableCylinders A₂).mp hA₂
  let c : ℝ := μ.real (cylinder F₁ S₁) * μ.real (cylinder F₂ S₂)
  let L : ℝ := P.real (cylinder F₁ S₁ ×ˢ B₁) * P.real (cylinder F₂ S₂ ×ˢ B₂)
  have hL_eq : L = c * (ν.real B₁ * ν.real B₂) := by
    dsimp only [L, c, P]
    rw [measureReal_prod_prod, measureReal_prod_prod]
    ring
  have hbase : Tendsto (fun n ↦ c * ν.real (T₀^[n] ⁻¹' B₁ ∩ B₂)) atTop (𝓝 L) := by
    rw [hL_eq]
    have hlim := hT₀.tendsto_measureReal_inter hB₁ hB₂
    simp only [probReal_univ, mul_one] at hlim
    exact hlim.const_mul c
  have herr : Tendsto
      (fun n ↦ |P.real ((skewShift T₀ D)^[n] ⁻¹' (cylinder F₁ S₁ ×ˢ B₁) ∩ (cylinder F₂ S₂ ×ˢ B₂)) -
        c * ν.real (T₀^[n] ⁻¹' B₁ ∩ B₂)|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ skewShift_prod_inter_bound ρ hT₀.measurePreserving.measurable hD hS₁ hS₂ hB₁ hB₂ n)
      (hEscape F₁ F₂)
  have hsub_zero : Tendsto
      (fun n ↦ P.real ((skewShift T₀ D)^[n] ⁻¹' (cylinder F₁ S₁ ×ˢ B₁) ∩ (cylinder F₂ S₂ ×ˢ B₂)) -
        c * ν.real (T₀^[n] ⁻¹' B₁ ∩ B₂))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using herr)
  have hmain := hsub_zero.add hbase
  simp only [sub_add_cancel, zero_add] at hmain
  simpa only [probReal_univ, mul_one] using hmain

/-- **Strong mixing of skew-product shifts under almost-sure cocycle escape.** If for every pair of
finite subsets `F₁, F₂ ⊆ G`, the translated block `F₁.image (· + skewCocycle T₀ D n ω)` is
eventually disjoint from `F₂` for `ν`-almost every `ω`, then `skewShift T₀ D` is strongly mixing
for `(Measure.infinitePi fun _ : G ↦ ρ).prod ν`. -/
theorem isStronglyMixing_skewShift_infinitePi_of_ae_disjoint [AddCancelCommMonoid G]
    [DecidableEq G] [Countable G] [MeasurableSingletonClass G]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : IsStronglyMixing T₀ ν) (hD : Measurable D)
    (hEscape : ∀ F₁ F₂ : Finset G,
      ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂) :
    IsStronglyMixing (skewShift T₀ D) ((Measure.infinitePi fun _ : G ↦ ρ).prod ν) := by
  refine isStronglyMixing_skewShift_infinitePi ρ hT₀ hD fun F₁ F₂ ↦ ?_
  let Bad : ℕ → Set Ω := fun n ↦ {ω | ¬ Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂}
  have hBad_m (n : ℕ) : MeasurableSet (Bad n) :=
    (measurable_skewCocycle hT₀.measurePreserving.measurable hD n)
      (MeasurableSet.of_discrete (s := {g : G | ¬ Disjoint (F₁.image (· + g)) F₂}))
  have hdom : Tendsto (fun n ↦ ∫ ω, (Bad n).indicator (fun _ ↦ (1 : ℝ)) ω ∂ν)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator (hBad_m n)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ Bad n <;> simp [h])
      ?_
    filter_upwards [hEscape F₁ F₂] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hdisj
    have hnot : ω ∉ Bad n := not_not.mpr hdisj
    simp [hnot]
  simpa only [integral_indicator_const _ (hBad_m _), smul_eq_mul, mul_one, integral_zero] using hdom

/-- Every escaping skew-product shift over a strongly mixing base is ergodic. -/
theorem ergodic_skewShift_infinitePi [AddCancelCommMonoid G] [DecidableEq G]
    [Countable G] [MeasurableSingletonClass G]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : IsStronglyMixing T₀ ν) (hD : Measurable D)
    (hEscape : ∀ F₁ F₂ : Finset G,
      Tendsto (fun n ↦ ν.real {ω | ¬ Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂})
        atTop (𝓝 0)) :
    Ergodic (skewShift T₀ D) ((Measure.infinitePi fun _ : G ↦ ρ).prod ν) :=
  (isStronglyMixing_skewShift_infinitePi ρ hT₀ hD hEscape).ergodic

/-- Every skew-product shift over a strongly mixing base whose cocycle escapes almost surely is
ergodic. -/
theorem ergodic_skewShift_infinitePi_of_ae_disjoint [AddCancelCommMonoid G] [DecidableEq G]
    [Countable G] [MeasurableSingletonClass G]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {T₀ : Ω → Ω} {D : Ω → G} (hT₀ : IsStronglyMixing T₀ ν) (hD : Measurable D)
    (hEscape : ∀ F₁ F₂ : Finset G,
      ∀ᵐ ω ∂ν, ∀ᶠ n in atTop, Disjoint (F₁.image (· + skewCocycle T₀ D n ω)) F₂) :
    Ergodic (skewShift T₀ D) ((Measure.infinitePi fun _ : G ↦ ρ).prod ν) :=
  (isStronglyMixing_skewShift_infinitePi_of_ae_disjoint ρ hT₀ hD hEscape).ergodic

end SkewShiftMeasure

/-! ### 3. Ergodic monotone-subinvariant constancy -/

section MonotoneSubinvariant

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- **Invariance of integrable subinvariant real observables.** If `T` preserves `μ` and an
integrable observable `f : X → ℝ` satisfies `f ≤ᵐ[μ] f ∘ T`, then `f =ᵐ[μ] f ∘ T`. -/
theorem MeasurePreserving.ae_eq_comp_of_ae_le (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) (hle : f ≤ᵐ[μ] f ∘ T) :
    f =ᵐ[μ] f ∘ T := by
  have hfT : Integrable (fun x ↦ f (T x)) μ :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hT)
  have hint_eq : ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
    have hmap := integral_map hT.measurable.aemeasurable
      (hT.map_eq.symm ▸ hf.aestronglyMeasurable)
    rw [hT.map_eq] at hmap
    exact hmap.symm
  have hsub_int : Integrable (fun x ↦ f (T x) - f x) μ := hfT.sub hf
  have hsub_nonneg : 0 ≤ᵐ[μ] fun x ↦ f (T x) - f x :=
    hle.mono fun x hx ↦ sub_nonneg.mpr hx
  have hsub_zero : ∫ x, (f (T x) - f x) ∂μ = 0 := by
    rw [integral_sub hfT hf, hint_eq, sub_self]
  have hae_zero : (fun x ↦ f (T x) - f x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nonneg hsub_int).mp hsub_zero
  exact hae_zero.mono fun x hx ↦ (sub_eq_zero.mp hx).symm

/-- **Ergodic constancy of integrable subinvariant real observables.** If `T` is ergodic with
respect to `μ` and an integrable observable `f : X → ℝ` satisfies `f ≤ᵐ[μ] f ∘ T`, then `f` is
`μ`-almost everywhere constant. -/
theorem Ergodic.ae_eq_const_of_ae_le (hT : Ergodic T μ)
    {f : X → ℝ} (hf : Integrable f μ) (hle : f ≤ᵐ[μ] f ∘ T) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c :=
  hT.ae_eq_const_of_ae_eq_comp_ae hf.aestronglyMeasurable
    (hT.toMeasurePreserving.ae_eq_comp_of_ae_le hf hle).symm

end MonotoneSubinvariant

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

private theorem int_nsmul_one_ne_zero (n : ℕ) (hn : n ≠ 0) : n • (1 : ℤ) ≠ 0 := by
  simpa only [nsmul_eq_mul, mul_one] using Nat.cast_ne_zero.mpr hn

/-- **Positive witness**: on `((ℤ → Bool) × (ℤ → Bool))` equipped with the product of fair
Bernoulli measures, the unit-displacement skew shift over the `ℤ`-shift is strongly mixing. -/
theorem isStronglyMixing_skewShift_unit_int_bool :
    IsStronglyMixing
      (skewShift (α := Bool) (coordShift (· + (1 : ℤ))) (fun _ ↦ (1 : ℤ)))
      ((Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure).prod
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure)) := by
  have hbase : IsStronglyMixing (coordShift (α := Bool) (· + (1 : ℤ)))
      (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) :=
    isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure int_nsmul_one_ne_zero
  refine isStronglyMixing_skewShift_infinitePi_of_ae_disjoint uniformBoolMeasure hbase
    measurable_const fun F₁ F₂ ↦ Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_disjoint_image_add_nsmul int_nsmul_one_ne_zero F₁ F₂] with n hdisj
  simpa only [skewCocycle_const] using hdisj

/-- **Positive witness**: on `((ℤ → Bool) × (ℤ → Bool))` equipped with the product of fair
Bernoulli measures, the unit-displacement skew shift over the `ℤ`-shift is ergodic. -/
theorem ergodic_skewShift_unit_int_bool :
    Ergodic
      (skewShift (α := Bool) (coordShift (· + (1 : ℤ))) (fun _ ↦ (1 : ℤ)))
      ((Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure).prod
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure)) :=
  isStronglyMixing_skewShift_unit_int_bool.ergodic

/-- **Negative witness**: on `((ℤ → Bool) × (ℤ → Bool))` equipped with the product of fair
Bernoulli measures, the zero-displacement skew shift over the `ℤ`-shift is *not* ergodic. -/
theorem not_ergodic_skewShift_zero_int_bool :
    ¬ Ergodic
      (skewShift (α := Bool) (coordShift (· + (1 : ℤ))) (fun _ ↦ (0 : ℤ)))
      ((Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure).prod
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure)) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let P : Measure ((ℤ → Bool) × (ℤ → Bool)) := μ.prod μ
  let A : Set ((ℤ → Bool) × (ℤ → Bool)) := {p | p.1 0 = true}
  intro herg
  have hA_eq : A = ((fun f : ℤ → Bool ↦ f 0) ⁻¹' {true}) ×ˢ (Set.univ : Set (ℤ → Bool)) := by
    ext ⟨f, g⟩
    simp [A]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)).prod MeasurableSet.univ
  have hA_inv :
      skewShift (α := Bool) (coordShift (· + (1 : ℤ))) (fun _ ↦ (0 : ℤ)) ⁻¹' A = A := by
    ext ⟨f, g⟩
    simp [A]
  have hPA : P A = (2 : ℝ≥0∞)⁻¹ := by
    rw [hA_eq, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  have hPAc : P Aᶜ = (2 : ℝ≥0∞)⁻¹ := by
    have hAc_eq : Aᶜ = ((fun f : ℤ → Bool ↦ f 0) ⁻¹' {false}) ×ˢ (Set.univ : Set (ℤ → Bool)) := by
      ext ⟨f, g⟩
      dsimp [A]
      cases f 0 <;> simp
    rw [hAc_eq, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton false),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  rcases herg.measure_self_or_compl_eq_zero hA_meas.nullMeasurableSet
      (by rw [hA_inv]) with h0 | hc0
  · rw [hPA] at h0; norm_num at h0
  · rw [hPAc] at hc0; norm_num at hc0

/-- **Negative witness**: on `((ℤ → Bool) × (ℤ → Bool))` equipped with the product of fair
Bernoulli measures, the zero-displacement skew shift over the `ℤ`-shift is *not* strongly mixing. -/
theorem not_isStronglyMixing_skewShift_zero_int_bool :
    ¬ IsStronglyMixing
      (skewShift (α := Bool) (coordShift (· + (1 : ℤ))) (fun _ ↦ (0 : ℤ)))
      ((Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure).prod
        (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure)) :=
  fun hsm ↦ not_ergodic_skewShift_zero_int_bool hsm.ergodic

/-- **Combined nontrivial witness for skew-product mixing and non-ergodicity.** On the nontrivial
space `(ℤ → Bool) × (ℤ → Bool)` with product fair-coin measure `P`, there exists an event `A` with
`P A ≠ 0` and `P Aᶜ ≠ 0`, the unit-displacement skew shift is strongly mixing and ergodic, and the
zero-displacement skew shift is measure-preserving yet neither ergodic nor strongly mixing. -/
theorem exists_nontrivial_skewShift_mixing_and_nonergodic :
    ∃ (P : Measure ((ℤ → Bool) × (ℤ → Bool)))
      (T₁ T₀ : ((ℤ → Bool) × (ℤ → Bool)) → ((ℤ → Bool) × (ℤ → Bool))),
      IsProbabilityMeasure P ∧
        (∃ A : Set ((ℤ → Bool) × (ℤ → Bool)), MeasurableSet A ∧ P A ≠ 0 ∧ P Aᶜ ≠ 0) ∧
        IsStronglyMixing T₁ P ∧ Ergodic T₁ P ∧
        MeasurePreserving T₀ P P ∧ ¬ Ergodic T₀ P ∧ ¬ IsStronglyMixing T₀ P := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
  let P : Measure ((ℤ → Bool) × (ℤ → Bool)) := μ.prod μ
  let base : (ℤ → Bool) → (ℤ → Bool) := coordShift (· + (1 : ℤ))
  have hmp0 : MeasurePreserving (skewShift base (fun _ ↦ (0 : ℤ))) P P :=
    measurePreserving_skewShift
      (fun g ↦ measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective g))
      (measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (1 : ℤ)))
      measurable_const
  refine ⟨P, skewShift base (fun _ ↦ (1 : ℤ)), skewShift base (fun _ ↦ (0 : ℤ)),
    inferInstance, ?_,
    isStronglyMixing_skewShift_unit_int_bool, ergodic_skewShift_unit_int_bool,
    hmp0, not_ergodic_skewShift_zero_int_bool, not_isStronglyMixing_skewShift_zero_int_bool⟩
  let A : Set ((ℤ → Bool) × (ℤ → Bool)) :=
    ((fun f : ℤ → Bool ↦ f 0) ⁻¹' {true}) ×ˢ (Set.univ : Set (ℤ → Bool))
  have hA_meas : MeasurableSet A :=
    ((measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true)).prod MeasurableSet.univ
  have hPA : P A = (2 : ℝ≥0∞)⁻¹ := by
    rw [Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  have hPAc : P Aᶜ = (2 : ℝ≥0∞)⁻¹ := by
    have hAc : Aᶜ = ((fun f : ℤ → Bool ↦ f 0) ⁻¹' {false}) ×ˢ (Set.univ : Set (ℤ → Bool)) := by
      ext ⟨f, g⟩
      dsimp [A]
      cases f 0 <;> simp
    rw [hAc, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.map_apply (measurable_pi_apply (0 : ℤ)) (measurableSet_singleton false),
      Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
  exact ⟨A, hA_meas, by rw [hPA]; norm_num, by rw [hPAc]; norm_num⟩

end Witnesses

end MeasureTheory
