module

public import PaperLib.Geometry.Convex.DifferenceBody

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Integer Lattice Enumerator, Open Symmetric Unit Cube, and Lattice Asymptotics

This module develops the discrete lattice-point enumerator `Convex.latticePointCount` and the
integer-lattice counting measure `Convex.latticeMeasure` on `EuclideanSpace ℝ (Fin n)`, the
open symmetric unit cube `Convex.openSymmUnitCube` (`C_n = (-1, 1)^n`), and unit-cube tiling
asymptotics for dilations and Riemann-sum lattice integrals as `r → ∞`.

All theorems are proved under standard Lean axioms.

## Main declarations

- **Integer lattice embedding and enumerator**: `Convex.intVecToEuclidean`,
  `Convex.intVecToEuclidean_def`, `Convex.intVecToEuclidean_apply`,
  `Convex.intVecToEuclidean_injective`, `Convex.euclideanIntPoints`,
  `Convex.euclideanIntPoints_def`, `Convex.mem_euclideanIntPoints_iff`,
  `Convex.mem_euclideanIntPoints_iff_forall_exists_int`, `Convex.latticePointCount`,
  `Convex.latticePointCount_def`, `Convex.latticeMeasure`, `Convex.latticeMeasure_def`,
  `Convex.finite_preimage_intVecToEuclidean_of_isBounded`, `Convex.latticePointCount_mono`,
  `Convex.latticePointCount_pos_iff`, `Convex.latticePointCount_vadd_intVecToEuclidean`,
  `Convex.latticePointCount_neg`, `Convex.latticeMeasure_real_eq_latticePointCount`,
  `Convex.setIntegral_latticeMeasure_eq_sum`.
- **Open symmetric unit cube**: `Convex.openSymmUnitCube`, `Convex.openSymmUnitCube_def`,
  `Convex.mem_openSymmUnitCube_iff`, `Convex.zero_mem_openSymmUnitCube`,
  `Convex.neg_openSymmUnitCube`, `Convex.isOpen_openSymmUnitCube`,
  `Convex.isBounded_openSymmUnitCube`, `Convex.convex_openSymmUnitCube`,
  `Convex.closure_openSymmUnitCube_eq_symmUnitCube`, `Convex.volume_openSymmUnitCube`,
  `Convex.volumeReal_openSymmUnitCube`, `Convex.latticePointCount_openSymmUnitCube`.
- **Dilation volume and Riemann-sum asymptotics**:
  `Convex.tendsto_latticePointCount_smul_add_div_rpow`,
  `Convex.tendsto_latticePointCount_smul_div_rpow`,
  `Convex.tendsto_latticePointCount_smul_div_rpow_of_convex`,
  `Convex.tendsto_integral_latticeMeasure_smul_div_rpow`.

## References

* David Alonso-Gutiérrez, Eduardo Lucas, Javier Martín Goñi, *A discrete approach to Zhang's
  projection inequality*, arXiv:2509.14986 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Convex

/-! ### Integer lattice embedding, lattice point enumerator, and counting measure -/

section LatticeEnumerator

/-- The canonical additive embedding `(Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n)` sending an
integer tuple `z` to the vector with real coordinates `(z i : ℝ)`. -/
def intVecToEuclidean (n : ℕ) : (Fin n → ℤ) →+ EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  map_zero' := by ext i; simp
  map_add' z w := by ext i; simp

theorem intVecToEuclidean_def (n : ℕ) (z : Fin n → ℤ) :
    intVecToEuclidean n z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl

@[simp, grind =]
theorem intVecToEuclidean_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVecToEuclidean n z i = (z i : ℝ) := rfl

/-- The integer lattice embedding `intVecToEuclidean n` is injective. -/
theorem intVecToEuclidean_injective (n : ℕ) : Function.Injective (intVecToEuclidean n) :=
  fun _ _ h ↦ funext fun i ↦
    Int.cast_injective (congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h)

@[simp]
theorem intVecToEuclidean_inj {n : ℕ} {z w : Fin n → ℤ} :
    intVecToEuclidean n z = intVecToEuclidean n w ↔ z = w :=
  (intVecToEuclidean_injective n).eq_iff

/-- The standard integer lattice `ℤ^n` as a subset of `EuclideanSpace ℝ (Fin n)`. -/
def euclideanIntPoints (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Set.range (intVecToEuclidean n)

theorem euclideanIntPoints_def (n : ℕ) :
    euclideanIntPoints n = Set.range (intVecToEuclidean n) := rfl

@[simp, grind =]
theorem mem_euclideanIntPoints_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanIntPoints n ↔ ∃ z : Fin n → ℤ, intVecToEuclidean n z = x := Iff.rfl

/-- Coordinatewise characterization of `euclideanIntPoints n`. -/
theorem mem_euclideanIntPoints_iff_forall_exists_int {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanIntPoints n ↔ ∀ i, ∃ k : ℤ, x i = k := by
  refine ⟨fun ⟨z, hz⟩ i ↦ ⟨z i, hz ▸ rfl⟩, fun h ↦ ?_⟩
  choose z hz using h
  exact ⟨z, by ext i; exact (hz i).symm⟩

/-- The lattice point enumerator `G_n(A) = |A ∩ ℤ^n|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def latticePointCount (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  (intVecToEuclidean n ⁻¹' A).ncard

theorem latticePointCount_def (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    latticePointCount n A = (intVecToEuclidean n ⁻¹' A).ncard := rfl

/-- The integer-lattice counting measure `dG_n` on `EuclideanSpace ℝ (Fin n)`, defined as the
pushforward of `Measure.count` on `Fin n → ℤ` under `intVecToEuclidean n`. -/
noncomputable def latticeMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.map (intVecToEuclidean n) Measure.count

theorem latticeMeasure_def (n : ℕ) :
    latticeMeasure n = Measure.map (intVecToEuclidean n) Measure.count := rfl

@[simp]
theorem latticePointCount_empty (n : ℕ) : latticePointCount n ∅ = 0 := by simp [latticePointCount]

@[simp]
theorem latticePointCount_singleton_intVecToEuclidean (n : ℕ) (z : Fin n → ℤ) :
    latticePointCount n {intVecToEuclidean n z} = 1 := by
  rw [latticePointCount_def, show intVecToEuclidean n ⁻¹' {intVecToEuclidean n z} = {z} by
    ext w; simp, Set.ncard_singleton]

@[simp]
theorem latticePointCount_singleton_zero (n : ℕ) :
    latticePointCount n {(0 : EuclideanSpace ℝ (Fin n))} = 1 := by
  simpa using latticePointCount_singleton_intVecToEuclidean n 0

/-- Lattice point count is invariant under translation by integer vectors. -/
theorem latticePointCount_vadd_intVecToEuclidean (n : ℕ) (z : Fin n → ℤ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    latticePointCount n (intVecToEuclidean n z +ᵥ A) = latticePointCount n A := by
  rw [latticePointCount_def, latticePointCount_def]
  let f : (Fin n → ℤ) → (Fin n → ℤ) := fun w ↦ w + z
  have hf_inj : Function.Injective f := fun a b h ↦ by simpa [f] using h
  have himg : f '' (intVecToEuclidean n ⁻¹' A) =
      intVecToEuclidean n ⁻¹' (intVecToEuclidean n z +ᵥ A) := by
    ext w; simp only [mem_image, mem_preimage, mem_vadd_set, vadd_eq_add, f]; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨intVecToEuclidean n a, ha, by rw [map_add, add_comm]⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨w - z, ?_, sub_add_cancel w z⟩
      rwa [show intVecToEuclidean n (w - z) = a by
        rw [map_sub]; exact sub_eq_iff_eq_add.mpr (by rw [← h, add_comm])]
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

/-- Lattice point count is invariant under negation. -/
theorem latticePointCount_neg (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    latticePointCount n (-A) = latticePointCount n A := by
  rw [latticePointCount_def, latticePointCount_def]
  have hpre : intVecToEuclidean n ⁻¹' (-A) = Neg.neg '' (intVecToEuclidean n ⁻¹' A) := by
    ext w; simp only [mem_preimage, Set.mem_neg, mem_image]; constructor
    · intro h; exact ⟨-w, by simpa [map_neg] using h, neg_neg w⟩
    · rintro ⟨u, hu, rfl⟩; simpa [map_neg] using hu
  rw [hpre, Set.ncard_image_of_injective _ neg_injective]

/-- Every bounded subset of `EuclideanSpace ℝ (Fin n)` meets `ℤ^n` in finitely many points. -/
theorem finite_preimage_intVecToEuclidean_of_isBounded {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    (intVecToEuclidean n ⁻¹' A).Finite := by
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  let B : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (Int.floor (-R)) (Int.ceil R)
  refine B.finite_toSet.subset fun z hz ↦ ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, B]; intro i
  have hi : |(z i : ℝ)| ≤ R := by
    have hnorm := PiLp.norm_apply_le (intVecToEuclidean n z) i
    rw [intVecToEuclidean_apply, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hR _ hz)
  rw [abs_le] at hi
  exact ⟨Int.floor_le_iff.mpr (by linarith [hi.1]), Int.le_ceil_iff.mpr (by linarith [hi.2])⟩

/-- Monotonicity of `latticePointCount` under inclusion into a bounded set. -/
theorem latticePointCount_mono {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) (hB : Bornology.IsBounded B) :
    latticePointCount n A ≤ latticePointCount n B :=
  Set.ncard_le_ncard (preimage_mono hAB) (finite_preimage_intVecToEuclidean_of_isBounded hB)

/-- For a bounded set `A`, `0 < latticePointCount n A` iff `A` contains an integer lattice point. -/
theorem latticePointCount_pos_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : Bornology.IsBounded A) :
    0 < latticePointCount n A ↔ ∃ z : Fin n → ℤ, intVecToEuclidean n z ∈ A := by
  rw [latticePointCount_def, Set.ncard_pos (finite_preimage_intVecToEuclidean_of_isBounded hA)]; rfl

private theorem measurable_intVecToEuclidean (n : ℕ) : Measurable (intVecToEuclidean n) :=
  measurable_of_countable _

private theorem measurableEmbedding_intVecToEuclidean (n : ℕ) :
    MeasurableEmbedding (intVecToEuclidean n) where
  injective := intVecToEuclidean_injective n
  measurable := measurable_intVecToEuclidean n
  measurableSet_image' _ _ := (Set.to_countable _ |>.image _).measurableSet

private theorem latticeMeasure_apply_eq_count {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    latticeMeasure n A = Measure.count (intVecToEuclidean n ⁻¹' A) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Set.range (intVecToEuclidean n)
  have hS_cnt : S.Countable := Set.countable_range _
  have hSc_zero : latticeMeasure n Sᶜ = 0 := by
    rw [latticeMeasure_def, Measure.map_apply (measurable_intVecToEuclidean n)
      hS_cnt.measurableSet.compl, show intVecToEuclidean n ⁻¹' Sᶜ = ∅ by ext z; simp [S],
      measure_empty]
  have hAS_meas : MeasurableSet (A ∩ S) := (hS_cnt.mono inter_subset_right).measurableSet
  have hle₁ : latticeMeasure n (A ∩ S) ≤ latticeMeasure n A := measure_mono inter_subset_left
  have hle₂ : latticeMeasure n A ≤ latticeMeasure n (A ∩ S) := by
    calc latticeMeasure n A
        ≤ latticeMeasure n (A ∩ S ∪ Sᶜ) := measure_mono fun x hx ↦ by
          by_cases hxS : x ∈ S <;> [exact Or.inl ⟨hx, hxS⟩; exact Or.inr hxS]
      _ ≤ latticeMeasure n (A ∩ S) + latticeMeasure n Sᶜ := measure_union_le _ _
      _ = latticeMeasure n (A ∩ S) := by rw [hSc_zero, add_zero]
  rw [le_antisymm hle₂ hle₁, latticeMeasure_def,
    Measure.map_apply (measurable_intVecToEuclidean n) hAS_meas]
  congr 1; ext z; simp [S]

/-- On any bounded set `A`, the real `latticeMeasure` equals `(latticePointCount n A : ℝ)`. -/
theorem latticeMeasure_real_eq_latticePointCount {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    (latticeMeasure n).real A = (latticePointCount n A : ℝ) := by
  have hfin := finite_preimage_intVecToEuclidean_of_isBounded hA
  rw [measureReal_def, latticeMeasure_apply_eq_count, Measure.count_apply_finite _ hfin,
    ENNReal.toReal_natCast, latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin]

/-- Integration against `latticeMeasure n` on a bounded set `A` equals the finite sum over
`intVecToEuclidean n ⁻¹' A`. -/
theorem setIntegral_latticeMeasure_eq_sum {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : (intVecToEuclidean n ⁻¹' A).Finite) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in A, f x ∂(latticeMeasure n) = ∑ z ∈ hfin.toFinset, f (intVecToEuclidean n z) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Set.range (intVecToEuclidean n)
  have hSc_zero : latticeMeasure n Sᶜ = 0 := by
    rw [latticeMeasure_apply_eq_count, show intVecToEuclidean n ⁻¹' Sᶜ = ∅ by ext z; simp [S],
      measure_empty]
  let F : Finset (EuclideanSpace ℝ (Fin n)) := hfin.toFinset.image (intVecToEuclidean n)
  have hF_eq : (F : Set (EuclideanSpace ℝ (Fin n))) = A ∩ S := by
    ext x; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
      mem_preimage, mem_inter_iff, mem_range, F, S]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨hzx ▸ hz, z, hzx⟩, fun ⟨hxA, z, hzx⟩ ↦ ⟨z, hzx ▸ hxA, hzx⟩⟩
  have hae : A =ᵐ[latticeMeasure n] (F : Set (EuclideanSpace ℝ (Fin n))) := by
    change ∀ᵐ x ∂latticeMeasure n, x ∈ A ↔ x ∈ (F : Set (EuclideanSpace ℝ (Fin n)))
    filter_upwards [ae_iff.mpr hSc_zero] with x hxS
    rw [hF_eq]; exact ⟨fun hxA ↦ ⟨hxA, hxS⟩, fun h ↦ h.1⟩
  have h_map : ∫ x in (F : Set (EuclideanSpace ℝ (Fin n))), f x ∂(latticeMeasure n) =
      ∫ z in intVecToEuclidean n ⁻¹' (F : Set (EuclideanSpace ℝ (Fin n))),
        f (intVecToEuclidean n z) ∂Measure.count := by
    rw [latticeMeasure_def, (measurableEmbedding_intVecToEuclidean n).setIntegral_map f _]
  have hpre_eq : intVecToEuclidean n ⁻¹' (F : Set (EuclideanSpace ℝ (Fin n))) =
      (hfin.toFinset : Set (Fin n → ℤ)) := by ext z; simp [F]
  have h_fin_int : IntegrableOn (fun z ↦ f (intVecToEuclidean n z))
      (hfin.toFinset : Set (Fin n → ℤ)) Measure.count := by
    rw [show (hfin.toFinset : Set (Fin n → ℤ)) = ⋃ z ∈ hfin.toFinset, {z} by ext z; simp,
      integrableOn_finset_iUnion]
    exact fun _ _ ↦ integrableOn_singleton (hx := by simp)
  rw [setIntegral_congr_set hae, h_map, hpre_eq, setIntegral_finset _ h_fin_int]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

end LatticeEnumerator

/-! ### Open symmetric unit cube `(-1, 1)^n` -/

section OpenSymmUnitCube

/-- The open symmetric unit cube `C_n = (-1, 1)^n` in `EuclideanSpace ℝ (Fin n)`. -/
def openSymmUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, |x i| < 1}

theorem openSymmUnitCube_def (n : ℕ) :
    openSymmUnitCube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| < 1} := rfl

@[simp, grind =]
theorem mem_openSymmUnitCube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openSymmUnitCube n ↔ ∀ i, |x i| < 1 := Iff.rfl

theorem zero_mem_openSymmUnitCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ openSymmUnitCube n := fun _ ↦ by simp

theorem neg_openSymmUnitCube (n : ℕ) : -openSymmUnitCube n = openSymmUnitCube n := by
  ext x; simp [mem_openSymmUnitCube_iff]

/-- The open symmetric unit cube `(-1, 1)^n` is open. -/
theorem isOpen_openSymmUnitCube (n : ℕ) : IsOpen (openSymmUnitCube n) := by
  rw [show openSymmUnitCube n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| < 1} from
    by ext x; simp [openSymmUnitCube]]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const

/-- The open symmetric unit cube `(-1, 1)^n` is contained in the closed cube `[-1, 1]^n`. -/
theorem openSymmUnitCube_subset_symmUnitCube (n : ℕ) :
    openSymmUnitCube n ⊆ symmUnitCube n := fun _ hx i ↦ (hx i).le

/-- The open symmetric unit cube `(-1, 1)^n` is bounded. -/
theorem isBounded_openSymmUnitCube (n : ℕ) : Bornology.IsBounded (openSymmUnitCube n) :=
  (isConvexBody_symmUnitCube n).isBounded.subset (openSymmUnitCube_subset_symmUnitCube n)

/-- The open symmetric unit cube `(-1, 1)^n` is convex. -/
theorem convex_openSymmUnitCube (n : ℕ) : Convex ℝ (openSymmUnitCube n) := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i| = |a * x i + b * y i| := rfl
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * 1 + b * 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy i
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha')
          (mul_le_mul_of_nonneg_left (hy i).le hb)
    _ = 1 := by linarith

/-- The topological closure of `openSymmUnitCube n` is `symmUnitCube n`. -/
theorem closure_openSymmUnitCube_eq_symmUnitCube (n : ℕ) :
    closure (openSymmUnitCube n) = symmUnitCube n := by
  refine Subset.antisymm (closure_minimal (openSymmUnitCube_subset_symmUnitCube n)
    (isConvexBody_symmUnitCube n).isClosed) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < Real.sqrt n + 1))
  set t : ℝ := 1 - 1 / ((k : ℝ) + 2)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    have h : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have ht1 : t < 1 := by dsimp [t]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  refine ⟨t • x, fun i ↦ by
    change |t * x i| < 1; rw [abs_mul, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_right ht0 (mem_symmUnitCube_iff.mp hx i)).trans_lt (by simpa using ht1),
    ?_⟩
  rw [dist_eq_norm, show x - t • x = (1 / ((k : ℝ) + 2)) • x by dsimp [t]; module,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hxnorm : ‖x‖ ≤ Real.sqrt n := by
    simpa [Metric.mem_closedBall, dist_zero_right] using symmUnitCube_subset_closedBall n hx
  have hdiv : (1 : ℝ) / ((k : ℝ) + 2) < ε / (Real.sqrt n + 1) := by
    calc (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
      _ < ε / (Real.sqrt n + 1) := by simpa using hk
  calc (1 : ℝ) / ((k : ℝ) + 2) * ‖x‖
      ≤ (1 : ℝ) / ((k : ℝ) + 2) * (Real.sqrt n + 1) :=
        mul_le_mul_of_nonneg_left (hxnorm.trans (by linarith)) (by positivity)
    _ < (ε / (Real.sqrt n + 1)) * (Real.sqrt n + 1) := mul_lt_mul_of_pos_right hdiv (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- The Lebesgue measure of the open symmetric unit cube `(-1, 1)^n` is `2 ^ n`. -/
theorem volume_openSymmUnitCube (n : ℕ) : volume (openSymmUnitCube n) = (2 : ℝ≥0∞) ^ n := by
  have hpre : openSymmUnitCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1) := by
    ext x; simp only [mem_openSymmUnitCube_iff, mem_preimage, mem_univ_pi, abs_lt]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The real Lebesgue volume of `openSymmUnitCube n` is `2 ^ n`. -/
theorem volumeReal_openSymmUnitCube (n : ℕ) : volume.real (openSymmUnitCube n) = (2 : ℝ) ^ n := by
  rw [measureReal_def, volume_openSymmUnitCube, ENNReal.toReal_pow]; norm_num

/-- The open symmetric unit cube `(-1, 1)^n` contains `0` as its unique integer lattice point. -/
theorem latticePointCount_openSymmUnitCube (n : ℕ) :
    latticePointCount n (openSymmUnitCube n) = 1 := by
  rw [latticePointCount_def]
  have hpre : intVecToEuclidean n ⁻¹' openSymmUnitCube n = {0} := by
    ext z; simp only [mem_preimage, mem_openSymmUnitCube_iff, intVecToEuclidean_apply,
      mem_singleton_iff]; constructor
    · intro hz; funext i
      have hlt : |(z i : ℝ)| < 1 := hz i
      rw [← Int.cast_abs, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_lt] at hlt
      have h0 : -1 < z i ∧ z i < 1 := abs_lt.mp hlt
      have hzero : z i = 0 := by omega
      exact hzero.trans (by simp)
    · rintro rfl i; simp
  rw [hpre, Set.ncard_singleton]

end OpenSymmUnitCube

/-! ### Unit-cube tiling and dilation / Riemann-sum asymptotics -/

section LatticeAsymptotics

/-- The half-open unit cube `[-1/2, 1/2)^n` whose integer translates tile `ℝ^n`. -/
def halfOpenUnitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, -(1 / 2 : ℝ) ≤ x i ∧ x i < 1 / 2}

theorem measurableSet_halfOpenUnitCube (n : ℕ) :
    MeasurableSet (halfOpenUnitCube n) := by
  rw [show halfOpenUnitCube n = ⋂ i : Fin n,
      (EuclideanSpace.proj i) ⁻¹' Set.Ico (-(1 / 2 : ℝ)) (1 / 2) from by
    ext x; simp [halfOpenUnitCube, Set.mem_Ico]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

theorem volume_halfOpenUnitCube (n : ℕ) :
    volume (halfOpenUnitCube n) = 1 := by
  have hpre : halfOpenUnitCube n = (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹'
      Set.univ.pi (fun _ : Fin n ↦ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x; simp only [halfOpenUnitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, Set.mem_Ico]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ico, sub_neg_eq_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.ofReal_one, Finset.prod_const_one]

theorem norm_le_sqrt_of_mem_halfOpenUnitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ halfOpenUnitCube n) : ‖x‖ ≤ Real.sqrt n := by
  have hsub : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n) := by
    refine symmUnitCube_subset_closedBall n fun i ↦ ?_
    rw [abs_le]
    exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub

/-- Coordinatewise nearest-integer cell `z ∈ ℤ^n` such that `x ∈ z + [-1/2, 1/2)^n`. -/
noncomputable def floorCell (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i ↦ ⌊x i + 1 / 2⌋

theorem sub_intVecToEuclidean_floorCell_mem_halfOpenUnitCube {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    x - intVecToEuclidean n (floorCell n x) ∈ halfOpenUnitCube n := fun i ↦ by
  change -(1 / 2 : ℝ) ≤ x i - (⌊x i + 1 / 2⌋ : ℝ) ∧ x i - (⌊x i + 1 / 2⌋ : ℝ) < 1 / 2
  exact ⟨by linarith [Int.floor_le (x i + 1 / 2)],
    by linarith [Int.lt_floor_add_one (x i + 1 / 2)]⟩

private theorem mem_vadd_set_sub_iff {E : Type*} [AddCommGroup E] {a x : E} {S : Set E} :
    x ∈ a +ᵥ S ↔ x - a ∈ S := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

theorem mem_vadd_halfOpenUnitCube_iff_eq_floorCell {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {z : Fin n → ℤ} :
    x ∈ intVecToEuclidean n z +ᵥ halfOpenUnitCube n ↔ z = floorCell n x := by
  rw [mem_vadd_set_sub_iff]
  constructor
  · intro hx
    funext i
    have hi := hx i
    change -(1 / 2 : ℝ) ≤ x i - (z i : ℝ) ∧ x i - (z i : ℝ) < 1 / 2 at hi
    exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  · rintro rfl
    exact sub_intVecToEuclidean_floorCell_mem_halfOpenUnitCube x

theorem pairwise_disjoint_vadd_halfOpenUnitCube (n : ℕ) :
    Pairwise (fun z w : Fin n → ℤ ↦
      Disjoint (intVecToEuclidean n z +ᵥ halfOpenUnitCube n)
        (intVecToEuclidean n w +ᵥ halfOpenUnitCube n)) := by
  intro z w hzw
  rw [Set.disjoint_left]
  intro x hxz hxw
  rw [mem_vadd_halfOpenUnitCube_iff_eq_floorCell] at hxz hxw
  exact hzw (hxz.trans hxw.symm)

private theorem card_mul_le_volume_real_of_lattice_cells {n : ℕ}
    {F : Finset (Fin n → ℤ)} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : volume S ≠ ∞)
    (hsub : ∀ z ∈ F, intVecToEuclidean n z +ᵥ halfOpenUnitCube n ⊆ S) :
    (F.card : ℝ) ≤ volume.real S := by
  have hmeas : ∀ z ∈ F, MeasurableSet (intVecToEuclidean n z +ᵥ halfOpenUnitCube n) := fun z _ ↦
    (measurableSet_halfOpenUnitCube n).const_vadd _
  have hdisj : PairwiseDisjoint (F : Set (Fin n → ℤ))
      (fun z ↦ intVecToEuclidean n z +ᵥ halfOpenUnitCube n) := fun _ _ _ _ hzw ↦
    pairwise_disjoint_vadd_halfOpenUnitCube n hzw
  have hvol : (F.card : ℝ≥0∞) ≤ volume S := by
    calc (F.card : ℝ≥0∞)
        = ∑ _z ∈ F, (1 : ℝ≥0∞) := by simp
      _ = ∑ z ∈ F, volume (intVecToEuclidean n z +ᵥ halfOpenUnitCube n) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [measure_vadd, volume_halfOpenUnitCube]
      _ = volume (⋃ z ∈ F, intVecToEuclidean n z +ᵥ halfOpenUnitCube n) := by
          rw [measure_biUnion_finset hdisj hmeas]
      _ ≤ volume S := measure_mono (Set.iUnion₂_subset hsub)
  simpa [measureReal_def] using ENNReal.toReal_mono hS hvol

private theorem volume_real_le_card_of_cover_cells {n : ℕ}
    {F : Finset (Fin n → ℤ)} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hsub : S ⊆ ⋃ z ∈ F, intVecToEuclidean n z +ᵥ halfOpenUnitCube n) :
    volume.real S ≤ (F.card : ℝ) := by
  have hvol : volume S ≤ (F.card : ℝ≥0∞) := by
    calc volume S
        ≤ volume (⋃ z ∈ F, intVecToEuclidean n z +ᵥ halfOpenUnitCube n) := measure_mono hsub
      _ ≤ ∑ z ∈ F, volume (intVecToEuclidean n z +ᵥ halfOpenUnitCube n) :=
          measure_biUnion_finset_le _ _
      _ = (F.card : ℝ≥0∞) := by simp [measure_vadd, volume_halfOpenUnitCube]
  simpa [measureReal_def] using ENNReal.toReal_mono (ENNReal.natCast_ne_top F.card) hvol

private theorem volumeReal_smul_euclidean {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (r • S) = r ^ n * volume.real S := by
  simpa [finrank_euclideanSpace_fin] using volumeReal_smul_nonneg hr S

/-- Dilation lattice-point asymptotics for `r • K + M`: if `K ⊆ EuclideanSpace ℝ (Fin n)` is
bounded with `volume (frontier K) = 0` (in particular, any compact convex set) and `M` is bounded
with `0 ∈ M`, then `G_n(r • K + M) / r^n → volume.real K` as `r → ∞`. -/
theorem tendsto_latticePointCount_smul_add_div_rpow {n : ℕ}
    {K M : Set (EuclideanSpace ℝ (Fin n))} (hKb : Bornology.IsBounded K)
    (hKfront : volume (frontier K) = 0) (hMb : Bornology.IsBounded M)
    (h0M : (0 : EuclideanSpace ℝ (Fin n)) ∈ M) :
    Tendsto (fun r : ℝ ↦ (latticePointCount n (r • K + M) : ℝ) / r ^ n)
      atTop (𝓝 (volume.real K)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · have hK_univ : K = Set.univ := Subsingleton.eq_univ_of_nonempty hKne
      have hsum_univ : ∀ r : ℝ, r • K + M = Set.univ := fun r ↦
        Subsingleton.eq_univ_of_nonempty (hKne.smul_set.add ⟨0, h0M⟩)
      have hcount : ∀ r : ℝ, latticePointCount 0 (r • K + M) = 1 := fun r ↦ by
        rw [hsum_univ r, latticePointCount_def]
        have hpre : intVecToEuclidean 0 ⁻¹' Set.univ = ({0} : Set (Fin 0 → ℤ)) := by
          ext z; simp [Subsingleton.elim z 0]
        rw [hpre, Set.ncard_singleton]
      simp_rw [hcount, pow_zero, div_one, Nat.cast_one]
      have hvol1 : volume.real K = 1 := by
        rw [hK_univ, measureReal_def]
        have heq : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = symmUnitCube 0 :=
          (Subsingleton.eq_univ_of_nonempty ⟨0, fun i ↦ Fin.elim0 i⟩).symm
        rw [heq, volume_symmUnitCube 0, pow_zero, ENNReal.toReal_one]
      rw [hvol1]
      exact tendsto_const_nhds
  obtain ⟨R_M, _, hR_M⟩ := hMb.exists_pos_norm_lt
  let C : ℝ := R_M + Real.sqrt n
  have hC_pos : 0 < C := by positivity
  let U : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    closure K + Metric.closedBall 0 (C / ((k : ℝ) + 1))
  let L : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    {y ∈ interior K | Metric.ball y (C / ((k : ℝ) + 1)) ⊆ interior K}
  have hU_antitone : Antitone U := fun a b hab x hx ↦ by
    obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.mp hx
    refine ⟨y, hy, w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    exact hw.trans (div_le_div_of_nonneg_left hC_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hU_compact : ∀ k : ℕ, IsCompact (U k) := fun k ↦
    hKb.isCompact_closure.add (isCompact_closedBall 0 _)
  have hU_iInter : (⋂ k : ℕ, U k) = closure K := by
    refine Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun k x hx ↦
      ⟨x, hx, 0, Metric.mem_closedBall_self (by positivity), add_zero x⟩)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) hC_pos)
    obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.mp (Set.mem_iInter.mp hx k)
    have hlt : C / ((k : ℝ) + 1) < ε / 2 := by
      have hk' : 1 / ((k : ℝ) + 1) < (ε / 2) / C := by simpa using hk
      calc C / ((k : ℝ) + 1) = C * (1 / ((k : ℝ) + 1)) := by ring
        _ < C * ((ε / 2) / C) := mul_lt_mul_of_pos_left hk' hC_pos
        _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
    obtain ⟨z, hzK, hzy⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
    refine ⟨z, hzK, ?_⟩
    calc dist (y + w) z ≤ dist (y + w) y + dist y z := dist_triangle _ y _
      _ = ‖w‖ + dist y z := by rw [dist_eq_norm, add_sub_cancel_left]
      _ < ε / 2 + ε / 2 := add_lt_add
          ((by simpa [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ _).trans_lt hlt)
          hzy
      _ = ε := add_halves ε
  have hU_tendsto :
      Tendsto (fun k : ℕ ↦ volume.real (U k)) atTop (𝓝 (volume.real K)) := by
    have hvol_cl : volume.real (closure K) = volume.real K := by
      rw [measureReal_def, measureReal_def, measure_congr (closure_ae_eq_of_null_frontier hKfront)]
    rw [← hvol_cl]
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun k ↦ (hU_compact k).measurableSet.nullMeasurableSet) hU_antitone
      ⟨0, (hU_compact 0).measure_lt_top.ne⟩
    rw [hU_iInter] at ht
    exact (ENNReal.continuousAt_toReal hKb.isCompact_closure.measure_lt_top.ne).tendsto.comp ht
  have hL_monotone : Monotone L := fun a b hab y ⟨hy, hball⟩ ↦
    ⟨hy, Subset.trans (Metric.ball_subset_ball (div_le_div_of_nonneg_left hC_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 1))) hball⟩
  have hL_iUnion : (⋃ k : ℕ, L k) = interior K := by
    refine Subset.antisymm (Set.iUnion_subset fun _ y hy ↦ hy.1) fun y hy ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hC_pos)
    have hlt : C / ((k : ℝ) + 1) < ε := by
      have hk' : 1 / ((k : ℝ) + 1) < ε / C := by simpa using hk
      calc C / ((k : ℝ) + 1) = C * (1 / ((k : ℝ) + 1)) := by ring
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hk' hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact Set.mem_iUnion.mpr ⟨k, hy, (Metric.ball_subset_ball hlt.le).trans hball⟩
  have hL_tendsto :
      Tendsto (fun k : ℕ ↦ volume.real (L k)) atTop (𝓝 (volume.real K)) := by
    have hvol_int : volume.real (interior K) = volume.real K := by
      rw [measureReal_def, measureReal_def, measure_interior_of_null_frontier hKfront]
    rw [← hvol_int]
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hL_monotone
    rw [hL_iUnion] at ht
    have hfin_int : volume (interior K) ≠ ∞ :=
      ne_top_of_le_ne_top hKb.isCompact_closure.measure_lt_top.ne
        (measure_mono (interior_subset.trans subset_closure))
    exact (ENNReal.continuousAt_toReal hfin_int).tendsto.comp ht
  have h_upper : ∀ (k : ℕ) (r : ℝ), ((k : ℝ) + 1) ≤ r →
      (latticePointCount n (r • K + M) : ℝ) / r ^ n ≤ volume.real (U k) := by
    intro k r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
    have hfin := finite_preimage_intVecToEuclidean_of_isBounded ((hKb.smul₀ r).add hMb)
    rw [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin]
    have hsub : ∀ z ∈ hfin.toFinset,
        intVecToEuclidean n z +ᵥ halfOpenUnitCube n ⊆ r • U k := by
      intro z hz w hw
      rw [Set.Finite.mem_toFinset, mem_preimage] at hz
      obtain ⟨_, ⟨x, hxK, rfl⟩, m, hmM, hzm⟩ := Set.mem_add.mp hz
      rw [mem_vadd_set_sub_iff] at hw
      refine ⟨x + r⁻¹ • (m + (w - intVecToEuclidean n z)), ?_, ?_⟩
      · refine ⟨x, subset_closure hxK, r⁻¹ • (m + (w - intVecToEuclidean n z)), ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hmw : ‖m + (w - intVecToEuclidean n z)‖ ≤ C :=
          (norm_add_le _ _).trans (add_le_add (hR_M m hmM).le
            (norm_le_sqrt_of_mem_halfOpenUnitCube hw))
        calc r⁻¹ * ‖m + (w - intVecToEuclidean n z)‖
            ≤ r⁻¹ * C := mul_le_mul_of_nonneg_left hmw (by positivity)
          _ = C / r := by ring
          _ ≤ C / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hC_pos.le (by positivity) hr
      · change r • (x + r⁻¹ • (m + (w - intVecToEuclidean n z))) = w
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        have hrx : r • x + m = intVecToEuclidean n z := hzm
        rw [← add_assoc, hrx]
        abel
    have hcard := card_mul_le_volume_real_of_lattice_cells
      ((hU_compact k).smul r).measure_lt_top.ne hsub
    rw [volumeReal_smul_euclidean hr_pos.le] at hcard
    exact (div_le_iff₀' (pow_pos hr_pos n)).mpr hcard
  have h_lower : ∀ (k : ℕ) (r : ℝ), ((k : ℝ) + 1) ≤ r →
      volume.real (L k) ≤ (latticePointCount n (r • K + M) : ℝ) / r ^ n := by
    intro k r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
    have hfin := finite_preimage_intVecToEuclidean_of_isBounded ((hKb.smul₀ r).add hMb)
    rw [latticePointCount_def, Set.ncard_eq_toFinset_card _ hfin]
    have hcover : r • L k ⊆ ⋃ z ∈ hfin.toFinset, intVecToEuclidean n z +ᵥ halfOpenUnitCube n := by
      intro x hx
      obtain ⟨y, hyLk, rfl⟩ := Set.mem_smul_set.mp hx
      refine Set.mem_iUnion₂.mpr ⟨floorCell n (r • y), ?_,
        mem_vadd_halfOpenUnitCube_iff_eq_floorCell.mpr rfl⟩
      rw [Set.Finite.mem_toFinset, mem_preimage]
      let z := floorCell n (r • y)
      have hdist : dist (r⁻¹ • intVecToEuclidean n z) y < C / ((k : ℝ) + 1) := by
        rw [dist_eq_norm, show r⁻¹ • intVecToEuclidean n z - y =
            -(r⁻¹ • (r • y - intVecToEuclidean n z)) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hle_sqrt := norm_le_sqrt_of_mem_halfOpenUnitCube
          (sub_intVecToEuclidean_floorCell_mem_halfOpenUnitCube (r • y))
        calc r⁻¹ * ‖r • y - intVecToEuclidean n z‖
            ≤ r⁻¹ * Real.sqrt n := mul_le_mul_of_nonneg_left hle_sqrt (by positivity)
          _ < r⁻¹ * C := mul_lt_mul_of_pos_left (by dsimp [C]; linarith) (inv_pos.mpr hr_pos)
          _ = C / r := by ring
          _ ≤ C / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hC_pos.le (by positivity) hr
      have hyK : r⁻¹ • intVecToEuclidean n z ∈ K :=
        interior_subset (hyLk.2 (Metric.mem_ball.mpr hdist))
      refine ⟨intVecToEuclidean n z, ⟨r⁻¹ • intVecToEuclidean n z, hyK, ?_⟩, 0, h0M, add_zero _⟩
      change r • (r⁻¹ • intVecToEuclidean n z) = intVecToEuclidean n z
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hvol := volume_real_le_card_of_cover_cells hcover
    rw [volumeReal_smul_euclidean hr_pos.le] at hvol
    exact (le_div_iff₀' (pow_pos hr_pos n)).mpr hvol
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hU_tendsto) ε hε
  obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hL_tendsto) ε hε
  let k := max k₁ k₂
  refine ⟨(k : ℝ) + 1, fun r hr ↦ ?_⟩
  have h1 := hk₁ k (le_max_left k₁ k₂)
  have h2 := hk₂ k (le_max_right k₁ k₂)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  exact ⟨by linarith [h_lower k r hr], by linarith [h_upper k r hr]⟩

/-- Dilation lattice-point asymptotics without offset (`M = {0}`): if `K ⊆ EuclideanSpace ℝ (Fin n)`
is bounded with `volume (frontier K) = 0` (in particular, any compact convex set), then
`G_n(r • K) / r^n → volume.real K` as `r → ∞`. -/
theorem tendsto_latticePointCount_smul_div_rpow {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKb : Bornology.IsBounded K)
    (hKfront : volume (frontier K) = 0) :
    Tendsto (fun r : ℝ ↦ (latticePointCount n (r • K) : ℝ) / r ^ n)
      atTop (𝓝 (volume.real K)) := by
  simpa using tendsto_latticePointCount_smul_add_div_rpow hKb hKfront
    Bornology.isBounded_singleton (Set.mem_singleton 0)

/-- Dilation lattice-point asymptotics for convex sets: for any bounded convex set `K`,
`G_n(r • K) / r^n → volume.real K` as `r → ∞`. -/
theorem tendsto_latticePointCount_smul_div_rpow_of_convex {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : Convex ℝ K) (hKb : Bornology.IsBounded K) :
    Tendsto (fun r : ℝ ↦ (latticePointCount n (r • K) : ℝ) / r ^ n)
      atTop (𝓝 (volume.real K)) :=
  tendsto_latticePointCount_smul_div_rpow hKb (hKc.addHaar_frontier volume)

/-- Riemann-sum lattice-integral limit: if `K ⊆ EuclideanSpace ℝ (Fin n)` is bounded with
`volume (frontier K) = 0` and `f` is continuous on `closure K`, then
`(∫ x in r • K, f (r⁻¹ • x) ∂(latticeMeasure n)) / r^n → ∫ x in K, f x` as `r → ∞`. -/
theorem tendsto_integral_latticeMeasure_smul_div_rpow {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKb : Bornology.IsBounded K)
    (hKfront : volume (frontier K) = 0) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContinuousOn f (closure K)) :
    Tendsto (fun r : ℝ ↦ (∫ x in r • K, f (r⁻¹ • x) ∂(latticeMeasure n)) / r ^ n)
      atTop (𝓝 (∫ x in K, f x)) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · have hK_univ : K = Set.univ := Subsingleton.eq_univ_of_nonempty hKne
      have hrK : ∀ r : ℝ, r • K = Set.univ := fun r ↦
        Subsingleton.eq_univ_of_nonempty hKne.smul_set
      have hint_K : ∫ x in K, f x = f 0 := by
        rw [hK_univ, setIntegral_univ]
        have heq : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = symmUnitCube 0 :=
          (Subsingleton.eq_univ_of_nonempty ⟨0, fun i ↦ Fin.elim0 i⟩).symm
        have hconst : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
        rw [hconst, integral_const, smul_eq_mul]
        have hvol1 : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
          rw [heq, volumeReal_symmUnitCube 0, pow_zero]
        rw [hvol1, one_mul]
      rw [hint_K]
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun r _ ↦ ?_⟩)
      have hfin : (intVecToEuclidean 0 ⁻¹' (r • K)).Finite :=
        finite_preimage_intVecToEuclidean_of_isBounded (hKb.smul₀ r)
      have hconst_int : (fun x : EuclideanSpace ℝ (Fin 0) ↦ f (r⁻¹ • x)) = f :=
        funext fun x ↦ congrArg f (Subsingleton.elim _ _)
      have h_eq : (∫ x in r • K, f (r⁻¹ • x) ∂(latticeMeasure 0)) / r ^ 0 = f 0 := by
        rw [hconst_int, setIntegral_latticeMeasure_eq_sum hfin, pow_zero, div_one]
        have hto : hfin.toFinset = ({0} : Finset (Fin 0 → ℤ)) := by
          ext z
          simp only [Set.Finite.mem_toFinset, mem_preimage, hrK r, mem_univ, Finset.mem_singleton,
            true_iff]
          exact Subsingleton.elim z 0
        rw [hto, Finset.sum_singleton]
        exact congrArg f (Subsingleton.elim _ 0)
      exact h_eq.symm
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  have hcl_cpt : IsCompact (closure K) := hKb.isCompact_closure
  obtain ⟨M_f, hM_f⟩ := hcl_cpt.exists_bound_of_continuousOn hf
  obtain ⟨x_k, hx_k⟩ := hKne
  have hM_f_nn : 0 ≤ M_f := (norm_nonneg (f x_k)).trans (hM_f x_k (subset_closure hx_k))
  let R : ℝ := Real.sqrt n + 1
  have hR_pos : 0 < R := by positivity
  let B : Set (EuclideanSpace ℝ (Fin n)) := closure K + Metric.closedBall 0 1
  have hB_cpt : IsCompact B := hcl_cpt.add (isCompact_closedBall 0 1)
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := B.indicator fun _ ↦ M_f
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hB_cpt.measure_lt_top.ne).integrable_indicator hB_cpt.measurableSet
  let g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun r y ↦
    let z := floorCell n (r • y)
    if intVecToEuclidean n z ∈ r • K then f (r⁻¹ • intVecToEuclidean n z) else 0
  have hsmul_eq : ∀ (r : ℝ), 0 < r → ∀ (a b : EuclideanSpace ℝ (Fin n)),
      r⁻¹ • a = r⁻¹ • b → a = b := fun r hr_pos a b h ↦ by
    have h1 : r • (r⁻¹ • a) = r • (r⁻¹ • b) := congrArg (r • ·) h
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, one_smul] at h1
  have hg_int_eq : ∀ r : ℝ, R ≤ r →
      (∫ x in r • K, f (r⁻¹ • x) ∂(latticeMeasure n)) / r ^ n = ∫ y, g r y ∂volume := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr
    have hfin := finite_preimage_intVecToEuclidean_of_isBounded (hKb.smul₀ r)
    rw [setIntegral_latticeMeasure_eq_sum hfin]
    let Q_r : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun z ↦
      r⁻¹ • (intVecToEuclidean n z +ᵥ halfOpenUnitCube n)
    have hQ_meas : ∀ z, MeasurableSet (Q_r z) := fun z ↦
      ((measurableSet_halfOpenUnitCube n).const_vadd _).const_smul₀ r⁻¹
    have hQ_disj : PairwiseDisjoint (hfin.toFinset : Set (Fin n → ℤ)) Q_r := by
      intro z _ w _ hzw
      change Disjoint (Q_r z) (Q_r w)
      rw [Set.disjoint_left]
      intro y hyz hyw
      obtain ⟨uz, huz, rfl⟩ := Set.mem_smul_set.mp hyz
      obtain ⟨uw, huw, hyeq⟩ := Set.mem_smul_set.mp hyw
      have hru : uz = uw := hsmul_eq r hr_pos uz uw hyeq.symm
      rw [← hru] at huw
      exact Set.disjoint_left.mp (pairwise_disjoint_vadd_halfOpenUnitCube n hzw) huz huw
    have hQ_vol : ∀ z, volume.real (Q_r z) = (r ^ n)⁻¹ := fun z ↦ by
      rw [volumeReal_smul_euclidean (inv_nonneg.mpr hr_pos.le), inv_pow,
        measureReal_def, measure_vadd, volume_halfOpenUnitCube, ENNReal.toReal_one, mul_one]
    have hg_supp : g r = (⋃ z ∈ hfin.toFinset, Q_r z).indicator (g r) := by
      ext y
      by_cases hy : y ∈ ⋃ z ∈ hfin.toFinset, Q_r z
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        dsimp [g]
        split_ifs with hmem
        · exfalso
          apply hy
          refine Set.mem_iUnion₂.mpr ⟨floorCell n (r • y), ?_, ?_⟩
          · simpa [Set.Finite.mem_toFinset, mem_preimage] using hmem
          · refine ⟨r • y, mem_vadd_halfOpenUnitCube_iff_eq_floorCell.mpr rfl, ?_⟩
            change r⁻¹ • (r • y) = y
            rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        · rfl
    have hg_on_cell : ∀ z ∈ hfin.toFinset, ∀ y ∈ Q_r z,
        g r y = f (r⁻¹ • intVecToEuclidean n z) := by
      intro z hz y hy
      obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hy
      have hru : r • (r⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      have hfl : floorCell n u = z := (mem_vadd_halfOpenUnitCube_iff_eq_floorCell.mp hu).symm
      rw [Set.Finite.mem_toFinset, mem_preimage] at hz
      dsimp [g]
      rw [hru, hfl]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hz h
    have hg_cell_int : ∀ z ∈ hfin.toFinset, IntegrableOn (g r) (Q_r z) volume := by
      intro z hz
      have hfin_Q : volume (Q_r z) ≠ ∞ := by
        rw [Measure.addHaar_smul volume r⁻¹ _, measure_vadd, volume_halfOpenUnitCube, mul_one]
        exact ENNReal.ofReal_ne_top
      exact (integrableOn_const hfin_Q).congr_fun
        (fun y hy ↦ (hg_on_cell z hz y hy).symm) (hQ_meas z)
    rw [hg_supp, integral_indicator (Finset.measurableSet_biUnion _ fun z _ ↦ hQ_meas z),
      integral_biUnion_finset hfin.toFinset (fun z _ ↦ hQ_meas z) hQ_disj hg_cell_int]
    have hsum_cells : ∑ z ∈ hfin.toFinset, ∫ y in Q_r z, g r y ∂volume =
        (r ^ n)⁻¹ * ∑ z ∈ hfin.toFinset, f (r⁻¹ • intVecToEuclidean n z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [setIntegral_congr_fun (hQ_meas z) (hg_on_cell z hz), setIntegral_const, smul_eq_mul,
        hQ_vol z]
    rw [hsum_cells, div_eq_inv_mul]
  have hg_meas : ∀ᶠ r in atTop, AEStronglyMeasurable (g r) volume := by
    refine eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr
    have hfin := finite_preimage_intVecToEuclidean_of_isBounded (hKb.smul₀ r)
    let Q_r : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun z ↦
      r⁻¹ • (intVecToEuclidean n z +ᵥ halfOpenUnitCube n)
    have hQ_meas : ∀ z, MeasurableSet (Q_r z) := fun z ↦
      ((measurableSet_halfOpenUnitCube n).const_vadd _).const_smul₀ r⁻¹
    have hsum_eq : g r =
        ∑ z ∈ hfin.toFinset, (Q_r z).indicator (fun _ ↦ f (r⁻¹ • intVecToEuclidean n z)) := by
      ext y
      rw [Finset.sum_apply]
      by_cases hmem : intVecToEuclidean n (floorCell n (r • y)) ∈ r • K
      · let z₀ := floorCell n (r • y)
        have hyz₀ : y ∈ Q_r z₀ := ⟨r • y, mem_vadd_halfOpenUnitCube_iff_eq_floorCell.mpr rfl, by
          change r⁻¹ • (r • y) = y
          rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]⟩
        have hz₀_fin : z₀ ∈ hfin.toFinset := by
          simpa [Set.Finite.mem_toFinset, mem_preimage] using hmem
        have honly : ∀ z ∈ hfin.toFinset, z ≠ z₀ → y ∉ Q_r z := by
          intro z _ hne ⟨u, hu, heq⟩
          have hu' : u = r • y := by
            have h1 : r • (r⁻¹ • u) = r • y := congrArg (r • ·) heq
            rwa [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] at h1
          rw [hu'] at hu
          exact hne (mem_vadd_halfOpenUnitCube_iff_eq_floorCell.mp hu)
        rw [Finset.sum_eq_single z₀ (fun z hz hne ↦ Set.indicator_of_notMem (honly z hz hne) _)
          (fun hnot ↦ absurd hz₀_fin hnot), Set.indicator_of_mem hyz₀]
        simp [g, z₀, hmem]
      · have hnone : ∀ z ∈ hfin.toFinset, y ∉ Q_r z := by
          intro z hz ⟨u, hu, heq⟩
          have hu' : u = r • y := by
            have h1 : r • (r⁻¹ • u) = r • y := congrArg (r • ·) heq
            rwa [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] at h1
          rw [hu'] at hu
          have hzeq := mem_vadd_halfOpenUnitCube_iff_eq_floorCell.mp hu
          rw [Set.Finite.mem_toFinset, mem_preimage] at hz
          exact hmem (hzeq ▸ hz)
        rw [Finset.sum_eq_zero fun z hz ↦ Set.indicator_of_notMem (hnone z hz) _]
        simp [g, hmem]
    rw [hsum_eq]
    exact Finset.aestronglyMeasurable_sum _ fun z _ ↦
      (aestronglyMeasurable_const.indicator (hQ_meas z))
  have hg_bound : ∀ᶠ r in atTop, ∀ᵐ y ∂volume, ‖g r y‖ ≤ bound y := by
    refine eventually_atTop.mpr ⟨R, fun r hr ↦ ae_of_all _ fun y ↦ ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hR_pos hr
    dsimp [g]
    split_ifs with hmem
    · obtain ⟨x, hxK, hx⟩ := Set.mem_smul_set.mp hmem
      have h_in_cl : r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) ∈ closure K := by
        rw [← hx, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        exact subset_closure hxK
      have hyB : y ∈ B := by
        refine ⟨r⁻¹ • intVecToEuclidean n (floorCell n (r • y)), h_in_cl,
          y - r⁻¹ • intVecToEuclidean n (floorCell n (r • y)), ?_, by abel_nf⟩
        rw [Metric.mem_closedBall, dist_zero_right,
          show y - r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) =
            r⁻¹ • (r • y - intVecToEuclidean n (floorCell n (r • y))) by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul],
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hsq : ‖r • y - intVecToEuclidean n (floorCell n (r • y))‖ ≤ Real.sqrt n :=
          norm_le_sqrt_of_mem_halfOpenUnitCube
            (sub_intVecToEuclidean_floorCell_mem_halfOpenUnitCube (r • y))
        calc r⁻¹ * ‖r • y - intVecToEuclidean n (floorCell n (r • y))‖
            ≤ r⁻¹ * Real.sqrt n := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ ≤ R⁻¹ * Real.sqrt n := mul_le_mul_of_nonneg_right
              (inv_anti₀ hR_pos hr) (Real.sqrt_nonneg n)
          _ ≤ 1 := by rw [inv_mul_le_iff₀ hR_pos, mul_one]; dsimp [R]; linarith
      dsimp [bound]
      rw [Set.indicator_of_mem hyB]
      exact hM_f _ h_in_cl
    · simp [bound, Set.indicator_nonneg (fun _ _ ↦ hM_f_nn) y]
  have hcell_dist_lt : ∀ (y : EuclideanSpace ℝ (Fin n)) (δ : ℝ), 0 < δ → ∀ (r : ℝ),
      (Real.sqrt n + 1) / δ ≤ r →
      dist (r⁻¹ • intVecToEuclidean n (floorCell n (r • y))) y < δ := by
    intro y δ hδ r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
    rw [dist_eq_norm, show r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) - y =
        -(r⁻¹ • (r • y - intVecToEuclidean n (floorCell n (r • y)))) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : ‖r • y - intVecToEuclidean n (floorCell n (r • y))‖ ≤ Real.sqrt n :=
      norm_le_sqrt_of_mem_halfOpenUnitCube
        (sub_intVecToEuclidean_floorCell_mem_halfOpenUnitCube (r • y))
    have hmul : Real.sqrt n + 1 ≤ r * δ := (div_le_iff₀ hδ).mp hr
    calc r⁻¹ * ‖r • y - intVecToEuclidean n (floorCell n (r • y))‖
        ≤ r⁻¹ * Real.sqrt n := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ < r⁻¹ * (Real.sqrt n + 1) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hr_pos)
      _ ≤ r⁻¹ * (r * δ) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  have hg_lim : ∀ᵐ y ∂volume,
      Tendsto (fun r : ℝ ↦ g r y) atTop (𝓝 ((closure K).indicator f y)) := by
    have hae_front : ∀ᵐ y ∂volume, y ∉ frontier K := by
      rw [ae_iff]
      exact measure_mono_null (fun y hy ↦ by simpa using hy) hKfront
    filter_upwards [hae_front] with y hy_not_front
    by_cases hy_cl : y ∈ closure K
    · have hy_int : y ∈ interior K := by
        by_contra hnot
        exact hy_not_front ⟨hy_cl, hnot⟩
      rw [Set.indicator_of_mem hy_cl]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
      have hcont_y : ContinuousWithinAt f (closure K) y := hf y hy_cl
      have hz_tend : Tendsto (fun r : ℝ ↦ r⁻¹ • intVecToEuclidean n (floorCell n (r • y)))
          atTop (𝓝 y) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        exact ⟨(Real.sqrt n + 1) / ε, fun r hr ↦ hcell_dist_lt y ε hε r hr⟩
      have h_ev_in : ∀ᶠ r : ℝ in atTop,
          r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) ∈ K ∧
          r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) ∈ closure K := by
        have hball_ev : ∀ᶠ r : ℝ in atTop,
            dist (r⁻¹ • intVecToEuclidean n (floorCell n (r • y))) y < δ :=
          hz_tend (Metric.ball_mem_nhds y hδ)
        filter_upwards [hball_ev] with r hr
        have hmemK : r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) ∈ K :=
          interior_subset (hball (Metric.mem_ball.mpr hr))
        exact ⟨hmemK, subset_closure hmemK⟩
      have h_g_eq : ∀ᶠ r in atTop,
          g r y = f (r⁻¹ • intVecToEuclidean n (floorCell n (r • y))) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ), h_ev_in] with r hr1 ⟨hrK, _⟩
        have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
        exact ite_eq_left_iff.mpr fun hnot ↦
          absurd ⟨r⁻¹ • intVecToEuclidean n (floorCell n (r • y)), hrK, by
            change r • (r⁻¹ • _) = _
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩ hnot
      have hlim_f : Tendsto (fun r : ℝ ↦ f (r⁻¹ • intVecToEuclidean n (floorCell n (r • y))))
          atTop (𝓝 (f y)) :=
        hcont_y.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hz_tend (h_ev_in.mono fun _ h ↦ h.2))
      exact hlim_f.congr' (h_g_eq.mono fun _ h ↦ h.symm)
    · rw [Set.indicator_of_notMem hy_cl]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_cl
      have h_ev : ∀ᶠ r in atTop, g r y = 0 := by
        filter_upwards [eventually_ge_atTop ((Real.sqrt n + 1) / δ)] with r hr
        have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
        dsimp [g]
        split_ifs with hmem
        · exfalso
          obtain ⟨x, hxK, hx⟩ := Set.mem_smul_set.mp hmem
          have hnotin : r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) ∉ closure K :=
            hball (Metric.mem_ball.mpr (hcell_dist_lt y δ hδ r hr))
          have hin : r⁻¹ • intVecToEuclidean n (floorCell n (r • y)) ∈ closure K := by
            rw [← hx, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
            exact subset_closure hxK
          exact hnotin hin
        · rfl
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hg_meas hg_bound hbound_int hg_lim
  have hint_eq : ∫ y, (closure K).indicator f y ∂volume = ∫ x in K, f x ∂volume := by
    rw [integral_indicator hcl_cpt.measurableSet,
      setIntegral_congr_set (closure_ae_eq_of_null_frontier hKfront).symm]
  rw [hint_eq] at hlim
  exact hlim.congr' (eventually_atTop.mpr ⟨R, fun r hr ↦ (hg_int_eq r hr).symm⟩)

end LatticeAsymptotics

end Convex
