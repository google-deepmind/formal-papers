module

public import PaperLib.Analysis.Gabor.Multidim.Basic

/-!
# Multidimensional Wiener Amalgam Space $W(L^\infty, \ell^1)(\mathbb{R}^d)$

Theory of the integer lattice embedding, closed and half-open unit cubes, and the
multidimensional Wiener amalgam space $W(L^\infty, \ell^1)(\mathbb{R}^d)$ on
`EuclideanSpace ℝ (Fin d)` (Walnut, *J. Math. Anal. Appl.* 165, 1992; Gröchenig,
*Foundations of Time-Frequency Analysis*, Birkhäuser, 2001, Section 6.1).

## Main declarations

- Integer grid, floor, unit cubes & boxes (`Gabor`): `euclidIntVec`, `euclidIntVec_def`,
  `euclidIntVec_apply`, `euclidIntVec_zero`, `euclidIntVec_add`, `euclidIntVec_neg`,
  `euclidIntVec_sub`, `euclidIntVec_injective`, `euclidIntVec_eq_zLatticeVec`, `euclidFloor`,
  `euclidFloor_def`, `euclidFloor_apply`, `sub_euclidFloor_mem_unitCubeIco`,
  `euclidUnitCubeIcc`, `euclidUnitCubeIcc_def`, `mem_euclidUnitCubeIcc`,
  `euclidUnitCubeIcc_eq_unitCube`, `measurableSet_euclidUnitCubeIcc`,
  `isCompact_euclidUnitCubeIcc`, `volume_euclidUnitCubeIcc`,
  `iUnion_euclidIntVec_vadd_unitCubeIco`, `pairwiseDisjoint_euclidIntVec_vadd_unitCubeIco`,
  `setLIntegral_euclidIntVec_vadd_unitCubeIco`, `setIntegral_euclidIntVec_vadd_unitCubeIco`,
  `lintegral_eq_tsum_unitCubeIco`, `quasiMeasurePreserving_add_restrict_unitCubeIco`,
  `euclidIntCubeBox`, `euclidIntCubeBox_def`, `mem_euclidIntCubeBox`,
  `tendsto_sum_euclidIntCubeBox_of_hasSum`, `sum_comp_le_of_fiber_card_le`,
  `card_filter_euclidFloor_add_smul_le`, `card_filter_euclidFloor_add_smul_le_two_pow`.
- Multidimensional Wiener amalgam space (`Gabor`): `MemEuclidWienerSpace`,
  `memEuclidWienerSpace_def`, `memEuclidWienerSpace_iff`,
  `memEuclidWienerSpace_iff_exists_majorant`,
  `memEuclidWienerSpace_iff_exists_majorant_unitCubeIco`, `memEuclidWienerSpace_of_majorant`,
  `memEuclidWienerSpace_of_majorant_unitCubeIco`, `MemEuclidWienerSpace.congr_ae`,
  `MemEuclidWienerSpace.exists_ae_eq_majorant_unitCubeIco`,
  `MemEuclidWienerSpace.aestronglyMeasurable`, `MemEuclidWienerSpace.memLp_top`,
  `MemEuclidWienerSpace.integrable`, `MemEuclidWienerSpace.memLp_two`,
  `MemEuclidWienerSpace.const_mul`, `MemEuclidWienerSpace.add`,
  `MemEuclidWienerSpace.comp_star`, `MemEuclidWienerSpace.comp_neg`,
  `exists_majorant_inv_smul_unitCubeIco`, `MemEuclidWienerSpace.comp_inv_smul`,
  `summable_norm_add_smul_of_majorant_unitCubeIco`,
  `summable_norm_sub_smul_of_majorant_unitCubeIco`,
  `MemEuclidWienerSpace.summable_shift_norm`, `MemEuclidWienerSpace.summable_shift_sq`.
- Concrete witnesses & sharpness (`Gabor`): `memEuclidWienerSpace_indicator_unitCubeIco`,
  `memEuclidWienerSpace_indicator_unitCube`, `not_memEuclidWienerSpace_const`,
  `not_memEuclidWienerSpace_const_one`.

## References

* Philipp Grohs, Lukas Liehr, *Non-uniqueness theory in sampled STFT phase retrieval*,
  arXiv:2207.05628 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise ComplexConjugate

namespace Gabor

/-! ### 1. Multidimensional integer grid, floor, unit cubes, and fiber bounds -/

section GridAndCube

/-- Canonical embedding of an integer multi-index `n : Fin d → ℤ` into
`EuclideanSpace ℝ (Fin d)`. -/
def euclidIntVec {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (n i : ℝ))

theorem euclidIntVec_def {d : ℕ} (n : Fin d → ℤ) :
    euclidIntVec n = WithLp.toLp 2 (fun i ↦ (n i : ℝ)) := by rfl

@[simp, grind =] theorem euclidIntVec_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    euclidIntVec n i = (n i : ℝ) := by rfl

@[simp, grind =] theorem euclidIntVec_zero {d : ℕ} :
    euclidIntVec (0 : Fin d → ℤ) = 0 := by ext i; simp

@[simp, grind =] theorem euclidIntVec_add {d : ℕ} (m n : Fin d → ℤ) :
    euclidIntVec (m + n) = euclidIntVec m + euclidIntVec n := by ext i; simp

@[simp, grind =] theorem euclidIntVec_neg {d : ℕ} (n : Fin d → ℤ) :
    euclidIntVec (-n) = -euclidIntVec n := by ext i; simp

@[simp, grind =] theorem euclidIntVec_sub {d : ℕ} (m n : Fin d → ℤ) :
    euclidIntVec (m - n) = euclidIntVec m - euclidIntVec n := by ext i; simp

/-- The integer-grid embedding `euclidIntVec` is injective. -/
theorem euclidIntVec_injective {d : ℕ} : Function.Injective (@euclidIntVec d) :=
  zLatticeVec_injective d

/-- Identification of `euclidIntVec` with `MeasureTheory.zLatticeVec`. -/
theorem euclidIntVec_eq_zLatticeVec {d : ℕ} (n : Fin d → ℤ) :
    euclidIntVec n = zLatticeVec n := by rfl

/-- Coordinatewise integer floor of a vector in `EuclideanSpace ℝ (Fin d)`. -/
def euclidFloor {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ := fun i ↦ ⌊x i⌋

theorem euclidFloor_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    euclidFloor x = fun i ↦ ⌊x i⌋ := by rfl

@[simp, grind =] theorem euclidFloor_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    euclidFloor x i = ⌊x i⌋ := by rfl

/-- Subtracting the coordinatewise integer floor lands in the half-open unit cube `[0, 1)^d`. -/
theorem sub_euclidFloor_mem_unitCubeIco {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x - euclidIntVec (euclidFloor x) ∈ unitCubeIco d := fun i ↦ by
  simp only [PiLp.sub_apply, euclidIntVec_apply, euclidFloor_apply, Set.mem_Ico]
  exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (x i))⟩

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def euclidUnitCubeIcc (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

theorem euclidUnitCubeIcc_def (d : ℕ) :
    euclidUnitCubeIcc d = {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =] theorem mem_euclidUnitCubeIcc {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidUnitCubeIcc d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Identification of `euclidUnitCubeIcc` with `MeasureTheory.unitCube`. -/
theorem euclidUnitCubeIcc_eq_unitCube (d : ℕ) : euclidUnitCubeIcc d = unitCube d := by rfl

/-- The closed unit cube `euclidUnitCubeIcc d` is Borel measurable. -/
theorem measurableSet_euclidUnitCubeIcc (d : ℕ) : MeasurableSet (euclidUnitCubeIcc d) :=
  measurableSet_unitCube d

/-- The closed unit cube `euclidUnitCubeIcc d` is compact. -/
theorem isCompact_euclidUnitCubeIcc (d : ℕ) : IsCompact (euclidUnitCubeIcc d) :=
  isCompact_unitCube d

/-- The closed unit cube `euclidUnitCubeIcc d` has Lebesgue volume `1`. -/
@[simp] theorem volume_euclidUnitCubeIcc (d : ℕ) : volume (euclidUnitCubeIcc d) = 1 :=
  volume_unitCube d

/-- Integer-lattice translates of the half-open unit cube `[0, 1)^d` cover `ℝ^d`. -/
theorem iUnion_euclidIntVec_vadd_unitCubeIco (d : ℕ) :
    (⋃ n : Fin d → ℤ, euclidIntVec n +ᵥ unitCubeIco d) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨euclidFloor x, ?_⟩⟩
  refine ⟨x - euclidIntVec (euclidFloor x), sub_euclidFloor_mem_unitCubeIco x, ?_⟩
  change euclidIntVec (euclidFloor x) + (x - euclidIntVec (euclidFloor x)) = x; abel

/-- Integer-lattice translates of `[0, 1)^d` are pairwise disjoint. -/
theorem pairwiseDisjoint_euclidIntVec_vadd_unitCubeIco (d : ℕ) :
    Pairwise (Function.onFun Disjoint fun n : Fin d → ℤ ↦ euclidIntVec n +ᵥ unitCubeIco d) := by
  intro m n hmn; rw [Function.onFun, Set.disjoint_left]; rintro x ⟨u, hu, rfl⟩ ⟨v, hv, hxv⟩
  apply hmn; ext i
  have hi : (m i : ℝ) + u i = (n i : ℝ) + v i := by
    simpa [vadd_eq_add] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hxv.symm
  have h1 : m i < n i + 1 := by
    exact_mod_cast (show (m i : ℝ) < (n i : ℝ) + 1 by linarith [(hu i).1, (hv i).2])
  have h2 : n i < m i + 1 := by
    exact_mod_cast (show (n i : ℝ) < (m i : ℝ) + 1 by linarith [(hv i).1, (hu i).2])
  omega

private lemma preimage_add_euclidIntVec_unitCubeIco {d : ℕ} (n : Fin d → ℤ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x + euclidIntVec n) ⁻¹'
      (euclidIntVec n +ᵥ unitCubeIco d) = unitCubeIco d := by
  ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]

/-- Change of variables for the lower Lebesgue integral over `euclidIntVec n +ᵥ unitCubeIco d`. -/
theorem setLIntegral_euclidIntVec_vadd_unitCubeIco {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (n : Fin d → ℤ) :
    ∫⁻ x in euclidIntVec n +ᵥ unitCubeIco d, f x ∂volume =
      ∫⁻ x in unitCubeIco d, f (x + euclidIntVec n) ∂volume := by
  have h := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (euclidIntVec n)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) f
    (euclidIntVec n +ᵥ unitCubeIco d)
  rw [preimage_add_euclidIntVec_unitCubeIco n] at h; exact h.symm

/-- Change of variables for the Bochner integral over `euclidIntVec n +ᵥ unitCubeIco d`. -/
theorem setIntegral_euclidIntVec_vadd_unitCubeIco {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) (n : Fin d → ℤ) :
    ∫ x in euclidIntVec n +ᵥ unitCubeIco d, f x ∂volume =
      ∫ x in unitCubeIco d, f (x + euclidIntVec n) ∂volume := by
  have h := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (euclidIntVec n)).setIntegral_preimage_emb (measurableEmbedding_addRight _) f
    (euclidIntVec n +ᵥ unitCubeIco d)
  rw [preimage_add_euclidIntVec_unitCubeIco n] at h; exact h.symm

/-- Decomposition of the lower Lebesgue integral over `ℝ^d` along integer translates of
`[0, 1)^d`. -/
theorem lintegral_eq_tsum_unitCubeIco {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x, f x ∂volume =
      ∑' n : Fin d → ℤ, ∫⁻ x in unitCubeIco d, f (x + euclidIntVec n) ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_euclidIntVec_vadd_unitCubeIco d,
    lintegral_iUnion (fun n ↦ (measurableSet_unitCubeIco d).const_vadd _)
      (pairwiseDisjoint_euclidIntVec_vadd_unitCubeIco d)]
  exact tsum_congr fun n ↦ setLIntegral_euclidIntVec_vadd_unitCubeIco f n

/-- Right translation from `volume.restrict (unitCubeIco d)` into `volume` is
quasi-measure-preserving. -/
theorem quasiMeasurePreserving_add_restrict_unitCubeIco {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x + c)
      (volume.restrict (unitCubeIco d)) volume :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    ⟨aemeasurable_id, by rw [Measure.map_id']; exact Measure.restrict_le_self.absolutelyContinuous⟩

/-- Symmetric integer cube `[-N, N]^d` in `Fin d → ℤ`. -/
def euclidIntCubeBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N

theorem euclidIntCubeBox_def (d N : ℕ) :
    euclidIntCubeBox d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) N := by rfl

@[simp, grind =] theorem mem_euclidIntCubeBox {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ euclidIntCubeBox d N ↔ ∀ i, -(N : ℤ) ≤ k i ∧ k i ≤ N := by
  simp [euclidIntCubeBox_def]

/-- Exhaustion of an unconditionally convergent `ℤ^d`-series along symmetric integer cubes
`[-N, N]^d`. -/
theorem tendsto_sum_euclidIntCubeBox_of_hasSum {d : ℕ} {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {f : (Fin d → ℤ) → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ euclidIntCubeBox d N, f k) atTop (nhds a) := by
  refine h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ?_)
  let M : ℕ := s.sup fun k ↦ Finset.univ.sup fun i : Fin d ↦ (k i).natAbs
  refine ⟨M, fun N hN k hk ↦ mem_euclidIntCubeBox.mpr fun i ↦ ?_⟩
  have h1 : (k i).natAbs ≤ M :=
    (Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun m : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (m j).natAbs) hk)
  exact ⟨by omega, by omega⟩

/-- Finite fiber-counting bound for sums composed with a map `q : α → β` into a nonnegative
summable weight `u`. -/
theorem sum_comp_le_of_fiber_card_le {α β : Type*} [DecidableEq β] (s : Finset α) (q : α → β)
    (u : β → ℝ) (hu0 : ∀ b, 0 ≤ u b) (husum : Summable u) {K : ℕ}
    (hcard : ∀ b : β, (s.filter fun a ↦ q a = b).card ≤ K) :
    ∑ a ∈ s, u (q a) ≤ (K : ℝ) * ∑' b, u b := by
  have h1 : ∑ a ∈ s, u (q a) = ∑ b ∈ s.image q, ((s.filter fun a ↦ q a = b).card : ℝ) * u b := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ ha ↦ Finset.mem_image_of_mem q ha)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_congr rfl fun a ha ↦ congrArg u (Finset.mem_filter.mp ha).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  refine (Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard b)) (hu0 b)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (husum.sum_le_tsum _ fun b _ ↦ hu0 b) (Nat.cast_nonneg K)

private lemma card_piFinset_Icc_le {d : ℕ} (lo hi : Fin d → ℤ) (N₁ : ℕ)
    (h : ∀ i : Fin d, hi i + 1 - lo i < (N₁ : ℤ) + 1) :
    (Fintype.piFinset fun i : Fin d ↦ Finset.Icc (lo i) (hi i)).card ≤ N₁ ^ d := by
  simp only [Fintype.card_piFinset, Int.card_Icc]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)), (hi i + 1 - lo i).toNat ≤ N₁ := fun i _ ↦ by
    have := h i; omega
  exact (Finset.prod_le_prod hle).trans_eq (by simp)

private lemma summable_of_biUnion_card_le {α β : Type*} [DecidableEq β] (J : α → Finset β)
    (w : β → ℝ) (hw0 : ∀ b, 0 ≤ w b) (hwsum : Summable w) {K : ℕ}
    (hcard : ∀ (s : Finset α) (b : β), (s.filter fun a ↦ b ∈ J a).card ≤ K) :
    Summable (fun a ↦ ∑ b ∈ J a, w b) := by
  refine summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun b _ ↦ hw0 b)
    (c := (K : ℝ) * ∑' b, w b) fun s ↦ ?_
  let T : Finset β := s.biUnion J
  have hswap : ∑ a ∈ s, ∑ b ∈ J a, w b = ∑ b ∈ T, ((s.filter fun a ↦ b ∈ J a).card : ℝ) * w b :=
    calc ∑ a ∈ s, ∑ b ∈ J a, w b
        = ∑ a ∈ s, ∑ b ∈ T, if b ∈ J a then w b else 0 := Finset.sum_congr rfl fun a ha ↦ by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem J ha)]
      _ = ∑ b ∈ T, ∑ a ∈ s, if b ∈ J a then w b else 0 := Finset.sum_comm
      _ = ∑ b ∈ T, ((s.filter fun a ↦ b ∈ J a).card : ℝ) * w b := Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  refine (Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard s b)) (hw0 b)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hwsum.sum_le_tsum T fun b _ ↦ hw0 b) (Nat.cast_nonneg K)

/-- Uniform fiber-cardinality bound `(⌊γ⁻¹⌋₊ + 4)^d` for the scaled floor map
`j ↦ ⌊x + γ • j⌋` when `0 < γ`. -/
theorem card_filter_euclidFloor_add_smul_le {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (s : Finset (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    (s.filter fun j ↦ euclidFloor (x + γ • euclidIntVec j) = m).card ≤ (⌊γ⁻¹⌋₊ + 4) ^ d := by
  let lo : Fin d → ℤ := fun i ↦ ⌊((m i : ℝ) - x i) / γ⌋
  let hi : Fin d → ℤ := fun i ↦ ⌈((m i : ℝ) + 1 - x i) / γ⌉
  refine (Finset.card_le_card (t := Fintype.piFinset fun i ↦ Finset.Icc (lo i) (hi i))
    fun j hj ↦ Fintype.mem_piFinset.mpr fun i ↦ ?_).trans
      (card_piFinset_Icc_le lo hi (⌊γ⁻¹⌋₊ + 4) fun i ↦ ?_)
  · simp only [Finset.mem_filter] at hj
    have hji : ⌊x i + γ * (j i : ℝ)⌋ = m i := by simpa [euclidFloor_apply] using congrFun hj.2 i
    have hlo : (m i : ℝ) ≤ x i + γ * (j i : ℝ) := by rw [← hji]; exact Int.floor_le _
    have hhi : x i + γ * (j i : ℝ) < (m i : ℝ) + 1 := by rw [← hji]; exact Int.lt_floor_add_one _
    exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by rw [div_lt_iff₀ hγ]; nlinarith),
      Int.le_ceil_iff.mpr (by rw [lt_div_iff₀ hγ]; nlinarith)⟩
  · have hdiff : ((m i : ℝ) + 1 - x i) / γ - ((m i : ℝ) - x i) / γ = γ⁻¹ := by
      field_simp [hγ.ne']; ring
    exact_mod_cast (show ((hi i + 1 - lo i : ℤ) : ℝ) < (((⌊γ⁻¹⌋₊ + 4) + 1 : ℕ) : ℝ) by
      simp only [lo, hi]; push_cast
      linarith [Int.ceil_lt_add_one (((m i : ℝ) + 1 - x i) / γ),
        Int.sub_one_lt_floor (((m i : ℝ) - x i) / γ), Nat.lt_floor_add_one γ⁻¹, hdiff])

/-- Sharp `2^d` fiber-cardinality bound for `n ↦ ⌊y + γ • n⌋` in the large-step regime `1 ≤ γ`. -/
theorem card_filter_euclidFloor_add_smul_le_two_pow {d : ℕ} {γ : ℝ} (hγ : 1 ≤ γ)
    (s : Finset (Fin d → ℤ)) (y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    (s.filter fun n ↦ euclidFloor (y + γ • euclidIntVec n) = m).card ≤ 2 ^ d := by
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  let lo : Fin d → ℤ := fun i ↦ ⌊((m i : ℝ) - y i) / γ⌋
  refine (Finset.card_le_card (t := Fintype.piFinset fun i ↦ Finset.Icc (lo i) (lo i + 1))
    fun n hn ↦ Fintype.mem_piFinset.mpr fun i ↦ ?_).trans
      (card_piFinset_Icc_le lo (fun i ↦ lo i + 1) 2 fun _ ↦ by omega)
  simp only [Finset.mem_filter] at hn
  have hni : ⌊y i + γ * (n i : ℝ)⌋ = m i := by simpa [euclidFloor_apply] using congrFun hn.2 i
  have hlo : (m i : ℝ) ≤ y i + γ * (n i : ℝ) := by rw [← hni]; exact Int.floor_le _
  have hhi : y i + γ * (n i : ℝ) < (m i : ℝ) + 1 := by rw [← hni]; exact Int.lt_floor_add_one _
  have hge : ((m i : ℝ) - y i) / γ ≤ (n i : ℝ) := by rw [div_le_iff₀ hγ_pos]; nlinarith
  have hlt : (n i : ℝ) < ((m i : ℝ) - y i) / γ + 1 := by
    have : (n i : ℝ) < ((m i : ℝ) + 1 - y i) / γ := by rw [lt_div_iff₀ hγ_pos]; nlinarith
    have hdiv1 : (1 : ℝ) / γ ≤ 1 := by rw [div_le_one hγ_pos]; exact hγ
    linarith [show ((m i : ℝ) + 1 - y i) / γ = ((m i : ℝ) - y i) / γ + 1 / γ by ring]
  refine Finset.mem_Icc.mpr
    ⟨Int.floor_le_iff.mpr (by linarith [Int.sub_one_lt_floor (((m i : ℝ) - y i) / γ)]), ?_⟩
  have hltZ : (n i : ℤ) < lo i + 2 := by
    exact_mod_cast (show (n i : ℝ) < ((lo i + 2 : ℤ) : ℝ) by
      simp only [lo]; push_cast; linarith [Int.sub_one_lt_floor (((m i : ℝ) - y i) / γ)])
  omega

end GridAndCube

/-! ### 2. Multidimensional Wiener amalgam space `W(L∞, ℓ¹)(ℝᵈ)` -/

section WienerSpace

variable {d : ℕ}

/-- Membership in the multidimensional Wiener amalgam space `W(L∞, ℓ¹)(ℝᵈ)`:
`g ∈ L∞(ℝᵈ)` and the sequence of restricted essential suprema on unit-cube translates
`n ↦ ‖g (· + n)‖_{L∞([0, 1]^d)}` is summable over `n : Fin d → ℤ`. -/
def MemEuclidWienerSpace (g : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  MemLp g ⊤ volume ∧
    Summable (fun n : Fin d → ℤ ↦
      (eLpNorm (fun x ↦ g (x + euclidIntVec n)) ⊤
        (volume.restrict (euclidUnitCubeIcc d))).toReal)

theorem memEuclidWienerSpace_def (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    MemEuclidWienerSpace g =
      (MemLp g ⊤ volume ∧
        Summable (fun n : Fin d → ℤ ↦
          (eLpNorm (fun x ↦ g (x + euclidIntVec n)) ⊤
            (volume.restrict (euclidUnitCubeIcc d))).toReal)) := by rfl

@[simp, grind =] theorem memEuclidWienerSpace_iff {g : EuclideanSpace ℝ (Fin d) → ℂ} :
    MemEuclidWienerSpace g ↔
      MemLp g ⊤ volume ∧
        Summable (fun n : Fin d → ℤ ↦
          (eLpNorm (fun x ↦ g (x + euclidIntVec n)) ⊤
            (volume.restrict (euclidUnitCubeIcc d))).toReal) := by rfl

/-- Every function in `W(L∞, ℓ¹)(ℝᵈ)` belongs to `L∞(ℝᵈ)`. -/
theorem MemEuclidWienerSpace.memLp_top {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) : MemLp g ⊤ volume := hg.1

/-- Every function in `W(L∞, ℓ¹)(ℝᵈ)` is almost everywhere strongly measurable. -/
theorem MemEuclidWienerSpace.aestronglyMeasurable {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) : AEStronglyMeasurable g volume := hg.1.aestronglyMeasurable

private lemma aestronglyMeasurable_shift_restrict {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hmeas : AEStronglyMeasurable g volume) (n : Fin d → ℤ) :
    AEStronglyMeasurable (fun x ↦ g (x + euclidIntVec n))
      (volume.restrict (euclidUnitCubeIcc d)) :=
  hmeas.comp_quasiMeasurePreserving
    ((measurePreserving_add_right volume (euclidIntVec n)).quasiMeasurePreserving.comp
      ⟨aemeasurable_id, by
        rw [Measure.map_id']; exact Measure.restrict_le_self.absolutelyContinuous⟩)

private lemma eLpNorm_shift_restrict_lt_top {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemLp g ⊤ volume) (n : Fin d → ℤ) :
    eLpNorm (fun x ↦ g (x + euclidIntVec n)) ⊤ (volume.restrict (euclidUnitCubeIcc d)) < ⊤ :=
  (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
    (hg.comp_measurePreserving (measurePreserving_add_right volume (euclidIntVec n))).eLpNorm_lt_top

/-- Almost-everywhere congruence invariance of `MemEuclidWienerSpace`. -/
theorem MemEuclidWienerSpace.congr_ae {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : MemEuclidWienerSpace g₁) (hae : g₁ =ᵐ[volume] g₂) : MemEuclidWienerSpace g₂ :=
  ⟨hg₁.1.ae_eq hae, hg₁.2.congr fun n ↦ congrArg ENNReal.toReal (eLpNorm_congr_ae
    (ae_restrict_of_ae
      ((measurePreserving_add_right volume (euclidIntVec n)).quasiMeasurePreserving.ae_eq_comp
        hae)))⟩

/-- Characterization of `W(L∞, ℓ¹)(ℝᵈ)` via a summable majorant on `[0, 1]^d`. -/
theorem memEuclidWienerSpace_iff_exists_majorant {g : EuclideanSpace ℝ (Fin d) → ℂ} :
    MemEuclidWienerSpace g ↔
      AEStronglyMeasurable g volume ∧
        ∃ w : (Fin d → ℤ) → ℝ, (∀ n, 0 ≤ w n) ∧ Summable w ∧
          ∀ n : Fin d → ℤ, ∀ᵐ x ∂(volume.restrict (euclidUnitCubeIcc d)),
            ‖g (x + euclidIntVec n)‖ ≤ w n := by
  refine ⟨fun ⟨hg_top, hsum⟩ ↦ ⟨hg_top.aestronglyMeasurable,
    fun n ↦ (eLpNorm (fun x ↦ g (x + euclidIntVec n)) ⊤
      (volume.restrict (euclidUnitCubeIcc d))).toReal,
    fun _ ↦ ENNReal.toReal_nonneg, hsum, fun n ↦ ?_⟩, fun ⟨hmeas, w, hw0, hwsum, hbound⟩ ↦ ?_⟩
  · dsimp only
    have hmeas_n := aestronglyMeasurable_shift_restrict hg_top.aestronglyMeasurable n
    have hlt := eLpNorm_shift_restrict_lt_top hg_top n
    rw [eLpNorm_exponent_top hmeas_n] at hlt ⊢
    filter_upwards [ae_le_eLpNormEssSup (f := fun x ↦ g (x + euclidIntVec n))
      (μ := volume.restrict (euclidUnitCubeIcc d))] with x hx
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hlt.ne hx
  · have henorm_le : ∀ n : Fin d → ℤ,
        eLpNorm (fun x ↦ g (x + euclidIntVec n)) ⊤ (volume.restrict (euclidUnitCubeIcc d)) ≤
          ENNReal.ofReal (w n) := fun n ↦ by
      rw [eLpNorm_exponent_top (aestronglyMeasurable_shift_restrict hmeas n)]
      exact eLpNormEssSup_le_of_ae_bound (hbound n)
    have hglobal : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ‖g y‖ ≤ ∑' m : Fin d → ℤ, w m := by
      have hpiece : ∀ n : Fin d → ℤ,
          ∀ᵐ y ∂(volume.restrict (euclidIntVec n +ᵥ unitCubeIco d)),
            ‖g y‖ ≤ ∑' m : Fin d → ℤ, w m := fun n ↦ by
        have hbn : ∀ᵐ x ∂(volume.restrict (unitCubeIco d)), ‖g (x + euclidIntVec n)‖ ≤ w n := by
          rw [volume_restrict_unitCubeIco_eq d]; exact hbound n
        rw [ae_iff] at hbn ⊢
        have hpre : {y | ¬‖g y‖ ≤ ∑' m, w m} ⊆
            (fun y ↦ y - euclidIntVec n) ⁻¹' {x | ¬‖g (x + euclidIntVec n)‖ ≤ w n} := by
          intro y hy; simp only [Set.mem_preimage, Set.mem_ofPred_eq, sub_add_cancel] at hy ⊢
          exact fun hle ↦ hy (hle.trans (hwsum.le_tsum n fun _ _ ↦ hw0 _))
        refine measure_mono_null hpre ?_
        have hmp_sub : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y - euclidIntVec n)
            (volume.restrict (euclidIntVec n +ᵥ unitCubeIco d))
            (volume.restrict (unitCubeIco d)) := by
          have himg : (fun y : EuclideanSpace ℝ (Fin d) ↦ y - euclidIntVec n) ''
              (euclidIntVec n +ᵥ unitCubeIco d) = unitCubeIco d := by
            ext u; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_add_neg, add_comm]
          simpa only [himg] using (measurePreserving_sub_right
            (volume : Measure (EuclideanSpace ℝ (Fin d))) (euclidIntVec n)).restrict_image_emb
            (measurableEmbedding_subRight _) (euclidIntVec n +ᵥ unitCubeIco d)
        rw [← hbn]; exact hmp_sub.measure_preimage_emb (measurableEmbedding_subRight _) _
      rw [ae_iff]
      have hcov : {y : EuclideanSpace ℝ (Fin d) | ¬‖g y‖ ≤ ∑' m, w m} =
          ⋃ n : Fin d → ℤ, {y | ¬‖g y‖ ≤ ∑' m, w m} ∩ (euclidIntVec n +ᵥ unitCubeIco d) := by
        rw [← Set.inter_iUnion, iUnion_euclidIntVec_vadd_unitCubeIco, Set.inter_univ]
      rw [hcov]
      refine measure_iUnion_null fun n ↦ ?_
      have hn := ae_iff.mp (hpiece n)
      rwa [Measure.restrict_apply' ((measurableSet_unitCubeIco d).const_vadd _)] at hn
    refine ⟨memLp_top_of_bound hmeas (∑' m, w m) hglobal,
      Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hwsum⟩
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (henorm_le n)
    rwa [ENNReal.toReal_ofReal (hw0 n)] at h1

/-- Characterization of `W(L∞, ℓ¹)(ℝᵈ)` via a summable a.e. majorant on the half-open unit cube
`unitCubeIco d = [0, 1)^d`. -/
theorem memEuclidWienerSpace_iff_exists_majorant_unitCubeIco {g : EuclideanSpace ℝ (Fin d) → ℂ} :
    MemEuclidWienerSpace g ↔
      AEStronglyMeasurable g volume ∧
        ∃ w : (Fin d → ℤ) → ℝ, (∀ n, 0 ≤ w n) ∧ Summable w ∧
          ∀ n : Fin d → ℤ, ∀ᵐ x ∂(volume.restrict (unitCubeIco d)),
            ‖g (x + euclidIntVec n)‖ ≤ w n := by
  simp_rw [volume_restrict_unitCubeIco_eq d, ← euclidUnitCubeIcc_eq_unitCube d]
  exact memEuclidWienerSpace_iff_exists_majorant

/-- Pointwise sufficient criterion for `MemEuclidWienerSpace` from a summable bound on
`[0, 1]^d`. -/
theorem memEuclidWienerSpace_of_majorant {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hmeas : AEStronglyMeasurable g volume) {w : (Fin d → ℤ) → ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ euclidUnitCubeIcc d, ∀ n : Fin d → ℤ, ‖g (x + euclidIntVec n)‖ ≤ w n) :
    MemEuclidWienerSpace g :=
  memEuclidWienerSpace_iff_exists_majorant.mpr ⟨hmeas, w, hw0, hwsum, fun n ↦
    (ae_restrict_mem (measurableSet_euclidUnitCubeIcc d)).mono fun x hx ↦ hbound x hx n⟩

/-- Pointwise sufficient criterion for `MemEuclidWienerSpace` from a summable bound on
`unitCubeIco d = [0, 1)^d`. -/
theorem memEuclidWienerSpace_of_majorant_unitCubeIco {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hmeas : AEStronglyMeasurable g volume) {w : (Fin d → ℤ) → ℝ}
    (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g (x + euclidIntVec n)‖ ≤ w n) :
    MemEuclidWienerSpace g :=
  memEuclidWienerSpace_iff_exists_majorant_unitCubeIco.mpr ⟨hmeas, w, hw0, hwsum, fun n ↦
    (ae_restrict_mem (measurableSet_unitCubeIco d)).mono fun x hx ↦ hbound x hx n⟩

/-- Every `g ∈ W(L∞, ℓ¹)(ℝᵈ)` admits an a.e.-equal Borel-measurable representative `g₀` whose
translates on `unitCubeIco d = [0, 1)^d` are bounded everywhere by a nonnegative summable `w`. -/
theorem MemEuclidWienerSpace.exists_ae_eq_majorant_unitCubeIco {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) :
    ∃ (g₀ : EuclideanSpace ℝ (Fin d) → ℂ) (w : (Fin d → ℤ) → ℝ),
      Measurable g₀ ∧ g₀ =ᵐ[volume] g ∧ (∀ n, 0 ≤ w n) ∧ Summable w ∧
        ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n := by
  let g₁ : EuclideanSpace ℝ (Fin d) → ℂ := hg.aestronglyMeasurable.mk g
  have hg₁_meas : Measurable g₁ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₁_ae : g₁ =ᵐ[volume] g := hg.aestronglyMeasurable.ae_eq_mk.symm
  obtain ⟨_, w, hw0, hwsum, hbound⟩ :=
    memEuclidWienerSpace_iff_exists_majorant_unitCubeIco.mp (hg.congr_ae hg₁_ae.symm)
  let B : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {x ∈ unitCubeIco d | ¬‖g₁ (x + euclidIntVec n)‖ ≤ w n}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (measurableSet_unitCubeIco d).inter
      (measurableSet_le (hg₁_meas.comp (measurable_id.add_const _)).norm measurable_const).compl
  have hB_null : ∀ n, volume (B n) = 0 := fun n ↦ by
    have hn := ae_iff.mp (hbound n)
    rwa [Measure.restrict_apply' (measurableSet_unitCubeIco d), Set.inter_comm] at hn
  let N : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : Fin d → ℤ, euclidIntVec n +ᵥ B n
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion fun n ↦ (hB_meas n).const_vadd _
  have hN_null : volume N = 0 := measure_iUnion_null fun n ↦ by rw [measure_vadd, hB_null n]
  let g₀ : EuclideanSpace ℝ (Fin d) → ℂ := Nᶜ.indicator g₁
  have hg₀_ae : g₀ =ᵐ[volume] g₁ := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hN_null
    by_contra hxN; exact hx (Set.indicator_of_mem (Set.mem_compl hxN) g₁)
  refine ⟨g₀, w, hg₁_meas.indicator hN_meas.compl, hg₀_ae.trans hg₁_ae, hw0, hwsum,
    fun x hx n ↦ ?_⟩
  dsimp only [g₀]
  by_cases hmem : x + euclidIntVec n ∈ N
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), norm_zero]; exact hw0 n
  · rw [Set.indicator_of_mem (Set.mem_compl hmem)]
    by_contra hnot; apply hmem
    refine Set.mem_iUnion.mpr ⟨n, x, ⟨hx, hnot⟩, ?_⟩
    change euclidIntVec n + x = x + euclidIntVec n; exact add_comm _ _

private lemma MemEuclidWienerSpace.memLp_nat {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {p : ℕ} (hp : 1 ≤ p) : MemLp g p volume := by
  obtain ⟨g₀, w, hg₀_meas, hg₀_ae, hw0, hwsum, hbound⟩ := hg.exists_ae_eq_majorant_unitCubeIco
  have hg₀_lp : MemLp g₀ p volume := by
    have hw_pow : Summable (fun n : Fin d → ℤ ↦ w n ^ p) :=
      Summable.of_nonneg_of_le (fun n ↦ pow_nonneg (hw0 n) p) (fun n ↦ by
        rw [show w n ^ p = w n ^ (p - 1) * w n by rw [← pow_succ, Nat.sub_add_cancel hp]]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hw0 n) (hwsum.le_tsum n fun _ _ ↦ hw0 _) _) (hw0 n))
        (hwsum.mul_left ((∑' j : Fin d → ℤ, w j) ^ (p - 1)))
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.natCast_ne_top p) hg₀_meas.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast]
    rw [lintegral_eq_tsum_unitCubeIco]
    refine (tsum_le_tsum (g := fun n : Fin d → ℤ ↦ ENNReal.ofReal (w n ^ p)) fun n ↦ ?_).trans_lt
      (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (hw0 n) p) hw_pow]
          exact ENNReal.ofReal_lt_top)
    refine (setLIntegral_mono' (measurableSet_unitCubeIco d) fun x hx ↦ ?_).trans_eq
      (by rw [setLIntegral_const, volume_unitCubeIco, mul_one])
    rw [← ofReal_norm, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound x hx n) p)
  exact hg₀_lp.ae_eq hg₀_ae

/-- Every function in `W(L∞, ℓ¹)(ℝᵈ)` is Lebesgue integrable on `ℝᵈ`. -/
theorem MemEuclidWienerSpace.integrable {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) : Integrable g volume :=
  memLp_one_iff_integrable.mp (by simpa using hg.memLp_nat le_rfl)

/-- Every function in `W(L∞, ℓ¹)(ℝᵈ)` belongs to `L²(ℝᵈ, ℂ)`. -/
theorem MemEuclidWienerSpace.memLp_two {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) : MemLp g 2 volume := by
  simpa using hg.memLp_nat (p := 2) (by omega)

/-- `W(L∞, ℓ¹)(ℝᵈ)` is closed under scalar multiplication. -/
theorem MemEuclidWienerSpace.const_mul {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) (c : ℂ) : MemEuclidWienerSpace (fun x ↦ c * g x) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memEuclidWienerSpace_iff_exists_majorant.mp hg
  refine memEuclidWienerSpace_iff_exists_majorant.mpr
    ⟨hmeas.const_mul c, fun n ↦ ‖c‖ * w n, fun n ↦ mul_nonneg (norm_nonneg c) (hw0 n),
      hwsum.mul_left ‖c‖, fun n ↦ (hbound n).mono fun x hx ↦ ?_⟩
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)

/-- `W(L∞, ℓ¹)(ℝᵈ)` is closed under pointwise addition. -/
theorem MemEuclidWienerSpace.add {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg₁ : MemEuclidWienerSpace g₁) (hg₂ : MemEuclidWienerSpace g₂) :
    MemEuclidWienerSpace (fun x ↦ g₁ x + g₂ x) := by
  obtain ⟨hmeas₁, w₁, hw₁0, hw₁sum, hbound₁⟩ := memEuclidWienerSpace_iff_exists_majorant.mp hg₁
  obtain ⟨hmeas₂, w₂, hw₂0, hw₂sum, hbound₂⟩ := memEuclidWienerSpace_iff_exists_majorant.mp hg₂
  refine memEuclidWienerSpace_iff_exists_majorant.mpr
    ⟨hmeas₁.add hmeas₂, fun n ↦ w₁ n + w₂ n, fun n ↦ add_nonneg (hw₁0 n) (hw₂0 n),
      hw₁sum.add hw₂sum, fun n ↦ ?_⟩
  filter_upwards [hbound₁ n, hbound₂ n] with x hx₁ hx₂
  exact (norm_add_le _ _).trans (add_le_add hx₁ hx₂)

/-- `W(L∞, ℓ¹)(ℝᵈ)` is closed under pointwise complex conjugation. -/
theorem MemEuclidWienerSpace.comp_star {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) : MemEuclidWienerSpace (fun x ↦ star (g x)) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memEuclidWienerSpace_iff_exists_majorant.mp hg
  exact memEuclidWienerSpace_iff_exists_majorant.mpr
    ⟨continuous_star.comp_aestronglyMeasurable hmeas, w, hw0, hwsum,
      fun n ↦ (hbound n).mono fun _ hx ↦ by simpa only [norm_star] using hx⟩

/-- `W(L∞, ℓ¹)(ℝᵈ)` is closed under reflection `x ↦ -x`. -/
theorem MemEuclidWienerSpace.comp_neg {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) : MemEuclidWienerSpace (fun x ↦ g (-x)) := by
  obtain ⟨g₀, w, hg₀_meas, hg₀_ae, hw0, hwsum, hbound⟩ := hg.exists_ae_eq_majorant_unitCubeIco
  refine (MemEuclidWienerSpace.congr_ae ·
    ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hg₀_ae)) ?_
  let J : (Fin d → ℤ) → Finset (Fin d → ℤ) :=
    fun k ↦ Fintype.piFinset fun i : Fin d ↦ Finset.Icc (-k i - 1) (-k i)
  have hw'sum : Summable (fun k ↦ ∑ m ∈ J k, w m) :=
    summable_of_biUnion_card_le J w hw0 hwsum (K := 2 ^ d) fun s m ↦
      (Finset.card_le_card (t := J m) fun k hk ↦ by
        simp only [Finset.mem_filter, J, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
        intro i; have hi := hk.2 i; exact ⟨by omega, by omega⟩).trans
        (card_piFinset_Icc_le (fun i ↦ -m i - 1) (fun i ↦ -m i) 2 fun _ ↦ by omega)
  refine memEuclidWienerSpace_of_majorant_unitCubeIco
    (hg₀_meas.comp measurable_neg).aestronglyMeasurable
    (fun _ ↦ Finset.sum_nonneg fun m _ ↦ hw0 m) hw'sum fun x hx k ↦ ?_
  let y : EuclideanSpace ℝ (Fin d) := -(x + euclidIntVec k)
  let m : Fin d → ℤ := euclidFloor y
  have hm : m ∈ J k := Fintype.mem_piFinset.mpr fun i ↦ by
    have hxi := (mem_unitCubeIco_iff.mp hx) i
    simp only [m, y, euclidFloor_apply, PiLp.neg_apply, PiLp.add_apply, euclidIntVec_apply,
      Finset.mem_Icc]
    exact ⟨Int.le_floor.mpr (by push_cast; linarith [hxi.2]),
      Int.floor_le_iff.mpr (by push_cast; linarith [hxi.1])⟩
  have h1 : ‖g₀ y‖ ≤ w m := by
    have h := hbound (y - euclidIntVec m) (sub_euclidFloor_mem_unitCubeIco y) m
    rwa [sub_add_cancel] at h
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ hw0 j) hm)

/-- Given a pointwise summable majorant `w` for `g₀` on `[0, 1)^d` and `β > 0`, the dilated
function `x ↦ g₀ (β⁻¹ • x)` also admits a pointwise summable majorant on `[0, 1)^d`. -/
theorem exists_majorant_inv_smul_unitCubeIco {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {β : ℝ} (hβ : 0 < β) :
    ∃ w' : (Fin d → ℤ) → ℝ, (∀ k, 0 ≤ w' k) ∧ Summable w' ∧
      ∀ x ∈ unitCubeIco d, ∀ k : Fin d → ℤ, ‖g₀ (β⁻¹ • (x + euclidIntVec k))‖ ≤ w' k := by
  let I : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun k ↦
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc ⌊β⁻¹ * (k i : ℝ)⌋ ⌊β⁻¹ * ((k i : ℝ) + 1)⌋
  have hw'sum : Summable (fun k ↦ ∑ m ∈ I k, w m) :=
    summable_of_biUnion_card_le I w hw0 hwsum (K := (⌊β⌋₊ + 4) ^ d) fun s m ↦ by
      let lo : Fin d → ℤ := fun i ↦ ⌊((m i : ℝ) - β⁻¹) / β⁻¹⌋
      let hi : Fin d → ℤ := fun i ↦ ⌈((m i : ℝ) + 1) / β⁻¹⌉
      refine (Finset.card_le_card (t := Fintype.piFinset fun i ↦ Finset.Icc (lo i) (hi i))
        fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ ?_).trans
          (card_piFinset_Icc_le lo hi (⌊β⌋₊ + 4) fun i ↦ ?_)
      · simp only [Finset.mem_filter, I, Fintype.mem_piFinset, Finset.mem_Icc] at hk
        have h1' : β⁻¹ * (k i : ℝ) - 1 < (m i : ℝ) :=
          (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast (hk.2 i).1)
        have h2' : (m i : ℝ) ≤ β⁻¹ * ((k i : ℝ) + 1) :=
          (by exact_mod_cast (hk.2 i).2 : (m i : ℝ) ≤ ⌊β⁻¹ * ((k i : ℝ) + 1)⌋).trans
            (Int.floor_le _)
        exact Finset.mem_Icc.mpr
          ⟨Int.floor_le_iff.mpr (by
             rw [div_lt_iff₀ (inv_pos.mpr hβ)]
             linarith [inv_pos.mpr hβ,
               show ((k i : ℝ) + 1) * β⁻¹ = β⁻¹ * ((k i : ℝ) + 1) by ring]),
           Int.le_ceil_iff.mpr (by
             rw [lt_div_iff₀ (inv_pos.mpr hβ)]
             linarith [inv_pos.mpr hβ,
               show ((k i : ℝ) - 1) * β⁻¹ = β⁻¹ * (k i : ℝ) - β⁻¹ by ring])⟩
      · have hdiff : ((m i : ℝ) + 1) / β⁻¹ - ((m i : ℝ) - β⁻¹) / β⁻¹ = β + 1 := by
          field_simp [hβ.ne']; ring
        exact_mod_cast (show ((hi i + 1 - lo i : ℤ) : ℝ) < (((⌊β⌋₊ + 4) + 1 : ℕ) : ℝ) by
          simp only [lo, hi]; push_cast
          linarith [Int.ceil_lt_add_one (((m i : ℝ) + 1) / β⁻¹),
            Int.sub_one_lt_floor (((m i : ℝ) - β⁻¹) / β⁻¹), Nat.lt_floor_add_one β, hdiff])
  refine ⟨fun k ↦ ∑ m ∈ I k, w m, fun _ ↦ Finset.sum_nonneg fun m _ ↦ hw0 m, hw'sum,
    fun x hx k ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin d) := β⁻¹ • (x + euclidIntVec k)
  let m : Fin d → ℤ := euclidFloor y
  have hm : m ∈ I k := Fintype.mem_piFinset.mpr fun i ↦ by
    have hxi := (mem_unitCubeIco_iff.mp hx) i
    simp only [m, y, euclidFloor_apply, PiLp.smul_apply, PiLp.add_apply, euclidIntVec_apply,
      smul_eq_mul, Finset.mem_Icc]
    exact ⟨Int.floor_mono (by nlinarith [hxi.1, inv_pos.mpr hβ]),
      Int.floor_mono (by nlinarith [hxi.2, inv_pos.mpr hβ])⟩
  have h1 : ‖g₀ y‖ ≤ w m := by
    have h := hbound (y - euclidIntVec m) (sub_euclidFloor_mem_unitCubeIco y) m
    rwa [sub_add_cancel] at h
  exact h1.trans (Finset.single_le_sum (fun j _ ↦ hw0 j) hm)

/-- `W(L∞, ℓ¹)(ℝᵈ)` is closed under positive spatial dilation `x ↦ g (β⁻¹ • x)`. -/
theorem MemEuclidWienerSpace.comp_inv_smul {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {β : ℝ} (hβ : 0 < β) :
    MemEuclidWienerSpace (fun x ↦ g (β⁻¹ • x)) := by
  obtain ⟨g₀, w, hg₀_meas, hg₀_ae, hw0, hwsum, hbound⟩ := hg.exists_ae_eq_majorant_unitCubeIco
  obtain ⟨w', hw'0, hw'sum, hh_bound⟩ := exists_majorant_inv_smul_unitCubeIco hw0 hwsum hbound hβ
  have hg₀_dil : MemEuclidWienerSpace (fun x ↦ g₀ (β⁻¹ • x)) :=
    memEuclidWienerSpace_of_majorant_unitCubeIco
      (hg₀_meas.comp (measurable_const_smul β⁻¹)).aestronglyMeasurable hw'0 hw'sum hh_bound
  exact hg₀_dil.congr_ae
    ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')).ae_eq_comp hg₀_ae)

/-- Uniform `ℓ¹` lattice-shift bound for `j ↦ ‖g₀ (x + γ • j)‖` from a pointwise summable
majorant on `[0, 1)^d`. -/
theorem summable_norm_add_smul_of_majorant_unitCubeIco {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun j : Fin d → ℤ ↦ ‖g₀ (x + γ • euclidIntVec j)‖) ∧
      (∑' j : Fin d → ℤ, ‖g₀ (x + γ • euclidIntVec j)‖) ≤
        (((⌊γ⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m : Fin d → ℤ, w m := by
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin d), ‖g₀ y‖ ≤ w (euclidFloor y) := fun y ↦ by
    have h := hbound (y - euclidIntVec (euclidFloor y)) (sub_euclidFloor_mem_unitCubeIco y)
      (euclidFloor y)
    rwa [sub_add_cancel] at h
  have hfin : ∀ s : Finset (Fin d → ℤ), ∑ j ∈ s, ‖g₀ (x + γ • euclidIntVec j)‖ ≤
      (((⌊γ⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m : Fin d → ℤ, w m := fun s ↦
    (Finset.sum_le_sum fun j _ ↦ hpoint _).trans
      (sum_comp_le_of_fiber_card_le s (fun j ↦ euclidFloor (x + γ • euclidIntVec j)) w hw0 hwsum
        (card_filter_euclidFloor_add_smul_le hγ s x))
  have hs := summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

/-- Uniform `ℓ¹` lattice-shift bound for `k ↦ ‖g₀ (x - γ • k)‖` from a pointwise summable
majorant on `[0, 1)^d`. -/
theorem summable_norm_sub_smul_of_majorant_unitCubeIco {g₀ : EuclideanSpace ℝ (Fin d) → ℂ}
    {w : (Fin d → ℤ) → ℝ} (hw0 : ∀ n, 0 ≤ w n) (hwsum : Summable w)
    (hbound : ∀ x ∈ unitCubeIco d, ∀ n : Fin d → ℤ, ‖g₀ (x + euclidIntVec n)‖ ≤ w n)
    {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    Summable (fun k : Fin d → ℤ ↦ ‖g₀ (x - γ • euclidIntVec k)‖) ∧
      (∑' k : Fin d → ℤ, ‖g₀ (x - γ • euclidIntVec k)‖) ≤
        (((⌊γ⁻¹⌋₊ + 4) ^ d : ℕ) : ℝ) * ∑' m : Fin d → ℤ, w m := by
  have h := summable_norm_add_smul_of_majorant_unitCubeIco hw0 hwsum hbound hγ x
  refine ⟨by simpa only [Function.comp_def, Equiv.neg_apply, euclidIntVec_neg, smul_neg,
      ← sub_eq_add_neg] using (Equiv.neg (Fin d → ℤ)).summable_iff.mpr h.1, by
    rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq] at h
    simpa only [Equiv.neg_apply, euclidIntVec_neg, smul_neg, ← sub_eq_add_neg] using h.2⟩

/-- For any `g ∈ W(L∞, ℓ¹)(ℝᵈ)` and `α > 0`, the lattice-shift norms `k ↦ ‖g (x - α • k)‖`
are summable for almost every `x ∈ ℝᵈ`. -/
theorem MemEuclidWienerSpace.summable_shift_norm {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Summable (fun k : Fin d → ℤ ↦ ‖g (x - α • euclidIntVec k)‖) := by
  obtain ⟨g₀, w, _, hg₀_ae, hw0, hwsum, hbound⟩ := hg.exists_ae_eq_majorant_unitCubeIco
  have hae_all : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ k : Fin d → ℤ, g₀ (x - α • euclidIntVec k) = g (x - α • euclidIntVec k) :=
    eventually_countable_forall.mpr fun k ↦
      (measurePreserving_sub_right volume (α • euclidIntVec k)).quasiMeasurePreserving.ae_eq_comp
        hg₀_ae
  filter_upwards [hae_all] with x hx
  exact (summable_norm_sub_smul_of_majorant_unitCubeIco hw0 hwsum hbound hα x).1.congr fun k ↦ by
    rw [hx k]

/-- For any `g ∈ W(L∞, ℓ¹)(ℝᵈ)` and `α > 0`, the squared lattice-shift norms
`k ↦ ‖g (x - α • k)‖ ^ 2` are summable for almost every `x ∈ ℝᵈ`. -/
theorem MemEuclidWienerSpace.summable_shift_sq {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemEuclidWienerSpace g) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Summable (fun k : Fin d → ℤ ↦ ‖g (x - α • euclidIntVec k)‖ ^ 2) := by
  filter_upwards [hg.summable_shift_norm hα] with x hx
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    (hx.mul_left (∑' j : Fin d → ℤ, ‖g (x - α • euclidIntVec j)‖))
  rw [sq]; exact mul_le_mul_of_nonneg_right (hx.le_tsum k fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

/-! ### 3. Concrete indicator witnesses and constant-function non-membership -/

/-- The indicator function `1_{[0, 1)^d}` belongs to `W(L∞, ℓ¹)(ℝᵈ)`. -/
theorem memEuclidWienerSpace_indicator_unitCubeIco (d : ℕ) :
    MemEuclidWienerSpace ((unitCubeIco d).indicator (fun _ ↦ (1 : ℂ))) := by
  classical
  refine memEuclidWienerSpace_of_majorant_unitCubeIco
    (aestronglyMeasurable_const.indicator (measurableSet_unitCubeIco d))
    (w := fun n : Fin d → ℤ ↦ if n = 0 then (1 : ℝ) else 0)
    (fun n ↦ by split_ifs <;> norm_num)
    (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.mem_singleton.not.mp hn])
    fun x hx n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [hx]
  · have hnot : x + euclidIntVec n ∉ unitCubeIco d := by
      intro hmem; apply hn; ext i
      have hxi := (mem_unitCubeIco_iff.mp hx) i
      have hmi := (mem_unitCubeIco_iff.mp hmem) i
      simp only [PiLp.add_apply, euclidIntVec_apply, Set.mem_Ico] at hxi hmi
      have h1 : n i < 1 := by exact_mod_cast (by linarith : (n i : ℝ) < 1)
      have h2 : (-1 : ℤ) < n i := by exact_mod_cast (by linarith : (-1 : ℝ) < (n i : ℝ))
      simp only [Pi.zero_apply]; omega
    simp [hn, Set.indicator_of_notMem hnot]

/-- The indicator function `1_{[0, 1]^d}` belongs to `W(L∞, ℓ¹)(ℝᵈ)`. -/
theorem memEuclidWienerSpace_indicator_unitCube (d : ℕ) :
    MemEuclidWienerSpace ((euclidUnitCubeIcc d).indicator (fun _ ↦ (1 : ℂ))) :=
  (memEuclidWienerSpace_indicator_unitCubeIco d).congr_ae
    (indicator_ae_eq_of_ae_eq_set (unitCubeIco_ae_eq_unitCube d))

/-- Sharpness of the `ℓ¹` decay condition: in positive dimension `d ≥ 1`, no nonzero constant
function belongs to `W(L∞, ℓ¹)(ℝᵈ)`, even though every constant function lies in `L∞(ℝᵈ)`. -/
theorem not_memEuclidWienerSpace_const {d : ℕ} (hd : 1 ≤ d) {c : ℂ} (hc : c ≠ 0) :
    ¬ MemEuclidWienerSpace (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  intro hg
  obtain ⟨_, w, _, hwsum, hbound⟩ := memEuclidWienerSpace_iff_exists_majorant_unitCubeIco.mp hg
  let i₀ : Fin d := ⟨0, hd⟩
  let ι : ℕ → (Fin d → ℤ) := fun k _ ↦ (k : ℤ)
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ Int.ofNat.inj (congrFun h i₀)
  have hle : ∀ k : ℕ, ‖c‖ ≤ (w ∘ ι) k := fun k ↦ by
    by_contra hnot
    have hnull := ae_iff.mp (hbound (ι k))
    have huniv : {x : EuclideanSpace ℝ (Fin d) | ¬‖c‖ ≤ w (ι k)} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hnot
    rw [huniv, Measure.restrict_apply_univ, volume_unitCubeIco] at hnull
    exact one_ne_zero hnull
  have hzero : ‖c‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds
      (hwsum.comp_injective hι_inj).tendsto_atTop_zero (Filter.Eventually.of_forall hle)
  exact (norm_pos_iff.mpr hc).not_ge hzero

/-- In dimension `d ≥ 1`, the constant function `1` does not belong to `W(L∞, ℓ¹)(ℝᵈ)`. -/
theorem not_memEuclidWienerSpace_const_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ MemEuclidWienerSpace (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℂ)) :=
  not_memEuclidWienerSpace_const hd one_ne_zero

end WienerSpace

end Gabor
