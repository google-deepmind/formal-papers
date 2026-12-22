module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.ReflexiveCone
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Normal Cones, Conic Compactness, and Pontryagin Difference

Normal ordering cones, conic topological/convexity/compactness notions (`IsKBounded`, `IsKClosed`,
`IsKConvex`, `IsKCompact`, `IsWeaklyKCompact`, `IsKSeqCompact`), the Pontryagin set difference
(`Set.pontryaginSub`), and concrete `ℓ²(ℕ)` unit-ball separation witnesses.

## Main declarations

- **Normal cones**: `ProperCone.IsNormal`, `ProperCone.isNormal_iff_exists_pos_norm_le`,
  `ProperCone.IsNormal.isSalient`, `ProperCone.IsNormal.anti`,
  `ProperCone.isNormal_nonnegOrthant`, `ProperCone.not_isNormal_planarHalfspace`,
  `ProperCone.isNormal_nonnegL2Cone`.
- **Conic set properties & hierarchy**: `ProperCone.IsKBounded`, `ProperCone.IsKClosed`,
  `ProperCone.IsKConvex`, `ProperCone.IsKCompact`, `ProperCone.IsWeaklyKCompact`,
  `ProperCone.IsKSeqCompact`, `ProperCone.IsKConvex.convexHull_add_eq`,
  `ProperCone.IsKConvex.convexHull_add_interior_eq`, `ProperCone.IsKConvex.closure_of_isKClosed`,
  `Bornology.IsBounded.isKBounded`, `IsCompact.isKCompact`,
  `ProperCone.isWeaklyKCompact_of_isCompact_toWeakSpace`, `ProperCone.IsKCompact.isWeaklyKCompact`,
  `ProperCone.IsKCompact.isKSeqCompact`, `ProperCone.IsKSeqCompact.isKBounded`,
  `ProperCone.IsKSeqCompact.isKClosed`, `ProperCone.IsKSeqCompact.add_smul_closedBall_isKClosed`,
  `ProperCone.IsWeaklyKCompact.isClosed_toWeakSpace_add`, `ProperCone.IsWeaklyKCompact.isKClosed`,
  `ProperCone.IsWeaklyKCompact.exists_isMinOn_of_mem_strongDual`.
- **Pontryagin difference & `ℓ²(ℕ)` witnesses**: `Set.pontryaginSub`, `Set.pontryaginSub_eq_iInter`,
  `Set.pontryaginSub_add_subset`, `Set.add_pontryaginSub_subset`, `Set.zero_mem_pontryaginSub_iff`,
  `ProperCone.isWeaklyKCompact_closedBall_nonnegL2Cone`,
  `ProperCone.not_isKSeqCompact_closedBall_nonnegL2Cone`,
  `ProperCone.not_isKCompact_closedBall_nonnegL2Cone`.

## References

* Marius Durea, Elena-Andreea Florea, *Conic cancellation laws and some applications*,
  arXiv:2307.07185 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace ProperCone

/-! ### Normal cones -/

section NormalTop
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- A proper cone `K` is *normal* if every neighborhood `U` of `0` contains `(V + K) ∩ (V - K)`
for some neighborhood `V` of `0`. -/
def IsNormal (K : ProperCone ℝ E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), (V + (K : Set E)) ∩ (V - (K : Set E)) ⊆ U

lemma isNormal_def (K : ProperCone ℝ E) :
    K.IsNormal =
      ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), (V + (K : Set E)) ∩ (V - (K : Set E)) ⊆ U := rfl

@[simp, grind =] lemma isNormal_iff {K : ProperCone ℝ E} :
    K.IsNormal ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), (V + (K : Set E)) ∩ (V - (K : Set E)) ⊆ U := .rfl

/-- Normality of proper cones is antitone under cone inclusion. -/
theorem IsNormal.anti {K₁ K₂ : ProperCone ℝ E} (h : K₁ ≤ K₂) (hK₂ : K₂.IsNormal) :
    K₁.IsNormal := fun U hU ↦
  let ⟨V, hV, hsub⟩ := hK₂ U hU
  ⟨V, hV, fun _ ⟨hx₁, hx₂⟩ ↦ hsub
    ⟨Set.add_subset_add_left (show (K₁ : Set E) ⊆ K₂ from h) hx₁,
      Set.sub_subset_sub_left (show (K₁ : Set E) ⊆ K₂ from h) hx₂⟩⟩

/-- In a `T₁` topological vector space, every normal proper cone is salient. -/
theorem IsNormal.isSalient [T1Space E] {K : ProperCone ℝ E} (hK : K.IsNormal) : K.IsSalient := by
  intro x hx hnx
  by_contra hx0
  obtain ⟨V, hV, hsub⟩ := hK ({x}ᶜ : Set E) (isOpen_compl_singleton.mem_nhds (Ne.symm hx0))
  have h0V : (0 : E) ∈ V := mem_of_mem_nhds hV
  exact hsub ⟨⟨0, h0V, x, hx, zero_add x⟩, ⟨0, h0V, -x, hnx, by simp⟩⟩ rfl

end NormalTop

section NormalNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normed characterization of normal cones: `K` is normal iff there exists `α > 0` such that
`‖z‖ ≤ α * ‖y‖` whenever `z ∈ K`, `y ∈ K`, and `y - z ∈ K`. -/
theorem isNormal_iff_exists_pos_norm_le {K : ProperCone ℝ E} :
    K.IsNormal ↔ ∃ α : ℝ, 0 < α ∧ ∀ z ∈ K, ∀ y ∈ K, y - z ∈ K → ‖z‖ ≤ α * ‖y‖ := by
  refine ⟨fun hK ↦ ?_, fun ⟨α, hα, hbound⟩ U hU ↦ ?_⟩
  · obtain ⟨V, hV, hsub⟩ := hK (Metric.ball (0 : E) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨2 / r, by positivity, fun z hz y hy hyz ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [zero_sub] at hyz; rw [hK.isSalient hz hyz, norm_zero, mul_zero]
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let c : ℝ := r / (2 * ‖y‖)
      have hc : 0 < c := by positivity
      have hcyV : c • y ∈ V := hrV (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
        have hcy : c * ‖y‖ = r / 2 := by dsimp [c]; field_simp
        linarith)
      have hcz1 : c • z ∈ V + (K : Set E) :=
        ⟨0, hrV (Metric.mem_ball_self hr), c • z, K.smul_mem hz hc.le, zero_add _⟩
      have hcz2 : c • z ∈ V - (K : Set E) := by
        refine ⟨c • y, hcyV, c • (y - z), K.smul_mem hyz hc.le, ?_⟩
        change c • y - c • (y - z) = c • z; rw [smul_sub, sub_sub_cancel]
      have hcz_ball := hsub ⟨hcz1, hcz2⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le] at hcz_ball
      have hcz_ball' : ‖z‖ * c < 1 := by rw [mul_comm]; exact hcz_ball
      have hinv : ‖z‖ < c⁻¹ := (lt_inv_mul_iff₀' hc).mpr (by simpa using hcz_ball') |>.trans_eq
        (mul_one _)
      have hc_inv : c⁻¹ = (2 / r) * ‖y‖ := by dsimp [c]; field_simp
      exact (hc_inv ▸ hinv).le
  · obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ := ε / (2 * α + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨Metric.ball (0 : E) δ, Metric.ball_mem_nhds 0 hδ, fun x ⟨hx1, hx2⟩ ↦ hεU ?_⟩
    obtain ⟨v₁, hv₁, k₁, hk₁, rfl⟩ := Set.mem_add.mp hx1
    obtain ⟨v₂, hv₂, k₂, hk₂, hv₂k₂⟩ := Set.mem_sub.mp hx2
    rw [Metric.mem_ball, dist_zero_right] at hv₁ hv₂ ⊢
    have hsum : k₁ + k₂ = v₂ - v₁ := by
      calc k₁ + k₂ = (v₁ + k₁ + k₂) - v₁ := by abel
        _ = (v₂ - k₂ + k₂) - v₁ := by rw [hv₂k₂.symm]
        _ = v₂ - v₁ := by abel
    have hzk : ‖k₁‖ ≤ α * ‖v₂ - v₁‖ := by
      rw [← hsum]
      exact hbound k₁ hk₁ (k₁ + k₂) (K.add_mem hk₁ hk₂) (by rw [add_sub_cancel_left]; exact hk₂)
    have hmul : α * ‖v₂ - v₁‖ ≤ α * (‖v₂‖ + ‖v₁‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le v₂ v₁) hα.le
    have hnorm : ‖v₁ + k₁‖ ≤ ‖v₁‖ + ‖k₁‖ := norm_add_le v₁ k₁
    have hδeq : (2 * α + 1) * δ = ε := by dsimp [δ]; field_simp [show 2 * α + 1 ≠ 0 by linarith]
    nlinarith [hv₁, hv₂]

/-- The nonnegative orthant `ProperCone.nonnegOrthant n` is normal for finite `n`. -/
theorem isNormal_nonnegOrthant (n : Type*) [Finite n] : (nonnegOrthant n).IsNormal := by
  classical
  let _ := Fintype.ofFinite n
  rw [isNormal_iff_exists_pos_norm_le]
  refine ⟨1, zero_lt_one, fun z hz y hy hyz ↦ ?_⟩
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg z) (norm_nonneg y), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hzi : 0 ≤ z.ofLp i := hz i
  have hyzi : 0 ≤ y.ofLp i - z.ofLp i := hyz i
  exact sq_le_sq' (by linarith [hy i]) (by linarith)

/-- The closed right half-plane `ProperCone.planarHalfspace` in `ℝ²` is not normal. -/
theorem not_isNormal_planarHalfspace : ¬ planarHalfspace.IsNormal :=
  fun h ↦ not_isSalient_planarHalfspace h.isSalient

/-- The nonnegative cone `ProperCone.nonnegL2Cone` in `ℓ²(ℕ)` is normal. -/
theorem isNormal_nonnegL2Cone : nonnegL2Cone.IsNormal := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rw [isNormal_iff_exists_pos_norm_le]
  refine ⟨1, zero_lt_one, fun z hz y hy hyz ↦ ?_⟩
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg z) (norm_nonneg y)]
  have hzq : ‖z‖ ^ 2 = ∑' n, (z n) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) z
  have hyq : ‖y‖ ^ 2 = ∑' n, (y n) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) y
  have hsz : Summable fun n ↦ (z n) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp z).summable (by norm_num)
  have hsy : Summable fun n ↦ (y n) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (lp.memℓp y).summable (by norm_num)
  rw [hzq, hyq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsz hsy
  have hzn : 0 ≤ z n := hz n
  have hyzn : 0 ≤ y n - z n := hyz n
  exact sq_le_sq' (by linarith [hy n]) (by linarith)

end NormalNormed

/-! ### Conic boundedness, closedness, convexity, and compactness -/

private lemma elim_finite_subcover_indexed_aux {E α : Type*} [TopologicalSpace α] {A : Set E}
    (F : Set α → Set E)
    (hsub : ∀ 𝒰 : Set (Set α), (∀ U ∈ 𝒰, IsOpen U) → A ⊆ ⋃ U ∈ 𝒰, F U →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, F U)
    {ι : Type*} {U : ι → Set α} (hopen : ∀ i, IsOpen (U i))
    (hcov : A ⊆ ⋃ i, F (U i)) : ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, F (U i) := by
  classical
  have hcov' : A ⊆ ⋃ V ∈ Set.range U, F V := fun x hx ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    Set.mem_biUnion (Set.mem_range_self i) hi
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ :=
    hsub (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hopen i) hcov'
  have hex : ∀ V : ℱ, ∃ i : ι, U i = V.val := fun V ↦ hℱsub V.property
  choose idx hidx using hex
  refine ⟨hℱfin.toFinset.attach.image fun V ↦ idx ⟨V.val, hℱfin.mem_toFinset.mp V.property⟩,
    fun x hx ↦ ?_⟩
  obtain ⟨V, hVℱ, hxV⟩ := Set.mem_iUnion₂.mp (hℱcov hx)
  refine Set.mem_iUnion₂.mpr ⟨idx ⟨V, hVℱ⟩, ?_, ?_⟩
  · exact Finset.mem_image.mpr
      ⟨⟨V, hℱfin.mem_toFinset.mpr hVℱ⟩, Finset.mem_attach _ _, rfl⟩
  · rwa [hidx ⟨V, hVℱ⟩]

section ConicSetProperties

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- `A` is *`K`-bounded* if nonempty and `A ⊆ M + K` for some bounded `M`. -/
def IsKBounded [Bornology E] (K : ProperCone ℝ E) (A : Set E) : Prop :=
  A.Nonempty ∧ ∃ M : Set E, Bornology.IsBounded M ∧ A ⊆ M + (K : Set E)

lemma isKBounded_def [Bornology E] (K : ProperCone ℝ E) (A : Set E) :
    K.IsKBounded A = (A.Nonempty ∧ ∃ M : Set E, Bornology.IsBounded M ∧ A ⊆ M + (K : Set E)) :=
  rfl

@[simp, grind =] lemma isKBounded_iff [Bornology E] {K : ProperCone ℝ E} {A : Set E} :
    K.IsKBounded A ↔ A.Nonempty ∧ ∃ M : Set E, Bornology.IsBounded M ∧ A ⊆ M + (K : Set E) :=
  .rfl

/-- Unpacks `A.Nonempty` from `K.IsKBounded A`. -/
theorem IsKBounded.nonempty [Bornology E] {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKBounded A) :
    A.Nonempty := hA.1

/-- A subset `A` of `E` is *`K`-closed* if `A + K` is closed in `E`. -/
def IsKClosed (K : ProperCone ℝ E) (A : Set E) : Prop := IsClosed (A + (K : Set E))

lemma isKClosed_def (K : ProperCone ℝ E) (A : Set E) :
    K.IsKClosed A = IsClosed (A + (K : Set E)) := rfl

@[simp, grind =] lemma isKClosed_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKClosed A ↔ IsClosed (A + (K : Set E)) := .rfl

/-- Unpacks `IsClosed (A + K)` from `K.IsKClosed A`. -/
theorem IsKClosed.isClosed_add {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKClosed A) :
    IsClosed (A + (K : Set E)) := hA

/-- A subset `A` of `E` is *`K`-convex* if `A + K` is convex. -/
def IsKConvex (K : ProperCone ℝ E) (A : Set E) : Prop := Convex ℝ (A + (K : Set E))

lemma isKConvex_def (K : ProperCone ℝ E) (A : Set E) :
    K.IsKConvex A = Convex ℝ (A + (K : Set E)) := rfl

@[simp, grind =] lemma isKConvex_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKConvex A ↔ Convex ℝ (A + (K : Set E)) := .rfl

/-- Unpacks `Convex ℝ (A + K)` from `K.IsKConvex A`. -/
theorem IsKConvex.convex_add {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) :
    Convex ℝ (A + (K : Set E)) := hA

/-- Every convex set is `K`-convex. -/
theorem _root_.Convex.isKConvex {K : ProperCone ℝ E} {A : Set E} (hA : Convex ℝ A) :
    K.IsKConvex A := hA.add K.convex

/-- A nonempty subset `A` of `E` is *`K`-compact* if every cover of `A` by sets `U + K` with `U`
open admits a finite subcover. -/
def IsKCompact (K : ProperCone ℝ E) (A : Set E) : Prop :=
  A.Nonempty ∧ ∀ 𝒰 : Set (Set E), (∀ U ∈ 𝒰, IsOpen U) → A ⊆ ⋃ U ∈ 𝒰, (U + (K : Set E)) →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, (U + (K : Set E))

lemma isKCompact_def (K : ProperCone ℝ E) (A : Set E) :
    K.IsKCompact A = (A.Nonempty ∧ ∀ 𝒰 : Set (Set E), (∀ U ∈ 𝒰, IsOpen U) →
      A ⊆ ⋃ U ∈ 𝒰, (U + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, (U + (K : Set E))) := rfl

@[simp, grind =] lemma isKCompact_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKCompact A ↔ A.Nonempty ∧ ∀ 𝒰 : Set (Set E), (∀ U ∈ 𝒰, IsOpen U) →
      A ⊆ ⋃ U ∈ 𝒰, (U + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, (U + (K : Set E)) := .rfl

/-- Unpacks `A.Nonempty` from `K.IsKCompact A`. -/
theorem IsKCompact.nonempty {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKCompact A) :
    A.Nonempty := hA.1

/-- Extracts a finite subcover from `ProperCone.IsKCompact`. -/
theorem IsKCompact.elim_finite_subcover {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKCompact A)
    {𝒰 : Set (Set E)} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : A ⊆ ⋃ U ∈ 𝒰, (U + (K : Set E))) :
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, (U + (K : Set E)) := hA.2 𝒰 hopen hcov

/-- Extracts a `Finset`-indexed finite subcover from `ProperCone.IsKCompact`. -/
theorem IsKCompact.elim_finite_subcover_indexed {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKCompact A) {ι : Type*} {U : ι → Set E} (hopen : ∀ i, IsOpen (U i))
    (hcov : A ⊆ ⋃ i, (U i + (K : Set E))) :
    ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, (U i + (K : Set E)) :=
  elim_finite_subcover_indexed_aux (fun U ↦ U + (K : Set E)) hA.2 hopen hcov

/-- A nonempty subset `A` of `E` is *weakly `K`-compact* if every cover of `A` by sets
`(toWeakSpace ℝ E ⁻¹' U) + K` with `U` weakly open admits a finite subcover. -/
def IsWeaklyKCompact (K : ProperCone ℝ E) (A : Set E) : Prop :=
  A.Nonempty ∧ ∀ 𝒰 : Set (Set (WeakSpace ℝ E)), (∀ U ∈ 𝒰, IsOpen U) →
    A ⊆ ⋃ U ∈ 𝒰, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E)) →
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E))

lemma isWeaklyKCompact_def (K : ProperCone ℝ E) (A : Set E) :
    K.IsWeaklyKCompact A = (A.Nonempty ∧ ∀ 𝒰 : Set (Set (WeakSpace ℝ E)), (∀ U ∈ 𝒰, IsOpen U) →
      A ⊆ ⋃ U ∈ 𝒰, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E))) := rfl

@[simp, grind =] lemma isWeaklyKCompact_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsWeaklyKCompact A ↔ A.Nonempty ∧ ∀ 𝒰 : Set (Set (WeakSpace ℝ E)), (∀ U ∈ 𝒰, IsOpen U) →
      A ⊆ ⋃ U ∈ 𝒰, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E)) := .rfl

/-- Unpacks `A.Nonempty` from `K.IsWeaklyKCompact A`. -/
theorem IsWeaklyKCompact.nonempty {K : ProperCone ℝ E} {A : Set E} (hA : K.IsWeaklyKCompact A) :
    A.Nonempty := hA.1

/-- Extracts a finite subcover from `ProperCone.IsWeaklyKCompact`. -/
theorem IsWeaklyKCompact.elim_finite_subcover {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsWeaklyKCompact A) {𝒰 : Set (Set (WeakSpace ℝ E))} (hopen : ∀ U ∈ 𝒰, IsOpen U)
    (hcov : A ⊆ ⋃ U ∈ 𝒰, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E))) :
    ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, ((toWeakSpace ℝ E ⁻¹' U) + (K : Set E)) :=
  hA.2 𝒰 hopen hcov

/-- Extracts a `Finset`-indexed finite subcover from `ProperCone.IsWeaklyKCompact`. -/
theorem IsWeaklyKCompact.elim_finite_subcover_indexed {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsWeaklyKCompact A) {ι : Type*} {U : ι → Set (WeakSpace ℝ E)}
    (hopen : ∀ i, IsOpen (U i))
    (hcov : A ⊆ ⋃ i, ((toWeakSpace ℝ E ⁻¹' U i) + (K : Set E))) :
    ∃ t : Finset ι, A ⊆ ⋃ i ∈ t, ((toWeakSpace ℝ E ⁻¹' U i) + (K : Set E)) :=
  elim_finite_subcover_indexed_aux (fun U ↦ (toWeakSpace ℝ E ⁻¹' U) + (K : Set E)) hA.2 hopen hcov
end ConicSetProperties

section ConicSeqCompactDef
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
/-- A nonempty subset `A` of `E` is *`K`-sequentially compact* if for every sequence `(a n)` in
`A` there exist `(c n)` in `K`, `x ∈ A`, and strictly monotone `φ` with `a (φ n) - c (φ n) → x`. -/
def IsKSeqCompact (K : ProperCone ℝ E) (A : Set E) : Prop :=
  A.Nonempty ∧ ∀ a : ℕ → E, (∀ n, a n ∈ A) → ∃ c : ℕ → E, (∀ n, c n ∈ K) ∧
    ∃ x ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ a (φ n) - c (φ n)) atTop (𝓝 x)

lemma isKSeqCompact_def (K : ProperCone ℝ E) (A : Set E) :
    K.IsKSeqCompact A = (A.Nonempty ∧ ∀ a : ℕ → E, (∀ n, a n ∈ A) →
      ∃ c : ℕ → E, (∀ n, c n ∈ K) ∧ ∃ x ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ a (φ n) - c (φ n)) atTop (𝓝 x)) := rfl

@[simp, grind =] lemma isKSeqCompact_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKSeqCompact A ↔ A.Nonempty ∧ ∀ a : ℕ → E, (∀ n, a n ∈ A) →
      ∃ c : ℕ → E, (∀ n, c n ∈ K) ∧ ∃ x ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n ↦ a (φ n) - c (φ n)) atTop (𝓝 x) := .rfl

/-- Unpacks `A.Nonempty` from `K.IsKSeqCompact A`. -/
theorem IsKSeqCompact.nonempty {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKSeqCompact A) :
    A.Nonempty := hA.1
end ConicSeqCompactDef

/-! ### Cone addition, translation, and scaling APIs -/

private lemma add_singleton_eq_vadd {E : Type*} [AddCommMonoid E] {A : Set E} {v : E} :
    A + {v} = v +ᵥ A := by
  ext x; simp [Set.mem_vadd_set, vadd_eq_add, add_comm]

section ConeAddAPIs

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- Adding a proper cone `K` twice absorbs into one addition: `(A + K) + K = A + K`. -/
theorem add_cone_idem (K : ProperCone ℝ E) (A : Set E) :
    (A + (K : Set E)) + (K : Set E) = A + (K : Set E) := by
  refine le_antisymm ?_ fun x hx ↦ ⟨x, hx, 0, K.zero_mem, add_zero x⟩
  rintro _ ⟨_, ⟨a, ha, k₁, hk₁, rfl⟩, k₂, hk₂, rfl⟩
  exact ⟨a, ha, k₁ + k₂, K.add_mem hk₁ hk₂, (add_assoc a k₁ k₂).symm⟩

/-- Positive scaling of a proper cone `K` recovers `K`: `c • (K : Set E) = K` for `0 < c`. -/
theorem smul_cone_eq {c : ℝ} (hc : 0 < c) (K : ProperCone ℝ E) :
    c • (K : Set E) = (K : Set E) := by
  refine le_antisymm ?_ fun k hk ↦ ⟨c⁻¹ • k, K.smul_mem hk (inv_nonneg.mpr hc.le), ?_⟩
  · rintro _ ⟨k, hk, rfl⟩; exact K.smul_mem hk hc.le
  · change c • (c⁻¹ • k) = k; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Every set `A` is contained in `A + K`. -/
theorem subset_add_cone (K : ProperCone ℝ E) (A : Set E) : A ⊆ A + (K : Set E) :=
  fun a ha ↦ ⟨a, ha, 0, K.zero_mem, add_zero a⟩

/-- Adding `v +ᵥ A` and `K` equals `v +ᵥ (A + K)`. -/
theorem vadd_add_cone (K : ProperCone ℝ E) (v : E) (A : Set E) :
    (v +ᵥ A) + (K : Set E) = v +ᵥ (A + (K : Set E)) := by
  ext x; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, k, hk, rfl⟩
    exact ⟨a + k, ⟨a, ha, k, hk, rfl⟩, (add_assoc v a k).symm⟩
  · rintro ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
    exact ⟨v + a, ⟨a, ha, rfl⟩, k, hk, add_assoc v a k⟩

/-- Adding `c • A` and `K` equals `c • (A + K)` when `0 < c`. -/
theorem smul_add_cone {c : ℝ} (hc : 0 < c) (K : ProperCone ℝ E) (A : Set E) :
    (c • A) + (K : Set E) = c • (A + (K : Set E)) := by
  ext x; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, k, hk, rfl⟩
    exact ⟨a + c⁻¹ • k, ⟨a, ha, c⁻¹ • k, K.smul_mem hk (inv_nonneg.mpr hc.le), rfl⟩, by
      change c • (a + c⁻¹ • k) = c • a + k; rw [smul_add, smul_inv_smul₀ hc.ne']⟩
  · rintro ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
    exact ⟨c • a, ⟨a, ha, rfl⟩, c • k, K.smul_mem hk hc.le, (smul_add c a k).symm⟩

private lemma add_cone_subset_biUnion {K : ProperCone ℝ E} {A : Set E} {ι : Type*} {s : Set ι}
    {F : ι → Set E} (hcov : A ⊆ ⋃ i ∈ s, (F i + (K : Set E))) :
    A + (K : Set E) ⊆ ⋃ i ∈ s, (F i + (K : Set E)) := by
  rintro _ ⟨a, ha, k, hk, rfl⟩
  obtain ⟨i, hi, x, hxF, k', hk', haxk⟩ := Set.mem_iUnion₂.mp (hcov ha)
  have haxk' : x + k' = a := haxk
  refine Set.mem_iUnion₂.mpr ⟨i, hi, x, hxF, k' + k, K.add_mem hk' hk, ?_⟩
  change x + (k' + k) = a + k; rw [← haxk', add_assoc]

private lemma nonempty_of_add_cone_nonempty {K : ProperCone ℝ E} {A : Set E}
    (hne : (A + (K : Set E)).Nonempty) : A.Nonempty :=
  let ⟨_, a, ha, _, _, rfl⟩ := hne; ⟨a, ha⟩

/-- `IsKClosed` is invariant under adding `K`. -/
theorem isKClosed_add_cone_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKClosed (A + (K : Set E)) ↔ K.IsKClosed A := by
  simp only [isKClosed_iff, add_cone_idem]

/-- Adding `K` preserves `IsKClosed`. -/
theorem IsKClosed.add_cone {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKClosed A) :
    K.IsKClosed (A + (K : Set E)) := isKClosed_add_cone_iff.mpr hA

/-- For a `K`-closed set `A`, `closure A + K = A + K`. -/
theorem IsKClosed.closure_add_eq {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKClosed A) :
    closure A + (K : Set E) = A + (K : Set E) :=
  le_antisymm
    ((Set.add_subset_add_right (closure_minimal (subset_add_cone K A) hA)).trans
      (add_cone_idem K A).le)
    (Set.add_subset_add_right subset_closure)

/-- The closure of a `K`-closed set is `K`-closed. -/
theorem IsKClosed.closure {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKClosed A) :
    K.IsKClosed (closure A) := by rwa [isKClosed_iff, hA.closure_add_eq]

/-- `IsKConvex` is invariant under adding `K`. -/
theorem isKConvex_add_cone_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKConvex (A + (K : Set E)) ↔ K.IsKConvex A := by
  simp only [isKConvex_iff, add_cone_idem]

/-- Adding `K` preserves `IsKConvex`. -/
theorem IsKConvex.add_cone {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) :
    K.IsKConvex (A + (K : Set E)) := isKConvex_add_cone_iff.mpr hA

/-- Minkowski sum of two `K`-convex sets is `K`-convex. -/
theorem IsKConvex.add {K : ProperCone ℝ E} {A B : Set E} (hA : K.IsKConvex A)
    (hB : K.IsKConvex B) : K.IsKConvex (A + B) := by
  have heq : (A + B) + (K : Set E) = (A + (K : Set E)) + (B + (K : Set E)) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, k, hk, rfl⟩
      exact ⟨a + k, ⟨a, ha, k, hk, rfl⟩, b, ⟨b, hb, 0, K.zero_mem, add_zero b⟩,
        by change a + k + b = a + b + k; abel⟩
    · rintro ⟨_, ⟨a, ha, k₁, hk₁, rfl⟩, _, ⟨b, hb, k₂, hk₂, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, k₁ + k₂, K.add_mem hk₁ hk₂,
        by change a + b + (k₁ + k₂) = a + k₁ + (b + k₂); abel⟩
  rw [isKConvex_iff, heq]; exact hA.convex_add.add hB.convex_add

/-- For a `K`-convex and `K`-closed set `A`, `closure A` is `K`-convex. -/
theorem IsKConvex.closure_of_isKClosed {K : ProperCone ℝ E} {A : Set E}
    (hconv : K.IsKConvex A) (hclosed : K.IsKClosed A) : K.IsKConvex (closure A) := by
  rw [isKConvex_iff, hclosed.closure_add_eq]; exact hconv

/-- `IsKCompact` is invariant under adding `K`. -/
theorem isKCompact_add_cone_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsKCompact (A + (K : Set E)) ↔ K.IsKCompact A := by
  refine ⟨fun ⟨hne, hcov⟩ ↦ ⟨nonempty_of_add_cone_nonempty hne, fun 𝒰 hopen hA ↦ ?_⟩,
    fun ⟨⟨a, ha⟩, hcov⟩ ↦ ⟨⟨a, subset_add_cone K A ha⟩, fun 𝒰 hopen hAK ↦ ?_⟩⟩
  · obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hcov 𝒰 hopen (add_cone_subset_biUnion hA)
    exact ⟨ℱ, hℱsub, hℱfin, (subset_add_cone K A).trans hℱcov⟩
  · obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hcov 𝒰 hopen ((subset_add_cone K A).trans hAK)
    exact ⟨ℱ, hℱsub, hℱfin, add_cone_subset_biUnion hℱcov⟩

/-- Adding `K` preserves `IsKCompact`. -/
theorem IsKCompact.add_cone {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKCompact A) :
    K.IsKCompact (A + (K : Set E)) := isKCompact_add_cone_iff.mpr hA

/-- `IsWeaklyKCompact` is invariant under adding `K`. -/
theorem isWeaklyKCompact_add_cone_iff {K : ProperCone ℝ E} {A : Set E} :
    K.IsWeaklyKCompact (A + (K : Set E)) ↔ K.IsWeaklyKCompact A := by
  refine ⟨fun ⟨hne, hcov⟩ ↦ ⟨nonempty_of_add_cone_nonempty hne, fun 𝒰 hopen hA ↦ ?_⟩,
    fun ⟨⟨a, ha⟩, hcov⟩ ↦ ⟨⟨a, subset_add_cone K A ha⟩, fun 𝒰 hopen hAK ↦ ?_⟩⟩
  · obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hcov 𝒰 hopen (add_cone_subset_biUnion hA)
    exact ⟨ℱ, hℱsub, hℱfin, (subset_add_cone K A).trans hℱcov⟩
  · obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ := hcov 𝒰 hopen ((subset_add_cone K A).trans hAK)
    exact ⟨ℱ, hℱsub, hℱfin, add_cone_subset_biUnion hℱcov⟩

/-- Adding `K` preserves `IsWeaklyKCompact`. -/
theorem IsWeaklyKCompact.add_cone {K : ProperCone ℝ E} {A : Set E} (hA : K.IsWeaklyKCompact A) :
    K.IsWeaklyKCompact (A + (K : Set E)) := isWeaklyKCompact_add_cone_iff.mpr hA

/-- Monotonicity of `IsKBounded` under set inclusion. -/
theorem IsKBounded.mono [Bornology E] {K : ProperCone ℝ E} {A B : Set E}
    (hB : K.IsKBounded B) (hne : A.Nonempty) (hAB : A ⊆ B) : K.IsKBounded A :=
  ⟨hne, hB.2.imp fun _ ⟨hM, hBM⟩ ↦ ⟨hM, hAB.trans hBM⟩⟩

/-- Monotonicity of `IsKBounded` under cone inclusion. -/
theorem IsKBounded.mono_cone [Bornology E] {K₁ K₂ : ProperCone ℝ E} {A : Set E} (h : K₁ ≤ K₂)
    (hA : K₁.IsKBounded A) : K₂.IsKBounded A :=
  ⟨hA.1, hA.2.imp fun _ ⟨hM, hAM⟩ ↦ ⟨hM, hAM.trans (Set.add_subset_add_left h)⟩⟩

/-- `IsKBounded` is invariant under adding `K`. -/
theorem isKBounded_add_cone_iff [Bornology E] {K : ProperCone ℝ E} {A : Set E} :
    K.IsKBounded (A + (K : Set E)) ↔ K.IsKBounded A := by
  refine ⟨fun ⟨hne, M, hM, hsub⟩ ↦ ⟨nonempty_of_add_cone_nonempty hne, M, hM,
    (subset_add_cone K A).trans hsub⟩, fun ⟨⟨a, ha⟩, M, hM, hsub⟩ ↦ ⟨⟨a, subset_add_cone K A ha⟩,
    M, hM, (Set.add_subset_add_right hsub).trans (add_cone_idem K M).le⟩⟩

/-- Adding `K` preserves `IsKBounded`. -/
theorem IsKBounded.add_cone [Bornology E] {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKBounded A) :
    K.IsKBounded (A + (K : Set E)) := isKBounded_add_cone_iff.mpr hA

end ConeAddAPIs

section ConeGroupAPIs
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- Adding `K` commutes with taking `convexHull ℝ`. -/
theorem convexHull_add_cone_eq (K : ProperCone ℝ E) (A : Set E) :
    convexHull ℝ A + (K : Set E) = convexHull ℝ (A + (K : Set E)) := by
  rw [convexHull_add, K.convex.convexHull_eq]

/-- For a `K`-convex set `A`, `convexHull ℝ A + K = A + K`. -/
theorem IsKConvex.convexHull_add_eq {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) :
    convexHull ℝ A + (K : Set E) = A + (K : Set E) := by
  rw [convexHull_add_cone_eq, hA.convex_add.convexHull_eq]

/-- Adding `K` on the right of `interior K` leaves `interior K` unchanged. -/
theorem interior_add_cone_eq [ContinuousAdd E] (K : ProperCone ℝ E) :
    interior (K : Set E) + (K : Set E) = interior (K : Set E) := by
  refine le_antisymm ?_ (subset_add_cone K (interior (K : Set E)))
  refine subset_interior_add_left.trans (interior_mono fun _ hx ↦ ?_)
  obtain ⟨u, hu, k, hk, rfl⟩ := Set.mem_add.mp hx; exact K.add_mem hu hk

/-- Adding `K` on the left of `interior K` leaves `interior K` unchanged. -/
theorem add_interior_eq [ContinuousAdd E] (K : ProperCone ℝ E) :
    (K : Set E) + interior (K : Set E) = interior (K : Set E) := by
  rw [add_comm, interior_add_cone_eq]

/-- For a `K`-convex set `A`, `convexHull ℝ A + interior K = A + interior K`. -/
theorem IsKConvex.convexHull_add_interior_eq [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKConvex A) : convexHull ℝ A + interior (K : Set E) = A + interior (K : Set E) := by
  refine le_antisymm ?_ (Set.add_subset_add_right (subset_convexHull ℝ A))
  have hsub : convexHull ℝ A ⊆ A + (K : Set E) := by
    rw [← hA.convexHull_add_eq]; exact subset_add_cone K (convexHull ℝ A)
  calc convexHull ℝ A + interior (K : Set E)
      ⊆ (A + (K : Set E)) + interior (K : Set E) := Set.add_subset_add_right hsub
    _ = A + ((K : Set E) + interior (K : Set E)) := add_assoc A (K : Set E) (interior (K : Set E))
    _ = A + interior (K : Set E) := by rw [add_interior_eq]

/-- Monotonicity of `IsKCompact` under cone inclusion. -/
theorem IsKCompact.mono_cone [ContinuousAdd E] {K₁ K₂ : ProperCone ℝ E} {A : Set E} (h : K₁ ≤ K₂)
    (hA : K₁.IsKCompact A) : K₂.IsKCompact A := by
  refine ⟨hA.1, fun 𝒰 hopen hcov ↦ ?_⟩
  have hcov' : A ⊆ ⋃ V ∈ (fun U : Set E ↦ U + (K₂ : Set E)) '' 𝒰, (V + (K₁ : Set E)) := by
    intro a ha; obtain ⟨U, hU, u, hu, k, hk, hauk⟩ := Set.mem_iUnion₂.mp (hcov ha)
    exact Set.mem_iUnion₂.mpr
      ⟨U + (K₂ : Set E), ⟨U, hU, rfl⟩, a, ⟨u, hu, k, hk, hauk⟩, 0, K₁.zero_mem, add_zero a⟩
  obtain ⟨ℱ', hℱ'sub, hℱ'fin, hℱ'cov⟩ :=
    hA.elim_finite_subcover (by rintro _ ⟨U, hU, rfl⟩; exact (hopen U hU).add_right) hcov'
  classical
  have : Finite ℱ' := hℱ'fin.to_subtype
  have hex : ∀ V : ℱ', ∃ U ∈ 𝒰, U + (K₂ : Set E) = V.val := fun V ↦ hℱ'sub V.property
  choose fn hfnU hfneq using hex
  refine ⟨Set.range fn, ?_, Set.finite_range fn, fun a ha ↦ ?_⟩
  · rintro _ ⟨V, rfl⟩; exact hfnU V
  · obtain ⟨V, hVℱ', x, hxV, k₁, hk₁, hx⟩ := Set.mem_iUnion₂.mp (hℱ'cov ha)
    have hVeq : V = fn ⟨V, hVℱ'⟩ + (K₂ : Set E) := (hfneq ⟨V, hVℱ'⟩).symm
    rw [hVeq] at hxV
    obtain ⟨u, hu, k₂, hk₂, rfl⟩ := hxV
    refine Set.mem_iUnion₂.mpr ⟨fn ⟨V, hVℱ'⟩, Set.mem_range_self _, ?_⟩
    exact ⟨u, hu, k₂ + k₁, K₂.add_mem hk₂ (h hk₁), (add_assoc u k₂ k₁).symm.trans hx⟩

/-- Monotonicity of `IsWeaklyKCompact` under cone inclusion. -/
theorem IsWeaklyKCompact.mono_cone {K₁ K₂ : ProperCone ℝ E} {A : Set E}
    (h : K₁ ≤ K₂) (hA : K₁.IsWeaklyKCompact A) : K₂.IsWeaklyKCompact A := by
  refine ⟨hA.1, fun 𝒰 hopen hcov ↦ ?_⟩
  let lift : Set (WeakSpace ℝ E) → Set (WeakSpace ℝ E) :=
    fun U ↦ U + toWeakSpace ℝ E '' (K₂ : Set E)
  have hlift_pre : ∀ U : Set (WeakSpace ℝ E),
      toWeakSpace ℝ E ⁻¹' lift U = (toWeakSpace ℝ E ⁻¹' U) + (K₂ : Set E) := fun U ↦ by
    ext x; simp only [lift, Set.mem_preimage, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, _, ⟨k, hk, rfl⟩, hwk⟩
      exact ⟨(toWeakSpace ℝ E).symm w, by simpa, k, hk,
        (toWeakSpace ℝ E).injective (by simpa [map_add] using hwk)⟩
    · rintro ⟨y, hy, k, hk, rfl⟩
      exact ⟨toWeakSpace ℝ E y, hy, toWeakSpace ℝ E k, ⟨k, hk, rfl⟩, (map_add _ _ _).symm⟩
  have hcov' : A ⊆ ⋃ V ∈ lift '' 𝒰, ((toWeakSpace ℝ E ⁻¹' V) + (K₁ : Set E)) := by
    intro a ha; obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (hcov ha)
    refine Set.mem_iUnion₂.mpr ⟨lift U, ⟨U, hU, rfl⟩, a, ?_, 0, K₁.zero_mem, add_zero a⟩
    rwa [hlift_pre U]
  obtain ⟨ℱ', hℱ'sub, hℱ'fin, hℱ'cov⟩ :=
    hA.elim_finite_subcover (by rintro _ ⟨U, hU, rfl⟩; exact (hopen U hU).add_right) hcov'
  classical
  have : Finite ℱ' := hℱ'fin.to_subtype
  have hex : ∀ V : ℱ', ∃ U ∈ 𝒰, lift U = V.val := fun V ↦ hℱ'sub V.property
  choose fn hfnU hfneq using hex
  refine ⟨Set.range fn, ?_, Set.finite_range fn, fun a ha ↦ ?_⟩
  · rintro _ ⟨V, rfl⟩; exact hfnU V
  · obtain ⟨V, hVℱ', x, hxV, k₁, hk₁, hx⟩ := Set.mem_iUnion₂.mp (hℱ'cov ha)
    have hVeq : V = lift (fn ⟨V, hVℱ'⟩) := (hfneq ⟨V, hVℱ'⟩).symm
    rw [hVeq, hlift_pre] at hxV
    obtain ⟨y, hy, k₂, hk₂, rfl⟩ := hxV
    exact Set.mem_iUnion₂.mpr ⟨fn ⟨V, hVℱ'⟩, Set.mem_range_self _, y, hy, k₂ + k₁,
      K₂.add_mem hk₂ (h hk₁), (add_assoc y k₂ k₁).symm.trans hx⟩

/-- Monotonicity of `IsKSeqCompact` under cone inclusion. -/
theorem IsKSeqCompact.mono_cone {K₁ K₂ : ProperCone ℝ E} {A : Set E} (h : K₁ ≤ K₂)
    (hA : K₁.IsKSeqCompact A) : K₂.IsKSeqCompact A :=
  ⟨hA.1, fun a ha ↦ let ⟨c, hc, x, hxA, φ, hφ, hconv⟩ := hA.2 a ha
    ⟨c, fun n ↦ h (hc n), x, hxA, φ, hφ, hconv⟩⟩

/-- Adding `K` preserves `IsKSeqCompact`. -/
theorem IsKSeqCompact.add_cone {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKSeqCompact A) : K.IsKSeqCompact (A + (K : Set E)) := by
  refine ⟨let ⟨a, ha⟩ := hA.1; ⟨a, subset_add_cone K A ha⟩, fun z hz ↦ ?_⟩
  classical
  choose a ha k hk hzk using fun n ↦ Set.mem_add.mp (hz n)
  obtain ⟨c, hc, x, hxA, φ, hφ, hconv⟩ := hA.2 a ha
  refine ⟨fun n ↦ c n + k n, fun n ↦ K.add_mem (hc n) (hk n), x, subset_add_cone K A hxA,
    φ, hφ, hconv.congr fun n ↦ ?_⟩
  dsimp only; rw [← hzk (φ n), add_sub_add_right_eq_sub]

end ConeGroupAPIs

/-! ### Translation and scaling APIs -/

section TranslationAndScaling

section BoundedTransScale

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsKBounded` is invariant under left translation `v +ᵥ A`. -/
theorem isKBounded_vadd_iff (K : ProperCone ℝ E) (v : E) (A : Set E) :
    K.IsKBounded (v +ᵥ A) ↔ K.IsKBounded A := by
  refine ⟨fun ⟨⟨_, a, ha, rfl⟩, M, hM, hsub⟩ ↦ ⟨⟨a, ha⟩, (-v) +ᵥ M, ?_, fun b hb ↦ ?_⟩,
    fun ⟨⟨a, ha⟩, M, hM, hsub⟩ ↦ ⟨⟨v +ᵥ a, Set.vadd_mem_vadd_set ha⟩, v +ᵥ M, ?_, ?_⟩⟩
  · change Bornology.IsBounded ((IsometryEquiv.addLeft (-v)) '' M)
    exact (IsometryEquiv.addLeft (-v)).isometry.lipschitzWith.isBounded_image hM
  · obtain ⟨m, hm, k, hk, hmak⟩ := Set.mem_add.mp (hsub (Set.vadd_mem_vadd_set hb))
    refine ⟨(-v) +ᵥ m, Set.vadd_mem_vadd_set hm, k, hk, ?_⟩
    change -v + m + k = b; rw [add_assoc, hmak, vadd_eq_add, neg_add_cancel_left]
  · change Bornology.IsBounded ((IsometryEquiv.addLeft v) '' M)
    exact (IsometryEquiv.addLeft v).isometry.lipschitzWith.isBounded_image hM
  · rintro _ ⟨b, hb, rfl⟩; rw [vadd_add_cone]; exact Set.vadd_mem_vadd_set (hsub hb)

/-- Left translation `v +ᵥ A` preserves `IsKBounded`. -/
theorem IsKBounded.vadd {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKBounded A) (v : E) :
    K.IsKBounded (v +ᵥ A) := (isKBounded_vadd_iff K v A).mpr hA

/-- `IsKBounded` is invariant under right singleton translation `A + {v}`. -/
theorem isKBounded_add_singleton_iff (K : ProperCone ℝ E) (A : Set E) (v : E) :
    K.IsKBounded (A + {v}) ↔ K.IsKBounded A := by
  rw [add_singleton_eq_vadd]; exact isKBounded_vadd_iff K v A

/-- Right singleton translation `A + {v}` preserves `IsKBounded`. -/
theorem IsKBounded.add_singleton {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKBounded A) (v : E) :
    K.IsKBounded (A + {v}) := (isKBounded_add_singleton_iff K A v).mpr hA

private lemma isBounded_smul_set {c : ℝ} {M : Set E} (hM : Bornology.IsBounded M) :
    Bornology.IsBounded (c • M) := by
  change Bornology.IsBounded ((c • ContinuousLinearMap.id ℝ E) '' M)
  exact (c • ContinuousLinearMap.id ℝ E).lipschitzWith.isBounded_image hM

/-- Positive scalar multiplication `c • A` (`0 < c`) preserves and reflects `IsKBounded`. -/
theorem isKBounded_smul_iff (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c) (A : Set E) :
    K.IsKBounded (c • A) ↔ K.IsKBounded A := by
  refine ⟨fun ⟨⟨_, a, ha, rfl⟩, M, hM, hsub⟩ ↦ ⟨⟨a, ha⟩, c⁻¹ • M, isBounded_smul_set hM,
    fun b hb ↦ ?_⟩, fun ⟨hne, M, hM, hsub⟩ ↦ ⟨hne.smul_set, c • M, isBounded_smul_set hM, ?_⟩⟩
  · have hmem' : c⁻¹ • (c • b) ∈ c⁻¹ • (M + (K : Set E)) :=
      Set.smul_mem_smul_set (hsub (Set.smul_mem_smul_set hb))
    rwa [inv_smul_smul₀ hc.ne', ← smul_add_cone (inv_pos.mpr hc) K M] at hmem'
  · rw [smul_add_cone hc K M]; exact Set.smul_set_mono hsub

/-- Positive scaling `c • A` (`0 < c`) preserves `IsKBounded`. -/
theorem IsKBounded.smul {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKBounded A) {c : ℝ}
    (hc : 0 < c) : K.IsKBounded (c • A) := (isKBounded_smul_iff K hc A).mpr hA

/-- Nonnegative scaling `c • A` (`0 ≤ c`) preserves `IsKBounded`. -/
theorem IsKBounded.smul_of_nonneg {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKBounded A) {c : ℝ}
    (hc : 0 ≤ c) : K.IsKBounded (c • A) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [Set.zero_smul_set hA.nonempty]
    exact ⟨⟨0, rfl⟩, {0}, Bornology.isBounded_singleton, subset_add_cone K {0}⟩
  · exact hA.smul hcpos

/-- Minkowski sum of two `K`-bounded sets is `K`-bounded. -/
theorem IsKBounded.add {K : ProperCone ℝ E} {A B : Set E} (hA : K.IsKBounded A)
    (hB : K.IsKBounded B) : K.IsKBounded (A + B) := by
  obtain ⟨⟨a, ha⟩, M₁, hM₁, hAM₁⟩ := hA
  obtain ⟨⟨b, hb⟩, M₂, hM₂, hBM₂⟩ := hB
  refine ⟨⟨a + b, Set.add_mem_add ha hb⟩, M₁ + M₂, hM₁.add hM₂, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨m₁, hm₁, k₁, hk₁, rfl⟩ := Set.mem_add.mp (hAM₁ hx)
  obtain ⟨m₂, hm₂, k₂, hk₂, rfl⟩ := Set.mem_add.mp (hBM₂ hy)
  exact ⟨m₁ + m₂, Set.add_mem_add hm₁ hm₂, k₁ + k₂, K.add_mem hk₁ hk₂,
    by change m₁ + m₂ + (k₁ + k₂) = m₁ + k₁ + (m₂ + k₂); abel⟩
end BoundedTransScale

section ClosedConvexTransScale
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
/-- `IsKClosed` is invariant under left translation `v +ᵥ A`. -/
theorem isKClosed_vadd_iff [ContinuousAdd E] (K : ProperCone ℝ E) (v : E) (A : Set E) :
    K.IsKClosed (v +ᵥ A) ↔ K.IsKClosed A := by
  rw [isKClosed_iff, isKClosed_iff, vadd_add_cone]; exact (Homeomorph.vadd v).isClosed_image

/-- Left translation `v +ᵥ A` preserves `IsKClosed`. -/
theorem IsKClosed.vadd [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKClosed A)
    (v : E) : K.IsKClosed (v +ᵥ A) := (isKClosed_vadd_iff K v A).mpr hA

/-- `IsKClosed` is invariant under right singleton translation `A + {v}`. -/
theorem isKClosed_add_singleton_iff [ContinuousAdd E] (K : ProperCone ℝ E) (A : Set E) (v : E) :
    K.IsKClosed (A + {v}) ↔ K.IsKClosed A := by
  rw [add_singleton_eq_vadd]; exact isKClosed_vadd_iff K v A

/-- Right singleton translation `A + {v}` preserves `IsKClosed`. -/
theorem IsKClosed.add_singleton [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKClosed A) (v : E) : K.IsKClosed (A + {v}) :=
  (isKClosed_add_singleton_iff K A v).mpr hA

/-- Positive scaling `c • A` (`0 < c`) preserves and reflects `IsKClosed`. -/
theorem isKClosed_smul_iff [ContinuousConstSMul ℝ E] (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c)
    (A : Set E) : K.IsKClosed (c • A) ↔ K.IsKClosed A := by
  rw [isKClosed_iff, isKClosed_iff, smul_add_cone hc]
  exact (Homeomorph.smulOfNeZero c hc.ne').isClosed_image

/-- Positive scaling `c • A` (`0 < c`) preserves `IsKClosed`. -/
theorem IsKClosed.smul [ContinuousConstSMul ℝ E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKClosed A) {c : ℝ} (hc : 0 < c) : K.IsKClosed (c • A) :=
  (isKClosed_smul_iff K hc A).mpr hA

/-- `IsKConvex` is invariant under left translation `v +ᵥ A`. -/
theorem isKConvex_vadd_iff (K : ProperCone ℝ E) (v : E) (A : Set E) :
    K.IsKConvex (v +ᵥ A) ↔ K.IsKConvex A := by
  rw [isKConvex_iff, isKConvex_iff, vadd_add_cone]
  exact ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Left translation `v +ᵥ A` preserves `IsKConvex`. -/
theorem IsKConvex.vadd {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) (v : E) :
    K.IsKConvex (v +ᵥ A) := (isKConvex_vadd_iff K v A).mpr hA

/-- `IsKConvex` is invariant under right singleton translation `A + {v}`. -/
theorem isKConvex_add_singleton_iff (K : ProperCone ℝ E) (A : Set E) (v : E) :
    K.IsKConvex (A + {v}) ↔ K.IsKConvex A := by
  rw [add_singleton_eq_vadd]; exact isKConvex_vadd_iff K v A

/-- Right singleton translation `A + {v}` preserves `IsKConvex`. -/
theorem IsKConvex.add_singleton {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) (v : E) :
    K.IsKConvex (A + {v}) := (isKConvex_add_singleton_iff K A v).mpr hA

/-- Positive scaling `c • A` (`0 < c`) preserves and reflects `IsKConvex`. -/
theorem isKConvex_smul_iff (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c) (A : Set E) :
    K.IsKConvex (c • A) ↔ K.IsKConvex A := by
  rw [isKConvex_iff, isKConvex_iff, smul_add_cone hc]
  exact ⟨fun h ↦ by simpa [smul_smul, hc.ne'] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Positive scaling `c • A` (`0 < c`) preserves `IsKConvex`. -/
theorem IsKConvex.smul {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) {c : ℝ} (hc : 0 < c) :
    K.IsKConvex (c • A) := (isKConvex_smul_iff K hc A).mpr hA

/-- Nonnegative scaling `c • A` (`0 ≤ c`) preserves `IsKConvex`. -/
theorem IsKConvex.smul_of_nonneg {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKConvex A) {c : ℝ}
    (hc : 0 ≤ c) : K.IsKConvex (c • A) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · rcases A.eq_empty_or_nonempty with rfl | hAne
    · simp only [Set.smul_set_empty, isKConvex_iff, Set.empty_add]; exact convex_empty
    · rw [isKConvex_iff, Set.zero_smul_set hAne]
      have h0 : ({(0 : E)} : Set E) + (K : Set E) = (K : Set E) := by
        ext x; constructor
        · rintro ⟨_, rfl, k, hk, rfl⟩; simpa using hk
        · intro hx; exact ⟨0, rfl, x, hx, zero_add x⟩
      change Convex ℝ (({(0 : E)} : Set E) + (K : Set E)); rw [h0]; exact K.convex
  · exact hA.smul hcpos
end ClosedConvexTransScale

private def addLeftEquiv {E : Type*} [AddCommGroup E] (v : E) : E ≃ E where
  toFun x := v + x; invFun x := -v + x
  left_inv x := neg_add_cancel_left v x; right_inv x := add_neg_cancel_left v x

private lemma addLeftEquiv_image {E : Type*} [AddCommGroup E] (v : E) (A : Set E) :
    addLeftEquiv v '' A = v +ᵥ A := by
  ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩

section CompactTransScale
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

private lemma coneCover_forward {α : Type*} [TopologicalSpace α] {K : ProperCone ℝ E} {A B : Set E}
    (g : E ≃ E) (hB : B = g '' A) (f : E → α) (h : α ≃ₜ α)
    (hf : ∀ U : Set α, f ⁻¹' (h.symm '' U) + (K : Set E) = g.symm '' (f ⁻¹' U + (K : Set E)))
    (hA : A.Nonempty ∧ ∀ 𝒰 : Set (Set α), (∀ U ∈ 𝒰, IsOpen U) →
      A ⊆ ⋃ U ∈ 𝒰, (f ⁻¹' U + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, (f ⁻¹' U + (K : Set E))) :
    B.Nonempty ∧ ∀ 𝒰 : Set (Set α), (∀ U ∈ 𝒰, IsOpen U) →
      B ⊆ ⋃ U ∈ 𝒰, (f ⁻¹' U + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ B ⊆ ⋃ U ∈ ℱ, (f ⁻¹' U + (K : Set E)) := by
  refine ⟨by rw [hB]; exact hA.1.image g, fun 𝒰 hopen hBcov ↦ ?_⟩
  have hcov' : A ⊆ ⋃ V ∈ (fun U ↦ h.symm '' U) '' 𝒰, (f ⁻¹' V + (K : Set E)) := by
    intro a ha
    have hga : g a ∈ B := by rw [hB]; exact ⟨a, ha, rfl⟩
    obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (hBcov hga)
    refine Set.mem_iUnion₂.mpr ⟨h.symm '' U, ⟨U, hU, rfl⟩, ?_⟩
    rw [hf U]; exact ⟨g a, hx, g.symm_apply_apply a⟩
  obtain ⟨ℱ', hℱ'sub, hℱ'fin, hℱ'cov⟩ :=
    hA.2 ((fun U ↦ h.symm '' U) '' 𝒰)
      (by rintro _ ⟨U, hU, rfl⟩; exact h.symm.isOpenMap _ (hopen U hU)) hcov'
  refine ⟨(fun V ↦ h '' V) '' ℱ', ?_, hℱ'fin.image _, fun b hb ↦ ?_⟩
  · rintro _ ⟨V, hV, rfl⟩; obtain ⟨U, hU, rfl⟩ := hℱ'sub hV; simpa [Set.image_image] using hU
  · rw [hB] at hb; obtain ⟨a, ha, rfl⟩ := hb
    obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (hℱ'cov ha)
    refine Set.mem_iUnion₂.mpr ⟨h '' V, ⟨V, hV, rfl⟩, ?_⟩
    have hVeq : V = h.symm '' (h '' V) := by simp [Set.image_image]
    have hfin : g '' (f ⁻¹' (h.symm '' (h '' V)) + (K : Set E)) = f ⁻¹' (h '' V) + (K : Set E) := by
      rw [hf (h '' V), Set.image_image]; ext z; simp
    rw [← hVeq] at hfin; rw [← hfin]; exact ⟨a, hx, rfl⟩

private lemma coneCover_iff {α : Type*} [TopologicalSpace α] {K : ProperCone ℝ E} (A B : Set E)
    (g : E ≃ E) (hB : B = g '' A) (f : E → α) (h : α ≃ₜ α)
    (hf₁ : ∀ U : Set α, f ⁻¹' (h.symm '' U) + (K : Set E) = g.symm '' (f ⁻¹' U + (K : Set E)))
    (hf₂ : ∀ U : Set α, f ⁻¹' (h '' U) + (K : Set E) = g '' (f ⁻¹' U + (K : Set E))) :
    (B.Nonempty ∧ ∀ 𝒰 : Set (Set α), (∀ U ∈ 𝒰, IsOpen U) →
      B ⊆ ⋃ U ∈ 𝒰, (f ⁻¹' U + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ B ⊆ ⋃ U ∈ ℱ, (f ⁻¹' U + (K : Set E))) ↔
    (A.Nonempty ∧ ∀ 𝒰 : Set (Set α), (∀ U ∈ 𝒰, IsOpen U) →
      A ⊆ ⋃ U ∈ 𝒰, (f ⁻¹' U + (K : Set E)) →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ A ⊆ ⋃ U ∈ ℱ, (f ⁻¹' U + (K : Set E))) :=
  ⟨fun hB' ↦ coneCover_forward g.symm (by rw [hB]; ext x; simp) f h.symm (by simpa using hf₂) hB',
    fun hA' ↦ coneCover_forward g hB f h hf₁ hA'⟩

private noncomputable def smulHomeo {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [Module ℝ F] [ContinuousSMul ℝ F] {c : ℝ} (hc : c ≠ 0) : F ≃ₜ F where
  toFun x := c • x; invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ hc x; right_inv x := smul_inv_smul₀ hc x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- `IsKCompact` is invariant under left translation `v +ᵥ A`. -/
theorem isKCompact_vadd_iff [ContinuousAdd E] (K : ProperCone ℝ E) (v : E) (A : Set E) :
    K.IsKCompact (v +ᵥ A) ↔ K.IsKCompact A := by
  simpa only [isKCompact_iff, Set.preimage_id] using coneCover_iff A (v +ᵥ A) (addLeftEquiv v)
    (addLeftEquiv_image v A).symm id (Homeomorph.addLeft v)
    (fun U ↦ vadd_add_cone K (-v) U) (fun U ↦ vadd_add_cone K v U)

/-- Left translation `v +ᵥ A` preserves `IsKCompact`. -/
theorem IsKCompact.vadd [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKCompact A)
    (v : E) : K.IsKCompact (v +ᵥ A) := (isKCompact_vadd_iff K v A).mpr hA

/-- `IsKCompact` is invariant under right singleton translation `A + {v}`. -/
theorem isKCompact_add_singleton_iff [ContinuousAdd E] (K : ProperCone ℝ E) (A : Set E) (v : E) :
    K.IsKCompact (A + {v}) ↔ K.IsKCompact A := by
  rw [add_singleton_eq_vadd]; exact isKCompact_vadd_iff K v A

/-- Right singleton translation `A + {v}` preserves `IsKCompact`. -/
theorem IsKCompact.add_singleton [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKCompact A) (v : E) : K.IsKCompact (A + {v}) :=
  (isKCompact_add_singleton_iff K A v).mpr hA

/-- Positive scaling `c • A` (`0 < c`) preserves and reflects `IsKCompact`. -/
theorem isKCompact_smul_iff [ContinuousConstSMul ℝ E] (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c)
    (A : Set E) : K.IsKCompact (c • A) ↔ K.IsKCompact A := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have hg : h.toEquiv '' A = c • A := by ext x; simp [h, Set.mem_smul_set]
  simpa only [isKCompact_iff, Set.preimage_id] using coneCover_iff A (c • A) h.toEquiv hg.symm id h
    (fun U ↦ smul_add_cone (inv_pos.mpr hc) K U) (fun U ↦ smul_add_cone hc K U)

/-- Positive scaling `c • A` (`0 < c`) preserves `IsKCompact`. -/
theorem IsKCompact.smul [ContinuousConstSMul ℝ E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKCompact A) {c : ℝ} (hc : 0 < c) : K.IsKCompact (c • A) :=
  (isKCompact_smul_iff K hc A).mpr hA

/-- `IsWeaklyKCompact` is invariant under left translation `v +ᵥ A`. -/
theorem isWeaklyKCompact_vadd_iff (K : ProperCone ℝ E) (v : E)
    (A : Set E) : K.IsWeaklyKCompact (v +ᵥ A) ↔ K.IsWeaklyKCompact A := by
  let h : WeakSpace ℝ E ≃ₜ WeakSpace ℝ E := Homeomorph.addLeft (toWeakSpace ℝ E v)
  have hpre : ∀ (u : E) (U : Set (WeakSpace ℝ E)),
      toWeakSpace ℝ E ⁻¹' ((Homeomorph.addLeft (toWeakSpace ℝ E u)) '' U) =
        addLeftEquiv u '' (toWeakSpace ℝ E ⁻¹' U) := fun u U ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Homeomorph.coe_addLeft, addLeftEquiv,
      Equiv.coe_fn_mk]
    exact ⟨fun ⟨w, hw, hwu⟩ ↦ ⟨(toWeakSpace ℝ E).symm w, by simpa,
        (toWeakSpace ℝ E).injective (by simpa [map_add] using hwu)⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨toWeakSpace ℝ E y, hy, by
        have hyx' : u + y = x := hyx; rw [← hyx', map_add]⟩⟩
  have h1 : ∀ U : Set (WeakSpace ℝ E), toWeakSpace ℝ E ⁻¹' (h.symm '' U) + (K : Set E) =
      (addLeftEquiv v).symm '' (toWeakSpace ℝ E ⁻¹' U + (K : Set E)) := fun U ↦ by
    have hsymm : h.symm '' U = Homeomorph.addLeft (toWeakSpace ℝ E (-v)) '' U := by
      ext w; simp only [Set.mem_image, Homeomorph.coe_addLeft, h]
      refine ⟨fun ⟨y, hy, hyw⟩ ↦ ⟨y, hy, ?_⟩, fun ⟨y, hy, hyw⟩ ↦ ⟨y, hy, ?_⟩⟩
      · rw [← hyw]; simp [map_neg, Homeomorph.addLeft_symm]
      · rw [← hyw]; simp [map_neg, Homeomorph.addLeft_symm]
    rw [hsymm, hpre (-v) U]; exact vadd_add_cone K (-v) (toWeakSpace ℝ E ⁻¹' U)
  simpa only [isWeaklyKCompact_iff] using coneCover_iff A (v +ᵥ A) (addLeftEquiv v)
    (addLeftEquiv_image v A).symm (toWeakSpace ℝ E) h h1
    fun U ↦ by rw [hpre v U]; exact vadd_add_cone K v _

/-- Left translation `v +ᵥ A` preserves `IsWeaklyKCompact`. -/
theorem IsWeaklyKCompact.vadd {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsWeaklyKCompact A) (v : E) : K.IsWeaklyKCompact (v +ᵥ A) :=
  (isWeaklyKCompact_vadd_iff K v A).mpr hA

/-- `IsWeaklyKCompact` is invariant under right singleton translation `A + {v}`. -/
theorem isWeaklyKCompact_add_singleton_iff (K : ProperCone ℝ E)
    (A : Set E) (v : E) : K.IsWeaklyKCompact (A + {v}) ↔ K.IsWeaklyKCompact A := by
  rw [add_singleton_eq_vadd]; exact isWeaklyKCompact_vadd_iff K v A

/-- Right singleton translation `A + {v}` preserves `IsWeaklyKCompact`. -/
theorem IsWeaklyKCompact.add_singleton {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsWeaklyKCompact A) (v : E) : K.IsWeaklyKCompact (A + {v}) :=
  (isWeaklyKCompact_add_singleton_iff K A v).mpr hA

/-- Positive scaling `c • A` (`0 < c`) preserves and reflects `IsWeaklyKCompact`. -/
theorem isWeaklyKCompact_smul_iff (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c) (A : Set E) :
    K.IsWeaklyKCompact (c • A) ↔ K.IsWeaklyKCompact A := by
  let h : WeakSpace ℝ E ≃ₜ WeakSpace ℝ E := smulHomeo hc.ne'
  let geq : E ≃ E :=
    { toFun := (c • ·), invFun := (c⁻¹ • ·),
      left_inv := inv_smul_smul₀ hc.ne', right_inv := smul_inv_smul₀ hc.ne' }
  have hg : geq '' A = c • A := by ext x; simp [geq, Set.mem_smul_set]
  have hpre : ∀ (r : ℝ) (hr : r ≠ 0) (U : Set (WeakSpace ℝ E)),
      toWeakSpace ℝ E ⁻¹' ((fun w : WeakSpace ℝ E ↦ r • w) '' U) =
        r • (toWeakSpace ℝ E ⁻¹' U) := fun r hr U ↦ by
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem₀ hr]
    refine ⟨?_, fun hx ↦ ⟨toWeakSpace ℝ E (r⁻¹ • x), hx, by rw [← map_smul, smul_inv_smul₀ hr]⟩⟩
    rintro ⟨w, hw, hwx⟩
    have heq : (toWeakSpace ℝ E) x = r • w := hwx.symm
    rw [← smul_inv_smul₀ hr x, map_smul] at heq
    rwa [← smul_right_injective (WeakSpace ℝ E) hr heq.symm]
  simpa only [isWeaklyKCompact_iff] using coneCover_iff A (c • A) geq hg.symm (toWeakSpace ℝ E) h
    (fun U ↦ by rw [show h.symm '' U = (c⁻¹ • ·) '' U from rfl, hpre c⁻¹ (inv_ne_zero hc.ne') U]
                exact smul_add_cone (inv_pos.mpr hc) K _)
    (fun U ↦ by rw [show h '' U = (c • ·) '' U from rfl, hpre c hc.ne' U]
                exact smul_add_cone hc K _)

/-- Positive scaling `c • A` (`0 < c`) preserves `IsWeaklyKCompact`. -/
theorem IsWeaklyKCompact.smul {K : ProperCone ℝ E} {A : Set E} (hA : K.IsWeaklyKCompact A)
    {c : ℝ} (hc : 0 < c) : K.IsWeaklyKCompact (c • A) :=
  (isWeaklyKCompact_smul_iff K hc A).mpr hA

/-- `IsKSeqCompact` is invariant under left translation `v +ᵥ A`. -/
theorem isKSeqCompact_vadd_iff [ContinuousAdd E] (K : ProperCone ℝ E) (v : E) (A : Set E) :
    K.IsKSeqCompact (v +ᵥ A) ↔ K.IsKSeqCompact A := by
  refine ⟨fun ⟨⟨_, a, ha, rfl⟩, hseq⟩ ↦ ⟨⟨a, ha⟩, fun b hb ↦ ?_⟩,
    fun ⟨⟨a, ha⟩, hseq⟩ ↦ ⟨⟨v +ᵥ a, Set.vadd_mem_vadd_set ha⟩, fun b hb ↦ ?_⟩⟩
  · obtain ⟨c, hc, y, hy, φ, hφ, hconv⟩ :=
      hseq (fun n ↦ v + b n) fun n ↦ Set.vadd_mem_vadd_set (hb n)
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hy
    have ht := (tendsto_const_nhds (x := -v)).add hconv
    rw [vadd_eq_add, neg_add_cancel_left] at ht
    exact ⟨c, hc, x, hx, φ, hφ, ht.congr fun n ↦ by abel⟩
  · classical
    choose u hu hub using fun n ↦ Set.mem_vadd_set.mp (hb n)
    obtain ⟨c, hc, x, hx, φ, hφ, hconv⟩ := hseq u hu
    refine ⟨c, hc, v + x, Set.vadd_mem_vadd_set hx, φ, hφ,
      ((tendsto_const_nhds (x := v)).add hconv).congr fun n ↦ ?_⟩
    rw [← hub (φ n), vadd_eq_add]; abel

/-- Left translation `v +ᵥ A` preserves `IsKSeqCompact`. -/
theorem IsKSeqCompact.vadd [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKSeqCompact A) (v : E) : K.IsKSeqCompact (v +ᵥ A) :=
  (isKSeqCompact_vadd_iff K v A).mpr hA

/-- `IsKSeqCompact` is invariant under right singleton translation `A + {v}`. -/
theorem isKSeqCompact_add_singleton_iff [ContinuousAdd E] (K : ProperCone ℝ E) (A : Set E)
    (v : E) : K.IsKSeqCompact (A + {v}) ↔ K.IsKSeqCompact A := by
  rw [add_singleton_eq_vadd]; exact isKSeqCompact_vadd_iff K v A

/-- Right singleton translation `A + {v}` preserves `IsKSeqCompact`. -/
theorem IsKSeqCompact.add_singleton [ContinuousAdd E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKSeqCompact A) (v : E) : K.IsKSeqCompact (A + {v}) :=
  (isKSeqCompact_add_singleton_iff K A v).mpr hA

/-- Positive scaling `c • A` (`0 < c`) preserves and reflects `IsKSeqCompact`. -/
theorem isKSeqCompact_smul_iff [ContinuousConstSMul ℝ E] (K : ProperCone ℝ E) {c : ℝ} (hc : 0 < c)
    (A : Set E) : K.IsKSeqCompact (c • A) ↔ K.IsKSeqCompact A := by
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  refine ⟨fun ⟨⟨_, a, ha, rfl⟩, hseq⟩ ↦ ⟨⟨a, ha⟩, fun b hb ↦ ?_⟩,
    fun ⟨hne, hseq⟩ ↦ ⟨hne.smul_set, fun b hb ↦ ?_⟩⟩
  · obtain ⟨d, hd, y, hy, φ, hφ, hconv⟩ :=
      hseq (fun n ↦ c • b n) fun n ↦ Set.smul_mem_smul_set (hb n)
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
    refine ⟨fun n ↦ c⁻¹ • d n, fun n ↦ K.smul_mem (hd n) hc_inv.le, x, hx, φ, hφ, ?_⟩
    simpa [smul_sub, inv_smul_smul₀ hc.ne'] using hconv.const_smul c⁻¹
  · classical
    choose u hu hub using fun n ↦ Set.mem_smul_set.mp (hb n)
    obtain ⟨d, hd, x, hx, φ, hφ, hconv⟩ := hseq u hu
    refine ⟨fun n ↦ c • d n, fun n ↦ K.smul_mem (hd n) hc.le, c • x, Set.smul_mem_smul_set hx,
      φ, hφ, (hconv.const_smul c).congr fun n ↦ by rw [← hub (φ n), smul_sub]⟩

/-- Positive scaling `c • A` (`0 < c`) preserves `IsKSeqCompact`. -/
theorem IsKSeqCompact.smul [ContinuousConstSMul ℝ E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKSeqCompact A) {c : ℝ} (hc : 0 < c) : K.IsKSeqCompact (c • A) :=
  (isKSeqCompact_smul_iff K hc A).mpr hA
end CompactTransScale

end TranslationAndScaling

/-! ### Compactness hierarchy, weak closedness, and dual attainment -/

section CompactnessHierarchy

section MonoidBridges
variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]

/-- Every nonempty bounded set is `K`-bounded. -/
theorem _root_.Bornology.IsBounded.isKBounded [Bornology E] {A : Set E} (hA : Bornology.IsBounded A)
    (K : ProperCone ℝ E) (hne : A.Nonempty) : K.IsKBounded A :=
  ⟨hne, A, hA, subset_add_cone K A⟩

/-- Every `K`-compact set is weakly `K`-compact. -/
theorem IsKCompact.isWeaklyKCompact {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKCompact A) :
    K.IsWeaklyKCompact A := by
  refine ⟨hA.1, fun 𝒰 hopen hcov ↦ ?_⟩
  let f : Set (WeakSpace ℝ E) → Set E := fun U ↦ toWeakSpace ℝ E ⁻¹' U
  have hcov' : A ⊆ ⋃ V ∈ f '' 𝒰, (V + (K : Set E)) := fun a ha ↦
    let ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (hcov ha)
    Set.mem_iUnion₂.mpr ⟨f U, ⟨U, hU, rfl⟩, hx⟩
  obtain ⟨ℱ', hℱ'sub, hℱ'fin, hℱ'cov⟩ :=
    hA.elim_finite_subcover
      (by rintro _ ⟨U, hU, rfl⟩; exact (hopen U hU).preimage (toWeakSpaceCLM ℝ E).continuous) hcov'
  refine ⟨(Set.image (toWeakSpace ℝ E)) '' ℱ', ?_, hℱ'fin.image _, fun a ha ↦ ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨U, hU, rfl⟩ := hℱ'sub hV
    simpa [f, (toWeakSpace ℝ E).surjective.image_preimage] using hU
  · obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (hℱ'cov ha)
    refine Set.mem_iUnion₂.mpr ⟨toWeakSpace ℝ E '' V, ⟨V, hV, rfl⟩, ?_⟩
    rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]

end MonoidBridges

section GeneralBridges

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

/-- Every nonempty compact set is `K`-compact. -/
theorem _root_.IsCompact.isKCompact [ContinuousAdd E] {A : Set E} (hA : IsCompact A)
    (K : ProperCone ℝ E) (hne : A.Nonempty) : K.IsKCompact A :=
  ⟨hne, fun _ hopen hcov ↦ hA.elim_finite_subcover_image (fun U hU ↦ (hopen U hU).add_right) hcov⟩

/-- Every nonempty weakly compact set is weakly `K`-compact. -/
theorem isWeaklyKCompact_of_isCompact_toWeakSpace (K : ProperCone ℝ E)
    {A : Set E} (hA : IsCompact (toWeakSpace ℝ E '' A)) (hne : A.Nonempty) :
    K.IsWeaklyKCompact A := by
  refine ⟨hne, fun 𝒰 hopen hcov ↦ ?_⟩
  have hcov_w : toWeakSpace ℝ E '' A ⊆ ⋃ U ∈ 𝒰, (U + toWeakSpace ℝ E '' (K : Set E)) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨U, hU, y, hy, k, hk, hyka⟩ := Set.mem_iUnion₂.mp (hcov ha)
    exact Set.mem_iUnion₂.mpr ⟨U, hU, toWeakSpace ℝ E y, hy, toWeakSpace ℝ E k, ⟨k, hk, rfl⟩,
      (map_add (toWeakSpace ℝ E) y k).symm.trans (congrArg _ hyka)⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ :=
    hA.elim_finite_subcover_image (fun U hU ↦ (hopen U hU).add_right) hcov_w
  refine ⟨ℱ, hℱsub, hℱfin, fun a ha ↦ ?_⟩
  obtain ⟨U, hU, u, hu, _, ⟨k, hk, rfl⟩, huka⟩ := Set.mem_iUnion₂.mp (hℱcov ⟨a, ha, rfl⟩)
  exact Set.mem_iUnion₂.mpr ⟨U, hU, (toWeakSpace ℝ E).symm u, by simpa, k, hk,
    (toWeakSpace ℝ E).injective (by simpa [map_add] using huka)⟩

/-- Every `K`-compact set in a first-countable space is `K`-sequentially compact. -/
theorem IsKCompact.isKSeqCompact [FirstCountableTopology E] {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKCompact A) : K.IsKSeqCompact A := by
  refine ⟨hA.1, fun a ha ↦ ?_⟩
  classical
  have hex : ∃ x ∈ A, ∀ U : Set E, IsOpen U → x ∈ U →
      {n : ℕ | a n ∈ U + (K : Set E)}.Infinite := by
    by_contra hnone
    push Not at hnone
    choose U_fn hUopen hxU hUfin using fun x : A ↦ hnone x.val x.property
    obtain ⟨t, ht⟩ := hA.elim_finite_subcover_indexed hUopen fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, x, hxU ⟨x, hx⟩, 0, K.zero_mem, add_zero x⟩
    have huniv : (Set.univ : Set ℕ) ⊆ ⋃ x ∈ t, {n : ℕ | a n ∈ U_fn x + (K : Set E)} := fun n _ ↦
      let ⟨x, hxt, hmem⟩ := Set.mem_iUnion₂.mp (ht (ha n))
      Set.mem_iUnion₂.mpr ⟨x, hxt, hmem⟩
    exact Set.infinite_univ ((t.finite_toSet.biUnion fun x _ ↦ hUfin x).subset huniv)
  obtain ⟨x, hxA, hxinf⟩ := hex
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hSinf : ∀ m : ℕ, {n : ℕ | a n ∈ interior (B m) + (K : Set E)}.Infinite := fun m ↦
    hxinf (interior (B m)) isOpen_interior (mem_interior_iff_mem_nhds.mpr (hB.mem m))
  have hnext : ∀ (m k : ℕ), ∃ n : ℕ, k < n ∧ a n ∈ interior (B m) + (K : Set E) := by
    intro m k
    obtain ⟨n, hnS, hnk⟩ := ((hSinf m).sdiff (Finset.finite_toSet (Finset.range (k + 1)))).nonempty
    exact ⟨n, by simpa [Finset.mem_range, Nat.lt_succ_iff, not_le] using hnk, hnS⟩
  let φ : ℕ → ℕ := Nat.rec ((hSinf 0).nonempty.choose) fun m prev ↦ (hnext (m + 1) prev).choose
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ (hnext (m + 1) (φ m)).choose_spec.1
  have hsub : ∀ m : ℕ, ∃ k ∈ K, a (φ m) - k ∈ B m := by
    intro m
    have hm : a (φ m) ∈ B m + (K : Set E) := match m with
      | 0 => Set.add_subset_add_right interior_subset (hSinf 0).nonempty.choose_spec
      | k + 1 => Set.add_subset_add_right interior_subset (hnext (k + 1) (φ k)).choose_spec.2
    obtain ⟨u, hu, k, hk, hauk⟩ := Set.mem_add.mp hm
    exact ⟨k, hk, by rwa [← hauk, add_sub_cancel_right]⟩
  choose k_sub hk_sub hBm using hsub
  have hc_ex : ∃ c : ℕ → E, (∀ n, c n ∈ K) ∧ ∀ m, c (φ m) = k_sub m := by
    let _ := Classical.propDecidable
    let fn : ℕ → E := fun n ↦ if h : ∃ m, φ m = n then k_sub h.choose else 0
    refine ⟨fn, fun n ↦ ?_, fun m ↦ ?_⟩
    · dsimp only [fn]; split_ifs
      · exact hk_sub _
      · exact K.zero_mem
    · dsimp only [fn]; split_ifs with h
      · rw [hφ_strict.injective h.choose_spec]
      · exact absurd ⟨m, rfl⟩ h
  obtain ⟨c, hcK, hcφ⟩ := hc_ex
  refine ⟨c, hcK, x, hxA, φ, hφ_strict, ?_⟩
  refine hB.toHasBasis.tendsto_right_iff.mpr fun m _ ↦ Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦
      ?_⟩
  rw [hcφ n]; exact hB.antitone hmn (hBm n)

/-- **Luc's weak-closedness theorem**: if `A` is weakly `K`-compact in a locally convex space `E`,
then `toWeakSpace ℝ E '' (A + K)` is closed in `WeakSpace ℝ E`. -/
theorem IsWeaklyKCompact.isClosed_toWeakSpace_add [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {K : ProperCone ℝ E} {A : Set E} (hA : K.IsWeaklyKCompact A) :
    IsClosed (toWeakSpace ℝ E '' (A + (K : Set E))) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x₀, rfl⟩ := (toWeakSpace ℝ E).surjective y
  have hx₀ : x₀ ∉ A + (K : Set E) := fun h ↦ hy ⟨x₀, h, rfl⟩
  have hKw_closed : IsClosed (toWeakSpace ℝ E '' (K : Set E)) := by
    rw [← closure_eq_iff_isClosed, ← K.convex.toWeakSpace_closure ℝ, K.isClosed.closure_eq]
  have hpair : ∀ a : A, ∃ W U : Set (WeakSpace ℝ E),
      IsOpen W ∧ IsOpen U ∧ toWeakSpace ℝ E x₀ ∈ W ∧ toWeakSpace ℝ E a.val ∈ U ∧
        ∀ w ∈ W, ∀ u ∈ U, w - u ∉ toWeakSpace ℝ E '' (K : Set E) := by
    intro a
    have hnot : toWeakSpace ℝ E x₀ - toWeakSpace ℝ E a.val ∉ toWeakSpace ℝ E '' (K : Set E) := by
      rintro ⟨k, hk, hwk⟩
      have heq : x₀ - a.val = k := (toWeakSpace ℝ E).injective (by simpa [map_sub] using hwk.symm)
      exact hx₀ ⟨a.val, a.property, k, hk, by rw [← heq]; exact add_sub_cancel a.val x₀⟩
    have hopenS : IsOpen {p : WeakSpace ℝ E × WeakSpace ℝ E |
        p.1 - p.2 ∉ toWeakSpace ℝ E '' (K : Set E)} :=
      hKw_closed.isOpen_compl.preimage (continuous_fst.sub continuous_snd)
    obtain ⟨W, U, hW, hU, hWx₀, hUa, hsub⟩ :=
      isOpen_prod_iff.mp hopenS (toWeakSpace ℝ E x₀) (toWeakSpace ℝ E a.val) hnot
    exact ⟨W, U, hW, hU, hWx₀, hUa, fun w hw u hu ↦ hsub (Set.mk_mem_prod hw hu)⟩
  choose W U hWopen hUopen hWx₀ hUa hdisj using hpair
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover_indexed hUopen fun a ha ↦
    Set.mem_iUnion.mpr ⟨⟨a, ha⟩, a, hUa ⟨a, ha⟩, 0, K.zero_mem, add_zero a⟩
  refine Filter.mem_of_superset
    ((t.finite_toSet.isOpen_biInter fun a _ ↦ hWopen a).mem_nhds
      (Set.mem_iInter₂.mpr fun a _ ↦ hWx₀ a)) ?_
  rintro w hw ⟨_, ⟨a, ha, k, hk, rfl⟩, rfl⟩
  obtain ⟨b, hbt, z, hz, k', hk', rfl⟩ := Set.mem_iUnion₂.mp (ht ha)
  have hmemK : toWeakSpace ℝ E (z + k' + k) - toWeakSpace ℝ E z ∈
      toWeakSpace ℝ E '' (K : Set E) :=
    ⟨k' + k, K.add_mem hk' hk, by rw [map_add, map_add, map_add]; abel⟩
  exact hdisj b _ (Set.mem_iInter₂.mp hw b hbt) (toWeakSpace ℝ E z) hz hmemK

/-- Every weakly `K`-compact set in a locally convex space is `K`-closed. -/
theorem IsWeaklyKCompact.isKClosed [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {K : ProperCone ℝ E} {A : Set E} (hA : K.IsWeaklyKCompact A) :
    K.IsKClosed A := by
  have hpre : IsClosed (toWeakSpace ℝ E ⁻¹' (toWeakSpace ℝ E '' (A + (K : Set E)))) :=
    hA.isClosed_toWeakSpace_add.preimage (toWeakSpaceCLM ℝ E).continuous
  rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective] at hpre

end GeneralBridges

section SeminormedAndNormedBridges

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `K`-sequentially compact set in a seminormed space is `K`-bounded. -/
theorem IsKSeqCompact.isKBounded {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKSeqCompact A) :
    K.IsKBounded A := by
  refine ⟨hA.1, ?_⟩
  by_contra hnbdd; push Not at hnbdd
  have hex : ∀ n : ℕ, ∃ a ∈ A, a ∉ Metric.closedBall (0 : E) n + (K : Set E) := by
    intro n; by_contra hsub; push Not at hsub
    exact hnbdd (Metric.closedBall (0 : E) n) Metric.isBounded_closedBall hsub
  choose a ha hna using hex
  obtain ⟨c, hc, x, _, φ, hφ, hconv⟩ := hA.2 a ha
  have hgt : ∀ n : ℕ, ∀ k ∈ K, (n : ℝ) < ‖a n - k‖ := by
    intro n k hk; by_contra hle; push Not at hle
    exact hna n ⟨a n - k, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
      k, hk, sub_add_cancel _ _⟩
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (hconv.norm.eventually (gt_mem_nhds (by linarith : ‖x‖ < ‖x‖ + 1)))
  obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
  let m := max M₁ N
  have hm₁ : ‖a (φ m) - c (φ m)‖ < ‖x‖ + 1 := hM₁ m (le_max_left _ _)
  have hm₂ : (m : ℝ) < ‖a (φ m) - c (φ m)‖ :=
    (Nat.cast_le.mpr (hφ.id_le m)).trans_lt (hgt (φ m) (c (φ m)) (hc (φ m)))
  have hm₃ : ‖x‖ + 1 < (m : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  linarith

/-- Every `K`-sequentially compact set in a seminormed space is `K`-closed. -/
theorem IsKSeqCompact.isKClosed {K : ProperCone ℝ E} {A : Set E} (hA : K.IsKSeqCompact A) :
    K.IsKClosed A := by
  rw [isKClosed_iff, ← isSeqClosed_iff_isClosed]
  intro z y hz hzy
  classical
  choose a ha k hk hzk using fun n ↦ Set.mem_add.mp (hz n)
  obtain ⟨c, hc, x, hxA, φ, hφ, hconv⟩ := hA.2 a ha
  have hsub_lim : Tendsto (fun n ↦ z (φ n) - (a (φ n) - c (φ n))) atTop (𝓝 (y - x)) :=
    (hzy.comp hφ.tendsto_atTop).sub hconv
  have hkc_mem : ∀ n, z (φ n) - (a (φ n) - c (φ n)) ∈ K := fun n ↦ by
    have heq : z (φ n) - (a (φ n) - c (φ n)) = k (φ n) + c (φ n) := by rw [← hzk (φ n)]; abel
    rw [heq]; exact K.add_mem (hk (φ n)) (hc (φ n))
  exact ⟨x, hxA, y - x, K.isClosed.mem_of_tendsto hsub_lim (Filter.Eventually.of_forall hkc_mem),
    add_sub_cancel x y⟩

/-- If `A` is `K`-sequentially compact and the closed unit ball is `K`-closed, then
`A + α • Metric.closedBall 0 1` is `K`-closed for every `α ≥ 0`. -/
theorem IsKSeqCompact.add_smul_closedBall_isKClosed {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsKSeqCompact A) (hD : K.IsKClosed (Metric.closedBall (0 : E) 1)) {α : ℝ}
    (hα : 0 ≤ α) : K.IsKClosed (A + α • Metric.closedBall (0 : E) 1) := by
  rcases hα.eq_or_lt with rfl | hαpos
  · have hzero : (0 : ℝ) • Metric.closedBall (0 : E) 1 = {0} :=
      Set.zero_smul_set ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hadd : A + ({0} : Set E) = A := by ext x; simp
    rw [hzero, hadd]; exact hA.isKClosed
  · have hDK : IsClosed (α • Metric.closedBall (0 : E) 1 + (K : Set E)) := by
      rw [← isKClosed_iff]; exact hD.smul hαpos
    rw [isKClosed_iff, ← isSeqClosed_iff_isClosed]
    intro z y hz hzy
    classical
    have hex : ∀ n, ∃ a ∈ A, ∃ d ∈ α • Metric.closedBall (0 : E) 1, ∃ k ∈ K,
        a + d + k = z n := fun n ↦
      let ⟨_, ⟨a, ha, d, hd, rfl⟩, k, hk, hzd⟩ := Set.mem_add.mp (hz n)
      ⟨a, ha, d, hd, k, hk, hzd⟩
    choose a ha d hd k hk hzk using hex
    obtain ⟨c, hc, x, hxA, φ, hφ, hconv⟩ := hA.2 a ha
    have hdiff_lim : Tendsto (fun n ↦ z (φ n) - (a (φ n) - c (φ n))) atTop (𝓝 (y - x)) :=
      (hzy.comp hφ.tendsto_atTop).sub hconv
    have hdiff_mem : ∀ n, z (φ n) - (a (φ n) - c (φ n)) ∈
        α • Metric.closedBall (0 : E) 1 + (K : Set E) := fun n ↦ by
      have heq : z (φ n) - (a (φ n) - c (φ n)) = d (φ n) + (k (φ n) + c (φ n)) := by
        rw [← hzk (φ n)]; abel
      rw [heq]; exact Set.add_mem_add (hd (φ n)) (K.add_mem (hk (φ n)) (hc (φ n)))
    obtain ⟨d₀, hd₀, k₀, hk₀, hdk⟩ := Set.mem_add.mp
      (hDK.mem_of_tendsto hdiff_lim (Filter.Eventually.of_forall hdiff_mem))
    refine ⟨x + d₀, Set.add_mem_add hxA hd₀, k₀, hk₀, ?_⟩
    calc (x + d₀) + k₀ = x + (d₀ + k₀) := add_assoc x d₀ k₀
      _ = x + (y - x) := by rw [hdk]
      _ = y := add_sub_cancel x y

end SeminormedAndNormedBridges

section ReflexiveAndDualMin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a reflexive real normed space, every nonempty closed, convex, and bounded set is weakly
`K`-compact for any proper cone `K`. -/
theorem isWeaklyKCompact_of_isClosed_convex_isBounded
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ E)) (K : ProperCone ℝ E)
    {A : Set E} (hclosed : IsClosed A) (hconv : Convex ℝ A) (hbdd : Bornology.IsBounded A)
    (hne : A.Nonempty) : K.IsWeaklyKCompact A :=
  isWeaklyKCompact_of_isCompact_toWeakSpace K
    (NormedSpace.isCompact_toWeakSpace_of_isClosed_convex_isBounded hrefl hclosed hconv hbdd) hne

/-- In a reflexive real normed space, the closed unit ball is `K`-closed for any proper cone `K`. -/
theorem isKClosed_closedBall_of_reflexive
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ E)) (K : ProperCone ℝ E) :
    K.IsKClosed (Metric.closedBall (0 : E) 1) :=
  (isWeaklyKCompact_of_isClosed_convex_isBounded hrefl K Metric.isClosed_closedBall
    (convex_closedBall 0 1) Metric.isBounded_closedBall
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩).isKClosed

/-- Every functional `xstar ∈ K.strongDual` attains its minimum on any weakly `K`-compact set
`A`. -/
theorem IsWeaklyKCompact.exists_isMinOn_of_mem_strongDual {K : ProperCone ℝ E} {A : Set E}
    (hA : K.IsWeaklyKCompact A) {xstar : StrongDual ℝ E} (hx : xstar ∈ K.strongDual) :
    ∃ a ∈ A, IsMinOn xstar A a := by
  let φ : WeakSpace ℝ E → ℝ := fun w ↦ WeakSpace.pairing ℝ E w xstar
  have hφ_cont : Continuous φ := LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) xstar
  have hbdd : BddBelow (xstar '' A) := by
    let U : ℤ → Set (WeakSpace ℝ E) := fun n ↦ {w | (n : ℝ) < φ w}
    have hcov : A ⊆ ⋃ n : ℤ, ((toWeakSpace ℝ E ⁻¹' U n) + (K : Set E)) := fun a _ ↦
      Set.mem_iUnion.mpr ⟨Int.floor (xstar a) - 1, a, by
        change (↑(Int.floor (xstar a) - 1) : ℝ) < xstar a; push_cast
        linarith [Int.floor_le (xstar a)], 0, K.zero_mem, add_zero a⟩
    obtain ⟨t, ht⟩ := hA.elim_finite_subcover_indexed
      (fun n ↦ isOpen_lt continuous_const hφ_cont) hcov
    have htne : t.Nonempty :=
      let ⟨_, ha⟩ := hA.nonempty; let ⟨n, hnt, _⟩ := Set.mem_iUnion₂.mp (ht ha); ⟨n, hnt⟩
    refine ⟨(t.min' htne : ℝ), ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hnt, y, hy, k, hk, rfl⟩ := Set.mem_iUnion₂.mp (ht ha)
    have hyn : (n : ℝ) < xstar y := hy
    have hmn : (t.min' htne : ℝ) ≤ n := Int.cast_le.mpr (Finset.min'_le t n hnt)
    have hxk : 0 ≤ xstar k := hx hk
    rw [map_add]; linarith
  let α : ℝ := sInf (xstar '' A)
  by_contra hno; push Not at hno
  have hgt : ∀ a ∈ A, α < xstar a := fun a ha ↦
    lt_of_le_of_ne (csInf_le hbdd ⟨a, ha, rfl⟩) fun heq ↦
      hno a ha fun b hb ↦ heq ▸ csInf_le hbdd ⟨b, hb, rfl⟩
  let V : {β : ℝ // α < β} → Set (WeakSpace ℝ E) := fun β ↦ {w | β.val < φ w}
  have hcov : A ⊆ ⋃ β : {β : ℝ // α < β}, ((toWeakSpace ℝ E ⁻¹' V β) + (K : Set E)) := by
    intro a ha
    have ha' := hgt a ha
    refine Set.mem_iUnion.mpr ⟨⟨(α + xstar a) / 2, by linarith⟩, a, ?_, 0, K.zero_mem, add_zero a⟩
    change (α + xstar a) / 2 < xstar a; linarith
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover_indexed
    (fun β ↦ isOpen_lt continuous_const hφ_cont) hcov
  have htne : t.Nonempty :=
    let ⟨_, ha⟩ := hA.nonempty; let ⟨β, hβt, _⟩ := Set.mem_iUnion₂.mp (ht ha); ⟨β, hβt⟩
  let β₀ : ℝ := t.inf' htne Subtype.val
  have hαβ₀ : α < β₀ := (Finset.lt_inf'_iff htne).mpr fun β _ ↦ β.property
  have hle_all : ∀ a ∈ A, β₀ ≤ xstar a := by
    intro a ha
    obtain ⟨β, hβt, y, hy, k, hk, rfl⟩ := Set.mem_iUnion₂.mp (ht ha)
    have hβ₀β : β₀ ≤ β.val := Finset.inf'_le Subtype.val hβt
    have hyβ : β.val < xstar y := hy
    have hxk : 0 ≤ xstar k := hx hk
    rw [map_add]; linarith
  have hβ₀_le : β₀ ≤ α := le_csInf ((hA.nonempty).image xstar) (by
    rintro _ ⟨a, ha, rfl⟩; exact hle_all a ha)
  linarith

end ReflexiveAndDualMin

end CompactnessHierarchy

end ProperCone

/-! ### Pontryagin difference -/

namespace Set
section PontryaginSub
/-- The *Pontryagin difference* `A ∸ B = {x | ∀ b ∈ B, x + b ∈ A}`. -/
def pontryaginSub {E : Type*} [Add E] (A B : Set E) : Set E :=
  {x : E | ∀ b ∈ B, x + b ∈ A}

lemma pontryaginSub_def {E : Type*} [Add E] (A B : Set E) :
    A.pontryaginSub B = {x : E | ∀ b ∈ B, x + b ∈ A} := rfl

@[simp, grind =] lemma mem_pontryaginSub_iff {E : Type*} [Add E] {A B : Set E} {x : E} :
    x ∈ A.pontryaginSub B ↔ ∀ b ∈ B, x + b ∈ A := .rfl

/-- Translation characterization of `Set.pontryaginSub`: `x ∈ A.pontryaginSub B ↔ {x} + B ⊆ A`. -/
theorem mem_pontryaginSub_iff_singleton_add_subset {E : Type*} [Add E] {A B : Set E} {x : E} :
    x ∈ A.pontryaginSub B ↔ {x} + B ⊆ A := by
  refine ⟨fun h z hz ↦ ?_, fun h b hb ↦ h (Set.add_mem_add (Set.mem_singleton x) hb)⟩
  obtain ⟨y, hy, b, hb, hxy⟩ := Set.mem_add.mp hz
  rw [Set.mem_singleton_iff.mp hy] at hxy
  have hxy' : x + b = z := hxy; rw [← hxy']; exact h b hb

/-- Intersection representation of `Set.pontryaginSub`: `A.pontryaginSub B = ⋂ b ∈ B, (A - {b})`. -/
theorem pontryaginSub_eq_iInter {E : Type*} [AddGroup E] (A B : Set E) :
    A.pontryaginSub B = ⋂ b ∈ B, (A - {b}) := by
  ext x; simp only [mem_pontryaginSub_iff, Set.mem_iInter, Set.mem_sub, Set.mem_singleton_iff]
  refine forall₂_congr fun b _ ↦ ⟨fun h ↦ ⟨x + b, h, b, rfl, add_sub_cancel_right x b⟩, ?_⟩
  rintro ⟨a, ha, y, rfl, hsub⟩
  have hsub' : a - y = x := hsub; rw [← hsub', sub_add_cancel]; exact ha

/-- Right cancellation inclusion for Pontryagin difference: `(A.pontryaginSub B) + B ⊆ A`. -/
theorem pontryaginSub_add_subset {E : Type*} [Add E] (A B : Set E) :
    A.pontryaginSub B + B ⊆ A := by
  rintro _ ⟨x, hx, b, hb, h⟩; dsimp only at h; rw [← h]; exact hx b hb

/-- Left cancellation inclusion for Pontryagin difference: `B + (A.pontryaginSub B) ⊆ A`. -/
theorem add_pontryaginSub_subset {E : Type*} [AddCommSemigroup E] (A B : Set E) :
    B + A.pontryaginSub B ⊆ A := by rw [add_comm]; exact pontryaginSub_add_subset A B

/-- `0 ∈ A.pontryaginSub B` if and only if `B ⊆ A`. -/
theorem zero_mem_pontryaginSub_iff {E : Type*} [AddMonoid E] {A B : Set E} :
    (0 : E) ∈ A.pontryaginSub B ↔ B ⊆ A := by
  simp only [mem_pontryaginSub_iff, zero_add, Set.subset_def]

/-- Pontryagin difference with the empty set on the right equals `Set.univ`. -/
@[simp] theorem pontryaginSub_empty_right {E : Type*} [Add E] (A : Set E) :
    A.pontryaginSub ∅ = Set.univ := by ext x; simp

/-- Pontryagin difference with a singleton `{b}` equals `A - {b}`. -/
theorem pontryaginSub_singleton_right {E : Type*} [AddGroup E] (A : Set E) (b : E) :
    A.pontryaginSub {b} = A - {b} := by rw [pontryaginSub_eq_iInter]; simp

/-- `Set.pontryaginSub` is monotone in its first argument. -/
theorem pontryaginSub_mono_left {E : Type*} [Add E] {A₁ A₂ B : Set E} (h : A₁ ⊆ A₂) :
    A₁.pontryaginSub B ⊆ A₂.pontryaginSub B := fun _ hx b hb ↦ h (hx b hb)

/-- `Set.pontryaginSub` is antitone in its second argument. -/
theorem pontryaginSub_anti_right {E : Type*} [Add E] {A B₁ B₂ : Set E} (h : B₁ ⊆ B₂) :
    A.pontryaginSub B₂ ⊆ A.pontryaginSub B₁ := fun _ hx b hb ↦ hx b (h hb)

/-- Pontryagin difference `A.pontryaginSub B` is closed whenever `A` is closed. -/
theorem isClosed_pontryaginSub {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousAdd E]
    {A : Set E} (hA : IsClosed A) (B : Set E) : IsClosed (A.pontryaginSub B) := by
  rw [pontryaginSub_eq_iInter]
  refine isClosed_biInter fun b _ ↦ ?_
  have heq : A - {b} = (fun x ↦ x + (-b)) '' A := by
    ext x; simp only [Set.mem_sub, Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun ⟨a, ha, _, rfl, h⟩ ↦ ⟨a, ha, by rw [← sub_eq_add_neg, h]⟩,
      fun ⟨a, ha, h⟩ ↦ ⟨a, ha, b, rfl, by rw [sub_eq_add_neg, h]⟩⟩
  rw [heq]; exact (Homeomorph.addRight (-b)).isClosed_image.mpr hA

/-- Pontryagin difference `A.pontryaginSub B` is convex whenever `A` is convex. -/
theorem convex_pontryaginSub {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E}
    (hA : Convex ℝ A) (B : Set E) : Convex ℝ (A.pontryaginSub B) := by
  rw [pontryaginSub_eq_iInter]
  exact convex_iInter fun b ↦ convex_iInter fun _ ↦ hA.sub (convex_singleton b)
end PontryaginSub
end Set

/-! ### Concrete `ℓ²(ℕ)` unit-ball witness -/

namespace ProperCone

section L2Witnesses

/-- The closed unit ball in `ℓ²(ℕ)` is weakly `nonnegL2Cone`-compact. -/
theorem isWeaklyKCompact_closedBall_nonnegL2Cone :
    nonnegL2Cone.IsWeaklyKCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  isWeaklyKCompact_of_isClosed_convex_isBounded
    NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace nonnegL2Cone
    Metric.isClosed_closedBall (convex_closedBall 0 1) Metric.isBounded_closedBall
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

private lemma lp_single_norm_one (n : ℕ) :
    ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1 := by
  have hsq : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_single_right (𝕜 := ℝ)]; simp
  nlinarith [norm_nonneg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ))]

/-- The closed unit ball in `ℓ²(ℕ)` is not `nonnegL2Cone`-sequentially compact. -/
theorem not_isKSeqCompact_closedBall_nonnegL2Cone :
    ¬ nonnegL2Cone.IsKSeqCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro hseq
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  let a : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ -e n
  have ha : ∀ n, a n ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, lp_single_norm_one]
  obtain ⟨c, hc, x, hx, φ, hφ, hconv⟩ := hseq.2 a ha
  have hxnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hxsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hsq_bound : ∀ m : ℕ, 1 + ‖c (φ m)‖ ^ 2 ≤ ‖a (φ m) - c (φ m)‖ ^ 2 := fun m ↦ by
    have heq : a (φ m) - c (φ m) = -(e (φ m) + c (φ m)) := by dsimp [a]; abel
    rw [heq, norm_neg, norm_add_sq_real, lp_single_norm_one, one_pow]
    have hinner : 0 ≤ ⟪e (φ m), c (φ m)⟫ := by
      change 0 ≤ ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ m) (1 : ℝ), c (φ m)⟫
      rw [real_inner_comm, lp.inner_single_right (𝕜 := ℝ)]; simpa using hc (φ m) (φ m)
    linarith
  have hnorm_lim : Tendsto (fun m ↦ ‖a (φ m) - c (φ m)‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) :=
    (hconv.norm).pow 2
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (hnorm_lim.eventually (gt_mem_nhds (by linarith : ‖x‖ ^ 2 < ‖x‖ ^ 2 + 1 / 16)))
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hconv (1 / 8 : ℝ) (by norm_num)
  let M := max M₁ M₂
  have hc_lt : ∀ m, M₁ ≤ m → ‖c (φ m)‖ < 1 / 4 := fun m hm ↦ by
    have h1 := hM₁ m hm; have h2 := hsq_bound m
    have hsq : ‖c (φ m)‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by linarith
    nlinarith [norm_nonneg (c (φ m))]
  have hcM : ‖c (φ M)‖ < 1 / 4 := hc_lt M (le_max_left _ _)
  have hcM1 : ‖c (φ (M + 1))‖ < 1 / 4 := hc_lt (M + 1) (Nat.le_succ_of_le (le_max_left _ _))
  have hdiff_ac : ‖(a (φ (M + 1)) - c (φ (M + 1))) - (a (φ M) - c (φ M))‖ < 1 / 4 := by
    have h1 : dist (a (φ M) - c (φ M)) x < 1 / 8 := hM₂ M (le_max_right _ _)
    have h2 : dist (a (φ (M + 1)) - c (φ (M + 1))) x < 1 / 8 :=
      hM₂ (M + 1) (Nat.le_succ_of_le (le_max_right _ _))
    calc ‖(a (φ (M + 1)) - c (φ (M + 1))) - (a (φ M) - c (φ M))‖
        = dist (a (φ (M + 1)) - c (φ (M + 1))) (a (φ M) - c (φ M)) := (dist_eq_norm _ _).symm
      _ ≤ dist (a (φ (M + 1)) - c (φ (M + 1))) x + dist x (a (φ M) - c (φ M)) :=
          dist_triangle _ _ _
      _ < 1 / 8 + 1 / 8 := by rw [dist_comm x]; exact add_lt_add h2 h1
      _ = 1 / 4 := by norm_num
  have htri : ‖e (φ M) - e (φ (M + 1))‖ < 3 / 4 := by
    have heq : e (φ M) - e (φ (M + 1)) =
        ((a (φ (M + 1)) - c (φ (M + 1))) - (a (φ M) - c (φ M))) + (c (φ (M + 1)) - c (φ M)) := by
      dsimp [a]; abel
    have hn1 := heq ▸ norm_add_le ((a (φ (M + 1)) - c (φ (M + 1))) - (a (φ M) - c (φ M)))
      (c (φ (M + 1)) - c (φ M))
    have hn2 := norm_sub_le (c (φ (M + 1))) (c (φ M))
    linarith
  have hsq_e : ‖e (φ M) - e (φ (M + 1))‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, lp_single_norm_one, lp_single_norm_one]
    have horth : ⟪e (φ M), e (φ (M + 1))⟫ = 0 := by
      change ⟪lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ M) (1 : ℝ),
        lp.single (E := fun _ : ℕ ↦ ℝ) 2 (φ (M + 1)) (1 : ℝ)⟫ = 0
      rw [lp.inner_single_right (𝕜 := ℝ)]
      simp [Pi.single_eq_of_ne (hφ (Nat.lt_succ_self M)).ne.symm]
    rw [horth]; norm_num
  nlinarith [norm_nonneg (e (φ M) - e (φ (M + 1)))]

/-- The closed unit ball in `ℓ²(ℕ)` is not `nonnegL2Cone`-compact. -/
theorem not_isKCompact_closedBall_nonnegL2Cone :
    ¬ nonnegL2Cone.IsKCompact (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  fun h ↦ not_isKSeqCompact_closedBall_nonnegL2Cone h.isKSeqCompact

end L2Witnesses

end ProperCone
