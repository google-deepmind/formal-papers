module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

namespace PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization

/-!
# Lattice Hypercube Tilings: Definitions and Geometric Foundations

This module introduces the core definitions for lattice tilings of `ℝ^n` by translates of the
half-open unit hypercube `[0, 1)^n`, discrete box tilings of `ℤ^n`, and direct cyclic
factorizations of finite abelian groups, together with the foundational geometric properties of
lattice cube tilings: the unit-cube packing condition, finiteness of bounded lattice points,
generation by neighbor vectors, and determinant/matrix characterizations (`|det A| = 1`).
-/

section Definitions

/-- The half-open unit hypercube `[0, 1)^n` in `ℝ^n`. -/
@[expose] public def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, 0 ≤ x i ∧ x i < 1}

/-- An additive subgroup `L ≤ ℝ^n` tiles `ℝ^n` by translates of `[0, 1)^n` if every point
`x ∈ ℝ^n` has a unique representation `x = v + u` with `v ∈ L` and `u ∈ [0, 1)^n`. -/
@[expose] public def IsLatticeCubeTiling {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) : Prop :=
  ∀ x : Fin n → ℝ, ∃! v : Fin n → ℝ, v ∈ L ∧ x - v ∈ unitCube n

/-- A lattice `L ≤ ℝ^n` is facet-twin-free if it contains no standard basis vector `e_i`,
meaning no two cubes `v + [0, 1)^n` and `(v + e_i) + [0, 1)^n` share a complete facet. -/
@[expose] public def IsFacetTwinFree {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) : Prop :=
  ∀ i : Fin n, Pi.single i (1 : ℝ) ∉ L

/-- An additive subgroup `L ≤ ℝ^n` is rational if every coordinate of every vector in `L` is
a rational number. -/
@[expose] public def IsRationalLattice {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) : Prop :=
  ∀ v ∈ L, ∀ i : Fin n, ∃ q : ℚ, (q : ℝ) = v i

/-- An additive subgroup `L ≤ ℤ^n` tiles `ℤ^n` by the discrete box `∏ i, {0, ..., k i - 1}`
if every `z ∈ ℤ^n` has a unique representation `z = w + c` with `w ∈ L` and `0 ≤ c i < k i`. -/
@[expose] public def IsDiscreteBoxTiling {n : ℕ} (k : Fin n → ℕ)
    (L : AddSubgroup (Fin n → ℤ)) : Prop :=
  ∀ z : Fin n → ℤ, ∃! w : Fin n → ℤ, w ∈ L ∧ ∀ i : Fin n, 0 ≤ z i - w i ∧ z i - w i < k i

/-- The cyclic subset `{1, g, g^2, ..., g^{k-1}}` of a group `G`. -/
@[expose] public def cyclicSubset {G : Type*} [Monoid G] (g : G) (k : ℕ) : Set G :=
  {x | ∃ r : ℕ, r < k ∧ x = g ^ r}

/-- A subset `S ⊆ G` is a subgroup set if it is the underlying set of some subgroup of `G`. -/
@[expose] public def IsSubgroupSet {G : Type*} [Group G] (S : Set G) : Prop :=
  ∃ H : Subgroup G, (H : Set G) = S

/-- Elements `g : Fin n → G` and lengths `k : Fin n → ℕ` form a direct cyclic factorization of
an abelian group `G` if every element of `G` is uniquely expressible as `∏ i, g i ^ c i` with
`0 ≤ c i < k i`. -/
@[expose] public def IsCyclicFactorization {n : ℕ} {G : Type*} [CommGroup G]
    (g : Fin n → G) (k : Fin n → ℕ) : Prop :=
  Function.Bijective (fun c : (i : Fin n) → Fin (k i) => ∏ i : Fin n, g i ^ (c i : ℕ))

/-- A cyclic factorization `(g, k)` has no subgroup factor if none of the cyclic subsets
`{1, g i, ..., (g i)^(k i - 1)}` is a subgroup of `G`. -/
@[expose] public def HasNoSubgroupFactor {n : ℕ} {G : Type*} [CommGroup G]
    (g : Fin n → G) (k : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, ¬ IsSubgroupSet (cyclicSubset (g i) (k i))

/-- The additive homomorphism `ℤ^n →+ ℝ^n` given by multiplying integer vectors by a real
`n × n` matrix `A`. -/
@[expose] public def matrixIntHom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun z := A.mulVec (fun j => (z j : ℝ))
  map_zero' := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  map_add' x y := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

/-- The coordinatewise rescaling homomorphism `ℤ^n →+ ℝ^n` sending `z i ↦ (z i : ℝ) / (k i : ℝ)`. -/
@[expose] public noncomputable def scaleInvHom {n : ℕ} (k : Fin n → ℕ) :
    (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun z i := (z i : ℝ) / (k i : ℝ)
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp [add_div]

/-- The kernel in `ℤ^n` of the homomorphism `z ↦ ∏ i, g i ^ z i` into a commutative group `G`. -/
@[expose] public def zpowProdKer {n : ℕ} {G : Type*} [CommGroup G] (g : Fin n → G) :
    AddSubgroup (Fin n → ℤ) where
  carrier := {z | ∏ i : Fin n, g i ^ z i = 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] at hx hy ⊢
    rw [hx, hy, mul_one]
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib] at hx ⊢
    rw [hx, inv_one]

end Definitions

section GeometricProperties

private lemma volume_unitCube (n : ℕ) : MeasureTheory.volume (unitCube n) = 1 := by
  have hEq : unitCube n = Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Set.mem_Ico]
  rw [hEq, MeasureTheory.volume_pi_pi]
  simp

/-- Any lattice cube tiling `L` satisfies the packing condition `L ∩ (-1, 1)^n = {0}`. -/
public lemma isLatticeCubeTiling_packing {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hL : IsLatticeCubeTiling L) {v : Fin n → ℝ} (hv : v ∈ L)
    (hsmall : ∀ i : Fin n, |v i| < 1) : v = 0 := by
  let x : Fin n → ℝ := fun i => max 0 (v i)
  have hx0 : x - 0 ∈ unitCube n := by
    intro i
    have hi := abs_lt.mp (hsmall i)
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, x]
    exact ⟨le_max_left 0 (v i), max_lt zero_lt_one hi.2⟩
  have hxv : x - v ∈ unitCube n := by
    intro i
    have hi := abs_lt.mp (hsmall i)
    simp only [Pi.sub_apply, x]
    constructor
    · linarith [le_max_right 0 (v i)]
    · rcases le_total 0 (v i) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
  exact (hL x).unique ⟨hv, hxv⟩ ⟨L.zero_mem, hx0⟩

/-- A subgroup satisfying the open unit-cube packing condition intersects every closed box
`[-R, R]^n` in a finite set. -/
public lemma finite_bounded_of_packing {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hpack : ∀ v ∈ L, (∀ i : Fin n, |v i| < 1) → v = 0) (R : ℝ) :
    Set.Finite {v : Fin n → ℝ | v ∈ L ∧ ∀ i : Fin n, |v i| ≤ R} := by
  let f : (Fin n → ℝ) → (Fin n → ℤ) := fun v i => ⌊v i⌋
  let B : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-⌈R⌉) ⌈R⌉)
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine B.finite_toSet.subset ?_
    rintro _ ⟨v, ⟨_, hvR⟩, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hvi := abs_le.mp (hvR i)
    have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact (Int.cast_le (R := ℝ)).mp (by linarith [Int.floor_le (v i)])
  · intro v hv w hw hvw
    have hsub : v - w = 0 := hpack (v - w) (L.sub_mem hv.1 hw.1) fun i => by
      have hi : ⌊v i⌋ = ⌊w i⌋ := congrFun hvw i
      have hv1 : (⌊v i⌋ : ℝ) ≤ v i := Int.floor_le (v i)
      have hv2 : v i < (⌊v i⌋ : ℝ) + 1 := Int.lt_floor_add_one (v i)
      have hw1 : (⌊w i⌋ : ℝ) ≤ w i := Int.floor_le (w i)
      have hw2 : w i < (⌊w i⌋ : ℝ) + 1 := Int.lt_floor_add_one (w i)
      rw [Pi.sub_apply, abs_lt]
      rw [hi] at hv1 hv2
      constructor <;> linarith
    exact sub_eq_zero.mp hsub

/-- Every lattice cube tiling `L ≤ ℝ^n` is generated as an additive subgroup by its finite
set of neighbors `{v ∈ L | ∀ i, |v i| ≤ 1}`. -/
public lemma isLatticeCubeTiling_generated_by_neighbors {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hL : IsLatticeCubeTiling L) :
    AddSubgroup.closure {v : Fin n → ℝ | v ∈ L ∧ ∀ i : Fin n, |v i| ≤ 1} = L := by
  set H := AddSubgroup.closure {v : Fin n → ℝ | v ∈ L ∧ ∀ i : Fin n, |v i| ≤ 1}
  have hHL : H ≤ L := by
    change AddSubgroup.closure _ ≤ L
    rw [AddSubgroup.closure_le]
    exact fun v hv => hv.1
  have hS : Set.Finite {v : Fin n → ℝ | v ∈ L ∧ ∀ i : Fin n, |v i| ≤ 2} :=
    finite_bounded_of_packing (fun v hv hs => isLatticeCubeTiling_packing hL hv hs) 2
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      ∀ u ∈ L, (∀ i : Fin n, |u i| < 1 + δ) → ∀ i : Fin n, |u i| ≤ 1 := by
    classical
    let B : Finset ℝ :=
      (hS.toFinset.biUnion (fun v => Finset.univ.image (fun i : Fin n => |v i| - 1))).filter
        (fun r => 0 < r)
    by_cases hB : B.Nonempty
    · refine ⟨min 1 (B.min' hB), lt_min zero_lt_one (Finset.mem_filter.mp (B.min'_mem hB)).2, ?_⟩
      intro u huL hsmall i
      have huS : u ∈ hS.toFinset := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨huL, fun j => ?_⟩
        have h1 := hsmall j
        have h2 : min 1 (B.min' hB) ≤ 1 := min_le_left _ _
        linarith
      by_contra hgt
      push Not at hgt
      have hmem : |u i| - 1 ∈ B := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩,
          by linarith⟩
      have hmin : min 1 (B.min' hB) ≤ |u i| - 1 :=
        le_trans (min_le_right _ _) (Finset.min'_le B _ hmem)
      linarith [hsmall i]
    · refine ⟨1, zero_lt_one, ?_⟩
      intro u huL hsmall i
      have huS : u ∈ hS.toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨huL, fun j => by linarith [hsmall j]⟩
      by_contra hgt
      push Not at hgt
      have hmem : |u i| - 1 ∈ B := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩,
          by linarith⟩
      exact hB ⟨|u i| - 1, hmem⟩
  rcases hδ_exists with ⟨δ, hδ_pos, hδ_gap⟩
  have hstep : ∀ x y v w : Fin n → ℝ, v ∈ L → w ∈ L →
      x - v ∈ unitCube n → y - w ∈ unitCube n → dist y x < δ → w - v ∈ H := by
    intro x y v w hv hw hxv hyw hdist
    have hsmall : ∀ i : Fin n, |(w - v) i| < 1 + δ := by
      intro i
      have hdi : |y i - x i| < δ := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hδ_pos).mp hdist i
      rw [abs_lt] at hdi ⊢
      have h1 := hxv i
      have h2 := hyw i
      simp only [Pi.sub_apply] at h1 h2 ⊢
      constructor <;> linarith
    exact AddSubgroup.subset_closure ⟨L.sub_mem hw hv, hδ_gap (w - v) (L.sub_mem hw hv) hsmall⟩
  let U : Set (Fin n → ℝ) := {x | ∃ v ∈ H, x - v ∈ unitCube n}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨v, hvH, hxv⟩
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    rcases (hL y).exists with ⟨w, hwL, hyw⟩
    have hwvH : w - v ∈ H := hstep x y v w (hHL hvH) hwL hxv hyw hy
    have hwH : w ∈ H := by
      simpa [sub_add_cancel] using H.add_mem hwvH hvH
    exact ⟨w, hwH, hyw⟩
  have hUc_open : IsOpen Uᶜ := by
    rw [Metric.isOpen_iff]
    intro x hx
    rcases (hL x).exists with ⟨v, hvL, hxv⟩
    have hv_notH : v ∉ H := fun hvH => hx ⟨v, hvH, hxv⟩
    refine ⟨δ, hδ_pos, fun y hy hyU => ?_⟩
    rcases hyU with ⟨w, hwH, hyw⟩
    have hwvH : w - v ∈ H := hstep x y v w hvL (hHL hwH) hxv hyw hy
    have hvH : v ∈ H := by
      simpa [sub_sub_cancel] using H.sub_mem hwH hwvH
    exact hv_notH hvH
  have h0U : (0 : Fin n → ℝ) ∈ U := ⟨0, H.zero_mem, by simp [unitCube]⟩
  have hU_univ : U = Set.univ := by
    rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hUc_open, hU_open⟩ with hU_empty | hU_univ
    · exfalso
      rw [hU_empty] at h0U
      exact h0U
    · exact hU_univ
  refine le_antisymm hHL (fun v hvL => ?_)
  have hvU : v ∈ U := by
    rw [hU_univ]
    trivial
  rcases hvU with ⟨w, hwH, hvw⟩
  have hvv : v - v ∈ unitCube n := by simp [unitCube]
  have hwv : w = v := (hL v).unique ⟨hHL hwH, hvw⟩ ⟨hvL, hvv⟩
  exact hwv ▸ hwH

/-- Every lattice cube tiling `L ≤ ℝ^n` is the image of `ℤ^n` under a real `n × n` matrix `A`
with `|det A| = 1`. -/
public lemma isLatticeCubeTiling_exists_matrix {n : ℕ} {L : AddSubgroup (Fin n → ℝ)}
    (hL : IsLatticeCubeTiling L) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      |A.det| = 1 ∧ (L : Set (Fin n → ℝ)) = Set.range (matrixIntHom A) := by
  classical
  let M : Submodule ℤ (Fin n → ℝ) := L.toIntSubmodule
  have h_disc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
    refine ⟨Metric.ball (0 : Fin n → ℝ) 1, Metric.isOpen_ball, ?_⟩
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
      Submodule.mk_eq_zero]
    constructor
    · intro hlt
      exact isLatticeCubeTiling_packing hL hv fun i =>
        lt_of_le_of_lt (norm_le_pi_norm v i) hlt
    · rintro rfl
      simp
  have h_span : Submodule.span ℝ (M : Set (Fin n → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hclosed : IsClosed (Submodule.span ℝ (M : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      Submodule.isClosed_of_finiteDimensional _
    have hex : ∀ k : ℕ, ∃ v : Fin n → ℝ, v ∈ L ∧ ((k : ℝ) + 1) • x - v ∈ unitCube n :=
      fun k => let ⟨v, hv, _⟩ := hL (((k : ℝ) + 1) • x); ⟨v, hv⟩
    choose v hvL hvCube using hex
    let u : ℕ → Fin n → ℝ := fun k => ((k : ℝ) + 1)⁻¹ • v k
    have hu_mem : ∀ k : ℕ, u k ∈ (Submodule.span ℝ (M : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      intro k
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hvL k))
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsub : u k - x = -(((k : ℝ) + 1)⁻¹ • (((k : ℝ) + 1) • x - v k)) := by
        simp only [u, smul_sub, inv_smul_smul₀ hk.ne', neg_sub]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), one_div]
      have hnorm : ‖((k : ℝ) + 1) • x - v k‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hi := hvCube k i
        rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
        exact hi.2.le
      calc ((k : ℝ) + 1)⁻¹ * ‖((k : ℝ) + 1) • x - v k‖
          ≤ ((k : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hk.le)
        _ = ((k : ℝ) + 1)⁻¹ := mul_one _
    exact hclosed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  have : DiscreteTopology M := h_disc
  have : IsZLattice ℝ M := ⟨h_span⟩
  have : Module.Free ℤ M := ZLattice.module_free ℝ M
  have : Module.Finite ℤ M := ZLattice.module_finite ℝ M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ M, Module.finrank_fin_fun]
  let b : Module.Basis (Fin n) ℤ M :=
    (Module.Free.chooseBasis ℤ M).reindex (Fintype.equivFinOfCardEq hcard)
  let A : Matrix (Fin n) (Fin n) ℝ := (Matrix.of (Subtype.val ∘ b)).transpose
  have hA : ∀ i j, A i j = (b j : Fin n → ℝ) i := fun _ _ => rfl
  have hfund : MeasureTheory.IsAddFundamentalDomain M (unitCube n) MeasureTheory.volume := by
    refine MeasureTheory.IsAddFundamentalDomain.mk' ?_ ?_
    · have hEq : unitCube n = Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
        ext x
        simp [unitCube, Set.mem_Ico]
      rw [hEq]
      exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
    · intro x
      obtain ⟨v, ⟨hvL, hvC⟩, huniq⟩ := hL x
      refine ⟨⟨-v, L.neg_mem hvL⟩, ?_, ?_⟩
      · change -v + x ∈ unitCube n
        simpa [sub_eq_neg_add] using hvC
      · rintro ⟨w, hwM⟩ hwC
        change w + x ∈ unitCube n at hwC
        have hneg : -w = v := huniq (-w) ⟨L.neg_mem hwM, by simpa [sub_neg_eq_add,
            add_comm] using hwC⟩
        ext
        simp [← hneg]
  have hdet : |A.det| = 1 := by
    have hcov1 : ZLattice.covolume M MeasureTheory.volume = |A.det| := by
      rw [ZLattice.covolume_eq_det M b]
      dsimp only [A]
      rw [Matrix.det_transpose]
    have hcov2 : ZLattice.covolume M MeasureTheory.volume = 1 := by
      rw [ZLattice.covolume_eq_measure_fundamentalDomain M MeasureTheory.volume hfund,
        MeasureTheory.measureReal_def, volume_unitCube]
      simp
    linarith
  refine ⟨A, hdet, ?_⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_range]
  constructor
  · intro hx
    refine ⟨fun j => b.repr ⟨x, hx⟩ j, ?_⟩
    have hsum : (∑ j : Fin n, b.repr ⟨x, hx⟩ j • b j : M) = ⟨x, hx⟩ := b.sum_repr ⟨x, hx⟩
    ext i
    have hi := congrArg (fun (y : M) => (y : Fin n → ℝ) i) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, zsmul_eq_mul] at hi
    simpa [matrixIntHom, Matrix.mulVec, dotProduct, hA, mul_comm] using hi
  · rintro ⟨z, rfl⟩
    have hmem : (∑ j : Fin n, z j • (b j : Fin n → ℝ)) ∈ L :=
      L.sum_mem fun j _ => L.zsmul_mem (b j).property (z j)
    convert hmem using 1
    ext i
    simp [matrixIntHom, Matrix.mulVec, dotProduct, hA, zsmul_eq_mul, mul_comm]

/-- If an invertible matrix `A` generates a lattice packing of `[0, 1)^n`, then `|det A| ≥ 1`. -/
public lemma matrix_packing_det_ge_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : A.det ≠ 0)
    (hpack : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom A z i|) :
    1 ≤ |A.det| := by
  have hCubeMeas : MeasurableSet (unitCube n) := by
    have hEq : unitCube n = Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
      ext x
      simp [unitCube, Set.mem_Ico]
    rw [hEq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  let S : Set (Fin n → ℝ) := A.mulVecLin ⁻¹' unitCube n
  have hSMeas : MeasurableSet S :=
    hCubeMeas.preimage (LinearMap.continuous_of_finiteDimensional A.mulVecLin).measurable
  let U : (Fin n → ℤ) → Set (Fin n → ℝ) :=
    fun z => (fun x : Fin n → ℝ => x + fun i => (z i : ℝ)) ⁻¹' S ∩ unitCube n
  have hUMeas : ∀ z : Fin n → ℤ, MeasurableSet (U z) := fun z =>
    (hSMeas.preimage (measurable_id.add measurable_const)).inter hCubeMeas
  have hDisj : Pairwise (Function.onFun Disjoint U) := by
    intro z₁ z₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    have hd : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨i, hi⟩ := hpack (z₁ - z₂) hd
    have h1 : A.mulVec (y + fun j => (z₁ j : ℝ)) ∈ unitCube n := hy₁.1
    have h2 : A.mulVec (y + fun j => (z₂ j : ℝ)) ∈ unitCube n := hy₂.1
    have hdiff : matrixIntHom A (z₁ - z₂) i =
        A.mulVec (y + fun j => (z₁ j : ℝ)) i - A.mulVec (y + fun j => (z₂ j : ℝ)) i := by
      simp only [matrixIntHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, Int.cast_sub,
        Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
        add_sub_add_left_eq_sub, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff] at hi
    have h1i := h1 i
    have h2i := h2 i
    have hlt : |A.mulVec (y + fun j => (z₁ j : ℝ)) i - A.mulVec (y + fun j => (z₂ j : ℝ)) i| < 1 :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  have hSub : S ⊆ ⋃ z : Fin n → ℤ, (fun x : Fin n → ℝ => x + fun i => -(z i : ℝ)) ⁻¹' U z := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨fun i => ⌊x i⌋, ?_⟩
    refine ⟨?_, ?_⟩
    · change (x + fun i => -(⌊x i⌋ : ℝ)) + (fun i => (⌊x i⌋ : ℝ)) ∈ S
      have hEq : (x + fun i => -(⌊x i⌋ : ℝ)) + (fun i => (⌊x i⌋ : ℝ)) = x := by
        ext i
        simp
      rwa [hEq]
    · intro i
      simp only [Pi.add_apply]
      constructor
      · linarith [Int.floor_le (x i)]
      · linarith [Int.lt_floor_add_one (x i)]
  have hVolS : MeasureTheory.volume S ≤ 1 := by
    calc MeasureTheory.volume S
        ≤ MeasureTheory.volume
            (⋃ z : Fin n → ℤ, (fun x : Fin n → ℝ => x + fun i => -(z i : ℝ)) ⁻¹' U z) :=
          MeasureTheory.measure_mono hSub
      _ ≤ ∑' z : Fin n → ℤ,
            MeasureTheory.volume ((fun x : Fin n → ℝ => x + fun i => -(z i : ℝ)) ⁻¹' U z) :=
          MeasureTheory.measure_iUnion_le _
      _ = ∑' z : Fin n → ℤ, MeasureTheory.volume (U z) := by
          congr 1
          ext z
          exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume _ _
      _ = MeasureTheory.volume (⋃ z : Fin n → ℤ, U z) :=
          (MeasureTheory.measure_iUnion hDisj hUMeas).symm
      _ ≤ MeasureTheory.volume (unitCube n) :=
          MeasureTheory.measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
      _ = 1 := volume_unitCube n
  have hSurj : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨A⁻¹.mulVec y, ?_⟩
    change A.mulVec (A⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hImg : A.mulVecLin '' S = unitCube n := Set.image_preimage_eq _ hSurj
  have hVol : (1 : ENNReal) = ENNReal.ofReal |A.det| * MeasureTheory.volume S := by
    rw [← volume_unitCube n, ← hImg, MeasureTheory.Measure.addHaar_image_linearMap,
      Matrix.det_mulVecLin]
  have hLe : (1 : ENNReal) ≤ ENNReal.ofReal |A.det| := by
    calc (1 : ENNReal)
        = ENNReal.ofReal |A.det| * MeasureTheory.volume S := hVol
      _ ≤ ENNReal.ofReal |A.det| * 1 := by gcongr
      _ = ENNReal.ofReal |A.det| := mul_one _
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (abs_nonneg A.det)] at hLe
  exact hLe

/-- If a matrix `A` has `|det A| = 1` and generates a lattice packing of `[0, 1)^n`, then
its integer image is a lattice cube tiling of `ℝ^n`. -/
public lemma matrix_packing_det_eq_one_tiling {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : |A.det| = 1)
    (hpack : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i : Fin n, 1 ≤ |matrixIntHom A z i|) :
    IsLatticeCubeTiling (matrixIntHom A).range := by
  have hdet_ne : A.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    exact zero_ne_one hdet
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
  let L : AddSubgroup (Fin n → ℝ) := (matrixIntHom A).range
  have hLpack : ∀ v ∈ L, (∀ i : Fin n, |v i| < 1) → v = 0 := by
    rintro v ⟨z, rfl⟩ hsmall
    by_contra hne
    have hz : z ≠ 0 := by
      intro hz0
      apply hne
      rw [hz0, map_zero]
    obtain ⟨i, hi⟩ := hpack z hz
    linarith [hsmall i]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := A.mulVecLin
      invFun := A⁻¹.mulVecLin
      left_inv := fun x => by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit]
      right_inv := fun x => by
        simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit] }
  let S : Set (Fin n → ℝ) := unitCube n
  have hS_meas : MeasurableSet S := by
    have hEq : S = Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1) := by
      ext x
      simp [S, unitCube, Set.mem_Ico]
    rw [hEq]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  let F : Set (Fin n → ℝ) := e.symm ⁻¹' S
  have hF_eq : F = e.toLinearMap '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [F] using hu
  have hF_meas : MeasurableSet F :=
    hS_meas.preimage e.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hF_vol : MeasureTheory.volume F = 1 := by
    rw [hF_eq, MeasureTheory.Measure.addHaar_image_linearMap]
    change ENNReal.ofReal |A.mulVecLin.det| * MeasureTheory.volume (unitCube n) = 1
    rw [Matrix.det_mulVecLin, hdet, volume_unitCube]
    simp
  let f : (Fin n → ℤ) → (Fin n → ℝ) := fun z => matrixIntHom A z
  have hf_eq : ∀ z : Fin n → ℤ, f z = e (fun i => (z i : ℝ)) := fun _ => rfl
  let S_z : (Fin n → ℤ) → Set (Fin n → ℝ) := fun z => (fun u => -f z + u) ⁻¹' S
  have hS_z_meas : ∀ z, MeasurableSet (S_z z) :=
    fun z => hS_meas.preimage (measurable_const_add (-f z))
  have hS_disj : Pairwise (fun z₁ z₂ => Disjoint (S_z z₁) (S_z z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    have hsub : f (z₁ - z₂) = 0 := by
      apply hLpack (f (z₁ - z₂)) ⟨z₁ - z₂, rfl⟩
      intro i
      have h1 := hx₁ i
      have h2 := hx₂ i
      have hdiff : f (z₁ - z₂) i = (-f z₂ + x) i - (-f z₁ + x) i := by
        simp [f, map_sub]
        ring
      rw [hdiff, abs_lt]
      constructor <;> linarith
    have hz_eq : z₁ - z₂ = 0 := by
      by_contra hz
      obtain ⟨i, hi⟩ := hpack (z₁ - z₂) hz
      rw [show matrixIntHom A (z₁ - z₂) = 0 from hsub] at hi
      simp at hi
      linarith
    exact sub_eq_zero.mp hz_eq
  let F_z : (Fin n → ℤ) → Set (Fin n → ℝ) := fun z => (fun u => f z + u) ⁻¹' F
  have hF_z_meas : ∀ z, MeasurableSet (F_z z) :=
    fun z => hF_meas.preimage (measurable_const_add (f z))
  have hF_z_mem : ∀ z u, u ∈ F_z z ↔ ∀ i : Fin n, z i = -⌊e.symm u i⌋ := by
    intro z u
    simp only [F_z, F, S, unitCube, Set.mem_preimage, Set.mem_ofPred_eq]
    have hlin : e.symm (f z + u) = (fun i => (z i : ℝ)) + e.symm u := by
      rw [hf_eq, map_add, e.symm_apply_apply]
    rw [hlin]
    constructor
    · intro h i
      have hi := h i
      simp only [Pi.add_apply] at hi
      have hfl : ⌊e.symm u i⌋ = -z i := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      omega
    · intro h i
      have hfl : ⌊e.symm u i⌋ = -z i := by
        have := h i
        omega
      rw [Int.floor_eq_iff] at hfl
      push_cast at hfl
      simp only [Pi.add_apply]
      constructor <;> linarith
  have hF_disj : Pairwise (fun z₁ z₂ => Disjoint (F_z z₁) (F_z z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    apply hne
    ext i
    rw [(hF_z_mem z₁ u).mp hu₁ i, (hF_z_mem z₂ u).mp hu₂ i]
  have hF_cover : (⋃ z : Fin n → ℤ, F_z z) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨fun i => -⌊e.symm u i⌋, (hF_z_mem _ u).mpr fun _ => rfl⟩
  let U : Set (Fin n → ℝ) := ⋃ z : Fin n → ℤ, S_z z
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hS_z_meas
  have hFU_vol : MeasureTheory.volume (F ∩ U) = 1 := by
    have hFU_eq : F ∩ U = ⋃ z : Fin n → ℤ, F ∩ S_z z := Set.inter_iUnion F S_z
    rw [hFU_eq, MeasureTheory.measure_iUnion
      (hS_disj.mono fun _ _ h => h.mono Set.inter_subset_right Set.inter_subset_right)
      (fun z => hF_meas.inter (hS_z_meas z))]
    have hshift : ∀ z, MeasureTheory.volume (F ∩ S_z z) = MeasureTheory.volume (F_z z ∩ S) := by
      intro z
      rw [← MeasureTheory.measure_preimage_add MeasureTheory.volume (f z) (F ∩ S_z z)]
      congr 1
      ext u
      simp [F_z, S_z]
    simp_rw [hshift]
    rw [← MeasureTheory.measure_iUnion
      (hF_disj.mono fun _ _ h => h.mono Set.inter_subset_left Set.inter_subset_left)
      (fun z => (hF_z_meas z).inter hS_meas)]
    rw [← Set.iUnion_inter, hF_cover, Set.univ_inter, volume_unitCube]
  have hF_diff_vol : MeasureTheory.volume (F \ U) = 0 := by
    have hEq : F \ U = F \ (F ∩ U) := by
      ext x
      simp
    rw [hEq, MeasureTheory.measure_sdiff Set.inter_subset_left
      (hF_meas.inter hU_meas).nullMeasurableSet (by rw [hFU_vol]; exact ENNReal.one_ne_top)]
    rw [hF_vol, hFU_vol, tsub_self]
  have hU_inv : ∀ z : Fin n → ℤ, (fun u => f z + u) ⁻¹' U = U := by
    intro z
    ext u
    simp only [Set.mem_preimage, U, Set.mem_iUnion, S_z]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w - z, ?_⟩
      have harg : -f (w - z) + u = -f w + (f z + u) := by
        simp [f, map_sub]
        abel
      rwa [harg]
    · rintro ⟨w, hw⟩
      refine ⟨w + z, ?_⟩
      have harg : -f (w + z) + (f z + u) = -f w + u := by
        simp [f, map_add]
        abel
      rwa [harg]
  have hU_compl_vol : MeasureTheory.volume Uᶜ = 0 := by
    have hEq : Uᶜ = ⋃ z : Fin n → ℤ, F_z z \ U := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff]
      constructor
      · intro hu
        have hcov : u ∈ ⋃ z : Fin n → ℤ, F_z z := by rw [hF_cover]; trivial
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hcov
        exact ⟨z, hz, hu⟩
      · rintro ⟨_, _, hu⟩
        exact hu
    rw [hEq]
    apply MeasureTheory.measure_iUnion_null
    intro z
    have hpre : (fun u => f z + u) ⁻¹' (F \ U) = F_z z \ U := by
      rw [Set.preimage_sdiff, hU_inv z]
    rw [← hpre, MeasureTheory.measure_preimage_add, hF_diff_vol]
  intro x
  have hex : ∃ v : Fin n → ℝ, v ∈ L ∧ x - v ∈ unitCube n := by
    have hstep : ∀ m : ℕ, ∃ y : Fin n → ℝ,
        (∀ i : Fin n, x i < y i ∧ y i < x i + 1 / (m + 1 : ℝ)) ∧
        ∃ v ∈ L, y - v ∈ unitCube n := by
      intro m
      let B : Set (Fin n → ℝ) :=
        Set.univ.pi (fun i : Fin n => Set.Ioo (x i) (x i + 1 / (m + 1 : ℝ)))
      have hB_pos : MeasureTheory.volume B ≠ 0 := by
        rw [MeasureTheory.volume_pi_pi]
        rw [Finset.prod_ne_zero_iff]
        intro i _
        rw [Real.volume_Ioo]
        have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
        simpa [add_sub_cancel_left] using (ENNReal.ofReal_pos.mpr hpos).ne'
      have hne : (B ∩ U).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : B ⊆ Uᶜ := Set.subset_compl_iff_disjoint_right.mpr
          (Set.disjoint_iff_inter_eq_empty.mpr hempty)
        have hle : MeasureTheory.volume B ≤ 0 := by
          calc MeasureTheory.volume B ≤ MeasureTheory.volume Uᶜ := MeasureTheory.measure_mono hsub
            _ = 0 := hU_compl_vol
        exact hB_pos (nonpos_iff_eq_zero.mp hle)
      obtain ⟨y, hyB, hyU⟩ := hne
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hyU
      refine ⟨y, fun i => hyB i trivial, f z, ⟨z, rfl⟩, ?_⟩
      simpa [S_z, S, sub_eq_neg_add] using hz
    choose y hyB v hvL hyv using hstep
    let R : ℝ := 1 + ∑ i : Fin n, |x i|
    let T : Set (Fin n → ℝ) := {w : Fin n → ℝ | w ∈ L ∧ ∀ i : Fin n, |w i| ≤ R}
    have hT_fin : T.Finite := finite_bounded_of_packing hLpack R
    have hvT : ∀ m : ℕ, v m ∈ T := by
      intro m
      refine ⟨hvL m, fun i => ?_⟩
      have h1 := hyB m i
      have h2 := hyv m i
      have hinv : 1 / (m + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hxi : |x i| ≤ ∑ j : Fin n, |x j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
      have hle_abs : |v m i| ≤ |x i| + 1 := by
        rw [abs_le]
        have hxm := neg_abs_le (x i)
        have hxp := le_abs_self (x i)
        simp only [Pi.sub_apply] at h2
        constructor <;> linarith
      linarith
    have : Finite T := hT_fin.to_subtype
    obtain ⟨⟨v₀, hv₀T⟩, hinf⟩ := Finite.exists_infinite_fiber (fun m : ℕ => (⟨v m, hvT m⟩ : T))
    refine ⟨v₀, hv₀T.1, fun i => ?_⟩
    have hfib_inf : Set.Infinite {m : ℕ | v m = v₀} := by
      refine (Set.infinite_coe_iff.mp hinf).mono ?_
      intro m hm
      exact congrArg Subtype.val hm
    constructor
    · by_contra hlt
      push Not at hlt
      have hε : 0 < v₀ i - x i := by simp only [Pi.sub_apply] at hlt; linarith
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (v₀ i - x i))
      obtain ⟨m, hm_eq, hm_ge⟩ := hfib_inf.exists_gt M
      have hm_gt : (M : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm_ge
      have h1 := hyB m i
      have h2 := hyv m i
      rw [hm_eq] at h2
      simp only [Pi.sub_apply] at h2
      have hinv_lt : 1 / (m + 1 : ℝ) < v₀ i - x i := by
        rw [div_lt_iff₀ (by positivity)]
        have hM' : 1 < (M : ℝ) * (v₀ i - x i) := (div_lt_iff₀ hε).mp hM
        nlinarith
      linarith
    · obtain ⟨m, hm_eq⟩ := hfib_inf.nonempty
      have h1 := hyB m i
      have h2 := hyv m i
      rw [hm_eq] at h2
      simp only [Pi.sub_apply] at h2 ⊢
      linarith
  obtain ⟨v, hvL, hvS⟩ := hex
  refine ⟨v, ⟨hvL, hvS⟩, ?_⟩
  rintro w ⟨hwL, hwS⟩
  have hsub : w - v = 0 := by
    apply hLpack (w - v) (L.sub_mem hwL hvL)
    intro i
    have h1 := hvS i
    have h2 := hwS i
    simp only [Pi.sub_apply] at h1 h2 ⊢
    rw [abs_lt]
    constructor <;> linarith
  exact sub_eq_zero.mp hsub

end GeometricProperties

end PaperLib.Geometry.Discrete.LatticeCubeTilingFdn.LatticeCubeGroupFactorization
