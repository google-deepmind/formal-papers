module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Basic
import TauCeti.Topology.Homotopy.Path

/-!
# Isomorphism of the Edge-Path Group with the Fundamental Group of the Realization

For an abstract simplicial complex `K` on an arbitrary vertex type `ι`, this module constructs:
1. the straight-line geometric realization map `K.edgePathClassToHomotopicQuotient` sending
   combinatorial homotopy classes of edge paths to continuous path-homotopy classes in the weak
   geometric realization `AbstractSimplicialComplex.Realization K`;
2. the vertex-star Lebesgue-subdivision inverse sending continuous path-homotopy classes between
   vertices of `Realization K` back to `K.EdgePathClass u v`; and
3. the group isomorphism `K.edgePathGroupMulEquivFundamentalGroup v₀` identifying
   `K.EdgePathGroup v₀` with `FundamentalGroup (Realization K) (vertex K v₀)` under standard Lean
   axioms.

## Main declarations

* `AbstractSimplicialComplex.edgeSegmentPath`: straight-line path between two vertices spanning an
  edge in `K`.
* `AbstractSimplicialComplex.edgePathToHomotopicQuotient`: realization of an `EdgePath` as a
  path-homotopy class in `Realization K`.
* `AbstractSimplicialComplex.edgePathClassToHomotopicQuotient`: induced map on `EdgePathClass`.
* `AbstractSimplicialComplex.homotopicQuotientToEdgePathClass`: vertex-star subdivision inverse
  from `Path.Homotopic.Quotient (vertex K u) (vertex K v)` to `K.EdgePathClass u v`.
* `AbstractSimplicialComplex.edgePathClassEquivHomotopicQuotient`: bijection between combinatorial
  edge-path classes and continuous path-homotopy classes between realized vertices.
* `AbstractSimplicialComplex.edgePathGroupMulEquivFundamentalGroup`: canonical group isomorphism
  `K.EdgePathGroup v₀ ≃* FundamentalGroup (Realization K) (vertex K v₀)`.

## References

* Mike Krebs, Maya Sankar, *Abelian groups without 3-chromatic Cayley graphs*, arXiv:2410.11028
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Topology TauCeti.SetLike

universe u

namespace AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι : Type u} (K : AbstractSimplicialComplex ι)

private theorem mem_standardSimplex_single {σ : Finset ι} {u : ι} (hu : u ∈ σ) :
    Finsupp.single u (1 : ℝ) ∈
      convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩))

private theorem continuous_standardSimplex_lineMap {σ : Finset ι} (a b : StandardSimplex σ) :
    Continuous (StandardSimplex.lineMap a b) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro w
  have hc : Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) * a.val w + (t : ℝ) * b.val w) := by
    fun_prop
  exact hc.congr fun t ↦ by
    simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module]

variable {K} in
/-- Straight-line path in `Realization K` from `vertex K u` to `vertex K v` along an edge
`h : K.IsEdge u v`. -/
def edgeSegmentPath {u v : ι} (h : K.IsEdge u v) : Path (vertex K u) (vertex K v) :=
  let h' := K.isEdge_iff.mp h
  let σ : Face K := ⟨h'.choose, h'.choose_spec.1⟩
  let a : StandardSimplex σ.val :=
    ⟨Finsupp.single u 1, mem_standardSimplex_single h'.choose_spec.2.1⟩
  let b : StandardSimplex σ.val :=
    ⟨Finsupp.single v 1, mem_standardSimplex_single h'.choose_spec.2.2⟩
  { toFun := fun t ↦ faceInclusion K σ (StandardSimplex.lineMap a b t)
    continuous_toFun :=
      (continuous_faceInclusion K σ).comp (continuous_standardSimplex_lineMap a b)
    source' := Subtype.ext (by simp [a, vertex_val])
    target' := Subtype.ext (by simp [b, vertex_val]) }

@[simp]
theorem edgeSegmentPath_val {u v : ι} (h : K.IsEdge u v) (t : unitInterval) :
    (edgeSegmentPath h t : ι →₀ ℝ) =
      (1 - (t : ℝ)) • Finsupp.single u 1 + (t : ℝ) • Finsupp.single v 1 := by
  simp [edgeSegmentPath, AffineMap.lineMap_apply_module]

private theorem edgeSegmentPath_support_subset {u v : ι} (h : K.IsEdge u v)
    (t : unitInterval) {σ : Finset ι} (hu : u ∈ σ) (hv : v ∈ σ) :
    (edgeSegmentPath h t).val.support ⊆ σ := by
  intro z hz
  rw [Finsupp.mem_support_iff] at hz
  by_contra hnot
  have hzu : u ≠ z := fun he ↦ hnot (he ▸ hu)
  have hzv : v ≠ z := fun he ↦ hnot (he ▸ hv)
  apply hz
  simp [edgeSegmentPath_val, hzu, hzv]

@[simp]
theorem edgeSegmentPath_self {u : ι} (h : K.IsEdge u u) :
    edgeSegmentPath h = Path.refl (vertex K u) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [edgeSegmentPath_val, Path.refl_apply, vertex_val, ← add_smul]
  norm_num

private theorem edgeSegmentPath_triangle_homotopic {a b c : ι} (hab : K.IsEdge a b)
    (hbc : K.IsEdge b c) (hac : K.IsEdge a c) (ht : K.IsTriangle a b c) :
    ((edgeSegmentPath hab).trans (edgeSegmentPath hbc)).Homotopic (edgeSegmentPath hac) := by
  obtain ⟨σ₀, hσ₀, ha, hb, hc⟩ := K.isTriangle_iff.mp ht
  let σ : Face K := ⟨σ₀, hσ₀⟩
  let ea : StandardSimplex σ.val := ⟨Finsupp.single a 1, mem_standardSimplex_single ha⟩
  let eb : StandardSimplex σ.val := ⟨Finsupp.single b 1, mem_standardSimplex_single hb⟩
  let ec : StandardSimplex σ.val := ⟨Finsupp.single c 1, mem_standardSimplex_single hc⟩
  let p₁ : Path ea ec :=
    (Path.mk ⟨StandardSimplex.lineMap ea eb, continuous_standardSimplex_lineMap ea eb⟩
      (by simp) (by simp) : Path ea eb).trans
    (Path.mk ⟨StandardSimplex.lineMap eb ec, continuous_standardSimplex_lineMap eb ec⟩
      (by simp) (by simp) : Path eb ec)
  let p₂ : Path ea ec :=
    Path.mk ⟨StandardSimplex.lineMap ea ec, continuous_standardSimplex_lineMap ea ec⟩
      (by simp) (by simp)
  let sq : unitInterval × unitInterval → StandardSimplex σ.val :=
    fun st ↦ StandardSimplex.lineMap (p₁ st.2) (p₂ st.2) st.1
  have hsq_cont : Continuous sq := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro w
    have hproj : Continuous (fun y : StandardSimplex σ.val ↦ y.val w) :=
      (continuous_apply w).comp continuous_induced_dom
    have hp₁ : Continuous (fun st : unitInterval × unitInterval ↦ (p₁ st.2).val w) :=
      hproj.comp (p₁.continuous.comp continuous_snd)
    have hp₂ : Continuous (fun st : unitInterval × unitInterval ↦ (p₂ st.2).val w) :=
      hproj.comp (p₂.continuous.comp continuous_snd)
    have hlin : Continuous (fun st : unitInterval × unitInterval ↦
        (1 - (st.1 : ℝ)) * (p₁ st.2).val w + (st.1 : ℝ) * (p₂ st.2).val w) := by
      fun_prop
    exact hlin.congr fun st ↦ by simp [sq, AffineMap.lineMap_apply_module]
  refine Path.homotopic_of_continuous_square (fun st ↦ faceInclusion K σ (sq st))
    ((continuous_faceInclusion K σ).comp hsq_cont) ?_ ?_ ?_ ?_
  · intro s
    apply Subtype.ext
    simp only [sq, StandardSimplex.lineMap_zero, faceInclusion_val, Path.trans_apply, p₁]
    split_ifs with hs <;> simp [ea, eb, ec, AffineMap.lineMap_apply_module]
  · intro s
    apply Subtype.ext
    simp [sq, p₂, ea, ec, AffineMap.lineMap_apply_module]
  · intro t
    apply Subtype.ext
    have h1 : p₁ 0 = ea := p₁.source
    have h2 : p₂ 0 = ea := p₂.source
    simp [sq, h1, h2, ea, vertex_val]
  · intro t
    apply Subtype.ext
    have h1 : p₁ 1 = ec := p₁.target
    have h2 : p₂ 1 = ec := p₂.target
    simp [sq, h1, h2, ec, vertex_val]

/-- Map a combinatorial edge path in `K` to a path-homotopy class in `Realization K`. -/
def edgePathToHomotopicQuotient {u v : ι} :
    K.EdgePath u v → Path.Homotopic.Quotient (vertex K u) (vertex K v)
  | .nil => Path.Homotopic.Quotient.refl (vertex K u)
  | .cons h p => (Path.Homotopic.Quotient.mk (edgeSegmentPath h)).trans
      (edgePathToHomotopicQuotient p)

@[simp]
theorem edgePathToHomotopicQuotient_nil (u : ι) :
    K.edgePathToHomotopicQuotient (.nil : K.EdgePath u u) =
      Path.Homotopic.Quotient.refl (vertex K u) := by
  rfl

@[simp]
theorem edgePathToHomotopicQuotient_cons {u v w : ι} (h : K.IsEdge u v) (p : K.EdgePath v w) :
    K.edgePathToHomotopicQuotient (.cons h p) =
      (Path.Homotopic.Quotient.mk (edgeSegmentPath h)).trans
        (K.edgePathToHomotopicQuotient p) := by
  rfl

private theorem edgePathToHomotopicQuotient_append {u v w : ι} (p : K.EdgePath u v)
    (q : K.EdgePath v w) :
    K.edgePathToHomotopicQuotient (p.append q) =
      (K.edgePathToHomotopicQuotient p).trans (K.edgePathToHomotopicQuotient q) := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, Path.Homotopic.Quotient.trans_assoc]

private theorem edgePathToHomotopicQuotient_step {u v : ι} {p q : K.EdgePath u v}
    (h : K.EdgePathStep p q) :
    K.edgePathToHomotopicQuotient p = K.edgePathToHomotopicQuotient q := by
  cases h with
  | loop_del p' ha q' =>
    simp [edgePathToHomotopicQuotient_append, edgeSegmentPath_self]
  | loop_ins p' ha q' =>
    simp [edgePathToHomotopicQuotient_append, edgeSegmentPath_self]
  | triangle_contract p' hab hbc hac ht q' =>
    simp only [edgePathToHomotopicQuotient_append, edgePathToHomotopicQuotient_cons,
      ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq.mpr (edgeSegmentPath_triangle_homotopic K hab hbc hac ht)]
  | triangle_expand p' hab hbc hac ht q' =>
    simp only [edgePathToHomotopicQuotient_append, edgePathToHomotopicQuotient_cons,
      ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq.mpr (edgeSegmentPath_triangle_homotopic K hab hbc hac ht)]

/-- Descend `edgePathToHomotopicQuotient` to combinatorial homotopy classes of edge paths. -/
def edgePathClassToHomotopicQuotient {u v : ι} :
    K.EdgePathClass u v → Path.Homotopic.Quotient (vertex K u) (vertex K v) :=
  EdgePathClass.lift K.edgePathToHomotopicQuotient fun _ _ h ↦ by
    rw [K.edgePathHomotopic_iff] at h
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (edgePathToHomotopicQuotient_step K hstep)

@[simp]
theorem edgePathClassToHomotopicQuotient_mk {u v : ι} (p : K.EdgePath u v) :
    K.edgePathClassToHomotopicQuotient (EdgePathClass.mk p) =
      K.edgePathToHomotopicQuotient p := by
  simp [edgePathClassToHomotopicQuotient]

@[simp]
theorem edgePathClassToHomotopicQuotient_id (u : ι) :
    K.edgePathClassToHomotopicQuotient (EdgePathClass.id u) =
      Path.Homotopic.Quotient.refl (vertex K u) := by
  simp [EdgePathClass.id_def]

@[simp]
theorem edgePathClassToHomotopicQuotient_ofEdge {u v : ι} (h : K.IsEdge u v) :
    K.edgePathClassToHomotopicQuotient (EdgePathClass.ofEdge h) =
      Path.Homotopic.Quotient.mk (edgeSegmentPath h) := by
  simp only [EdgePathClass.ofEdge_def, EdgePath.single_def, edgePathClassToHomotopicQuotient_mk,
    edgePathToHomotopicQuotient_cons, edgePathToHomotopicQuotient_nil,
    Path.Homotopic.Quotient.trans_refl]

theorem edgePathClassToHomotopicQuotient_comp {u v w : ι} (x : K.EdgePathClass u v)
    (y : K.EdgePathClass v w) :
    K.edgePathClassToHomotopicQuotient (x.comp y) =
      (K.edgePathClassToHomotopicQuotient x).trans (K.edgePathClassToHomotopicQuotient y) := by
  induction x, y using EdgePathClass.ind₂ with
  | hmk p q =>
    simp [EdgePathClass.comp_mk, edgePathToHomotopicQuotient_append]

/-! ### Vertex-star Lebesgue subdivision inverse -/

private def pickVertex (x : Realization K) : ι :=
  (K.exists_mem_openStarRealization x).choose

private theorem mem_openStarRealization_pickVertex (x : Realization K) :
    x ∈ K.openStarRealization (pickVertex K x) :=
  (K.exists_mem_openStarRealization x).choose_spec

private theorem pickVertex_mem_support (x : Realization K) :
    pickVertex K x ∈ x.val.support :=
  (K.mem_openStarRealization_iff_mem_support).mp (mem_openStarRealization_pickVertex K x)

@[simp]
private theorem pickVertex_vertex (u : ι) : pickVertex K (vertex K u) = u := by
  have h := pickVertex_mem_support K (vertex K u)
  rw [support_vertex, Finset.mem_singleton] at h
  exact h

private theorem isEdge_pickVertex_of_mem_openStar (x : Realization K) {w : ι}
    (hx : x ∈ K.openStarRealization w) : K.IsEdge (pickVertex K x) w :=
  K.isEdge_iff.mpr ⟨x.val.support, support_mem K x, pickVertex_mem_support K x,
    (K.mem_openStarRealization_iff_mem_support).mp hx⟩

private theorem isTriangle_pickVertex_of_mem_openStar (x : Realization K) {w₁ w₂ : ι}
    (hx₁ : x ∈ K.openStarRealization w₁) (hx₂ : x ∈ K.openStarRealization w₂) :
    K.IsTriangle (pickVertex K x) w₁ w₂ :=
  K.isTriangle_iff.mpr ⟨x.val.support, support_mem K x, pickVertex_mem_support K x,
    (K.mem_openStarRealization_iff_mem_support).mp hx₁,
    (K.mem_openStarRealization_iff_mem_support).mp hx₂⟩

private def starStep (x y : Realization K) (w : ι) (hx : x ∈ K.openStarRealization w)
    (hy : y ∈ K.openStarRealization w) : K.EdgePathClass (pickVertex K x) (pickVertex K y) :=
  (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K x hx)).comp
    (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K y hy).symm)

private theorem starStep_indep (x y : Realization K) {w₁ w₂ : ι}
    (hx₁ : x ∈ K.openStarRealization w₁) (hy₁ : y ∈ K.openStarRealization w₁)
    (hx₂ : x ∈ K.openStarRealization w₂) (hy₂ : y ∈ K.openStarRealization w₂) :
    starStep K x y w₁ hx₁ hy₁ = starStep K x y w₂ hx₂ hy₂ := by
  have ht₁ := isTriangle_pickVertex_of_mem_openStar K x hx₁ hx₂
  have ht₂ := (isTriangle_pickVertex_of_mem_openStar K y hy₁ hy₂).perm₂₃₁
  have he₁₂ : K.IsEdge w₁ w₂ := ht₁.isEdge₂₃
  have hL := EdgePathClass.ofEdge_comp_ofEdge
    (isEdge_pickVertex_of_mem_openStar K x hx₁) he₁₂
    (isEdge_pickVertex_of_mem_openStar K x hx₂) ht₁
  have hR := EdgePathClass.ofEdge_comp_ofEdge
    he₁₂ (isEdge_pickVertex_of_mem_openStar K y hy₂).symm
    (isEdge_pickVertex_of_mem_openStar K y hy₁).symm ht₂
  calc
    starStep K x y w₁ hx₁ hy₁
      = (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K x hx₁)).comp
          ((EdgePathClass.ofEdge he₁₂).comp
            (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K y hy₂).symm)) := by
          rw [starStep, hR]
    _ = ((EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K x hx₁)).comp
          (EdgePathClass.ofEdge he₁₂)).comp
            (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K y hy₂).symm) :=
          (EdgePathClass.comp_assoc _ _ _).symm
    _ = starStep K x y w₂ hx₂ hy₂ := by
          rw [hL, starStep]

private theorem starStep_heq {x₁ x₂ y₁ y₂ : Realization K} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {w₁ w₂ : ι} (hx₁ : x₁ ∈ K.openStarRealization w₁) (hy₁ : y₁ ∈ K.openStarRealization w₁)
    (hx₂ : x₂ ∈ K.openStarRealization w₂) (hy₂ : y₂ ∈ K.openStarRealization w₂) :
    HEq (starStep K x₁ y₁ w₁ hx₁ hy₁) (starStep K x₂ y₂ w₂ hx₂ hy₂) := by
  subst hx hy
  exact heq_of_eq (starStep_indep K x₁ y₁ hx₁ hy₁ hx₂ hy₂)

@[simp]
private theorem starStep_self (x : Realization K) (w : ι) (hx : x ∈ K.openStarRealization w) :
    starStep K x x w hx hx = EdgePathClass.id (pickVertex K x) :=
  EdgePathClass.ofEdge_comp_symm _

private theorem starStep_comp (x y z : Realization K) (w : ι) (hx : x ∈ K.openStarRealization w)
    (hy : y ∈ K.openStarRealization w) (hz : z ∈ K.openStarRealization w) :
    (starStep K x y w hx hy).comp (starStep K y z w hy hz) = starStep K x z w hx hz := by
  simp only [starStep, EdgePathClass.comp_assoc]
  rw [← EdgePathClass.comp_assoc
    (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K y hy).symm)
    (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K y hy)),
    EdgePathClass.ofEdge_comp_symm (isEdge_pickVertex_of_mem_openStar K y hy).symm,
    EdgePathClass.id_comp]

private def gridPt (N k : ℕ) (hk : k ≤ N) : unitInterval :=
  ⟨if N = 0 then 0 else (k : ℝ) / (N : ℝ), by
    split_ifs with hN
    · exact ⟨le_rfl, zero_le_one⟩
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact ⟨by positivity, (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)⟩⟩

private theorem coe_gridPt_of_pos {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (gridPt N k hk : ℝ) = (k : ℝ) / (N : ℝ) := by
  simp [gridPt, hN.ne']

@[simp]
private theorem gridPt_zero {N : ℕ} : gridPt N 0 (Nat.zero_le N) = 0 := by
  ext
  simp [gridPt]

private theorem gridPt_self {N : ℕ} (hN : 0 < N) : gridPt N N le_rfl = 1 := by
  ext
  rw [coe_gridPt_of_pos hN le_rfl, Icc.coe_one, div_self (Nat.cast_ne_zero.mpr hN.ne')]

private theorem gridPt_le_succ {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    gridPt N k hk.le ≤ gridPt N (k + 1) (Nat.succ_le_of_lt hk) := by
  change (gridPt N k hk.le : ℝ) ≤ (gridPt N (k + 1) (Nat.succ_le_of_lt hk) : ℝ)
  rw [coe_gridPt_of_pos hN, coe_gridPt_of_pos hN]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (Nat.cast_nonneg N)

private theorem gridPt_mul {N M k : ℕ} (hN : 0 < N) (hM : 0 < M) (hk : k ≤ N) :
    gridPt (N * M) (k * M) (Nat.mul_le_mul_right M hk) = gridPt N k hk := by
  ext
  rw [coe_gridPt_of_pos (Nat.mul_pos hN hM), coe_gridPt_of_pos hN, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hM.ne')]

private def IsAdmissibleMesh (f : unitInterval → Realization K) (N : ℕ) : Prop :=
  0 < N ∧ ∀ k (hk : k < N), ∃ w : ι, ∀ t : unitInterval,
    (gridPt N k hk.le : ℝ) ≤ t → (t : ℝ) ≤ gridPt N (k + 1) (Nat.succ_le_of_lt hk) →
      f t ∈ K.openStarRealization w

private theorem exists_isAdmissibleMesh (f : C(unitInterval, Realization K)) :
    ∃ N, IsAdmissibleMesh K f N := by
  have hopen : ∀ w : ι, IsOpen (f ⁻¹' K.openStarRealization w) :=
    fun w ↦ (K.isOpen_openStarRealization w).preimage f.continuous
  have hcov : (univ : Set unitInterval) ⊆ ⋃ w : ι, f ⁻¹' K.openStarRealization w := by
    intro t _
    obtain ⟨w, hw⟩ := K.exists_mem_openStarRealization (f t)
    exact mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N := N₀ + 1
  have hNpos : 0 < N := Nat.succ_pos N₀
  have hNδ : (1 : ℝ) / (N : ℝ) < δ := by
    have hlt : 1 / δ < (N : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
      ((div_lt_iff₀ hδ).mp hlt |>.trans_eq (mul_comm _ _))
  refine ⟨N, hNpos, fun k hk ↦ ?_⟩
  obtain ⟨w, hw⟩ := hball (gridPt N k hk.le) (mem_univ _)
  refine ⟨w, fun t hlo hhi ↦ hw ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have hle : (t : ℝ) - (gridPt N k hk.le : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by
    rw [coe_gridPt_of_pos hNpos] at hlo ⊢
    rw [coe_gridPt_of_pos hNpos, Nat.cast_add, Nat.cast_one, add_div] at hhi
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact hle.trans_lt hNδ

private def meshStep (f : unitInterval → Realization K) {N : ℕ} (hN : IsAdmissibleMesh K f N)
    (k : ℕ) (hk : k < N) :
    K.EdgePathClass (pickVertex K (f (gridPt N k hk.le)))
      (pickVertex K (f (gridPt N (k + 1) (Nat.succ_le_of_lt hk)))) :=
  starStep K _ _ (hN.2 k hk).choose
    ((hN.2 k hk).choose_spec _ le_rfl (gridPt_le_succ hN.1 hk))
    ((hN.2 k hk).choose_spec _ (gridPt_le_succ hN.1 hk) le_rfl)

private theorem meshStep_eq_starStep (f : unitInterval → Realization K) {N : ℕ}
    (hN : IsAdmissibleMesh K f N) {k : ℕ} (hk : k < N) {w : ι}
    (hw : ∀ t : unitInterval, (gridPt N k hk.le : ℝ) ≤ t →
      (t : ℝ) ≤ gridPt N (k + 1) (Nat.succ_le_of_lt hk) → f t ∈ K.openStarRealization w) :
    meshStep K f hN k hk = starStep K _ _ w
      (hw _ le_rfl (gridPt_le_succ hN.1 hk)) (hw _ (gridPt_le_succ hN.1 hk) le_rfl) :=
  starStep_indep K _ _
    ((hN.2 k hk).choose_spec _ le_rfl (gridPt_le_succ hN.1 hk))
    ((hN.2 k hk).choose_spec _ (gridPt_le_succ hN.1 hk) le_rfl) _ _

private def meshPrefix (f : unitInterval → Realization K) {N : ℕ} (hN : IsAdmissibleMesh K f N) :
    ∀ (m : ℕ) (hm : m ≤ N),
      K.EdgePathClass (pickVertex K (f (gridPt N 0 (Nat.zero_le N))))
        (pickVertex K (f (gridPt N m hm)))
  | 0, _ => EdgePathClass.id _
  | m + 1, hm =>
    (meshPrefix f hN m (Nat.le_of_succ_le hm)).comp (meshStep K f hN m hm)

private theorem meshPrefix_heq_of_eq (f : unitInterval → Realization K) {N₁ N₂ : ℕ}
    (h₁ : IsAdmissibleMesh K f N₁) (h₂ : IsAdmissibleMesh K f N₂) (hN : N₁ = N₂)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ N₁) (hm₂ : m₂ ≤ N₂) (hm : m₁ = m₂) :
    HEq (meshPrefix K f h₁ m₁ hm₁) (meshPrefix K f h₂ m₂ hm₂) := by
  subst hN hm
  rfl

private theorem isAdmissibleMesh_mul (f : unitInterval → Realization K) {N M : ℕ}
    (hN : IsAdmissibleMesh K f N) (hM : 0 < M) : IsAdmissibleMesh K f (N * M) := by
  refine ⟨Nat.mul_pos hN.1 hM, fun q hq ↦ ?_⟩
  let k := q / M
  have hk : k < N := (Nat.div_lt_iff_lt_mul hM).mpr hq
  obtain ⟨w, hw⟩ := hN.2 k hk
  refine ⟨w, fun t hlo hhi ↦ hw t ?_ ?_⟩
  · have hqk : k * M ≤ q := Nat.div_mul_le_self q M
    have hle : (gridPt (N * M) (k * M) (Nat.mul_le_mul_right M hk.le) : ℝ) ≤
        (gridPt (N * M) q hq.le : ℝ) := by
      rw [coe_gridPt_of_pos (Nat.mul_pos hN.1 hM), coe_gridPt_of_pos (Nat.mul_pos hN.1 hM)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hqk) (by positivity)
    rw [gridPt_mul hN.1 hM hk.le] at hle
    exact hle.trans hlo
  · have hqk1 : q + 1 ≤ (k + 1) * M :=
      Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self k))
    have hle : (gridPt (N * M) (q + 1) (Nat.succ_le_of_lt hq) : ℝ) ≤
        (gridPt (N * M) ((k + 1) * M) (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hk)) : ℝ) := by
      rw [coe_gridPt_of_pos (Nat.mul_pos hN.1 hM), coe_gridPt_of_pos (Nat.mul_pos hN.1 hM)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hqk1) (by positivity)
    rw [gridPt_mul hN.1 hM (Nat.succ_le_of_lt hk)] at hle
    exact hhi.trans hle

private theorem meshPrefix_mul_subblock (f : unitInterval → Realization K) {N M : ℕ}
    (hN : IsAdmissibleMesh K f N) (hM : 0 < M) {k : ℕ} (hk : k < N) {w : ι}
    (hw : ∀ t : unitInterval, (gridPt N k hk.le : ℝ) ≤ t →
      (t : ℝ) ≤ gridPt N (k + 1) (Nat.succ_le_of_lt hk) → f t ∈ K.openStarRealization w)
    (hpt : ∀ (s : ℕ) (_hs : s ≤ M) (hks : k * M + s ≤ N * M),
      f (gridPt (N * M) (k * M + s) hks) ∈ K.openStarRealization w) :
    ∀ (r : ℕ) (hr : r ≤ M) (hkr : k * M + r ≤ N * M),
      meshPrefix K f (isAdmissibleMesh_mul K f hN hM) (k * M + r) hkr =
        (meshPrefix K f (isAdmissibleMesh_mul K f hN hM) (k * M)
          (Nat.mul_le_mul_right M hk.le)).comp
          (starStep K _ _ w (hpt 0 (Nat.zero_le M) (Nat.mul_le_mul_right M hk.le))
            (hpt r hr hkr)) := by
  intro r hr hkr
  induction r with
  | zero =>
    simp only [Nat.add_zero, starStep_self, EdgePathClass.comp_id]
  | succ r ih =>
    have hr' : r ≤ M := Nat.le_of_succ_le hr
    have hkr' : k * M + r < N * M := hkr
    have hstep : meshStep K f (isAdmissibleMesh_mul K f hN hM) (k * M + r) hkr' =
        starStep K _ _ w (hpt r hr' hkr'.le) (hpt (r + 1) hr hkr) := by
      apply meshStep_eq_starStep
      intro t hlo hhi
      apply hw t
      · have hle : (gridPt N k hk.le : ℝ) ≤ (gridPt (N * M) (k * M + r) hkr'.le : ℝ) := by
          rw [← gridPt_mul hN.1 hM hk.le, coe_gridPt_of_pos (Nat.mul_pos hN.1 hM),
            coe_gridPt_of_pos (Nat.mul_pos hN.1 hM)]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
        exact hle.trans hlo
      · have hle : (gridPt (N * M) (k * M + r + 1) hkr : ℝ) ≤
            (gridPt N (k + 1) (Nat.succ_le_of_lt hk) : ℝ) := by
          rw [← gridPt_mul hN.1 hM (Nat.succ_le_of_lt hk),
            coe_gridPt_of_pos (Nat.mul_pos hN.1 hM), coe_gridPt_of_pos (Nat.mul_pos hN.1 hM)]
          have h1 : k * M + r + 1 ≤ (k + 1) * M := by
            calc k * M + r + 1 ≤ k * M + M := Nat.add_le_add_left hr _
              _ = (k + 1) * M := by ring
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
        exact hhi.trans hle
    change (meshPrefix K f (isAdmissibleMesh_mul K f hN hM) (k * M + r) hkr'.le).comp
        (meshStep K f (isAdmissibleMesh_mul K f hN hM) (k * M + r) hkr') = _
    rw [ih hr' hkr'.le, hstep, EdgePathClass.comp_assoc, starStep_comp]

private theorem meshPrefix_mul_heq (f : unitInterval → Realization K) {N M : ℕ}
    (hN : IsAdmissibleMesh K f N) (hM : 0 < M) (m : ℕ) (hm : m ≤ N) :
    HEq (meshPrefix K f (isAdmissibleMesh_mul K f hN hM) (m * M) (Nat.mul_le_mul_right M hm))
      (meshPrefix K f hN m hm) := by
  induction m with
  | zero =>
    refine (meshPrefix_heq_of_eq K f (isAdmissibleMesh_mul K f hN hM)
      (isAdmissibleMesh_mul K f hN hM) rfl _ (Nat.zero_le _) (Nat.zero_mul M)).trans ?_
    change HEq (EdgePathClass.id (K := K) _) (EdgePathClass.id (K := K) _)
    exact EdgePathClass.id_heq (by simp only [gridPt_zero])
  | succ m ih =>
    have hm' : m < N := hm
    obtain ⟨w, hw⟩ := hN.2 m hm'
    have hpt : ∀ (s : ℕ) (_hs : s ≤ M) (hms : m * M + s ≤ N * M),
        f (gridPt (N * M) (m * M + s) hms) ∈ K.openStarRealization w := by
      intro s hs hms
      apply hw
      · rw [← gridPt_mul hN.1 hM hm'.le, coe_gridPt_of_pos (Nat.mul_pos hN.1 hM),
          coe_gridPt_of_pos (Nat.mul_pos hN.1 hM)]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
      · rw [← gridPt_mul hN.1 hM hm, coe_gridPt_of_pos (Nat.mul_pos hN.1 hM),
          coe_gridPt_of_pos (Nat.mul_pos hN.1 hM)]
        have h1 : m * M + s ≤ (m + 1) * M := by
          calc m * M + s ≤ m * M + M := Nat.add_le_add_left hs _
            _ = (m + 1) * M := by ring
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
    have hmM : m * M + M ≤ N * M := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right M hm
    have h₁ : HEq (meshPrefix K f (isAdmissibleMesh_mul K f hN hM) ((m + 1) * M)
        (Nat.mul_le_mul_right M hm))
        (meshPrefix K f (isAdmissibleMesh_mul K f hN hM) (m * M + M) hmM) :=
      meshPrefix_heq_of_eq K f _ _ rfl _ hmM (Nat.succ_mul m M)
    have h₂ := meshPrefix_mul_subblock K f hN hM hm' hw hpt M le_rfl hmM
    have hstepN := meshStep_eq_starStep K f hN hm' hw
    have hgrid_end : gridPt (N * M) (m * M + M) hmM = gridPt N (m + 1) hm := by
      have heq : gridPt (N * M) (m * M + M) hmM =
          gridPt (N * M) ((m + 1) * M) (Nat.mul_le_mul_right M hm) := by
        ext
        simp only [coe_gridPt_of_pos (Nat.mul_pos hN.1 hM), Nat.succ_mul]
      exact heq.trans (gridPt_mul hN.1 hM hm)
    refine h₁.trans ((heq_of_eq h₂).trans ?_)
    change HEq _ ((meshPrefix K f hN m hm'.le).comp (meshStep K f hN m hm'))
    rw [hstepN]
    exact EdgePathClass.comp_heq
      (by simp only [gridPt_zero])
      (congrArg (fun t ↦ pickVertex K (f t)) (gridPt_mul hN.1 hM hm'.le))
      (congrArg (fun t ↦ pickVertex K (f t)) hgrid_end)
      (ih hm'.le)
      (starStep_heq K
        (congrArg f (gridPt_mul hN.1 hM hm'.le))
        (congrArg f hgrid_end)
        _ _ _ _)

private def meshTotal {u v : ι} (γ : Path (vertex K u) (vertex K v)) {N : ℕ}
    (hN : IsAdmissibleMesh K γ N) : K.EdgePathClass u v :=
  (meshPrefix K γ hN N le_rfl).cast
    (by rw [gridPt_zero, γ.source, pickVertex_vertex])
    (by rw [gridPt_self hN.1, γ.target, pickVertex_vertex])

private theorem meshTotal_heq {u v : ι} (γ : Path (vertex K u) (vertex K v)) {N : ℕ}
    (hN : IsAdmissibleMesh K γ N) :
    HEq (meshTotal K γ hN) (meshPrefix K γ hN N le_rfl) :=
  EdgePathClass.cast_heq _ _ _

private theorem meshTotal_indep {u v : ι} (γ : Path (vertex K u) (vertex K v)) {N₁ N₂ : ℕ}
    (h₁ : IsAdmissibleMesh K γ N₁) (h₂ : IsAdmissibleMesh K γ N₂) :
    meshTotal K γ h₁ = meshTotal K γ h₂ := by
  apply eq_of_heq
  exact (meshTotal_heq K γ h₁).trans <|
    (meshPrefix_mul_heq K γ h₁ h₂.1 N₁ le_rfl).symm.trans <|
      (meshPrefix_heq_of_eq K γ _ _ (Nat.mul_comm N₁ N₂) le_rfl le_rfl
        (Nat.mul_comm N₁ N₂)).trans <|
        (meshPrefix_mul_heq K γ h₂ h₁.1 N₂ le_rfl).trans (meshTotal_heq K γ h₂).symm

private def pathToEdgePathClass {u v : ι} (γ : Path (vertex K u) (vertex K v)) :
    K.EdgePathClass u v :=
  meshTotal K γ (exists_isAdmissibleMesh K γ.toContinuousMap).choose_spec

private theorem pathToEdgePathClass_eq_meshTotal {u v : ι} (γ : Path (vertex K u) (vertex K v))
    {N : ℕ} (hN : IsAdmissibleMesh K γ N) :
    pathToEdgePathClass K γ = meshTotal K γ hN :=
  meshTotal_indep K γ _ hN

private theorem pathToEdgePathClass_homotopic {u v : ι} {p q : Path (vertex K u) (vertex K v)}
    (hpq : p.Homotopic q) : pathToEdgePathClass K p = pathToEdgePathClass K q := by
  obtain ⟨H⟩ := hpq
  have hopen : ∀ w : ι, IsOpen (H ⁻¹' K.openStarRealization w) :=
    fun w ↦ (K.isOpen_openStarRealization w).preimage H.continuous
  have hcov : (univ : Set (unitInterval × unitInterval)) ⊆
      ⋃ w : ι, H ⁻¹' K.openStarRealization w := by
    intro st _
    obtain ⟨w, hw⟩ := K.exists_mem_openStarRealization (H st)
    exact mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcov
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N := N₀ + 1
  have hNpos : 0 < N := Nat.succ_pos N₀
  have hNδ : (1 : ℝ) / (N : ℝ) < δ := by
    have hlt : 1 / δ < (N : ℝ) := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
      ((div_lt_iff₀ hδ).mp hlt |>.trans_eq (mul_comm _ _))
  have hsq : ∀ (i j : ℕ) (hi : i < N) (hj : j < N), ∃ w : ι,
      ∀ (s t : unitInterval),
        (gridPt N i hi.le : ℝ) ≤ s → (s : ℝ) ≤ gridPt N (i + 1) (Nat.succ_le_of_lt hi) →
        (gridPt N j hj.le : ℝ) ≤ t → (t : ℝ) ≤ gridPt N (j + 1) (Nat.succ_le_of_lt hj) →
        H (s, t) ∈ K.openStarRealization w := by
    intro i j hi hj
    obtain ⟨w, hw⟩ := hball (gridPt N i hi.le, gridPt N j hj.le) (mem_univ _)
    refine ⟨w, fun s t hs₀ hs₁ ht₀ ht₁ ↦ hw ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs₀)]
      have hle : (s : ℝ) - (gridPt N i hi.le : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by
        rw [coe_gridPt_of_pos hNpos] at hs₀ ⊢
        rw [coe_gridPt_of_pos hNpos, Nat.cast_add, Nat.cast_one, add_div] at hs₁
        linarith
      exact hle.trans_lt hNδ
    · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀)]
      have hle : (t : ℝ) - (gridPt N j hj.le : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by
        rw [coe_gridPt_of_pos hNpos] at ht₀ ⊢
        rw [coe_gridPt_of_pos hNpos, Nat.cast_add, Nat.cast_one, add_div] at ht₁
        linarith
      exact hle.trans_lt hNδ
  let rowPath (i : ℕ) (hi : i ≤ N) : Path (vertex K u) (vertex K v) :=
    { toFun := fun t ↦ H (gridPt N i hi, t)
      continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
      source' := H.prop (gridPt N i hi) 0 (Or.inl rfl) |>.trans p.source
      target' := H.prop (gridPt N i hi) 1 (Or.inr rfl) |>.trans p.target }
  have hRowAdm : ∀ (i : ℕ) (hi : i ≤ N), IsAdmissibleMesh K (rowPath i hi) N := by
    intro i hi
    refine ⟨hNpos, fun j hj ↦ ?_⟩
    by_cases hilt : i < N
    · obtain ⟨w, hw⟩ := hsq i j hilt hj
      exact ⟨w, fun t ht₀ ht₁ ↦ hw (gridPt N i hi) t le_rfl
        (gridPt_le_succ hNpos hilt) ht₀ ht₁⟩
    · have hiN : i = N := le_antisymm hi (not_lt.mp hilt)
      subst hiN
      obtain ⟨w, hw⟩ := hsq N₀ j (Nat.lt_succ_self N₀) hj
      exact ⟨w, fun t ht₀ ht₁ ↦ hw (gridPt N N le_rfl) t
        (gridPt_le_succ hNpos (Nat.lt_succ_self N₀)) le_rfl ht₀ ht₁⟩
  have hRowStep : ∀ (i : ℕ) (hi : i < N),
      meshTotal K (rowPath i hi.le) (hRowAdm i hi.le) =
        meshTotal K (rowPath (i + 1) (Nat.succ_le_of_lt hi))
          (hRowAdm (i + 1) (Nat.succ_le_of_lt hi)) := by
    intro i hi
    have hvert : ∀ (m : ℕ) (hm : m ≤ N),
        ∃ w : ι, rowPath i hi.le (gridPt N m hm) ∈ K.openStarRealization w ∧
          rowPath (i + 1) (Nat.succ_le_of_lt hi) (gridPt N m hm) ∈ K.openStarRealization w := by
      intro m hm
      by_cases hmlt : m < N
      · obtain ⟨w, hw⟩ := hsq i m hi hmlt
        exact ⟨w, hw _ _ le_rfl (gridPt_le_succ hNpos hi) le_rfl (gridPt_le_succ hNpos hmlt),
          hw _ _ (gridPt_le_succ hNpos hi) le_rfl le_rfl (gridPt_le_succ hNpos hmlt)⟩
      · have hmN : m = N := le_antisymm hm (not_lt.mp hmlt)
        subst hmN
        obtain ⟨w, hw⟩ := hsq i N₀ hi (Nat.lt_succ_self N₀)
        exact ⟨w, hw _ _ le_rfl (gridPt_le_succ hNpos hi)
          (gridPt_le_succ hNpos (Nat.lt_succ_self N₀)) le_rfl,
          hw _ _ (gridPt_le_succ hNpos hi) le_rfl
          (gridPt_le_succ hNpos (Nat.lt_succ_self N₀)) le_rfl⟩
    let vStep (m : ℕ) (hm : m ≤ N) :=
      starStep K (rowPath i hi.le (gridPt N m hm))
        (rowPath (i + 1) (Nat.succ_le_of_lt hi) (gridPt N m hm))
        (hvert m hm).choose (hvert m hm).choose_spec.1 (hvert m hm).choose_spec.2
    have hrect : ∀ (m : ℕ) (hm : m ≤ N),
        (meshPrefix K (rowPath i hi.le) (hRowAdm i hi.le) m hm).comp (vStep m hm) =
          (vStep 0 (Nat.zero_le N)).comp
            (meshPrefix K (rowPath (i + 1) (Nat.succ_le_of_lt hi))
              (hRowAdm (i + 1) (Nat.succ_le_of_lt hi)) m hm) := by
      intro m hm
      induction m with
      | zero =>
        simp only [meshPrefix, EdgePathClass.id_comp, EdgePathClass.comp_id]
      | succ m ihm =>
        have hm' : m < N := hm
        obtain ⟨w, hw⟩ := hsq i m hi hm'
        have hi_le := gridPt_le_succ hNpos hi
        have hm_le := gridPt_le_succ hNpos hm'
        have ha0 : rowPath i hi.le (gridPt N m hm'.le) ∈ K.openStarRealization w :=
          hw _ _ le_rfl hi_le le_rfl hm_le
        have ha1 : rowPath i hi.le (gridPt N (m + 1) hm) ∈ K.openStarRealization w :=
          hw _ _ le_rfl hi_le hm_le le_rfl
        have hb0 : rowPath (i + 1) (Nat.succ_le_of_lt hi) (gridPt N m hm'.le) ∈
            K.openStarRealization w := hw _ _ hi_le le_rfl le_rfl hm_le
        have hb1 : rowPath (i + 1) (Nat.succ_le_of_lt hi) (gridPt N (m + 1) hm) ∈
            K.openStarRealization w := hw _ _ hi_le le_rfl hm_le le_rfl
        have hv_m : vStep m hm'.le = starStep K _ _ w ha0 hb0 :=
          starStep_indep K _ _ _ _ _ _
        have hv_m1 : vStep (m + 1) hm = starStep K _ _ w ha1 hb1 :=
          starStep_indep K _ _ _ _ _ _
        have htop : meshStep K (rowPath i hi.le) (hRowAdm i hi.le) m hm' =
            starStep K _ _ w ha0 ha1 :=
          meshStep_eq_starStep K _ _ hm' fun t ht₀ ht₁ ↦ hw _ t le_rfl hi_le ht₀ ht₁
        have hbot : meshStep K (rowPath (i + 1) (Nat.succ_le_of_lt hi))
            (hRowAdm (i + 1) (Nat.succ_le_of_lt hi)) m hm' =
            starStep K _ _ w hb0 hb1 :=
          meshStep_eq_starStep K _ _ hm' fun t ht₀ ht₁ ↦ hw _ t hi_le le_rfl ht₀ ht₁
        change ((meshPrefix K (rowPath i hi.le) _ m hm'.le).comp
            (meshStep K (rowPath i hi.le) _ m hm')).comp (vStep (m + 1) hm) =
          (vStep 0 (Nat.zero_le N)).comp
            ((meshPrefix K (rowPath (i + 1) _) _ m hm'.le).comp
              (meshStep K (rowPath (i + 1) _) _ m hm'))
        rw [EdgePathClass.comp_assoc, htop, hv_m1, starStep_comp,
          ← starStep_comp K _ _ _ w ha0 hb0 hb1, ← hv_m, ← hbot,
          ← EdgePathClass.comp_assoc, ihm hm'.le, EdgePathClass.comp_assoc]
    have hNrect := hrect N le_rfl
    have he0a : rowPath i hi.le (gridPt N 0 (Nat.zero_le N)) = vertex K u := by
      rw [gridPt_zero]; exact (rowPath i hi.le).source
    have he0b : rowPath (i + 1) (Nat.succ_le_of_lt hi) (gridPt N 0 (Nat.zero_le N)) =
        vertex K u := by
      rw [gridPt_zero]; exact (rowPath (i + 1) _).source
    have he1a : rowPath i hi.le (gridPt N N le_rfl) = vertex K v := by
      rw [gridPt_self hNpos]; exact (rowPath i hi.le).target
    have he1b : rowPath (i + 1) (Nat.succ_le_of_lt hi) (gridPt N N le_rfl) = vertex K v := by
      rw [gridPt_self hNpos]; exact (rowPath (i + 1) _).target
    have hvu : vertex K u ∈ K.openStarRealization u := by
      rw [K.mem_openStarRealization_iff_mem_support, support_vertex]
      exact Finset.mem_singleton_self u
    have hvv : vertex K v ∈ K.openStarRealization v := by
      rw [K.mem_openStarRealization_iff_mem_support, support_vertex]
      exact Finset.mem_singleton_self v
    have hv0_heq : HEq (vStep 0 (Nat.zero_le N)) (EdgePathClass.id (K := K) u) :=
      (starStep_heq K he0a he0b _ _ hvu hvu).trans <|
        (heq_of_eq (starStep_self K (vertex K u) u hvu)).trans
          (EdgePathClass.id_heq (pickVertex_vertex K u))
    have hvN_heq : HEq (vStep N le_rfl) (EdgePathClass.id (K := K) v) :=
      (starStep_heq K he1a he1b _ _ hvv hvv).trans <|
        (heq_of_eq (starStep_self K (vertex K v) v hvv)).trans
          (EdgePathClass.id_heq (pickVertex_vertex K v))
    let T₀ := meshTotal K (rowPath i hi.le) (hRowAdm i hi.le)
    let T₁ := meshTotal K (rowPath (i + 1) (Nat.succ_le_of_lt hi))
      (hRowAdm (i + 1) (Nat.succ_le_of_lt hi))
    have hL : HEq T₀ ((meshPrefix K (rowPath i hi.le) (hRowAdm i hi.le) N le_rfl).comp
        (vStep N le_rfl)) := by
      rw [← EdgePathClass.comp_id T₀]
      exact EdgePathClass.comp_heq
        (by rw [he0a, pickVertex_vertex]) (by rw [he1a, pickVertex_vertex])
        (by rw [he1b, pickVertex_vertex])
        (meshTotal_heq K _ _) hvN_heq.symm
    have hR : HEq ((vStep 0 (Nat.zero_le N)).comp
        (meshPrefix K (rowPath (i + 1) (Nat.succ_le_of_lt hi))
          (hRowAdm (i + 1) (Nat.succ_le_of_lt hi)) N le_rfl)) T₁ := by
      have hT₁ : (EdgePathClass.id u).comp T₁ = T₁ := EdgePathClass.id_comp T₁
      refine (EdgePathClass.comp_heq
        (by rw [he0a, pickVertex_vertex]) (by rw [he0b, pickVertex_vertex])
        (by rw [he1b, pickVertex_vertex])
        hv0_heq (meshTotal_heq K _ _).symm).trans (heq_of_eq hT₁)
    exact eq_of_heq (hL.trans ((heq_of_eq hNrect).trans hR))
  have hChain : ∀ (i : ℕ) (hi : i ≤ N),
      meshTotal K (rowPath 0 (Nat.zero_le N)) (hRowAdm 0 (Nat.zero_le N)) =
        meshTotal K (rowPath i hi) (hRowAdm i hi) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ihi => exact (ihi (Nat.le_of_succ_le hi)).trans (hRowStep i hi)
  have hp0 : rowPath 0 (Nat.zero_le N) = p := by
    apply Path.ext; funext t; simp [rowPath]
  have hqN : rowPath N le_rfl = q := by
    apply Path.ext; funext t; simp [rowPath, gridPt_self hNpos]
  calc
    pathToEdgePathClass K p
      = pathToEdgePathClass K (rowPath 0 (Nat.zero_le N)) := by rw [hp0]
    _ = meshTotal K (rowPath 0 (Nat.zero_le N)) (hRowAdm 0 (Nat.zero_le N)) :=
          pathToEdgePathClass_eq_meshTotal K _ _
    _ = meshTotal K (rowPath N le_rfl) (hRowAdm N le_rfl) := hChain N le_rfl
    _ = pathToEdgePathClass K (rowPath N le_rfl) :=
          (pathToEdgePathClass_eq_meshTotal K _ _).symm
    _ = pathToEdgePathClass K q := by rw [hqN]

/-- Vertex-star Lebesgue-subdivision map sending a path-homotopy class between realized vertices
to a combinatorial edge-path class in `K`. -/
def homotopicQuotientToEdgePathClass {u v : ι} :
    Path.Homotopic.Quotient (vertex K u) (vertex K v) → K.EdgePathClass u v :=
  Quotient.lift (pathToEdgePathClass K) fun _ _ h ↦ pathToEdgePathClass_homotopic K h

private theorem trans_openStar_left {u v w z : ι} (p : Path (vertex K u) (vertex K v))
    (q : Path (vertex K v) (vertex K w)) {M m : ℕ} (hM : 0 < M) (hm : m < M)
    (hm2 : m + 1 ≤ 2 * M) (hm2' : m < 2 * M)
    (hw : ∀ t : unitInterval, (gridPt M m hm.le : ℝ) ≤ t →
      (t : ℝ) ≤ gridPt M (m + 1) (Nat.succ_le_of_lt hm) → p t ∈ K.openStarRealization z) :
    ∀ t : unitInterval, (gridPt (2 * M) m hm2'.le : ℝ) ≤ t →
      (t : ℝ) ≤ gridPt (2 * M) (m + 1) hm2 → (p.trans q) t ∈ K.openStarRealization z := by
  intro t hlo hhi
  have h2M : 0 < 2 * M := Nat.mul_pos two_pos hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hlo' : (m : ℝ) / (2 * (M : ℝ)) ≤ t := by
    rw [coe_gridPt_of_pos h2M, Nat.cast_mul, Nat.cast_ofNat] at hlo
    exact hlo
  have hhi' : (t : ℝ) ≤ ((m : ℝ) + 1) / (2 * (M : ℝ)) := by
    rw [coe_gridPt_of_pos h2M, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hhi
    exact hhi
  have hm_le : (m : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt hm
  have h2t_le : 2 * (t : ℝ) ≤ 1 := by
    have h1 : 2 * (((m : ℝ) + 1) / (2 * (M : ℝ))) = ((m : ℝ) + 1) / (M : ℝ) := by
      field_simp
    have h2 : ((m : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hm_le
    linarith
  let s : unitInterval := ⟨2 * (t : ℝ), ⟨mul_nonneg zero_le_two t.property.1, h2t_le⟩⟩
  rw [Path.trans_apply_of_eq_two_mul p q s rfl]
  apply hw s
  · change (gridPt M m hm.le : ℝ) ≤ 2 * (t : ℝ)
    rw [coe_gridPt_of_pos hM]
    have h1 : 2 * ((m : ℝ) / (2 * (M : ℝ))) = (m : ℝ) / (M : ℝ) := by field_simp
    linarith
  · change 2 * (t : ℝ) ≤ (gridPt M (m + 1) (Nat.succ_le_of_lt hm) : ℝ)
    rw [coe_gridPt_of_pos hM, Nat.cast_add, Nat.cast_one]
    have h1 : 2 * (((m : ℝ) + 1) / (2 * (M : ℝ))) = ((m : ℝ) + 1) / (M : ℝ) := by
      field_simp
    linarith

private theorem trans_openStar_right {u v w z : ι} (p : Path (vertex K u) (vertex K v))
    (q : Path (vertex K v) (vertex K w)) {M j : ℕ} (hM : 0 < M) (hj : j < M)
    (hm2 : M + j + 1 ≤ 2 * M) (hm2' : M + j < 2 * M)
    (hw : ∀ t : unitInterval, (gridPt M j hj.le : ℝ) ≤ t →
      (t : ℝ) ≤ gridPt M (j + 1) (Nat.succ_le_of_lt hj) → q t ∈ K.openStarRealization z) :
    ∀ t : unitInterval, (gridPt (2 * M) (M + j) hm2'.le : ℝ) ≤ t →
      (t : ℝ) ≤ gridPt (2 * M) (M + j + 1) hm2 → (p.trans q) t ∈ K.openStarRealization z := by
  intro t hlo hhi
  have h2M : 0 < 2 * M := Nat.mul_pos two_pos hM
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hlo' : ((M : ℝ) + (j : ℝ)) / (2 * (M : ℝ)) ≤ t := by
    rw [coe_gridPt_of_pos h2M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlo
    exact hlo
  have hhi' : (t : ℝ) ≤ ((M : ℝ) + (j : ℝ) + 1) / (2 * (M : ℝ)) := by
    rw [coe_gridPt_of_pos h2M, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at hhi
    exact hhi
  have h1_le_2t : 1 ≤ 2 * (t : ℝ) := by
    have h1 : 2 * (((M : ℝ) + (j : ℝ)) / (2 * (M : ℝ))) = 1 + (j : ℝ) / (M : ℝ) := by
      field_simp
    have h2 : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) := by positivity
    linarith
  let s : unitInterval := ⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith [t.property.2]⟩⟩
  rw [Path.trans_apply_of_eq_two_mul_sub_one p q s rfl]
  apply hw s
  · change (gridPt M j hj.le : ℝ) ≤ 2 * (t : ℝ) - 1
    rw [coe_gridPt_of_pos hM]
    have h1 : 2 * (((M : ℝ) + (j : ℝ)) / (2 * (M : ℝ))) - 1 = (j : ℝ) / (M : ℝ) := by
      field_simp; ring
    linarith
  · change 2 * (t : ℝ) - 1 ≤ (gridPt M (j + 1) (Nat.succ_le_of_lt hj) : ℝ)
    rw [coe_gridPt_of_pos hM, Nat.cast_add, Nat.cast_one]
    have h1 : 2 * (((M : ℝ) + (j : ℝ) + 1) / (2 * (M : ℝ))) - 1 = ((j : ℝ) + 1) / (M : ℝ) := by
      field_simp; ring
    linarith

private theorem trans_gridPt_left {u v w : ι} (p : Path (vertex K u) (vertex K v))
    (q : Path (vertex K v) (vertex K w)) {M m : ℕ} (hM : 0 < M) (hm : m ≤ M)
    (hm2 : m ≤ 2 * M) :
    (p.trans q) (gridPt (2 * M) m hm2) = p (gridPt M m hm) := by
  apply Path.trans_apply_of_eq_two_mul p q (gridPt M m hm)
  rw [coe_gridPt_of_pos hM, coe_gridPt_of_pos (Nat.mul_pos two_pos hM),
    Nat.cast_mul, Nat.cast_ofNat]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp

private theorem trans_gridPt_right {u v w : ι} (p : Path (vertex K u) (vertex K v))
    (q : Path (vertex K v) (vertex K w)) {M m : ℕ} (hM : 0 < M) (hm : m ≤ M)
    (hm2 : M + m ≤ 2 * M) :
    (p.trans q) (gridPt (2 * M) (M + m) hm2) = q (gridPt M m hm) := by
  apply Path.trans_apply_of_eq_two_mul_sub_one p q (gridPt M m hm)
  rw [coe_gridPt_of_pos hM, coe_gridPt_of_pos (Nat.mul_pos two_pos hM),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp; ring

private theorem pathToEdgePathClass_trans {u v w : ι} (p : Path (vertex K u) (vertex K v))
    (q : Path (vertex K v) (vertex K w)) :
    pathToEdgePathClass K (p.trans q) =
      (pathToEdgePathClass K p).comp (pathToEdgePathClass K q) := by
  obtain ⟨N₁, h₁⟩ := exists_isAdmissibleMesh K p.toContinuousMap
  obtain ⟨N₂, h₂⟩ := exists_isAdmissibleMesh K q.toContinuousMap
  let M := N₁ * N₂
  have hM : 0 < M := Nat.mul_pos h₁.1 h₂.1
  have hpM : IsAdmissibleMesh K p M := isAdmissibleMesh_mul K p h₁ h₂.1
  have hqM : IsAdmissibleMesh K q M := by
    rw [show M = N₂ * N₁ from Nat.mul_comm N₁ N₂]
    exact isAdmissibleMesh_mul K q h₂ h₁.1
  have h2Mpos : 0 < 2 * M := Nat.mul_pos two_pos hM
  have hpq : IsAdmissibleMesh K (p.trans q) (2 * M) := by
    refine ⟨h2Mpos, fun k hk ↦ ?_⟩
    by_cases hkM : k < M
    · obtain ⟨z, hz⟩ := hpM.2 k hkM
      exact ⟨z, trans_openStar_left K p q hM hkM (Nat.succ_le_of_lt hk) hk hz⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hkM)
      have hj : j < M := by omega
      obtain ⟨z, hz⟩ := hqM.2 j hj
      exact ⟨z, trans_openStar_right K p q hM hj (Nat.succ_le_of_lt hk) hk hz⟩
  rw [pathToEdgePathClass_eq_meshTotal K (p.trans q) hpq,
    pathToEdgePathClass_eq_meshTotal K p hpM,
    pathToEdgePathClass_eq_meshTotal K q hqM]
  have hfirst : ∀ (m : ℕ) (hm : m ≤ M) (hm2 : m ≤ 2 * M),
      HEq (meshPrefix K (p.trans q) hpq m hm2) (meshPrefix K p hpM m hm) := by
    intro m hm hm2
    induction m with
    | zero =>
      exact EdgePathClass.id_heq
        (congrArg (pickVertex K) (trans_gridPt_left K p q hM hm hm2))
    | succ m ih =>
      have hm' : m < M := hm
      have hm2' : m < 2 * M := hm2
      obtain ⟨z, hz⟩ := hpM.2 m hm'
      have hz2 := trans_openStar_left K p q hM hm' hm2 hm2' hz
      have hs1 := meshStep_eq_starStep K (p.trans q) hpq hm2' hz2
      have hs2 := meshStep_eq_starStep K p hpM hm' hz
      change HEq ((meshPrefix K (p.trans q) hpq m hm2'.le).comp
        (meshStep K (p.trans q) hpq m hm2'))
        ((meshPrefix K p hpM m hm'.le).comp (meshStep K p hpM m hm'))
      rw [hs1, hs2]
      exact EdgePathClass.comp_heq
        (congrArg (pickVertex K) (trans_gridPt_left K p q hM (Nat.zero_le M) (Nat.zero_le _)))
        (congrArg (pickVertex K) (trans_gridPt_left K p q hM hm'.le hm2'.le))
        (congrArg (pickVertex K) (trans_gridPt_left K p q hM hm hm2))
        (ih hm'.le hm2'.le)
        (starStep_heq K (trans_gridPt_left K p q hM hm'.le hm2'.le)
          (trans_gridPt_left K p q hM hm hm2) _ _ _ _)
  have hmM : M ≤ 2 * M := by omega
  have hptM : (p.trans q) (gridPt (2 * M) M hmM) = q (gridPt M 0 (Nat.zero_le M)) :=
    trans_gridPt_right K p q hM (Nat.zero_le M) hmM
  let qPref (m : ℕ) (hm : m ≤ M) :
      K.EdgePathClass (pickVertex K ((p.trans q) (gridPt (2 * M) M hmM)))
        (pickVertex K (q (gridPt M m hm))) :=
    (meshPrefix K q hqM m hm).cast (congrArg (pickVertex K) hptM.symm) rfl
  have hsecond : ∀ (m : ℕ) (hm : m ≤ M) (hm2 : M + m ≤ 2 * M),
      HEq (meshPrefix K (p.trans q) hpq (M + m) hm2)
        ((meshPrefix K (p.trans q) hpq M hmM).comp (qPref m hm)) := by
    intro m hm hm2
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      have hq0 : HEq (EdgePathClass.id (K := K)
          (pickVertex K ((p.trans q) (gridPt (2 * M) M hmM)))) (qPref 0 hm) :=
        (EdgePathClass.id_heq (congrArg (pickVertex K) hptM)).trans
          (EdgePathClass.cast_heq _ _ (meshPrefix K q hqM 0 hm)).symm
      exact (heq_of_eq (EdgePathClass.comp_id _).symm).trans
        (EdgePathClass.comp_heq rfl rfl (congrArg (pickVertex K) hptM) HEq.rfl hq0)
    | succ m ih =>
      have hm' : m < M := hm
      have hm2' : M + m < 2 * M := hm2
      obtain ⟨z, hz⟩ := hqM.2 m hm'
      have hz2 := trans_openStar_right K p q hM hm' hm2 hm2' hz
      have hs1 := meshStep_eq_starStep K (p.trans q) hpq hm2' hz2
      have hs2 := meshStep_eq_starStep K q hqM hm' hz
      have hq_succ : qPref (m + 1) hm = (qPref m hm'.le).comp (meshStep K q hqM m hm') := by
        apply (EdgePathClass.cast_eq_iff_heq _ _ _ _).mpr
        change HEq ((meshPrefix K q hqM m hm'.le).comp (meshStep K q hqM m hm'))
          ((qPref m hm'.le).comp (meshStep K q hqM m hm'))
        exact EdgePathClass.comp_heq (congrArg (pickVertex K) hptM.symm) rfl rfl
          (EdgePathClass.cast_heq _ _ _).symm HEq.rfl
      change HEq ((meshPrefix K (p.trans q) hpq (M + m) hm2'.le).comp
        (meshStep K (p.trans q) hpq (M + m) hm2'))
        ((meshPrefix K (p.trans q) hpq M hmM).comp (qPref (m + 1) hm))
      rw [hq_succ, ← EdgePathClass.comp_assoc, hs1, hs2]
      exact EdgePathClass.comp_heq rfl
        (congrArg (pickVertex K) (trans_gridPt_right K p q hM hm'.le hm2'.le))
        (congrArg (pickVertex K) (trans_gridPt_right K p q hM hm hm2))
        (ih hm'.le hm2'.le)
        (starStep_heq K (trans_gridPt_right K p q hM hm'.le hm2'.le)
          (trans_gridPt_right K p q hM hm hm2) _ _ _ _)
  have hMM : M + M ≤ 2 * M := by omega
  have heq_2M : 2 * M = M + M := by ring
  apply eq_of_heq
  refine (meshTotal_heq K (p.trans q) hpq).trans ?_
  refine (meshPrefix_heq_of_eq K (p.trans q) hpq hpq rfl le_rfl hMM heq_2M).trans ?_
  refine (hsecond M le_rfl hMM).trans ?_
  have hu_eq : pickVertex K ((p.trans q) (gridPt (2 * M) 0 (Nat.zero_le _))) = u := by
    rw [gridPt_zero, (p.trans q).source, pickVertex_vertex]
  have hv_eq : pickVertex K ((p.trans q) (gridPt (2 * M) M hmM)) = v := by
    rw [hptM, gridPt_zero, q.source, pickVertex_vertex]
  have hw_eq : pickVertex K (q (gridPt M M le_rfl)) = w := by
    rw [gridPt_self hM, q.target, pickVertex_vertex]
  exact EdgePathClass.comp_heq hu_eq hv_eq hw_eq
    ((hfirst M le_rfl hmM).trans (meshTotal_heq K p hpM).symm)
    ((EdgePathClass.cast_heq _ _ _).trans (meshTotal_heq K q hqM).symm)

theorem homotopicQuotientToEdgePathClass_trans {u v w : ι}
    (p : Path.Homotopic.Quotient (vertex K u) (vertex K v))
    (q : Path.Homotopic.Quotient (vertex K v) (vertex K w)) :
    K.homotopicQuotientToEdgePathClass (p.trans q) =
      (K.homotopicQuotientToEdgePathClass p).comp (K.homotopicQuotientToEdgePathClass q) :=
  Quotient.inductionOn₂ p q fun p q ↦ pathToEdgePathClass_trans K p q

@[simp]
theorem homotopicQuotientToEdgePathClass_refl (u : ι) :
    K.homotopicQuotientToEdgePathClass (Path.Homotopic.Quotient.refl (vertex K u)) =
      EdgePathClass.id u := by
  have hvu : vertex K u ∈ K.openStarRealization u := by
    rw [K.mem_openStarRealization_iff_mem_support, support_vertex]
    exact Finset.mem_singleton_self u
  have h1 : IsAdmissibleMesh K (Path.refl (vertex K u)) 1 :=
    ⟨Nat.one_pos, fun _ _ ↦ ⟨u, fun _ _ _ ↦ hvu⟩⟩
  change pathToEdgePathClass K (Path.refl (vertex K u)) = EdgePathClass.id u
  rw [pathToEdgePathClass_eq_meshTotal K _ h1]
  apply eq_of_heq
  refine (meshTotal_heq K _ h1).trans ?_
  change HEq ((EdgePathClass.id _).comp (meshStep K (Path.refl (vertex K u)) h1 0 Nat.zero_lt_one))
    (EdgePathClass.id u)
  rw [EdgePathClass.id_comp,
    meshStep_eq_starStep K (Path.refl (vertex K u)) h1 Nat.zero_lt_one (fun _ _ _ ↦ hvu)]
  exact (heq_of_eq (starStep_self K (vertex K u) u hvu)).trans
    (EdgePathClass.id_heq (pickVertex_vertex K u))

private theorem homotopicQuotientToEdgePathClass_ofEdge {u v : ι} (h : K.IsEdge u v) :
    K.homotopicQuotientToEdgePathClass (Path.Homotopic.Quotient.mk (edgeSegmentPath h)) =
      EdgePathClass.ofEdge h := by
  let γ := edgeSegmentPath h
  have hleft : ∀ t : unitInterval, (t : ℝ) ≤ gridPt 2 1 (by decide) →
      γ t ∈ K.openStarRealization u := by
    intro t hhi
    rw [K.mem_openStarRealization]
    have hthalf : (t : ℝ) ≤ 1 / 2 := by simpa [coe_gridPt_of_pos two_pos] using hhi
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    by_cases huv : v = u
    · subst huv
      have hval : (γ t : ι →₀ ℝ) v = 1 := by simp [γ]
      linarith
    · have hval : (γ t : ι →₀ ℝ) u = 1 - (t : ℝ) := by
        simp [γ, edgeSegmentPath_val, huv]
      linarith
  have hright : ∀ t : unitInterval, (gridPt 2 1 (by decide) : ℝ) ≤ t →
      γ t ∈ K.openStarRealization v := by
    intro t hlo
    rw [K.mem_openStarRealization]
    have hthalf : 1 / 2 ≤ (t : ℝ) := by simpa [coe_gridPt_of_pos two_pos] using hlo
    by_cases huv : u = v
    · subst huv
      have hval : (γ t : ι →₀ ℝ) u = 1 := by simp [γ]
      linarith
    · have hval : (γ t : ι →₀ ℝ) v = (t : ℝ) := by
        simp [γ, edgeSegmentPath_val, huv]
      linarith
  have h2 : IsAdmissibleMesh K γ 2 := by
    refine ⟨two_pos, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
    · rcases Nat.lt_one_iff.mp hk0 with rfl
      exact ⟨u, fun t _ hhi ↦ hleft t hhi⟩
    · exact ⟨v, fun t hlo _ ↦ hright t hlo⟩
  change pathToEdgePathClass K γ = EdgePathClass.ofEdge h
  rw [pathToEdgePathClass_eq_meshTotal K γ h2]
  have hu0 : γ (gridPt 2 0 (Nat.zero_le 2)) ∈ K.openStarRealization u :=
    hleft _ (gridPt_le_succ two_pos (by decide))
  have hum : γ (gridPt 2 1 (by decide)) ∈ K.openStarRealization u := hleft _ le_rfl
  have hvm : γ (gridPt 2 1 (by decide)) ∈ K.openStarRealization v := hright _ le_rfl
  have hv2 : γ (gridPt 2 2 le_rfl) ∈ K.openStarRealization v :=
    hright _ (gridPt_le_succ two_pos (by decide))
  have hs0 : meshStep K γ h2 0 (by decide) = starStep K _ _ u hu0 hum :=
    meshStep_eq_starStep K γ h2 (by decide) fun t _ hhi ↦ hleft t hhi
  have hs1 : meshStep K γ h2 1 (by decide) = starStep K _ _ v hvm hv2 :=
    meshStep_eq_starStep K γ h2 (by decide) fun t hlo _ ↦ hright t hlo
  let mid := γ (gridPt 2 1 (by decide))
  have hm_uv : pickVertex K mid = u ∨ pickVertex K mid = v := by
    have hmem := edgeSegmentPath_support_subset K h (gridPt 2 1 (by decide))
      (σ := {u, v}) (Finset.mem_insert_self u {v})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (pickVertex_mem_support K mid)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have ht_umv : K.IsTriangle u (pickVertex K mid) v := by
    rcases hm_uv with hmu | hmv
    · rw [hmu]; exact h.isTriangle_left
    · rw [hmv]; exact h.isTriangle_right
  have he0 : γ (gridPt 2 0 (Nat.zero_le 2)) = vertex K u := by rw [gridPt_zero, γ.source]
  have he2 : γ (gridPt 2 2 le_rfl) = vertex K v := by rw [gridPt_self two_pos, γ.target]
  have hvu : vertex K u ∈ K.openStarRealization u := he0 ▸ hu0
  have hvv : vertex K v ∈ K.openStarRealization v := he2 ▸ hv2
  apply eq_of_heq
  refine (meshTotal_heq K γ h2).trans ?_
  change HEq (((EdgePathClass.id _).comp (meshStep K γ h2 0 (by decide))).comp
    (meshStep K γ h2 1 (by decide))) (EdgePathClass.ofEdge h)
  rw [EdgePathClass.id_comp, hs0, hs1]
  have hcongr : HEq ((starStep K _ mid u hu0 hum).comp (starStep K mid _ v hvm hv2))
      ((starStep K (vertex K u) mid u hvu hum).comp (starStep K mid (vertex K v) v hvm hvv)) :=
    EdgePathClass.comp_heq (congrArg (pickVertex K) he0) rfl (congrArg (pickVertex K) he2)
      (starStep_heq K he0 rfl _ _ _ _) (starStep_heq K rfl he2 _ _ _ _)
  refine hcongr.trans ?_
  have hmid_comp :
      (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K mid hum).symm).comp
        (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K mid hvm)) =
        EdgePathClass.ofEdge h :=
    EdgePathClass.ofEdge_comp_ofEdge
      (isEdge_pickVertex_of_mem_openStar K mid hum).symm
      (isEdge_pickVertex_of_mem_openStar K mid hvm) h ht_umv
  have hpu : pickVertex K (vertex K u) = u := pickVertex_vertex K u
  have hpv : pickVertex K (vertex K v) = v := pickVertex_vertex K v
  have hclean : ∀ {u' v' : ι} (hu' : u' = u) (hv' : v' = v)
      (eu : K.IsEdge u' u) (ev : K.IsEdge v v'),
      HEq (((EdgePathClass.ofEdge eu).comp
        (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K mid hum).symm)).comp
        ((EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K mid hvm)).comp
          (EdgePathClass.ofEdge ev))) (EdgePathClass.ofEdge h) := by
    intro u' v' hu' hv' eu ev
    cases hu'
    cases hv'
    apply heq_of_eq
    have heu : EdgePathClass.ofEdge eu = EdgePathClass.id u := EdgePathClass.ofEdge_self u
    have hev : EdgePathClass.ofEdge ev = EdgePathClass.id v := EdgePathClass.ofEdge_self v
    rw [EdgePathClass.comp_assoc, ← EdgePathClass.comp_assoc
      (EdgePathClass.ofEdge (isEdge_pickVertex_of_mem_openStar K mid hum).symm),
      hmid_comp, heu, hev, EdgePathClass.id_comp, EdgePathClass.comp_id]
  exact hclean hpu hpv _ _

private theorem left_inv_edgePathClass {u v : ι} (x : K.EdgePathClass u v) :
    K.homotopicQuotientToEdgePathClass (K.edgePathClassToHomotopicQuotient x) = x := by
  induction x using EdgePathClass.ind with
  | hmk p =>
    induction p with
    | nil =>
      rw [← EdgePathClass.id_def, K.edgePathClassToHomotopicQuotient_id,
        K.homotopicQuotientToEdgePathClass_refl]
    | cons h p ih =>
      rw [EdgePathClass.mk_cons, K.edgePathClassToHomotopicQuotient_comp,
        K.homotopicQuotientToEdgePathClass_trans, K.edgePathClassToHomotopicQuotient_ofEdge,
        K.homotopicQuotientToEdgePathClass_ofEdge, ih]

/-! ### Closed-star radial contraction and `Φ ∘ Ψ = id` -/

private theorem closedStar_paths_homotopic (w : ι) {a b : Realization K} (p q : Path a b)
    (hp : ∀ t, ∃ σ ∈ K, (p t).val.support ⊆ σ ∧ w ∈ σ)
    (hq : ∀ t, ∃ σ ∈ K, (q t).val.support ⊆ σ ∧ w ∈ σ) :
    p.Homotopic q := by
  let L : PreAbstractSimplicialComplex ι :=
    PreAbstractSimplicialComplex.closedStar K.toPreAbstractSimplicialComplex {w}
  let S : Set (Realization K) := {x : Realization K | x.val.support ∈ L}
  have hmem_p : ∀ t, p t ∈ S := by
    intro t
    obtain ⟨σ, hσ, hsub, hw⟩ := hp t
    refine PreAbstractSimplicialComplex.mem_closedStar.mpr ⟨support_mem K (p t), ?_⟩
    exact K.isRelLowerSet_faces.mem_of_le hσ
      (Finset.union_subset hsub (Finset.singleton_subset_iff.mpr hw))
      (Finset.nonempty_of_ne_empty (by simp))
  have hmem_q : ∀ t, q t ∈ S := by
    intro t
    obtain ⟨σ, hσ, hsub, hw⟩ := hq t
    refine PreAbstractSimplicialComplex.mem_closedStar.mpr ⟨support_mem K (q t), ?_⟩
    exact K.isRelLowerSet_faces.mem_of_le hσ
      (Finset.union_subset hsub (Finset.singleton_subset_iff.mpr hw))
      (Finset.nonempty_of_ne_empty (by simp))
  let F : ContinuousMap.Homotopy (ContinuousMap.subtypeVal S)
      (ContinuousMap.const S (vertex K w)) :=
    { toFun := fun sx ↦ ⟨(1 - (sx.1 : ℝ)) • sx.2.val.val + (sx.1 : ℝ) • Finsupp.single w 1, by
        have hxS : sx.2.val.val.support ∪ {w} ∈ K :=
          (PreAbstractSimplicialComplex.mem_closedStar.mp sx.2.property).2
        have hins : insert w sx.2.val.val.support ∈ K := by
          simpa only [Finset.union_singleton] using hxS
        exact mem_realization_iff.mpr ⟨insert w sx.2.val.val.support, hins,
          StandardSimplex.smul_add_single_mem
            ⟨sx.2.val.val, by simpa only [carrier_val] using mem_convexHull_carrier K sx.2.val⟩
            w sx.1⟩⟩
      continuous_toFun := by
        apply (continuous_prod_subtype_iff_faceInclusion
          (L := L) PreAbstractSimplicialComplex.closedStar_le).mpr
        intro σ hσ
        have hins : insert w σ ∈ K := by
          have h1 := (PreAbstractSimplicialComplex.mem_closedStar.mp hσ).2
          simpa only [Finset.union_singleton, mem_toPreAbstractSimplicialComplex] using h1
        let g : unitInterval × StandardSimplex σ → StandardSimplex (insert w σ) :=
          fun sx ↦ ⟨(1 - (sx.1 : ℝ)) • sx.2.val + (sx.1 : ℝ) • Finsupp.single w 1,
            sx.2.smul_add_single_mem w sx.1⟩
        have hg : Continuous g := by
          apply continuous_induced_rng.mpr
          apply continuous_pi
          intro z
          have hx : Continuous (fun y : StandardSimplex σ ↦ y.val z) :=
            (continuous_apply z).comp continuous_induced_dom
          have hh : Continuous (fun sx : unitInterval × StandardSimplex σ ↦
              (1 - (sx.1 : ℝ)) * sx.2.val z + (sx.1 : ℝ) * (Finsupp.single w 1 z)) := by
            fun_prop
          exact hh.congr fun sx ↦ by simp [g, Finsupp.single_apply]
        exact ((continuous_faceInclusion K ⟨insert w σ, hins⟩).comp hg).congr fun sx ↦
          Subtype.ext (by simp [g, faceInclusion_val])
      map_zero_left := fun x ↦ Subtype.ext (by simp)
      map_one_left := fun x ↦ Subtype.ext (by simp [vertex_val]) }
  have ha : a ∈ S := p.source ▸ hmem_p 0
  have hb : b ∈ S := p.target ▸ hmem_p 1
  let p' : Path (⟨a, ha⟩ : S) ⟨b, hb⟩ := p.codRestrict hmem_p
  let q' : Path (⟨a, ha⟩ : S) ⟨b, hb⟩ := q.codRestrict hmem_q
  have hpF := Path.Homotopic.map_trans_evalAt F p'
  have hqF := Path.Homotopic.map_trans_evalAt F q'
  have hp_map : p'.map (map_continuous (ContinuousMap.subtypeVal S)) = p := by
    apply Path.ext; funext t; simp [p']; rfl
  have hq_map : q'.map (map_continuous (ContinuousMap.subtypeVal S)) = q := by
    apply Path.ext; funext t; simp [q']; rfl
  have hconst_p : p'.map (map_continuous (ContinuousMap.const S (vertex K w))) =
      Path.refl (vertex K w) := by
    apply Path.ext; funext t; rfl
  have hconst_q : q'.map (map_continuous (ContinuousMap.const S (vertex K w))) =
      Path.refl (vertex K w) := by
    apply Path.ext; funext t; rfl
  rw [hp_map, hconst_p] at hpF
  rw [hq_map, hconst_q] at hqF
  exact Path.Homotopic.trans_right_cancel (hpF.trans hqF.symm)

private def rungPath (x : Realization K) : Path x (vertex K (pickVertex K x)) :=
  let σ : Face K := ⟨x.val.support, support_mem K x⟩
  let a : StandardSimplex σ.val :=
    ⟨x.val, by simpa only [carrier_val] using mem_convexHull_carrier K x⟩
  let b : StandardSimplex σ.val :=
    ⟨Finsupp.single (pickVertex K x) 1, mem_standardSimplex_single (pickVertex_mem_support K x)⟩
  { toFun := fun t ↦ faceInclusion K σ (StandardSimplex.lineMap a b t)
    continuous_toFun :=
      (continuous_faceInclusion K σ).comp (continuous_standardSimplex_lineMap a b)
    source' := Subtype.ext (by simp [a])
    target' := Subtype.ext (by simp [b, vertex_val]) }

private theorem rungPath_val (x : Realization K) (t : unitInterval) :
    (rungPath K x t : ι →₀ ℝ) =
      (1 - (t : ℝ)) • x.val + (t : ℝ) • Finsupp.single (pickVertex K x) 1 := by
  simp [rungPath, AffineMap.lineMap_apply_module]

private theorem rungPath_support_subset (x : Realization K) (t : unitInterval) :
    (rungPath K x t).val.support ⊆ x.val.support := by
  intro z hz
  rw [Finsupp.mem_support_iff] at hz
  by_contra hzx
  have hx0 : x.val z = 0 := Finsupp.notMem_support_iff.mp hzx
  have hne : pickVertex K x ≠ z := fun h ↦ hzx (h ▸ pickVertex_mem_support K x)
  apply hz
  simp [rungPath_val, hx0, hne]

private theorem rungPath_vertex_apply (u : ι) (t : unitInterval) :
    rungPath K (vertex K u) t = vertex K u := by
  apply Subtype.ext
  have hpu : pickVertex K (vertex K u) = u := pickVertex_vertex K u
  rw [rungPath_val, hpu, vertex_val, ← add_smul]
  norm_num

private theorem right_inv_homotopicQuotient {u v : ι}
    (γq : Path.Homotopic.Quotient (vertex K u) (vertex K v)) :
    K.edgePathClassToHomotopicQuotient (K.homotopicQuotientToEdgePathClass γq) = γq := by
  refine Quotient.inductionOn γq fun γ ↦ ?_
  obtain ⟨N, hN⟩ := exists_isAdmissibleMesh K γ.toContinuousMap
  change K.edgePathClassToHomotopicQuotient (pathToEdgePathClass K γ) =
    Path.Homotopic.Quotient.mk γ
  rw [pathToEdgePathClass_eq_meshTotal K γ hN]
  have hpref : ∀ (m : ℕ) (hm : m ≤ N),
      (Path.Homotopic.Quotient.mk (γ.subpath (gridPt N 0 (Nat.zero_le N)) (gridPt N m hm))).trans
          (Path.Homotopic.Quotient.mk (rungPath K (γ (gridPt N m hm)))) =
        (Path.Homotopic.Quotient.mk (rungPath K (γ (gridPt N 0 (Nat.zero_le N))))).trans
          (K.edgePathClassToHomotopicQuotient (meshPrefix K γ hN m hm)) := by
    intro m hm
    induction m with
    | zero =>
      simp [meshPrefix]
    | succ m ih =>
      have hm' : m < N := hm
      let w := (hN.2 m hm').choose
      have hw := (hN.2 m hm').choose_spec
      have hle := gridPt_le_succ hN.1 hm'
      have hxm : γ (gridPt N m hm'.le) ∈ K.openStarRealization w := hw _ le_rfl hle
      have hxm1 : γ (gridPt N (m + 1) hm) ∈ K.openStarRealization w := hw _ hle le_rfl
      have hstep : meshStep K γ hN m hm' = starStep K _ _ w hxm hxm1 :=
        meshStep_eq_starStep K γ hN hm' hw
      let seg := γ.subpath (gridPt N m hm'.le) (gridPt N (m + 1) hm)
      let e₁ := isEdge_pickVertex_of_mem_openStar K _ hxm
      let e₂ := (isEdge_pickVertex_of_mem_openStar K _ hxm1).symm
      have hrect : (seg.trans (rungPath K (γ (gridPt N (m + 1) hm)))).Homotopic
          ((rungPath K (γ (gridPt N m hm'.le))).trans
            ((edgeSegmentPath e₁).trans (edgeSegmentPath e₂))) := by
        apply closedStar_paths_homotopic K w
        · intro t
          rw [Path.trans_apply]
          split_ifs with ht
          · let s := seg ⟨2 * (t : ℝ), ⟨mul_nonneg zero_le_two t.property.1, by linarith⟩⟩
            have hs_w : w ∈ s.val.support := by
              rw [← K.mem_openStarRealization_iff_mem_support]
              have hs_mem : s ∈ range seg := mem_range_self _
              rw [Path.range_subpath_of_le _ _ _ hle] at hs_mem
              obtain ⟨r, hr, hsr⟩ := hs_mem
              exact hsr ▸ hw r hr.1 hr.2
            exact ⟨s.val.support, support_mem K s, Subset.rfl, hs_w⟩
          · exact ⟨(γ (gridPt N (m + 1) hm)).val.support, support_mem K _,
              rungPath_support_subset K _ _,
              (K.mem_openStarRealization_iff_mem_support).mp hxm1⟩
        · intro t
          rw [Path.trans_apply]
          split_ifs with ht
          · exact ⟨(γ (gridPt N m hm'.le)).val.support, support_mem K _,
              rungPath_support_subset K _ _,
              (K.mem_openStarRealization_iff_mem_support).mp hxm⟩
          · rw [Path.trans_apply]
            split_ifs with ht2
            · exact ⟨(γ (gridPt N m hm'.le)).val.support, support_mem K _,
                edgeSegmentPath_support_subset K e₁ _
                  (pickVertex_mem_support K _)
                  ((K.mem_openStarRealization_iff_mem_support).mp hxm),
                (K.mem_openStarRealization_iff_mem_support).mp hxm⟩
            · exact ⟨(γ (gridPt N (m + 1) hm)).val.support, support_mem K _,
                edgeSegmentPath_support_subset K e₂ _
                  ((K.mem_openStarRealization_iff_mem_support).mp hxm1)
                  (pickVertex_mem_support K _),
                (K.mem_openStarRealization_iff_mem_support).mp hxm1⟩
      change (Path.Homotopic.Quotient.mk
          (γ.subpath (gridPt N 0 (Nat.zero_le N)) (gridPt N (m + 1) hm))).trans
            (Path.Homotopic.Quotient.mk (rungPath K (γ (gridPt N (m + 1) hm)))) =
        (Path.Homotopic.Quotient.mk (rungPath K (γ (gridPt N 0 (Nat.zero_le N))))).trans
          (K.edgePathClassToHomotopicQuotient
            ((meshPrefix K γ hN m hm'.le).comp (meshStep K γ hN m hm')))
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath γ (gridPt N 0 (Nat.zero_le N))
          (gridPt N m hm'.le) (gridPt N (m + 1) hm),
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.mpr hrect, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc, ih hm'.le,
        Path.Homotopic.Quotient.trans_assoc, K.edgePathClassToHomotopicQuotient_comp, hstep]
      simp [starStep, K.edgePathClassToHomotopicQuotient_comp]
  have hN_eq := hpref N le_rfl
  have ht0 : gridPt N 0 (Nat.zero_le N) = 0 := gridPt_zero
  have htN : gridPt N N le_rfl = 1 := gridPt_self hN.1
  have hγ0 : γ 0 = vertex K u := γ.source
  have hγ1 : γ 1 = vertex K v := γ.target
  have hpu : pickVertex K (vertex K u) = u := pickVertex_vertex K u
  have hpv : pickVertex K (vertex K v) = v := pickVertex_vertex K v
  have hclean : ∀ (t₀ t₁ : unitInterval) (et₀ : t₀ = 0) (et₁ : t₁ = 1)
      (P : K.EdgePathClass (pickVertex K (γ t₀)) (pickVertex K (γ t₁)))
      (T : K.EdgePathClass u v),
      HEq T P →
      (Path.Homotopic.Quotient.mk (γ.subpath t₀ t₁)).trans
          (Path.Homotopic.Quotient.mk (rungPath K (γ t₁))) =
        (Path.Homotopic.Quotient.mk (rungPath K (γ t₀))).trans
          (K.edgePathClassToHomotopicQuotient P) →
      K.edgePathClassToHomotopicQuotient T = Path.Homotopic.Quotient.mk γ := by
    rintro _ _ rfl rfl P T hTP hEq
    rw [Path.Homotopic.Quotient.subpath_zero_one γ] at hEq
    have hclose : ∀ (x₀ x₁ : Realization K) (hx₀ : x₀ = vertex K u) (hx₁ : x₁ = vertex K v)
        (P' : K.EdgePathClass (pickVertex K x₀) (pickVertex K x₁)),
        HEq T P' →
        ((Path.Homotopic.Quotient.mk γ).cast hx₀ hx₁).trans
            (Path.Homotopic.Quotient.mk (rungPath K x₁)) =
          (Path.Homotopic.Quotient.mk (rungPath K x₀)).trans
            (K.edgePathClassToHomotopicQuotient P') →
        K.edgePathClassToHomotopicQuotient T = Path.Homotopic.Quotient.mk γ := by
      rintro _ _ rfl rfl P' hTP' hEq'
      have hfinal : ∀ (u' v' : ι) (hu' : u' = u) (hv' : v' = v)
          (ru : Path (vertex K u) (vertex K u')) (rv : Path (vertex K v) (vertex K v'))
          (_hru : ∀ t, ru t = vertex K u) (_hrv : ∀ t, rv t = vertex K v)
          (Q : K.EdgePathClass u' v'),
          HEq T Q →
          (Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk rv) =
            (Path.Homotopic.Quotient.mk ru).trans (K.edgePathClassToHomotopicQuotient Q) →
          K.edgePathClassToHomotopicQuotient T = Path.Homotopic.Quotient.mk γ := by
        intro u' v' hu' hv' ru rv hru hrv Q hTQ hEq''
        cases hu'
        cases hv'
        cases hTQ
        have hru' : ru = Path.refl (vertex K u) := by apply Path.ext; funext t; exact hru t
        have hrv' : rv = Path.refl (vertex K v) := by apply Path.ext; funext t; exact hrv t
        rw [hru', hrv'] at hEq''
        simpa using hEq''.symm
      exact hfinal _ _ hpu hpv _ _ (rungPath_vertex_apply K u) (rungPath_vertex_apply K v) P'
        hTP' (by simpa using hEq')
    exact hclose (γ 0) (γ 1) hγ0 hγ1 P hTP hEq
  exact hclean _ _ ht0 htN _ _ (meshTotal_heq K γ hN) hN_eq

/-- Bijection between combinatorial edge-path classes `K.EdgePathClass u v` and continuous
path-homotopy classes `Path.Homotopic.Quotient (vertex K u) (vertex K v)` in `Realization K`. -/
def edgePathClassEquivHomotopicQuotient (u v : ι) :
    K.EdgePathClass u v ≃ Path.Homotopic.Quotient (vertex K u) (vertex K v) where
  toFun := K.edgePathClassToHomotopicQuotient
  invFun := K.homotopicQuotientToEdgePathClass
  left_inv := left_inv_edgePathClass K
  right_inv := right_inv_homotopicQuotient K

/-- **Spanier's edge-path group theorem**: for every abstract simplicial complex `K` and base
vertex `v₀`, the combinatorial edge-path group `K.EdgePathGroup v₀` is canonically isomorphic to
the topological fundamental group `FundamentalGroup (Realization K) (vertex K v₀)` of its weak
geometric realization. -/
def edgePathGroupMulEquivFundamentalGroup (v₀ : ι) :
    K.EdgePathGroup v₀ ≃* FundamentalGroup (Realization K) (vertex K v₀) where
  toFun x := FundamentalGroup.fromPath (K.edgePathClassToHomotopicQuotient x.inv)
  invFun g := (K.homotopicQuotientToEdgePathClass g.toPath).inv
  left_inv x := by
    change (K.homotopicQuotientToEdgePathClass
      (K.edgePathClassToHomotopicQuotient x.inv)).inv = x
    rw [left_inv_edgePathClass, EdgePathClass.inv_inv]
  right_inv g := by
    ext
    change K.edgePathClassToHomotopicQuotient
      (K.homotopicQuotientToEdgePathClass g.asHom).inv.inv = g.asHom
    rw [EdgePathClass.inv_inv, right_inv_homotopicQuotient]
  map_mul' x y := by
    change FundamentalGroup.fromPath (K.edgePathClassToHomotopicQuotient (x.comp y).inv) =
      FundamentalGroup.fromPath (K.edgePathClassToHomotopicQuotient x.inv) *
        FundamentalGroup.fromPath (K.edgePathClassToHomotopicQuotient y.inv)
    rw [EdgePathClass.inv_comp_distrib, K.edgePathClassToHomotopicQuotient_comp]
    rfl

@[simp]
theorem edgePathGroupMulEquivFundamentalGroup_apply (v₀ : ι) (x : K.EdgePathGroup v₀) :
    K.edgePathGroupMulEquivFundamentalGroup v₀ x =
      FundamentalGroup.fromPath (K.edgePathClassToHomotopicQuotient x.inv) := by
  rfl

@[simp]
theorem edgePathGroupMulEquivFundamentalGroup_symm_apply (v₀ : ι)
    (g : FundamentalGroup (Realization K) (vertex K v₀)) :
    (K.edgePathGroupMulEquivFundamentalGroup v₀).symm g =
      (K.homotopicQuotientToEdgePathClass g.toPath).inv := by
  rfl

/-- `Realization K` is path-connected whenever every vertex of `K` can be joined to a base vertex
`v₀` by a combinatorial edge path. -/
theorem pathConnectedSpace_realization_of_edgePath (v₀ : ι)
    (hconn : ∀ v : ι, Nonempty (K.EdgePath v₀ v)) :
    PathConnectedSpace (Realization K) := by
  refine ⟨⟨vertex K v₀⟩, fun x y ↦ ?_⟩
  have hjoin : ∀ z : Realization K, Joined (vertex K v₀) z := by
    intro z
    obtain ⟨p⟩ := hconn (pickVertex K z)
    obtain ⟨γ⟩ := Quotient.exists_rep (K.edgePathToHomotopicQuotient p)
    exact ⟨γ.trans (rungPath K z).symm⟩
  exact (hjoin x).symm.trans (hjoin y)

/-- Conversely, if `Realization K` is path-connected, every pair of vertices `u, v : ι` is joined
by a combinatorial edge path in `K`. -/
theorem nonempty_edgePath_of_pathConnectedSpace_realization
    [PathConnectedSpace (Realization K)] (u v : ι) :
    Nonempty (K.EdgePath u v) := by
  let γ := PathConnectedSpace.somePath (vertex K u) (vertex K v)
  obtain ⟨p, -⟩ := Quotient.exists_rep
    (K.homotopicQuotientToEdgePathClass (Path.Homotopic.Quotient.mk γ))
  exact ⟨p⟩

end AbstractSimplicialComplex
