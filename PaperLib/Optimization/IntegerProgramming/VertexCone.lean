module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Vertex Cones, Polytope Edges, and Subdeterminant-Bounded Matrices

This module develops vertex cones of linear half-space systems, 1-dimensional convex extreme
subsets (edges) of polyhedra, and subdeterminant-bounded integer matrices.

## Main declarations

- `Matrix.vertexCone`, `Matrix.isRationalPolyhedron_vertexCone`,
  `Matrix.extremePoints_vertexCone_eq_singleton`: the vertex cone `A.vertexCone b v` cut out by
  constraints active at `v`, its convexity, closedness, rationality, and unique extreme point.
- `Matrix.IsSubdetBounded`: boundedness of all full-column-rank `n × n` subdeterminants by `Δ`.
- `Optimization.IsPolytopeEdge`, `Optimization.IsPolytopeEdge.exists_eq_segment`: 1-dimensional
  convex extreme subsets of polyhedra and their characterization as closed segments between distinct
  extreme points for bounded rational polyhedra.

## References

* Martin Henk, Stefan Kuhlmann, Robert Weismantel, *On Lattice Width of Lattice-Free Polyhedra
  and Height of Hilbert Bases*, arXiv:2110.02893 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### Vertex cones and subdeterminant bounds on matrices -/

namespace Matrix

section VertexCone

variable {m n : Type*} [Fintype n]

/-- The vertex cone `{x : n → ℝ | ∀ i, (A *ᵥ v) i = b i → (A *ᵥ x) i ≤ b i}` cut out by the
constraints of `A *ᵥ x ≤ b` that are active at `v`. -/
@[expose] def vertexCone (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) : Set (n → ℝ) :=
  {x : n → ℝ | ∀ i : m, (A *ᵥ v) i = b i → (A *ᵥ x) i ≤ b i}

/-- Definitional unfolding of `Matrix.vertexCone`. -/
lemma vertexCone_def (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) :
    A.vertexCone b v = {x : n → ℝ | ∀ i : m, (A *ᵥ v) i = b i → (A *ᵥ x) i ≤ b i} := rfl

/-- Membership in `A.vertexCone b v` holds iff every row active at `v` is satisfied by `x`. -/
@[simp, grind =]
lemma mem_vertexCone_iff {A : Matrix m n ℝ} {b : m → ℝ} {v x : n → ℝ} :
    x ∈ A.vertexCone b v ↔ ∀ i : m, (A *ᵥ v) i = b i → (A *ᵥ x) i ≤ b i := Iff.rfl

/-- Every base point `v` belongs to its own vertex cone `A.vertexCone b v`. -/
theorem self_mem_vertexCone (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) : v ∈ A.vertexCone b v :=
  fun _ h ↦ h.le

/-- The half-space polyhedron `A.halfspacePolyhedron b` is contained in `A.vertexCone b v`. -/
theorem halfspacePolyhedron_subset_vertexCone (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) :
    A.halfspacePolyhedron b ⊆ A.vertexCone b v := fun _ hx i _ ↦ hx i

/-- Translation characterization of `A.vertexCone b v`: `x ∈ A.vertexCone b v` iff
`A *ᵥ (v - x)` is nonnegative on every row active at `v`. -/
theorem mem_vertexCone_iff_sub_nonneg {A : Matrix m n ℝ} {b : m → ℝ} {v x : n → ℝ} :
    x ∈ A.vertexCone b v ↔ ∀ i : m, (A *ᵥ v) i = b i → 0 ≤ (A *ᵥ (v - x)) i := by
  rw [mem_vertexCone_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [mulVec_sub, Pi.sub_apply, hi, sub_nonneg]

/-- `A.vertexCone b v` coincides with the `halfspacePolyhedron` of active rows at `v`. -/
theorem vertexCone_eq_submatrix_halfspacePolyhedron (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) :
    A.vertexCone b v =
      (A.submatrix (Subtype.val : {i : m // (A *ᵥ v) i = b i} → m) id).halfspacePolyhedron
        (fun i ↦ b i.val) := by
  ext x; simp [Subtype.forall, Pi.le_def, mulVec, dotProduct]

/-- Every vertex cone `A.vertexCone b v` is convex. -/
theorem convex_vertexCone (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) :
    Convex ℝ (A.vertexCone b v) := by
  rw [A.vertexCone_eq_submatrix_halfspacePolyhedron b v]; exact convex_halfspacePolyhedron _ _

/-- Every vertex cone `A.vertexCone b v` is closed in `n → ℝ`. -/
theorem isClosed_vertexCone (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) :
    IsClosed (A.vertexCone b v) := by
  rw [A.vertexCone_eq_submatrix_halfspacePolyhedron b v]; exact isClosed_halfspacePolyhedron _ _

/-- Any extreme point of `A.vertexCone b v` must equal `v`. -/
theorem extremePoints_vertexCone_subset_singleton (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) :
    Set.extremePoints ℝ (A.vertexCone b v) ⊆ {v} := by
  intro x hx
  have hv : v ∈ A.vertexCone b v := A.self_mem_vertexCone b v
  have h2x : (2 : ℝ) • x - v ∈ A.vertexCone b v := fun i hi ↦ by
    have hxi : (A *ᵥ x) i ≤ b i := hx.1 i hi
    have hcalc : (A *ᵥ ((2 : ℝ) • x - v)) i = 2 * (A *ᵥ x) i - (A *ᵥ v) i := by
      simp [mulVec_sub, mulVec_smul]
    linarith
  have hseg : x ∈ openSegment ℝ v ((2 : ℝ) • x - v) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact Set.mem_singleton_iff.mpr (hx.2 hv h2x hseg).symm

/-- When `m` is finite and `v` is an extreme point of `A.halfspacePolyhedron b`, `v` is the unique
extreme point of `A.vertexCone b v`. -/
theorem extremePoints_vertexCone_eq_singleton [Finite m] {A : Matrix m n ℝ} {b : m → ℝ}
    {v : n → ℝ} (hv : v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)) :
    Set.extremePoints ℝ (A.vertexCone b v) = {v} := by
  refine Set.Subset.antisymm (A.extremePoints_vertexCone_subset_singleton b v) ?_
  have hv_mem : v ∈
      (A.submatrix (Subtype.val : {i : m // (A *ᵥ v) i = b i} → m) id).halfspacePolyhedron
        (fun i ↦ b i.val) := by
    rw [← A.vertexCone_eq_submatrix_halfspacePolyhedron b v]; exact A.self_mem_vertexCone b v
  rw [Set.singleton_subset_iff, A.vertexCone_eq_submatrix_halfspacePolyhedron b v,
    mem_extremePoints_halfspacePolyhedron_iff]
  rw [mem_extremePoints_halfspacePolyhedron_iff] at hv
  refine ⟨hv_mem, fun w hw ↦ hv.2 w fun i hi ↦ ?_⟩
  have hwi : (A.submatrix Subtype.val id *ᵥ w) ⟨i, hi⟩ = 0 :=
    hw ⟨i, hi⟩ (by simpa [mulVec, dotProduct] using hi)
  simpa [mulVec, dotProduct] using hwi

/-- For a finite-row rational matrix `A : Matrix m n ℚ` and `b : m → ℚ`, the vertex cone at `v`
is a rational polyhedron. -/
theorem isRationalPolyhedron_rat_vertexCone [Finite m] (A : Matrix m n ℚ) (b : m → ℚ)
    (v : n → ℝ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      ((A.map (Rat.cast : ℚ → ℝ)).vertexCone (fun i ↦ (b i : ℝ)) v) := by
  rw [vertexCone_eq_submatrix_halfspacePolyhedron]
  let I := {i : m // ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ v) i = (b i : ℝ)}
  change TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
    (((A.submatrix (Subtype.val : I → m) id).map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron
      (fun i : I ↦ ((b i.val : ℚ) : ℝ)))
  exact isRationalPolyhedron_rat_halfspacePolyhedron _ _

/-- For a finite-row integer matrix `A : Matrix m n ℤ` and `b : m → ℤ`, the vertex cone at `v`
is a rational polyhedron. -/
theorem isRationalPolyhedron_vertexCone [Finite m] (A : Matrix m n ℤ) (b : m → ℤ) (v : n → ℝ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      ((A.map (Int.cast : ℤ → ℝ)).vertexCone (fun i ↦ (b i : ℝ)) v) := by
  rw [vertexCone_eq_submatrix_halfspacePolyhedron]
  let I := {i : m // ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i = (b i : ℝ)}
  change TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
    (((A.submatrix (Subtype.val : I → m) id).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun i : I ↦ ((b i.val : ℤ) : ℝ)))
  exact isRationalPolyhedron_int_halfspacePolyhedron _ _

end VertexCone

section SubdetBounded

variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- An integer matrix `A : Matrix m n ℤ` has full-column-rank subdeterminants bounded by `Δ` if
every `n × n` row submatrix `A.submatrix e id` (`e : n ↪ m`) has `|det| ≤ Δ`. -/
@[expose] def IsSubdetBounded (A : Matrix m n ℤ) (Δ : ℕ) : Prop :=
  ∀ e : n ↪ m, (A.submatrix e id).det.natAbs ≤ Δ

/-- Definitional unfolding of `Matrix.IsSubdetBounded`. -/
lemma isSubdetBounded_def (A : Matrix m n ℤ) (Δ : ℕ) :
    A.IsSubdetBounded Δ = ∀ e : n ↪ m, (A.submatrix e id).det.natAbs ≤ Δ := rfl

/-- `A.IsSubdetBounded Δ` holds iff every `n × n` row submatrix determinant has `natAbs ≤ Δ`. -/
@[simp, grind =]
lemma isSubdetBounded_iff {A : Matrix m n ℤ} {Δ : ℕ} :
    A.IsSubdetBounded Δ ↔ ∀ e : n ↪ m, (A.submatrix e id).det.natAbs ≤ Δ := Iff.rfl

/-- Characterization of `Matrix.IsSubdetBounded` via integer absolute value. -/
lemma isSubdetBounded_iff_abs_le {A : Matrix m n ℤ} {Δ : ℕ} :
    A.IsSubdetBounded Δ ↔ ∀ e : n ↪ m, |(A.submatrix e id).det| ≤ (Δ : ℤ) := by
  simp only [isSubdetBounded_iff, ← Int.natCast_natAbs]
  exact forall_congr' fun _ ↦ Int.ofNat_le.symm

/-- Monotonicity of `Matrix.IsSubdetBounded` in the bound `Δ`. -/
lemma IsSubdetBounded.mono {A : Matrix m n ℤ} {Δ₁ Δ₂ : ℕ} (h : A.IsSubdetBounded Δ₁)
    (hle : Δ₁ ≤ Δ₂) : A.IsSubdetBounded Δ₂ := fun e ↦ (h e).trans hle

end SubdetBounded

end Matrix

/-! ### Polytope edges and segment characterization -/

namespace Optimization

section PolytopeEdges

/-- An **edge** of a subset `P` in a real vector space `V` is a convex extreme subset `E ⊆ P`
whose affine span has 1-dimensional direction submodule. -/
@[expose] def IsPolytopeEdge {V : Type*} [AddCommGroup V] [Module ℝ V] (P E : Set V) : Prop :=
  Convex ℝ E ∧ IsExtreme ℝ P E ∧ Module.finrank ℝ (affineSpan ℝ E).direction = 1

/-- Definitional unfolding of `Optimization.IsPolytopeEdge`. -/
lemma isPolytopeEdge_def {V : Type*} [AddCommGroup V] [Module ℝ V] (P E : Set V) :
    IsPolytopeEdge P E =
      (Convex ℝ E ∧ IsExtreme ℝ P E ∧ Module.finrank ℝ (affineSpan ℝ E).direction = 1) := rfl

/-- Characterization of `Optimization.IsPolytopeEdge`. -/
@[simp, grind =]
lemma isPolytopeEdge_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {P E : Set V} :
    IsPolytopeEdge P E ↔
      Convex ℝ E ∧ IsExtreme ℝ P E ∧ Module.finrank ℝ (affineSpan ℝ E).direction = 1 := Iff.rfl

/-- Every polytope edge is convex. -/
lemma IsPolytopeEdge.convex {V : Type*} [AddCommGroup V] [Module ℝ V] {P E : Set V}
    (h : IsPolytopeEdge P E) : Convex ℝ E := h.1

/-- Every polytope edge is an extreme subset of the ambient set. -/
lemma IsPolytopeEdge.isExtreme {V : Type*} [AddCommGroup V] [Module ℝ V] {P E : Set V}
    (h : IsPolytopeEdge P E) : IsExtreme ℝ P E := h.2.1

/-- Every polytope edge of `P` is contained in `P`. -/
lemma IsPolytopeEdge.subset {V : Type*} [AddCommGroup V] [Module ℝ V] {P E : Set V}
    (h : IsPolytopeEdge P E) : E ⊆ P := h.2.1.subset

/-- The direction of the affine span of a polytope edge has dimension `1`. -/
lemma IsPolytopeEdge.finrank_direction {V : Type*} [AddCommGroup V] [Module ℝ V] {P E : Set V}
    (h : IsPolytopeEdge P E) : Module.finrank ℝ (affineSpan ℝ E).direction = 1 := h.2.2

/-- Every polytope edge is nonempty. -/
lemma IsPolytopeEdge.nonempty {V : Type*} [AddCommGroup V] [Module ℝ V] {P E : Set V}
    (h : IsPolytopeEdge P E) : E.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 : Module.finrank ℝ (affineSpan ℝ E).direction = 0 := by
    rw [hemp, direction_affineSpan, vectorSpan_empty, finrank_bot]
  exact one_ne_zero (h.finrank_direction.symm.trans h0)

/-- Any closed segment `segment ℝ v u` between distinct points `u ≠ v` that is an extreme subset
of `P` forms a polytope edge of `P`. -/
theorem isPolytopeEdge_segment_of_isExtreme {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set V} {v u : V} (hne : u ≠ v) (hext : IsExtreme ℝ P (segment ℝ v u)) :
    IsPolytopeEdge P (segment ℝ v u) := by
  refine ⟨convex_segment v u, hext, ?_⟩
  rw [← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair_rev,
    vsub_eq_sub, finrank_span_singleton (sub_ne_zero.mpr hne)]

private lemma extremePoints_segment_eq_pair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v u : V) : Set.extremePoints ℝ (segment ℝ v u) = {v, u} := by
  refine Set.Subset.antisymm (by rw [← convexHull_pair]; exact extremePoints_convexHull_subset) ?_
  have hleft : ∀ x y : V, x ∈ Set.extremePoints ℝ (segment ℝ x y) := fun x y ↦ by
    refine ⟨left_mem_segment ℝ x y, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hxy
    · simpa [segment_same] using hx₁
    · rcases hx₁ with ⟨a₁, b₁, _, hb₁, hab₁, rfl⟩
      rcases hx₂ with ⟨a₂, b₂, _, hb₂, hab₂, rfl⟩
      rcases hseg with ⟨c₁, c₂, hc₁, hc₂, hc12, hmid⟩
      have hdiff : (c₁ * b₁ + c₂ * b₂) • (y - x) = 0 := by
        have h1 : a₁ • x + b₁ • y - x = b₁ • (y - x) := by
          calc a₁ • x + b₁ • y - x = a₁ • x + b₁ • y - (a₁ + b₁) • x := by rw [hab₁, one_smul]
            _ = b₁ • (y - x) := by module
        have h2 : a₂ • x + b₂ • y - x = b₂ • (y - x) := by
          calc a₂ • x + b₂ • y - x = a₂ • x + b₂ • y - (a₂ + b₂) • x := by rw [hab₂, one_smul]
            _ = b₂ • (y - x) := by module
        calc (c₁ * b₁ + c₂ * b₂) • (y - x)
            = c₁ • (a₁ • x + b₁ • y - x) + c₂ • (a₂ • x + b₂ • y - x) := by rw [h1, h2]; module
          _ = c₁ • (a₁ • x + b₁ • y) + c₂ • (a₂ • x + b₂ • y) - (c₁ + c₂) • x := by module
          _ = 0 := by rw [hmid, hc12, one_smul, sub_self]
      have hzero : c₁ * b₁ + c₂ * b₂ = 0 :=
        (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hxy.symm)
      have hb1_zero : b₁ = 0 := by nlinarith
      simp [show a₁ = 1 by linarith, hb1_zero]
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | hz'
  · exact hleft z u
  · rw [Set.mem_singleton_iff.mp hz', segment_symm]; exact hleft u v

private lemma abs_le_of_mem_bounded {n : Type*} [Finite n] {P : Set (n → ℝ)}
    (hbdd : Bornology.IsBounded P) (v : n → ℝ) {d : n → ℝ} (hd : d ≠ 0) :
    ∃ B : ℝ, ∀ t : ℝ, v + t • d ∈ P → |t| ≤ B := by
  let _ := Fintype.ofFinite n
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
  refine ⟨(|C| + |v j₀|) / |d j₀|, fun t ht ↦ (le_div_iff₀ (abs_pos.mpr hj₀)).mpr ?_⟩
  have hcoord : |v j₀ + t * d j₀| ≤ C :=
    (norm_le_pi_norm (v + t • d) j₀).trans (by simpa using hC ht)
  have habs : |t| * |d j₀| ≤ |v j₀ + t * d j₀| + |v j₀| := by
    rw [← abs_mul]; exact (abs_sub _ _).trans' (by ring_nf; rfl)
  linarith [le_abs_self C]

/-- **Segment characterization of edges of closed bounded sets.** Let `P ⊆ (n → ℝ)` be closed and
bounded. Every edge `E` of `P` containing an extreme point `v` of `P` is the closed segment
`segment ℝ v u` between `v` and a distinct extreme point `u ≠ v` of `P`. -/
theorem IsPolytopeEdge.exists_eq_segment_of_isBounded {n : Type*} [Finite n]
    {P E : Set (n → ℝ)} {v : n → ℝ} (hclosed : IsClosed P)
    (hbdd : Bornology.IsBounded P) (hE : IsPolytopeEdge P E) (hvE : v ∈ E)
    (hv : v ∈ Set.extremePoints ℝ P) :
    ∃ u ∈ Set.extremePoints ℝ P, u ≠ v ∧ E = segment ℝ v u := by
  let _ := Fintype.ofFinite n
  obtain ⟨q, hqE, hqv⟩ : ∃ q ∈ E, q ≠ v := by
    by_contra! hall
    have h0 : Module.finrank ℝ (affineSpan ℝ E).direction = 0 := by
      rw [show E = {v} from Set.Subset.antisymm (fun q hq ↦ Set.mem_singleton_iff.mpr (hall q hq))
        (Set.singleton_subset_iff.mpr hvE), direction_affineSpan, vectorSpan_singleton, finrank_bot]
    exact one_ne_zero (hE.finrank_direction.symm.trans h0)
  set d : n → ℝ := q - v; have hd : d ≠ 0 := sub_ne_zero.mpr hqv
  have hdir : (affineSpan ℝ E).direction = ℝ ∙ d :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem d (affineSpan ℝ E).direction).mpr
        (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ E hqE) (subset_affineSpan ℝ E hvE)))
      (by rw [finrank_span_singleton hd, hE.finrank_direction])).symm
  set IP : Set ℝ := {t : ℝ | v + t • d ∈ P}
  have h0_IP : (0 : ℝ) ∈ IP := by simpa [IP] using hE.subset hvE
  have h1_IP : (1 : ℝ) ∈ IP := by simpa [IP, d] using hE.subset hqE
  have hIP_closed : IsClosed IP :=
    hclosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨B, hIP_bound⟩ := abs_le_of_mem_bounded hbdd v hd
  have hIP_lo : BddBelow IP := ⟨-B, fun t ht ↦ neg_le_of_abs_le (hIP_bound t ht)⟩
  have hIP_hi : BddAbove IP := ⟨B, fun t ht ↦ le_of_abs_le (hIP_bound t ht)⟩
  set a : ℝ := sInf IP; set b : ℝ := sSup IP
  have ha_mem : a ∈ IP := hIP_closed.csInf_mem ⟨0, h0_IP⟩ hIP_lo
  have hb_mem : b ∈ IP := hIP_closed.csSup_mem ⟨0, h0_IP⟩ hIP_hi
  have ha_le : a ≤ 0 := csInf_le hIP_lo h0_IP; have hb_ge : 1 ≤ b := le_csSup hIP_hi h1_IP
  have hab_lt : a < b := by linarith
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'
  have hfrac_sum : ∀ t : ℝ, (b - t) / (b - a) + (t - a) / (b - a) = 1 := fun t ↦ by
    field_simp [hba_ne]; ring
  set xa : n → ℝ := v + a • d; set xb : n → ℝ := v + b • d
  have hcomb : ∀ t : ℝ, ((b - t) / (b - a)) • xa + ((t - a) / (b - a)) • xb = v + t • d :=
    fun t ↦ by
    ext j; simp only [xa, xb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hba_ne]; ring
  have hopen : ∀ t : ℝ, a < t → t < b → v + t • d ∈ openSegment ℝ xa xb := fun t hta htb ↦
    ⟨(b - t) / (b - a), (t - a) / (b - a), div_pos (by linarith) (by linarith),
      div_pos (by linarith) (by linarith), hfrac_sum t, hcomb t⟩
  have hxa_xb_E : xa ∈ E ∧ xb ∈ E := by
    rcases lt_or_eq_of_le ha_le with ha_lt | ha_eq
    · have h0_o : v ∈ openSegment ℝ xa xb := by simpa using hopen 0 ha_lt (by linarith)
      exact ⟨hE.isExtreme.left_mem_of_mem_openSegment ha_mem hb_mem hvE h0_o,
        hE.isExtreme.right_mem_of_mem_openSegment ha_mem hb_mem hvE h0_o⟩
    · rcases lt_or_eq_of_le hb_ge with hb_lt | hb_eq
      · have h1_o : q ∈ openSegment ℝ xa xb := by simpa [d] using hopen 1 (by linarith) hb_lt
        exact ⟨hE.isExtreme.left_mem_of_mem_openSegment ha_mem hb_mem hqE h1_o,
          hE.isExtreme.right_mem_of_mem_openSegment ha_mem hb_mem hqE h1_o⟩
      · exact ⟨by simpa [xa, ha_eq] using hvE, by simpa [xb, ← hb_eq, d] using hqE⟩
  have hE_eq : E = segment ℝ xa xb := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (hE.convex.segment_subset hxa_xb_E.1 hxa_xb_E.2)
    have hx_dir := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ E hx)
      (subset_affineSpan ℝ E hvE)
    rw [hdir, Submodule.mem_span_singleton, vsub_eq_sub] at hx_dir
    obtain ⟨t, ht⟩ := hx_dir
    have hxt : x = v + t • d := by
      ext j; have hj := congr_fun ht j
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul] at hj ⊢; linarith
    have ht_IP : t ∈ IP := by change v + t • d ∈ P; rw [← hxt]; exact hE.subset hx
    rw [hxt]; exact ⟨(b - t) / (b - a), (t - a) / (b - a),
      div_nonneg (by linarith [le_csSup hIP_hi ht_IP]) (by linarith),
      div_nonneg (by linarith [csInf_le hIP_lo ht_IP]) (by linarith),
      hfrac_sum t, hcomb t⟩
  have hxab_ne : xa ≠ xb := fun heq ↦ (sub_ne_zero.mpr hab_lt.ne)
    ((smul_eq_zero.mp (by calc (a - b) • d = xa - xb := by simp [xa, xb]; module
      _ = 0 := sub_eq_zero.mpr heq)).resolve_right hd)
  have hext_E : Set.extremePoints ℝ E = {xa, xb} := by rw [hE_eq, extremePoints_segment_eq_pair]
  have hv_pair : v ∈ ({xa, xb} : Set (n → ℝ)) := by
    rw [← hext_E, hE.isExtreme.extremePoints_eq]; exact ⟨hvE, hv⟩
  have hxa_ext : xa ∈ Set.extremePoints ℝ P :=
    hE.isExtreme.extremePoints_subset_extremePoints (hext_E.symm ▸ Set.mem_insert xa {xb})
  have hxb_ext : xb ∈ Set.extremePoints ℝ P :=
    hE.isExtreme.extremePoints_subset_extremePoints
      (hext_E.symm ▸ Set.mem_insert_of_mem xa (Set.mem_singleton xb))
  rcases Set.mem_insert_iff.mp hv_pair with hv_xa | hv_xb
  · exact ⟨xb, hxb_ext, hv_xa ▸ hxab_ne.symm, by rwa [← hv_xa] at hE_eq⟩
  · have hv_xb' : v = xb := Set.mem_singleton_iff.mp hv_xb
    exact ⟨xa, hxa_ext, hv_xb' ▸ hxab_ne, by rw [hE_eq, hv_xb', segment_symm]⟩

/-- **Segment characterization of polytope edges for bounded rational polyhedra.** If `E` is an
edge of a bounded rational polyhedron `P ⊆ (n → ℝ)` containing an extreme point `v` of `P`, then
`E = segment ℝ v u` for a distinct extreme point `u ≠ v` of `P`. -/
theorem IsPolytopeEdge.exists_eq_segment {n : Type*} [Finite n]
    {P E : Set (n → ℝ)} {v : n → ℝ}
    (hP : TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n) P)
    (hbdd : Bornology.IsBounded P) (hE : IsPolytopeEdge P E) (hvE : v ∈ E)
    (hv : v ∈ Set.extremePoints ℝ P) :
    ∃ u ∈ Set.extremePoints ℝ P, u ≠ v ∧ E = segment ℝ v u :=
  hE.exists_eq_segment_of_isBounded hP.isRationalNormalPolyhedron.isClosed hbdd hvE hv

end PolytopeEdges

end Optimization
